module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Convergence analysis of linearized $\ell_q$ penalty methods for nonconvex optimization with
   nonlinear equality constraints", arXiv:2503.08522v2, https://arxiv.org/abs/2503.08522.
   Original paper copyright (c) 2025 Lahcen El Bourkhissi, Ion Necoara, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_08522.AdaptiveRegularization
public import Papers.arxiv_2503_08522.PenaltyModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Global Convergence Rates, Complexity Exponents, Penalty Trial Updates, and Nonconvex Witness

Global iteration-complexity bounds for the linearized $\ell_q$ penalty (qLP) method on smooth
nonconvex equality-constrained optimization $\min_{x \in \mathbb{R}^n} \{f(x) \mid F(x) = 0\}$,
approximate Karush–Kuhn–Tucker and feasibility error bounds on compact sets without convexity
assumptions, outer and total complexity rate exponents with unique optimal parameter
$q = 1 + 1/\sqrt{3}$, geometric trial penalty updates, and a non-degenerate nonconvex
circle-constrained trajectory witness in $\mathbb{R}^2$:

1. **Model-decrease vs. ball-constrained criticality lower bound**:
   `half_min_mul_critMeasure_le_pseudoCritMeasure`,
   `half_min_mul_critMeasure_le_pseudoCritMeasure_of_mem_Ioc`, and `IsQLPSequence` specializations.
2. **Outer iteration bound for $\Psi_\epsilon(x_k) \le \epsilon^2$**: `outerIterBound`,
   `card_gt_sq_le_outerIterBound`, `exists_le_outerIterBound_critMeasure_le_sq`, and adaptive
   backtracking $\mathcal{O}(\rho^{1/q} \epsilon^{-2})$ bound
   `exists_le_outerIterBound_critMeasure_le_sq_of_backtracking`.
3. **Approximate KKT stationarity, feasibility recovery, and $\mathcal{O}(\epsilon^{-(2+(q-1)/q)})$
   outer complexity**: `norm_gradient_add_adjoint_le_of_isMinOn_closedBall`,
   `exists_lagrange_residual_le_of_critMeasure_le_sq`,
   `isEpsFirstOrderSolWith_of_critMeasure_le_sq`, and `exists_epsFirstOrderSolWith_within_rate`.
4. **Outer and total complexity exponents and geometric penalty trial scheme**: `outerRateExp`,
   `totalRateExp`, `optTotalExpParam`, `trialRhoSeq`, `strictMono_trialRhoSeq`, and
   `exists_trialRhoSeq_ge`.
5. **Nonconvex nonlinear circle-constrained qLP trajectory witness in $\mathbb{R}^2$**:
   `exists_nonconvex_nonlinear_circle_qlp_witness`.

## Main declarations

- `Papers.arxiv_2503_08522.half_min_mul_critMeasure_le_pseudoCritMeasure`,
  `Papers.arxiv_2503_08522.IsQLPSequence.half_min_mul_critMeasure_le_pseudoCritMeasure`.
- `Papers.arxiv_2503_08522.outerIterBound`,
  `Papers.arxiv_2503_08522.card_gt_sq_le_outerIterBound`,
  `Papers.arxiv_2503_08522.exists_le_outerIterBound_critMeasure_le_sq`,
  `Papers.arxiv_2503_08522.exists_le_outerIterBound_critMeasure_le_sq_of_backtracking`.
- `Papers.arxiv_2503_08522.norm_gradient_add_adjoint_le_of_isMinOn_closedBall`,
  `Papers.arxiv_2503_08522.exists_lagrange_residual_le_of_critMeasure_le_sq`,
  `Papers.arxiv_2503_08522.isEpsFirstOrderSolWith_of_critMeasure_le_sq`,
  `Papers.arxiv_2503_08522.exists_epsFirstOrderSolWith_within_rate`.
- `Papers.arxiv_2503_08522.outerRateExp`, `Papers.arxiv_2503_08522.totalRateExp`,
  `Papers.arxiv_2503_08522.optTotalExpParam`,
  `Papers.arxiv_2503_08522.le_totalRateExp_of_mem_Ioc`,
  `Papers.arxiv_2503_08522.totalRateExp_eq_optTotalExpParam_iff`,
  `Papers.arxiv_2503_08522.lt_totalRateExp_of_mem_Ioc_of_ne`,
  `Papers.arxiv_2503_08522.trialRhoSeq`, `Papers.arxiv_2503_08522.strictMono_trialRhoSeq`,
  `Papers.arxiv_2503_08522.exists_trialRhoSeq_ge`.
- `Papers.arxiv_2503_08522.exists_nonconvex_nonlinear_circle_qlp_witness`.

## Source correspondence

Anchored to `TemplBULL.tex` (`arXiv:2503.08522v2`, Subsections
4.2–4.3, lines 605–768; Appendix, lines 1477–1535):
- Lemma 4.3 (`\label{eq:lemma_2.5}`, lines 607–615; Appendix lines 1477–1510):
  `half_min_mul_critMeasure_le_pseudoCritMeasure`,
  `half_min_mul_critMeasure_le_pseudoCritMeasure_of_mem_Ioc`,
  `IsQLPSequence.half_min_mul_critMeasure_le_pseudoCritMeasure`.
- Lemma 4.4 (`\label{lemma_criticality}`, lines 619–627; Appendix lines 1513–1535):
  `outerIterBound`, `card_gt_sq_le_outerIterBound`, `exists_le_outerIterBound_critMeasure_le_sq`,
  `exists_le_outerIterBound_critMeasure_le_sq_of_backtracking`.
- Theorem 4.2 and equation (21) (`\label{kktt1}`, lines 631–726):
  `norm_gradient_add_adjoint_le_of_isMinOn_closedBall`,
  `exists_lagrange_residual_le_of_critMeasure_le_sq`,
  `isEpsFirstOrderSolWith_of_critMeasure_le_sq`, `exists_epsFirstOrderSolWith_within_rate`.
- Remarks 4.2 and 4.3 (`\label{remark_impo1}`, lines 727–741):
  `outerRateExp`, `outerRateExp_two`, `tendsto_outerRateExp_one`, `strictMonoOn_outerRateExp`,
  `totalRateExp`, `totalRateExp_two`, `tendsto_totalRateExp_one`, `totalRateExp_lt_three`,
  `optTotalExpParam`, `optTotalExpParam_mem_Ioc`, `totalRateExp_optTotalExpParam`,
  `le_totalRateExp_of_mem_Ioc`, `totalRateExp_eq_optTotalExpParam_iff`,
  `lt_totalRateExp_of_mem_Ioc_of_ne`.
- Algorithm 2 (`\label{alg2}`, lines 749–768): `trialRhoSeq`, `strictMono_trialRhoSeq`,
  `exists_trialRhoSeq_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2503_08522

/-! ### 1. Model-Decrease Lower Bound via Ball-Constrained Criticality -/

section ModelDecreaseLowerBound

variable {n m : ℕ}

/-- Pointwise lower bound relating the quadratically regularized pseudo-criticality measure
$\bar{\Psi}(x, \beta)$ to the ball-constrained criticality measure $\Psi_r(x)$ for $q \in (1, 2]$,
$\rho \ge 0$, $\beta > 0$, and $r > 0$. -/
theorem half_min_mul_critMeasure_le_pseudoCritMeasure (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ β r : ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hρ : 0 ≤ ρ) (hβ : 0 < β) (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * min 1 (critMeasure f F q ρ r x / (β * r ^ 2)) * critMeasure f F q ρ r x ≤
      pseudoCritMeasure f F q ρ x β := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hβr2 : 0 < β * r ^ 2 := mul_pos hβ (sq_pos_of_pos hr)
  obtain ⟨yStar, hyStar, _, hψ_eq⟩ :=
    exists_isMinOn_linPenaltyModel_closedBall f F hq_pos ρ hr.le x
  have hs_norm : ‖yStar - x‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hyStar
  have hψ_nn : 0 ≤ critMeasure f F q ρ r x := critMeasure_nonneg f F hq_pos ρ hr.le x
  have hmin_sol := isMinOn_subproblemSol f F hq.1 hρ hβ x
  have hpseudo_ge : ∀ z : EuclideanSpace ℝ (Fin n),
      penaltyFun f F q ρ x - subproblemObj f F q ρ x β z ≤ pseudoCritMeasure f F q ρ x β :=
    fun z ↦ by
      rw [pseudoCritMeasure_eq_sub_of_isMinOn hmin_sol]
      linarith [(isMinOn_iff.mp hmin_sol) z (mem_univ z)]
  rcases le_or_gt (β * r ^ 2) (critMeasure f F q ρ r x) with hcase | hcase
  · have hmin_eq : min 1 (critMeasure f F q ρ r x / (β * r ^ 2)) = 1 :=
      min_eq_left ((one_le_div hβr2).mpr hcase)
    rw [hmin_eq, mul_one]
    have hquad_le : (β / 2) * ‖yStar - x‖ ^ 2 ≤ critMeasure f F q ρ r x / 2 := by
      have hsq : ‖yStar - x‖ ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hs_norm 2
      have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg hβ.le zero_le_two)
      linarith [show (β / 2) * r ^ 2 = (β * r ^ 2) / 2 by ring]
    have hstep := hpseudo_ge yStar
    rw [subproblemObj_apply] at hstep
    linarith
  · let t : ℝ := critMeasure f F q ρ r x / (β * r ^ 2)
    have ht_nn : 0 ≤ t := div_nonneg hψ_nn hβr2.le
    have ht_lt : t < 1 := (div_lt_one hβr2).mpr hcase
    have hmin_eq : min 1 t = t := min_eq_right ht_lt.le
    change (1 / 2 : ℝ) * min 1 t * critMeasure f F q ρ r x ≤ _
    rw [hmin_eq]
    let z : EuclideanSpace ℝ (Fin n) := (1 - t) • x + t • yStar
    have hz_sub : z - x = t • (yStar - x) := by
      dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
    have hconv := (convexOn_linPenaltyModel f F hq.1 hρ x).2 (mem_univ x) (mem_univ yStar)
      (sub_nonneg.mpr ht_lt.le) ht_nn (sub_add_cancel 1 t)
    change linPenaltyModel f F q ρ z x ≤
      (1 - t) * linPenaltyModel f F q ρ x x + t * linPenaltyModel f F q ρ yStar x at hconv
    rw [linPenaltyModel_self] at hconv
    have hquad_le : (β / 2) * ‖z - x‖ ^ 2 ≤ (t * critMeasure f F q ρ r x) / 2 := by
      rw [hz_sub, norm_smul, Real.norm_of_nonneg ht_nn, mul_pow]
      have hsq : ‖yStar - x‖ ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hs_norm 2
      have hmul := mul_le_mul_of_nonneg_left hsq
        (mul_nonneg (div_nonneg hβ.le zero_le_two) (sq_nonneg t))
      have hid : (β / 2) * (t ^ 2 * r ^ 2) = (t * critMeasure f F q ρ r x) / 2 := by
        dsimp only [t]; field_simp [hβr2.ne']
      linarith
    have hstep := hpseudo_ge z
    rw [subproblemObj_apply] at hstep
    have hlin_diff : penaltyFun f F q ρ x -
        ((1 - t) * penaltyFun f F q ρ x + t * linPenaltyModel f F q ρ yStar x) =
        t * critMeasure f F q ρ r x := by
      rw [hψ_eq]; ring
    linarith

/-- Specialization of `half_min_mul_critMeasure_le_pseudoCritMeasure` to radii $r \in (0, 1]$. -/
theorem half_min_mul_critMeasure_le_pseudoCritMeasure_of_mem_Ioc
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ β r : ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hρ : 0 ≤ ρ) (hβ : 0 < β) (hr : r ∈ Set.Ioc 0 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * min 1 (critMeasure f F q ρ r x / (β * r ^ 2)) * critMeasure f F q ρ r x ≤
      pseudoCritMeasure f F q ρ x β :=
  half_min_mul_critMeasure_le_pseudoCritMeasure f F hq hρ hβ hr.1 x

/-- Iterate-level lower bound $\bar{\Psi}(x_k, \beta_{k+1}) \ge \frac{1}{2} \min(1,
\frac{\Psi_r(x_k)}{\beta_{k+1} r^2}) \Psi_r(x_k)$ along any qLP sequence for $r > 0$. -/
theorem IsQLPSequence.half_min_mul_critMeasure_le_pseudoCritMeasure
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ βUnder r : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (h : IsQLPSequence f F q ρ βUnder x β) (hq : q ∈ Set.Ioc 1 2) (hr : 0 < r) (k : ℕ) :
    (1 / 2 : ℝ) * min 1 (critMeasure f F q ρ r (x k) / (β (k + 1) * r ^ 2)) *
        critMeasure f F q ρ r (x k) ≤
      pseudoCritMeasure f F q ρ (x k) (β (k + 1)) :=
  Papers.arxiv_2503_08522.half_min_mul_critMeasure_le_pseudoCritMeasure f F hq h.rho_pos.le
    (h.beta_pos k) hr (x k)

theorem IsQLPSequence.half_min_mul_critMeasure_le_pseudoCritMeasure_of_mem_Ioc
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ βUnder r : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (h : IsQLPSequence f F q ρ βUnder x β) (hq : q ∈ Set.Ioc 1 2) (hr : r ∈ Set.Ioc 0 1)
    (k : ℕ) :
    (1 / 2 : ℝ) * min 1 (critMeasure f F q ρ r (x k) / (β (k + 1) * r ^ 2)) *
        critMeasure f F q ρ r (x k) ≤
      pseudoCritMeasure f F q ρ (x k) (β (k + 1)) :=
  h.half_min_mul_critMeasure_le_pseudoCritMeasure hq hr.1 k

end ModelDecreaseLowerBound

/-! ### 2. Outer Iteration Complexity for Ball-Constrained Criticality -/

section OuterIterationBound

variable {n m : ℕ}

/-- Explicit ceiling iteration bound
$K = \lceil 2 \bar{\beta} (\bar{P} - \underline{P}) \epsilon^{-2} \rceil$ for attaining
$\Psi_\epsilon(x_k) \le \epsilon^2$. -/
noncomputable def outerIterBound (βBar PBar PUnder ε : ℝ) : ℕ :=
  ⌈2 * βBar * (PBar - PUnder) / ε ^ 2⌉₊

theorem outerIterBound_def (βBar PBar PUnder ε : ℝ) :
    outerIterBound βBar PBar PUnder ε = ⌈2 * βBar * (PBar - PUnder) / ε ^ 2⌉₊ := rfl

@[simp, grind =] theorem outerIterBound_apply (βBar PBar PUnder ε : ℝ) :
    outerIterBound βBar PBar PUnder ε = ⌈2 * βBar * (PBar - PUnder) / ε ^ 2⌉₊ := rfl

private lemma step_decrease_gt_of_sq_lt_critMeasure
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ βUnder ε : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hqlp : IsQLPSequence f F q ρ βUnder x β)
    (hβ_bdd : BddAbove (Set.range fun k : ℕ ↦ β (k + 1))) (hε : 0 < ε) {k : ℕ}
    (hgt : ε ^ 2 < critMeasure f F q ρ ε (x k)) :
    ε ^ 2 / (2 * barBeta β) < penaltyFun f F q ρ (x k) - penaltyFun f F q ρ (x (k + 1)) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hβBar_one : 1 ≤ barBeta β := one_le_barBeta hqlp hβ_bdd
  have hβBar_pos : 0 < barBeta β := zero_lt_one.trans_le hβBar_one
  have hβk_pos : 0 < β (k + 1) := hqlp.beta_pos k
  have hβk_le : β (k + 1) ≤ barBeta β := le_barBeta hβ_bdd k
  have hψ_pos : 0 < critMeasure f F q ρ ε (x k) := hε2.trans hgt
  have hdiv1 : 1 / barBeta β ≤ critMeasure f F q ρ ε (x k) / (barBeta β * ε ^ 2) := by
    have h1 : ε ^ 2 / (barBeta β * ε ^ 2) ≤ critMeasure f F q ρ ε (x k) / (barBeta β * ε ^ 2) :=
      div_le_div_of_nonneg_right hgt.le (mul_pos hβBar_pos hε2).le
    have h2 : ε ^ 2 / (barBeta β * ε ^ 2) = 1 / barBeta β := by
      field_simp [hβBar_pos.ne', hε2.ne']
    linarith
  have hdiv2 : critMeasure f F q ρ ε (x k) / (barBeta β * ε ^ 2) ≤
      critMeasure f F q ρ ε (x k) / (β (k + 1) * ε ^ 2) :=
    div_le_div_of_nonneg_left hψ_pos.le (mul_pos hβk_pos hε2)
      (mul_le_mul_of_nonneg_right hβk_le hε2.le)
  have hmin_ge : 1 / barBeta β ≤
      min 1 (critMeasure f F q ρ ε (x k) / (β (k + 1) * ε ^ 2)) :=
    le_min ((div_le_one hβBar_pos).mpr hβBar_one) (hdiv1.trans hdiv2)
  have hstrict : ε ^ 2 / (2 * barBeta β) <
      (1 / 2 : ℝ) * min 1 (critMeasure f F q ρ ε (x k) / (β (k + 1) * ε ^ 2)) *
        critMeasure f F q ρ ε (x k) := by
    calc ε ^ 2 / (2 * barBeta β)
        = (1 / 2 : ℝ) * (1 / barBeta β) * ε ^ 2 := by field_simp [hβBar_pos.ne']
      _ < (1 / 2 : ℝ) * (1 / barBeta β) * critMeasure f F q ρ ε (x k) :=
          mul_lt_mul_of_pos_left hgt (mul_pos (by norm_num) (one_div_pos.mpr hβBar_pos))
      _ ≤ (1 / 2 : ℝ) * min 1 (critMeasure f F q ρ ε (x k) / (β (k + 1) * ε ^ 2)) *
            critMeasure f F q ρ ε (x k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin_ge (by norm_num)) hψ_pos.le
  exact hstrict.trans_le ((hqlp.half_min_mul_critMeasure_le_pseudoCritMeasure hq hε k).trans
    (hqlp.pseudoCritMeasure_le_sub k))

/-- Finite-count bound: along any qLP sequence satisfying the standing compact-sublevel,
unit-violation, penalty-threshold, initial-violation, and bounded-regularization assumptions, any
finite set of iteration indices with $\Psi_\epsilon(x_k) > \epsilon^2$ has cardinality at most
`outerIterBound (barBeta β) (barP αBar c₀) (penaltyInf f F q ρ₀) ε`. -/
theorem card_gt_sq_le_outerIterBound
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ₀ ρ αBar c₀ βUnder ε : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hsub : HasCompactSublevels f)
    (hbnd : BoundedOnUnitViolation f F αBar) (hρ : PenaltyLowerBound q ρ₀ ρ)
    (hinit : InitViolationBound F q ρ c₀ (x 0)) (hqlp : IsQLPSequence f F q ρ βUnder x β)
    (hβ_bdd : BddAbove (Set.range fun k : ℕ ↦ β (k + 1))) (hε : ε ∈ Set.Ioc 0 1)
    (s : Finset ℕ) (hs_gt : ∀ k ∈ s, ε ^ 2 < critMeasure f F q ρ ε (x k)) :
    s.card ≤ outerIterBound (barBeta β) (barP αBar c₀) (penaltyInf f F q ρ₀) ε := by
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · exact Nat.zero_le _
  · have hq_pos : 0 < q := zero_lt_one.trans hq.1
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε.1
    have hβBar_pos : 0 < barBeta β := zero_lt_one.trans_le (one_le_barBeta hqlp hβ_bdd)
    let M : ℕ := s.max' hs_ne
    have hs_sub : s ⊆ Finset.range (M + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (s.le_max' k hk))
    have hstep_nn : ∀ k ∈ Finset.range (M + 1),
        0 ≤ penaltyFun f F q ρ (x k) - penaltyFun f F q ρ (x (k + 1)) := fun k _ ↦
      sub_nonneg.mpr (hqlp.antitone_penaltyFun hq.1 (Nat.le_succ k))
    have hsum_gt : (s.card : ℝ) * (ε ^ 2 / (2 * barBeta β)) <
        ∑ k ∈ s, (penaltyFun f F q ρ (x k) - penaltyFun f F q ρ (x (k + 1))) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_lt_sum_of_nonempty hs_ne fun k hk ↦
          step_decrease_gt_of_sq_lt_critMeasure hq hqlp hβ_bdd hε.1 (hs_gt k hk)
    have hsum_sub : ∑ k ∈ s, (penaltyFun f F q ρ (x k) - penaltyFun f F q ρ (x (k + 1))) ≤
        ∑ k ∈ Finset.range (M + 1),
          (penaltyFun f F q ρ (x k) - penaltyFun f F q ρ (x (k + 1))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun k hk _ ↦ hstep_nn k hk
    have htele : ∑ k ∈ Finset.range (M + 1),
        (penaltyFun f F q ρ (x k) - penaltyFun f F q ρ (x (k + 1))) =
        penaltyFun f F q ρ (x 0) - penaltyFun f F q ρ (x (M + 1)) := by
      simpa using Finset.sum_range_sub' (fun k ↦ penaltyFun f F q ρ (x k)) (M + 1)
    have hP0 : penaltyFun f F q ρ (x 0) ≤ barP αBar c₀ :=
      penaltyFun_le_barP_of_initViolationBound hq hqlp.rho_pos hbnd hinit
    have hPM : penaltyInf f F q ρ₀ ≤ penaltyFun f F q ρ (x (M + 1)) :=
      (penaltyInf_mono_rho hρ.rho0_nonneg (hρ.rho0_le hq_pos.le) hq_pos hsub).trans
        (penaltyInf_le hsub hqlp.rho_pos.le hq_pos (x (M + 1)))
    have htot : (s.card : ℝ) * (ε ^ 2 / (2 * barBeta β)) <
        barP αBar c₀ - penaltyInf f F q ρ₀ := by linarith
    have hcard_lt : (s.card : ℝ) <
        2 * barBeta β * (barP αBar c₀ - penaltyInf f F q ρ₀) / ε ^ 2 := by
      have h1 : (s.card : ℝ) * ε ^ 2 <
          2 * barBeta β * (barP αBar c₀ - penaltyInf f F q ρ₀) := by
        have hmul := mul_lt_mul_of_pos_right htot (mul_pos two_pos hβBar_pos)
        have hsimpl : (s.card : ℝ) * (ε ^ 2 / (2 * barBeta β)) * (2 * barBeta β) =
            (s.card : ℝ) * ε ^ 2 := by field_simp [hβBar_pos.ne']
        linarith
      exact (lt_div_iff₀ hε2).mpr h1
    rw [outerIterBound_apply]
    exact Nat.le_of_lt (Nat.cast_lt.mp (hcard_lt.trans_le (Nat.le_ceil _)))

/-- Existence of an iterate $k \le \lceil 2 \bar{\beta} (\bar{P} - \underline{P}) \epsilon^{-2}
\rceil$ satisfying $\Psi_\epsilon(x_k) \le \epsilon^2$ for any tolerance $\epsilon \in (0, 1]$. -/
theorem exists_le_outerIterBound_critMeasure_le_sq
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ₀ ρ αBar c₀ βUnder ε : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hsub : HasCompactSublevels f)
    (hbnd : BoundedOnUnitViolation f F αBar) (hρ : PenaltyLowerBound q ρ₀ ρ)
    (hinit : InitViolationBound F q ρ c₀ (x 0)) (hqlp : IsQLPSequence f F q ρ βUnder x β)
    (hβ_bdd : BddAbove (Set.range fun k : ℕ ↦ β (k + 1))) (hε : ε ∈ Set.Ioc 0 1) :
    ∃ k ≤ outerIterBound (barBeta β) (barP αBar c₀) (penaltyInf f F q ρ₀) ε,
      critMeasure f F q ρ ε (x k) ≤ ε ^ 2 := by
  let K := outerIterBound (barBeta β) (barP αBar c₀) (penaltyInf f F q ρ₀) ε
  by_contra! hnot
  have hcard := card_gt_sq_le_outerIterBound hq hsub hbnd hρ hinit hqlp hβ_bdd hε
    (Finset.range (K + 1)) fun k hk ↦ hnot k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [Finset.card_range] at hcard
  exact Nat.not_succ_le_self K hcard

private lemma max_repairedBarBetaBound_le_add_mul_rpow (m : ℕ) {q βUnder μ Lf LF PBar fInf : ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hβUnder : 1 ≤ βUnder) (hμ : 0 ≤ μ) (hLF : 0 ≤ LF) :
    ∃ B₀ ≥ 0, ∃ B₁ > 0, ∀ {ρ : ℝ}, 0 ≤ ρ → 0 ≤ PBar - fInf →
      max βUnder (repairedBarBetaBound m q ρ μ Lf LF PBar fInf) ≤ B₀ + B₁ * ρ ^ (1 / q) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  let G : ℝ := max 0 (PBar - fInf)
  let K_m : ℝ := (3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q)) ^ (1 / q) *
    q ^ ((q - 1) / q) * LF * G ^ ((q - 1) / q)
  have hKm_nn : 0 ≤ K_m := by
    have hbase : 0 ≤ 3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
        (Real.rpow_nonneg zero_le_two _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hbase _)
      (Real.rpow_nonneg hq_pos.le _)) hLF) (Real.rpow_nonneg (le_max_left 0 _) _)
  let B₀ : ℝ := βUnder + μ * max 0 Lf
  let B₁ : ℝ := μ * K_m + 1
  have hB₀ : 0 ≤ B₀ := add_nonneg (zero_le_one.trans hβUnder) (mul_nonneg hμ (le_max_left 0 Lf))
  have hB₁ : 0 < B₁ := add_pos_of_nonneg_of_pos (mul_nonneg hμ hKm_nn) zero_lt_one
  refine ⟨B₀, hB₀, B₁, hB₁, fun {ρ} hρ hgap ↦ max_le ?_ ?_⟩
  · have h1 : βUnder ≤ B₀ := by dsimp only [B₀]; linarith [mul_nonneg hμ (le_max_left 0 Lf)]
    exact h1.trans (le_add_of_nonneg_right (mul_nonneg hB₁.le (Real.rpow_nonneg hρ _)))
  · have hρ_rpow : 0 ≤ ρ ^ (1 / q) := Real.rpow_nonneg hρ _
    have hG_eq : PBar - fInf = G := (max_eq_right hgap).symm
    rw [repairedBarBetaBound_apply, repairedBetaThreshold_apply, hG_eq]
    have hexp : μ * (Lf + (3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q)) ^ (1 / q) *
        q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * G ^ ((q - 1) / q)) =
        μ * Lf + (μ * K_m) * ρ ^ (1 / q) := by dsimp only [K_m]; ring
    rw [hexp]
    have hLf_le : μ * Lf ≤ B₀ := by
      have hm : μ * Lf ≤ μ * max 0 Lf := mul_le_mul_of_nonneg_left (le_max_right 0 Lf) hμ
      dsimp only [B₀]; linarith
    have hKm_le : (μ * K_m) * ρ ^ (1 / q) ≤ B₁ * ρ ^ (1 / q) :=
      mul_le_mul_of_nonneg_right (by dsimp only [B₁]; linarith) hρ_rpow
    linarith

/-- Adaptive backtracking outer iteration bound: when each $\beta_{k+1}$ satisfies the adaptive
backtracking bound with $\underline{\beta} \ge 1$ and $\mu \ge 0$, there exist constants
$C_0 \ge 0$ and $C_1 > 0$ uniform over all $\epsilon \in (0, 1]$, $\rho$, $x$, and $\beta$ such
that an iterate $k \le \mathrm{outerIterBound}(\bar{\beta}, \bar{P}, \underline{P}, \epsilon)$
satisfies $(k : \mathbb{R}) \le (C_0 + C_1 \rho^{1 / q}) / \epsilon^2$ and
$\Psi_\epsilon(x_k) \le \epsilon^2$. -/
theorem exists_le_outerIterBound_critMeasure_le_sq_of_backtracking
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q LF βUnder μ : ℝ} (hq : q ∈ Set.Ioc 1 2) (hLF : 0 ≤ LF)
    (hsub : HasCompactSublevels f) (hβUnder : 1 ≤ βUnder) (hμ : 0 ≤ μ)
    (Lf αBar c₀ ρ₀ : ℝ) :
    ∃ C₀ ≥ 0, ∃ C₁ > 0,
      ∀ {ε ρ : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ},
        ε ∈ Set.Ioc 0 1 →
        PenaltyLowerBound q ρ₀ ρ →
        BoundedOnUnitViolation f F αBar →
        InitViolationBound F q ρ c₀ (x 0) →
        IsQLPSequence f F q ρ βUnder x β →
        (∀ k, β (k + 1) ≤ max βUnder
          (repairedBarBetaBound m q ρ μ Lf LF (penaltyFun f F q ρ (x k)) (objInf f))) →
        ∃ k ≤ outerIterBound (barBeta β) (barP αBar c₀) (penaltyInf f F q ρ₀) ε,
          (k : ℝ) ≤ (C₀ + C₁ * ρ ^ (1 / q)) / ε ^ 2 ∧
          critMeasure f F q ρ ε (x k) ≤ ε ^ 2 := by
  obtain ⟨B₀, hB₀, B₁, hB₁, hB⟩ :=
    max_repairedBarBetaBound_le_add_mul_rpow m (PBar := barP αBar c₀) (fInf := objInf f) (Lf := Lf)
      hq hβUnder hμ hLF
  let ΔP : ℝ := max 0 (barP αBar c₀ - penaltyInf f F q ρ₀)
  have hΔP_nn : 0 ≤ ΔP := le_max_left 0 _
  let C₀ : ℝ := 2 * B₀ * ΔP + 1
  let C₁ : ℝ := 2 * B₁ * ΔP + 1
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 < C₁ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg zero_le_two hB₁.le) hΔP_nn) zero_lt_one
  refine ⟨C₀, hC₀, C₁, hC₁, fun {ε ρ x β} hε hρ hbnd hinit hqlp hbt ↦ ?_⟩
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  obtain ⟨hβ_bdd, hβ_max⟩ :=
    barBeta_le_max_repairedBarBetaBound hq hμ hLF hsub hbnd hinit hqlp hbt
  obtain ⟨k, hk_bound, hψ_k⟩ :=
    exists_le_outerIterBound_critMeasure_le_sq hq hsub hbnd hρ hinit hqlp hβ_bdd hε
  refine ⟨k, hk_bound, ?_, hψ_k⟩
  have hf_barP : objInf f ≤ barP αBar c₀ :=
    (objInf_le hsub (x 0)).trans ((le_penaltyFun f F (x 0) hqlp.rho_pos.le hq_pos).trans
      (penaltyFun_le_barP_of_initViolationBound hq hqlp.rho_pos hbnd hinit))
  have hβBar_le : barBeta β ≤ B₀ + B₁ * ρ ^ (1 / q) :=
    hβ_max.trans (hB hqlp.rho_pos.le (sub_nonneg.mpr hf_barP))
  have hgap_nn : 0 ≤ barP αBar c₀ - penaltyInf f F q ρ₀ := by
    have h := penaltyInf_add_violation_le_barP hq hsub hbnd hinit hρ
    have hviol_nn : 0 ≤ (ρ / (q + 1)) * lqNormPow q (F (x 0)) :=
      mul_nonneg (div_nonneg hqlp.rho_pos.le (by linarith)) (lqNormPow_nonneg q _)
    linarith
  have hΔP_eq : barP αBar c₀ - penaltyInf f F q ρ₀ = ΔP := (max_eq_right hgap_nn).symm
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε.1
  have hone_le : 1 ≤ 1 / ε ^ 2 := (one_le_div hε2_pos).mpr (by nlinarith [hε.1, hε.2])
  have hβBar_pos : 0 < barBeta β := zero_lt_one.trans_le (one_le_barBeta hqlp hβ_bdd)
  have hquot_nn : 0 ≤ 2 * barBeta β * ΔP / ε ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hβBar_pos.le) hΔP_nn) hε2_pos.le
  have hk_ceil : (k : ℝ) ≤ 2 * barBeta β * ΔP / ε ^ 2 + 1 := by
    have h1 : (k : ℝ) ≤ (outerIterBound (barBeta β) (barP αBar c₀) (penaltyInf f F q ρ₀) ε : ℝ) :=
      Nat.cast_le.mpr hk_bound
    rw [outerIterBound_apply, hΔP_eq] at h1
    exact h1.trans (Nat.ceil_lt_add_one hquot_nn).le
  have hρ_rpow : 0 ≤ ρ ^ (1 / q) := Real.rpow_nonneg hqlp.rho_pos.le _
  have hnum_le : 2 * barBeta β * ΔP ≤ 2 * (B₀ + B₁ * ρ ^ (1 / q)) * ΔP :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβBar_le zero_le_two) hΔP_nn
  have hnum_le2 : 2 * (B₀ + B₁ * ρ ^ (1 / q)) * ΔP + 1 ≤ C₀ + C₁ * ρ ^ (1 / q) := by
    dsimp only [C₀, C₁]; linarith
  calc (k : ℝ)
      ≤ 2 * barBeta β * ΔP / ε ^ 2 + 1 := hk_ceil
    _ ≤ 2 * (B₀ + B₁ * ρ ^ (1 / q)) * ΔP / ε ^ 2 + 1 / ε ^ 2 :=
        add_le_add (div_le_div_of_nonneg_right hnum_le hε2_pos.le) hone_le
    _ = (2 * (B₀ + B₁ * ρ ^ (1 / q)) * ΔP + 1) / ε ^ 2 := (add_div _ _ _).symm
    _ ≤ (C₀ + C₁ * ρ ^ (1 / q)) / ε ^ 2 := div_le_div_of_nonneg_right hnum_le2 hε2_pos.le

end OuterIterationBound

/-! ### 3. Approximate KKT Stationarity, Feasibility Recovery, and Outer Rate -/

section GlobalConvergenceRates

variable {n m : ℕ}

private lemma inner_gradient_sub_nonneg_of_isMinOn_convex
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ y g : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ C) (hy : y ∈ C) (hmin : IsMinOn φ C x₀) (hgrad : HasGradientAt φ g x₀) :
    0 ≤ ⟪g, y - x₀⟫_ℝ := by
  let ψ : ℝ → ℝ := fun t ↦ φ (x₀ + t • (y - x₀))
  have hat : x₀ + (0 : ℝ) • (y - x₀) = x₀ := by simp
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • (y - x₀)) (y - x₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x₀)).const_add x₀
  have hgrad' : HasFDerivAt φ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g)
      (x₀ + (0 : ℝ) • (y - x₀)) := hat.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hgrad
  have hderiv : HasDerivAt ψ ⟪g, y - x₀⟫_ℝ 0 := by
    simpa [ψ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hgrad'.comp_hasDerivAt (0 : ℝ) hline
  by_contra hneg
  push Not at hneg
  let δ : ℝ := -⟪g, y - x₀⟫_ℝ
  have hδ : 0 < δ := neg_pos.mpr hneg
  have htend := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto.mp hderiv) (δ / 2) (half_pos hδ)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp htend
  let t : ℝ := min (r / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hr_pos) (by norm_num)
  have ht_lt_r : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have ht_le_one : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hbound := hr ht_lt_r
  simp only [sub_zero, Real.norm_eq_abs, dist_zero_right, smul_eq_mul] at hbound
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg t)) (abs_nonneg _)),
    abs_of_pos ht_pos] at hbound
  have hbound' : |ψ t - ψ 0 - t * ⟪g, y - x₀⟫_ℝ| < t * (δ / 2) := by
    have hmul := mul_lt_mul_of_pos_left hbound ht_pos
    rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
  have hmem : x₀ + t • (y - x₀) ∈ C := by
    rw [show x₀ + t • (y - x₀) = (1 - t) • x₀ + t • y by
      rw [sub_smul, one_smul, smul_sub]; abel]
    exact hC hx₀ hy (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
  have hge : ψ 0 ≤ ψ t := by
    dsimp only [ψ]; rw [hat]; exact (isMinOn_iff.mp hmin) _ hmem
  have hlt : ψ t - ψ 0 < -t * (δ / 2) := by
    have h1 := (abs_lt.mp hbound').2
    dsimp only [δ] at h1 ⊢; linarith
  linarith [mul_pos ht_pos (half_pos hδ)]

/-- Dual multiplier stationarity bound at a ball-constrained linearized penalty minimizer: if
$\Psi_\epsilon(x_k) \le \epsilon^2$ and $s^* \in \overline{B}(0, \epsilon)$ minimizes
$s \mapsto \bar{\mathcal{P}}^q_\rho(x_k + s; x_k)$ on $\overline{B}(0, \epsilon)$, then the
multiplier $\lambda_k = \rho \, \mathrm{sign}(F(x_k) + D F(x_k) s^*) \circ
|F(x_k) + D F(x_k) s^*|^{q - 1}$ satisfies
$\|\nabla f(x_k) + D F(x_k)^* \lambda_k\| \le \epsilon$. -/
theorem norm_gradient_add_adjoint_le_of_isMinOn_closedBall
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ ε : ℝ} {xk sStar : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ Set.Ioc 1 2) (hρ : 0 ≤ ρ) (hε : 0 < ε)
    (hψ : critMeasure f F q ρ ε xk ≤ ε ^ 2)
    (hs_mem : sStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε)
    (hs_min : IsMinOn (fun s ↦ linPenaltyModel f F q ρ (xk + s) xk)
      (Metric.closedBall 0 ε) sStar) :
    ‖gradient f xk +
      (fderiv ℝ F xk).adjoint (ρ • signedPowVec (q - 1) (F xk + fderiv ℝ F xk sStar))‖ ≤ ε := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  let lam : EuclideanSpace ℝ (Fin m) :=
    ρ • signedPowVec (q - 1) (F xk + fderiv ℝ F xk sStar)
  let g : EuclideanSpace ℝ (Fin n) := gradient f xk + (fderiv ℝ F xk).adjoint lam
  change ‖g‖ ≤ ε
  by_cases hg : g = 0
  · rw [hg, norm_zero]; exact hε.le
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hlinCon : linCon F (xk + sStar) xk = F xk + fderiv ℝ F xk sStar := by
      rw [linCon_apply, add_sub_cancel_left]
    have hgrad : HasGradientAt (fun y ↦ linPenaltyModel f F q ρ y xk) g (xk + sStar) := by
      simpa only [g, lam, hlinCon] using
        hasGradientAt_linPenaltyModel f F hq.1 ρ (xk + sStar) xk
    have hx0_mem : xk + sStar ∈ Metric.closedBall xk ε := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hs_mem
    have hx0_min : IsMinOn (fun y ↦ linPenaltyModel f F q ρ y xk)
        (Metric.closedBall xk ε) (xk + sStar) := by
      rw [isMinOn_iff]; intro y hy
      have hy_sub : y - xk ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      have h := (isMinOn_iff.mp hs_min) (y - xk) hy_sub
      simpa only [add_sub_cancel] using h
    let z : EuclideanSpace ℝ (Fin n) := xk - (ε / ‖g‖) • g
    have hz_mem : z ∈ Metric.closedBall xk ε := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : z - xk = -(ε / ‖g‖) • g := by dsimp only [z]; rw [neg_smul]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hε hg_pos),
        div_mul_cancel₀ _ hg_pos.ne']
    have hopt := inner_gradient_sub_nonneg_of_isMinOn_convex (convex_closedBall xk ε)
      hx0_mem hz_mem hx0_min hgrad
    have hinner_z : ⟪g, z - (xk + sStar)⟫_ℝ = -ε * ‖g‖ - ⟪g, sStar⟫_ℝ := by
      have hdiff : z - (xk + sStar) = -(ε / ‖g‖) • g - sStar := by
        dsimp only [z]; rw [neg_smul]; abel
      rw [hdiff, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hg_pos.ne']
    rw [hinner_z] at hopt
    have hsupp := linPenaltyModel_ge_add_inner_gradient f F hq.1 hρ (xk + sStar) xk xk
    rw [hgrad.gradient, show xk - (xk + sStar) = -sStar by abel, inner_neg_right,
      linPenaltyModel_self] at hsupp
    have hcrit := le_linPenaltyModel_sub_critMeasure f F hq_pos ρ xk hx0_mem
    have hmul_le : ε * ‖g‖ ≤ ε ^ 2 := by linarith
    nlinarith

/-- Specialization of `norm_gradient_add_adjoint_le_of_isMinOn_closedBall` for $\epsilon \in
(0, 1]$. -/
theorem norm_gradient_add_adjoint_le_of_isMinOn_closedBall_of_mem_Ioc
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ ε : ℝ} {xk sStar : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ Set.Ioc 1 2) (hρ : 0 ≤ ρ) (hε : ε ∈ Set.Ioc 0 1)
    (hψ : critMeasure f F q ρ ε xk ≤ ε ^ 2)
    (hs_mem : sStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε)
    (hs_min : IsMinOn (fun s ↦ linPenaltyModel f F q ρ (xk + s) xk)
      (Metric.closedBall 0 ε) sStar) :
    ‖gradient f xk +
      (fderiv ℝ F xk).adjoint (ρ • signedPowVec (q - 1) (F xk + fderiv ℝ F xk sStar))‖ ≤ ε :=
  norm_gradient_add_adjoint_le_of_isMinOn_closedBall hq hρ hε.1 hψ hs_mem hs_min

/-- Existence of a Lagrange multiplier $\lambda_k$ achieving the KKT stationarity residual
$\|\nabla f(x_k) + D F(x_k)^* \lambda_k\| \le \epsilon$ whenever $\Psi_\epsilon(x_k) \le
\epsilon^2$. -/
theorem exists_lagrange_residual_le_of_critMeasure_le_sq
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ ε : ℝ} {xk : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ Set.Ioc 1 2) (hρ : 0 ≤ ρ) (hε : 0 < ε)
    (hψ : critMeasure f F q ρ ε xk ≤ ε ^ 2) :
    ∃ lam : EuclideanSpace ℝ (Fin m),
      ‖gradient f xk + (fderiv ℝ F xk).adjoint lam‖ ≤ ε := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  obtain ⟨yStar, hyStar, hy_min, _⟩ :=
    exists_isMinOn_linPenaltyModel_closedBall f F hq_pos ρ hε.le xk
  let sStar : EuclideanSpace ℝ (Fin n) := yStar - xk
  have hs_mem : sStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε := by
    simpa [sStar, Metric.mem_closedBall, dist_eq_norm] using hyStar
  have hs_min : IsMinOn (fun s ↦ linPenaltyModel f F q ρ (xk + s) xk)
      (Metric.closedBall 0 ε) sStar := by
    rw [isMinOn_iff]; intro s hs
    have hx_s : xk + s ∈ Metric.closedBall xk ε := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    simpa only [sStar, add_sub_cancel] using (isMinOn_iff.mp hy_min) (xk + s) hx_s
  exact ⟨ρ • signedPowVec (q - 1) (F xk + fderiv ℝ F xk sStar),
    norm_gradient_add_adjoint_le_of_isMinOn_closedBall hq hρ hε hψ hs_mem hs_min⟩

theorem exists_lagrange_residual_le_of_critMeasure_le_sq_of_mem_Ioc
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ ε : ℝ} {xk : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ Set.Ioc 1 2) (hρ : 0 ≤ ρ) (hε : ε ∈ Set.Ioc 0 1)
    (hψ : critMeasure f F q ρ ε xk ≤ ε ^ 2) :
    ∃ lam : EuclideanSpace ℝ (Fin m),
      ‖gradient f xk + (fderiv ℝ F xk).adjoint lam‖ ≤ ε :=
  exists_lagrange_residual_le_of_critMeasure_le_sq hq hρ hε.1 hψ

/-- Uniform $\epsilon$-first-order optimality from $\Psi_\epsilon(x_k) \le \epsilon^2$ on an
arbitrary compact set $S$ (without convexity of $S$): under `HasLocalSmoothLICQOn` on $S$, there
exists $\kappa_2 > 0$ depending only on $(f, F, S, M_f, M_F, q, c_1)$ (universal over all
$\epsilon \in (0, 1]$, $\rho \ge c_1 / \epsilon^{q - 1}$, and $x_k \in S$) such that
$\Psi_\epsilon(x_k) \le \epsilon^2$ implies `IsEpsFirstOrderSolWith f F 1 κ₂ ε xk`. -/
theorem isEpsFirstOrderSolWith_of_critMeasure_le_sq
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {Mf MF Lf LF q c₁ : ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hF : ContDiff ℝ 1 F) (hS : IsCompact S)
    (hA2 : HasLocalSmoothLICQOn f F S Mf MF Lf LF) (hc₁ : 0 < c₁) :
    ∃ κ₂ > 0, ∀ {ε ρ : ℝ} {xk : EuclideanSpace ℝ (Fin n)},
      ε ∈ Set.Ioc 0 1 → c₁ / ε ^ (q - 1) ≤ ρ → xk ∈ S →
      critMeasure f F q ρ ε xk ≤ ε ^ 2 →
      IsEpsFirstOrderSolWith f F 1 κ₂ ε xk := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq.1
  obtain ⟨hMf_pos, hMF_pos, _, _, hgrad_le, _, hfderiv_le, _, hlicq⟩ :=
    (hasLocalSmoothLICQOn_iff f F S Mf MF Lf LF).mp hA2
  obtain ⟨σ, hσ_pos, hσ_lb⟩ := exists_pos_adjoint_lower_bound_of_hasLICQ hS hF hlicq
  let κ₂ : ℝ := ((1 + Mf) / (σ * c₁)) ^ (1 / (q - 1)) + MF
  have hbase_nn : 0 ≤ (1 + Mf) / (σ * c₁) :=
    div_nonneg (by linarith) (mul_pos hσ_pos hc₁).le
  have hκ₂_pos : 0 < κ₂ :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg hbase_nn _) hMF_pos
  refine ⟨κ₂, hκ₂_pos, fun {ε ρ xk} hε hρ_lb hxk hψ ↦ ?_⟩
  have hε_rpow_pos : 0 < ε ^ (q - 1) := Real.rpow_pos_of_pos hε.1 _
  have hρ_pos : 0 < ρ := (div_pos hc₁ hε_rpow_pos).trans_le hρ_lb
  obtain ⟨yStar, hyStar, hy_min, _⟩ :=
    exists_isMinOn_linPenaltyModel_closedBall f F hq_pos ρ hε.1.le xk
  let sStar : EuclideanSpace ℝ (Fin n) := yStar - xk
  have hs_mem : sStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε := by
    simpa [sStar, Metric.mem_closedBall, dist_eq_norm] using hyStar
  have hs_norm : ‖sStar‖ ≤ ε := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hs_mem
  have hs_min : IsMinOn (fun s ↦ linPenaltyModel f F q ρ (xk + s) xk)
      (Metric.closedBall 0 ε) sStar := by
    rw [isMinOn_iff]; intro s hs
    have hx_s : xk + s ∈ Metric.closedBall xk ε := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    simpa only [sStar, add_sub_cancel] using (isMinOn_iff.mp hy_min) (xk + s) hx_s
  let y : EuclideanSpace ℝ (Fin m) := F xk + fderiv ℝ F xk sStar
  let lam : EuclideanSpace ℝ (Fin m) := ρ • signedPowVec (q - 1) y
  have hres : ‖gradient f xk + (fderiv ℝ F xk).adjoint lam‖ ≤ ε :=
    norm_gradient_add_adjoint_le_of_isMinOn_closedBall hq hρ_pos.le hε.1 hψ hs_mem hs_min
  have hlam_le : ‖lam‖ ≤ (1 + Mf) / σ := by
    have hadj_le : ‖(fderiv ℝ F xk).adjoint lam‖ ≤ 1 + Mf := by
      calc ‖(fderiv ℝ F xk).adjoint lam‖
          = ‖(gradient f xk + (fderiv ℝ F xk).adjoint lam) - gradient f xk‖ := by
            congr 1; abel
        _ ≤ ‖gradient f xk + (fderiv ℝ F xk).adjoint lam‖ + ‖gradient f xk‖ :=
            norm_sub_le _ _
        _ ≤ ε + Mf := add_le_add hres (hgrad_le xk hxk)
        _ ≤ 1 + Mf := add_le_add hε.2 le_rfl
    exact (le_div_iff₀' hσ_pos).mpr ((hσ_lb xk hxk lam).trans hadj_le)
  have hy_le : ‖y‖ ≤ ((1 + Mf) / (σ * c₁)) ^ (1 / (q - 1)) * ε := by
    have hrec := (norm_le_div_rpow_of_eq_smul_signedPowVec hq hρ_pos (rfl : lam = _)).1
    have hquot : ‖lam‖ / ρ ≤ ((1 + Mf) / (σ * c₁)) * ε ^ (q - 1) := by
      calc ‖lam‖ / ρ
          ≤ ((1 + Mf) / σ) / (c₁ / ε ^ (q - 1)) :=
            div_le_div₀ (div_nonneg (by linarith) hσ_pos.le) hlam_le
              (div_pos hc₁ hε_rpow_pos) hρ_lb
        _ = ((1 + Mf) / (σ * c₁)) * ε ^ (q - 1) := by
            field_simp [hσ_pos.ne', hc₁.ne', hε_rpow_pos.ne']
    have hrpow := Real.rpow_le_rpow (div_nonneg (norm_nonneg lam) hρ_pos.le) hquot
      (one_div_nonneg.mpr hq1_pos.le)
    have hrhs : (((1 + Mf) / (σ * c₁)) * ε ^ (q - 1)) ^ (1 / (q - 1)) =
        ((1 + Mf) / (σ * c₁)) ^ (1 / (q - 1)) * ε := by
      rw [Real.mul_rpow hbase_nn hε_rpow_pos.le, ← Real.rpow_mul hε.1.le,
        mul_one_div_cancel hq1_pos.ne', Real.rpow_one]
    exact hrec.trans (hrpow.trans_eq hrhs)
  have hFxk_le : ‖F xk‖ ≤ κ₂ * ε := by
    have hJs_le : ‖fderiv ℝ F xk sStar‖ ≤ MF * ε :=
      ((fderiv ℝ F xk).le_opNorm sStar).trans
        ((mul_le_mul_of_nonneg_right (hfderiv_le xk hxk) (norm_nonneg sStar)).trans
          (mul_le_mul_of_nonneg_left hs_norm hMF_pos.le))
    calc ‖F xk‖ = ‖y - fderiv ℝ F xk sStar‖ := by dsimp only [y]; congr 1; abel
      _ ≤ ‖y‖ + ‖fderiv ℝ F xk sStar‖ := norm_sub_le _ _
      _ ≤ ((1 + Mf) / (σ * c₁)) ^ (1 / (q - 1)) * ε + MF * ε := add_le_add hy_le hJs_le
      _ = κ₂ * ε := by dsimp only [κ₂]; ring
  rw [isEpsFirstOrderSolWith_iff, isApproxFirstOrderSolWith_iff]
  exact ⟨zero_lt_one, hκ₂_pos, lam, by simpa only [one_mul] using hres, hFxk_le⟩

private lemma exists_epsFirstOrderSolWith_within_rate_of_barBeta_le
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {Mf MF Lf LF q c₁ c₂ C₀ C₁ : ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hF : ContDiff ℝ 1 F) (hS : IsCompact S)
    (hA2 : HasLocalSmoothLICQOn f F S Mf MF Lf LF) (hsub : HasCompactSublevels f)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁)
    (αBar c₀ ρ₀ : ℝ) :
    ∃ κ₂ > 0, ∃ C_iter > 0,
      ∀ {ε ρ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ},
        ε ∈ Set.Ioc 0 1 →
        PenaltyLowerBound q ρ₀ ρ →
        c₁ / ε ^ (q - 1) ≤ ρ →
        ρ ≤ c₂ / ε ^ (q - 1) →
        BoundedOnUnitViolation f F αBar →
        InitViolationBound F q ρ c₀ (x 0) →
        IsQLPSequence f F q ρ βUnder x β →
        (∀ k, x k ∈ S) →
        BddAbove (Set.range fun k : ℕ ↦ β (k + 1)) →
        barBeta β ≤ C₀ + C₁ * ρ ^ (1 / q) →
        ∃ k : ℕ,
          k ≤ outerIterBound (barBeta β) (barP αBar c₀) (penaltyInf f F q ρ₀) ε ∧
          (k : ℝ) ≤ C_iter / ε ^ (2 + (q - 1) / q) ∧
          IsEpsFirstOrderSolWith f F 1 κ₂ ε (x k) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq.1
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  obtain ⟨κ₂, hκ₂_pos, hκ₂⟩ := isEpsFirstOrderSolWith_of_critMeasure_le_sq hq hF hS hA2 hc₁
  let ΔP : ℝ := max 0 (barP αBar c₀ - penaltyInf f F q ρ₀)
  let B_β : ℝ := C₀ + C₁ * c₂ ^ (1 / q)
  let C_iter : ℝ := 2 * B_β * ΔP + 1
  have hBβ_pos : 0 < B_β :=
    add_pos_of_nonneg_of_pos hC₀ (mul_pos hC₁ (Real.rpow_pos_of_pos hc₂_pos _))
  have hC_pos : 0 < C_iter :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg zero_le_two hBβ_pos.le) (le_max_left 0 _))
      zero_lt_one
  refine ⟨κ₂, hκ₂_pos, C_iter, hC_pos,
    fun {ε ρ βUnder x β} hε hρ hρ_lb hρ_ub hbnd hinit hqlp hxS hβ_bdd hβ_rate ↦ ?_⟩
  obtain ⟨k, hk_bound, hψ_k⟩ :=
    exists_le_outerIterBound_critMeasure_le_sq hq hsub hbnd hρ hinit hqlp hβ_bdd hε
  refine ⟨k, hk_bound, ?_, hκ₂ hε hρ_lb (hxS k) hψ_k⟩
  have hgap_nn : 0 ≤ barP αBar c₀ - penaltyInf f F q ρ₀ := by
    have h := penaltyInf_add_violation_le_barP hq hsub hbnd hinit hρ
    have hviol_nn : 0 ≤ (ρ / (q + 1)) * lqNormPow q (F (x 0)) :=
      mul_nonneg (div_nonneg hqlp.rho_pos.le (by linarith)) (lqNormPow_nonneg q _)
    linarith
  have hΔP_eq : ΔP = barP αBar c₀ - penaltyInf f F q ρ₀ := max_eq_right hgap_nn
  have hβBar_pos : 0 < barBeta β := zero_lt_one.trans_le (one_le_barBeta hqlp hβ_bdd)
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε.1
  have hquot_nn : 0 ≤ 2 * barBeta β * (barP αBar c₀ - penaltyInf f F q ρ₀) / ε ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hβBar_pos.le) hgap_nn) hε2_pos.le
  have hk_ceil : (k : ℝ) ≤
      2 * barBeta β * (barP αBar c₀ - penaltyInf f F q ρ₀) / ε ^ 2 + 1 := by
    have h1 : (k : ℝ) ≤ (outerIterBound (barBeta β) (barP αBar c₀) (penaltyInf f F q ρ₀) ε : ℝ) :=
      Nat.cast_le.mpr hk_bound
    rw [outerIterBound_apply] at h1
    exact h1.trans (Nat.ceil_lt_add_one hquot_nn).le
  have hε_exp1 : 0 < ε ^ ((q - 1) / q) := Real.rpow_pos_of_pos hε.1 _
  have hε_exp1_le : ε ^ ((q - 1) / q) ≤ 1 :=
    Real.rpow_le_one hε.1.le hε.2 (div_pos hq1_pos hq_pos).le
  have hρ_rpow : ρ ^ (1 / q) ≤ c₂ ^ (1 / q) / ε ^ ((q - 1) / q) := by
    have h1 := Real.rpow_le_rpow hqlp.rho_pos.le hρ_ub (one_div_nonneg.mpr hq_pos.le)
    have h2 : (c₂ / ε ^ (q - 1)) ^ (1 / q) = c₂ ^ (1 / q) / ε ^ ((q - 1) / q) := by
      rw [Real.div_rpow hc₂_pos.le (Real.rpow_nonneg hε.1.le _), ← Real.rpow_mul hε.1.le,
        mul_one_div]
    exact h1.trans_eq h2
  have hβBar_ub : barBeta β ≤ B_β / ε ^ ((q - 1) / q) := by
    have hC₀_div : C₀ ≤ C₀ / ε ^ ((q - 1) / q) := by
      simpa only [div_one] using
        div_le_div_of_nonneg_left hC₀ hε_exp1 hε_exp1_le
    have hC₁_div : C₁ * ρ ^ (1 / q) ≤ (C₁ * c₂ ^ (1 / q)) / ε ^ ((q - 1) / q) := by
      have hmul := mul_le_mul_of_nonneg_left hρ_rpow hC₁.le
      rwa [mul_div_assoc'] at hmul
    calc barBeta β ≤ C₀ + C₁ * ρ ^ (1 / q) := hβ_rate
      _ ≤ C₀ / ε ^ ((q - 1) / q) + (C₁ * c₂ ^ (1 / q)) / ε ^ ((q - 1) / q) :=
          add_le_add hC₀_div hC₁_div
      _ = B_β / ε ^ ((q - 1) / q) := by dsimp only [B_β]; ring
  have hε_tot_pos : 0 < ε ^ (2 + (q - 1) / q) := Real.rpow_pos_of_pos hε.1 _
  have hε_tot_eq : ε ^ (2 + (q - 1) / q) = ε ^ 2 * ε ^ ((q - 1) / q) := by
    rw [Real.rpow_add hε.1, Real.rpow_two]
  have hε_tot_le_one : ε ^ (2 + (q - 1) / q) ≤ 1 :=
    Real.rpow_le_one hε.1.le hε.2 (by positivity)
  have hone_le : 1 ≤ 1 / ε ^ (2 + (q - 1) / q) := (one_le_div hε_tot_pos).mpr hε_tot_le_one
  have hmain_le : 2 * barBeta β * (barP αBar c₀ - penaltyInf f F q ρ₀) / ε ^ 2 ≤
      (2 * B_β * ΔP) / ε ^ (2 + (q - 1) / q) := by
    rw [← hΔP_eq, hε_tot_eq]
    have hΔP_nn : 0 ≤ ΔP := le_max_left 0 _
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hβBar_ub zero_le_two) hΔP_nn
    have hdiv := div_le_div_of_nonneg_right hmul hε2_pos.le
    calc 2 * barBeta β * ΔP / ε ^ 2
        ≤ 2 * (B_β / ε ^ ((q - 1) / q)) * ΔP / ε ^ 2 := hdiv
      _ = (2 * B_β * ΔP) / (ε ^ 2 * ε ^ ((q - 1) / q)) := by
          field_simp [hε_exp1.ne', hε2_pos.ne']
  calc (k : ℝ)
      ≤ 2 * barBeta β * (barP αBar c₀ - penaltyInf f F q ρ₀) / ε ^ 2 + 1 := hk_ceil
    _ ≤ (2 * B_β * ΔP) / ε ^ (2 + (q - 1) / q) + 1 / ε ^ (2 + (q - 1) / q) :=
        add_le_add hmain_le hone_le
    _ = C_iter / ε ^ (2 + (q - 1) / q) := by dsimp only [C_iter]; ring

/-- Global outer iteration complexity $\mathcal{O}(\epsilon^{-(2 + (q-1)/q)})$ to reach an
$\epsilon$-first-order solution on an arbitrary compact set $S$ under adaptive geometric
backtracking ($\underline{\beta} \ge 1$, $\mu \ge 0$) when
$\rho \in [c_1 / \epsilon^{q - 1}, c_2 / \epsilon^{q - 1}]$, with constants
$\kappa_2, C_{\mathrm{iter}} > 0$ uniform over all $\epsilon \in (0, 1]$, $\rho$, $x$, and
$\beta$. -/
theorem exists_epsFirstOrderSolWith_within_rate
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {Mf MF Lf LF q c₁ c₂ βUnder μ : ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hF : ContDiff ℝ 1 F) (hS : IsCompact S)
    (hA2 : HasLocalSmoothLICQOn f F S Mf MF Lf LF) (hsub : HasCompactSublevels f)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hβUnder : 1 ≤ βUnder) (hμ : 0 ≤ μ)
    (αBar c₀ ρ₀ : ℝ) :
    ∃ κ₂ > 0, ∃ C_iter > 0,
      ∀ {ε ρ : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ},
        ε ∈ Set.Ioc 0 1 →
        PenaltyLowerBound q ρ₀ ρ →
        c₁ / ε ^ (q - 1) ≤ ρ →
        ρ ≤ c₂ / ε ^ (q - 1) →
        BoundedOnUnitViolation f F αBar →
        InitViolationBound F q ρ c₀ (x 0) →
        IsQLPSequence f F q ρ βUnder x β →
        (∀ k, x k ∈ S) →
        (∀ k, β (k + 1) ≤ max βUnder
          (repairedBarBetaBound m q ρ μ Lf LF (penaltyFun f F q ρ (x k)) (objInf f))) →
        ∃ k : ℕ,
          k ≤ outerIterBound (barBeta β) (barP αBar c₀) (penaltyInf f F q ρ₀) ε ∧
          (k : ℝ) ≤ C_iter / ε ^ (2 + (q - 1) / q) ∧
          IsEpsFirstOrderSolWith f F 1 κ₂ ε (x k) := by
  have hLF_pos : 0 < LF := ((hasLocalSmoothLICQOn_iff f F S Mf MF Lf LF).mp hA2).2.2.2.1
  obtain ⟨C₀, hC₀, C₁, hC₁, hB⟩ :=
    max_repairedBarBetaBound_le_add_mul_rpow m (PBar := barP αBar c₀) (fInf := objInf f) (Lf := Lf)
      hq hβUnder hμ hLF_pos.le
  obtain ⟨κ₂, hκ₂, C_iter, hC_iter, hrate⟩ :=
    exists_epsFirstOrderSolWith_within_rate_of_barBeta_le hq hF hS hA2 hsub hc₁ hc₂ hC₀ hC₁
      αBar c₀ ρ₀
  refine ⟨κ₂, hκ₂, C_iter, hC_iter,
    fun {ε ρ x β} hε hρ hρ_lb hρ_ub hbnd hinit hqlp hxS hbt ↦ ?_⟩
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  obtain ⟨hβ_bdd, hβ_max⟩ :=
    barBeta_le_max_repairedBarBetaBound hq hμ hLF_pos.le hsub hbnd hinit hqlp hbt
  have hf_barP : objInf f ≤ barP αBar c₀ :=
    (objInf_le hsub (x 0)).trans ((le_penaltyFun f F (x 0) hqlp.rho_pos.le hq_pos).trans
      (penaltyFun_le_barP_of_initViolationBound hq hqlp.rho_pos hbnd hinit))
  exact hrate hε hρ hρ_lb hρ_ub hbnd hinit hqlp hxS hβ_bdd
    (hβ_max.trans (hB hqlp.rho_pos.le (sub_nonneg.mpr hf_barP)))

end GlobalConvergenceRates

/-! ### 4. Complexity Exponents and Geometric Penalty Trial Scheme -/

section ComplexityExponentsAndTrialRho

/-- Outer iteration complexity exponent $2 + \frac{q - 1}{q}$ as a function of $q$. -/
noncomputable def outerRateExp (q : ℝ) : ℝ := 2 + (q - 1) / q

theorem outerRateExp_def (q : ℝ) : outerRateExp q = 2 + (q - 1) / q := rfl

@[simp, grind =] theorem outerRateExp_apply (q : ℝ) : outerRateExp q = 2 + (q - 1) / q := rfl

/-- At $q = 2$, the outer complexity exponent equals $5 / 2 = 2.5$. -/
theorem outerRateExp_two : outerRateExp 2 = 5 / 2 := by
  rw [outerRateExp_apply]; norm_num

/-- As $q \to 1$, the outer complexity exponent converges to $2$. -/
theorem tendsto_outerRateExp_one : Tendsto outerRateExp (𝓝 1) (𝓝 2) := by
  have hcont : ContinuousAt outerRateExp 1 := by
    rw [funext outerRateExp_def]
    exact continuousAt_const.add ((continuousAt_id.sub continuousAt_const).div continuousAt_id
      one_ne_zero)
  simpa [outerRateExp_apply] using hcont.tendsto

/-- Strict monotonicity of `outerRateExp` on $(1, 2]$. -/
theorem strictMonoOn_outerRateExp : StrictMonoOn outerRateExp (Set.Ioc 1 2) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁.1
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans hq₂.1
  have h1 : outerRateExp q₁ = 3 - 1 / q₁ := by
    rw [outerRateExp_apply]; field_simp [hq₁_pos.ne']; ring
  have h2 : outerRateExp q₂ = 3 - 1 / q₂ := by
    rw [outerRateExp_apply]; field_simp [hq₂_pos.ne']; ring
  rw [h1, h2]
  linarith [one_div_lt_one_div_of_lt hq₁_pos hlt]

/-- Combined inner-and-outer total complexity exponent
$2 + \frac{q - 1}{q} + \frac{1}{3 q - 2}$. -/
noncomputable def totalRateExp (q : ℝ) : ℝ := 2 + (q - 1) / q + 1 / (3 * q - 2)

theorem totalRateExp_def (q : ℝ) :
    totalRateExp q = 2 + (q - 1) / q + 1 / (3 * q - 2) := rfl

@[simp, grind =] theorem totalRateExp_apply (q : ℝ) :
    totalRateExp q = 2 + (q - 1) / q + 1 / (3 * q - 2) := rfl

/-- At $q = 2$, the total complexity exponent equals $11 / 4 = 2.75$. -/
theorem totalRateExp_two : totalRateExp 2 = 11 / 4 := by
  rw [totalRateExp_apply]; norm_num

/-- As $q \to 1$, the total complexity exponent converges to $3$. -/
theorem tendsto_totalRateExp_one : Tendsto totalRateExp (𝓝 1) (𝓝 3) := by
  have hcont : ContinuousAt totalRateExp 1 := by
    rw [funext totalRateExp_def]
    exact (continuousAt_const.add
      ((continuousAt_id.sub continuousAt_const).div continuousAt_id one_ne_zero)).add
      (continuousAt_const.div
        ((continuousAt_const.mul continuousAt_id).sub continuousAt_const) (by norm_num))
  have hval : totalRateExp 1 = 3 := by rw [totalRateExp_apply]; norm_num
  have ht := hcont.tendsto
  rwa [hval] at ht

/-- For every $q \in (1, 2]$, the total complexity exponent is strictly less than $3$. -/
theorem totalRateExp_lt_three {q : ℝ} (hq : q ∈ Set.Ioc 1 2) : totalRateExp q < 3 := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have h3q_pos : 0 < 3 * q - 2 := by linarith [hq.1]
  have hdiff : 3 - totalRateExp q = 2 * (q - 1) / (q * (3 * q - 2)) := by
    rw [totalRateExp_apply]; field_simp [hq_pos.ne', h3q_pos.ne']; ring
  have hpos : 0 < 3 - totalRateExp q := by
    rw [hdiff]
    exact div_pos (mul_pos two_pos (sub_pos.mpr hq.1)) (mul_pos hq_pos h3q_pos)
  linarith

/-- Optimal norm parameter $q^* = 1 + \frac{1}{\sqrt{3}}$ minimizing `totalRateExp` on $(1, 2]$. -/
noncomputable def optTotalExpParam : ℝ := 1 + 1 / Real.sqrt 3

theorem optTotalExpParam_def : optTotalExpParam = 1 + 1 / Real.sqrt 3 := rfl

/-- Membership $1 + 1 / \sqrt{3} \in (1, 2]$. -/
theorem optTotalExpParam_mem_Ioc : optTotalExpParam ∈ Set.Ioc 1 2 := by
  rw [optTotalExpParam_def]
  have hs_gt_one : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hs_pos : 0 < Real.sqrt 3 := zero_lt_one.trans hs_gt_one
  refine ⟨by linarith [one_div_pos.mpr hs_pos], ?_⟩
  linarith [(div_le_one hs_pos).mpr hs_gt_one.le]

private lemma totalRateExp_sub_one_add_sqrt_three {q : ℝ} (hq : 1 < q) :
    totalRateExp q - (1 + Real.sqrt 3) =
      ((3 - Real.sqrt 3) * q - 2) ^ 2 / (2 * q * (3 * q - 2)) := by
  have hq_ne : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have h3q_ne : 3 * q - 2 ≠ 0 := by linarith
  have hden_ne : 2 * q * (3 * q - 2) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hq_ne) h3q_ne
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [totalRateExp_apply, eq_div_iff hden_ne]
  have h1 : (q - 1) / q * (2 * q * (3 * q - 2)) = 2 * (q - 1) * (3 * q - 2) := by
    field_simp [hq_ne]
  have h2 : 1 / (3 * q - 2) * (2 * q * (3 * q - 2)) = 2 * q := by
    field_simp [h3q_ne]
  linear_combination h1 + h2 - q ^ 2 * hs2

/-- Exact minimum value `totalRateExp (1 + 1 / √3) = 1 + √3`. -/
theorem totalRateExp_optTotalExpParam :
    totalRateExp optTotalExpParam = 1 + Real.sqrt 3 := by
  have h := totalRateExp_sub_one_add_sqrt_three optTotalExpParam_mem_Ioc.1
  have hs_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnum : (3 - Real.sqrt 3) * optTotalExpParam - 2 = 0 := by
    rw [optTotalExpParam_def]; field_simp
    linear_combination -hs2
  rw [hnum, zero_pow two_ne_zero, zero_div] at h
  linarith

/-- Global optimality of `optTotalExpParam` for `totalRateExp` over $q \in (1, 2]$. -/
theorem le_totalRateExp_of_mem_Ioc {q : ℝ} (hq : q ∈ Set.Ioc 1 2) :
    totalRateExp optTotalExpParam ≤ totalRateExp q := by
  rw [totalRateExp_optTotalExpParam]
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have h3q_pos : 0 < 3 * q - 2 := by linarith [hq.1]
  have h := totalRateExp_sub_one_add_sqrt_three hq.1
  have hnn : 0 ≤ ((3 - Real.sqrt 3) * q - 2) ^ 2 / (2 * q * (3 * q - 2)) :=
    div_nonneg (sq_nonneg _) (mul_pos (mul_pos two_pos hq_pos) h3q_pos).le
  linarith

/-- `optTotalExpParam` is the unique minimizer of `totalRateExp` on $(1, 2]$. -/
theorem totalRateExp_eq_optTotalExpParam_iff {q : ℝ} (hq : q ∈ Set.Ioc 1 2) :
    totalRateExp q = totalRateExp optTotalExpParam ↔ q = optTotalExpParam := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hdiff := totalRateExp_sub_one_add_sqrt_three hq.1
  rw [← totalRateExp_optTotalExpParam, heq, sub_self] at hdiff
  have hden : 0 < 2 * q * (3 * q - 2) :=
    mul_pos (mul_pos two_pos (zero_lt_one.trans hq.1)) (by linarith [hq.1])
  have hnum : (3 - Real.sqrt 3) * q - 2 = 0 :=
    sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiff.symm).resolve_right hden.ne')
  have hs_lt : Real.sqrt 3 < 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hopt : (3 - Real.sqrt 3) * optTotalExpParam - 2 = 0 := by
    rw [optTotalExpParam_def]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    linear_combination -hs2
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs_lt.ne') (by linarith)

/-- Strict optimality `totalRateExp optTotalExpParam < totalRateExp q` for $q \in (1, 2]$ with
$q \ne 1 + 1 / \sqrt{3}$. -/
theorem lt_totalRateExp_of_mem_Ioc_of_ne {q : ℝ} (hq : q ∈ Set.Ioc 1 2)
    (hne : q ≠ optTotalExpParam) :
    totalRateExp optTotalExpParam < totalRateExp q :=
  (le_totalRateExp_of_mem_Ioc hq).lt_of_ne' (mt (totalRateExp_eq_optTotalExpParam_iff hq).mp hne)

/-- Geometric penalty trial sequence $\rho_k = \tau^k \rho_0$ updating the penalty parameter by a
constant factor $\tau > 1$ across outer trial calls. -/
def trialRhoSeq (ρ₀ τ : ℝ) (k : ℕ) : ℝ := τ ^ k * ρ₀

theorem trialRhoSeq_def (ρ₀ τ : ℝ) (k : ℕ) : trialRhoSeq ρ₀ τ k = τ ^ k * ρ₀ := rfl

@[simp, grind =] theorem trialRhoSeq_apply (ρ₀ τ : ℝ) (k : ℕ) :
    trialRhoSeq ρ₀ τ k = τ ^ k * ρ₀ := rfl

theorem trialRhoSeq_zero (ρ₀ τ : ℝ) : trialRhoSeq ρ₀ τ 0 = ρ₀ := by
  simp [trialRhoSeq_apply]

theorem trialRhoSeq_succ (ρ₀ τ : ℝ) (k : ℕ) :
    trialRhoSeq ρ₀ τ (k + 1) = τ * trialRhoSeq ρ₀ τ k := by
  rw [trialRhoSeq_apply, trialRhoSeq_apply, pow_succ']; ring

/-- Strict monotonicity of `trialRhoSeq ρ₀ τ` when $\rho_0 > 0$ and $\tau > 1$. -/
theorem strictMono_trialRhoSeq {ρ₀ τ : ℝ} (hρ₀ : 0 < ρ₀) (hτ : 1 < τ) :
    StrictMono (trialRhoSeq ρ₀ τ) :=
  fun _ _ hlt ↦ mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hτ hlt) hρ₀

/-- Finite-step threshold attainment: for any $\rho_0 > 0$, $\tau > 1$, and target threshold
$\rho_{\mathrm{target}} \in \mathbb{R}$, there exists $k \in \mathbb{N}$ such that
$\rho_{\mathrm{target}} \le \tau^k \rho_0$. -/
theorem exists_trialRhoSeq_ge {ρ₀ τ : ℝ} (hρ₀ : 0 < ρ₀) (hτ : 1 < τ) (ρTarget : ℝ) :
    ∃ k : ℕ, ρTarget ≤ trialRhoSeq ρ₀ τ k := by
  have hδ : 0 < τ - 1 := sub_pos.mpr hτ
  obtain ⟨k, hk⟩ := exists_nat_ge ((ρTarget / ρ₀ - 1) / (τ - 1))
  refine ⟨k, ?_⟩
  have hbern : 1 + (k : ℝ) * (τ - 1) ≤ τ ^ k := by
    simpa only [add_sub_cancel] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ τ - 1) k
  have h1 : ρTarget / ρ₀ ≤ 1 + (k : ℝ) * (τ - 1) := by
    linarith [(div_le_iff₀ hδ).mp hk]
  rw [trialRhoSeq_apply]
  exact (div_le_iff₀ hρ₀).mp (h1.trans hbern)

end ComplexityExponentsAndTrialRho

/-! ### 5. Nonconvex Nonlinear Circle-Constrained qLP Trajectory Witness -/

section NonconvexCircleWitness

private lemma abs_ofLp_le_norm_fin2 (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |v.ofLp i| ≤ ‖v‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg v)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
  fin_cases i
  · simp only [Fin.zero_eta]; linarith [sq_nonneg |v.ofLp 1|]
  · simp only [Fin.mk_one]; linarith [sq_nonneg |v.ofLp 0|]

private lemma norm_sq_fin2 (z : EuclideanSpace ℝ (Fin 2)) :
    (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

private lemma le_quarter_of_quad_bound {t : ℝ} (h : 320 * t ^ 2 ≤ 1 / 100 + 10 * t) :
    t ≤ 1 / 4 := by
  by_contra hgt; push Not at hgt; nlinarith

private noncomputable def circleE0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

private noncomputable def circleObj (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((z.ofLp 0) ^ 2 - 1) ^ 2 + (z.ofLp 1 - 1 / 10) ^ 2

private noncomputable def circleGrad (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    if i = 0 then 4 * z.ofLp 0 * ((z.ofLp 0) ^ 2 - 1) else 2 * (z.ofLp 1 - 1 / 10)

private noncomputable def circleCon (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 ((z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 - 1)

private noncomputable def circleOut : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 (1 : ℝ))

private noncomputable def circleBall : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall circleE0 (1 / 2)

private lemma contDiff_and_hasGradientAt_circleObj :
    ContDiff ℝ 1 circleObj ∧ ∀ z, HasGradientAt circleObj (circleGrad z) z := by
  let l0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ _ (EuclideanSpace.single 0 1)
  let l1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ _ (EuclideanSpace.single 1 1)
  have hl0 : ∀ z, l0 z = z.ofLp 0 := fun z ↦ by
    change ⟪EuclideanSpace.single 0 (1 : ℝ), z⟫_ℝ = z.ofLp 0
    rw [← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner]
  have hl1 : ∀ z, l1 z = z.ofLp 1 := fun z ↦ by
    change ⟪EuclideanSpace.single 1 (1 : ℝ), z⟫_ℝ = z.ofLp 1
    rw [← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner]
  have hfeq : circleObj = fun z ↦ ((l0 z) ^ 2 - 1) ^ 2 + (l1 z - 1 / 10) ^ 2 :=
    funext fun z ↦ by simp only [circleObj, hl0, hl1]
  refine ⟨hfeq ▸ (((l0.contDiff.pow 2).sub contDiff_const).pow 2).add
    ((l1.contDiff.sub contDiff_const).pow 2), fun z ↦ ?_⟩
  rw [hasGradientAt_iff_hasFDerivAt, hfeq]
  have hd0 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2)
      (2 * ((l0 z) ^ 2 - 1) ^ (2 - 1) * (2 * (l0 z) ^ (2 - 1) * 1)) (l0 z) :=
    (((hasDerivAt_id (l0 z)).pow 2).sub_const 1).pow 2
  have hd1 : HasDerivAt (fun t : ℝ ↦ (t - 1 / 10) ^ 2)
      (2 * (l1 z - 1 / 10) ^ (2 - 1) * 1) (l1 z) :=
    ((hasDerivAt_id (l1 z)).sub_const (1 / 10)).pow 2
  refine ((hd0.comp_hasFDerivAt z l0.hasFDerivAt).add
    (hd1.comp_hasFDerivAt z l1.hasFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  simp only [circleGrad, Fin.isValue, ↓reduceIte, one_ne_zero, hl0, hl1]
  ring

private lemma contDiff_and_hasFDerivAt_circleCon :
    ContDiff ℝ 1 circleCon ∧
    (∀ z, HasFDerivAt circleCon (circleOut.comp ((2 : ℝ) • InnerProductSpace.toDual ℝ _ z)) z) ∧
    (∀ z u, (fderiv ℝ circleCon z).adjoint u = (2 * u.ofLp 0) • z) := by
  have heOut : ∀ c : ℝ, circleOut c = EuclideanSpace.single 0 c := fun c ↦
    WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i; simp [circleOut]
  have hFeq : circleCon = fun z ↦ circleOut (‖z‖ ^ 2 - 1) :=
    funext fun z ↦ by simp only [circleCon, norm_sq_fin2, heOut]
  have hhas : ∀ z,
      HasFDerivAt circleCon (circleOut.comp ((2 : ℝ) • InnerProductSpace.toDual ℝ _ z)) z :=
    fun z ↦ hFeq ▸ (circleOut.hasFDerivAt.comp z
      ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const 1)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by
          ext i; fin_cases i
          simp [circleOut, InnerProductSpace.toDual_apply_apply])
  have hcd : ContDiff ℝ 1 circleCon := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun z ↦ (hhas z).differentiableAt, ?_⟩
    rw [funext fun z ↦ (hhas z).fderiv]
    exact (circleOut.postcomp (EuclideanSpace ℝ (Fin 2))).continuous.comp
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).continuous.const_smul (2 : ℝ))
  refine ⟨hcd, hhas, fun z u ↦ ext_inner_right ℝ fun v ↦ ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_left, (hhas z).fderiv]
  simp [circleOut, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, inner_smul_left]
  ring

private lemma circleBall_bounds {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ circleBall) :
    1 / 2 ≤ z.ofLp 0 ∧ z.ofLp 0 ≤ 3 / 2 ∧ |z.ofLp 1| ≤ 1 / 2 ∧
      1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2 := by
  have hdist : ‖z - circleE0‖ ≤ 1 / 2 := by
    simpa [circleBall, Metric.mem_closedBall, dist_eq_norm] using hz
  have hc0 : |z.ofLp 0 - 1| ≤ 1 / 2 := by
    simpa [circleE0] using (abs_ofLp_le_norm_fin2 (z - circleE0) 0).trans hdist
  have hc1 : |z.ofLp 1| ≤ 1 / 2 := by
    simpa [circleE0] using (abs_ofLp_le_norm_fin2 (z - circleE0) 1).trans hdist
  have he0_norm : ‖circleE0‖ = 1 := by simp [circleE0]
  have hnorm_ub : ‖z‖ ≤ 3 / 2 := by
    calc ‖z‖ = ‖(z - circleE0) + circleE0‖ := by congr 1; abel
      _ ≤ ‖z - circleE0‖ + ‖circleE0‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 := add_le_add hdist (le_of_eq he0_norm)
      _ = 3 / 2 := by norm_num
  have hz0_lb : 1 / 2 ≤ z.ofLp 0 := by linarith [(abs_le.mp hc0).1]
  exact ⟨hz0_lb, by linarith [(abs_le.mp hc0).2], hc1,
    hz0_lb.trans ((le_abs_self _).trans (abs_ofLp_le_norm_fin2 z 0)), hnorm_ub⟩

private lemma hasLocalSmoothLICQOn_circle :
    HasLocalSmoothLICQOn circleObj circleCon circleBall 10 3 24 2 := by
  have hf_grad : ∀ z, gradient circleObj z = circleGrad z :=
    fun z ↦ (contDiff_and_hasGradientAt_circleObj.2 z).gradient
  obtain ⟨_, hF_has, hadj⟩ := contDiff_and_hasFDerivAt_circleCon
  have hF_fderiv : ∀ z,
      fderiv ℝ circleCon z = circleOut.comp ((2 : ℝ) • InnerProductSpace.toDual ℝ _ z) :=
    fun z ↦ (hF_has z).fderiv
  have heOut_norm : ∀ z : EuclideanSpace ℝ (Fin 2),
      ‖circleOut.comp ((2 : ℝ) • InnerProductSpace.toDual ℝ _ z)‖ ≤ 2 * ‖z‖ :=
    fun z ↦ ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two (norm_nonneg z))
      fun v ↦ by
        simp only [circleOut, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.toDual_apply_apply,
          smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2), PiLp.norm_single, norm_one, mul_one]
        linarith [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z v) zero_le_two]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun z hz ↦ ?_, fun z hz w hw ↦ ?_, fun z hz ↦ ?_, fun z _ w _ ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨hz0_lb, hz0_ub, hz1_abs, _, _⟩ := circleBall_bounds hz
    rw [hf_grad]
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [← norm_sq_fin2]
    simp only [circleGrad, Fin.isValue, ↓reduceIte, one_ne_zero]
    have hsq1 : -3 / 4 ≤ (z.ofLp 0) ^ 2 - 1 := by nlinarith
    have hsq2 : (z.ofLp 0) ^ 2 - 1 ≤ 5 / 4 := by nlinarith
    have hz0_sq : (z.ofLp 0) ^ 2 ≤ 9 / 4 := by nlinarith
    have hsq_sq : ((z.ofLp 0) ^ 2 - 1) ^ 2 ≤ 25 / 16 := by nlinarith
    have ht0 : (4 * z.ofLp 0 * ((z.ofLp 0) ^ 2 - 1)) ^ 2 ≤ 64 := by nlinarith
    have ht1 : (2 * (z.ofLp 1 - 1 / 10)) ^ 2 ≤ 4 := by
      nlinarith [(abs_le.mp hz1_abs).1, (abs_le.mp hz1_abs).2]
    linarith
  · obtain ⟨hz0_lb, hz0_ub, _, _, _⟩ := circleBall_bounds hz
    obtain ⟨hw0_lb, hw0_ub, _, _, _⟩ := circleBall_bounds hw
    rw [hf_grad, hf_grad]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
    rw [← norm_sq_fin2]
    simp only [circleGrad, WithLp.ofLp_sub, Pi.sub_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    have hfac : 4 * z.ofLp 0 * (z.ofLp 0 ^ 2 - 1) - 4 * w.ofLp 0 * (w.ofLp 0 ^ 2 - 1) =
        (z.ofLp 0 - w.ofLp 0) *
          (4 * (z.ofLp 0 ^ 2 + z.ofLp 0 * w.ofLp 0 + w.ofLp 0 ^ 2 - 1)) := by ring
    have hcoef : |4 * (z.ofLp 0 ^ 2 + z.ofLp 0 * w.ofLp 0 + w.ofLp 0 ^ 2 - 1)| ≤ 23 :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hd0 : |4 * z.ofLp 0 * (z.ofLp 0 ^ 2 - 1) - 4 * w.ofLp 0 * (w.ofLp 0 ^ 2 - 1)| ≤
        23 * |z.ofLp 0 - w.ofLp 0| := by
      rw [hfac, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
    have hd0_sq : (4 * z.ofLp 0 * (z.ofLp 0 ^ 2 - 1) -
        4 * w.ofLp 0 * (w.ofLp 0 ^ 2 - 1)) ^ 2 ≤ 23 ^ 2 * (z.ofLp 0 - w.ofLp 0) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hd0 2
      rwa [sq_abs, mul_pow, sq_abs] at h
    have hzw_sq := norm_sq_fin2 (z - w)
    simp only [WithLp.ofLp_sub, Pi.sub_apply] at hzw_sq
    nlinarith [sq_nonneg (z.ofLp 1 - w.ofLp 1)]
  · obtain ⟨_, _, _, _, hzn⟩ := circleBall_bounds hz
    rw [hF_fderiv]; exact (heOut_norm z).trans (by linarith)
  · have hsub : fderiv ℝ circleCon z - fderiv ℝ circleCon w =
        circleOut.comp ((2 : ℝ) • InnerProductSpace.toDual ℝ _ (z - w)) := by
      ext1 v; simp [hF_fderiv, map_sub, smul_sub]
    rw [hsub]; exact heOut_norm (z - w)
  · obtain ⟨_, _, _, hzn_lb, _⟩ := circleBall_bounds hz
    rw [hasLICQ_toNonlinearProgram_iff_injective_adjoint circleObj (hF_has z).differentiableAt]
    intro u₁ u₂ heq
    have hsmul : (2 * u₁.ofLp 0 - 2 * u₂.ofLp 0) • z = 0 := by
      rw [sub_smul, ← hadj z u₁, ← hadj z u₂, heq, sub_self]
    have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hzn_lb; linarith
    have hc : u₁.ofLp 0 = u₂.ofLp 0 := by linarith [(smul_eq_zero.mp hsmul).resolve_right hz_ne]
    exact WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i; exact hc)

private lemma circle_subproblemSol_mem_ball {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 320 ≤ β)
    {z : EuclideanSpace ℝ (Fin 2)} (hz_quarter : z ∈ Metric.closedBall circleE0 (1 / 4))
    (hz_pen : penaltyFun circleObj circleCon (3 / 2) ρ z ≤ 1 / 100) :
    subproblemSol circleObj circleCon (3 / 2) ρ z β ∈ circleBall := by
  let y := subproblemSol circleObj circleCon (3 / 2) ρ z β
  have hβ_pos : 0 < β := by linarith
  have hA2 := hasLocalSmoothLICQOn_circle
  have hz_S : z ∈ circleBall :=
    Metric.closedBall_subset_closedBall (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hz_quarter
  have hz_dist : ‖z - circleE0‖ ≤ 1 / 4 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz_quarter
  have hdecr := linPenaltyModel_subproblemSol_le_penaltyFun_sub_sq circleObj circleCon
    (by norm_num : (1 : ℝ) < 3 / 2) hρ.le hβ_pos z
  change linPenaltyModel circleObj circleCon (3 / 2) ρ y z ≤
    penaltyFun circleObj circleCon (3 / 2) ρ z - β * ‖y - z‖ ^ 2 at hdecr
  have hlin_lb : circleObj z - 10 * ‖y - z‖ ≤
      linPenaltyModel circleObj circleCon (3 / 2) ρ y z := by
    rw [linPenaltyModel_apply, linObj_apply]
    have hpen_nn : 0 ≤ (ρ / (3 / 2)) * lqNormPow (3 / 2) (linCon circleCon y z) :=
      mul_nonneg (div_nonneg hρ.le (by norm_num)) (lqNormPow_nonneg _ _)
    have hcs : -10 * ‖y - z‖ ≤ ⟪gradient circleObj z, y - z⟫_ℝ := by
      have h1 := (neg_le_neg (abs_real_inner_le_norm (gradient circleObj z) (y - z))).trans
        (neg_abs_le _)
      have h2 := mul_le_mul_of_nonneg_right (hA2.2.2.2.2.1 z hz_S) (norm_nonneg (y - z))
      linarith
    linarith
  have hfz_nn : 0 ≤ circleObj z := by dsimp only [circleObj]; positivity
  have hyz_le_quarter : ‖y - z‖ ≤ 1 / 4 := by
    refine le_quarter_of_quad_bound ?_
    have h1 : 320 * ‖y - z‖ ^ 2 ≤ β * ‖y - z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hβ (sq_nonneg _)
    linarith
  rw [circleBall, Metric.mem_closedBall, dist_eq_norm]
  calc ‖y - circleE0‖ = ‖(y - z) + (z - circleE0)‖ := by congr 1; abel
    _ ≤ ‖y - z‖ + ‖z - circleE0‖ := norm_add_le _ _
    _ ≤ 1 / 4 + 1 / 4 := add_le_add hyz_le_quarter hz_dist
    _ = 1 / 2 := by norm_num

private lemma circle_mem_quarter_of_pen_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy_S : y ∈ circleBall)
    (hy_pen : penaltyFun circleObj circleCon (3 / 2) ρ y ≤ 1 / 100) :
    y ∈ Metric.closedBall circleE0 (1 / 4) := by
  have hfy_le : circleObj y ≤ 1 / 100 :=
    (le_penaltyFun circleObj circleCon y hρ (by norm_num)).trans hy_pen
  obtain ⟨hy0_lb, _, _, _, _⟩ := circleBall_bounds hy_S
  have hy0_sq : (y.ofLp 0 - 1) ^ 2 ≤ 1 / 100 := by
    have h1 : ((y.ofLp 0) ^ 2 - 1) ^ 2 ≤ 1 / 100 := by
      dsimp only [circleObj] at hfy_le; nlinarith [sq_nonneg (y.ofLp 1 - 1 / 10)]
    have h2 : (3 / 2 : ℝ) ^ 2 * (y.ofLp 0 - 1) ^ 2 ≤ ((y.ofLp 0) ^ 2 - 1) ^ 2 := by
      rw [show ((y.ofLp 0) ^ 2 - 1) ^ 2 = (y.ofLp 0 + 1) ^ 2 * (y.ofLp 0 - 1) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith
  have hy1_sq : (y.ofLp 1) ^ 2 ≤ 4 / 100 := by
    have h1 : (y.ofLp 1 - 1 / 10) ^ 2 ≤ 1 / 100 := by
      dsimp only [circleObj] at hfy_le; nlinarith [sq_nonneg ((y.ofLp 0) ^ 2 - 1)]
    nlinarith [sq_nonneg (y.ofLp 1)]
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [← norm_sq_fin2 (y - circleE0)]
  simp only [circleE0, WithLp.ofLp_sub, Pi.sub_apply, PiLp.single_eq_same,
    PiLp.single_eq_of_ne (p := 2) (by decide : (1 : Fin 2) ≠ 0), sub_zero]
  linarith

private lemma circle_backtracking_step (hf_sub : HasCompactSublevels circleObj)
    {ρ : ℝ} (hρ : 1 ≤ ρ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz_quarter : z ∈ Metric.closedBall circleE0 (1 / 4))
    (hz_pen : penaltyFun circleObj circleCon (3 / 2) ρ z ≤ 1 / 100) :
    ∃ (y : EuclideanSpace ℝ (Fin 2)) (βNext : ℝ),
      y ∈ Metric.closedBall circleE0 (1 / 4) ∧
      penaltyFun circleObj circleCon (3 / 2) ρ y ≤ 1 / 100 ∧
      320 ≤ βNext ∧
      IsMinOn (subproblemObj circleObj circleCon (3 / 2) ρ z βNext) Set.univ y ∧
      penaltyFun circleObj circleCon (3 / 2) ρ y ≤
        linPenaltyModel circleObj circleCon (3 / 2) ρ y z + (βNext / 2) * ‖y - z‖ ^ 2 ∧
      βNext ≤ max 320
        (repairedBarBetaBound 1 (3 / 2) ρ 2 24 2
          (penaltyFun circleObj circleCon (3 / 2) ρ z) (objInf circleObj)) := by
  have hq : (3 / 2 : ℝ) ∈ Set.Ioc 1 2 := ⟨by norm_num, by norm_num⟩
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hz_S : z ∈ circleBall :=
    Metric.closedBall_subset_closedBall (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hz_quarter
  let xTrial : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ subproblemSol circleObj circleCon (3 / 2) ρ z (2 ^ j * 320)
  have hβTrial_ge : ∀ j : ℕ, (320 : ℝ) ≤ 2 ^ j * 320 := fun j ↦ by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by norm_num)
  have hxTrialS : ∀ j : ℕ, xTrial j ∈ circleBall := fun j ↦
    circle_subproblemSol_mem_ball hρ_pos (hβTrial_ge j) hz_quarter hz_pen
  have hminTrial : ∀ j : ℕ,
      IsMinOn (subproblemObj circleObj circleCon (3 / 2) ρ z (2 ^ j * 320)) Set.univ (xTrial j) :=
    fun j ↦ isMinOn_subproblemSol circleObj circleCon hq.1 hρ_pos.le
      (by linarith [hβTrial_ge j]) z
  obtain ⟨jAcc, hβ_ge, _, hmaj, hdec, hβ_ub⟩ :=
    exists_backtracking_step_le_repairedBarBetaBound hq hρ_pos (by norm_num) one_lt_two hf_sub
      (contDiff_and_hasGradientAt_circleObj.1.differentiable one_ne_zero)
      (contDiff_and_hasFDerivAt_circleCon.1.differentiable one_ne_zero)
      (convex_closedBall circleE0 (1 / 2)) hasLocalSmoothLICQOn_circle hz_S le_rfl hxTrialS
      hminTrial
  let y := xTrial jAcc
  let βAcc := (2 : ℝ) ^ jAcc * 320
  have hy_pen : penaltyFun circleObj circleCon (3 / 2) ρ y ≤ 1 / 100 := by
    have hnn : 0 ≤ (βAcc / 2) * ‖y - z‖ ^ 2 :=
      mul_nonneg (div_nonneg (by linarith) zero_le_two) (sq_nonneg _)
    linarith
  exact ⟨y, βAcc, circle_mem_quarter_of_pen_le hρ_pos.le (hxTrialS jAcc) hy_pen, hy_pen,
    hβ_ge, hminTrial jAcc, hmaj, hβ_ub⟩

/-- Non-degenerate nonconvex, nonlinearly constrained qLP witness in $\mathbb{R}^2$ ($n = 2$,
$m = 1$, $q = 3 / 2 \in (1, 2]$) with double-well objective
$f(x_1, x_2) = (x_1^2 - 1)^2 + (x_2 - 1 / 10)^2$ and unit-circle constraint
$F(x_1, x_2) = (x_1^2 + x_2^2 - 1)$ on $S = \overline{B}((1, 0), 1 / 2)$: for every penalty
parameter $\rho \ge 1$, adaptive geometric backtracking ($\underline{\beta} = 320$, $\mu = 2$)
starting at the feasible non-KKT point $x_0 = (1, 0)$ generates a qLP trajectory $(x_k, \beta_k)$
in $S$ jointly satisfying all hypotheses of the asymptotic and outer-complexity theorems. -/
theorem exists_nonconvex_nonlinear_circle_qlp_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (S : Set (EuclideanSpace ℝ (Fin 2))),
      ContDiff ℝ 1 f ∧
      ContDiff ℝ 1 F ∧
      ¬ ConvexOn ℝ Set.univ f ∧
      (¬ ∃ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
          (b : EuclideanSpace ℝ (Fin 1)), ∀ z, F z = L z + b) ∧
      IsWellPosedProblem f F ∧
      HasCompactSublevels f ∧
      IsCompact S ∧
      Convex ℝ S ∧
      HasLocalSmoothLICQOn f F S 10 3 24 2 ∧
      BoundedOnUnitViolation f F 6 ∧
      ∀ {ρ : ℝ}, 1 ≤ ρ →
        ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (β : ℕ → ℝ),
          PenaltyLowerBound (3 / 2) 0 ρ ∧
          InitViolationBound F (3 / 2) ρ 1 (x 0) ∧
          x 0 ∈ feasibleSet F ∧
          ¬ IsFirstOrderSol f F (x 0) ∧
          ¬ IsCriticalPoint (penaltyFun f F (3 / 2) ρ) (x 0) ∧
          stepDiff x 1 ≠ 0 ∧
          (∀ k, x k ∈ S) ∧
          IsQLPSequence f F (3 / 2) ρ 320 x β ∧
          (∀ k, β (k + 1) ≤ max 320
            (repairedBarBetaBound 1 (3 / 2) ρ 2 24 2
              (penaltyFun f F (3 / 2) ρ (x k)) (objInf f))) := by
  classical
  obtain ⟨hf_cd, hf_has⟩ := contDiff_and_hasGradientAt_circleObj
  obtain ⟨hF_cd, hF_has, hadj⟩ := contDiff_and_hasFDerivAt_circleCon
  have hq : (3 / 2 : ℝ) ∈ Set.Ioc 1 2 := ⟨by norm_num, by norm_num⟩
  have he0_feas : circleE0 ∈ feasibleSet circleCon :=
    (mem_feasibleSet_iff circleCon).mpr <| WithLp.ofLp_injective 2 <| funext fun i ↦ by
      fin_cases i; simp [circleCon, circleE0]
  have hf_not_conv : ¬ ConvexOn ℝ Set.univ circleObj := by
    rintro ⟨_, hconv⟩
    have hineq := hconv (mem_univ (-circleE0)) (mem_univ circleE0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (-circleE0) + (1 / 2 : ℝ) • circleE0 = 0 by
      rw [smul_neg, neg_add_cancel]] at hineq
    simp only [smul_eq_mul] at hineq
    have hf0 : circleObj 0 = 101 / 100 := by simp [circleObj]; norm_num
    have hfp : circleObj circleE0 = 1 / 100 := by simp [circleObj, circleE0]; norm_num
    have hfm : circleObj (-circleE0) = 1 / 100 := by
      simp only [circleObj, circleE0, WithLp.ofLp_neg, Pi.neg_apply, PiLp.single_eq_same,
        PiLp.single_eq_of_ne (p := 2) (by decide : (1 : Fin 2) ≠ 0)]
      norm_num
    linarith
  have hF_not_aff : ¬ ∃ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (b : EuclideanSpace ℝ (Fin 1)), ∀ z, circleCon z = L z + b := by
    rintro ⟨L, b, haff⟩
    have h0 : (circleCon 0).ofLp 0 = (L 0 + b).ofLp 0 := congrArg (fun u ↦ u.ofLp 0) (haff 0)
    have hp : (circleCon circleE0).ofLp 0 = (L circleE0 + b).ofLp 0 :=
      congrArg (fun u ↦ u.ofLp 0) (haff circleE0)
    have hm : (circleCon (-circleE0)).ofLp 0 = (L (-circleE0) + b).ofLp 0 :=
      congrArg (fun u ↦ u.ofLp 0) (haff (-circleE0))
    simp only [map_zero, zero_add, map_neg, WithLp.ofLp_add, WithLp.ofLp_neg, Pi.add_apply,
      Pi.neg_apply] at h0 hp hm
    have hF0 : (circleCon 0).ofLp 0 = -1 := by simp [circleCon]
    have hFp : (circleCon circleE0).ofLp 0 = 0 := by simp [circleCon, circleE0]
    have hFm : (circleCon (-circleE0)).ofLp 0 = 0 := by simp [circleCon, circleE0]
    linarith
  have hf_sub : HasCompactSublevels circleObj := fun α ↦ by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_Iic.preimage hf_cd.continuous) ?_
    rw [isBounded_iff_forall_norm_le]
    let B : ℝ := max 0 α
    refine ⟨3 * B + 3, fun z hz ↦ ?_⟩
    have hle : ((z.ofLp 0) ^ 2 - 1) ^ 2 + (z.ofLp 1 - 1 / 10) ^ 2 ≤ B :=
      le_trans hz (le_max_right 0 α)
    have hB_nn : 0 ≤ B := le_max_left 0 α
    have hz0_sq : (z.ofLp 0) ^ 2 ≤ B + 2 := by
      nlinarith [sq_nonneg ((z.ofLp 0) ^ 2 - 1 - 1), sq_nonneg (z.ofLp 1 - 1 / 10)]
    have hz1_sq : (z.ofLp 1) ^ 2 ≤ 2 * B + 1 := by
      nlinarith [sq_nonneg (z.ofLp 1 + 1 / 10), sq_nonneg ((z.ofLp 0) ^ 2 - 1)]
    have hnsq : ‖z‖ ^ 2 ≤ (3 * B + 3) ^ 2 := by rw [← norm_sq_fin2 z]; nlinarith
    nlinarith [norm_nonneg z]
  have hbnd : BoundedOnUnitViolation circleObj circleCon 6 := by
    rw [boundedOnUnitViolation_iff]; intro z hz
    have h0 : |(z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 - 1| ≤ 1 := by simpa [circleCon] using hz
    have hsum_le : (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 ≤ 2 := by linarith [(abs_le.mp h0).2]
    have hz0_sq : (z.ofLp 0) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (z.ofLp 1)]
    have hz1_abs : |z.ofLp 1| ≤ 2 := by
      nlinarith [abs_nonneg (z.ofLp 1), sq_abs (z.ofLp 1), sq_nonneg (z.ofLp 0)]
    dsimp only [circleObj]
    nlinarith [sq_nonneg (z.ofLp 0), (abs_le.mp hz1_abs).1, (abs_le.mp hz1_abs).2]
  refine ⟨circleObj, circleCon, circleBall, hf_cd, hF_cd, hf_not_conv, hF_not_aff,
    ⟨⟨circleE0, he0_feas⟩, ⟨0, by rintro _ ⟨z, _, rfl⟩; dsimp only [circleObj]; positivity⟩⟩,
    hf_sub, isCompact_closedBall circleE0 (1 / 2), convex_closedBall circleE0 (1 / 2),
    hasLocalSmoothLICQOn_circle, hbnd, fun {ρ} hρ ↦ ?_⟩
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  let Inv := {z : EuclideanSpace ℝ (Fin 2) //
    z ∈ Metric.closedBall circleE0 (1 / 4) ∧
    penaltyFun circleObj circleCon (3 / 2) ρ z ≤ 1 / 100}
  have he0_pen : penaltyFun circleObj circleCon (3 / 2) ρ circleE0 ≤ 1 / 100 := by
    rw [penaltyFun_eq_obj_of_mem_feasibleSet circleObj circleCon (by norm_num) ρ he0_feas]
    simp [circleObj, circleE0]; norm_num
  let p0 : Inv × ℝ := (⟨circleE0, mem_closedBall_self (by norm_num), he0_pen⟩, 320)
  have hnext : ∀ u : Inv, ∃ y : EuclideanSpace ℝ (Fin 2), ∃ βNext : ℝ,
      y ∈ Metric.closedBall circleE0 (1 / 4) ∧
      penaltyFun circleObj circleCon (3 / 2) ρ y ≤ 1 / 100 ∧
      320 ≤ βNext ∧
      IsMinOn (subproblemObj circleObj circleCon (3 / 2) ρ u.1 βNext) Set.univ y ∧
      penaltyFun circleObj circleCon (3 / 2) ρ y ≤
        linPenaltyModel circleObj circleCon (3 / 2) ρ y u.1 + (βNext / 2) * ‖y - u.1‖ ^ 2 ∧
      βNext ≤ max 320
        (repairedBarBetaBound 1 (3 / 2) ρ 2 24 2
          (penaltyFun circleObj circleCon (3 / 2) ρ u.1) (objInf circleObj)) :=
    fun u ↦ circle_backtracking_step hf_sub hρ u.2.1 u.2.2
  let stepFn : Inv × ℝ → Inv × ℝ := fun pair ↦
    let y := Classical.choose (hnext pair.1)
    let h := Classical.choose_spec (hnext pair.1)
    let βNext := Classical.choose h
    let h' := Classical.choose_spec h
    (⟨y, h'.1, h'.2.1⟩, βNext)
  let traj : ℕ → Inv × ℝ := fun k ↦ Nat.rec p0 (fun _ cur ↦ stepFn cur) k
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (traj k).1.1
  let β : ℕ → ℝ := fun k ↦ (traj k).2
  have hx0 : x 0 = circleE0 := rfl
  have hx0_F : circleCon (x 0) = 0 := hx0 ▸ (mem_feasibleSet_iff circleCon).mp he0_feas
  have hnot_kkt : ¬ IsFirstOrderSol circleObj circleCon (x 0) := by
    rw [isFirstOrderSol_iff]; rintro ⟨lam, hstat, _⟩
    rw [(hf_has (x 0)).gradient, hadj] at hstat
    have hc := congr_fun (congrArg WithLp.ofLp hstat) 1
    simp [hx0, circleGrad, circleE0] at hc
  have hnot_crit : ¬ IsCriticalPoint (penaltyFun circleObj circleCon (3 / 2) ρ) (x 0) := by
    rw [isCriticalPoint_iff, gradient_penaltyFun hq.1 ρ (hf_has (x 0)).differentiableAt
      (hF_has (x 0)).differentiableAt, hx0_F, signedPowVec_zero, smul_zero, map_zero, add_zero,
      (hf_has (x 0)).gradient]
    intro h0; have hc := congr_fun (congrArg WithLp.ofLp h0) 1
    simp [hx0, circleGrad, circleE0] at hc
  have hstep_props : ∀ k : ℕ,
      320 ≤ β (k + 1) ∧
      IsMinOn (subproblemObj circleObj circleCon (3 / 2) ρ (x k) (β (k + 1))) Set.univ
        (x (k + 1)) ∧
      penaltyFun circleObj circleCon (3 / 2) ρ (x (k + 1)) ≤
        linPenaltyModel circleObj circleCon (3 / 2) ρ (x (k + 1)) (x k) +
          (β (k + 1) / 2) * ‖x (k + 1) - x k‖ ^ 2 ∧
      β (k + 1) ≤ max 320
        (repairedBarBetaBound 1 (3 / 2) ρ 2 24 2
          (penaltyFun circleObj circleCon (3 / 2) ρ (x k)) (objInf circleObj)) := fun k ↦ by
    have hspec := Classical.choose_spec (Classical.choose_spec (hnext (traj k).1))
    exact ⟨hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩
  have hqlp : IsQLPSequence circleObj circleCon (3 / 2) ρ 320 x β :=
    ⟨hρ_pos, by norm_num, fun k ↦ ⟨(hstep_props k).1, (hstep_props k).2.1, (hstep_props k).2.2.1⟩⟩
  have hstep_ne : stepDiff x 1 ≠ 0 := by
    rw [stepDiff_succ, sub_ne_zero]; intro heq
    have hpsi0 : pseudoCritMeasure circleObj circleCon (3 / 2) ρ (x 0) (β 1) = 0 := by
      rw [pseudoCritMeasure_eq_sub_of_isMinOn (heq ▸ hqlp.isMinOn 0), subproblemObj_self, sub_self]
    exact hnot_crit ((pseudoCritMeasure_eq_zero_iff hq.1 hρ_pos.le (hqlp.beta_pos 0)
      (hf_has (x 0)).differentiableAt (hF_has (x 0)).differentiableAt).mp hpsi0)
  have hxS : ∀ k : ℕ, x k ∈ circleBall := fun k ↦
    Metric.closedBall_subset_closedBall (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) (traj k).1.2.1
  have hinit : InitViolationBound circleCon (3 / 2) ρ 1 (x 0) := by
    refine ⟨zero_lt_one, ?_⟩
    rw [hx0_F, lqNormPow_zero (by norm_num)]
    exact le_min zero_le_one (by positivity)
  exact ⟨x, β, ⟨le_rfl, by norm_num; exact hρ⟩,
    hinit, hx0 ▸ he0_feas, hnot_kkt, hnot_crit, hstep_ne, hxS, hqlp,
    fun k ↦ (hstep_props k).2.2.2⟩

end NonconvexCircleWitness

end Papers.arxiv_2503_08522
