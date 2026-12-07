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

public import Papers.arxiv_2503_08522.PenaltyModel

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Adaptive Regularization and Descent Sufficient Conditions

Sufficient adaptive quadratic regularization conditions for the Gauss–Newton linearized $\ell_q$
penalty (qLP) subproblem and geometric backtracking termination and upper bounds for $q \in (1, 2]$:

1. **Concavity and positivity estimates**: `rpow_sub_le_two_rpow_mul_sub` establishing
   $(a - b)^\nu \le 2^{1 - \nu} a^\nu - b^\nu$ for $0 \le b \le a$ and $\nu \in (0, 1]$, and
   `sub_inv_rpow_pos_of_mem_Ioc` proving strict positivity of
   $\frac{1}{2 q^{2 - q}} - \frac{1}{q 2^q}$ for $q \in (1, 2]$.
2. **Adaptive regularization thresholds**: `paperBetaThreshold` and `repairedBetaThreshold`,
   monotonicity in the penalty-infimum gap $\mathcal{P}^q_\rho(\bar{x}) - \bar{f}$, ordering
   `paperBetaThreshold_le_repairedBetaThreshold`, strict gap
   `paperBetaThreshold_lt_repairedBetaThreshold` for $m \ge 2$ and $q \in (1, 2)$, and exact
   coincidence `repairedBetaThreshold_eq_paperBetaThreshold` whenever $q = 2$ or $m \le 1$.
3. **Sharp repaired descent sufficient condition**: `lqNormPow_sub_linCon_le_of_segment_subset`,
   `repaired_descent_of_beta_ge` (on line segments `[xBar, xStar] ⊆ S`), convex-domain corollary
   `repaired_descent_of_beta_ge_convex`, specialization `paper_descent_of_beta_ge_of_special` for
   $q = 2$ or $m \le 1$, and qLP sequence existence `exists_qlpSequence_of_repairedBetaThreshold`.
4. **Geometric backtracking upper bound**: `repairedBarBetaBound`, `paperBarBetaBound`, finite-step
   termination `exists_backtracking_step_le_repairedBarBetaBound` of multiplicative trial updates
   $\beta^{(j)} = \mu^j \underline{\beta}$ ($\mu > 1$), and uniform sequence bound
   `barBeta_le_max_repairedBarBetaBound`.

## Main declarations

- `Papers.arxiv_2503_08522.rpow_sub_le_two_rpow_mul_sub`,
  `Papers.arxiv_2503_08522.sub_inv_rpow_pos_of_mem_Ioc`.
- `Papers.arxiv_2503_08522.paperBetaThreshold`,
  `Papers.arxiv_2503_08522.repairedBetaThreshold`,
  `Papers.arxiv_2503_08522.paperBetaThreshold_le_repairedBetaThreshold`,
  `Papers.arxiv_2503_08522.paperBetaThreshold_lt_repairedBetaThreshold`,
  `Papers.arxiv_2503_08522.repairedBetaThreshold_eq_paperBetaThreshold`.
- `Papers.arxiv_2503_08522.lqNormPow_sub_linCon_le_of_segment_subset`,
  `Papers.arxiv_2503_08522.repaired_descent_of_beta_ge`,
  `Papers.arxiv_2503_08522.repaired_descent_of_beta_ge_convex`,
  `Papers.arxiv_2503_08522.paper_descent_of_beta_ge_of_special`,
  `Papers.arxiv_2503_08522.exists_qlpSequence_of_repairedBetaThreshold`.
- `Papers.arxiv_2503_08522.repairedBarBetaBound`,
  `Papers.arxiv_2503_08522.paperBarBetaBound`,
  `Papers.arxiv_2503_08522.exists_backtracking_step_le_repairedBarBetaBound`,
  `Papers.arxiv_2503_08522.barBeta_le_max_repairedBarBetaBound`.

## Source correspondence

Anchored to `TemplBULL.tex` (`arXiv:2503.08522v2`, Section 3 lines
398–415, Section 4 lines 514–519, and Appendix lines 1196–1286):
- Adaptive regularization threshold (10) (`\label{eq_assu}`, lines 402–404): `paperBetaThreshold`,
  `repairedBetaThreshold`, `paperBetaThreshold_le_repairedBetaThreshold`,
  `paperBetaThreshold_lt_repairedBetaThreshold`, `repairedBetaThreshold_eq_paperBetaThreshold`.
- Lemma 3.3 (`\label{lemma3}`, lines 407–411) and Appendix proof (lines 1196–1286):
  `rpow_sub_le_two_rpow_mul_sub`, `sub_inv_rpow_pos_of_mem_Ioc`,
  `lqNormPow_sub_linCon_le_of_segment_subset`, `repaired_descent_of_beta_ge`,
  `repaired_descent_of_beta_ge_convex`, `paper_descent_of_beta_ge_of_special`.
- Backtracking regularization upper bound (16) (`\label{bar_gamma}`, lines 514–518):
  `repairedBarBetaBound`, `paperBarBetaBound`, `exists_backtracking_step_le_repairedBarBetaBound`,
  `barBeta_le_max_repairedBarBetaBound`.

## Formalization Notes

Two refinements of Lemma 3.3 and relation (10) in
`arXiv:2503.08522v2` are formalized here (with standing-assumption-compliant counterexamples in
`Papers.arxiv_2503_08522.Counterexamples`):

1. **Dimension exponent on $m$ in (10) and (16) for
   $q \in (1, 2)$ and $m \ge 2$**: In the Appendix proof of Lemma 3.3 (lines 1252–1269), relation
   (20) (`\label{decrease_feasib}`, line 1231) multiplies $\rho \|l_F(x_{k+1}; x_k)\|_q^{q-1}$ by
   $\frac{m^{(2 - q) / (2 q)} L_F}{2} \|\Delta x_{k+1}\|^2$. Applying Young's inequality with
   $\widetilde{L}_F = m^{(2 - q) / (2 q)} L_F$ replaces $m^{(2 - q)(q - 1) / (2 q)}$ inside the
   $1 / q$-power by $m^{(2 - q) / 2}$ in `repairedBetaThreshold` and `repairedBarBetaBound`
   (matching `paperBetaThreshold` when $q = 2$ or $m \le 1$, and strictly larger when $m \ge 2$ and
   $q \in (1, 2)$; see `exists_counterexample_paperBetaThreshold_lemma3`).
2. **Segment containment `[x_k, x_{k+1}] ⊆ S` (or convexity of $S$) in Lemma 3.3**: The Taylor
   remainder estimates (19) and (20) integrate Lipschitz bounds on $\nabla f$ and $D F$ along the
   segment connecting $x_k$ and $x_{k+1}$; `repaired_descent_of_beta_ge` and
   `repaired_descent_of_beta_ge_convex` make segment containment (or convexity of $S$, together with
   $\max\{\underline{\beta}, \cdot\}$ in the backtracking bound (16)) explicit (see
   `exists_counterexample_nonconvex_compact_set_lemma3`).
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2503_08522

/-! ### 1. Concavity and Positivity Helpers -/

/-- Concavity difference inequality $(a - b)^\nu \le 2^{1 - \nu} a^\nu - b^\nu$ for
$0 \le b \le a$ and $\nu \in (0, 1]$. -/
theorem rpow_sub_le_two_rpow_mul_sub {a b ν : ℝ} (hb : 0 ≤ b) (hab : b ≤ a)
    (hν : ν ∈ Set.Ioc 0 1) : (a - b) ^ ν ≤ 2 ^ (1 - ν) * a ^ ν - b ^ ν := by
  have ha : 0 ≤ a := hb.trans hab
  have hsub : 0 ≤ a - b := sub_nonneg.mpr hab
  have hν_pos : 0 < ν := hν.1
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let z : Fin 2 → ℝ := fun i ↦ if i = 0 then (a - b) ^ ν else b ^ ν
  have hj := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w z
    (fun _ _ ↦ by norm_num [w]) (by simp [w])
    (fun i _ ↦ by dsimp only [z]; split_ifs <;> positivity)
    ((one_le_div hν_pos).mpr hν.2)
  have hLHS : ∑ i : Fin 2, w i * z i = ((a - b) ^ ν + b ^ ν) / 2 := by
    simp [w, z, Fin.sum_univ_two]; ring
  have hRHS : ∑ i : Fin 2, w i * z i ^ (1 / ν) = a / 2 := by
    simp only [w, z, Fin.sum_univ_two, ↓reduceIte, one_ne_zero,
      ← Real.rpow_mul hsub, ← Real.rpow_mul hb, mul_one_div_cancel hν_pos.ne', Real.rpow_one]
    ring
  rw [hLHS, hRHS] at hj
  have hmean_nn : 0 ≤ ((a - b) ^ ν + b ^ ν) / 2 :=
    div_nonneg (add_nonneg (Real.rpow_nonneg hsub ν) (Real.rpow_nonneg hb ν)) zero_le_two
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hmean_nn _) hj hν_pos.le
  rw [← Real.rpow_mul hmean_nn, one_div_mul_cancel hν_pos.ne', Real.rpow_one,
    Real.div_rpow ha zero_le_two] at hrpow
  have htwo : 2 * (a ^ ν / 2 ^ ν) = 2 ^ (1 - ν) * a ^ ν := by
    rw [Real.rpow_sub two_pos, Real.rpow_one]; ring
  linarith

/-- Strict positivity $\frac{1}{2 q^{2 - q}} - \frac{1}{q 2^q} > 0$ for all $q \in (1, 2]$. -/
theorem sub_inv_rpow_pos_of_mem_Ioc {q : ℝ} (hq : q ∈ Set.Ioc 1 2) :
    0 < 1 / (2 * q ^ (2 - q)) - 1 / (q * 2 ^ q) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have h1 : 2 < (2 : ℝ) ^ q := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hq.1
  have h2 : q ^ (2 - q) < q := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt hq.1 (by linarith [hq.1] : 2 - q < 1)
  have hmul : 2 * q ^ (2 - q) < q * 2 ^ q := by
    calc 2 * q ^ (2 - q) < 2 ^ q * q :=
          mul_lt_mul'' h1 h2 zero_le_two (Real.rpow_nonneg hq_pos.le _)
      _ = q * 2 ^ q := mul_comm _ _
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (mul_pos two_pos (Real.rpow_pos_of_pos hq_pos _))
    hmul)

private lemma inner_signedPowVec_le_lqNorm {q : ℝ} (hq : q ∈ Set.Ioc 1 2) {m : ℕ}
    (w u : EuclideanSpace ℝ (Fin m)) :
    ⟪signedPowVec (q - 1) w, u⟫_ℝ ≤ lqNorm q w ^ (q - 1) * lqNorm q u := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq.1
  by_cases hw : w = 0
  · subst hw; rw [signedPowVec_zero, inner_zero_left, lqNorm_zero hq_pos,
      Real.zero_rpow hq1_pos.ne', zero_mul]
  by_cases hu : u = 0
  · subst hu; rw [inner_zero_right, lqNorm_zero hq_pos, mul_zero]
  have hA_pos : 0 < lqNorm q w :=
    (lqNorm_nonneg q w).lt_of_ne' (mt (lqNorm_eq_zero_iff hq_pos).mp hw)
  have hB_pos : 0 < lqNorm q u :=
    (lqNorm_nonneg q u).lt_of_ne' (mt (lqNorm_eq_zero_iff hq_pos).mp hu)
  have hAq_pos : 0 < lqNorm q w ^ (q - 1) := Real.rpow_pos_of_pos hA_pos _
  have hdom : ⟪signedPowVec (q - 1) w, u⟫_ℝ ≤
      ∑ i : Fin m, |w.ofLp i| ^ (q - 1) * |u.ofLp i| := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [signedPowVec_ofLp_apply]
    exact (le_abs_self _).trans (by rw [abs_mul, abs_signedPowScalar hq1_pos, mul_comm])
  have hpq : (q / (q - 1)).HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hq1_pos).mpr (by linarith), ?_⟩
    rw [inv_div]; field_simp [hq_pos.ne']; ring
  have hterm : ∀ i : Fin m,
      (|w.ofLp i| ^ (q - 1) / lqNorm q w ^ (q - 1)) * (|u.ofLp i| / lqNorm q u) ≤
        ((q - 1) / q) * (|w.ofLp i| ^ q / lqNormPow q w) +
          (1 / q) * (|u.ofLp i| ^ q / lqNormPow q u) := fun i ↦ by
    have hy := Real.young_inequality_of_nonneg
      (a := |w.ofLp i| ^ (q - 1) / lqNorm q w ^ (q - 1)) (b := |u.ofLp i| / lqNorm q u)
      (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hAq_pos.le)
      (div_nonneg (abs_nonneg _) hB_pos.le) hpq
    have h1 : (|w.ofLp i| ^ (q - 1) / lqNorm q w ^ (q - 1)) ^ (q / (q - 1)) / (q / (q - 1)) =
        ((q - 1) / q) * (|w.ofLp i| ^ q / lqNormPow q w) := by
      rw [Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hAq_pos.le,
        ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hA_pos.le,
        mul_div_cancel₀ _ hq1_pos.ne', lqNorm_rpow_eq_lqNormPow hq_pos]
      field_simp [hq_pos.ne']
    have h2 : (|u.ofLp i| / lqNorm q u) ^ q / q =
        (1 / q) * (|u.ofLp i| ^ q / lqNormPow q u) := by
      rw [Real.div_rpow (abs_nonneg _) hB_pos.le, lqNorm_rpow_eq_lqNormPow hq_pos]; ring
    linarith
  have hsum_norm : ∑ i : Fin m,
      (|w.ofLp i| ^ (q - 1) / lqNorm q w ^ (q - 1)) * (|u.ofLp i| / lqNorm q u) ≤ 1 := by
    calc ∑ i : Fin m, (|w.ofLp i| ^ (q - 1) / lqNorm q w ^ (q - 1)) * (|u.ofLp i| / lqNorm q u)
        ≤ ∑ i : Fin m, (((q - 1) / q) * (|w.ofLp i| ^ q / lqNormPow q w) +
            (1 / q) * (|u.ofLp i| ^ q / lqNormPow q u)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((q - 1) / q) * ((∑ i : Fin m, |w.ofLp i| ^ q) / lqNormPow q w) +
            (1 / q) * ((∑ i : Fin m, |u.ofLp i| ^ q) / lqNormPow q u) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.sum_div, ← Finset.sum_div]
      _ = 1 := by
          have hw_pos : lqNormPow q w ≠ 0 := by
            rw [← lqNorm_rpow_eq_lqNormPow hq_pos]; exact (Real.rpow_pos_of_pos hA_pos q).ne'
          have hu_pos : lqNormPow q u ≠ 0 := by
            rw [← lqNorm_rpow_eq_lqNormPow hq_pos]; exact (Real.rpow_pos_of_pos hB_pos q).ne'
          rw [← lqNormPow_apply, ← lqNormPow_apply, div_self hw_pos, div_self hu_pos]
          field_simp [hq_pos.ne']; ring
  have hrew : (∑ i : Fin m, |w.ofLp i| ^ (q - 1) * |u.ofLp i|) /
      (lqNorm q w ^ (q - 1) * lqNorm q u) =
      ∑ i : Fin m, (|w.ofLp i| ^ (q - 1) / lqNorm q w ^ (q - 1)) *
        (|u.ofLp i| / lqNorm q u) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  exact hdom.trans ((div_le_one (mul_pos hAq_pos hB_pos)).mp (hrew ▸ hsum_norm))

/-! ### 2. Adaptive Regularization Thresholds -/

/-- Printed adaptive regularization threshold
$L_f + \left(3 m^{\frac{(2-q)(q-1)}{2q}} 2^{2-q}\right)^{1/q} q^{\frac{q-1}{q}} \rho^{1/q} L_F
\,\mathrm{gap}^{\frac{q-1}{q}}$. -/
noncomputable def paperBetaThreshold (m : ℕ) (q ρ Lf LF gap : ℝ) : ℝ :=
  Lf + (3 * (m : ℝ) ^ ((2 - q) * (q - 1) / (2 * q)) * 2 ^ (2 - q)) ^ (1 / q) *
    q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q)

theorem paperBetaThreshold_def (m : ℕ) (q ρ Lf LF gap : ℝ) :
    paperBetaThreshold m q ρ Lf LF gap =
      Lf + (3 * (m : ℝ) ^ ((2 - q) * (q - 1) / (2 * q)) * 2 ^ (2 - q)) ^ (1 / q) *
        q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q) := rfl

@[simp, grind =] theorem paperBetaThreshold_apply (m : ℕ) (q ρ Lf LF gap : ℝ) :
    paperBetaThreshold m q ρ Lf LF gap =
      Lf + (3 * (m : ℝ) ^ ((2 - q) * (q - 1) / (2 * q)) * 2 ^ (2 - q)) ^ (1 / q) *
        q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q) := rfl

/-- Repaired adaptive regularization threshold
$L_f + \left(3 m^{\frac{2-q}{2}} 2^{2-q}\right)^{1/q} q^{\frac{q-1}{q}} \rho^{1/q} L_F
\,\mathrm{gap}^{\frac{q-1}{q}}$. -/
noncomputable def repairedBetaThreshold (m : ℕ) (q ρ Lf LF gap : ℝ) : ℝ :=
  Lf + (3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q)) ^ (1 / q) *
    q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q)

theorem repairedBetaThreshold_def (m : ℕ) (q ρ Lf LF gap : ℝ) :
    repairedBetaThreshold m q ρ Lf LF gap =
      Lf + (3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q)) ^ (1 / q) *
        q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q) := rfl

@[simp, grind =] theorem repairedBetaThreshold_apply (m : ℕ) (q ρ Lf LF gap : ℝ) :
    repairedBetaThreshold m q ρ Lf LF gap =
      Lf + (3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q)) ^ (1 / q) *
        q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q) := rfl

theorem le_paperBetaThreshold (m : ℕ) {q ρ Lf LF gap : ℝ} (hq : 0 < q) (hρ : 0 ≤ ρ)
    (hLF : 0 ≤ LF) (hgap : 0 ≤ gap) :
    Lf ≤ paperBetaThreshold m q ρ Lf LF gap := by
  rw [paperBetaThreshold_apply]
  have h1 : 0 ≤ 3 * (m : ℝ) ^ ((2 - q) * (q - 1) / (2 * q)) * 2 ^ (2 - q) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
      (Real.rpow_nonneg zero_le_two _)
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg h1 _) (Real.rpow_nonneg hq.le _)) (Real.rpow_nonneg hρ _)) hLF)
    (Real.rpow_nonneg hgap _))

theorem le_repairedBetaThreshold (m : ℕ) {q ρ Lf LF gap : ℝ} (hq : 0 < q) (hρ : 0 ≤ ρ)
    (hLF : 0 ≤ LF) (hgap : 0 ≤ gap) :
    Lf ≤ repairedBetaThreshold m q ρ Lf LF gap := by
  rw [repairedBetaThreshold_apply]
  have h1 : 0 ≤ 3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
      (Real.rpow_nonneg zero_le_two _)
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg h1 _) (Real.rpow_nonneg hq.le _)) (Real.rpow_nonneg hρ _)) hLF)
    (Real.rpow_nonneg hgap _))

theorem lt_repairedBetaThreshold_of_pos {m : ℕ} (hm : 1 ≤ m) {q ρ Lf LF gap : ℝ}
    (hq : 0 < q) (hρ : 0 < ρ) (hLF : 0 < LF) (hgap : 0 < gap) :
    Lf < repairedBetaThreshold m q ρ Lf LF gap := by
  rw [repairedBetaThreshold_apply]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : 0 < 3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q) :=
    mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hm_pos _))
      (Real.rpow_pos_of_pos two_pos _)
  exact lt_add_of_pos_right Lf (mul_pos (mul_pos (mul_pos (mul_pos
    (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos hq _)) (Real.rpow_pos_of_pos hρ _)) hLF)
    (Real.rpow_pos_of_pos hgap _))

theorem repairedBetaThreshold_mono_gap (m : ℕ) {q ρ Lf LF gap₁ gap₂ : ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hρ : 0 ≤ ρ) (hLF : 0 ≤ LF) (hgap₁ : 0 ≤ gap₁) (h : gap₁ ≤ gap₂) :
    repairedBetaThreshold m q ρ Lf LF gap₁ ≤ repairedBetaThreshold m q ρ Lf LF gap₂ := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  rw [repairedBetaThreshold_apply, repairedBetaThreshold_apply]
  have h1 : 0 ≤ 3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
      (Real.rpow_nonneg zero_le_two _)
  have hcoef : 0 ≤ (3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q)) ^ (1 / q) *
      q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h1 _) (Real.rpow_nonneg hq_pos.le _))
      (Real.rpow_nonneg hρ _)) hLF
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hgap₁ h (div_nonneg (sub_nonneg.mpr hq.1.le) hq_pos.le)) hcoef)

theorem paperBetaThreshold_mono_gap (m : ℕ) {q ρ Lf LF gap₁ gap₂ : ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hρ : 0 ≤ ρ) (hLF : 0 ≤ LF) (hgap₁ : 0 ≤ gap₁) (h : gap₁ ≤ gap₂) :
    paperBetaThreshold m q ρ Lf LF gap₁ ≤ paperBetaThreshold m q ρ Lf LF gap₂ := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  rw [paperBetaThreshold_apply, paperBetaThreshold_apply]
  have h1 : 0 ≤ 3 * (m : ℝ) ^ ((2 - q) * (q - 1) / (2 * q)) * 2 ^ (2 - q) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
      (Real.rpow_nonneg zero_le_two _)
  have hcoef : 0 ≤ (3 * (m : ℝ) ^ ((2 - q) * (q - 1) / (2 * q)) * 2 ^ (2 - q)) ^ (1 / q) *
      q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h1 _) (Real.rpow_nonneg hq_pos.le _))
      (Real.rpow_nonneg hρ _)) hLF
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hgap₁ h (div_nonneg (sub_nonneg.mpr hq.1.le) hq_pos.le)) hcoef)

/-- The printed threshold never exceeds the repaired threshold for $q \in (1, 2]$ and nonnegative
parameters $\rho, L_F, \mathrm{gap} \ge 0$. -/
theorem paperBetaThreshold_le_repairedBetaThreshold (m : ℕ) {q ρ Lf LF gap : ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hρ : 0 ≤ ρ) (hLF : 0 ≤ LF) (hgap : 0 ≤ gap) :
    paperBetaThreshold m q ρ Lf LF gap ≤ repairedBetaThreshold m q ρ Lf LF gap := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hm_rpow : (m : ℝ) ^ ((2 - q) * (q - 1) / (2 * q)) ≤ (m : ℝ) ^ ((2 - q) / 2) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rcases hq.2.eq_or_lt with rfl | hq_lt
      · norm_num
      · have he₁ : (2 - q) * (q - 1) / (2 * q) ≠ 0 :=
          div_ne_zero (mul_pos (sub_pos.mpr hq_lt) (sub_pos.mpr hq.1)).ne'
            (mul_pos two_pos hq_pos).ne'
        have he₂ : (2 - q) / 2 ≠ 0 := (div_pos (sub_pos.mpr hq_lt) two_pos).ne'
        simp [Real.zero_rpow he₁, Real.zero_rpow he₂]
    · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
      have hexp : (2 - q) * (q - 1) / (2 * q) ≤ (2 - q) / 2 := by
        have hdiff : (2 - q) / 2 - (2 - q) * (q - 1) / (2 * q) = (2 - q) / (2 * q) := by
          field_simp [hq_pos.ne']; ring
        linarith [div_nonneg (sub_nonneg.mpr hq.2) (mul_pos two_pos hq_pos).le]
      exact Real.rpow_le_rpow_of_exponent_le hm1 hexp
  rw [paperBetaThreshold_apply, repairedBetaThreshold_apply]
  have hbase_nn : 0 ≤ 3 * (m : ℝ) ^ ((2 - q) * (q - 1) / (2 * q)) * 2 ^ (2 - q) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
      (Real.rpow_nonneg zero_le_two _)
  have hbase_le : 3 * (m : ℝ) ^ ((2 - q) * (q - 1) / (2 * q)) * 2 ^ (2 - q) ≤
      3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_rpow (by norm_num))
      (Real.rpow_nonneg zero_le_two _)
  have htail_nn : 0 ≤ q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hq_pos.le _) (Real.rpow_nonneg hρ _))
      hLF) (Real.rpow_nonneg hgap _)
  have hpow_le := Real.rpow_le_rpow hbase_nn hbase_le (one_div_nonneg.mpr hq_pos.le)
  have hmul := mul_le_mul_of_nonneg_right hpow_le htail_nn
  linarith [show (3 * (m : ℝ) ^ ((2 - q) * (q - 1) / (2 * q)) * 2 ^ (2 - q)) ^ (1 / q) *
        (q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q)) =
      (3 * (m : ℝ) ^ ((2 - q) * (q - 1) / (2 * q)) * 2 ^ (2 - q)) ^ (1 / q) *
        q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q) by ring,
    show (3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q)) ^ (1 / q) *
        (q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q)) =
      (3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q)) ^ (1 / q) *
        q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q) by ring]

/-- Strict gap `paperBetaThreshold < repairedBetaThreshold` whenever $m \ge 2$, $q \in (1, 2)$,
and $\rho, L_F, \mathrm{gap} > 0$. -/
theorem paperBetaThreshold_lt_repairedBetaThreshold {m : ℕ} (hm : 2 ≤ m) {q ρ Lf LF gap : ℝ}
    (hq : q ∈ Set.Ioo 1 2) (hρ : 0 < ρ) (hLF : 0 < LF) (hgap : 0 < gap) :
    paperBetaThreshold m q ρ Lf LF gap < repairedBetaThreshold m q ρ Lf LF gap := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (Nat.lt_of_lt_of_le one_lt_two hm)
  have hexp : (2 - q) * (q - 1) / (2 * q) < (2 - q) / 2 := by
    have hdiff : (2 - q) / 2 - (2 - q) * (q - 1) / (2 * q) = (2 - q) / (2 * q) := by
      field_simp [hq_pos.ne']; ring
    linarith [div_pos (sub_pos.mpr hq.2) (mul_pos two_pos hq_pos)]
  have hm_lt := Real.rpow_lt_rpow_of_exponent_lt hm1 hexp
  have hbase_nn : 0 ≤ 3 * (m : ℝ) ^ ((2 - q) * (q - 1) / (2 * q)) * 2 ^ (2 - q) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
      (Real.rpow_nonneg zero_le_two _)
  have hbase_lt : 3 * (m : ℝ) ^ ((2 - q) * (q - 1) / (2 * q)) * 2 ^ (2 - q) <
      3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hm_lt (by norm_num))
      (Real.rpow_pos_of_pos two_pos _)
  have hpow_lt := Real.rpow_lt_rpow hbase_nn hbase_lt (one_div_pos.mpr hq_pos)
  have htail_pos : 0 < q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q) :=
    mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hq_pos _) (Real.rpow_pos_of_pos hρ _)) hLF)
      (Real.rpow_pos_of_pos hgap _)
  have hmul := mul_lt_mul_of_pos_right hpow_lt htail_pos
  rw [paperBetaThreshold_apply, repairedBetaThreshold_apply]
  linarith [show (3 * (m : ℝ) ^ ((2 - q) * (q - 1) / (2 * q)) * 2 ^ (2 - q)) ^ (1 / q) *
        (q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q)) =
      (3 * (m : ℝ) ^ ((2 - q) * (q - 1) / (2 * q)) * 2 ^ (2 - q)) ^ (1 / q) *
        q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q) by ring,
    show (3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q)) ^ (1 / q) *
        (q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q)) =
      (3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q)) ^ (1 / q) *
        q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q) by ring]

/-- Exact agreement `repairedBetaThreshold = paperBetaThreshold` when $q = 2$ or $m \le 1$ (for
$q \in (1, 2]$). -/
theorem repairedBetaThreshold_eq_paperBetaThreshold {m : ℕ} {q : ℝ} (hq : q ∈ Set.Ioc 1 2)
    (hspec : q = 2 ∨ m ≤ 1) (ρ Lf LF gap : ℝ) :
    repairedBetaThreshold m q ρ Lf LF gap = paperBetaThreshold m q ρ Lf LF gap := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hm_eq : (m : ℝ) ^ ((2 - q) / 2) = (m : ℝ) ^ ((2 - q) * (q - 1) / (2 * q)) := by
    rcases hspec with rfl | hm
    · norm_num
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
      · rcases hq.2.eq_or_lt with rfl | hq_lt
        · norm_num
        · have he₁ : (2 - q) / 2 ≠ 0 := (div_pos (sub_pos.mpr hq_lt) two_pos).ne'
          have he₂ : (2 - q) * (q - 1) / (2 * q) ≠ 0 :=
            div_ne_zero (mul_pos (sub_pos.mpr hq_lt) (sub_pos.mpr hq.1)).ne'
              (mul_pos two_pos hq_pos).ne'
          simp [Real.zero_rpow he₁, Real.zero_rpow he₂]
      · simp
  rw [repairedBetaThreshold_apply, paperBetaThreshold_apply, hm_eq]

/-! ### 3. Repaired Descent Sufficient Condition -/

section RepairedDescent

variable {n m : ℕ}

/-- Constraint-penalty Taylor–Hölder remainder bound along a segment `[xBar, x] ⊆ S` under
`HasLocalSmoothLICQOn` for $q \in (1, 2]$ and $\rho \ge 0$. -/
theorem lqNormPow_sub_linCon_le_of_segment_subset
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {q ρ Mf MF Lf LF : ℝ}
    {x xBar : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Set.Ioc 1 2) (hρ : 0 ≤ ρ)
    (hF : Differentiable ℝ F) (hA2 : HasLocalSmoothLICQOn f F S Mf MF Lf LF)
    (hseg : segment ℝ xBar x ⊆ S) :
    (ρ / q) * lqNormPow q (F x) - (ρ / q) * lqNormPow q (linCon F x xBar) ≤
      ρ * lqNorm q (linCon F x xBar) ^ (q - 1) *
          ((m : ℝ) ^ ((2 - q) / (2 * q)) * (LF / 2) * ‖x - xBar‖ ^ 2) +
        (3 * (m : ℝ) ^ ((2 - q) / 2) * ρ / q) * ((LF / 2) * ‖x - xBar‖ ^ 2) ^ q := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hLF_pos : 0 < LF := ((hasLocalSmoothLICQOn_iff f F S Mf MF Lf LF).mp hA2).2.2.2.1
  let v := F x
  let w := linCon F x xBar
  have hcurv := mul_div_lqNormPow_le_add_inner_add hq hρ v w
  rw [real_inner_smul_left] at hcurv
  have hnorm_sub : ‖v - w‖ ≤ (LF / 2) * ‖x - xBar‖ ^ 2 :=
    norm_sub_linCon_le_of_segment_subset hA2 hF hseg
  have hinner : ⟪signedPowVec (q - 1) w, v - w⟫_ℝ ≤
      lqNorm q w ^ (q - 1) * ((m : ℝ) ^ ((2 - q) / (2 * q)) * ((LF / 2) * ‖x - xBar‖ ^ 2)) := by
    calc ⟪signedPowVec (q - 1) w, v - w⟫_ℝ
        ≤ lqNorm q w ^ (q - 1) * lqNorm q (v - w) := inner_signedPowVec_le_lqNorm hq w (v - w)
      _ ≤ lqNorm q w ^ (q - 1) * ((m : ℝ) ^ ((2 - q) / (2 * q)) * ‖v - w‖) :=
          mul_le_mul_of_nonneg_left (lqNorm_le_mul_norm hq (v - w))
            (Real.rpow_nonneg (lqNorm_nonneg q w) _)
      _ ≤ lqNorm q w ^ (q - 1) * ((m : ℝ) ^ ((2 - q) / (2 * q)) * ((LF / 2) * ‖x - xBar‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnorm_sub (Real.rpow_nonneg (Nat.cast_nonneg m) _))
            (Real.rpow_nonneg (lqNorm_nonneg q w) _)
  have hrpow : ‖v - w‖ ^ q ≤ ((LF / 2) * ‖x - xBar‖ ^ 2) ^ q :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm_sub hq_pos.le
  have h1 := mul_le_mul_of_nonneg_left hinner hρ
  have hc2 : 0 ≤ 3 * (m : ℝ) ^ ((2 - q) / 2) * ρ / q :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg m) _)) hρ)
      hq_pos.le
  have h2 := mul_le_mul_of_nonneg_left hrpow hc2
  linarith [show ρ * (lqNorm q w ^ (q - 1) *
        ((m : ℝ) ^ ((2 - q) / (2 * q)) * ((LF / 2) * ‖x - xBar‖ ^ 2))) =
      ρ * lqNorm q w ^ (q - 1) *
        ((m : ℝ) ^ ((2 - q) / (2 * q)) * (LF / 2) * ‖x - xBar‖ ^ 2) by ring]

/-- Sharp sufficient condition on $\beta$ guaranteeing both model majorization
$\mathcal{P}^q_\rho(x^*) \le \bar{\mathcal{P}}^q_\rho(x^*; \bar{x}) +
\frac{\beta}{2}\|x^* - \bar{x}\|^2$ and sufficient penalty decrease
$\mathcal{P}^q_\rho(x^*) \le \mathcal{P}^q_\rho(\bar{x}) - \frac{\beta}{2}\|x^* - \bar{x}\|^2$
whenever the segment $[\bar{x}, x^*]$ lies in $S$. -/
theorem repaired_descent_of_beta_ge {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {q ρ Mf MF Lf LF β : ℝ}
    {xBar xStar : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Set.Ioc 1 2) (hρ : 0 < ρ)
    (hsub : HasCompactSublevels f) (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hA2 : HasLocalSmoothLICQOn f F S Mf MF Lf LF)
    (hmin : IsMinOn (subproblemObj f F q ρ xBar β) Set.univ xStar)
    (hseg : segment ℝ xBar xStar ⊆ S)
    (hβ : repairedBetaThreshold m q ρ Lf LF (penaltyFun f F q ρ xBar - objInf f) ≤ β) :
    penaltyFun f F q ρ xStar ≤ linPenaltyModel f F q ρ xStar xBar + (β / 2) * ‖xStar - xBar‖ ^ 2 ∧
      penaltyFun f F q ρ xStar ≤ penaltyFun f F q ρ xBar - (β / 2) * ‖xStar - xBar‖ ^ 2 := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq.1
  have hA2_u := (hasLocalSmoothLICQOn_iff f F S Mf MF Lf LF).mp hA2
  have hLf_pos : 0 < Lf := hA2_u.2.2.1
  have hLF_pos : 0 < LF := hA2_u.2.2.2.1
  let gap := penaltyFun f F q ρ xBar - objInf f
  have hgap_nn : 0 ≤ gap :=
    sub_nonneg.mpr ((objInf_le hsub xBar).trans (le_penaltyFun f F xBar hρ.le hq_pos))
  have hLf_le_β : Lf ≤ β :=
    (le_repairedBetaThreshold m hq_pos hρ.le hLF_pos.le hgap_nn).trans hβ
  have hβ_pos : 0 < β := hLf_pos.trans_le hLf_le_β
  have hinit_dec := linPenaltyModel_le_penaltyFun_sub_sq hq.1 hρ.le hmin
  suffices hmaj :
      penaltyFun f F q ρ xStar ≤ linPenaltyModel f F q ρ xStar xBar + (β / 2) * ‖xStar - xBar‖ ^ 2
    from ⟨hmaj, by linarith⟩
  by_cases hx_eq : xStar = xBar
  · subst hx_eq; rw [linPenaltyModel_self, sub_self, norm_zero]; ring_nf; exact le_rfl
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hf_dec := sub_linObj_le_of_segment_subset hA2 hf hseg
    rw [penaltyFun_apply, linPenaltyModel_apply, Subsingleton.elim (F xStar) 0,
      Subsingleton.elim (linCon F xStar xBar) 0, lqNormPow_zero hq_pos, mul_zero, add_zero,
      add_zero]
    nlinarith [sq_nonneg ‖xStar - xBar‖]
  have hgap_pos : 0 < gap := by
    refine hgap_nn.lt_of_ne' fun hgap_zero ↦ hx_eq ?_
    have hpen_eq : penaltyFun f F q ρ xBar = objInf f := by dsimp only [gap] at hgap_zero; linarith
    have hfx_le : f xBar ≤ objInf f := (le_penaltyFun f F xBar hρ.le hq_pos).trans_eq hpen_eq
    have hfx_eq : f xBar = objInf f := le_antisymm hfx_le (objInf_le hsub xBar)
    have hFx_zero : F xBar = 0 := by
      have hpen_exp := penaltyFun_apply f F q ρ xBar
      have hterm0 : (ρ / q) * lqNormPow q (F xBar) = 0 := by linarith
      have hlq0 : lqNormPow q (F xBar) = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (div_pos hρ hq_pos).ne'
      exact (lqNormPow_eq_zero_iff hq_pos).mp hlq0
    have hmin_f : IsMinOn f Set.univ xBar := fun y _ ↦ hfx_eq ▸ objInf_le hsub y
    have hgrad_f0 : gradient f xBar = 0 := by
      have hfderiv0 := IsLocalMin.fderiv_eq_zero (hmin_f.isLocalMin univ_mem)
      rw [gradient, hfderiv0, map_zero]
    have hgrad_sub0 : gradient (subproblemObj f F q ρ xBar β) xBar = 0 := by
      rw [gradient_subproblemObj_self hq.1 ρ β (hf xBar) (hF xBar),
        gradient_penaltyFun hq.1 ρ (hf xBar) (hF xBar), hgrad_f0, hFx_zero, signedPowVec_zero,
        smul_zero, map_zero, add_zero]
    have hmin_bar :=
      (isMinOn_subproblemObj_iff_gradient_eq_zero f F hq.1 hρ.le hβ_pos.le xBar xBar).mpr
        hgrad_sub0
    exact (existsUnique_isMinOn_subproblemObj f F hq.1 hρ.le hβ_pos xBar).unique hmin hmin_bar
  have hLf_lt_β : Lf < β :=
    (lt_repairedBetaThreshold_of_pos hm_pos hq_pos hρ hLF_pos hgap_pos).trans_le hβ
  let B := β - Lf
  have hB_pos : 0 < B := sub_pos.mpr hLf_lt_β
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  let Ltil := (m : ℝ) ^ ((2 - q) / (2 * q)) * LF
  have hLtil_pos : 0 < Ltil := mul_pos (Real.rpow_pos_of_pos hm_real_pos _) hLF_pos
  have hLtil_pow : Ltil ^ q = (m : ℝ) ^ ((2 - q) / 2) * LF ^ q := by
    dsimp only [Ltil]
    rw [Real.mul_rpow (Real.rpow_nonneg hm_real_pos.le _) hLF_pos.le,
      ← Real.rpow_mul hm_real_pos.le]
    congr 2; field_simp [hq_pos.ne']
  let w := linCon F xStar xBar
  let Δ := ‖xStar - xBar‖
  have hΔ_pos : 0 < Δ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_eq)
  have hf_dec := sub_linObj_le_of_segment_subset hA2 hf hseg
  have hfeas_dec := lqNormPow_sub_linCon_le_of_segment_subset hq hρ.le hF hA2 hseg
  -- Bound `(ρ / q) * lqNormPow q w ≤ gap - B * Δ ^ 2`
  have hw_le_gap : (ρ / q) * lqNormPow q w ≤ gap - B * Δ ^ 2 := by
    have hmod_eq := linPenaltyModel_apply f F q ρ xStar xBar
    have hfx_ge := objInf_le hsub xStar
    dsimp only [w, gap, B, Δ] at hmod_eq hinit_dec hf_dec ⊢
    nlinarith [sq_nonneg ‖xStar - xBar‖]
  have hBΔ_le_gap : B * Δ ^ 2 ≤ gap := by
    linarith [mul_nonneg (div_pos hρ hq_pos).le (lqNormPow_nonneg q w)]
  -- Apply Young's inequality with `p = q / (q - 1)` and `q` using `Ltil`
  have hyoung : ρ * lqNorm q w ^ (q - 1) ≤
      ((q - 1) / q) * (B / Ltil) +
        (ρ / q ^ (2 - q)) * (Ltil / B) ^ (q - 1) * ((ρ / q) * lqNormPow q w) ^ (q - 1) := by
    let a := (B / Ltil) ^ ((q - 1) / q)
    let b := ρ * lqNorm q w ^ (q - 1) * (Ltil / B) ^ ((q - 1) / q)
    have hpq : (q / (q - 1)).HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hq1_pos).mpr (by linarith), ?_⟩
      rw [inv_div]; field_simp [hq_pos.ne']; ring
    have hy := Real.young_inequality_of_nonneg (a := a) (b := b)
      (Real.rpow_nonneg (div_pos hB_pos hLtil_pos).le _)
      (mul_nonneg (mul_nonneg hρ.le (Real.rpow_nonneg (lqNorm_nonneg q w) _))
        (Real.rpow_nonneg (div_pos hLtil_pos hB_pos).le _)) hpq
    have hab : a * b = ρ * lqNorm q w ^ (q - 1) := by
      dsimp only [a, b]
      have hprod : (B / Ltil) ^ ((q - 1) / q) * (Ltil / B) ^ ((q - 1) / q) = 1 := by
        rw [← Real.mul_rpow (div_pos hB_pos hLtil_pos).le (div_pos hLtil_pos hB_pos).le,
          div_mul_div_cancel₀ hLtil_pos.ne', div_self hB_pos.ne', Real.one_rpow]
      calc (B / Ltil) ^ ((q - 1) / q) * (ρ * lqNorm q w ^ (q - 1) * (Ltil / B) ^ ((q - 1) / q))
          = ((B / Ltil) ^ ((q - 1) / q) * (Ltil / B) ^ ((q - 1) / q)) *
              (ρ * lqNorm q w ^ (q - 1)) := by ring
        _ = ρ * lqNorm q w ^ (q - 1) := by rw [hprod, one_mul]
    have ha_pow : a ^ (q / (q - 1)) / (q / (q - 1)) = ((q - 1) / q) * (B / Ltil) := by
      dsimp only [a]
      have hdiv : ((q - 1) / q) * (q / (q - 1)) = 1 := by
        field_simp [hq_pos.ne', hq1_pos.ne']
      rw [← Real.rpow_mul (div_pos hB_pos hLtil_pos).le, hdiv, Real.rpow_one]
      field_simp [hq_pos.ne']
    have hb_pow : b ^ q / q =
        (ρ / q ^ (2 - q)) * (Ltil / B) ^ (q - 1) * ((ρ / q) * lqNormPow q w) ^ (q - 1) := by
      dsimp only [b]
      rw [Real.mul_rpow (mul_nonneg hρ.le (Real.rpow_nonneg (lqNorm_nonneg q w) _))
          (Real.rpow_nonneg (div_pos hLtil_pos hB_pos).le _),
        Real.mul_rpow hρ.le (Real.rpow_nonneg (lqNorm_nonneg q w) _),
        ← Real.rpow_mul (lqNorm_nonneg q w), mul_comm (q - 1) q,
        Real.rpow_mul (lqNorm_nonneg q w), lqNorm_rpow_eq_lqNormPow hq_pos,
        ← Real.rpow_mul (div_pos hLtil_pos hB_pos).le, div_mul_cancel₀ _ hq_pos.ne',
        Real.mul_rpow (div_pos hρ hq_pos).le (lqNormPow_nonneg q w),
        Real.div_rpow hρ.le hq_pos.le]
      have hρ_split : ρ ^ q = ρ * ρ ^ (q - 1) := by
        conv_lhs => rw [show q = 1 + (q - 1) by ring]
        rw [Real.rpow_add hρ, Real.rpow_one]
      rw [hρ_split]
      field_simp [hq_pos.ne', (Real.rpow_pos_of_pos hq_pos (q - 1)).ne',
        (Real.rpow_pos_of_pos hq_pos (2 - q)).ne']
      have hqpow : q ^ (2 - q) * q ^ (q - 1) = q := by
        rw [← Real.rpow_add hq_pos, show (2 - q) + (q - 1) = 1 by ring, Real.rpow_one]
      calc lqNormPow q w ^ (q - 1) * q ^ (2 - q) * q ^ (q - 1)
          = lqNormPow q w ^ (q - 1) * (q ^ (2 - q) * q ^ (q - 1)) := by ring
        _ = q * lqNormPow q w ^ (q - 1) := by rw [hqpow, mul_comm]
    linarith
  -- Bound the `(ρ / q * lqNormPow q w) ^ (q - 1)` term via concavity and `hβ`
  have hconc : (gap - B * Δ ^ 2) ^ (q - 1) ≤
      2 ^ (2 - q) * gap ^ (q - 1) - B ^ (q - 1) * Δ ^ (2 * (q - 1)) := by
    have hc := rpow_sub_le_two_rpow_mul_sub (mul_nonneg hB_pos.le (sq_nonneg Δ)) hBΔ_le_gap
      ⟨hq1_pos, by linarith [hq.2]⟩
    have h1 : 1 - (q - 1) = 2 - q := by ring
    have h2 : (B * Δ ^ 2) ^ (q - 1) = B ^ (q - 1) * Δ ^ (2 * (q - 1)) := by
      rw [Real.mul_rpow hB_pos.le (sq_nonneg Δ), ← Real.rpow_two Δ,
        ← Real.rpow_mul (norm_nonneg _)]
    rwa [h1, h2] at hc
  -- Raise `repairedBetaThreshold - Lf ≤ B` to the `q`-th power
  have hB_pow_ge :
      3 * 2 ^ (2 - q) * q ^ (q - 1) * ρ * Ltil ^ q * gap ^ (q - 1) ≤ B ^ q := by
    have hsub_le : (3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q)) ^ (1 / q) *
        q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q) ≤ B := by
      have hβ' := hβ; rw [repairedBetaThreshold_apply] at hβ'
      dsimp only [B, gap] at hβ' ⊢; linarith
    have hLHS_nn : 0 ≤ (3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q)) ^ (1 / q) *
        q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q) := by
      positivity
    have hrpow_q := Real.rpow_le_rpow hLHS_nn hsub_le hq_pos.le
    have hsimpl : ((3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q)) ^ (1 / q) *
        q ^ ((q - 1) / q) * ρ ^ (1 / q) * LF * gap ^ ((q - 1) / q)) ^ q =
        3 * 2 ^ (2 - q) * q ^ (q - 1) * ρ * Ltil ^ q * gap ^ (q - 1) := by
      have hc0 : 0 ≤ 3 * (m : ℝ) ^ ((2 - q) / 2) * 2 ^ (2 - q) := by positivity
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hLF_pos.le,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hc0, ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hρ.le,
        ← Real.rpow_mul hgap_pos.le, one_div_mul_cancel hq_pos.ne',
        div_mul_cancel₀ _ hq_pos.ne', Real.rpow_one, Real.rpow_one, hLtil_pow]
      ring
    rwa [hsimpl] at hrpow_q
  have hlead_le : (3 * 2 ^ (2 - q) * ρ / q ^ (2 - q)) * (Ltil / B) ^ (q - 1) * gap ^ (q - 1) ≤
      B / (q * Ltil) := by
    rw [Real.div_rpow hLtil_pos.le hB_pos.le]
    have hq_rel : q / q ^ (2 - q) = q ^ (q - 1) := by
      have hq1 : q ^ (1 : ℝ) = q := Real.rpow_one q
      calc q / q ^ (2 - q) = q ^ (1 : ℝ) / q ^ (2 - q) := by rw [hq1]
        _ = q ^ (1 - (2 - q)) := (Real.rpow_sub hq_pos 1 (2 - q)).symm
        _ = q ^ (q - 1) := by ring_nf
    have hB_split : B ^ (q - 1) * B = B ^ q := by
      conv_rhs => rw [show q = (q - 1) + 1 by ring]
      rw [Real.rpow_add hB_pos, Real.rpow_one]
    have hL_split : Ltil ^ (q - 1) * Ltil = Ltil ^ q := by
      conv_rhs => rw [show q = (q - 1) + 1 by ring]
      rw [Real.rpow_add hLtil_pos, Real.rpow_one]
    have hrewrite : (3 * 2 ^ (2 - q) * ρ / q ^ (2 - q)) * (Ltil ^ (q - 1) / B ^ (q - 1)) *
        gap ^ (q - 1) =
        (3 * 2 ^ (2 - q) * ρ * Ltil ^ (q - 1) * gap ^ (q - 1)) /
          (q ^ (2 - q) * B ^ (q - 1)) := by ring
    rw [hrewrite, div_le_div_iff₀
      (mul_pos (Real.rpow_pos_of_pos hq_pos _) (Real.rpow_pos_of_pos hB_pos _))
      (mul_pos hq_pos hLtil_pos)]
    calc 3 * 2 ^ (2 - q) * ρ * Ltil ^ (q - 1) * gap ^ (q - 1) * (q * Ltil)
        = 3 * 2 ^ (2 - q) * (q / q ^ (2 - q)) * ρ * (Ltil ^ (q - 1) * Ltil) * gap ^ (q - 1) *
            q ^ (2 - q) := by
            field_simp [(Real.rpow_pos_of_pos hq_pos (2 - q)).ne']
      _ = (3 * 2 ^ (2 - q) * q ^ (q - 1) * ρ * Ltil ^ q * gap ^ (q - 1)) * q ^ (2 - q) := by
            rw [hq_rel, hL_split]
      _ ≤ B ^ q * q ^ (2 - q) :=
            mul_le_mul_of_nonneg_right hB_pow_ge (Real.rpow_nonneg hq_pos.le _)
      _ = B * (q ^ (2 - q) * B ^ (q - 1)) := by rw [← hB_split]; ring
  -- Combine Young + factor 3 + concavity to get (21) with `Ltil`
  have hgrad_bound : ρ * lqNorm q w ^ (q - 1) ≤
      B / Ltil - (3 * ρ * Ltil ^ (q - 1) / q ^ (2 - q)) * Δ ^ (2 * (q - 1)) := by
    have hmon := Real.rpow_le_rpow (mul_nonneg (div_pos hρ hq_pos).le (lqNormPow_nonneg q w))
      hw_le_gap hq1_pos.le
    have hfac_nn : 0 ≤ (ρ / q ^ (2 - q)) * (Ltil / B) ^ (q - 1) :=
      mul_nonneg (div_nonneg hρ.le (Real.rpow_nonneg hq_pos.le _))
        (Real.rpow_nonneg (div_pos hLtil_pos hB_pos).le _)
    have hstep1 : (ρ / q ^ (2 - q)) * (Ltil / B) ^ (q - 1) *
        ((ρ / q) * lqNormPow q w) ^ (q - 1) ≤
        (3 * ρ / q ^ (2 - q)) * (Ltil / B) ^ (q - 1) * (gap - B * Δ ^ 2) ^ (q - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hmon hfac_nn
      have hnn : 0 ≤ (ρ / q ^ (2 - q)) * (Ltil / B) ^ (q - 1) * (gap - B * Δ ^ 2) ^ (q - 1) :=
        mul_nonneg hfac_nn (Real.rpow_nonneg (sub_nonneg.mpr hBΔ_le_gap) _)
      linarith [show (3 * ρ / q ^ (2 - q)) * (Ltil / B) ^ (q - 1) * (gap - B * Δ ^ 2) ^ (q - 1) =
        3 * ((ρ / q ^ (2 - q)) * (Ltil / B) ^ (q - 1) * (gap - B * Δ ^ 2) ^ (q - 1)) by ring]
    have hstep2 : (3 * ρ / q ^ (2 - q)) * (Ltil / B) ^ (q - 1) * (gap - B * Δ ^ 2) ^ (q - 1) ≤
        (3 * 2 ^ (2 - q) * ρ / q ^ (2 - q)) * (Ltil / B) ^ (q - 1) * gap ^ (q - 1) -
          (3 * ρ * Ltil ^ (q - 1) / q ^ (2 - q)) * Δ ^ (2 * (q - 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hconc (by positivity :
        0 ≤ (3 * ρ / q ^ (2 - q)) * (Ltil / B) ^ (q - 1))
      have hcancel : (3 * ρ / q ^ (2 - q)) * (Ltil / B) ^ (q - 1) * B ^ (q - 1) =
          3 * ρ * Ltil ^ (q - 1) / q ^ (2 - q) := by
        rw [Real.div_rpow hLtil_pos.le hB_pos.le]
        field_simp [(Real.rpow_pos_of_pos hB_pos (q - 1)).ne',
          (Real.rpow_pos_of_pos hq_pos (2 - q)).ne']
      have heq1 : (3 * ρ / q ^ (2 - q)) * (Ltil / B) ^ (q - 1) *
          (2 ^ (2 - q) * gap ^ (q - 1) - B ^ (q - 1) * Δ ^ (2 * (q - 1))) =
          (3 * 2 ^ (2 - q) * ρ / q ^ (2 - q)) * (Ltil / B) ^ (q - 1) * gap ^ (q - 1) -
            ((3 * ρ / q ^ (2 - q)) * (Ltil / B) ^ (q - 1) * B ^ (q - 1)) *
              Δ ^ (2 * (q - 1)) := by ring
      rw [hcancel] at heq1; linarith
    have hsum_B : ((q - 1) / q) * (B / Ltil) + B / (q * Ltil) = B / Ltil := by
      field_simp [hq_pos.ne', hLtil_pos.ne']; ring
    linarith
  -- Substitute into `hfeas_dec` to cancel the remainder via `sub_inv_rpow_pos_of_mem_Ioc`
  have hfeas_final : (ρ / q) * lqNormPow q (F xStar) - (ρ / q) * lqNormPow q w ≤
      (B / 2) * Δ ^ 2 := by
    have hmul_step := mul_le_mul_of_nonneg_right hgrad_bound
      (mul_nonneg (div_pos hLtil_pos two_pos).le (sq_nonneg Δ))
    have hL_split : Ltil ^ (q - 1) * Ltil = Ltil ^ q := by
      conv_rhs => rw [show q = (q - 1) + 1 by ring]
      rw [Real.rpow_add hLtil_pos, Real.rpow_one]
    have hΔ_split : Δ ^ (2 * (q - 1)) * Δ ^ 2 = Δ ^ (2 * q) := by
      rw [← Real.rpow_two Δ, ← Real.rpow_add hΔ_pos]; congr 1; ring
    have hrem1 : (B / Ltil - (3 * ρ * Ltil ^ (q - 1) / q ^ (2 - q)) * Δ ^ (2 * (q - 1))) *
        ((Ltil / 2) * Δ ^ 2) =
        (B / 2) * Δ ^ 2 -
          3 * (m : ℝ) ^ ((2 - q) / 2) * ρ * LF ^ q * (1 / (2 * q ^ (2 - q))) * Δ ^ (2 * q) := by
      calc (B / Ltil - (3 * ρ * Ltil ^ (q - 1) / q ^ (2 - q)) * Δ ^ (2 * (q - 1))) *
              ((Ltil / 2) * Δ ^ 2)
          = (B / Ltil) * (Ltil / 2) * Δ ^ 2 -
              3 * ρ * (Ltil ^ (q - 1) * Ltil) * (1 / (2 * q ^ (2 - q))) *
                (Δ ^ (2 * (q - 1)) * Δ ^ 2) := by ring
        _ = (B / 2) * Δ ^ 2 -
              3 * (m : ℝ) ^ ((2 - q) / 2) * ρ * LF ^ q * (1 / (2 * q ^ (2 - q))) * Δ ^ (2 * q) := by
              rw [div_mul_div_cancel₀ hLtil_pos.ne', hL_split, hLtil_pow, hΔ_split]; ring
    have hrem2 : (3 * (m : ℝ) ^ ((2 - q) / 2) * ρ / q) * ((LF / 2) * Δ ^ 2) ^ q =
        3 * (m : ℝ) ^ ((2 - q) / 2) * ρ * LF ^ q * (1 / (q * 2 ^ q)) * Δ ^ (2 * q) := by
      rw [Real.mul_rpow (div_pos hLF_pos two_pos).le (sq_nonneg Δ),
        Real.div_rpow hLF_pos.le zero_le_two, ← Real.rpow_two Δ, ← Real.rpow_mul (norm_nonneg _),
        mul_comm 2 q]
      ring
    have hpos_diff := sub_inv_rpow_pos_of_mem_Ioc hq
    have hnonpos : 0 ≤ 3 * (m : ℝ) ^ ((2 - q) / 2) * ρ * LF ^ q *
        (1 / (2 * q ^ (2 - q)) - 1 / (q * 2 ^ q)) * Δ ^ (2 * q) :=
      mul_nonneg (mul_nonneg (by positivity) hpos_diff.le) (Real.rpow_nonneg (norm_nonneg _) _)
    have hfeas' : (ρ / q) * lqNormPow q (F xStar) - (ρ / q) * lqNormPow q w ≤
        ρ * lqNorm q w ^ (q - 1) * ((Ltil / 2) * Δ ^ 2) +
          (3 * (m : ℝ) ^ ((2 - q) / 2) * ρ / q) * ((LF / 2) * Δ ^ 2) ^ q := by
      dsimp only [w, Ltil, Δ] at hfeas_dec ⊢
      linarith [show (m : ℝ) ^ ((2 - q) / (2 * q)) * (LF / 2) * ‖xStar - xBar‖ ^ 2 =
        (((m : ℝ) ^ ((2 - q) / (2 * q)) * LF) / 2) * ‖xStar - xBar‖ ^ 2 by ring]
    linarith
  rw [penaltyFun_apply, linPenaltyModel_apply]
  dsimp only [w, B, Δ] at hf_dec hfeas_final ⊢
  linarith

/-- Convex-domain specialization of `repaired_descent_of_beta_ge` when $S$ is convex and
$\bar{x}, x^* \in S$. -/
theorem repaired_descent_of_beta_ge_convex {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {q ρ Mf MF Lf LF β : ℝ}
    {xBar xStar : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Set.Ioc 1 2) (hρ : 0 < ρ)
    (hsub : HasCompactSublevels f) (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hconv : Convex ℝ S) (hA2 : HasLocalSmoothLICQOn f F S Mf MF Lf LF)
    (hxBar : xBar ∈ S) (hxStar : xStar ∈ S)
    (hmin : IsMinOn (subproblemObj f F q ρ xBar β) Set.univ xStar)
    (hβ : repairedBetaThreshold m q ρ Lf LF (penaltyFun f F q ρ xBar - objInf f) ≤ β) :
    penaltyFun f F q ρ xStar ≤ linPenaltyModel f F q ρ xStar xBar + (β / 2) * ‖xStar - xBar‖ ^ 2 ∧
      penaltyFun f F q ρ xStar ≤ penaltyFun f F q ρ xBar - (β / 2) * ‖xStar - xBar‖ ^ 2 :=
  repaired_descent_of_beta_ge hq hρ hsub hf hF hA2 hmin (hconv.segment_subset hxBar hxStar) hβ

/-- Specialization of `repaired_descent_of_beta_ge` to `paperBetaThreshold` in the exact regime
$q = 2 \lor m \le 1$. -/
theorem paper_descent_of_beta_ge_of_special {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {q ρ Mf MF Lf LF β : ℝ}
    {xBar xStar : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Set.Ioc 1 2) (hspec : q = 2 ∨ m ≤ 1)
    (hρ : 0 < ρ) (hsub : HasCompactSublevels f) (hf : Differentiable ℝ f)
    (hF : Differentiable ℝ F) (hA2 : HasLocalSmoothLICQOn f F S Mf MF Lf LF)
    (hmin : IsMinOn (subproblemObj f F q ρ xBar β) Set.univ xStar)
    (hseg : segment ℝ xBar xStar ⊆ S)
    (hβ : paperBetaThreshold m q ρ Lf LF (penaltyFun f F q ρ xBar - objInf f) ≤ β) :
    penaltyFun f F q ρ xStar ≤ linPenaltyModel f F q ρ xStar xBar + (β / 2) * ‖xStar - xBar‖ ^ 2 ∧
      penaltyFun f F q ρ xStar ≤ penaltyFun f F q ρ xBar - (β / 2) * ‖xStar - xBar‖ ^ 2 :=
  repaired_descent_of_beta_ge hq hρ hsub hf hF hA2 hmin hseg
    ((repairedBetaThreshold_eq_paperBetaThreshold hq hspec ρ Lf LF _).trans_le hβ)

/-- Implementability criterion: if $(x_k)$ is generated by unconstrained subproblem minimization
with $\beta_{k+1} \ge \max\{\underline{\beta}, \text{`repairedBetaThreshold` at } x_k\}$ and all
iterates remain in a convex set $S$ satisfying `HasLocalSmoothLICQOn`, then $(x_k, \beta_k)$ forms
a valid `IsQLPSequence`. -/
theorem exists_qlpSequence_of_repairedBetaThreshold {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {q ρ βUnder Mf MF Lf LF : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ} (hq : q ∈ Set.Ioc 1 2) (hρ : 0 < ρ)
    (hβUnder : 1 ≤ βUnder) (hsub : HasCompactSublevels f) (hf : Differentiable ℝ f)
    (hF : Differentiable ℝ F) (hconv : Convex ℝ S)
    (hA2 : HasLocalSmoothLICQOn f F S Mf MF Lf LF) (hxS : ∀ k, x k ∈ S)
    (hβ_under : ∀ k, βUnder ≤ β (k + 1))
    (hβ_thr : ∀ k, repairedBetaThreshold m q ρ Lf LF (penaltyFun f F q ρ (x k) - objInf f) ≤
      β (k + 1))
    (hmin : ∀ k, IsMinOn (subproblemObj f F q ρ (x k) (β (k + 1))) Set.univ (x (k + 1))) :
    IsQLPSequence f F q ρ βUnder x β :=
  (isQLPSequence_iff f F q ρ βUnder x β).mpr ⟨hρ, hβUnder, fun k ↦ ⟨hβ_under k, hmin k,
    (repaired_descent_of_beta_ge_convex hq hρ hsub hf hF hconv hA2 (hxS k) (hxS (k + 1))
      (hmin k) (hβ_thr k)).1⟩⟩

end RepairedDescent

/-! ### 4. Geometric Backtracking Upper Bound -/

section Backtracking

variable {n m : ℕ}

/-- Repaired geometric backtracking regularization ceiling
$\mu \cdot \mathrm{repairedBetaThreshold}(m, q, \rho, L_f, L_F, \bar{P} - \bar{f})$. -/
noncomputable def repairedBarBetaBound (m : ℕ) (q ρ μ Lf LF PBar fInf : ℝ) : ℝ :=
  μ * repairedBetaThreshold m q ρ Lf LF (PBar - fInf)

theorem repairedBarBetaBound_def (m : ℕ) (q ρ μ Lf LF PBar fInf : ℝ) :
    repairedBarBetaBound m q ρ μ Lf LF PBar fInf =
      μ * repairedBetaThreshold m q ρ Lf LF (PBar - fInf) := rfl

@[simp, grind =] theorem repairedBarBetaBound_apply (m : ℕ) (q ρ μ Lf LF PBar fInf : ℝ) :
    repairedBarBetaBound m q ρ μ Lf LF PBar fInf =
      μ * repairedBetaThreshold m q ρ Lf LF (PBar - fInf) := rfl

/-- Printed geometric backtracking regularization ceiling
$\mu \cdot \mathrm{paperBetaThreshold}(m, q, \rho, L_f, L_F, \bar{P} - \bar{f})$. -/
noncomputable def paperBarBetaBound (m : ℕ) (q ρ μ Lf LF PBar fInf : ℝ) : ℝ :=
  μ * paperBetaThreshold m q ρ Lf LF (PBar - fInf)

theorem paperBarBetaBound_def (m : ℕ) (q ρ μ Lf LF PBar fInf : ℝ) :
    paperBarBetaBound m q ρ μ Lf LF PBar fInf =
      μ * paperBetaThreshold m q ρ Lf LF (PBar - fInf) := rfl

@[simp, grind =] theorem paperBarBetaBound_apply (m : ℕ) (q ρ μ Lf LF PBar fInf : ℝ) :
    paperBarBetaBound m q ρ μ Lf LF PBar fInf =
      μ * paperBetaThreshold m q ρ Lf LF (PBar - fInf) := rfl

theorem repairedBarBetaBound_eq_paperBarBetaBound {q : ℝ} (hq : q ∈ Set.Ioc 1 2)
    (hspec : q = 2 ∨ m ≤ 1) (ρ μ Lf LF PBar fInf : ℝ) :
    repairedBarBetaBound m q ρ μ Lf LF PBar fInf = paperBarBetaBound m q ρ μ Lf LF PBar fInf := by
  rw [repairedBarBetaBound_apply, paperBarBetaBound_apply,
    repairedBetaThreshold_eq_paperBetaThreshold hq hspec]

/-- Finite-step termination and upper bound for geometric backtracking: starting from
$\underline{\beta} \ge 1$ and multiplying by $\mu > 1$ until the quadratic model majorization
holds, if $\bar{x}$ and all trial minimizers $x^{(j)}$ lie in a convex set $S$ on which
`HasLocalSmoothLICQOn` holds and $\mathcal{P}^q_\rho(\bar{x}) \le \bar{P}$, then there is a first
accepted trial index $j_{\mathrm{acc}} \in \mathbb{N}$ whose regularization parameter
$\beta_{\mathrm{acc}} = \mu^{j_{\mathrm{acc}}} \underline{\beta}$ satisfies
$\underline{\beta} \le \beta_{\mathrm{acc}}$, both descent inequalities, rejection of all prior
trials $i < j_{\mathrm{acc}}$, and
$\beta_{\mathrm{acc}} \le \max\{\underline{\beta}, \text{`repairedBarBetaBound`}\}$. -/
theorem exists_backtracking_step_le_repairedBarBetaBound
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {q ρ βUnder μ Mf MF Lf LF PBar : ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {xTrial : ℕ → EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ Set.Ioc 1 2) (hρ : 0 < ρ) (hβUnder : 1 ≤ βUnder) (hμ : 1 < μ)
    (hsub : HasCompactSublevels f) (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hconv : Convex ℝ S) (hA2 : HasLocalSmoothLICQOn f F S Mf MF Lf LF)
    (hxBar : xBar ∈ S) (hPBar : penaltyFun f F q ρ xBar ≤ PBar)
    (hxTrialS : ∀ j, xTrial j ∈ S)
    (hminTrial : ∀ j, IsMinOn (subproblemObj f F q ρ xBar (μ ^ j * βUnder)) Set.univ (xTrial j)) :
    ∃ jAcc : ℕ,
      let βAcc := μ ^ jAcc * βUnder
      βUnder ≤ βAcc ∧
        (∀ i < jAcc, linPenaltyModel f F q ρ (xTrial i) xBar +
          ((μ ^ i * βUnder) / 2) * ‖xTrial i - xBar‖ ^ 2 < penaltyFun f F q ρ (xTrial i)) ∧
        penaltyFun f F q ρ (xTrial jAcc) ≤
          linPenaltyModel f F q ρ (xTrial jAcc) xBar + (βAcc / 2) * ‖xTrial jAcc - xBar‖ ^ 2 ∧
        penaltyFun f F q ρ (xTrial jAcc) ≤
          penaltyFun f F q ρ xBar - (βAcc / 2) * ‖xTrial jAcc - xBar‖ ^ 2 ∧
        βAcc ≤ max βUnder (repairedBarBetaBound m q ρ μ Lf LF PBar (objInf f)) := by
  classical
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hβU_pos : 0 < βUnder := zero_lt_one.trans_le hβUnder
  have hLF_pos : 0 < LF := ((hasLocalSmoothLICQOn_iff f F S Mf MF Lf LF).mp hA2).2.2.2.1
  let thr := repairedBetaThreshold m q ρ Lf LF (penaltyFun f F q ρ xBar - objInf f)
  let accPred : ℕ → Prop := fun j ↦
    penaltyFun f F q ρ (xTrial j) ≤
      linPenaltyModel f F q ρ (xTrial j) xBar + ((μ ^ j * βUnder) / 2) * ‖xTrial j - xBar‖ ^ 2
  have hex : ∃ j : ℕ, accPred j := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (thr / βUnder) hμ
    refine ⟨J, ?_⟩
    have hthr_le : thr ≤ μ ^ J * βUnder := ((div_lt_iff₀ hβU_pos).mp hJ).le
    exact (repaired_descent_of_beta_ge_convex hq hρ hsub hf hF hconv hA2 hxBar (hxTrialS J)
      (hminTrial J) hthr_le).1
  let jAcc := Nat.find hex
  have hjAcc_spec : accPred jAcc := Nat.find_spec hex
  have hβAcc_ge : βUnder ≤ μ ^ jAcc * βUnder := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hμ.le) hβU_pos.le
  have hdec : penaltyFun f F q ρ (xTrial jAcc) ≤
      penaltyFun f F q ρ xBar - ((μ ^ jAcc * βUnder) / 2) * ‖xTrial jAcc - xBar‖ ^ 2 := by
    linarith [linPenaltyModel_le_penaltyFun_sub_sq hq.1 hρ.le (hminTrial jAcc), hjAcc_spec]
  have hprior : ∀ i < jAcc, linPenaltyModel f F q ρ (xTrial i) xBar +
      ((μ ^ i * βUnder) / 2) * ‖xTrial i - xBar‖ ^ 2 < penaltyFun f F q ρ (xTrial i) :=
    fun i hi ↦ not_le.mp (Nat.find_min hex hi)
  refine ⟨jAcc, hβAcc_ge, hprior, hjAcc_spec, hdec, ?_⟩
  rcases Nat.eq_zero_or_pos jAcc with hj0 | hj_pos
  · rw [hj0, pow_zero, one_mul]; exact le_max_left _ _
  · obtain ⟨i, hi_eq⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
    have hi_lt : i < jAcc := by omega
    have hnot_thr : ¬ thr ≤ μ ^ i * βUnder := fun hle ↦
      (Nat.find_min hex hi_lt)
        (repaired_descent_of_beta_ge_convex hq hρ hsub hf hF hconv hA2 hxBar (hxTrialS i)
          (hminTrial i) hle).1
    have hlt_thr : μ ^ i * βUnder < thr := not_le.mp hnot_thr
    have hgap_nn : 0 ≤ penaltyFun f F q ρ xBar - objInf f :=
      sub_nonneg.mpr ((objInf_le hsub xBar).trans (le_penaltyFun f F xBar hρ.le hq_pos))
    have hthr_mono : thr ≤ repairedBetaThreshold m q ρ Lf LF (PBar - objInf f) :=
      repairedBetaThreshold_mono_gap m hq hρ.le hLF_pos.le hgap_nn (sub_le_sub_right hPBar _)
    have hstep_bound : μ ^ jAcc * βUnder ≤
        repairedBarBetaBound m q ρ μ Lf LF PBar (objInf f) := by
      rw [hi_eq, pow_succ', mul_assoc, repairedBarBetaBound_apply]
      exact mul_le_mul_of_nonneg_left (hlt_thr.le.trans hthr_mono) (zero_lt_one.trans hμ).le
    exact hstep_bound.trans (le_max_right _ _)

/-- Sequence-level backtracking regularization bound: along any `IsQLPSequence` satisfying
`BoundedOnUnitViolation` and `InitViolationBound` where each $\beta_{k+1}$ is bounded by
$\max\{\underline{\beta}, \mu \cdot \mathrm{repairedBetaThreshold}(\ldots,
\mathcal{P}^q_\rho(x_k) - \bar{f})\}$, the sequence $(\beta_{k+1})_{k \ge 0}$ is bounded above and
its supremum `barBeta β` is at most
$\max\{\underline{\beta}, \mathrm{repairedBarBetaBound}(m, q, \rho, \mu, L_f, L_F,
\bar{P}, \bar{f})\}$. -/
theorem barBeta_le_max_repairedBarBetaBound
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ βUnder μ Lf LF αBar c₀ : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hμ : 0 ≤ μ) (hLF : 0 ≤ LF)
    (hsub : HasCompactSublevels f) (hbnd : BoundedOnUnitViolation f F αBar)
    (hinit : InitViolationBound F q ρ c₀ (x 0)) (hqlp : IsQLPSequence f F q ρ βUnder x β)
    (hbt : ∀ k, β (k + 1) ≤ max βUnder
      (repairedBarBetaBound m q ρ μ Lf LF (penaltyFun f F q ρ (x k)) (objInf f))) :
    BddAbove (Set.range fun k : ℕ ↦ β (k + 1)) ∧
      barBeta β ≤ max βUnder (repairedBarBetaBound m q ρ μ Lf LF (barP αBar c₀) (objInf f)) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hρ_pos : 0 < ρ := hqlp.rho_pos
  have hPk_le : ∀ k, penaltyFun f F q ρ (x k) ≤ barP αBar c₀ := fun k ↦
    (hqlp.antitone_penaltyFun hq.1 (Nat.zero_le k)).trans
      (penaltyFun_le_barP_of_initViolationBound hq hρ_pos hbnd hinit)
  have hall : ∀ k, β (k + 1) ≤
      max βUnder (repairedBarBetaBound m q ρ μ Lf LF (barP αBar c₀) (objInf f)) := fun k ↦ by
    refine (hbt k).trans (max_le_max le_rfl ?_)
    rw [repairedBarBetaBound_apply, repairedBarBetaBound_apply]
    have hgap_nn : 0 ≤ penaltyFun f F q ρ (x k) - objInf f :=
      sub_nonneg.mpr ((objInf_le hsub (x k)).trans (le_penaltyFun f F (x k) hρ_pos.le hq_pos))
    exact mul_le_mul_of_nonneg_left
      (repairedBetaThreshold_mono_gap m hq hρ_pos.le hLF hgap_nn (sub_le_sub_right (hPk_le k) _))
      hμ
  exact ⟨⟨_, by rintro _ ⟨k, rfl⟩; exact hall k⟩, barBeta_le hall⟩

end Backtracking

end Papers.arxiv_2503_08522
