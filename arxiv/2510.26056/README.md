# `arxiv-2510.26056` — The Strong Birthday Problem Revisited

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, with standard axioms: `propext`, `Classical.choice`, `Quot.sound`) formalization of:

> Chijul B. Tripathy, *The Strong Birthday Problem Revisited*, `arXiv:2510.26056v2` (source: `StrongBirthday.tex`, dated `2026-03-17`).

All paper-specific declarations reside in namespace `Papers.arxiv_2510_26056`, building on `ProbabilityTheory.uniformOn`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.personMatchEvent`, `PaperLib.Probability.Birthday.Approx`, `Finpartition`, `Nat.stirlingSecond`, `Nat.stirlingSecondAssoc2`, and `Nat.stirlingSecondAssoc` (`PaperLib.Combinatorics.Enumerative.RestrictedStirling`).

## Source & Attribution

- **Title**: *The Strong Birthday Problem Revisited*
- **Author(s)**: Chijul B. Tripathy
- **Copyright**: Copyright © 2026 Chijul B. Tripathy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26056 (`arXiv:2510.26056`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized in full**:
  - Section 2 problem formulation on `ProbabilityTheory.uniformOn` and general `iIndepFun` uniform samples (`sbpProb`, `rSbpProb`, `sbpExactSingletonProb`, `sbpMinPop`), the union bound and convergence `sbpProb m n → 1`, and exact small-`n` formulas.
  - Section 2.1 inclusion--exclusion derivation (`atLeastSingletonsCount`, fixed-subset bijection, double counting, `exactSingletonsFormula`, `sbpProb_eq_combinatorial`, and the $O(n)$ summation length bound).
  - Sections 2.2--2.3 counting recurrence `sbpCountRec` and rational/real probability recurrences `sbpProbRecRat`, `sbpProbRec`, exact combinatorial bijection proof, the identity $P(j, k, n, m) = T(j, k, n, m) / m^n$, two-layer rolling-array bottom-up DP algorithms, and Table 1 space/transition complexity bounds.
  - Sections 2.4--2.5 integer-indexed recurrence `assocStirlingInt`, $r = 1$ and $r = 2$ specializations, labeled $r$-partition surjections `labeledAssocCount`, the associated-Stirling formulas for SBP and $r$-SBP, the $m$-independent two-row rolling-array Stirling DP, and Table 1 space/transition comparisons.
  - Section 3 asymptotic scaling `sbpMinPop m γ / (m * Real.log m) → 1` (`0 < γ < 1`), comparison against the classical $\Theta(\sqrt{m})$ birthday collision threshold, fast computable evaluators, cross-method agreement, and exact verification of Table 4 at $m = 10$ (`41` for $P \ge 0.5$, `112` for $P \ge 0.999$) and small parameters ($m = 1, 2, 3, 4$).
- **Outside formal scope**:
  - Hardware wall-clock timings from Python/`mpmath` experiments (Section 3, Table 3).
  - Direct Lean kernel evaluation of the $m \ge 50$ rows of Table 4 (where $m^n$ reaches $1000^{16619}$); the underlying exact formulas and rolling-array DP algorithms are proved for all $m, n \ge 1$.
- **Routine formalization notes**:
  - In `assocStirlingInt`, negative indices `n < 0 ∨ k < 0` are guarded to `0` so the integer recurrence terminates cleanly outside the combinatorial domain $\mathbb{N} \times \mathbb{N}$.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2510_26056.lean` | Pure re-export umbrella for all 5 leaf modules. |
| `Basic.lean` | `birthdayCount`, `singletonDays`, `multiBirthdayDays`, `strongBirthdayEvent`, `rStrongBirthdayEvent`, `exactSingletonEvent`, `sbpProb`, `sbpMinPop`, `iIndepFun` transfer, union bound `one_sub_sbpProb_le`, `tendsto_sbpProb_atTop`, `sbpMinPop_spec`, and Section 2 counterexamples. |
| `CombinatorialFormula.lean` | Section 2.1 `atLeastSingletonsCount` ($M_{m,n,j}$), fixed-subset bijection `card_filter_subset_singletons_eq`, double counting `sum_card_filter_subset_singletons_eq`, `exactSingletonsFormula` ($N_{m,n,k}$), `sbpProb_eq_combinatorial`, and term count bound. |
| `CountingAndProbRecurrence.lean` | Sections 2.2--2.3 `sbpCountRec`, combinatorial proof `sbpCountRec_eq_card_filter`, `sbpProbRecRat` / `sbpProbRec`, rolling-array bottom-up DP tables (`sbpCountRollingDP`, `sbpProbRatRollingDP`, `sbpProbRollingDP`), Table 1 bounds, and small sanity checks. |
| `StirlingRecurrence.lean` | Sections 2.4--2.5 `assocStirlingInt`, $r = 1, 2$ reductions, `labeledAssocCount`, `sbpProb_eq_sum_stirlingSecondAssoc2`, `rSbpProb_eq_sum_stirlingSecondAssoc`, two-row rolling Stirling DP `stirlingAssoc2RollingDP` / `sbpProbStirlingDP`, Table 1 comparisons, and Section 2.4.1 counterexamples. |
| `AsymptoticsAndNumerical.lean` | Section 3 singleton-day moments, Paley--Zygmund lower bound, `tendsto_sbpMinPop_div_mul_log`, classical $\sqrt{m}$ contrast, computable evaluators (`descFold`, `sbpCombFast`, `sbpStirlingDPCount`), `m = 10` Table 4 verification (`41`, `112`), small-$m$ thresholds, and cross-method consistency. |

## Source Correspondence Table

| Source item (`StrongBirthday.tex`) | Lean declaration(s) (`Papers.arxiv_2510_26056.*`) | Notes |
| :--- | :--- | :--- |
| Section 2 (lines 145--147) | `birthdayCount`, `sum_birthdayCount_eq_card`, `strongBirthdayEvent`, `mem_strongBirthdayEvent_iff_exists_ne`, `sbpProb`, `sbpProb_eq_measureReal_of_iIndepFun` | Uniform model on `Fin n → Fin m` and general `iIndepFun` uniform samples. |
| Section 2, Equation (1) (lines 147--153) | `sbpMinPop`, `one_sub_sbpProb_le`, `tendsto_sbpProb_atTop`, `sbpMinPop_spec`, `sbpMinPop_one_spec`, `sbpThresholdSet_eq_empty_of_one`, `sbpProb_two_two_eq_half_and_two_three_lt_half` | Well-definedness for $\gamma < 1$ (or $m = 1, \gamma \le 1$) and $\gamma = 1$ / non-monotonicity counterexamples (Discrepancy 1). |
| Section 2.1, Step 1 (lines 165--180, 185--188) | `atLeastSingletonsCount`, `card_filter_subset_singletons_eq`, `sum_card_filter_subset_singletons_eq` | Fixed-$D$ bijection and double counting over $j$-subsets. |
| Section 2.1, Equations (2), (6), and (7) (lines 158--160, 190--212) | `exactSingletonsFormula`, `exactSingletonsFormula_eq_sum`, `exactSingletonsFormula_eq_zero_of_lt`, `card_filter_card_singletonDays_eq`, `card_strongBirthday_eq_combinatorial` | Inclusion--exclusion via binomial inversion for all $m, n, k \in \mathbb{N}$. |
| Section 2.1, Equations (8) and (9) & complexity (lines 216--228) | `sbpExactSingletonProb_eq_combinatorial`, `sbpProb_eq_combinatorial`, `combinatorialFormula_term_count_le` | Exact probabilities and $\le n + 1$ ($O(n)$) term count. |
| Section 2.2, Equations (11) and (13) (lines 230--272) | `sbpCountRec`, `sbpCountRec_eq`, `sbpCountRec_eq_card_filter`, `card_strongBirthday_eq_sum_sbpCountRec`, `sbpProb_eq_sum_sbpCountRec`, `sbpCountRollingDP`, `sbpProb_eq_sbpCountRollingDP` | Exact 3-way recurrence, combinatorial proof, and rolling-array DP. |
| Section 2.3, Equations (14) and (15) (lines 275--310) | `sbpProbRecRat`, `sbpProbRec`, `sbpProbRec_eq_sbpCountRec_div`, `sbpProb_eq_sum_sbpProbRec`, `sbpProbRatRollingDP`, `sbpProbRollingDP`, `sbpProb_eq_sbpProbRollingDP` | Direct probability recurrence, bridge $P = T / m^n$, and rolling-array DP. |
| Section 2.4.1, Equations (17), (19), and (20) (lines 317--360) | `assocStirlingInt`, `assocStirlingInt_eq`, `assocStirlingInt_eq_stirlingSecondAssoc`, `assocStirlingInt_one_eq_stirlingSecond`, `assocStirlingInt_two_eq_stirlingSecondAssoc2`, `stirlingSecond_four_two_eq`, `stirlingSecondAssoc_three_seven_two_eq` | General $r$-associated recurrence, $r = 1, 2$ reductions, and Discrepancies 2 & 3 repairs. |
| Section 2.4.2, Equations (22), (23), (24), and (25) (lines 364--403) | `labeledAssocCount`, `card_surjective_rStrong_eq_labeledAssocCount`, `labeledAssocCount_two_rec`, `card_rStrongBirthday_eq_sum_stirlingSecondAssoc`, `card_strongBirthday_eq_sum_stirlingSecondAssoc2`, `sbpProb_eq_sum_stirlingSecondAssoc2`, `rSbpProb_eq_sum_stirlingSecondAssoc` | Labeled $r$-partitions, SBP, and generalized $r$-SBP formulas. |
| Section 2.5, Table 1 (lines 406--438) | `countingDP_memo_states_le`, `countingDP_rolling_space_le`, `countingDP_transitions_le`, `stirlingAssoc2RollingDP`, `sbpProbStirlingDP`, `sbpProb_eq_sbpProbStirlingDP`, `stirlingDP_memo_states_le`, `stirlingDP_rolling_space_le`, `stirlingDP_transitions_le`, `stirlingDP_space_le_countingDP_space`, `stirlingDP_transitions_le_countingDP_transitions` | $m$-independent two-row Stirling DP and Table 1 space/transition inequalities. |
| Section 3, Tests 1 & 4, Table 4 (lines 469--473, 522--542) | `descFold`, `sbpCombFast`, `sbpStirlingDPCount`, `sbpProb_ten_fortyOne_ge_half`, `sbpMinPop_ten_half_eq`, `sbpProb_ten_oneOneTwo_ge`, `sbpMinPop_ten_nineNineNine_eq`, `sbpMinPop_two_nineNineNine_eq`, `sbpMinPop_three_half_eq`, `sbpMinPop_three_nineNineNine_eq`, `sbpMinPop_four_half_eq`, `sbpProb_three_four_cross_method`, `sbpProb_ten_fortyOne_cross_method` | Exact $m = 10$ rows (`41`, `112`), small-$m$ thresholds, and cross-method checks. |
| Section 3, asymptotic scaling $n \sim m \log m$ vs $\sqrt{m}$ (line 518) | `sum_card_singletonDays_eq`, `sum_card_singletonDays_mul_pred_eq`, `one_sub_sbpProb_ge_paleyZygmund`, `sbpProb_le_pred_div`, `tendsto_sbpMinPop_div_mul_log`, `tendsto_sqrt_div_sbpMinPop`, `eventually_sqrt_lt_sbpMinPop`, `eventually_classical_birthday_lt_sbpMinPop` | Exact asymptotic $n_{\min}(m, \gamma) / (m \log m) \to 1$ for $0 < \gamma < 1$ and contrast with classical $\sqrt{m}$. |

## Formalization Notes

Source file: `StrongBirthday.tex` (Chijul B. Tripathy, *The Strong Birthday Problem Revisited*, `arXiv:2510.26056v2`, dated `2026-03-17`).

---

### Discrepancy 1: Threshold Boundary $\gamma = 1$ and Binary-Search Monotonicity Assumption in Section 2 (Equation (1))

1. **Source location and verbatim quote (`StrongBirthday.tex`, Section 2, lines 146–153)**:
   - Lines 146–150:
     > Let $m \geq 1$ be the number of days in a year, and let $n \geq 1$ be the number of people whose birthdays are independently and uniformly distributed over the $m$ days. ...
     > Let $\gamma \in [0,1]$ be a probability threshold. Then the problem seeks to find the minimum number of people $n_{\min}$ such that with probability at least $\gamma$, every day has either zero birthdays or at least two birthdays, \ie, no day has exactly one birthday. Formally, we can write this as
     > $$n_{\min}(m, \gamma) = \min\left\{n \geq 1 : \Pr\left(\forall d \in [m]: b_d \neq 1\right) \geq \gamma\right\}.$$
   - Line 153:
     > We approach the above problem by fixing $m, n$, and then finding the value of $\gamma$, and then doing a (binary) search on $n$ to find $n_{\min}$ so that $\gamma \geq 1/2$ (or any fixed probability threshold).

2. **Mathematical explanation**:
   - **Boundary $\gamma = 1$**: For every $m \ge 2$ and every $n \ge 1$, the birthday assignment placing person $0$ on day $0$ and persons $1, \dots, n - 1$ on day $1$ leaves day $0$ with exactly one birthday. Hence $\Pr(\forall d \in [m] : b_d \neq 1) \le 1 - m^{-n} < 1$ for all $n \ge 1$, so the set $\{n \ge 1 : \Pr(\forall d \in [m] : b_d \neq 1) \ge 1\}$ is empty and $n_{\min}(m, 1)$ does not exist in $\mathbb{N}$. A finite minimum exists for all $m \ge 1$ precisely when $\gamma \in [0, 1)$, and at $\gamma = 1$ only when $m = 1$ (where $n_{\min}(1, 1) = 2$).
   - **Non-monotonicity in $n$**: Binary search on $n$ assumes that $n \mapsto P(m, n)$ is monotone (or at least upward-closed above thresholds). However, for every $m \ge 2$, $P(m, 2) = 1 / m > 1 / m^2 = P(m, 3)$ because in both cases only the $m$ constant assignments avoid singletons. In particular, at $m = 2$ and $\gamma = 1 / 2$, $P(2, 2) = 1 / 2 \ge 1 / 2$ while $P(2, 3) = 1 / 4 < 1 / 2$, so a binary search over an interval $[1, N]$ that probes $n = 3$ would discard $n = 2 = n_{\min}(2, 1/2)$.

3. **Compiling Lean counterexamples (`Papers/arxiv_2510_26056/Basic.lean`)**:
   - `Papers.arxiv_2510_26056.sbpProb_lt_one_of_two_le`: proves `sbpProb m n ≤ 1 - (m : ℝ)⁻¹ ^ n` and `sbpProb m n < 1` for all `2 ≤ m` and `1 ≤ n`.
   - `Papers.arxiv_2510_26056.sbpThresholdSet_eq_empty_of_one`: proves `{n : ℕ | 1 ≤ n ∧ (1 : ℝ) ≤ sbpProb m n} = ∅` for all `2 ≤ m`.
   - `Papers.arxiv_2510_26056.sbpProb_three_lt_sbpProb_two`: proves `sbpProb m 3 < sbpProb m 2` for all `2 ≤ m`.
   - `Papers.arxiv_2510_26056.sbpProb_two_two_eq_half_and_two_three_lt_half`: verifies `sbpProb 2 2 = 1 / 2`, `sbpProb 2 3 = 1 / 4 < 1 / 2`, and `sbpMinPop 2 (1 / 2) = 2`.

4. **Sharp repaired statements (`Papers/arxiv_2510_26056/Basic.lean`)**:
   - `Papers.arxiv_2510_26056.tendsto_sbpProb_atTop`: proves `sbpProb m n → 1` as `n → ∞` for every `1 ≤ m`.
   - `Papers.arxiv_2510_26056.sbpMinPop_spec`: proves nonemptiness, attainment `γ ≤ sbpProb m (sbpMinPop m γ)`, and minimality for all `1 ≤ m` and `γ < 1`.
   - `Papers.arxiv_2510_26056.sbpMinPop_one_spec`: covers `m = 1` for all `γ ≤ 1`.

---

### Discrepancy 2: Numerical Value of ${7 \brace 2}_{\geq 2}$ in Section 2.4.1

1. **Source location and verbatim quote (`StrongBirthday.tex`, Section 2.4.1, line 330)**:
   > For example, ${7 \brace 2}_{\geq 3} = 35$ and ${7 \brace 2}_{\geq 2} = 105$.

2. **Mathematical explanation**:
   - A partition of a $7$-element set into $2$ blocks each of size at least $2$ has block sizes either $\{2, 5\}$ ($\binom{7}{2} = 21$ partitions) or $\{3, 4\}$ ($\binom{7}{3} = 35$ partitions), giving ${7 \brace 2}_{\geq 2} = 21 + 35 = 56$ (indeed, ${7 \brace 2}_{\geq 2} \le {7 \brace 2} = 2^6 - 1 = 63 < 105$). The value $105$ is instead ${7 \brace 3}_{\geq 2} = 105$.

3. **Compiling Lean counterexamples (`Papers/arxiv_2510_26056/StirlingRecurrence.lean`)**:
   - `Papers.arxiv_2510_26056.stirlingSecondAssoc_two_seven_two_ne_105`: proves `Nat.stirlingSecondAssoc 2 7 2 ≠ 105`.
   - `Papers.arxiv_2510_26056.finpartition_fin7_two_ge_two_card_eq`: verifies directly on `Finpartition (Finset.univ : Finset (Fin 7))` that `#{P | #P.parts = 2 ∧ ∀ B ∈ P.parts, 2 ≤ #B} = 56`.

4. **Repaired evaluations (`Papers/arxiv_2510_26056/StirlingRecurrence.lean`)**:
   - `Papers.arxiv_2510_26056.stirlingSecondAssoc_two_seven_two_eq` (`Nat.stirlingSecondAssoc 2 7 2 = 56`), `Papers.arxiv_2510_26056.stirlingSecondAssoc_two_seven_three_eq` (`Nat.stirlingSecondAssoc 2 7 3 = 105`), and `Papers.arxiv_2510_26056.stirlingSecondAssoc_three_seven_two_eq` (`Nat.stirlingSecondAssoc 3 7 2 = 35`).

---

### Discrepancy 3: Base-Case Summary for ${n \brace k}_{\geq r}$ in Section 2.4.1

1. **Source location and verbatim quote (`StrongBirthday.tex`, Section 2.4.1, line 345)**:
   > The base cases for the recurrence come from the following simple observations: ${0 \brace 0}_{\geq r} = 1$, and ${n \brace k}_{\geq r} = 0$ when $n \leq 0$ or $k \leq 0$ or $n < kr$. Also, ${n \brace n}_{\geq r} = 1$.

2. **Mathematical explanation**:
   - **Diagonal identity ${n \brace n}_{\geq r} = 1$**: Whenever $r \ge 2$ (the regime introduced on line 330) and $n \ge 1$, one has $n < n r$, so no partition of $n$ elements can have $n$ blocks each of size at least $r \ge 2$; hence ${n \brace n}_{\geq r} = 0 \neq 1$. The identity ${n \brace n}_{\geq r} = 1$ holds only when $n = 0$ or $r = 1$.
   - **Zero-guard overlap at $(n, k) = (0, 0)$**: The prose condition "$n \leq 0$ or $k \leq 0$ or $n < kr$" holds at $(n, k) = (0, 0)$ and thus conflicts with ${0 \brace 0}_{\geq r} = 1$. The displayed piecewise recurrence right below (lines 350–354) writes the guard accurately as $(n \leq 0 \land k > 0) \lor (n > 0 \land k \leq 0) \lor (n < k r)$.

3. **Compiling Lean counterexamples (`Papers/arxiv_2510_26056/StirlingRecurrence.lean`)**:
   - `Papers.arxiv_2510_26056.stirlingSecondAssoc_self_eq_zero_of_two_le`: proves `Nat.stirlingSecondAssoc r n n = 0` for all `2 ≤ r` and `1 ≤ n`.
   - `Papers.arxiv_2510_26056.stirlingSecondAssoc_two_one_one_ne_one`: proves `Nat.stirlingSecondAssoc 2 1 1 ≠ 1`.
   - `Papers.arxiv_2510_26056.stirlingSecondAssoc_zero_zero_eq_one`: proves `Nat.stirlingSecondAssoc r 0 0 = 1` for all `r : ℕ`.

4. **Sharp repaired characterizations (`Papers/arxiv_2510_26056/StirlingRecurrence.lean`)**:
   - `Papers.arxiv_2510_26056.stirlingSecondAssoc_self_eq_one_iff`: for `1 ≤ r`, proves `Nat.stirlingSecondAssoc r n n = 1 ↔ n = 0 ∨ r = 1`.
   - `Papers.arxiv_2510_26056.stirlingSecondAssoc_eq_zero_iff`: for `1 ≤ r`, proves `Nat.stirlingSecondAssoc r n k = 0 ↔ (n = 0 ∧ 0 < k) ∨ (0 < n ∧ k = 0) ∨ n < k * r`.
