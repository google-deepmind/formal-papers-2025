# Formalization of `arXiv:2506.12844v1`: Choosing Iteration Maps for the Parallel Pollard Rho Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author:** Finn Rudolph
- **Title:** *Choosing iteration maps for the parallel Pollard rho method*
- **Source version:** `arXiv:2506.12844v1` (`rho-k-formula.tex`, published at DOI `10.1007/s10623-026-01865-3`)

## Source & Attribution

- **Title**: *Choosing iteration maps for the parallel Pollard rho method*
- **Author(s)**: Finn Rudolph
- **Copyright**: Copyright © 2025 Finn Rudolph (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12844 (`arXiv:2506.12844v1`); DOI: https://doi.org/10.1007/s10623-026-01865-3; Springer Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves every formal theorem and lemma in `arXiv:2506.12844v1` (Sections 1–5) with zero `sorry`s, including:

1. **Exact finite-sample combinatorics (Sections 1.2 and 2):** the regular-indegree function space $\mathcal{F}_n^d$ on $\mathbb{Z}/n\mathbb{Z}$, its exact cardinality $\binom{n}{n/d} n! / (d!)^{n/d}$, orbit length bounds, the uniform probability measure $P$ on the parallel product space $\Omega = \prod_{i=1}^M (\mathbb{Z}/n\mathbb{Z} \times \mathcal{F}_n^{d_i})$, the exact survival and point-mass step-count laws $P(S_i = s)$, coordinate independence, and the exact series decomposition of $\mathbb{E}\bigl(\min_{i=1}^M X_i\bigr)$.
2. **Rayleigh sum-vs-integral asymptotics (Section 3):** uniform piecewise-linear Euler–Maclaurin approximation (Lemma 1) and the $M$-dimensional Rayleigh multi-sum asymptotic estimate $T_{d, \lambda}(n) = \sqrt{\pi n / 2} \bigl(\sum_{i=1}^M (d_i - 1) / \lambda_i^2\bigr)^{-1/2} + O(1)$ (Lemma 2).
3. **Rayleigh density comparison and parallel running-time theorem (Section 4 and Section 1.2):** uniform small-$s$ and tail comparisons between $Q_{q_i}(s)$ and both the Brent–Pollard kernel and the exact law $P(S_i = s)$ on $\Omega$ (Lemma 3), followed by the main asymptotic formula for $\mathbb{E}\bigl(\min_{i=1}^M X_i\bigr)$ (Theorem 1) under the sharp hypothesis $\exists i,\, d_i \ge 2$ (allowing arbitrary mixed bijective coordinates $d_j = 1$) as well as its Section 1.1 specializations.
4. **Single-machine optimality of $k = 1$ (Section 5):** coprime multiplicativity and prime-power evaluation of the shifted unit GCD count $\psi(n, g)$ (Lemma 4), divisor-sum expansions of $G(k_1, \dots, k_M)$, and the unconditional proof that $G(1) < G(k)$ for every integer $k \ge 2$ (Theorem 2).

Sections 6–7 of the paper present numerical tables for small $M$ and informal discussion of Heuristic 1 and open questions for $M \ge 2$, and contain no formal theorems to prove. Minor statement and display discrepancies identified in `arXiv:2506.12844v1` are documented with compiling counterexamples and proved repairs in [Formalization Notes](#formalization-notes) below.

## Section-to-Module Map

All declarations live in `namespace Papers.arxiv_2506_12844`.

| Paper section / result | Module | Key declarations |
| :--- | :--- | :--- |
| Sections 1.2, 1.3, 2, 3, 5 (definitions) | `Papers/arxiv-2506.12844/Defs.lean` | `Papers.arxiv_2506_12844.rhoLength`, `RegularIndegreeMap`, `SampleSpace`, `probMeasure`, `stepCount`, `minRunningTime`, `effParam`, `brentPollardProb`, `rayleighDensity`, `rayleighApproxTime`, `divisibleAtTop`, `shiftedUnitGcdCount`, `avgRunningTimeFactor` |
| Sections 1.2, 2 (equations (2.2), (2.3)) | `Papers/arxiv-2506.12844/RandomMaps.lean` | `card_regularIndegreeMap`, `exactStepProb`, `probMeasure_stepCount_eq`, `probMeasure_forall_stepCount_eq`, `integral_minRunningTime_eq_tsum`, `integral_minRunningTime_of_indegree_one`, `probMeasure_stepCount_ne_brentPollardProb_four_two`, `abs_rayleighDensity_sub_probMeasure_stepCount_gt_of_2000_1000` |
| Section 3, Lemma 1 | `Papers/arxiv-2506.12844/RayleighApprox.lean` | `integral_rayleighDensity_Ioi_eq_one`, `integral_mul_rayleighDensity_Ioi`, `rayleighSumOn_sub_rayleighIntegralOn_bound`, `isBigO_rayleighSumOn_sub_rayleighIntegralOn`, `iteratedDeriv_mul_rayleighDensity_two_ne_paper` |
| Section 3, Lemma 2 | `Papers/arxiv-2506.12844/RayleighMultiSum.lean` | `tsum_prod_rayleighDensity_mul_tupleMin_eq_integral`, `integral_prod_exp_neg_sq_eq`, `rayleighApproxTime_sub_asymptotic_bound`, `rayleighApproxTime_sub_isBigO_one`, `rayleighApproxTime_isEquivalent_divisibleAtTop`, `neBot_divisibleAtTop` |
| Section 4, Lemma 3 | `Papers/arxiv-2506.12844/ProbApprox.lean` | `abs_rayleighDensity_sub_brentPollardProb_le`, `abs_rayleighDensity_sub_brentPollardProb_le_exp`, `abs_rayleighDensity_sub_exactStepProb_le`, `isBigO_rayleighDensity_sub_probMeasure_stepCount`, `abs_rayleighDensity_sub_probMeasure_stepCount_le_exp`, `tendsto_tsum_abs_rayleighDensity_sub_exactStepProb_zero`, `isLittleO_tsum_mul_abs_rayleighDensity_sub_exactStepProb_sqrt` |
| Sections 1.1, 1.2, 4, Theorem 1 (equations (1.1), (1.2)) | `Papers/arxiv-2506.12844/MainTheorem.lean` | `integral_minRunningTime_isEquivalent_rayleighApproxTime`, `expected_minRunningTime_isEquivalent_of_two_le`, `expected_minRunningTime_isEquivalent`, `expected_minRunningTime_pollardRho_specialization`, `expected_minRunningTime_single_machine`, `expected_minRunningTime_classical_pollardRho`, `intended_domain_nonvacuity_example` |
| Section 5, Lemma 4 and Theorem 2 | `Papers/arxiv-2506.12844/OptimalK.lean` | `shiftedUnitGcdCount_mul_of_coprime`, `shiftedUnitGcdCount_prime_pow`, `avgRunningTimeFactor_eq_sum_divisors`, `avgRunningTimeFactor_one`, `avgRunningTimeFactor_fin_one_ge_half_prod`, `avgRunningTimeFactor_one_lt` |
| Umbrella module | `Papers/arxiv-2506.12844.lean` | Re-exports all seven modules above |

## Formalization Notes

All references below refer to the compiled LaTeX source `rho-k-formula.tex` of Finn Rudolph, *Choosing iteration maps for the parallel Pollard rho method* (`arXiv:2506.12844v1`).

### 1. Boundary case $d_i = 1$ in Sections 1.2 and 2 (Theorem 1, equation (1.2))

- **Location:** Section 1.2, `rho-k-formula.tex:197–223` (Theorem 1, equation (1.2)), and Section 2, `rho-k-formula.tex:295–308` (`arXiv:2506.12844v1`).
- **Note:** The standing setup states $d_i \in \mathbb{N}_{\ge 1}$ with $d_i \mid n$ for $1 \le i \le M$, while Section 2 defines $q_i = n / (d_i - 1)$ and Theorem 1 evaluates $\bigl(\sum_{i=1}^M (d_i - 1) / \lambda_i^2\bigr)^{-1/2}$. When $d_i = 1$ for every $i$, each element of $\mathcal{F}_n^1$ is a bijection on $\mathbb{Z}/n\mathbb{Z}$, so the step count is uniformly distributed on $\{1, \dots, n\}$ and the expected running time grows linearly in $n$ rather than as $\Theta(\sqrt{n})$.
- **Counterexample in Lean:**
  - `Papers.arxiv_2506_12844.probMeasure_stepCount_eq_of_indegree_one` (`RandomMaps.lean`) proves $P(S_i = s) = 1/n$ for $1 \le s \le n$ whenever $d_i = 1$.
  - `Papers.arxiv_2506_12844.integral_minRunningTime_of_indegree_one` (`RandomMaps.lean`) proves that for $M = 1$, $d_0 = 1$, and any $n \ge 1$, $\mathbb{E}[\min X_i] = \lambda_0 (n + 1) / 2$.
- **Repaired statement:** Requiring $\exists i,\, d_i \ge 2$ alongside $\forall i,\, d_i \ge 1$ is sharp and suffices for Theorem 1 (`Papers.arxiv_2506_12844.expected_minRunningTime_isEquivalent` in `MainTheorem.lean`): any coordinates with $d_j = 1$ perturb the expected minimum by only $O(1)$ and drop out of the $\Theta(\sqrt{n})$ asymptotic. For the intermediate Rayleigh quantities involving $q_i = n / (d_i - 1)$ (Lemma 2 and Lemma 3), we explicitly assume $d_i \ge 2$.

### 2. Exact vs. asymptotic collision law in Section 2, equation (2.2)

- **Location:** Section 2, `rho-k-formula.tex:308–323` (equation (2.2), `arXiv:2506.12844v1`).
- **Note:** Equation `(2.2)` writes the Brent–Pollard approximation $P(S_i = s \mid S_i \ge s) = s / q_i$ and $P(S_i = s) = \frac{s}{q_i} \prod_{j=0}^{s-1}(1 - j / q_i)$ (for $s \le q_i$) as an exact equality on the finite uniform space $\Omega = \prod_{i=1}^M (\mathbb{Z}/n\mathbb{Z} \times \mathcal{F}_n^{d_i})$. On $\Omega$, the exact point-mass probability for $1 \le s \le n / d_i + 1$ is
  $$P(S_i = s) = \left(\frac{(s - 1)(d_i - 1)}{n} + \frac{n - (s - 1) d_i}{n (n - s + 1)}\right) \prod_{j=0}^{s-2} \left(1 - \frac{j (d_i - 1)}{n - j}\right),$$
  and $0$ otherwise (`Papers.arxiv_2506_12844.exactStepProb`, proved equal to the measure on $\Omega$ in `Papers.arxiv_2506_12844.probMeasure_stepCount_eq`).
- **Counterexample in Lean:** `Papers.arxiv_2506_12844.probMeasure_stepCount_ne_brentPollardProb_four_two` (`RandomMaps.lean`) evaluates the concrete instance $M = 1, n = 4, d_0 = 2, s = 2$ (satisfying $1 \le n$, $2 \le d_0$, $d_0 \mid n$, and $s \le q_0 = 4$): the exact probability on $\Omega$ is $P(S_0 = 2) = 5 / 12$, whereas the right-hand side of `(2.2)` gives $3 / 8$.
- **Repaired statement:** All downstream probabilistic statements on $\Omega$ (`integral_minRunningTime_eq_tsum`, Lemma 3, and Theorem 1) are proved directly for the exact law `probMeasure_stepCount_eq`; in addition, Lemma 3 is also verified verbatim for the Brent–Pollard kernel `brentPollardProb`.

### 3. Second-derivative display in the proof of Lemma 1 (Section 3, line 489)

- **Location:** Section 3, proof of Lemma 1, `rho-k-formula.tex:489` (`arXiv:2506.12844v1`).
- **Note:** For linear $g$ and $h(s) = g(s) Q_q(s)$, the displayed expression for $h''(s)$ writes the coefficient of $s^2 g'(s) e^{-s^2 / (2 q)}$ as $-1 / q^3$ rather than $-2 / q^2$ (the exact second derivative is $\bigl(\frac{2 g'(s)}{q} - \frac{2 s^2 g'(s)}{q^2} + \frac{s^3 g(s)}{q^3} - \frac{3 s g(s)}{q^2}\bigr) e^{-s^2 / (2 q)}$).
- **Counterexample in Lean:** `Papers.arxiv_2506_12844.iteratedDeriv_mul_rayleighDensity_two_ne_paper` (`RayleighApprox.lean`) checks the concrete instance $q = 2, g(s) = s, s = 1$, where the true second derivative is $-\frac{1}{8} e^{-1/4}$ while the displayed expression evaluates to $\frac{1}{4} e^{-1/4}$.
- **Repaired statement:** Lemma 1 itself holds unchanged, as the corrected term $-2 s^2 g'(s) / q^2$ still integrates to $O(q^{-1/2})$; the formalization uses the exact second derivative `Papers.arxiv_2506_12844.hasDerivAt_linear_mul_rayleighDensity_deriv` to prove Lemma 1 (`Papers.arxiv_2506_12844.rayleighSumOn_sub_rayleighIntegralOn_bound`, `Papers.arxiv_2506_12844.isBigO_rayleighSumOn_sub_rayleighIntegralOn`).

### 4. Tail upper bound in Lemma 3(b) (Section 4, equation (4.2))

- **Location:** Section 4, Lemma 3(b) (equation (4.2)), `rho-k-formula.tex:663–669` (`arXiv:2506.12844v1`).
- **Note:** Derived from `(2.2)`, Lemma 3(b) states that $\lvert Q_{q_i}(s) - P(S_i = s)\rvert \le \frac{s}{q_i} e^{-(s - 1) s / (2 q_i)}$ for every $s \in \mathbb{N}$. While this inequality holds identically for the Brent–Pollard kernel `brentPollardProb` (`Papers.arxiv_2506_12844.abs_rayleighDensity_sub_brentPollardProb_le_exp`), it can fail for the exact law $P(S_i = s)$ on $\Omega$, where the product runs only over $0 \le j \le s - 2$.
- **Counterexample in Lean:** `Papers.arxiv_2506_12844.abs_rayleighDensity_sub_probMeasure_stepCount_gt_of_2000_1000` (`RandomMaps.lean`) verifies that at $M = 1, n = 2000, d_0 = 1000, s = 3$ (satisfying $1 \le n$, $2 \le d_0$, and $d_0 \mid n$), the actual discrepancy $\lvert Q_{q_0}(3) - P(S_0 = 3)\rvert$ strictly exceeds $\frac{3}{q_0} e^{-(3 - 1) \cdot 3 / (2 q_0)}$.
- **Repaired statement:** For all $n \ge 1$, $d_i \ge 2$ with $d_i \mid n$, and every $s \in \mathbb{N}$, the exact law on $\Omega$ satisfies
  $$\lvert Q_{q_i}(s) - P(S_i = s)\rvert \le \frac{2 s}{q_i} e^{-(s - 1)(s - 2) / (2 q_i)}$$
  (`Papers.arxiv_2506_12844.abs_rayleighDensity_sub_exactStepProb_le_exp` and `Papers.arxiv_2506_12844.abs_rayleighDensity_sub_probMeasure_stepCount_le_exp` in `ProbApprox.lean`). Combined with Lemma 3(a) — which holds verbatim for the exact law (`Papers.arxiv_2506_12844.isBigO_rayleighDensity_sub_probMeasure_stepCount`) — this bound suffices to prove Theorem 1 unconditionally on $\Omega$.
