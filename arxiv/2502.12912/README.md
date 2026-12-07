# A Simplified and Numerically Stable Approach to the BG/NBD Churn Prediction Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical derivations and numerical stability results in Dylan Zammit and Christopher Zerafa, *"A Simplified and Numerically Stable Approach to the BG/NBD Churn Prediction model"* (`arXiv:2502.12912v1`).

## Formalization Notes

1. **Sign reversal in the remaining inactivity horizon (Section 2, Equation (1))**:
   - **Location**: `gig_churn_prediction_numerical_stability.tex` (`arXiv:2502.12912v1`), Section 2, Equation (1) and the accompanying text on lines 69–73.
   - **Note**: In the BG/NBD parameterization used throughout Equations (3)–(11), $T$ is the current observation time, $t_x \in [0, T]$ is the time of the customer's last purchase (so $T - t_x \ge 0$ is the elapsed inactivity duration), and $t \ge 0$ is the duration of the future forecast window starting at $T$ (entering the denominator via $\alpha + T + t$). In the numerical example with threshold $M = 30$ and elapsed inactivity $T - t_x = 20$, the remaining forecast duration required to reach $30$ days of inactivity is $M - (T - t_x) = M + t_x - T = 10$ (giving end time $T + 10 = t_x + 30$). However, Equation (1) prints
     $$\tilde{t} := \max(0, M - t_x + T)$$
     with the signs of $t_x$ and $T$ reversed. Because $t_x \le T$ and $M > 0$, $M - t_x + T \ge M > 0$ holds for every customer, so $\tilde{t}$ never vanishes when $T - t_x \ge M$, and the resulting churn probability is strictly less than $1$, contradicting the sentence immediately following Equation (1) (*"taking the max implies that any customer who hasn't deposited in at least $M$ days, is guaranteed a churn probability of 1"*).
   - **Formalization & counterexample**:
     - `Papers.arxiv_2502_12912.inactivityWindowRaw` records the literal printed formula $\max(0, M - t_x + T)$, and `Papers.arxiv_2502_12912.churnProbOrig_inactivityWindowRaw_lt_one` proves that under all standing BG/NBD assumptions ($a, b, r, \alpha, M > 0$, $b + x - 1 > 0$, $0 \le t_x \le T$, including $T - t_x \ge M$) the resulting churn probability is strictly less than $1$.
     - `Papers.arxiv_2502_12912.inactivityWindow` defines the sign-corrected remaining horizon $\tilde{t} := \max(0, M - (T - t_x))$, and `Papers.arxiv_2502_12912.churnProbOrig_inactivityWindow_eq_one` (as well as `churnProbStable_inactivityWindow_eq_one`) proves that $M \le T - t_x$ implies $\tilde{t} = 0$ and churn probability $1$.

## Source & Attribution

- **Title**: *A Simplified and Numerically Stable Approach to the BG/NBD Churn Prediction model*
- **Author(s)**: Dylan Zammit, Christopher Zerafa
- **Copyright**: Copyright © 2025 Dylan Zammit, Christopher Zerafa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.12912 (`arXiv:2502.12912v1`); arXiv stat.OT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All theorems in `Papers.arxiv_2502_12912` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`'s real Beta, Gamma, exponential, logarithm, and power libraries.

1. **Definitions (`Papers/arxiv_2502_12912/Defs.lean`)**:
   - Inactivity window definitions `inactivityWindowRaw` and `inactivityWindow` (Section 2, Equation (1)).
   - Unsimplified BG/NBD zero-purchase churn probability `churnProbOrig = (A + B) / L` (Section 2, Equations (2)–(5)) and negative-exponent form `churnProbSimplified` (Section 2, Equation (7)).
   - Shorthand form `churnProbSimple` (Section 3, Equation (8)) and log-sum-exp stabilized expression `churnProbStable` (Section 3, Equations (10)–(11)).
   - Positivity lemmas for the Beta coefficients, normalizing prefactor, and marginal likelihood under standard BG/NBD parameter positivity ($a, b, r, \alpha > 0$, $b + x - 1 > 0$, $b + x > 0$, $r + x > 0$, $\alpha + t_x > 0$, $\alpha + T > 0$).

2. **Algebraic Derivation & Asymptotics (`Papers/arxiv_2502_12912/Derivation.lean`)**:
   - Factoring out the common prefactor in $A + B$ (`dropoutNumeratorTerm_add_aliveNoPurchaseNumeratorTerm`, Equation (6)) and cancelling against the marginal likelihood $L$ (`churnProbOrig_eq_churnProbSimplified`, Equation (7); `churnProbOrig_eq_churnProbSimple`, Equation (8)).
   - Unit boundary value at $t = 0$ (`churnProbSimplified_zero`), strict positivity (`churnProbSimplified_pos`), upper bound $P_t \le 1$ (`churnProbSimplified_le_one`), characterization $P_t = 1 \iff t = 0$ (`churnProbSimplified_eq_one_iff`), and antitonicity in $t \ge 0$ (`churnProbSimplified_anti`).
   - Asymptotic limit as $t \to \infty$ (`tendsto_churnProbSimplified_atTop`), showing convergence to the BG/NBD posterior probability of having already dropped out by observation time $T$.
   - Proof of the $M$-day inactivity guarantee for the sign-corrected horizon $\tilde{t} = \max(0, M - (T - t_x))$ (`churnProbOrig_inactivityWindow_eq_one`) alongside the counterexample for the literal sign-reversed Equation (1) (`churnProbOrig_inactivityWindowRaw_lt_one`; see `## Formalization Notes`).

3. **Log-Sum-Exp Stabilization (`Papers/arxiv_2502_12912/NumericalStability.lean`)**:
   - Log-exponential rewrite $u v^\phi = \exp(\log u + \phi \log v)$ (`mul_rpow_eq_exp_log_add_mul_log`) and ratio of exponentials (`churnProbSimple_eq_exp_ratio`, Equation (9)).
   - Exact equivalence with the log-sum-exp stabilized formula (`churnProbSimple_eq_churnProbStable` and `churnProbOrig_eq_churnProbStable`, Equations (10)–(11)).
   - Nonpositivity of all shifted exponents (`logTermE_sub_logMaxNum_nonpos`, `logTermFt_sub_logMaxNum_nonpos`, `logTermE_sub_logMaxDen_nonpos`, `logTermG_sub_logMaxDen_nonpos`), vanishing of the maximum shifted exponent in both numerator and denominator (`max_shifted_num_exponents_eq_zero`, `max_shifted_den_exponents_eq_zero`), $[1, 2]$-range bounds on both shifted exponential sums (`stable_num_mem_Icc`, `stable_den_mem_Icc`), and $0 < e^{K - K'} \le 1$ for $t \ge 0$ (`exp_logMaxNum_sub_logMaxDen_mem_Ioc`).
