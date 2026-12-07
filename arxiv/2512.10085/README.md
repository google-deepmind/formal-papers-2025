# Large Deviation Inequalities for Sums of Positive Correlated Variables with Clustering (`arXiv:2512.10085v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Miguel Abadi, *Large Deviation inequalities for sums of positive correlated variables with clustering* (`arXiv:2512.10085v1`, `2021-06-25.tex`).

## Formalization Notes

During the Lean 4 formalization of Miguel Abadi, *Large Deviation inequalities for sums of positive correlated variables with clustering* (`arXiv:2512.10085v1`, compiled source `2021-06-25.tex`), several minor discrepancies and implicit regularity hypotheses were identified between displayed formulas and their mathematical derivations. Each item below is accompanied by a compiling counterexample (where applicable) and the repaired formalization.

1. **Random stopping time in the denominator of $\Psi(q)$ (Section 2.2, `2021-06-25.tex`, line 290)**
   - *Discrepancy*: The displayed definition of $\Psi(q)$ writes $\mathbb{P}(N_{\tau+q+1}^{n-1} = s)$ with the random stopping time $\tau$ in the unconditional denominator, whereas the decoupling step in Section 4.2 (`2021-06-25.tex`, lines 891–894) and the Markov-chain calculations in Section 3.2 fix the cluster endpoint $\tau = a$ and condition on $\{I_0 = 1, \tau = a, N_1^a = r\}$.
   - *Counterexample*: `Papers.arxiv_2512_10085.literal_psi_def_counterexample` (`ErrataCounterexamples.lean`) proves that on the 2-state symmetric i.i.d. Bernoulli($1/2$) chain (`exampleBMarkovMeasure 0`, $q = 1$), the fixed-endpoint predicate `IsPsiProcess` holds with $\Psi(1) = 1$, whereas the literal inequality `IsPsiProcessLiteral` fails.
   - *Formalization*: Both predicates are defined in `ClusterFramework.lean`; the decoupling lemma `cond_exp_countRange_le_of_isPsiProcess`, the recurrence `exp_countPrefix_recurrence`, and the main theorems use `IsPsiProcess`.

2. **Linear drift shift $\tilde{\epsilon} = \epsilon - (p^* - p)$ when $\Psi(q) > 1$ (Section 3.1, Theorem 1, line 355; Theorem 2, line 393; Section 4.2, line 966)**
   - *Discrepancy*: In the Chernoff exponent $-\alpha\lambda + F(\lambda)$ with $\alpha = p + \epsilon$ and $F(\lambda) = p^*(e^\lambda - 1)M(\lambda)$ where $p^* = \Psi(q)p$, expanding $F(\lambda) = p^*\lambda + O(\lambda^2)$ gives linear term $-(p + \epsilon - p^*)\lambda = -(\epsilon - (p^* - p))\lambda$ rather than $-\epsilon\lambda$. When $\Psi(q) \le 1$, $p^* \le p$ implies $\tilde{\epsilon} \ge \epsilon$, so the unshifted polynomials $Q(\lambda)$ and $R(\lambda)$ hold directly (`teoQ_psi_le_one`, `teoR_psi_le_one`). When $\Psi(q) > 1$ and $p^* - p < \epsilon$, $\epsilon$ must be replaced by $\tilde{\epsilon} = \epsilon - (p^* - p)$.
   - *Counterexample*: `Papers.arxiv_2512_10085.teoQ_teoR_unshifted_eps_counterexample` (`ErrataCounterexamples.lean`) constructs a stationary ergodic 3-state Markov chain with $\Psi(1) = 2997/1000 > 1$ on which omitting the shift $p^* - p$ produces exponential bounds strictly smaller than the true tail probability $\mathbb{P}(N_n \ge (p + \epsilon)n)$ at $n = 1000$.
   - *Formalization*: `teoQ` and `teoR` (`MainTheorems.lean`) evaluate $Q$ and $R$ at $\tilde{\epsilon} = \epsilon - (p^* - p)$, and `teoQ_psi_le_one` / `teoR_psi_le_one` recover the unshifted expressions when $\Psi(q) \le 1$.

3. **Missing factor $\lambda_Q$ in the secondary-root exponent of Theorem 1 (Section 3.1, Equation (2), line 361)**
   - *Discrepancy*: Equation (2) prints $e^{-(p+\epsilon)n}$ in the secondary-root sum instead of the Chernoff factor $e^{-\lambda_Q (p+\epsilon)n}$ arising from $e^{-\lambda \alpha n} x_n$ (`2021-06-25.tex`, lines 849, 915).
   - *Formalization*: `Papers.arxiv_2512_10085.teoQ` (`MainTheorems.lean`) includes the factor $\lambda_Q$ in $\exp(-\lambda_Q (p + \epsilon) n)$.

4. **Denominator of $R(\lambda_R)$ in Remark 3 after Theorem 2 (Section 3.1, line 433)**
   - *Discrepancy*: Line 433 prints $(3a)^3 = 27a^3$ in the denominator of $R(\lambda_R)$, whereas substituting $x_{\min} = (\tilde{b} - b)/(3a)$ into $a x^3 + b x^2 - \epsilon x$ yields denominator $27a^2$.
   - *Formalization*: `Papers.arxiv_2512_10085.cubic_denom_ne` (`MainTheorems.lean`) proves $(3a)^3 \ne 27a^2$ for $a \notin \{0, 1\}$, and `cubicR_lambdaR_exact` establishes the exact identity with denominator $27a^2$.

5. **Sign and root index in $C_0$ for Example (c) (Section 3.2, line 623)**
   - *Discrepancy*: Line 623 prints $C_0 = (x_1 - z_0)/(z_1 - z_0)$ together with $C_1 = (x_1 - z_0)/(z_0 - z_1)$, which satisfy $C_0 + C_1 = 0 \ne 1$.
   - *Counterexample & Formalization*: `Papers.arxiv_2512_10085.vandermonde_two_paper_formula_sum_zero` (`Examples.lean`) proves $C_0' + C_1' = 0 \ne 1$, and `vandermonde_two_sol` proves that $C_0 = (x_1 - z_1)/(z_0 - z_1)$ and $C_1 = (x_1 - z_0)/(z_1 - z_0)$ solve the $2 \times 2$ Vandermonde system.

6. **Stationary size-biased residual mean in Example (d) (Section 3.2, lines 628–657)**
   - *Discrepancy*: The stated residual distribution weights block lengths $1$ and $b + 1$ by the block-level probabilities $(b - 1)/b$ and $1/b$ (giving mean $\mu_1 = 1/2$, formalized in `smith_paper_residual_mean`) rather than the stationary size-biased weights $(b - 1)/(2b)$ and $(b + 1)/(2b)$ for a stationary symbol $b$ observed at time $0$.
   - *Formalization*: `Papers.arxiv_2512_10085.smith_stationary_sizeBiased_residual_mean` (`Examples.lean`) verifies that the stationary size-biased weights sum to $1$ and yield residual mean $(b + 1)/4 > 1/2$ for all $b \ge 2$.

7. **Decomposition $N_1^{n-1} = N_1^\tau + N_{\tau+q+1}^{n-1}$ when $\tau \ge n$ (Section 4.2, line 880)**
   - *Discrepancy*: Equality holds whenever $\tau < n$ (`countRange_one_eq_residual_add_tail`), whereas for $\tau \ge n$ one has $N_1^{n-1} \le N_1^\tau$ and $N_{\tau+q+1}^{n-1} = 0$.
   - *Formalization*: `Papers.arxiv_2512_10085.countRange_one_le_residual_add_tail` (`ClusterFramework.lean`) proves the unconditional inequality $N_1^{n-1} \le N_1^\tau + N_{\tau+q+1}^{n-1}$, which suffices for the MGF bound.

8. **Modulus bars, Cramer denominator, and inequality sign in the constant bounds $C'$ and $C''$ (Section 4.2, lines 1061–1085)**
   - *Discrepancy*: The printed bounds on $|C'_j|$ (Equation (16), lines 1061–1063) omit absolute-value bars on the complex denominator $a'_p(z_j)(x_1 - z_j)$, Equation (17) (line 1081) writes $a'_p(z_j)$ in place of $\det(V)$ from line 1078, and Equation (18) (line 1085) writes `=` as a typo for `≤`.
   - *Formalization*: `const1_bounds_of_ne_zero` (`VandermondeBound.lean`) takes norms `‖·‖` on both denominator factors, `colVandermonde_inv_mulVec_eq_cramer_div` uses `(colVandermonde z).det`, and `norm_colVandermonde_inv_mulVec_le` proves the `≤` inequality.

9. **Case $q = 1$ in Lemma 3 (line 1177) and regime threshold $d = 2$ in Lemma 6 (Section 5.1, lines 1275–1280)**
   - *Discrepancy*: In Lemma 3, when $q = 1$ the polynomial $a_p(z) = z - 1 - d$ has root $z_0 = 1 + d = 1 + d/(1+d)^0$, so strict inequalities require $q \ge 2$ (`clusterLeadingRoot_bounds`). In Lemma 6, lines 1277–1278 split cases at $d \le 1$ versus $d \ge 1$, whereas lines 1292–1293 bound $|z - 1| \le 2$ for $r \le 1$ ($d \le 2$) and $|z - 1| \le 2r$ for $r \ge 1$ ($d \ge 2$), giving the threshold $d = 2$. (In Remark 6 after Lemma 4, line 1200 also informally writes $d^{q-1}$ for $d^{1/(q-1)}$.)
   - *Counterexample & Formalization*: `Papers.arxiv_2512_10085.lower_counterexample_q_two` (`PolynomialAnalysis.lean`) proves that at $q = 2$ and $d = 3/2 \in (1, 2)$, the root $z = (1 - \sqrt{7})/2$ satisfies $|z| < (d/2)^{1/2}$, while `norm_lower_bound_le_two` and `norm_lower_bound_ge_two` establish the sharp lower bounds with threshold $d = 2$.

10. **Transposed numerators in Corollary 1 (Section 5.3, line 1519)**
    - *Discrepancy*: Line 1519 writes $(1 + r_1)^{q-2} \max_{1 \le j \le q-1} \{ (1 + r_1)/|a'_p(z_j)|,\, (2 + d)/|a'_p(z_0)| \}$, pairing $1 + r_1$ with $z_j$ ($j \ge 1$) and $2 + d$ with $z_0$ rather than $(1 + r_1)/|a'_p(z_0)|$ and $(2 + d)/|a'_p(z_j)|$.
    - *Counterexample & Formalization*: `Papers.arxiv_2512_10085.vandermondeCor_literal_counterexample` (`VandermondeBound.lean`) exhibits the explicit cubic $a_p(z) = z^3 - z^2 - 121/1000$ ($q = 3$) where the literal bound is strictly less than $\|V^{-1}\|_\infty$, and `matrixInfNorm_colVandermonde_inv_charPoly_le` proves the corrected bound.

11. **Explicit regularity hypotheses and cluster connectedness (`ClusterFramework.lean`, `MainTheorems.lean`, `PolynomialAnalysis.lean`)**
    - *Theorem 1 (`teoQ`, `teoQ_psi_le_one`, `teoQ_q_one`)*: Makes explicit the almost-sure cluster-termination hypothesis `HasFiniteCluster` under `P[|A]` (ensuring $\tau < \infty$ a.e.) and the conditional exponential integrability hypothesis `hint0` at $\lambda_0$; omits the unused ergodicity assumption (stationarity `MeasurePreserving` suffices, while ergodicity is proved separately for Example (b) in `exampleBMarkovMeasure_ergodic`) and the redundant upper bound $\epsilon < 1 - p$ (for $p + \epsilon > 1$ the deviation event is empty when $n \ge 1$).
    - *Lemma 4 (`exists_secondary_root_sharproots`, `not_isRoot_of_arg_le_pi_div`) and Corollary 1 (`matrixInfNorm_colVandermonde_inv_charPoly_le`)*: Makes explicit the hypotheses $q \ge 3$ in Lemma 4 (for $q = 2$, both roots are real and $\sin(\pi/(q-1)) = 0$) and $q \ge 2$ in Corollary 1 (for $q = 1$, $V = [1]$ has no secondary roots $z_1, \dots, z_{q-1}$).
    - *Cluster predicate (`IsCluster`)*: In Section 2.1, the formalization requires every occurrence $j_0 \in [m, m')$ to have a subsequent occurrence $j_1 \in (j_0, m']$ within distance $q$, avoiding the tautological $j_1 = j_0$ reading of the prose.

## Source & Attribution

- **Title**: *Large Deviation inequalities for sums of positive correlated variables with clustering*
- **Author(s)**: Miguel Abadi
- **Copyright**: Copyright © 2025 Miguel Abadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.10085 (`arXiv:2512.10085v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All definitions, lemmas, theorems, corollaries, remarks, and examples in the compiled source (`2021-06-25.tex`, lines 1–1713 up to `\end{document}`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside the namespace `Papers.arxiv_2512_10085`. Commented-out `\begin{comment}...\end{comment}` environments in the source file (`Theorem meio` and `Lemma particular`) are outside the compiled document and are not part of the formalization.

Statement discrepancies and implicit regularity hypotheses identified while formalizing the compiled text are documented in `## Formalization Notes`, together with machine-checked counterexamples and amended theorem statements.

## Module Map

- [`ClusterFramework.lean`](Papers/arxiv_2512_10085/ClusterFramework.lean) — Shift-space dynamics (`leftShift`, `indEvent`), $q$-cluster predicates (`IsCluster`, `HasFiniteCluster`, `clusterEnd`, `residualClusterSize`), prefix/range counting functions (`countRange`, `countPrefix`), conditional MGF parameters (`residualMGF`, `meanResidualCluster`, `thetaParam`, `kappaZero`, `kappaOne`), the fixed-time $\Psi(q)$-process mixing condition (`IsPsiProcess`) and literal printed formula (`IsPsiProcessLiteral`), MGF interpolation bounds (Lemmas 1 and 2 and lower-bound Remark 5), and the recursive MGF inequality `exp_countPrefix_recurrence`.
- [`PolynomialAnalysis.lean`](Papers/arxiv_2512_10085/PolynomialAnalysis.lean) — Geometry of roots of the characteristic polynomial $a_p(z) = z^q - z^{q-1} - d$ ($d > 0$): leading positive root bounds (Lemma 3), separability and root enumeration (`clusterRoots`), secondary root angular/modulus bounds (Lemmas 4, 5, and repaired Lemma 6), Cardano–Tartaglia cubic formulas (Lemma 7), and optimization of homogeneous cubics $e(x) = a x^3 + b x^2 - \delta x$ (Lemma 8).
- [`VandermondeBound.lean`](Papers/arxiv_2512_10085/VandermondeBound.lean) — Column Vandermonde matrices (`colVandermonde`), row-sum $\ell_\infty$-operator norm (`matrixInfNorm`), Gautschi's (1962) inverse Vandermonde norm bound (Theorem 3), decomposition $C = C' + C''$ of linear-recurrence constants (Section 4.2), and the repaired specialized bound (Corollary 1).
- [`MainTheorems.lean`](Papers/arxiv_2512_10085/MainTheorems.lean) — Quartic and cubic rate polynomials (`quarticQ`, `cubicR`), unique minimizers (`lambdaQ`, `lambdaR`), spectral majorization for linear recurrences (`recurrence_spectral_majorization`, `recurrenceConstants_zero_re_pos`), the main exponential deviation bounds (Theorem 1: `teoQ`, `teoQ_psi_le_one`, `teoQ_q_one`), and explicit sub-Gaussian / sub-exponential bounds (Theorem 2 and Equations (5)–(6): `teoR_bound`, `teoR`, `teoR_psi_le_one`, `cubicR_lambdaR_exact`).
- [`Examples.lean`](Papers/arxiv_2512_10085/Examples.lean) — Concrete process families from Section 3.2: (a) perturbed Markov chains (`perturbedMarkovMatrix`, `perturbedMarkovStationary`, Kac's formula, one-step covariance, $\Psi(1)$ coefficient, geometric residual MGF, $\kappa_1$, and $\epsilon \le 2p^*$ applicability), (b) symmetric random walk on a complete graph with a self-loop (`completeGraphWalk_params`), (c) Markov chains with stretching clusters for $q = 2$ (`stretchingMarkovMatrix`, `stretchingMarkovStationary`, quadratic characteristic roots, and $2 \times 2$ Vandermonde initial constants), and (d) the generalized Smith regeneration model (`smithPaperMGF`, block mean, residual mean, $\kappa_1$, and size-biased stationary residual mean).
- [`MarkovInstantiation.lean`](Papers/arxiv_2512_10085/MarkovInstantiation.lean) — Ergodicity of irreducible aperiodic finite-state Markov chains (`markovChainLaw_ergodic_of_pow_pos`), path-space construction `exampleBMarkovMeasure` for Example (b), verification of `IsPsiProcess`, `HasFiniteCluster`, and exponential integrability, and end-to-end instantiation of `teoQ` and `teoR` (`exampleB_teoQ_teoR`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2512_10085/ErrataCounterexamples.lean) — Machine-checked path-space Markov-chain counterexamples witnessing the necessity of conditioning on a fixed cluster endpoint $\tau = a$ in $\Psi(q)$ (`literal_psi_def_counterexample`) and of including the drift shift $\tilde{\epsilon} = \epsilon - (p^* - p)$ when $\Psi(q) > 1$ (`teoQ_teoR_unshifted_eps_counterexample`).
