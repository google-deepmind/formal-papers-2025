# Formalization of `arXiv:2505.04546v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern compiled statements in `main.tex` (`arXiv:2505.04546v1`, submitted 2025-05-07).

1. **Consumption cap typo in the definition of $B(i)$ (`main.tex`, Section 5, unnumbered display at line 936)**
   - **Compiled statement**: In the formalization of the smart grid energy management game, the unnumbered definition at line 936 writes
     $$B(i) = \{(b^p, b^c) : b^p \in \{0, 1, \ldots, N_p\},\ b^c \in \{0, 1, \ldots, (i + b^p) \wedge N_s\}\},$$
     using the storage capacity $N_s$ as the upper bound on energy consumption $b^c$ instead of the maximum consumable energy $N_c$ introduced in Example 5.1 (line 923: $0 \le b_n^c \le (i_n + b_n^p) \wedge N_c$) and used in the numerical instantiation ($N_s = 2, N_c = 3$, line 959 and Table 2, line 994, where action $(2, 3)$ appears).
   - **Discrepancy and counterexample**: When $N_c > N_s$, the expression in line 936 excludes valid consumption levels $b^c \in \{N_s + 1, \ldots, \min(i + b^p, N_c)\}$. For $N_s = 2, N_p = 2, N_c = 3$ at state $i = 1$, the pair $b = (2, 3)$ belongs to the true admissible action set `smartGridAdmB 2 2 3 1` ($3 \le (1 + 2) \wedge 3$) and carries positive weight $0.2501$ in Table 2, but fails the literal line-936 set `smartGridAdmBTypo 2 2 3 1` ($3 \not\le (1 + 2) \wedge 2$). This is formally proved in `Papers.arxiv_2505_04546.smartGridAdmB_ne_smartGridAdmBTypo_witness` (`Papers/arxiv_2505_04546/SmartGridExample.lean`).
   - **Formalization**: Define `smartGridAdmB` with cap $N_c$ matching Example 5.1 (line 923) and Table 2; `Papers.arxiv_2505_04546.smartGridAdmB_eq_of_le` proves that the two definitions coincide whenever $N_c \le N_s$.

2. **Support range in Assumption 5.1 (`main.tex`, Section 5, lines 949–957)**
   - **Compiled statement**: Assumption 5.1 (line 950) assumes $Q(k) > 0$ for all $k \in \{-N_c, -N_c + 1, \ldots, 0, 1, \ldots, N_s\}$. In the proof of Proposition 5.1 (line 956), this is claimed to imply $\mathbb{P}_i^{\pi, \sigma}(X_1 = j) \ge \min_{a \in A(i), b \in B(i)} P(j \mid i, a, b) \ge \min_{-N_c \le k \le N_s} Q(k) > 0$ for all $i, j \in E$.
   - **Discrepancy and counterexample**: By Equation (5.2) (lines 940–942), for $0 < j < N_s$ the transition probability is $P(j \mid i, a, b) = Q(j - (i + b^p - b^c))$, and for $j = 0$ it is $\sum_{k = -\infty}^{-(i + b^p - b^c)} Q(k)$. When $b^c = 0$, $i = N_s$, and $b^p = N_p$, the net pre-generation balance is $i + b^p - b^c = N_s + N_p$, so reaching state $j = 0$ from $i = N_s$ requires $k \le -(N_s + N_p)$, and reaching state $j = 1$ requires $k = 1 - (N_s + N_p)$. Whenever $N_c < N_s + N_p - 1$, Assumption 5.1 does not constrain $Q(k)$ for $k < -N_c$, and Assumption 3.1 (`IsIrreducibleGame`) can fail: at $N_s = 2, N_p = 2, N_c = 1, M = 0$ with $Q$ uniform on $\{-1, 0, 1, 2\}$, Assumption 5.1 (`SmartGridSupportAssump 2 1 Q`) holds, yet under the deterministic stationary policy $g(2) = (2, 0)$ state $2$ is absorbing ($P(2 \mid 2, 0, (2, 0)) = 1$), so `IsIrreducibleGame` fails (`Papers.arxiv_2505_04546.smartGridGame_counterexample_not_irreducible` in `Papers/arxiv_2505_04546/SmartGridExample.lean`).
   - **Formalization**: Require $Q(k) > 0$ on $\{-(N_s + N_p - 1), \ldots, N_s\}$ for $N_s \ge 2$ (giving two-step irreducibility via state $1$) and on $\{-(N_s + N_p), \ldots, N_s\}$ for $N_s = 1$ (`SmartGridStrongSupportAssump`), yielding Proposition 5.1 unconditionally (`smartGridGame_hasGameValue_and_saddle_of_strongSupport`). Furthermore, `smartGridStrongSupportAssump_of_supportAssump` and `smartGridGame_hasGameValue_and_saddle_of_supportAssump` show that the paper's stated Assumption 5.1 implies the repaired support condition whenever $N_s \ge 2$ and $N_s + N_p - 1 \le N_c$ (which holds in the numerical instantiation $N_s = 2, N_p = 2, N_c = 3$).

## Source & Attribution

- **Title**: *Algorithms for zero-sum stochastic games with the risk-sensitive average criterion*
- **Author(s)**: Fang Chen, Xianping Guo, Xin Guo, Junyu Zhang
- **Copyright**: Copyright © 2025 Fang Chen, Xianping Guo, Xin Guo, Junyu Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.04546 (`arXiv:2505.04546v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This repository contains a complete Lean 4 formalization of all definitions, assumptions, lemmas, propositions, theorems, corollaries, algorithms, and analytical examples in Fang Chen, Xianping Guo, Xin Guo, and Junyu Zhang, *Algorithms for zero-sum stochastic games with the risk-sensitive average criterion* (`arXiv:2505.04546v1`, `main.tex`).

- Every theorem and lemma is proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- Two minor compiled-source discrepancies in Section 5 (the unnumbered definition of $B(i)$ at line 936 using consumption cap $N_s$ instead of $N_c$, and Assumption 5.1's support range when $N_c < N_s + N_p - 1$) are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`.
- Floating-point rounding tables (Tables 1 and 2, `main.tex` lines 970–1000) reflect numerical floating-point runs of Algorithms 1 and 2; the exact analytical foundations—Gaussian normalization, exact stage-cost span $M_c = \ln(17/2) + 13/20$, threshold inequality $\theta = 0.01 < -\ln(1 - \eta)/(3 M_c)$, and finite-time convergence of Algorithms 1 and 2 on the concrete smart grid game at $\varepsilon = 0.05$—are formally proved in [`SmartGridNumerical.lean`](Papers/arxiv_2505_04546/SmartGridNumerical.lean).

## Module Map

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2505_04546.lean`](Papers/arxiv_2505_04546/) | Umbrella | Public root export of all formalization modules |
| [`Game.lean`](Papers/arxiv_2505_04546/Game.lean) | Section 2 (Equation (2.1), Definition 2.1) | `RiskSensitiveGame`, admissible triples $\mathbb{K}$, randomized/Markov/stationary/deterministic policy hierarchies ($\Pi_1, \Pi_1^m, \Pi_1^s, \Pi_1^{sd}$ and $\Pi_2, \Pi_2^m, \Pi_2^s, \Pi_2^{sd}$), one-step kernels |
| [`PathLaw.lean`](Papers/arxiv_2505_04546/PathLaw.lean) | Section 2 | Ionescu–Tulcea strategic path measure $\mathbb{P}_i^{\pi, \sigma}$ on $(E \times A \times B)^{\mathbb{N}}$, uniqueness, cylinder formulas, Markov shift identities |
| [`Model.lean`](Papers/arxiv_2505_04546/Model.lean) | Section 2 (Equations (2.2)–(2.3), Definition 2.2) | Risk-sensitive average cost $J(i, \pi, \sigma)$, upper/lower values, `HasGameValue`, `IsEpsOptimal1`/`2`, `IsEpsSaddlePoint`, `IsSaddlePoint` |
| [`ShapleyOperator.lean`](Papers/arxiv_2505_04546/ShapleyOperator.lean) | Section 3 (Definition 3.1, Lemma 3.1) | Shapley operator $\mathcal{L}$, minimax selectors (Definition 3.1), Primal/Dual LP duality (Lemma 3.1), Perron root $\rho$, perturbed Brouwer nonlinear Krein–Rutman eigenpair |
| [`Irreducibility.lean`](Papers/arxiv_2505_04546/Irreducibility.lean) | Section 3 (Assumption 3.1, Definition 3.2, Proposition 3.2, Remark 3.1) | Irreducibility condition (`IsIrreducibleGame`), irreducibility coefficient $\gamma$, avoidance probabilities $V_k^j$, Proposition 3.2, Remark 3.1 |
| [`ValueApproximation.lean`](Papers/arxiv_2505_04546/ValueApproximation.lean) | Section 3 (Proposition 3.1, Theorem 3.1, Algorithm 1) | Existence of value and stationary saddle point (Proposition 3.1), monotone upper/lower sequences $\lambda_n, \zeta_n$ (Theorem 3.1), Algorithm 1 (`algo1Value`) |
| [`PinnedBellman.lean`](Papers/arxiv_2505_04546/PinnedBellman.lean) | Section 4 (Proposition 4.1) | Fixed-point characterization of $\varepsilon$-saddle points (Proposition 4.1) and pinned Bellman operator contraction parameters ($\eta, k_\varepsilon, N_\varepsilon$) |
| [`SaddleApproximation.lean`](Papers/arxiv_2505_04546/SaddleApproximation.lean) | Section 4 (Theorem 4.1, Corollary 4.1, Algorithm 2) | Convergence rate of pinned value iteration (Theorem 4.1), optimal anchor state $i_*$ (Corollary 4.1), Algorithm 2 (`algo2SaddlePair`) |
| [`CostShift.lean`](Papers/arxiv_2505_04546/CostShift.lean) | Sections 2 & 5 | Additive cost-shift invariance (`shiftedGame`) bridging $c \ge 0$ normalization to signed payoffs $R(b^c) - C(a, b^p)$ |
| [`SmartGridExample.lean`](Papers/arxiv_2505_04546/SmartGridExample.lean) | Section 5 (Example 5.1, Equation (5.2), Assumption 5.1, Proposition 5.1) | Smart grid stochastic game (`smartGridGame`), Assumption 5.1, Proposition 5.1, consumption-cap & support counterexamples and adjusted formulations |
| [`SmartGridNumerical.lean`](Papers/arxiv_2505_04546/SmartGridNumerical.lean) | Section 5 (Equation (5.3)) | Discretized Gaussian generation $Q(k)$, `concreteSmartGridGame`, exact $M_c = \ln(17/2) + 13/20$, threshold check $\theta < -\ln(1 - \eta)/(3 M_c)$, joint Algorithm 1 & 2 validity |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 2: Equation (2.1) & Definition 2.1 (lines 150–173) | `RiskSensitiveGame`, `Policy1`, `MarkovPolicy1`, `StationaryPolicy1`, `DetStationaryPolicy1` (and Player 2 counterparts) | [`Game.lean`](Papers/arxiv_2505_04546/Game.lean) |
| Section 2: Strategic measure $\mathbb{P}_i^{\pi, \sigma}$ (lines 175–183) | `pathLaw`, `isPathLawSpec_pathLaw`, `IsPathLawSpec.eq_pathLaw` | [`PathLaw.lean`](Papers/arxiv_2505_04546/PathLaw.lean) |
| Section 2: Equations (2.2)–(2.3) & Definition 2.2 (lines 185–217) | `riskSensitiveAvgCost`, `upperValue`, `lowerValue`, `HasGameValue`, `IsEpsOptimal1`, `IsEpsOptimal2`, `IsEpsSaddlePoint`, `IsSaddlePoint` | [`Model.lean`](Papers/arxiv_2505_04546/Model.lean) |
| Section 3: Definition 3.1 (lines 258–263) | `IsMinimaxSelector`, `exists_isMinimaxSelector` | [`ShapleyOperator.lean`](Papers/arxiv_2505_04546/ShapleyOperator.lean) |
| Section 3: Lemma 3.1 (lines 266–295) | `exists_isMinimaxSelector_and_lpOptimal`, `isMinimaxSelector_of_lpOptimal` | [`ShapleyOperator.lean`](Papers/arxiv_2505_04546/ShapleyOperator.lean), [`PinnedBellman.lean`](Papers/arxiv_2505_04546/PinnedBellman.lean) |
| Section 3: Assumption 3.1 (lines 298–300) | `IsIrreducibleGame`, `isIrreducibleGame_iff_exists_pow_pos` | [`Irreducibility.lean`](Papers/arxiv_2505_04546/Irreducibility.lean) |
| Section 3: Proposition 3.1 (lines 303–315) | `perronRoot_eq_opNormSup_lim`, `exists_pos_shapley_eigenpair`, `pro_value_gameValue_and_saddle` | [`ShapleyOperator.lean`](Papers/arxiv_2505_04546/ShapleyOperator.lean), [`ValueApproximation.lean`](Papers/arxiv_2505_04546/ValueApproximation.lean) |
| Section 3: Definition 3.2 (lines 364–370) | `irreducibilityCoeff` | [`Irreducibility.lean`](Papers/arxiv_2505_04546/Irreducibility.lean) |
| Section 3: Proposition 3.2 & Remark 3.1 (lines 374–508) | `avoidanceProb`, `irreducibilityCoeff_eq_one_sub_max_avoidanceProb`, `isIrreducibleGame_iff_irreducibilityCoeff_pos`, `isIrreducibleGame_iff_max_avoidanceProb_lt_one` | [`Irreducibility.lean`](Papers/arxiv_2505_04546/Irreducibility.lean) |
| Section 3: Theorem 3.1 & Algorithm 1 (lines 515–614) | `upperSeq`, `lowerSeq`, `antitone_upperValueApprox`, `tendsto_upperValueApprox`, `monotone_lowerValueApprox`, `tendsto_lowerValueApprox`, `algo1Value`, `algo1Value_spec` | [`ValueApproximation.lean`](Papers/arxiv_2505_04546/ValueApproximation.lean) |
| Section 4: Proposition 4.1 (lines 623–625) | `pro_var_sd` | [`PinnedBellman.lean`](Papers/arxiv_2505_04546/PinnedBellman.lean) |
| Section 4: Theorem 4.1, Corollary 4.1 & Algorithm 2 (lines 694–912) | `pinnedIter_approx_and_saddle`, `thm_sd`, `sd_cor`, `algo2SaddlePair`, `algo2SaddlePair_isEpsSaddlePoint` | [`SaddleApproximation.lean`](Papers/arxiv_2505_04546/SaddleApproximation.lean) |
| Section 5: Example 5.1 & Equation (5.2) (lines 918–944) | `smartGridGame`, `smartGridAdmB`, `smartGridAdmB_ne_smartGridAdmBTypo_witness`, `smartGridAdmB_eq_of_le` | [`SmartGridExample.lean`](Papers/arxiv_2505_04546/SmartGridExample.lean) |
| Section 5: Assumption 5.1 & Proposition 5.1 (lines 949–957) | `SmartGridSupportAssump`, `SmartGridStrongSupportAssump`, `smartGridGame_counterexample_not_irreducible`, `smartGridGame_hasGameValue_and_saddle_of_strongSupport`, `smartGridGame_hasGameValue_and_saddle_of_supportAssump` | [`SmartGridExample.lean`](Papers/arxiv_2505_04546/SmartGridExample.lean) |
| Section 5: Equation (5.3) & numerical verification (lines 959–971) | `gaussianGenProb`, `concreteSmartGridGame`, `concreteSmartGrid_costSpan`, `concreteSmartGrid_theta_lt_saddleThreshold`, `concreteSmartGrid_algo1_and_algo2_valid` | [`SmartGridNumerical.lean`](Papers/arxiv_2505_04546/SmartGridNumerical.lean) |
