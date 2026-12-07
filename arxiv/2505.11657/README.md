# Heteroclinic Connection in a Nicholson's Delayed Model with Harvesting Term

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical framework, estimates, and existence theorem for monotone heteroclinic orbits in the two-delay Nicholson blowflies model with linear harvesting:

$$x'(t) = -\delta x(t) - H x(t - \sigma) + \rho x(t - r) e^{-x(t - r)}.$$

## Formalization Notes

1. **Section 3.2, Lemma 3.3** (`heteroclinasHarvesting_28_04_2025.tex`, lines 637–675, `arXiv:2505.11657` staged source dated `2025-05-16` / `v1`):

   - **Compiled source statement**: For $\sigma_0 > 0$ satisfying $1 = \sigma_0 H e^{1 + \sigma_0 \delta}$ and for any $\sigma \in (0, \sigma_0]$, there exists $\epsilon > 0$ such that for all $\mu \in [\mu_0 - \epsilon, \mu_0 + \epsilon]$ (where $\mu_0 = 1/\sigma + \delta$),
     $$\mu - \delta - H e^{\sigma \mu} \ge 0.$$
   - **Note**: At the right endpoint $\sigma = \sigma_0$, we have $\sigma_0 \mu_0 = 1 + \sigma_0 \delta$ and therefore
     $$g(\mu_0) := \mu_0 - \delta - H e^{\sigma_0 \mu_0} = \frac{1}{\sigma_0} - H e^{1 + \sigma_0 \delta} = 0, \qquad g'(\mu_0) = 1 - \sigma_0 H e^{1 + \sigma_0 \delta} = 0.$$
     Since $g''(\mu) = -\sigma_0^2 H e^{\sigma_0 \mu} < 0$ everywhere (equivalently, $e^{\sigma_0(\mu - \mu_0)} > 1 + \sigma_0(\mu - \mu_0)$ for $\mu \neq \mu_0$), $g(\mu) < 0$ for every $\mu \neq \mu_0$. Thus no $\epsilon > 0$ neighborhood around $\mu_0$ satisfies $g(\mu) \ge 0$ when $\sigma = \sigma_0$. (In the proof at line 671, the strict inequality $g(\mu_0) > \frac{1}{\sigma} - \frac{1}{\sigma_0} \ge 0$ also holds only for $\sigma < \sigma_0$.)
   - **Compiling counterexample**:
     - `Papers.arxiv_2505_11657.mu_sub_delta_sub_exp_lt_zero_of_ne_at_sigma0` and `Papers.arxiv_2505_11657.not_exists_nhds_mu0_nonneg_at_sigma0` in `Papers/arxiv_2505_11657/NicholsonBounds.lean`.
     - Concrete intended-domain witness `Papers.arxiv_2505_11657.lemma3_3_erratum_counterexample` in `Papers/arxiv_2505_11657/ParameterWitnesses.lean` for $(\delta, H, \rho, \sigma, r) = (1, 2, 6, \sigma_0, 9/5)$, where all standing hypotheses `(A1)`–`(A2)` and $\sigma \in (0, \sigma_0]$ hold ($1 < \rho/(\delta + H) = 2 \le e$ and $0 < \sigma_0 < 1/5 < 9/5$) while no $\epsilon > 0$ neighborhood of $\mu_0 = 1/\sigma_0 + 1$ exists.
   - **Amended statements**:
     - On the open interval $\sigma \in (0, \sigma_0)$, the full neighborhood conclusion holds (`exists_nhds_mu0_nonneg_of_lt_sigma0` in `Papers/arxiv_2505_11657/NicholsonBounds.lean`).
     - On the full half-open interval $\sigma \in (0, \sigma_0]$, the pointwise inequality holds at $\mu_0 = 1/\sigma + \delta$ (`mu0_sub_delta_sub_exp_nonneg` in `Papers/arxiv_2505_11657/NicholsonBounds.lean`), which suffices unconditionally for Lemma 3.4 (`isUpperSolution_nicholsonUpperSol_mu0`) and Theorem 1.1 (`exists_monotone_heteroclinic_nicholson`).

## Source & Attribution

- **Title**: *Heteroclinic Connection in a Nicholson's delayed model with Harvesting term*
- **Author(s)**: Adrian Gomez, Cesar Guayasamin
- **Copyright**: Copyright © 2025 Adrian Gomez, Cesar Guayasamin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.11657 (`arXiv:2505.11657v1`, staged source dated `2025-05-16` / `v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized definitions, lemmas, and theorems in `Papers.arxiv_2505_11657` are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- The formalization covers all analytical results in Sections 1, 2, 3.1, 3.2, and 3.3 of `heteroclinasHarvesting_28_04_2025.tex`, including the Wu–Zou monotone iteration scheme, exponential quasi-monotonicity, characteristic-root existence and uniqueness, upper/lower solution verification, Theorem 1.1 (`exists_monotone_heteroclinic_nicholson`), the Section 3.3 iterative convergence theorem, and formal verification of the concrete parameter choice $(\delta, H, \rho, \sigma, r) = (1, 2, 6, 3/20, 9/5)$ from Section 3.3 and Figures 2–4.
- Illustrative numerical plots (Figures 1–4) are outside the formal scope; one endpoint statement discrepancy in Lemma 3.3 at $\sigma = \sigma_0$ is documented with a compiling counterexample and amended forms in `## Formalization Notes`.

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Eq. (5), Definitions 2.1–2.2, `(H1)`–`(H2)`, Eq. (6), Lemmas 2.1–2.4, `(P1)`–`(P4)` | `Papers/arxiv_2505_11657/MonotoneIteration.lean` | `IsMonotoneHeteroclinicSolution`, `HasNoIntermediateEquilibrium`, `IsExpQuasiMonotone`, `profileSet`, `monotoneOperator`, `IsUpperSolution`, `IsLowerSolution`, `integralIterate`, `iterateSeq`, `limitSolution` |
| Section 2: Theorem 2.1 | `Papers/arxiv_2505_11657/MonotoneIteration.lean` | `exists_monotone_heteroclinic_solution` |
| Sections 3.1 & 3.2: Eq. (13), Lemmas 3.1–3.5 | `Papers/arxiv_2505_11657/NicholsonBounds.lean` | `nicholsonEquilibrium`, `nicholsonFunctional`, `hasNoIntermediateEquilibrium_nicholsonFunctional`, `isExpQuasiMonotone_nicholsonFunctional_of_le`, `exists_sigma_isExpQuasiMonotone_nicholsonFunctional`, `charZero`, `existsUnique_pos_root_charZero_of_le_sigma0`, `existsUnique_pos_sigma0`, `mu0_sub_delta_sub_exp_nonneg`, `exists_nhds_mu0_nonneg_of_lt_sigma0`, `nicholsonUpperSol`, `isUpperSolution_nicholsonUpperSol`, `nicholsonLowerSol`, `isLowerSolution_nicholsonLowerSol` |
| Section 3.2: Lemmas 3.6–3.7 | `Papers/arxiv_2505_11657/MainHeteroclinic.lean` | `nicholsonUpperSol_mem_profileSet`, `nicholsonLowerSol_le_nicholsonUpperSol`, `monotone_exp_mul_nicholsonUpperSol_sub_lower`, `nicholsonLowerUpper_compatible` |
| Section 1 & Section 3.2: Theorem 1.1 | `Papers/arxiv_2505_11657/MainHeteroclinic.lean` | `IsNicholsonHeteroclinicSolution`, `exists_monotone_heteroclinic_nicholson` |
| Section 3.3: Iterative scheme, Eq. (20) | `Papers/arxiv_2505_11657/MainHeteroclinic.lean` | `nicholsonMonotoneOperator`, `nicholsonIterateSeq`, `nicholsonLimitSolution`, `tendsto_nicholsonIterateSeq`, `nicholsonLimitSolution_isNicholsonHeteroclinicSolution` |
| Section 3.3 / Figures 2–4: Concrete parameter witnesses & Lemma 3.3 endpoint counterexample | `Papers/arxiv_2505_11657/ParameterWitnesses.lean` | `exampleSigma0`, `exampleLam`, `example_cond3_at_33_100`, `example_nicholson_heteroclinic`, `example_mu_section3_3`, `lemma3_3_erratum_counterexample` |
