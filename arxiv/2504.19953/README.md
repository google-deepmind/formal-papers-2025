# Static Marginal Expected Shortfall: Systemic Risk Measurement Under Dependence Uncertainty

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and analytical examples from `arXiv:2504.19953v2`,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Static marginal expected shortfall: Systemic risk measurement under dependence uncertainty*
- **Author(s)**: Jinghui Chen, Edward Furman, X. Sheldon Lin
- **Copyright**: Copyright © 2025 Jinghui Chen, Edward Furman, X. Sheldon Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19953 (`arXiv:2504.19953v2`); arXiv q-fin.RM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: All compiled mathematical definitions, theorems, propositions,
  corollaries, and analytical worked examples in `MES_under_dependence_uncertainty_v4.tex`
  (`arXiv:2504.19953v2`):
  - Section 2: Definitions 2.1–2.3 (joint mixability, $p$-concentration, $\mathrm{LES}_p$),
    Theorem 2.1 (unconstrained and factor-constrained rearrangement bounds and feasible-set
    cross-link counterexamples), Proposition 2.1 (continuous-CDF bounds), the $p \to 0^+$
    limit collapse $\lim_{p \to 0^+} \mathrm{MES}_p(X_j, S) = \lim_{p \to 0^+} \mathrm{LES}_{1-p}(X_j)
    = \lim_{p \to 0^+} \mathrm{ES}_p(X_j) = \lim_{p \to 0^+} m_j^f(p) = \lim_{p \to 0^+} M_j^f(p)
    = \mu_j$ (Figure 1, $X_i \sim \mathrm{Lognorm}(0, 1)$, $b_1 = 0.1, b_2 = 0.9$), Corollary 2.1
    (countermonotonicity sharpness), Propositions 2.2–2.3 (symmetric and pairwise jointly mixable
    marginals, plus `d ≤ 2` sharpness witnesses for Proposition 2.2), and Examples 2.1–2.4
    (including factor-preserving counterexamples refuting $m_j^f(p)$ in Example 2.4 Parts (1)–(2)).
  - Section 3: Dependence-uncertainty spread $\delta_{j,p}$, Propositions 3.1–3.3 (Additive,
    Multiplicative, and Minimum-Based Background Risk Models), Example 3.1 (`abrmRisk` realizations,
    $p$-invariance of $\delta_{j,p}$ for bivariate normal factor couplings, analytical coefficient
    ordering and Figure 2 monotonicity / unique minimum at $b_2 = -b_1$, unconstrained Gaussian
    bounds, $b_2 = -b_1$ degeneracy, and $Y$-dependent refutations of $M_j^f(p)$ and $m_j^f(p)$),
    Example 3.2 (Lomax $\mathrm{MBRM}$ marginal law, exact $\mathrm{ES}_p$/$\mathrm{LES}_{1-p}$,
    upper-bound identities, and counterexamples refuting antimonotonicity and
    $m_0^{\mathrm{cont}} = m_0^{f,\mathrm{cont}} = \mathrm{LES}_{1-p}$), and Example 3.3
    (exponential $\mathrm{MBBRM}$ marginal law, $\mathrm{VaR}_p$/$\mathrm{ES}_p$, exact upper
    bounds $(1 - \ln(1 - p)) / (\lambda_0 + \lambda)$, paper's antimonotone evaluations, and
    constructive counterexamples refuting $m_j(p)$ and $m_j^f(p)$).
  - Section 4: Theorem 4.1 (Weighted Insurance Pricing Model), Proposition 4.1 (bivariate normal
    bounds) and Remark 4.2 (elliptical / general affine conditional expectation bounds), Theorem 4.2
    (nonnegative/nonpositive risks under linear conditional expectation), and Example 4.1
    (three-risk uniform mixing copula, exact $m_j^l(p) = 1 / 2$ via $N$-bin cyclically
    symmetrized smoothing, and wired $\delta_{j,p} = 1 / 2$).
  - Section 5: Fama–French five-factor model rearrangement bounds and Section 5.4 Systemic Risk
    Criticality Index ($\mathrm{SRCI}$) monotonicity and upper-bound-coincidence identities.
- **Empirical & numerical plots**: The empirical S&P 500 equity-return study (Sections 5.1–5.3,
  Figures 4–6, and empirical Table 3 entries), the numerical quadrature/Monte Carlo plot curves
  in Figures 1–3, the Monte Carlo approximations of $m_j(p)$ and $m_j^f(p)$ in Example 3.3, and
  the rounded decimal entries in Tables 1–2 (whose exact analytical formulas are formalized) are
  data/plot artifacts outside the mathematical theorems.
- **Statement clarifications**: Several statements in `arXiv:2504.19953v2` require mild regularity
  side conditions (such as $F_S(\mathrm{VaR}_p(S)) = p$, $d \ge 3$ for non-degenerate sums of
  pairwise jointly mixable marginals, or deterministic $Y$ for replacing $S_Y^c$ by the
  comonotonic sum), and certain bound or sharpness claims in Theorem 2.1, Proposition 2.1,
  Corollary 2.1, Proposition 2.3, Propositions 3.1–3.3, Theorem 4.2, Examples 2.1, 2.2, 2.4, 3.1,
  3.2, and 3.3, and Figure 3 require refinement under the stated hypotheses. Each point is
  documented below under `## Formalization Notes` together with its compiling standard-Lean-axioms
  counterexample on genuine probability spaces and the corresponding sharp repaired theorem.

## Module Structure

| Module | Paper Sections & Results |
| :--- | :--- |
| `Papers/arxiv-2504.19953.lean` | Root umbrella re-exporting all 15 paper modules |
| `Papers/arxiv-2504.19953/Defs.lean` | Section 2.1 (Defs 2.1–2.3), risk measures, feasible sets, bounds, $\delta_{j,p}$, $\mathrm{SRCI}$ |
| `Papers/arxiv-2504.19953/UnconstrainedAndFactorBounds.lean` | Section 2.2, Theorem 2.1, Appendix A, unconstrained Gaussian unboundedness |
| `Papers/arxiv-2504.19953/SharpnessAndErrata.lean` | Sections 2.2–2.3, Prop 2.1, Cor 2.1, Props 2.2–2.3, Appendices B–C, counterexamples |
| `Papers/arxiv-2504.19953/FactorModels.lean` | Section 3 ($\delta_{j,p}$, Props 3.1–3.3: $\mathrm{ABRM}$, $\mathrm{MBRM}$, $\mathrm{MBBRM}$), Section 5 (Fama–French five-factor model, $\mathrm{SRCI}$), counterexample |
| `Papers/arxiv-2504.19953/LinearConditionalExpectation.lean` | Section 4, Theorem 4.1 ($\mathrm{WIPM}$), Prop 4.1 (bivariate normal), Theorem 4.2 (nonnegative/nonpositive risks), Appendices D–E |
| `Papers/arxiv-2504.19953/ZeroLimitAndElliptical.lean` | Section 2.2 / Figure 1 $p \to 0^+$ limit collapse, lognormal factor model ($b_1 = 0.1, b_2 = 0.9$), Example 3.1 / Figure 2 spread monotonicity and unique minimum at $b_2 = -b_1$, Remark 4.2 elliptical/affine bounds, Prop 2.1–2.3 witnesses |
| `Papers/arxiv-2504.19953/Examples.lean` | Examples 2.2, 2.3, 3.1 ($\mathrm{ABRM}$ normal coefficients), 3.3 ($\mathrm{MBBRM}$ exponential marginals), and 4.1 (3-uniform mixing copula & Thm 4.2 counterexamples) |
| `Papers/arxiv-2504.19953/SharpnessExamples.lean` | Theorem 2.1 cross-link counterexamples, Example 2.1 (discrete uniform risks on `Fin 5`), and Example 2.4 Parts (1)–(2) fixed-coupling evaluations |
| `Papers/arxiv-2504.19953/Example24Counterexamples.lean` | Example 2.4 Parts (1)–(2) constructive factor-preserving counterexamples refuting $m_j^f(p)$ |
| `Papers/arxiv-2504.19953/GaussianAbrmExamples.lean` | Example 3.1 `abrmRisk` realizations, wired spread, `b₂ = -b₁` degeneracy, and $Y$-dependent refutations of $M_j^f(p)$ and $m_j^f(p)$ |
| `Papers/arxiv-2504.19953/LomaxExamples.lean` | Example 3.2 (Lomax $\mathrm{MBRM}$ bounds and lower-bound counterexamples) and Example 3.1 (unconstrained Gaussian $M_j$ and $m_0 < 0$ counterexample) |
| `Papers/arxiv-2504.19953/ExponentialMbbrmExample.lean` | Example 3.3 exact $\mathrm{MBBRM}$ upper bounds $M_j^{\mathrm{cont}} = M_j^{f,\mathrm{cont}}$ and paper's antimonotone formulas |
| `Papers/arxiv-2504.19953/ExponentialMbbrmUnconstrainedErratum.lean` | Example 3.3 unconstrained lower-bound counterexample refuting $m_j(p)$, plus uniform-slice log-integral helpers |
| `Papers/arxiv-2504.19953/ExponentialMbbrmFactorErratum.lean` | Example 3.3 factor-constrained lower-bound counterexample refuting $m_j^f(p)$ |
| `Papers/arxiv-2504.19953/UniformLinearCondExample.lean` | Example 4.1 sharp constrained lower bound $m_j^l(p) = 1 / 2$ via $N$-bin cyclically symmetrized smoothing and wired $\delta_{j,p} = 1 / 2$ |

## Formalization Notes

All references below are to the compiled LaTeX source `MES_under_dependence_uncertainty_v4.tex`
of `arXiv:2504.19953v2`. Every item below is accompanied by a compiling Lean 4 counterexample
under standard Lean axioms on genuine probability spaces satisfying the standing hypotheses of
the paper, together with the corresponding sharp repaired theorem or verified benchmark formula
in `Papers.arxiv_2504_19953`.

1. **Proposition 2.1 (`MES_under_dependence_uncertainty_v4.tex:213`, `arXiv:2504.19953v2`) — Atom of $S$ at $\mathrm{VaR}_p(S)$**:
   Continuity of each marginal CDF $F_i$ does not prevent the dependent aggregate sum
   $S = \sum_{i=1}^d X_i$ from having a point mass at $\mathrm{VaR}_p(S)$ with
   $F_S(\mathrm{VaR}_p(S)) > p$, allowing $\mathrm{MES}_p(X_j, S) > \mathrm{ES}_p(X_j)$
   (and making the unrestricted feasible set `unconstrainedMesSet` unbounded above for two
   standard normal risks, proved in
   `Papers.arxiv_2504_19953.not_bddAbove_unconstrainedMesSet_gaussian`).
   - *Counterexample*: `Papers.arxiv_2504_19953.exists_continuous_marginals_mesRisk_gt_esRisk`
     (`SharpnessAndErrata.lean`) constructs $X_1, X_2 \sim \mathrm{Unif}[0, 1]$ with continuous
     CDFs such that $F_S(\mathrm{VaR}_{1/2}(S)) = 2 / 3 \ne 1 / 2$ and
     $\mathrm{MES}_{1/2}(X_1, S) = 5 / 6 > 3 / 4 = \mathrm{ES}_{1/2}(X_1)$.
   - *Sharp repair*: Adding $F_S(\mathrm{VaR}_p(S)) = p$ (automatic when $S$ has a continuous CDF)
     restores all inequalities in
     `Papers.arxiv_2504_19953.lesRisk_one_sub_le_mesRisk_of_continuous_cdf`,
     `Papers.arxiv_2504_19953.lesRisk_one_sub_le_unconstrainedContLowerBound_of_continuous_cdf`,
     and `Papers.arxiv_2504_19953.unconstrainedContUpperBound_eq_esRisk_of_continuous_cdf`.

2. **Theorem 2.1 (Eq. (2.2), `MES_under_dependence_uncertainty_v4.tex:202`, `arXiv:2504.19953v2`) — Interleaved cross-links across feasible sets**:
   While the five-term rearrangement chain holds for each fixed factor model
   (`Papers.arxiv_2504_19953.upper_bound_rearrangement_chain`) and the outer feasible-set bounds
   hold (`Papers.arxiv_2504_19953.mesRisk_antimonotone_le_unconstrainedContLowerBound`,
   `Papers.arxiv_2504_19953.unconstrainedContUpperBound_le_mesRisk_comonotone`,
   `Papers.arxiv_2504_19953.unconstrainedContLowerBound_le_factorContLowerBound`,
   `Papers.arxiv_2504_19953.factorContLowerBound_le_mesRisk`,
   `Papers.arxiv_2504_19953.mesRisk_le_factorContUpperBound`,
   `Papers.arxiv_2504_19953.factorContUpperBound_le_unconstrainedContUpperBound`), the three
   interleaved cross-links across distinct couplings in Eq. (2.2) do not
   hold in general because re-coupling changes $F_{S \mid Y}$.
   - *Counterexamples* (`SharpnessExamples.lean`):
     `Papers.arxiv_2504_19953.exists_factor_unconstrainedContLowerBound_gt_condAntimonotone`
     ($\mathrm{MES}_{3/4}(X_{2\mid Y}^c, S_Y^a) = 1/2 < 2 \le m_2^{\mathrm{cont}}(3/4)$),
     `Papers.arxiv_2504_19953.exists_factor_condAntimonotone_gt_factorContLowerBound`
     ($m_2^{f,\mathrm{cont}}(1/2) \le 11/24 < 1/2 = \mathrm{MES}_{1/2}(X_{2\mid Y}^c, S_Y^a)$),
     and `Papers.arxiv_2504_19953.exists_factor_factorContUpperBound_gt_condComonotone`
     ($\mathrm{MES}_{1/2}(X_{2\mid Y}^c, S_Y^c) = 1/2 < 7/12 \le M_2^{f,\mathrm{cont}}(1/2)$).

3. **Corollary 2.1 (`MES_under_dependence_uncertainty_v4.tex:239`, `arXiv:2504.19953v2`) — Necessity of countermonotonicity**:
   Countermonotonicity of $(X_j, S)$ is sufficient for attaining the lower bound
   (`Papers.arxiv_2504_19953.mesRisk_eq_antimonotone_of_isCountermonotone`,
   `Papers.arxiv_2504_19953.unconstrainedContLowerBound_eq_mesRisk_of_isCountermonotone`,
   `Papers.arxiv_2504_19953.mesRisk_eq_condAntimonotone_of_ae_isCountermonotone`), but not
   necessary, as rearranging $X_j$ strictly inside $\{S \le \mathrm{VaR}_p(S)\}$ and
   $\{S > \mathrm{VaR}_p(S)\}$ preserves $\mathrm{MES}_p(X_j, S) = \mathrm{LES}_{1-p}(X_j)$ while
   breaking global countermonotonicity.
   - *Counterexample*: `Papers.arxiv_2504_19953.exists_mesRisk_eq_lesRisk_not_isCountermonotone`
     (`SharpnessAndErrata.lean`).

4. **Example 2.1 (`MES_under_dependence_uncertainty_v4.tex:250`, `arXiv:2504.19953v2`) — Discrete uniform minimum value**:
   For $X_1 \sim \mathrm{Unif}\{-2, -1, 0, 1, 2\}$ and $X_2 \sim \mathrm{Unif}\{-1, 1, 3, 5, 7\}$
   at $p = 3/5$, one indeed has $\mathrm{MES}_{3/5}(X_2^c, S^a) = 0$ and
   $M_2^{\mathrm{cont}}(3/5) = 6$, but the sharp minimum is $m_2^{\mathrm{cont}}(3/5) = 5 < 6$,
   attained by $X_1' = (0, 1, -2, 2, -1)$, $X_2' = (-1, 1, 5, 3, 7)$.
   - *Counterexample & exact evaluation*: `Papers.arxiv_2504_19953.example21_discrete_bounds`
     (`SharpnessExamples.lean`).

5. **Example 2.2 (`MES_under_dependence_uncertainty_v4.tex:254`, `arXiv:2504.19953v2`) — Dominant normal standard deviation**:
   First, the Gaussian left expected shortfall places $\mu_j$ outside the fraction:
   $\mathrm{LES}_{1-p}(X_j) = \mu_j - \frac{\sigma_j \phi(\Phi^{-1}(1-p))}{1-p}$
   (`ProbabilityTheory.leftExpectedShortfall_gaussianReal`). Second, while the displayed coupling
   makes $S$ comonotonic with $X_j$ and attains $M_j^{\mathrm{cont}}(p) = \mathrm{ES}_p(X_j)$
   (`Papers.arxiv_2504_19953.example22_dominant_std_antimonotone_coupling`), independent
   Gaussian risks yield a strictly smaller value, so $m_j^{\mathrm{cont}}(p) < M_j^{\mathrm{cont}}(p)$.
   - *Counterexample*: `Papers.arxiv_2504_19953.exists_normal_dominant_std_mesRisk_lt_esRisk`
     (`Examples.lean`).

6. **Proposition 2.3 (`MES_under_dependence_uncertainty_v4.tex:271`, `arXiv:2504.19953v2`) — Degenerate sum for $d = 2$**:
   When $d = 2$ and $(F_1, F_2)$ is jointly mixable with center $c$, the construction gives a
   constant sum $S = c$ a.s., so $F_S(\mathrm{VaR}_p(S)) = 1 \ne p$ and
   $\mathbb{P}(S > \mathrm{VaR}_p(S)) = 0$.
   - *Counterexample*: `Papers.arxiv_2504_19953.exists_jointlyMixable_fin2_degenerate_aggRisk`
     (`SharpnessAndErrata.lean`; together with the `d = 2` and `d = 1` sharpness witnesses
     `Papers.arxiv_2504_19953.exists_symmetric_fin2_degenerate_aggRisk` and
     `Papers.arxiv_2504_19953.exists_symmetric_fin1_comonotone_aggRisk` for Proposition 2.2).
   - *Sharp repair*: Requiring a remaining coordinate $k \notin \{i_0, j\}$ with continuous CDF
     (together with `Continuous (cdf (F j))` in
     `Papers.arxiv_2504_19953.mesRisk_jointlyMixable_eq_lesRisk` and
     `Papers.arxiv_2504_19953.unconstrainedContLowerBound_jointlyMixable_eq_lesRisk`)
     restores non-degeneracy and attainment in
     `Papers.arxiv_2504_19953.aggRisk_jointlyMixable_ae`,
     `Papers.arxiv_2504_19953.isCountermonotone_jointlyMixable`,
     `Papers.arxiv_2504_19953.mesRisk_jointlyMixable_eq_lesRisk`, and
     `Papers.arxiv_2504_19953.unconstrainedContLowerBound_jointlyMixable_eq_lesRisk`.

7. **Example 2.4 (`MES_under_dependence_uncertainty_v4.tex:279`, `arXiv:2504.19953v2`) — Constrained lower bounds $m_j^f(p)$**:
   The fixed conditionally antimonotonic couplings yield $\mathrm{MES}_p(X_j, S) =
   \frac{1 + p}{2} + \frac{1}{2} > \mathrm{MES}_p(X_{j \mid Y}^c, S_Y^a)$ in Part (1) and
   $\mathrm{MES}_p(X_2, S) = 0$ in Part (2)
   (`Papers.arxiv_2504_19953.example24_part1_antimonotone_mesRisk`,
   `Papers.arxiv_2504_19953.example24_part1_condAntimonotone_lt`,
   `Papers.arxiv_2504_19953.example24_part2_gaussian_mesRisk`), but neither attains the infimum
   over all factor-preserving couplings in `factorContMesSet`.
   - *Counterexamples* (`Example24Counterexamples.lean`):
     `Papers.arxiv_2504_19953.example24_part1_factorContLowerBound_lt`
     ($m_j^{f,\mathrm{cont}}(71/72) \le 11/9 < (1 + 71/72)/2 + 1/2$) and
     `Papers.arxiv_2504_19953.example24_part2_factorContLowerBound_neg`
     ($m_2^{f,\mathrm{cont}}(1/2) < 0$).

8. **Propositions 3.1–3.3 (`MES_under_dependence_uncertainty_v4.tex:317,408,438`, `arXiv:2504.19953v2`) — Non-deterministic factor $Y$**:
   Replacing the conditional aggregate quantile $F_{S \mid Y}^{-1}(U)$ by the comonotonic sum
   (e.g., $Y \sum_i b_i + \sum_i \sigma_i G_i^{-1}(U)$) changes the conditioning law when $Y$ is
   non-deterministic and can fail to upper-bound $\mathrm{MES}_p(X_j, S)$.
   - *Counterexample*: `Papers.arxiv_2504_19953.exists_abrm_nondeterministic_comonotone_sum_counterexample`
     (`FactorModels.lean`, giving $\mathrm{MES}_{1/2}(X_0, S) = 0 > -4$).
   - *Sharp repair*: Two-sided bounds using `condComonotoneAgg` hold for all factor laws in
     `Papers.arxiv_2504_19953.abrm_mes_bounds`, `Papers.arxiv_2504_19953.mbrm_mes_bounds`,
     `Papers.arxiv_2504_19953.mbbrm_mes_bounds`, and
     `Papers.arxiv_2504_19953.famaFrench_mes_bounds`; the comonotonic-sum upper bound holds for
     deterministic $Y$ and $F_S(\mathrm{VaR}_p(S)) = p$ in
     `Papers.arxiv_2504_19953.abrm_mes_upper_of_deterministic`,
     `Papers.arxiv_2504_19953.mbrm_mes_upper_of_deterministic`,
     `Papers.arxiv_2504_19953.mbbrm_mes_upper_of_deterministic`, and
     `Papers.arxiv_2504_19953.famaFrench_mes_upper_of_deterministic`.

9. **Example 3.1 (`MES_under_dependence_uncertainty_v4.tex:327`, Table 1, `arXiv:2504.19953v2`) — Unconstrained and factor-constrained normal $\mathrm{ABRM}$ bounds**:
   Within the bivariate normal family $(X_1, X_2) \sim N_2(0, \Sigma(\rho))$, the infimum of
   $\mathrm{MES}_p(X_1, S)$ as $\rho \to -1^+$ is indeed $0$
   (`Papers.arxiv_2504_19953.bivariateNormal_std_mesRisk_sInf_eq_zero`), and the fixed
   $Y$-independent conditional couplings $Z_2 = \pm Z_1$ satisfy the displayed formulas,
   $p$-invariance, and Figure 2 monotonicity with unique minimum at $b_2 = -b_1$
   (`Papers.arxiv_2504_19953.twoNormalAbrm_abrmRisk_comonotone`,
   `Papers.arxiv_2504_19953.twoNormalAbrm_abrmRisk_antimonotone`,
   `Papers.arxiv_2504_19953.twoNormalAbrm_depUncertaintySpread_eq_abrm`,
   `Papers.arxiv_2504_19953.twoNormalAbrm_factorContUpperBound_diag`,
   `Papers.arxiv_2504_19953.twoNormalAbrm_coeffs_order_and_spread`,
   `Papers.arxiv_2504_19953.twoNormalAbrm_spread_monotone_and_min`). Over all couplings,
   however: (i) unrestricted $N(0, 1)$ couplings achieve strictly negative $\mathrm{MES}_p$;
   (ii) when $b_2 = -b_1$, $Z_2 = -Z_1$ collapses $S \equiv 0$ ($F_S(\mathrm{VaR}_p(S)) = 1 \ne p$);
   and (iii) $Y$-dependent couplings of $(Z_1, Z_2)$ beat both $M_j^f(p)$ and $m_j^f(p)$.
   - *Counterexamples*: `Papers.arxiv_2504_19953.unconstrainedContLowerBound_gaussianReal_std_neg`
     (`LomaxExamples.lean`), `Papers.arxiv_2504_19953.example31_antimonotone_cancel_degenerate`,
     `Papers.arxiv_2504_19953.example31_factorContUpperBound_gt_paper`, and
     `Papers.arxiv_2504_19953.example31_factorContLowerBound_neg` (`GaussianAbrmExamples.lean`).

10. **Example 3.2 (`MES_under_dependence_uncertainty_v4.tex:419`, `arXiv:2504.19953v2`) — Lomax $\mathrm{MBRM}$ antimonotonicity and lower bounds**:
    The closed-form Lomax marginal law, quantile, $\mathrm{ES}_p$, $\mathrm{LES}_{1-p}$, lower
    bound $\mathrm{LES}_{1-p}(X_j) \le m_j^{\mathrm{cont}}(p)$, and upper-bound coincidence
    $M_j^{f,\mathrm{cont}}(p) = M_j^{\mathrm{cont}}(p) = \mathrm{ES}_p(X_j)$ hold for all
    $\alpha > 1$, $\sigma_i > 0$, $p \in (0, 1)$ (`Papers.arxiv_2504_19953.mbrm_lomaxMeasure_law`,
    `Papers.arxiv_2504_19953.esRisk_lomaxMeasure`,
    `Papers.arxiv_2504_19953.lesRisk_lomaxMeasure`,
    `Papers.arxiv_2504_19953.unconstrainedContUpperBound_lomaxMeasure`,
    `Papers.arxiv_2504_19953.lomax_mbrm_comonotone_mesRisk`). However, both the antimonotonicity
    claims and the equality claims $m_j(p) = m_j^f(p) = \mathrm{LES}_{1-p}(X_j)$ fail under the
    stated single-point derivative conditions because both quantile sums diverge to $+\infty$ at
    $u \to 0^+$ and $u \to 1^-$ and nonnegativity forces $m_0^{\mathrm{cont}}(p)$ strictly above
    $\mathrm{LES}_{1-p}(X_0)$.
    - *Counterexamples* (`LomaxExamples.lean`):
      `Papers.arxiv_2504_19953.not_isCountermonotone_lomax_unconstrained_antimonotone`,
      `Papers.arxiv_2504_19953.not_isCountermonotone_lomax_mbrm_antimonotone`,
      `Papers.arxiv_2504_19953.example32_counterexample_params_satisfy_conditions`, and
      `Papers.arxiv_2504_19953.lesRisk_lt_unconstrainedContLowerBound_lomax_counterexample`.

11. **Example 3.3 (`MES_under_dependence_uncertainty_v4.tex:448`, Figure 3, `arXiv:2504.19953v2`) — Exponential $\mathrm{MBBRM}$ lower bounds and Figure 3 labels**:
    The exact upper-bound coincidence $M_j^{\mathrm{cont}}(p) = M_j^{f,\mathrm{cont}}(p) =
    (1 - \ln(1 - p)) / (r_0 + r)$ and the fixed antimonotone evaluations hold
    (`Papers.arxiv_2504_19953.mbbrm_exp_upperBounds`,
    `Papers.arxiv_2504_19953.example33_paper_unconstrained_antimonotone_eq`,
    `Papers.arxiv_2504_19953.example33_paper_condAntimonotone_eq`), but piecewise measure-preserving
    rearrangements strictly beat both the unconstrained and factor-constrained antimonotone
    lower-bound formulas. Additionally, line 455 describes Figure 3 as $\lambda_0 = 1$,
    $\lambda \in (0.1, 2.1)$, whereas the caption (line 459) and `min_bounds_of_mes.tex` swap
    these to $\lambda = 1$, $\lambda_0 \in (0.1, 2.1)$, and the Monte Carlo plot of $\delta_{0.95}$
    in `min_bounds_of_mes.tex` contains slightly negative entries despite $\delta_{j,p} \ge 0$
    (`Papers.arxiv_2504_19953.depUncertaintySpread_nonneg`).
    - *Counterexamples*: `Papers.arxiv_2504_19953.example33_unconstrainedContLowerBound_lt_paper`
      (`ExponentialMbbrmUnconstrainedErratum.lean`) and
      `Papers.arxiv_2504_19953.example33_factorContLowerBound_lt_paper`
      (`ExponentialMbbrmFactorErratum.lean`).

12. **Theorem 4.2 (`MES_under_dependence_uncertainty_v4.tex:498`, `arXiv:2504.19953v2`) — Common linear parameters and constant-sum couplings**:
    Assuming common constants $\alpha, \beta$ across all coordinates in
    $\mathbb{E}[X_i \mid S] = \alpha + \beta S$ forces $\alpha = 0$ and $\beta = 1 / d$ whenever
    $S$ is not a.s. constant (`Papers.arxiv_2504_19953.linear_condExp_params_of_nonconst`,
    `Papers.arxiv_2504_19953.linear_condExp_params_of_cdf_eq`), forcing equal marginal means
    $\mu_i$; furthermore, a constant-sum jointly mixable coupling $S = K$ has
    $F_S(\mathrm{VaR}_p(S)) = 1 \ne p$ and $\mathbb{P}(S > \mathrm{VaR}_p(S)) = 0$, so attaining
    the infimum $\mu_j$ over non-degenerate couplings requires a smoothing sequence.
    - *Counterexamples* (`Examples.lean`):
      `Papers.arxiv_2504_19953.exists_heterogeneous_no_common_linear_condExp` and
      `Papers.arxiv_2504_19953.uniformMixingCopula_degenerate_mesRisk`.
    - *Sharp repair*: `Papers.arxiv_2504_19953.linear_condExp_mesRisk_lower`,
      `Papers.arxiv_2504_19953.linear_condExp_mesRisk_upper_of_cdf_eq`,
      `Papers.arxiv_2504_19953.mu_le_linearCondLowerBound`,
      `Papers.arxiv_2504_19953.linearCondUpperBound_le`,
      `Papers.arxiv_2504_19953.linearCondUpperBound_eq_of_continuous` (assuming identical
      continuous marginals `fun _ ↦ F`)
      (`LinearConditionalExpectation.lean`), and the exact Example 4.1 infimum and wired spread
      `Papers.arxiv_2504_19953.linearCondLowerBound_uniform_three` and
      `Papers.arxiv_2504_19953.depUncertaintySpread_uniform_three_wired`
      (`UniformLinearCondExample.lean`).

## Reused Mathematical Libraries

- `Mathlib.Probability.Distributions.Exponential` (`expMeasure`), `Mathlib.Probability.Distributions.Gamma` (`gammaMeasure`), `Mathlib.Probability.Distributions.Pareto` (`paretoMeasure`), `Mathlib.Probability.ConditionalExpectation`
- `TauCeti.Probability.Quantile`, `TauCeti.Probability.Distributions.Gaussian`, `TauCeti.Probability.Distributions.LogNormal.Basic`, `TauCeti.Probability.Distributions.Affine`, `TauCeti.Probability.Distributions.Exponential.Basic`, `TauCeti.Probability.Distributions.Gamma.Basic`, `TauCeti.Probability.Distributions.Pareto.Basic`, `TauCeti.Probability.StochasticOrder`
- `PaperLib.Probability.Decision.RiskMeasure`, `PaperLib.Probability.Decision.TailAllocation`, `PaperLib.Probability.Decision.WeightedPricing`, `PaperLib.Probability.Copula.Wasserstein`, `PaperLib.Probability.ConvexOrder.CompleteMixability`
