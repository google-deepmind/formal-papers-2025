# Probability of a Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach (`arXiv:2505.06028v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Probability of a Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach*
- **Author(s)**: Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu, Vlady Ravelomanana
- **Copyright**: Copyright © 2025 Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu, Vlady Ravelomanana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.06028 (`arXiv:2505.06028v1`); arXiv cs.GT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu, and Vlady Ravelomanana, *"Probability of a Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach"* (`arXiv:2505.06028v1`, `arxiv.tex`), built on top of `Mathlib`, `TauCeti`, and the reusable multivariate analytic combinatorics modules in `PaperLib/Combinatorics/Analytic/Multivariate/`.

Every compiled definition, lemma, proposition, theorem, and corollary in `arxiv.tex` (with five localized algebraic/typographical discrepancies identified, counterexample-disproved, and repaired with full downstream proofs — see `## Formalization Notes` below) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with non-vacuity witnesses (`nonvacuous_generic_culture_and_boundary_saddle`, etc.) confirming that all standing hypotheses are inhabited.

## Formalization Notes

Five localized algebraic/typographical discrepancies in `arXiv:2505.06028v1` were identified during formalization; in each case the paper's downstream proofs remain valid with the corrected expression, and we formalize both an explicit standard-Lean-axioms counterexample to the literal display and a sharp repaired theorem with all downstream consequences:

1. **Unnormalized phase $\phi(\bm{0}) \neq 0$ in Theorem 11 (Multivariate Laplace Theorem, `arxiv.tex:1670-1695`, `arXiv:2505.06028v1`)**:
   - The statement assumes a compact neighborhood $C \subset \mathbb{R}^d$ of $\bm{0}$ on which $\mathrm{Re}(\phi(\bm{x})) > 0$ for $\bm{x} \in C \setminus \{\bm{0}\}$, without assuming $\phi(\bm{0}) = 0$ or dividing by $e^{-n\phi(\bm{0})}$ (subsequently noted at `arxiv.tex:1701-1709`), and concludes $\int_C A(\bm{x}) e^{-n \phi(\bm{x})}\,d\bm{x} \sim A(\bm{0}) \sqrt{(2\pi)^d / (n^d \det(\mathcal{H}_{\phi}(\bm{0})))}$.
   - For $d = 1$, $C = [-1, 1]$, $A(x) = 1$, and $\phi(x) = i + \frac{1}{2} x^2$ (where $\mathrm{Re}(\phi(0)) = 0$, $\mathrm{Re}(\phi(x)) > 0$ for $x \neq 0$, and $\phi(0) = i \neq 0$), the integral oscillates as $e^{-in} \sqrt{2\pi / n}$ and fails to converge to $\sqrt{2\pi / n}$.
   - Counterexample disproof: `Papers.arxiv_2505_06028.not_isEquivalent_laplace_of_phi_zero_ne_zero` ([`LaplaceRankPeriodicity.lean`](Papers/arxiv_2505_06028/LaplaceRankPeriodicity.lean)); repaired normalized theorems: `Papers.arxiv_2505_06028.isEquivalent_laplace_of_analyticAt`, `Papers.arxiv_2505_06028.isEquivalent_laplace_of_re_posDef` ([`LaplaceRankPeriodicity.lean`](Papers/arxiv_2505_06028/LaplaceRankPeriodicity.lean)) and `PaperLib/Combinatorics/Analytic/Multivariate/{LaplaceMethod,AnalyticLaplace,HolomorphicLaplace}.lean`.

2. **Leading coefficient $a_0$ display in Theorem 15 (`arxiv.tex:3168-3171`, `arXiv:2505.06028v1`)**:
   - The display omits the subcritical rational prefactor $A(\bm{\zeta}) / \prod_{j \in \mathcal{S}}(1 - \zeta_j)$ and omits the factor $1/2$ in the Gaussian exponent $e^{-\bm{u}^{\mathsf{T}} M \bm{u} / 2}$ (consistent with the proof at `arxiv.tex:3305-3320` and Section 8 at `arxiv.tex:1525-1530`). Even for $A = 1$, $\mathcal{S} = \emptyset$, and $3$-candidate Impartial Culture ($m = 3$, $\bm{\tau} = \bm{0}$, $|\mathcal{C}| = 2$), the true value is $a_0 = \frac{1}{4} + \frac{1}{2\pi}\arcsin(1/3) > 0$ whereas the unscaled integral evaluates to $\frac{1}{2} a_0 \neq a_0$ (scaling $\bm{u} = \bm{v}/\sqrt{2}$ introduces Jacobian $2^{-|\mathcal{C}|/2} = 1/2$).
   - Counterexample disproof: `Papers.arxiv_2505_06028.asymptCoeff_zero_prose_formula_ne` ([`AsymptoticCoeffOne.lean`](Papers/arxiv_2505_06028/AsymptoticCoeffOne.lean)); repaired theorem: `Papers.arxiv_2505_06028.asymptCoeff_zero` ([`AsymptoticCoeff.lean`](Papers/arxiv_2505_06028/AsymptoticCoeff.lean)).

3. **Coordinatewise $\zeta_j$ factor on $\nabla_A(\bm{\zeta})$ in Lemma 8 (`arxiv.tex:3502, 3520`, `arXiv:2505.06028v1`)**:
   - The Taylor expansion of $A(\bm{\zeta} e^{i \bm{t} y})$ omits the chain-rule factor $\zeta_j$ on $\partial_j A(\bm{\zeta})$, yielding $\nabla_A(\bm{\zeta})/A(\bm{\zeta})$ instead of $\mathrm{diag}(\bm{\zeta})\nabla_A(\bm{\zeta})/A(\bm{\zeta})$. Both agree when $\mathcal{S} = \emptyset$ (critical coordinates have $\zeta_j = 1$) or $A \equiv 1$ (Section 8), but differ strictly whenever $\mathcal{S} \neq \emptyset$ and $\partial_j A(\bm{\zeta}) \neq 0$ with $H^{-1}_{j,\mathcal{C}} \neq 0$ (e.g. $m = 3$ Impartial Culture, $A(\bm{z}) = 1 + z_0$, $\bm{\tau} = (-1, 0)$).
   - Counterexample disproof: `Papers.arxiv_2505_06028.asymptCoeff_one_prose_grad_formula_ne` ([`AsymptoticCoeffOne.lean`](Papers/arxiv_2505_06028/AsymptoticCoeffOne.lean)); repaired theorems: `Papers.arxiv_2505_06028.asymptTaylorPoly_one` ([`AsymptoticTaylorOne.lean`](Papers/arxiv_2505_06028/AsymptoticTaylorOne.lean)) and `Papers.arxiv_2505_06028.asymptCoeff_one` ([`AsymptoticCoeffOne.lean`](Papers/arxiv_2505_06028/AsymptoticCoeffOne.lean)).

4. **Omitted $-\bm{\lambda}$ shift in the concluding sentence of Lemma 9 (`arxiv.tex:4422-4423, 4467-4472`, `arXiv:2505.06028v1`)**:
   - After showing coercivity of $\bm{t} \mapsto K(\bm{t}) - \bm{\lambda}^{\mathsf{T}} \bm{t}$ for $\bm{\lambda} \in (0, 1)^d$, the concluding sentence states that there exists a unique $\bm{\tau} \in \mathbb{R}^d$ where $\nabla K(\bm{\tau}) = \bm{0}$, rather than $\nabla K(\bm{\tau}) = \bm{\lambda}$. For every generic culture with $m \ge 2$, $\partial_j K(\bm{\tau}) \in (0, 1)$ everywhere, so $\nabla K(\bm{\tau}) = \bm{0}$ has no solution.
   - Counterexample disproofs: `Papers.arxiv_2505_06028.cumulantGrad_eq_zero_prose_claim_false` ([`AsymptoticCoeffOne.lean`](Papers/arxiv_2505_06028/AsymptoticCoeffOne.lean)) and `Papers.arxiv_2505_06028.Culture.cumulantGrad_ne_zero` ([`SaddlePointExistence.lean`](Papers/arxiv_2505_06028/SaddlePointExistence.lean)); repaired theorems: `Papers.arxiv_2505_06028.existsUnique_cumulantGrad_eq_of_subsetSupportedPos` and `Papers.arxiv_2505_06028.Culture.existsUnique_isLogSaddlePoint` ([`SaddlePointExistence.lean`](Papers/arxiv_2505_06028/SaddlePointExistence.lean)).

5. **Mallows $\mathcal{M}_{4\text{ last}}$ partition evaluation $P(\bm{\zeta})$ (`arxiv.tex:1276`, Section 6.2, `arXiv:2505.06028v1`)**:
   - In the remark following Theorem 7 (`arxiv.tex:1276`), $P(\bm{\zeta})$ at $\bm{\tau} = (-2\rho, -\rho, 0)$ is written as $8 \gamma e^{-3\rho}(1 + e^{-\rho})(1/2 + e^{-\rho})^2 = 2 \gamma e^{-3\rho}(1 + e^{-\rho})(1 + 4 e^{-\rho} + 4 e^{-2\rho})$, whereas summing over $S_4$ gives $2 \gamma e^{-3\rho}(1 + e^{-\rho})(1 + 4 e^{-\rho} + e^{-2\rho})$ (differing by $6 \gamma e^{-5\rho}(1 + e^{-\rho}) > 0$ for every $\rho \in \mathbb{R}$).
   - Counterexample disproofs: `Papers.arxiv_2505_06028.mallowsLastCulture_four_prose_formula_ne`, `Papers.arxiv_2505_06028.mallowsLastCulture_four_prose_formula_ne_at_log_two`, and `Papers.arxiv_2505_06028.mallowsLastCulture_four_prose_formula_ne_at_zero` ([`MallowsProps.lean`](Papers/arxiv_2505_06028/MallowsProps.lean)); repaired evaluation and Theorem 7: `Papers.arxiv_2505_06028.mallowsLastCulture_four_evalReal_saddle` ([`MallowsProps.lean`](Papers/arxiv_2505_06028/MallowsProps.lean)) and `Papers.arxiv_2505_06028.mallowsLastCulture_four_condorcetWinnerProb_isEquivalent` ([`CultureApplications.lean`](Papers/arxiv_2505_06028/CultureApplications.lean)).

## Module Architecture

- **Umbrella export**: [`Papers/arxiv_2505_06028.lean`](Papers/arxiv_2505_06028/)
- **Foundational combinatorics & saddle-point theory**:
  - [`Defs.lean`](Papers/arxiv_2505_06028/Defs.lean): Rankings (`Equiv.Perm (Fin m)`), General Independent Cultures (`Culture`, `Culture.IsGeneric`), subset probabilities $p_{\mathcal{X}}$, $\bm{\alpha}$-winners, Condorcet winners, mixed-outcome probabilities (complement rule), characteristic polynomial $P(\bm{x})$ (Definition 1), symbolic-method coefficient extraction (Eqs. (2) and (4)), Impartial Culture, and Mallows models $\mathcal{M}_{m\text{ last}}$ / $\mathcal{M}_{m\text{ first}}$.
  - [`SaddlePointGIC.lean`](Papers/arxiv_2505_06028/SaddlePointGIC.lean): Cumulant generating function $K(\bm{t}) = \log P(e^{\bm{t}})$, Hessian decomposition (Definition 2, Eq. (6)), Niemi–Weisberg / Krishnamoorthy–Raghavarao correlation matrix identity $R_m = 4 D \mathcal{H}_K(\bm{\tau}) D$ (Appendix B.2), and transformed characteristic polynomials $P_{\mathcal{Y}}^{\mathcal{X}}$.
  - [`SaddlePointExistence.lean`](Papers/arxiv_2505_06028/SaddlePointExistence.lean): Strict convexity, boundary coercivity (Lemma 9), unique interior saddle points, coordinate inversion (Lemma 2), and finite supercriticality reduction.
  - [`BoundarySaddle.lean`](Papers/arxiv_2505_06028/BoundarySaddle.lean): Extended-hypercube boundary non-attainment `DoesNotTendToInfOnBoundary` on $[-\infty, +\infty]^d$ and global interior optimality.
- **Analytic combinatorics of large powers (Appendix A)**:
  - [`LaplaceRankPeriodicity.lean`](Papers/arxiv_2505_06028/LaplaceRankPeriodicity.lean): Multivariate Laplace method (Theorem 11), Smith normal form kernel bases (Lemma 4), support rank (Lemma 5), strict convexity (Lemma 6), $q$-periodicity and full-rank aperiodicity criterion (Proposition 1), and the multivariate daffodil lemma (Lemma 7, Corollary 1).
  - [`LargePowers.lean`](Papers/arxiv_2505_06028/LargePowers.lean): Multivariate large powers theorem on rational rays (Theorem 12) and $\bm{\kappa}_n = \bm{\lambda} n + \mathcal{O}(n^{\delta})$ ($\delta < 1/2$, Theorem 13).
  - [`SingularityContour.lean`](Papers/arxiv_2505_06028/SingularityContour.lean) & [`SingularityLargePowers.lean`](Papers/arxiv_2505_06028/SingularityLargePowers.lean): Shrinking-polydisc contour analysis with unit-circle singularities (Theorem 14).
  - [`AsymptoticTaylor.lean`](Papers/arxiv_2505_06028/AsymptoticTaylor.lean), [`AsymptoticTaylorOne.lean`](Papers/arxiv_2505_06028/AsymptoticTaylorOne.lean), [`AsymptoticRemainder.lean`](Papers/arxiv_2505_06028/AsymptoticRemainder.lean), [`AsymptoticIntegrandApprox.lean`](Papers/arxiv_2505_06028/AsymptoticIntegrandApprox.lean), [`AsymptoticContourBounds.lean`](Papers/arxiv_2505_06028/AsymptoticContourBounds.lean), [`AsymptoticCoeff.lean`](Papers/arxiv_2505_06028/AsymptoticCoeff.lean), [`AsymptoticExpansion.lean`](Papers/arxiv_2505_06028/AsymptoticExpansion.lean), and [`AsymptoticCoeffOne.lean`](Papers/arxiv_2505_06028/AsymptoticCoeffOne.lean): All-orders $n^{-k/2}$ asymptotic expansion (Theorem 15) and explicit first-order coefficient $a_{1,n}$ (Lemma 8).
- **Main GIC theorems, particular cultures, and Section 8 error term**:
  - [`GICAsymptotics.lean`](Papers/arxiv_2505_06028/GICAsymptotics.lean): Theorems 1, 3, 6, and 8, plus weak Condorcet variants.
  - [`ImpartialProps.lean`](Papers/arxiv_2505_06028/ImpartialProps.lean) & [`MallowsProps.lean`](Papers/arxiv_2505_06028/MallowsProps.lean): Combinatorial cumulants, saddle points (Lemmas 1 and 3), Hessian determinants, and base dominance for Impartial Culture and Mallows models.
  - [`CultureApplications.lean`](Papers/arxiv_2505_06028/CultureApplications.lean): Theorems 2, 4 (with Eq. (7)), 5, 7, and 9.
  - [`ImpartialErrorTerm.lean`](Papers/arxiv_2505_06028/ImpartialErrorTerm.lean): Section 8 general GIC asymptotic expansion (`Culture.alphaWinnerProb_asymptExpansion`), Theorem 10, and joint non-vacuity witness `nonvacuous_generic_culture_and_boundary_saddle`.

## Source-to-Lean Correspondence

| Source Item / Location (`arxiv.tex`, `arXiv:2505.06028v1`) | Lean 4 Declaration(s) (`Papers.arxiv_2505_06028.*`) |
| --- | --- |
| Definition 1 (L467–470) | `Culture.charPoly`, `Culture.charSeries` |
| Complement rule (L563) | `Culture.mixedOutcomeProb_eq_sub` |
| Eq. (2), Eq. (4) (L580–596) | `Culture.alphaWinnerProb_eq_sum_coeff_charPoly_pow`, `Culture.alphaWinnerProb_eq_coeff_divProdOneSub` |
| Definition 2, Eq. (6) (L636–657) | `Culture.cumulantGF`, `Culture.cumulantGrad`, `Culture.cumulantHessian`, `Culture.cumulantHessian_eq_at_logSaddlePoint` |
| Theorem 1 (L743–748) | `Culture.alphaWinnerProb_isEquivalent_of_saddlePoint_lt_one`, `Culture.tendsto_alphaWinnerProb_zero_of_saddlePoint_lt_one` |
| Lemma 1 (L922–927, Appendix C.2 L4663–4668) | `mallowsLastCulture_logSaddlePoint`, `mallowsLastCulture_saddlePoint` |
| Theorem 2 (L934–974) | `mallowsLastCulture_three_condorcetWinnerProb_isEquivalent`, `mallowsLastCulture_three_condorcetWinnerProb_isEquivalent_explicit`, `mallowsLastCulture_three_weakCondorcetWinnerProb_isEquivalent`, `mallowsLastCulture_three_tendsto_zero` |
| Theorem 3 (L1088–1096) | `Culture.alphaWinnerProb_tendsto_of_saddlePoint_eq_one`, `Culture.cumulantHessian_eq_of_saddlePoint_eq_one`, `Culture.alphaWinnerProb_tendsto_pairwiseCorrelationMatrix_of_saddlePoint_eq_one` |
| Theorem 4 (L1118–1139) | `impartialCulture_condorcetWinnerProb_tendsto`, `impartialCulture_condorcetWinnerProb_tendsto_explicit` |
| Eq. (7) (Impartial Culture Hessian, L1118–1139) | `impartialCulture_cumulantHessian_zero_eq_equicorrelatedCov`, `impartialCulture_cumulantHessian_zero_inv`, `impartialCulture_cumulantHessian_zero_det` |
| Theorem 5 (May 1971, L1149–1169) | `impartialCulture_condorcetWinnerProb_tendsto_erf`, `impartialCulture_condorcetWinnerProb_tendsto_stdNormalCDF` |
| Theorem 6 (L1193–1207) | `Culture.alphaWinnerProb_isEquivalent_of_saddlePoint_le_one`, `Culture.tendsto_alphaWinnerProb_zero_of_exists_saddlePoint_lt_one` |
| Theorem 7 (L1265–1272) | `mallowsLastCulture_four_condorcetWinnerProb_isEquivalent`, `mallowsLastCulture_four_tendsto_zero`, `mallowsLastCulture_four_prose_formula_ne` |
| Lemma 2 (L1367–1370, Appendix B.3 L4535–4538) | `Culture.transformedLogSaddlePoint_erase_insert_apply`, `Culture.transformedSaddlePoint_erase_insert_apply` |
| Theorem 8 (L1375–1391) | `Culture.mixedOutcomeProb_isEquivalent`, `Culture.mixedOutcomeAsymp`, `Culture.exists_subcritical_signed_sum_alphaWinnerProb_isEquivalent` |
| Lemma 3 (L1425–1429) | `mallowsFirstCulture_logSaddlePoint`, `mallowsFirstCulture_saddlePoint` |
| Theorem 9 (L1433–1445) | `mallowsFirstCulture_three_one_sub_condorcetWinnerProb_isEquivalent`, `mallowsFirstCulture_three_tendsto_one` |
| Section 8 GIC expansion (L1497–1511) | `Culture.alphaWinnerProb_asymptExpansion` |
| Theorem 10 (L1516–1545) | `impartialCulture_errorCoeff_odd`, `impartialCulture_errorCoeff_even`, `impartialCulture_condorcetWinnerProb_asymptExpansion_one` |
| Theorem 11 (Appendix A, Multivariate Laplace, L1670–1695) | `not_isEquivalent_laplace_of_phi_zero_ne_zero`, `isEquivalent_laplace_of_analyticAt` |
| Lemma 4, Lemma 5, Lemma 6, Proposition 1, Lemma 7, Corollary 1 (Appendix A.1, Rank & Periodicity) | `integer_kernel_basis`, `rank_characterization_iff`, `strictConvexOn_cumulantGF_appendix`, `univariate_isQPeriodic_iff`, `multivariate_isQPeriodic_iff_bivariate`, `hasFullRank_and_isAperiodic_of_zero_and_basis_mem_support`, `multivariate_daffodil_bound_and_uniqueness`, `unique_max_on_torus_iff_unique_max_on_torus` |
| Theorem 12, Theorem 13 (Appendix A.2, Large Powers, L2452–2602) | `isEquivalent_multivariate_large_powers`, `isEquivalent_large_powers_limit` |
| Theorem 14 (Appendix A.3, Singularity Large Powers, L2869–2921) | `isEquivalent_large_powers_singularity`, `isEquivalent_large_powers_singularity_of_doesNotTendToInfOnBoundary` |
| Theorem 15 (Appendix A.4, Asymptotic Expansion, L3126–3177) | `asymptExpansion_normalized`, `asymptExpansion_asymptCoeff`, `asymptExpansion_exists`, `asymptExpansion_of_doesNotTendToInfOnBoundary`, `asymptCoeff_zero`, `asymptCoeff_zero_prose_formula_ne`, `asymptCoeff_odd_eq_zero_of_criticalSet_empty` |
| Lemma 8 (Appendix A.4, First-Order Term, L3461–3510) | `asymptTaylorPoly_one`, `asymptCoeff_one`, `asymptCoeff_one_prose_grad_formula_ne` |
| Lemma 9 (Appendix B.1, GIC Conditions, L4403–4424) | `hasFullRank_charSeries`, `isAperiodic_charSeries`, `doesNotTendToInfOnBoundary_of_subsetSupportedPos`, `cumulantGrad_eq_zero_prose_claim_false` |
| Appendix B.2 (Correlation Matrix, L4481–4527) | `Culture.pairwiseCorrelationMatrix_eq_four_smul`, `Culture.gaussianOrthantIntegral_pairwiseCorrelationMatrix_eq` |
