# Formalization of *A Physical Model Approach to Order Lot Sizing* (`arXiv:2502.06856v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical model, derivations, scaling
laws, discrete integer-partition optimality theorems, and numerical case study from:

> Tania Daiana Tobares, Margarita Miguelina Mieras, Fabricio Orlando Sanchez Varretti,
> José Luis Iguain, and Antonio José Ramirez-Pastor,
> *A physical model approach to order lot sizing*, `arXiv:2502.06856v1` (2025).

All declarations are placed inside `namespace Papers.arxiv_2502_06856` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following three minor statement discrepancies appear in the compiled LaTeX source
(`template.tex`, `arXiv:2502.06856v1`) and are documented with
compiling Lean counterexamples:

1. **Company baseline order count and horizon sum (`Section 3.2`, `template.tex:341` and `Table 1`, `template.tex:385`)**:
   - **Compiled source**: For planning horizon `M = 25` days (`C_O = 477.22`, `C_H = 9.48648`), the
     company schedule is stated as `N = 13` orders with `n_1 = 2`, `n_2 = 3`, and
     `n_3 = n_4 = \dots = n_{13} = 2`, and total cost `5859.49`.
   - **Note**: Summing those 13 lot durations yields `2 + 3 + 11 \times 2 = 27 \neq 25`,
     violating the horizon constraint `\sum_{i=1}^N n_i = M` (Eq. (1), `template.tex:122`).
     With `N = 12` orders (`n_1 = 2`, `n_2 = 3`, `n_3 = \dots = n_{12} = 2`), the lot durations sum
     to `2 + 3 + 10 \times 2 = 25` and yield total cost
     `12 \times 477.22 + \frac{9.48648}{2} \times (2 \cdot 1 + 3 \cdot 2 + 10 \cdot 2 \cdot 1) = 5859.45072`.
   - **Lean verification**: `Papers.arxiv_2502_06856.errata_company_schedule_sum_mismatch`,
     `Papers.arxiv_2502_06856.pulpCompanyComp12`, and
     `Papers.arxiv_2502_06856.totalCost_pulpCompanyComp12` (`Papers/arxiv_2502_06856/CaseStudy.lean`).

2. **Nearest-integer rounding of `N_{\tt op}` vs. discrete integer optimum (`Section 3.2`, `template.tex:350-361`)**:
   - **Compiled source**: For `M = 25`, `C_O = 477.22`, `C_H = 9.48648` (`\gamma \approx 100.6106`),
     rounding the continuous minimizer `N_{\tt op} = M / \sqrt{\gamma} \approx 2.4924` to the nearest
     integer gives `N = 2` with balanced schedule `[12, 13]` and total cost `2320.49312` (`2320.49`
     in `Table 1`).
   - **Note**: Because `C_{T,0}(N, M)` is asymmetric around `N_{\tt op}`, nearest-integer
     rounding does not always minimize discrete cost over `N \in \{1, \dots, M\}`: for `M = 25`,
     `N = 3` with balanced schedule `[8, 8, 9]` achieves strictly lower discrete cost
     `2304.41616 < 2320.49312`.
   - **Lean verification**: `Papers.arxiv_2502_06856.errata_pulp_three_orders_beats_two_orders`
     (`Papers/arxiv_2502_06856/CaseStudy.lean`).

3. **Exponent typo in Conclusions (`Section 4`, `template.tex:419`)**:
   - **Compiled source**: Line 419 writes `N_{\tt op} = \gamma^{-1} M` for `\gamma > 1`.
   - **Note**: The analytical result derived in Eq. (10) (`template.tex:193`) and used throughout
     Section 3 (`template.tex:238, 299, 348`) is
     `N_{\tt op} = \gamma^{-1/2} M = M / \sqrt{\gamma}`; at `\gamma = 4, M = 12`, `\gamma^{-1} M = 3`
     whereas `N_{\tt op} = 6`.
   - **Lean verification**: `Papers.arxiv_2502_06856.errata_conclusion_inv_gamma_counterexample`
     (`Papers/arxiv_2502_06856/ScalingOptimization.lean`).

## Source & Attribution

- **Title**: *A physical model approach to order lot sizing*
- **Author(s)**: Tania Daiana Tobares, Margarita Miguelina Mieras, Fabricio Orlando Sanchez Varretti, José Luis Iguain, Antonio José Ramirez-Pastor
- **Copyright**: Copyright © 2025 Tania Daiana Tobares, Margarita Miguelina Mieras, Fabricio Orlando Sanchez Varretti, José Luis Iguain, Antonio José Ramirez-Pastor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06856 (`arXiv:2502.06856v1`); arXiv physics.app-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

The formalization covers all analytical results and numerical evaluations in the compiled source
(`template.tex`, `arXiv:2502.06856v1`) on canonical `Mathlib` carriers
(`Mathlib.Combinatorics.Enumerative.Composition`):

- **Model formulation & elastic spring equivalence** (`Section 2`, Eqs. `(1)`–`(9)`): discrete
  cost functional `totalCost` on `Composition M`, bridge between composition-based (`setupCostComp`,
  `holdingCostComp`) and run-schedule (`setupCostRun`, `holdingCostRun`) formulations, exact
  triangular and quadratic expansions, equivalence up to an additive
  constant with the potential energy `springChainPotential` of `N` zero-rest-length Hookean springs
  of stiffness `C_H` (`hookeanPotential`), coordinate stationarity (`\partial C_T / \partial n_i = 0`),
  zero-net-force mechanical equilibrium (`hookeanForce`), and the strict quadratic lower
  bound `C_T(N, {n_i}) ≥ C_{T,0}(N, M)` attained uniquely at uniform lot duration `n_i = M / N`.
- **Piecewise continuous optimality, superscaling & integer partitions** (`Section 2` &
  `Section 3.1`, Eqs. `(10)`–`(15)`): global minimization of `C_{T,0}(N, M)` over `N ∈ (0, M]`
  governed by `\gamma = 2 C_O / C_H` (`N_{\tt op} = M` for `\gamma ≤ 1` and
  `N_{\tt op} = M / \sqrt{\gamma}` for `\gamma > 1`), optimal cost ratio `f(\gamma)`, rescaling by
  `C_O` and `M C_O` onto the single universal curve `\widetilde{C}_{T,0}(\theta)`, and exact
  discrete optimality of balanced compositions (`N - R` lots of size `\lfloor M/N \rfloor` and `R`
  lots of size `\lfloor M/N \rfloor + 1`) among all integer compositions of `M` into `N` parts.
- **EOQ relation, accumulated cost & pulp-plant case study** (`Section 3.2`, Eq. `(19)` &
  `Table 1`): algebraic identity `\mathrm{EOQ} / \alpha = \sqrt{\gamma}`, monotonicity and
  terminal total-cost identity for daily accumulated cost `C_A(d)`, and exact rational/real
  verification of the concentrated pulp processing plant parameters (`M = 25`, `C_O = 477.22`,
  `C_H = 9.48648`, `\alpha = 174`, `c_h = 0.05452`).

Empirical runtime comparisons mentioned qualitatively at the end of `Section 3.2` are
implementation benchmarks rather than mathematical claims and are outside scope. Three minor
statement discrepancies in `Section 3.2` and `Section 4` are documented with compiling Lean
counterexamples in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2502_06856.lean` — root module exporting all four submodules.
- `Papers/arxiv_2502_06856/Defs.lean` — discrete and relaxed cost functionals, spring-chain
  potential and net force, piecewise optima `N_{\tt op}` and `f(\gamma)`, intensive scaling
  variables, balanced integer compositions, accumulated cost, and EOQ definitions.
- `Papers/arxiv_2502_06856/SpringAnalogy.lean` — coordinate partial derivatives, force-balance
  equilibrium, and exact fixed-`N` quadratic minimization at `n_i = M / N`.
- `Papers/arxiv_2502_06856/ScalingOptimization.lean` — continuous global minimization over `N`,
  superscaling data collapse `\widetilde{C}_{T,0}(\theta)`, exact integer-partition optimality of
  `balancedComp`, and the Section 4 exponent discrepancy witness.
- `Papers/arxiv_2502_06856/CaseStudy.lean` — EOQ-to-`\gamma` identity, accumulated daily cost
  properties, pulp-plant numerical results, and Section 3.2 discrepancy witnesses.
