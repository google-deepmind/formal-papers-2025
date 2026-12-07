# The Popkov–Schütz Two-Lane Lattice Gas: Universality for General Jump Rates (`arXiv:2510.12678v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Herbert Spohn, *"The Popkov-Schütz two-lane lattice gas: Universality for general jump rates"* (`arXiv:2510.12678v2`, `PSgeneralLongRiv.tex`).

## Formalization Notes

In `PSgeneralLongRiv.tex` (`arXiv:2510.12678v2`), two intermediate display equations contain typographical sign or factor omissions that are immediately corrected by the author in the very next display equations. Both are documented below and verified with concrete counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2510_12678/ErrataCounterexamples.lean).

### 1. Missing Trailing Factor `\Omega` in Equation `(9)`

- **Source location**: `PSgeneralLongRiv.tex`, Section 2, equation `(9)`.
- **Printed statement**:
  $$j_1(u, v) = a(1 - u - v + \Omega)(u - \Omega) + a(v - \Omega)\Omega + c(1 - u - v + \Omega) + d(u - \Omega)(v - \Omega).$$
- **Discrepancy and repair**: Evaluating the two-rung product expectation `\langle c_{j,j+1}^\eta \rangle` using the single-rung probabilities `(6)` (`p_{00} = 1 - u - v + \Omega`, `p_{01} = v - \Omega`, `p_{10} = u - \Omega`, `p_{11} = \Omega`) and stationarity `a = b` yields `c p_{00} p_{11} = c(1 - u - v + \Omega)\Omega` for the third term, rather than `c(1 - u - v + \Omega)`. The author uses the corrected factor `c(1 - u - v + \Omega)\Omega` immediately in equation `(12)`.
- **Lean formalization**:
  - Corrected current: `Papers.arxiv_2510_12678.currentEta` and `Papers.arxiv_2510_12678.expectedBondCurrentEta_eq_currentEta` in [`Model.lean`](Papers/arxiv_2510_12678/Model.lean).
  - Exact algebraic discrepancy `c(1 - u - v + \Omega)(1 - \Omega)` and counterexample on the stationary cyclic TASEP parameter point `tasepCyclicRates 3` (`q = 3`, `\nu = \log 4`) at half-filling `(u, v) = (1/2, 1/2)`, where printed `(9)` evaluates to `8/9` while the true current evaluates to `1/3`: `Papers.arxiv_2510_12678.printedEq9CurrentEta_sub_currentEta` and `Papers.arxiv_2510_12678.printedEq9CurrentEta_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2510_12678/ErrataCounterexamples.lean).

### 2. Sign discrepancy in the `\epsilon\kappa` Coefficient of Equation `(14)`

- **Source location**: `PSgeneralLongRiv.tex`, Section 3, equation `(14)`.
- **Printed statement**:
  $$(u - \Omega)(v - \Omega) = \frac{1}{4q^2}\big(1 + q - \sqrt{1+q}\big)^2 - \tfrac{1}{4}\sqrt{1+q}(\epsilon^2 + \kappa^2) + \epsilon\kappa\big(1 + q^{-1} + \tfrac{1}{2}\sqrt{1+q} - q^{-1}\sqrt{1+q}\big).$$
- **Discrepancy and repair**: Expanding `u - \Omega` and `v - \Omega` around `(u, v) = (1/2 + \epsilon, 1/2 + \kappa)` via `(13)` gives `\epsilon\kappa` cross-term coefficient `1 + q^{-1} - \tfrac{1}{2}\sqrt{1+q} - q^{-1}\sqrt{1+q}` (with `-\tfrac{1}{2}\sqrt{1+q}` rather than `+\tfrac{1}{2}\sqrt{1+q}`). The author uses the corrected minus sign immediately in equation `(16)`.
- **Lean formalization**:
  - Corrected second-order expansion: `Papers.arxiv_2510_12678.term1Quad` and `Papers.arxiv_2510_12678.term1_taylor2` in [`Expansion.lean`](Papers/arxiv_2510_12678/Expansion.lean).
  - Exact algebraic discrepancy `\sqrt{1+q}\,\epsilon\kappa` and counterexample at `q = 3` (`tasepCyclicRates 3`, stationary at `\nu = \log 4`), `\epsilon = 1`, `\kappa = 1`, where printed `(14)` evaluates to `7/9` while the true quadratic Taylor polynomial evaluates to `-11/9`: `Papers.arxiv_2510_12678.printedEq14Term1Quad_sub_corrected` and `Papers.arxiv_2510_12678.printedEq14Term1Quad_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2510_12678/ErrataCounterexamples.lean).

## Source & Attribution

- **Title**: *The Popkov-Schütz two-lane lattice gas: Universality for general jump rates*
- **Author(s)**: Herbert Spohn
- **Copyright**: Copyright © 2025 Herbert Spohn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.12678 (`arXiv:2510.12678v2`); arXiv cond-mat.stat-mech (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, algebraic identities, second-order asymptotic expansions around half-filling, normal-form reductions to the coupled Burgers equations, parameter classifications, symmetries, and formalization notes counterexamples in Sections 1–4 of `arXiv:2510.12678v2` are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

Specifically:
- **Microscopic model, Gibbs product state, and exact currents (Section 2)**: Formalizes the eight nonnegative nearest-neighbor exchange rates `(2)`–`(3)`, spatial reflection symmetry `(1)` and `(11)`, grand-canonical rung Gibbs distribution `(4)`, stationarity condition `(5)`, single-rung probabilities `(6)`–`(8)` (`q = e^\nu - 1 > -1`), and exact two-rung product current expectations `(9)`–`(12)`.
- **Second-order expansion around half-filling (Section 3)**: Proves rigorous `O((|\epsilon| + |\kappa|)^3)` Taylor expansions `(13)`–`(16)` of `\Omega` and of the steady-state currents around `(u, v) = (1/2, 1/2)`, vanishing of the first-order terms (degenerate flux Jacobian at half-filling), the stationarity coupling relation `(17)`–`(19)`, and the cancellation reducing the second-order current to `(20)`.
- **Universality classes, coupled Burgers normal form, and symmetries (Section 4)**: Proves the `\pi/4` orthogonal rotation and diagonal dilation mapping the quadratic current vector `(j_{\eta,2}, j_{\zeta,2})` onto the coupled Burgers nonlinearities `(21)` and `(22)` with cyclic coupling constant `X(q) = \sqrt{1+q} / (2\sqrt{1+q} - 1)` (`(23)`), proves `X(q) \in (-\infty, 0) \cup (1/2, \infty)` (excluding `[0, 1/2]` and surjecting onto its complement), classifies the four-parameter stationary universality class at fixed `q > -1` and `a = 1` (collapsing to a unique point for TASEP), and proves both the microscopic particle-hole symmetry criterion (`\alpha = \beta` and `\tilde{\alpha} = \tilde{\beta}`) and the emergent `\phi_1 \mapsto -\phi_1` symmetry of the quadratic Burgers system for all stationary rates.
- **Physical context**: Heuristic scaling-limit remarks and numerical observations from cited external literature (`[RDKKS24, SKP25]`) regarding SPDE dynamical exponents are physical context rather than theorems proved in the source note and are not formalized as stochastic PDEs.

## Module Map

- [`Papers/arxiv_2510_12678/Model.lean`](Papers/arxiv_2510_12678/Model.lean): Exchange rates, stationarity, Gibbs mass function, single-rung probabilities `\Omega`, and exact steady-state currents.
- [`Papers/arxiv_2510_12678/Expansion.lean`](Papers/arxiv_2510_12678/Expansion.lean): Second-order Taylor expansions around `(1/2, 1/2)` with `O((|\epsilon| + |\kappa|)^3)` error bounds and stationarity reduction `(20)` valid for all `q > -1` (including `q = 0`).
- [`Papers/arxiv_2510_12678/Universality.lean`](Papers/arxiv_2510_12678/Universality.lean): Rotation by `\pi/4` and dilation to `(21)`–`(23)`, range of `X(q)`, four-parameter stationary class, and particle-hole symmetries.
- [`Papers/arxiv_2510_12678/ErrataCounterexamples.lean`](Papers/arxiv_2510_12678/ErrataCounterexamples.lean): Compiling counterexamples for the two typographical discrepancies in `PSgeneralLongRiv.tex` (`arXiv:2510.12678v2`).
- `## Formalization Notes`: Documentation of typographical discrepancies in `arXiv:2510.12678v2`.
