# Transformation of the Discrete Stable Process via Branching Reproduction Environment

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, constructions, lemmas, and theorems in Maroussia Slavtchova-Bojkova and Penka Mayster, *"Transformation of the discrete stable process via branching reproduction environment"* (`arXiv:2503.23180v1`).

## Formalization Notes

The following discrepancies in `main.tex` (`arXiv:2503.23180v1`) were identified during formalization and resolved with exact statements and compiling counterexamples inside `namespace Papers.arxiv_2503_23180`.

1. **Missing $\gamma$ factor in the $s$-derivative of $G(t, s)$ (Section 1.2, p. 3, line 119)**
   - **Compiled source statement**: For $G(t, s) = \exp\{-\theta t (1 - s)^\gamma\}$ with $\theta > 0$, $0 < \gamma < 1$, and $t > 0$, the preprint writes
     $$G'_s(t, s) = e^{-\theta t (1 - s)^\gamma}\left(\frac{\theta t}{(1 - s)^{1 - \gamma}}\right).$$
   - **Note**: Differentiating $-\theta t (1 - s)^\gamma$ with respect to $s < 1$ produces an extra chain-rule factor $\gamma$:
     $$\frac{\partial G}{\partial s}(t, s) = e^{-\theta t (1 - s)^\gamma} \frac{\theta \gamma t}{(1 - s)^{1 - \gamma}}.$$
   - **Counterexample and formalized resolution**: In [`Components.lean`](Papers/arxiv_2503_23180/Components.lean), `hasDerivAt_discreteStablePGF` proves the exact derivative with the factor $\gamma$, `deriv_discreteStablePGF_ne_unscaled` proves that the two expressions differ whenever $\theta > 0$, $0 < \gamma < 1$, $t > 0$, and $s < 1$, and `deriv_discreteStablePGF_counterexample` exhibits the explicit instance $\theta = 1$, $\gamma = 1/2$, $t = 1$, $s = 0$, where $\partial_s G(1, 0) = \frac{1}{2} e^{-1} \ne e^{-1}$.

2. **Omitted convergence-radius condition in the series statement of Theorem 1(ii) (Section 2, p. 4, line 169, Eq. (7))**
   - **Compiled source statement**: Theorem 1(ii) states without restriction on $t > 0$ or $s < 1$ that for $\beta \ne \gamma$ ($\delta = \gamma/\beta > 0$),
     $$\Phi(t, s) = \exp\left\{-\theta t (1 - s)^\gamma\left(1 + \sum_{j=2}^\infty \left(\frac{(1 - s)^\beta t}{A}\right)^{j-1} \frac{[-\delta]_{(j-1)\downarrow}}{j!}\right)\right\}.$$
   - **Note**: As noted in the proof on p. 4 (line 190), the binomial expansion of $B(t, s)^{1 - \delta} = \bigl(1 + \frac{t (1 - s)^\beta}{A}\bigr)^{1 - \delta}$ converges only inside the unit radius $\frac{t (1 - s)^\beta}{A} < 1$. When $\frac{t (1 - s)^\beta}{A} > 1$ (for example, at fixed $s = 0$ and large $t > A$, which arises directly in the $t \to \infty$ extinction analysis of Section 3), the series diverges, whereas the closed form $\Phi(t, s) = \exp\bigl(\frac{-\theta A (1 - s)^\gamma}{(1 - s)^\beta}\frac{B^{1 - \delta} - 1}{1 - \delta}\bigr)$ remains valid for all $t \ge 0$ and $s < 1$.
   - **Counterexample and formalized resolution**: In [`GeneratingFunction.lean`](Papers/arxiv_2503_23180/GeneratingFunction.lean), `transformedPGF_eq_closedFormPGF` establishes the closed form for all $t \ge 0$ and $s < 1$, `transformedPGF_eq_exp_series` proves the series identity under the explicit hypothesis $\frac{t (1 - s)^\beta}{A} < 1$, `not_summable_transformedSeries_of_one_lt` proves divergence whenever $\frac{t (1 - s)^\beta}{A} > 1$ (for every $\delta > 0$), and `not_summable_transformedSeries_counterexample` / `transformedPGF_ne_exp_series_counterexample` instantiate the standing-assumption parameter set $\beta = 1/2$, $\gamma = 1/4$, $K = 3$ ($A = 1$), $t = 2$, $s = 0$ where $\frac{t (1 - s)^\beta}{A} = 2 > 1$ and the infinite series fails to converge.

## Source & Attribution

- **Title**: *Transformation of the discrete stable process via branching reproduction environment*
- **Author(s)**: Maroussia Slavtchova-Bojkova, Penka Mayster
- **Copyright**: Copyright © 2025 Maroussia Slavtchova-Bojkova, Penka Mayster (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23180 (`arXiv:2503.23180v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, constructions, intermediate lemmas, and main theorems of `main.tex` (Sections 1–3, lines 58–268) under standard Lean axioms:

- **Canonical sample-space construction** (`ImmigrationProcess.lean`, `SevastyanovRepresentation.lean`): constructs the product probability space `(ModelSpace, modelMeasure)` carrying the rate-$\theta$ Poisson arrival counting process $N(t)$, arrival epochs $\tau_i$, i.i.d. Sibuya($\gamma$) batch sizes $I_i$, discrete-stable compound Poisson immigration flux $S(t) = \sum_{i=1}^{N(t)} I_i$, mutually independent continuous-time critical infinite-variance Markov branching process (MBP) trees `mbpTree` (with canonical Bellman–Harris Markov law `bhTreeMeasure (offspringLaw β) (nnrealExpMeasure K)` and right-continuous nonexplosive population paths $X_{i,j}(u)$ via `bhPopSize`), and population process $Y(t) = \sum_{i=1}^{N(t)} \sum_{j=1}^{I_i} X_{i,j}(t - \tau_i)$, and proves Sevastyanov's integral representation $\mathbb{E}[s^{Y(t)}] = \Phi(t, s)$ together with extinction probabilities, Laplace transforms, and non-integrability of $Y(t)$.
- **Explicit generating functions, PDE, and classical bridges** (`Components.lean`, `GeneratingFunction.lean`): establishes Theorem 1(i)–(ii) for $\beta = \gamma$ and $\beta \ne \gamma$, the binomial series expansion inside its convergence disk $\frac{t(1-s)^\beta}{A} < 1$, the boundary limit $\lim_{s \to 1^-} \Phi(t, s) = 1$, Lemma 1's partial differential equation $\partial_t \Phi(t, s) = -\varphi(s)\Phi(t, s) + f(s)\partial_s \Phi(t, s)$, and distributional connections to the discrete Linnik, negative-binomial, binary birth-death, homogeneous Poisson, and Gauss ${}_2F_1$ generating functions.
- **Normalized asymptotic regimes** (`Asymptotics.lean`): proves Theorem 2 across all five parameter and normalization regimes for $Z(t) = Y(t) z(t)$ as $t \to \infty$, both for $\Phi(t, e^{-\lambda z(t)})$ and for the sample-space Laplace transform $\mathbb{E}[\exp(-\lambda Z(t))]$.

Two minor formula discrepancies in `arXiv:2503.23180v1`—a missing chain-rule factor $\gamma$ in $G'_s(t, s)$ on p. 3 and an omitted convergence-radius hypothesis $\frac{t(1-s)^\beta}{A} < 1$ in the series statement of Theorem 1(ii) on p. 4—are documented with formal counterexamples and corrected statements in `## Formalization Notes`.

## Module Map

| Module | Source correspondence (`main.tex`) | Key declarations (`Papers.arxiv_2503_23180`) |
|:--- |:--- |:--- |
| [`Components.lean`](Papers/arxiv_2503_23180/Components.lean) | Sec. 1.1–1.2 (lines 75–137), Sec. 2 (lines 158–174) | `branchingScale`, `branchingAux`, `rateRatio`, `descFactorial`, `ascFactorial`, `sibuyaLaw`, `sibuyaPGF`, `discreteStableLaw`, `discreteStablePGF`, `offspringLaw`, `offspringPGF`, `mbpPGF`, `mbpLaw`, `transformedPGF` |
| [`ImmigrationProcess.lean`](Papers/arxiv_2503_23180/ImmigrationProcess.lean) | Sec. 1.1–1.2 (lines 75–105) | `ModelSpace`, `modelMeasure`, `interarrival`, `arrivalTime`, `arrivalCount`, `immigrantBatch`, `immigrationProcess`, `mbpTree`, `mbpCopy`, `branchingImmProcess` |
| [`SevastyanovRepresentation.lean`](Papers/arxiv_2503_23180/SevastyanovRepresentation.lean) | Sec. 1.2 (lines 123–129), Sec. 3 (lines 208–218) | `pgf_branchingImmProcess`, `probReal_branchingImmProcess_eq_zero`, `integral_exp_neg_mul_branchingImmProcess`, `not_integrable_natCast_branchingImmProcess` |
| [`GeneratingFunction.lean`](Papers/arxiv_2503_23180/GeneratingFunction.lean) | Sec. 1.2 (lines 130–135), Sec. 2 (lines 147–205) | `transformedPGF_eq_of_eq`, `closedFormPGF`, `transformedPGF_eq_closedFormPGF`, `transformedPGF_eq_exp_series`, `tendsto_transformedPGF_nhdsLT_one`, `deriv_time_transformedPGF_eq`, `discreteLinnikLaw`, `transformedPGF_eq_exp_hypergeometric` |
| [`Asymptotics.lean`](Papers/arxiv_2503_23180/Asymptotics.lean) | Sec. 3 (lines 207–268), Theorem 2 | `normScale`, `normalizedBranchingImmProcess`, `tendsto_laplace_regime1`–`5`, `tendsto_integral_normalizedBranchingImmProcess_regime1`–`5`, `theorem2_asymptotics` |
