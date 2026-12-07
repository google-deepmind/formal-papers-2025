# Loose paths in random ordered hypergraphs (`arXiv:2504.12196`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrzej Dudek, Alan Frieze, and Wesley Pegden, *"Loose paths in random ordered hypergraphs"* (`arXiv:2504.12196`, rev. `2026-04-02`, compiled LaTeX source `LongOrderedPaths_rev_4_1_2026.tex`).

## Formalization Notes

Source: Andrzej Dudek, Alan Frieze, Wesley Pegden, *"Loose paths in random ordered hypergraphs"*, `arXiv:2504.12196` (rev. `2026-04-02`, compiled TeX `LongOrderedPaths_rev_4_1_2026.tex`).

### 1. Missing Sign and Ordering Hypotheses in Lemma 2.3 (Warnke's Inequality)

- **Source location**: Lemma 2.3 (`\label{warnke}`, Equation `\eqref{Wineq}`), `LongOrderedPaths_rev_4_1_2026.tex`, lines 521–530 (`arXiv:2504.12196`, rev. 2026-04-02).
- **Note**: Lemma 2.3 states Warnke's typical bounded differences inequality [W, Theorem 2] for "all reals $\gamma_i > 0$ and $t$" and arbitrary reals $c_i, d_i$ bounding $|f(\mathbf{x}) - f(\mathbf{x}')|$ by $c_i$ when $\mathbf{x} \in \Gamma$ and by $d_i$ otherwise:
  $$\Pr(Y \ge \mathbf{E}(Y) + t) \le \exp\!\left\{-\frac{t^2}{2\sum_{i\in[n]}(c_i + \gamma_i(d_i - c_i))^2}\right\} + \Pr(W \notin \Gamma)\sum_{i\in[n]} \gamma_i^{-1}.$$
  Without the two hypotheses $0 \le t$ and $c_i \le d_i$ for all $i \in [n]$ (both present in Warnke's original theorem and satisfied in Section 3 of the paper, where $t = (\mathbf{E} Y)/\omega^{1/(r-1)} > 0$ and $c_i = 3a \le n = d_i$), the literal inequality fails:
  1. **Negative $t$ ($t < 0$)**: For $n = 1$, $W_0 \sim \mathrm{Bernoulli}(1/2)$, $f(x) = \mathbf{1}_{x_0 = \mathrm{true}}$, $\Gamma = \Omega$, $c_0 = d_0 = 1$, $\gamma_0 = 1$, and $t = -2 < 0$, we have $\mathbf{E}[Y] = 1/2$ and $\mathbf{E}[Y] + t = -3/2 \le f(x)$ everywhere, so $\Pr(Y \ge \mathbf{E}[Y] + t) = 1$, whereas $\Pr(W \notin \Gamma) = 0$ and the right-hand side is $\exp(-(-2)^2 / (2 \cdot 1^2)) + 0 = \exp(-2) < 1$.
  2. **Reversed bounds ($d_i < c_i$)**: Even when $0 \le d_i$, $0 < \gamma_i$, $0 < t$, and the denominator $2\sum_i (c_i + \gamma_i(d_i - c_i))^2$ is strictly positive, allowing $d_i < c_i$ lets $c_i + \gamma_i(d_i - c_i)$ become arbitrarily small even when $\Gamma = \Omega$ (so $\Omega \setminus \Gamma = \emptyset$ and the outside-$d_i$ bound holds vacuously): taking $n = 1$, $W_0 \sim \mathrm{Bernoulli}(1/2)$, $f(x) = \mathbf{1}_{x_0 = \mathrm{true}}$, $\Gamma = \Omega$, $c_0 = 1$, $d_0 = 0$, $\gamma_0 = 99/100 > 0$, and $t = 1/2 > 0$ gives effective denominator $2(1 + \frac{99}{100}(0 - 1))^2 = 2/10000 > 0$ and $\Pr(Y \ge \mathbf{E}[Y] + t) = \Pr(W_0 = \mathrm{true}) = 1/2 > \exp(-1250) + 0$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2504_12196.warnke_counterexample_neg_t` (`Papers/arxiv_2504_12196/ConnectorsAndWarnke.lean`)
  - `Papers.arxiv_2504_12196.warnke_counterexample_d_lt_c` (`Papers/arxiv_2504_12196/ConnectorsAndWarnke.lean`)
- **Adjusted formulation and downstream restoration**:
  - Adding `0 ≤ t` and `∀ i, c i ≤ d i` restores both the one-sided upper tail (`Papers.arxiv_2504_12196.warnke_typical_bounded_differences_upper`) and the two-sided deviation bound (`Papers.arxiv_2504_12196.warnke_typical_bounded_differences_two_sided`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  - All downstream results in Section 3 (`sec3_lower_bound_expectedGreedyStep`, `sec3_lower_bound_const`, `sec3_lower_bound_sparse`) and Section 1 (`theorem_1_1`, `corollary_1_2`, `corollary_1_3`, `theorem_1_4_upper_range`, `theorem_1_4`) hold and are proved in full.

## Source & Attribution

- **Title**: *Loose paths in random ordered hypergraphs*
- **Author(s)**: Andrzej Dudek, Alan Frieze, Wesley Pegden
- **Copyright**: Copyright © 2026 Andrzej Dudek, Alan Frieze, Wesley Pegden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.12196 (`arXiv:2504.12196v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, claim, theorem, corollary, and remark in `LongOrderedPaths_rev_4_1_2026.tex` (Sections 1–8) is formalized and proved with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatic pillars.
- The random $r$-uniform hypergraph $H^{(r)}(V, p)$ is built directly on the shared `TauCeti.UniformHypergraph r V` carrier equipped with the homogeneous Bernoulli product measure `ProbabilityTheory.bernoulliHomMeasure`.
- Section 2 Lemma 2.3 (`\label{warnke}`, Warnke's typical bounded differences inequality) omits the hypotheses $0 \le t$ and $c_i \le d_i$ in the source statement; `## Formalization Notes` documents the discrepancy together with explicit Lean counterexamples (`warnke_counterexample_neg_t` and `warnke_counterexample_d_lt_c`) and the amended theorems (`warnke_typical_bounded_differences_upper` and `warnke_typical_bounded_differences_two_sided`), from which all Section 3 and Section 1 results follow.
- Several asymptotic bounds in Theorems 1.1, 1.4, and 1.5 and Corollary 1.2 hold without the source paper's upper-range side conditions (e.g., $p \le 1 - o(1)$ in Theorem 1.1, $p < 1$ in Corollary 1.2, $p = o(1)$ in Theorem 1.4, and $p = O(\sqrt{\log n}/n^{(r-1)/4})$ in Theorem 1.5); the formalized statements omit those unused upper hypotheses and note the strict generalization in their docstrings.

## Module Architecture

- [`Papers/arxiv_2504_12196.lean`](Papers/arxiv_2504_12196/): Top-level umbrella importing all modules below.
- [`Papers/arxiv_2504_12196/Defs.lean`](Papers/arxiv_2504_12196/Defs.lean): Random ordered $r$-uniform hypergraph measure `hypergraphMeasure`, ordered loose path predicates (`IsOrderedLoosePath` and `IsVertexOrderedLoosePath`) and their equivalence (`orderedLoosePathEquiv`), maximum length `maxOrderedLoosePathLength`, path count `orderedLoosePathCount` and its exact expectation (`integral_orderedLoosePathCount`), and asymptotic notation (`IsMuchLess`, `HoldsAAS`).
- [`Papers/arxiv_2504_12196/Preliminaries.lean`](Papers/arxiv_2504_12196/Preliminaries.lean): Section 2 greedy step-length distribution $X$, series formula (`expectedGreedyStep_eq_tsum`, Lemma 2.1(i)), remark for $r = 2$ (`expectedGreedyStep_two`), explicit bounds and $r \to \infty$ asymptotics (`expectedGreedyStep_ge_and_le`, `tendsto_expectedGreedyStep_sub_atTop`, Lemma 2.1(ii)), and $p \to 0$ scaling $\Theta(p^{-1/(r-1)})$ (`exists_const_le_expectedGreedyStep_le`, `isTheta_expectedGreedyStep`, Lemma 2.1(iii)).
- [`Papers/arxiv_2504_12196/ConnectorsAndWarnke.lean`](Papers/arxiv_2504_12196/ConnectorsAndWarnke.lean): Section 2 connector hyperedges (`HasConnectorProp`, `claim_connector`, Claim 2.2) and Warnke's typical bounded differences inequality (`warnke_typical_bounded_differences_upper`, `warnke_typical_bounded_differences_two_sided`, Lemma 2.3) plus counterexamples (`warnke_counterexample_neg_t`, `warnke_counterexample_d_lt_c`), instantiated from the reusable `PaperLib.Probability.Concentration.TypicalBoundedDifferences` library module.
- [`Papers/arxiv_2504_12196/Section3GreedyWald.lean`](Papers/arxiv_2504_12196/Section3GreedyWald.lean): Section 3 deterministic greedy process `GREEDY` on $\mathbb{N}_+$, pointwise domination `greedyCountFrom_le_maxOrderedLoosePathLength`, and Wald's strict lower bound and NBU upper bound (`wald_greedyCountFrom_lt`, `wald_greedyCountFrom_le`, `integral_greedyCountFrom_bounds`, Equation `(\ref{XK})`).
- [`Papers/arxiv_2504_12196/Section3Greedy.lean`](Papers/arxiv_2504_12196/Section3Greedy.lean): Section 3 vertex-max slice decomposition, connector surgery, and Warnke concentration lower bounds (`sec3_lower_bound_expectedGreedyStep`, `sec3_lower_bound_const`, `sec3_lower_bound_sparse`).
- [`Papers/arxiv_2504_12196/Section4Greedy.lean`](Papers/arxiv_2504_12196/Section4Greedy.lean): Section 4 short-edge covering property (`HasMinJumpProperty`, `claim_length_e`, Claim 4.1) and greedy lower bound `sec4_lower_bound` for $p = \Omega(1/n^{(r-1)/2})$.
- [`Papers/arxiv_2504_12196/SecondMoment.lean`](Papers/arxiv_2504_12196/SecondMoment.lean): Section 5 stars-and-bars subpath overlap enumeration and second-moment lower bound (`holdsAAS_sec5PathLength_le_maxOrderedLoosePathLength`, `exists_const_holdsAAS_le_maxOrderedLoosePathLength_sec5`) for $\Omega((\log n)^{r-1}/n^{r-1}) = p \ll 1/n^{(r-1)/2}$.
- [`Papers/arxiv_2504_12196/UpperBounds.lean`](Papers/arxiv_2504_12196/UpperBounds.lean): Section 6.1 contiguous-edge greedy chain and McDiarmid concentration (`maxOrderedLoosePathLength_aas_le_const`, Lemma 6.1) and Section 6.2 first-moment upper bound (`maxOrderedLoosePathLength_aas_le_firstMoment`).
- [`Papers/arxiv_2504_12196/Section7LogRegime.lean`](Papers/arxiv_2504_12196/Section7LogRegime.lean): Section 7 logarithmic sparse regime $1/n^{r-1+1/\omega} \le p \le O((\log n)^{r-1}/n^{r-1})$ with $1 \ll \omega \ll \log n$ (`exists_ell0_eq_one`, `sec7_upper_bound`, `sec7_lower_bound`, `sec7_theorem_1_6`).
- [`Papers/arxiv_2504_12196/Section8Threshold.lean`](Papers/arxiv_2504_12196/Section8Threshold.lean): Section 8 constant-length threshold $\ell_{\max} = \ell$ (`sec8_upper_bound`, `sec8_lower_bound`, `sec8_threshold`, `sec8_threshold_isLittleO`) and Poisson convergence to $\mathrm{Po}(c^\ell / (\ell(r-1)+1)!)$ (`sec8_poisson_convergence`).
- [`Papers/arxiv_2504_12196/MainResults.lean`](Papers/arxiv_2504_12196/MainResults.lean): Section 1 main theorems, corollaries, and remarks (`theorem_1_1`, `corollary_1_2`, `corollary_1_3`, `remark_trivial_upper_bound_strict`, `theorem_1_4`, `theorem_1_5`, `theorem_1_6`, `theorem_1_7`, `remark_sparse_threshold_exponent`, and `main_theorems_nonvacuous`).
