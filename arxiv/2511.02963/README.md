# Graphs with Asymmetric Ramsey Properties (`arXiv:2511.02963v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Walner Mendonça, Meysam Miralaei, and Guilherme O. Mota, *"Graphs with asymmetric Ramsey properties"*, `arXiv:2511.02963v1`, proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axiomatized theorems and zero `sorry`.

All formal declarations reside strictly inside `namespace Papers.arxiv_2511_02963` and are built on canonical shared carriers (`SimpleGraph`, `SimpleGraph.IsEdgeRamsey`, `SimpleGraph.IsEdgeRamsey₂`, `SimpleGraph.cliqueRamsey`, `SimpleGraph.maximalTwoDensity`, `TauCeti.UniformHypergraph`, `TauCeti.UniformHypergraph.bms_hypergraph_container`, `ProbabilityTheory.setBernoulli`, `ProbabilityTheory.binomial`).

## Source & Attribution

- **Title**: *Graphs with asymmetric Ramsey properties*
- **Author(s)**: Walner Mendonça, Meysam Miralaei, Guilherme O. Mota
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2511.02963 (`arXiv:2511.02963v1`); arXiv math.CO (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

Conjectures 5.2 and 5.3 are formalized as explicit `Prop` definitions (`AsymmetricThreeColorRamseyConjecture` and `ShiftedThreeColorRamseyConjecture`), with their `ℓ = 2` cases proved unconditionally in `nesetril_rodl_threeColor_ramsey_two` and `shifted_threeColor_ramsey_two`.

## Formalization Notes

- **Missing $p(n) n^s \to \infty$ hypothesis at $k = 3$ in Theorem 2.4**: In `main.tex` (`arXiv:2511.02963v1`, Section 2.2, lines 395–405), Theorem 2.4 states that for all integers $s \ge 2$ and $k \ge 3$, there exists $C > 0$ such that for $\mathcal{H} = \mathcal{H}_s(n, p)$ with $p \ge C n^{2 - s - 1 / m_2(K_{k-1})}$, with high probability every subhypergraph $\mathcal{H}_0 \subseteq \mathcal{H}$ having $e(\mathcal{H}_0) \ge (1 - o(1))e(\mathcal{H})$ satisfies $G[\mathcal{H}_0] \to (K_s, K_{k-1})$.

  When $k = 3$, the graph $K_{k-1} = K_2$ has one edge and maximum $2$-density $m_2(K_2) = 1/2$, so the threshold exponent evaluates to $2 - s - 1 / m_2(K_2) = -s$. Hence $p(n) = \min(1, C n^{-s})$ satisfies $p(n) \ge C n^{2 - s - 1 / m_2(K_2)}$ for all large $n$. Under this edge probability, for sufficiently large $n$ (with $C n^{-s} \le 1/2$ and $\binom{n}{s} \le n^s$),
  $$\mathbb{P}[\mathcal{H}_s(n, p) = \emptyset] = (1 - p(n))^{\binom{n}{s}} \ge \exp(-2 p(n) \binom{n}{s}) \ge \exp(-2C) > 0.$$
  Whenever $\mathcal{H}_s(n, p) = \emptyset$, the subhypergraph $\mathcal{H}_0 = \emptyset \subseteq \mathcal{H}$ trivially satisfies $e(\mathcal{H}_0) \ge (1 - \eta) e(\mathcal{H})$ for every $\eta \in \mathbb{R}$, yet its primal graph $G[\mathcal{H}_0]$ is edgeless and fails $G[\mathcal{H}_0] \to (K_s, K_2)$ since $s \ge 2$. Therefore the probability that every dense subhypergraph $\mathcal{H}_0$ induces $(K_s, K_2)$-Ramsey primal graphs is at most $1 - e^{-2C}$ for all sufficiently large $n$ and does not tend to $1$.

  - **Counterexample**: `Papers.arxiv_2511_02963.exists_counterexample_denseRamsey_three` in [DenseRamsey.lean](Papers/arxiv_2511_02963/DenseRamsey.lean) constructs $p(n) = \min(1, C n^{-s})$ for arbitrary $s \ge 2$, $C > 0$, and $\eta \in \mathbb{R}$, proves $C n^{2 - s - 1 / m_2(K_2)} \le p(n)$ eventually, proves the probability upper bound $1 - e^{-2C}$ eventually, and proves the negation of convergence to $1$.
  - **Sharp repair and downstream theorems**: Adding the divergence hypothesis $p(n) n^s \to \infty$ (needed so $\mathbb{P}[\mathcal{H}_s(n, p) = \emptyset] \to 0$ when $k = 3$) makes Theorem 2.4 hold uniformly across all $s \ge 2$ and $k \ge 3$ (`Papers.arxiv_2511_02963.tendsto_denseRamsey_sharp` in [DenseRamsey.lean](Papers/arxiv_2511_02963/DenseRamsey.lean)). For all $s \ge 2$ and $k \ge 4$, $m_2(K_{k-1}) = k / 2 > 1 / 2$ automatically implies $p(n) n^s \to \infty$, so the unmodified statement holds (`Papers.arxiv_2511_02963.tendsto_denseRamsey` in [DenseRamsey.lean](Papers/arxiv_2511_02963/DenseRamsey.lean)). In the applications to Theorem 1.2 and Theorem 5.1, the intermediate probability schedule $n^{2 - s - 1/m_2(K_{\ell - 1})} \ll p(n) \ll n^{2 - s - 1/m_2(K_\ell)}$ enforces $p(n) n^s \to \infty$ even when $\ell = 3$ (verified in `Papers.arxiv_2511_02963.exists_schedule_between_maximalTwoDensity` in [MainResults.lean](Papers/arxiv_2511_02963/MainResults.lean)), so Theorems 1.2 and 5.1 hold unconditionally as stated.
  - **Proof refinement at $s = 2$**: In the proof of Theorem 2.4 (`main.tex`, line 483), $e(\mathcal{H}) \le p n^s / 2$ holds with high probability for $s \ge 3$ (`tendsto_binomialRandom_card_edges_le_half`) since $\binom{n}{s} \le n^s / 6$, whereas for $s = 2$ one has $\binom{n}{2} \le n^2 / 2$; the formalization uses $e(\mathcal{H}) \le \frac{3}{4} p n^s$ (`tendsto_binomialRandom_card_edges_le_three_quarters`) and $\eta = \min(1/2, \frac{2}{3}\delta)$ so constant-factor Chernoff concentration applies uniformly down to $s = 2$.

## Module Map

| Module | Source correspondence | Key formalized declarations |
| :--- | :--- | :--- |
| [Papers/arxiv_2511_02963.lean](Papers/arxiv_2511_02963/) | Top-level entrypoint | Re-exports all seven modules |
| [ConformalDefs.lean](Papers/arxiv_2511_02963/ConformalDefs.lean) | Intro, Sec. 3, `k-pair-Helly` | `IsLinear`, `IsCliqueConformal`, `IsRamseyEquivalent`, `IsRamseyEquivalent₂`, `IsPairCover`, `IsNontrivialPairCover`, `pairCoverAlpha_ge_sub_two`, `exists_linear_isCliqueConformal_subhypergraph_card_ge` |
| [Containers.lean](Papers/arxiv_2511_02963/Containers.lean) | Sec. 2.1 | `card_cliqueFinset_le_labelledCopyCount_top`, `exists_graph_containers` |
| [RandomModel.lean](Papers/arxiv_2511_02963/RandomModel.lean) | Sec. 2.1–2.2, 3 ($\mathcal{H}_s(n, p)$) | `binomialRandom`, `indepFun_restrictEdges_binomialRandom`, `binomialRandom_real_inter_eq_mul_of_disjoint`, `binomialRandom_real_card_inter_le_half_mul_le_exp`, `tendsto_binomialRandom_card_edges_approx` |
| [Supersaturation.lean](Papers/arxiv_2511_02963/Supersaturation.lean) | Sec. 2.1 | `exists_ramsey_clique_supersaturation`, `IsSpannedByHyperedges`, `binomialRandom_real_isSpannedByHyperedges_fin_le` |
| [ConformalPrimal.lean](Papers/arxiv_2511_02963/ConformalPrimal.lean) | Sec. 3 | `tendsto_binomialRandom_exists_linear_isCliqueConformal`, `tendsto_binomialRandom_exists_subhypergraph_not_isEdgeRamsey₂` |
| [DenseRamsey.lean](Papers/arxiv_2511_02963/DenseRamsey.lean) | Sec. 2.2 (Claim 2.5) | `exists_container_witness_of_not_isEdgeRamsey₂`, `tendsto_denseRamsey_sharp`, `tendsto_denseRamsey`, `exists_counterexample_denseRamsey_three` |
| [MainResults.lean](Papers/arxiv_2511_02963/MainResults.lean) | Intro, Sec. 4–5 | `exists_graph_not_isEdgeRamsey₂_and_forall_le_isEdgeRamsey₂`, `exists_graph_not_isEdgeRamsey₂_diag_and_isEdgeRamsey₂`, `isEdgeRamsey₂_diag_of_cliqueRamsey_le_of_isEdgeRamsey₂`, `not_isRamseyEquivalent₂_diag_asymmetric`, `nesetril_rodl_clique_free_ramsey`, `nesetril_rodl_threeColor_ramsey_two`, `shifted_threeColor_ramsey_two` |
