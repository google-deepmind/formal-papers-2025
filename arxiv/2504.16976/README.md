# Loop Clusters on Complete Graphs (`arXiv:2504.16976v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

In `completeloops3-1.tex` (`arXiv:2504.16976v2`, Yves Le Jan, *Loop clusters on complete graphs*), four statements or intermediate formulas omit boundary conditions or write large-$n$ approximations with `=` for finite $n$. Each discrepancy is verified by an explicit counterexample and repaired with exact hypotheses in Lean 4 under standard Lean axioms.

### 1. Boundary Condition $2 \le d$ in Lemma 2 (Section 3, line 205)

- **Source statement**: Lemma 2 (line 205) states without restricting $d$ that as $n \to \infty$, $c_d^{(\alpha)}$ is equivalent to $\alpha (d - 1)! n^{-d}$.
- **Note**: For $d = 1$, the first cumulant equals the first moment:
  $$c_1^{(\alpha)} = m_1^{(\alpha)} = \left(1 - \frac{1}{n + \kappa}\right)^{-\alpha} \to 1 \quad (n \to \infty),$$
  whereas $\alpha (1 - 1)! n^{-1} = \alpha / n \to 0$. The proof on lines 208–218 implicitly uses $d \ge 2$ (for instance, in counting $(d - 1)!$ oriented $d$-gons of length $d \ge 2$, since simple graphs have no self-loops of length $1$).
- **Counterexample & repair** ([`CumulantAsymptotics.lean`](Papers/arxiv_2504_16976/CumulantAsymptotics.lean)):
  - Disproof at $d = 1$: `Papers.arxiv_2504_16976.not_tendsto_expGammaCumulant_one_div`.
  - Repaired asymptotic for all $2 \le d$: `Papers.arxiv_2504_16976.tendsto_expGammaCumulant_div`.

### 2. Scaling Factor $\alpha / d$ in Proposition 5 (Section 3, lines 235 and 237)

- **Source statement**: Proposition 5 writes the limiting point masses of $|I_d|$ as $\mathbb{E}\!\left[\frac{H_\alpha^k}{k!} e^{-H_\alpha}\right]$ (line 235) and $\int_0^1 \frac{x^k}{k!} e^{-x} \frac{\kappa}{d} x^{\frac{\kappa}{d} - 1}\,dx$ for $\alpha = 1$ (line 237), where $H_\alpha = \exp(-Z_\alpha / (\kappa / d))$.
- **Note**: Line 223 establishes that the $k$-th factorial moment of $|I_d|$ converges to
  $$\alpha^k d^{-k} \left(\frac{\kappa}{kd + \kappa}\right)^{\alpha} = \mathbb{E}\!\left[\left(\frac{\alpha}{d} H_\alpha\right)^k\right],$$
  which is the $k$-th factorial moment of a mixed-Poisson distribution with random intensity $(\alpha / d) H_\alpha$ (matching the comment `%$\alpha H^{(\alpha)}/d$` on line 239 of the source). Without the factor $\alpha / d$, the formula fails whenever $\alpha \ne d$: for $(\alpha, \kappa, d, k) = (1, 2, 2, 0)$, where $H_1 \sim \mathrm{Uniform}[0, 1]$, the true limit is $\mathbb{E}[e^{-H_1 / 2}] = 2(1 - e^{-1/2})$, whereas $\mathbb{E}[e^{-H_1}] = 1 - e^{-1}$.
- **Counterexample & repair** ([`GammaTransforms.lean`](Papers/arxiv_2504_16976/GammaTransforms.lean), [`SmallClusters.lean`](Papers/arxiv_2504_16976/SmallClusters.lean)):
  - Disproof of the unscaled formula at $(\alpha, \kappa, d, k) = (1, 2, 2, 0)$: `Papers.arxiv_2504_16976.smallClusterLimitLaw_one_two_two_zero_ne_unscaled` and `Papers.arxiv_2504_16976.not_tendsto_prob_card_clustersOfSize_two_unscaled`.
  - Repaired mixed-Poisson limit with rate $(\alpha / d) H_\alpha$: `Papers.arxiv_2504_16976.integral_descFactorial_smallClusterLimitLaw`, `Papers.arxiv_2504_16976.tendsto_prob_card_clustersOfSize_eq`, and `Papers.arxiv_2504_16976.tendsto_prob_card_clustersOfSize_eq_one`.

### 3. Exact Finite-$n$ Total Loop Mass $|\nu_n|$ in the Proof of Proposition 6 (Section 4, line 260)

- **Source statement**: Line 260 writes the total mass $|\nu_n|$ of the loop measure $\nu_n$ on $K_n$ with equality as
  $$|\nu_n| = n \sum_{k=2}^{\infty} \frac{1}{k} \frac{(n - 1)^{k - 1}}{(n - 1 + \kappa)^k} = \frac{n}{n - 1}\left(-\log\!\left(1 - \frac{n - 1}{n - 1 + \kappa}\right) - \frac{n - 1}{n - 1 + \kappa}\right).$$
- **Note**: The number of closed walks of length $k \ge 2$ on $K_n$ is $\operatorname{tr}((J - I)^k) = (n - 1)^k + (n - 1)(-1)^k$ rather than $n (n - 1)^{k - 1}$. Summing over $k \ge 2$ yields the exact finite-$n$ total loop mass
  $$|\nu_n| = -\log \det(I - P) = \log\!\left(\frac{n - 1 + \kappa}{\kappa}\right) - (n - 1)\log\!\left(1 + \frac{1}{n - 1 + \kappa}\right).$$
  At $(n, \kappa) = (2, 1)$, $|\nu_2| = \log(4 / 3)$, whereas line 260's right-hand side evaluates to $2(\log 2 - 1 / 2)$. The asymptotic equivalence $|\nu_n| \sim \log(n / \kappa)$ as $n \to \infty$ remains completely valid.
- **Counterexample & repair** ([`NormalizedLoopMeasure.lean`](Papers/arxiv_2504_16976/NormalizedLoopMeasure.lean)):
  - Disproof at $(n, \kappa) = (2, 1)$: `Papers.arxiv_2504_16976.completeLoopMeasure_two_one_ne_approxFormula`.
  - Exact finite-$n$ mass and $\log(n / \kappa)$ asymptotics: `Papers.arxiv_2504_16976.completeLoopMeasure_univ_toReal`, `Papers.arxiv_2504_16976.tendsto_completeLoopMeasure_univ_sub_log`, and `Papers.arxiv_2504_16976.tendsto_completeLoopMeasure_univ_div_log`.

### 4. Exact Finite-$n$ Conditional Vertex Coverage in the Proof of Proposition 6 (Section 4, line 265)

- **Source statement**: Line 265 writes with equality that under the normalized loop measure $\bar{\nu}_n$, the expected number of distinct vertices visited by a loop $l$ of length $x$ satisfies
  $$\bar{\nu}_n(|\{l\}| \mid |l| = x) = n\left(1 - \left(1 - \frac{1}{n}\right)^x\right).$$
- **Note**: The expression $n(1 - (1 - 1/n)^x)$ is the expected number of distinct vertices in $x$ independent uniform draws with replacement, whereas closed walks on $K_n$ cannot revisit the same vertex on consecutive steps. By spatial restriction to $K_n \setminus \{v\}$, the exact conditional expectation for $k \ge 2$ is
  $$\mathbb{E}_{\bar{\nu}_n}[\lvert\operatorname{vertices}(\xi)\rvert \mid \lvert\xi\rvert = k] = n\left(1 - \frac{(n - 2)^k + (n - 2)(-1)^k}{(n - 1)^k + (n - 1)(-1)^k}\right).$$
  At $(n, k) = (2, 2)$, every closed walk of length $2$ on $K_2$ visits both vertices so the true conditional expectation is $2$, whereas $2(1 - (1 - 1/2)^2) = 3 / 2$. For all $n \ge 2$ and $k \ge 2$ (with $k$ even when $n = 2$), the exact conditional expectation is bounded below by $n(1 - (1 - 1/n)^k)$, so the Markov upper bound and Proposition 6 follow unchanged.
- **Counterexample & repair** ([`LargeClusters.lean`](Papers/arxiv_2504_16976/LargeClusters.lean)):
  - Disproof at $(n, k) = (2, 2)$: `Papers.arxiv_2504_16976.condExp_card_vertices_two_two_ne_iidFormula`.
  - Exact finite-$n$ identity and Proposition 6: `Papers.arxiv_2504_16976.condExp_card_vertices_length_eq` and `Papers.arxiv_2504_16976.tendsto_prob_exists_large_cluster`.

## Source & Attribution

- **Title**: *Loop clusters on complete graphs*
- **Author(s)**: Yves Le Jan
- **Copyright**: Copyright © 2025 Yves Le Jan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.16976 (`arXiv:2504.16976v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**: Complete formalization of all definitions, lemmas, propositions, and proof arguments in Sections 1–4 of `completeloops3-1.tex` (`arXiv:2504.16976v2`), including the complete-graph specialization with unit conductances and constant killing rate $\kappa > 0$, Propositions 1–6, and Lemmas 1–2. Non-theorem remarks in the preprint (Remark 3.1 comparing with Erdős–Rényi random graphs, Remark 3.2 noting empirical series coefficients matching OEIS A087903, and the closing open question at line 275 on clusters of linear size $cn$ for $0 < c < 1$) are outside the formal theorem inventory.
- **Refinements & counterexamples**: Four finite-$n$ / boundary statement discrepancies in `arXiv:2504.16976v2` are resolved with sharp hypotheses and verified by explicit counterexamples on concrete finite graphs; see `## Formalization Notes`.

## Module Map

All declarations live inside `namespace Papers.arxiv_2504_16976` and are publicly re-exported by [`Papers/arxiv-2504.16976.lean`](Papers/arxiv_2504_16976/):

| Module | Paper correspondence | Key declarations |
|:--- |:--- |:--- |
| [`DiscreteLoops.lean`](Papers/arxiv_2504_16976/DiscreteLoops.lean) | Section 1 (lines 73–82) | `DiscreteLoop`, `DiscreteLoop.period`, `multiplicity`, `IsPrimitive`, `loopPow`, `toPrimitive`, `ofInduce` |
| [`LoopMeasure.lean`](Papers/arxiv_2504_16976/LoopMeasure.lean) | Section 1 (lines 75–87) | `vertexWeight`, `transMatrix`, `killedLaplacian`, `greenMatrix`, `restrictedGreenMatrix`, `loopWeight`, `loopMeasure` |
| [`LoopMeasureSpectral.lean`](Papers/arxiv_2504_16976/LoopMeasureSpectral.lean) | Section 1 (lines 75–95) | `symmTransMatrix`, `loopMeasure_univ_eq_neg_log_det`, `loopMeasure_subset_eq_neg_log_det`, `loopMeasure_primitiveFiber_eq_neg_log` |
| [`GammaTransforms.lean`](Papers/arxiv_2504_16976/GammaTransforms.lean) | Sections 2–3 (lines 128–240) | `onesMatrix`, `det_smul_one_add_smul_onesMatrix`, `expGammaY`, `expGammaMoment`, `expGammaCumulant`, `isolatedLimitLaw`, `smallClusterRateLaw`, `smallClusterLimitLaw` |
| [`LoopClusters.lean`](Papers/arxiv_2504_16976/LoopClusters.lean) | Section 1 (lines 75–126), Propositions 1–2 | `occupiedEdgeGraph`, `clusterPartition`, `poissonLoopEnsemble`, `primitiveLoopSupport`, `iIndepSet_mem_primitiveLoopSupport`, `prob_clusterPartition_le`, `prob_clusterPartition_eq` |
| [`CompleteGraph.lean`](Papers/arxiv_2504_16976/CompleteGraph.lean) | Section 2 (lines 127–186), Lemma 1, Eqs. (3)–(4), Proposition 3 | `greenMatrix_completeGraph`, `det_greenMatrix_completeGraph`, `det_restrictedGreenMatrix_completeGraph`, `integral_descFactorial_card_isolatedVertices`, `prob_clusterPartition_eq_top_completeGraph`, `integral_descFactorial_card_clustersOfSize` |
| [`IsolatedVertices.lean`](Papers/arxiv_2504_16976/IsolatedVertices.lean) | Section 3 (lines 189–210), Proposition 4 & spanning $d$-gons | `tendsto_integral_pow_card_isolatedVertices_div`, `tendsto_isolatedProportionProbMeasure`, `IsSpanningPolygon`, `card_spanningPolygon_completeGraph` |
| [`CumulantAsymptotics.lean`](Papers/arxiv_2504_16976/CumulantAsymptotics.lean) | Section 3 (lines 204–230), Lemma 2 & line 229 | `SingleSpanningPolygonEvent`, `singleSpanningPolygon_or_add_one_le_loopConfigSize`, `tendsto_prob_connected_div_prob_singleSpanningPolygon`, `tendsto_expGammaCumulant_div`, `not_tendsto_expGammaCumulant_one_div` |
| [`SmallClusters.lean`](Papers/arxiv_2504_16976/SmallClusters.lean) | Section 3 (lines 222–240), Proposition 5 | `tendsto_integral_descFactorial_card_clustersOfSize`, `isolatedDGons`, `tendsto_prob_card_clustersOfSize_eq_card_isolatedDGons`, `tendsto_clustersOfSizeProbMeasure`, `tendsto_prob_card_clustersOfSize_eq_one`, `not_tendsto_prob_card_clustersOfSize_two_unscaled` |
| [`NormalizedLoopMeasure.lean`](Papers/arxiv_2504_16976/NormalizedLoopMeasure.lean) | Section 4 (lines 260–261) | `completeLoopMeasure_length_eq`, `completeLoopMeasure_univ_toReal`, `completeLoopMeasure_two_one_ne_approxFormula`, `tendsto_completeLoopMeasure_univ_div_log`, `normalizedCompleteLoopMeasure`, `tendsto_logLengthProbMeasure_uniformIcc` |
| [`LargeClusters.lean`](Papers/arxiv_2504_16976/LargeClusters.lean) | Section 4 (lines 249–276), Proposition 6 & non-vacuity checks | `condExp_card_vertices_length_eq`, `condExp_card_vertices_two_two_ne_iidFormula`, `tendsto_prob_exists_large_cluster`, `completeGraph_benchmark_nonvacuous`, `completeGraph_largeCluster_benchmark_nonvacuous` |
