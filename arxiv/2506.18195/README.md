# Wisdom of Crowds Through Myopic Self-Confidence Adaptation (`arXiv:2506.18195v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giacomo Como, Fabio Fagnani, and Anton Proskurnikov, *"Wisdom of Crowds Through Myopic Self-Confidence Adaptation"*, `arXiv:2506.18195v1` (submitted 2025-06-22, updated 2025-06-24, `centrality-game-main.tex`).

## Formalized Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, proofs, and the analytical four-agent example in `centrality-game-main.tex` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 6 also includes MATLAB pseudorandom simulation plots (Figures 2 and 3) illustrating sample trajectories; those simulation figures are empirical illustrations rather than mathematical theorems, whereas the analytical four-agent model in Section 6 (Equation (36)) is fully formalized and verified.

## Module Map

- `Papers/arxiv_2506_18195.lean`: Root umbrella exporting all modules of the formalization.
- [Papers/arxiv_2506_18195/GraphSetup.lean](Papers/arxiv_2506_18195/GraphSetup.lean): Section 1 (*Notational conventions and graph-theoretic notions*) directed-graph conventions (`IsKRegular`, `IsWalk`, `IsPath`, `IsCycle`), cycle-length GCD aperiodicity (`isAperiodic_iff_isAperiodicDigraph`), and restricted path-bypass digraphs `G[S]` (`restrictedDigraph_isStronglyConnected`, `restrictedDigraph_isSymmetric`, `not_isDirectedRing_of_isLoopless_of_isSymmetric_of_three_le_card`).
- [Papers/arxiv_2506_18195/NetworkSetup.lean](Papers/arxiv_2506_18195/NetworkSetup.lean): Section 2.1 and Appendix A French–DeGroot self-confidence dynamics `W(z)`, eigenvector centrality `π`, social power `p(z)`, asymptotic influence matrix `H(z)`, **Lemma 1** (`tendsto_pow_selfConfMatrix`, `limitMatrix_linear_system`), **Remarks 1–3** (`limitMatrix_mulVec_of_stubbornSet_eq_empty`, `limitMatrix_eq_of_stubbornSet_eq`, `measureReal_absorbed_eq_limitMatrix`), and **Proposition 1** (`tendsto_frenchDeGroot`).
- [Papers/arxiv_2506_18195/ParetoFrontier.lean](Papers/arxiv_2506_18195/ParetoFrontier.lean): Section 2.2, Section 3, and Appendix B estimation variance cost `V_i(z)`, Pareto optimality, Nash and strict Nash equilibria, **Lemma 2** (`minEstVariance_le_sum_sq_mul`), and **Proposition 2** (`paretoFrontier_eq_paretoSet_and_subset_strictNashEqSet`).
- [Papers/arxiv_2506_18195/BestResponseNash.lean](Papers/arxiv_2506_18195/BestResponseNash.lean): Section 4 best-response correspondences (**Propositions 3–5**: `bestResponseSet_eq_singleton_of_otherStubbornSet_eq_empty`, `bestResponseSet_cases_of_otherStubbornSet_nonempty`, `one_mem_bestResponseSet_tfae`), **Theorem 1** (`nashEqSet_inter_interiorCube_eq_paretoSet`), **Theorem 2** (`boundary_nashEq_props`), **Corollaries 1–2** (`strictNashEqSet_eq_paretoSet`, `stubbornSet_ncard_eq_two_of_isSymmetric`), and **Proposition 6** (`mem_nashEqSet_sdiff_strict_of_ncard_eq_two`).
- [Papers/arxiv_2506_18195/AsyncBestResponseKernel.lean](Papers/arxiv_2506_18195/AsyncBestResponseKernel.lean): Section 5 Markov transition kernel `asyncBestResponseKernel` and canonical trajectory law `asyncBestResponseLaw` for the asynchronous best-response learning dynamics, invariance of `[0, 1)^V`, and almost-sure recurrence of full agent activation blocks.
- [Papers/arxiv_2506_18195/AsyncBestResponseConvergence.lean](Papers/arxiv_2506_18195/AsyncBestResponseConvergence.lean): Section 5 projected stubborn-agent Markov chain `stubbornIndicatorKernel`, **Lemma 3** (`ae_exists_time_forall_ge_mem_interiorCube`), a priori slack bound (`apriori_upper_bound_of_interior_steps`), invariant compact box, strict cost decrease, and **Theorem 3** (`ae_tendsto_paretoSet_asyncBestResponse`).
- [Papers/arxiv_2506_18195/NumericalExampleAndErrata.lean](Papers/arxiv_2506_18195/NumericalExampleAndErrata.lean): Section 6 (Equation (36)) four-agent network verification (`centralityVec_exampleP`, `example_pareto_ranking`, `example_nashEqSet_eq_paretoSet`) and verified counterexamples for the formalization notes in [`## Formalization Notes`](#formalization-notes).

## Formalization Notes

The following mathematical discrepancies appear in the compiled LaTeX source `centrality-game-main.tex` of `arXiv:2506.18195v1` (submitted 2025-06-22, updated 2025-06-24) under the paper's standing assumptions:

1. **Index typo in the harmonic linear system for $H(z)$ (Section 2.1, Lemma 1(ii), Equation (12), line 264)**
   - **Printed claim**: For $i \notin \mathcal{S}(z)$ and $j \in \mathcal{V}$,
     $$H_{ij}(z) = \sum_{k \in \mathcal{V}} P_{ik} H_{ik}(z).$$
   - **Counterexample**: On $\mathcal{V} = \{0, 1\}$ with symmetric irreducible aperiodic matrix $P_{ij} = 1/2$ and self-confidence profile $z = (0, 1)$ ($\mathcal{S}(z) = \{1\}$), we have $0 \notin \mathcal{S}(z)$ and $H(z) = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$, so $H_{0,1}(z) = 1$, whereas $\sum_{k} P_{0,k} H_{0,k}(z) = \frac{1}{2}(0) + \frac{1}{2}(1) = \frac{1}{2} \neq 1$. Verified in [`erratum_lin_sys_counterexample`](Papers/arxiv_2506_18195/NumericalExampleAndErrata.lean#L219-L253).
   - **Formalization**: The summand uses $H_{kj}(z)$ rather than $H_{ik}(z)$:
     $$H_{ij}(z) = \sum_{k \in \mathcal{V}} P_{ik} H_{kj}(z) \quad \forall i \notin \mathcal{S}(z),\; \forall j \in \mathcal{V},$$
     matching $W(z) H(z) = H(z)$ in the proof of Lemma 1 and formalized in [`limitMatrix_linear_system`](Papers/arxiv_2506_18195/NetworkSetup.lean#L720-L724).

2. **`min` instead of `max` in the transformed interior best response $y_i^*$ (Section 4, proof of Proposition 3, line 495)**
   - **Printed claim**:
     $$y_i^* = \min \left\{ 1,\; \frac{\bar B_i(y_{-i})}{\bar A_i(y_{-i}) \pi_i \sigma_i^2} \right\}.$$
   - **Counterexample**: On $\mathcal{V} = \{0, 1\}$ with $P_{ij} = 1/2$, $\sigma^2 = (1, 4)$, and $z = (0, 0)$ ($\mathcal{S}(z_{-0}) = \emptyset$), we have $\pi = (1/2, 1/2)$ and $\frac{\bar B_0(y_{-0})}{\bar A_0(y_{-0}) \pi_0 \sigma_0^2} = 4 > 1$. The printed $\min\{1, 4\} = 1$ yields $z_0 = 1 - 1^{-1} = 0$ with cost $V(0, 0) = 5/4$, whereas $y_0^* = 4$ ($z_0^* = 3/4 \in [0, 1)$) achieves $V(3/4, 0) = 4/5 < 5/4$. Verified in [`erratum_prop_brm_min_vs_max_counterexample`](Papers/arxiv_2506_18195/NumericalExampleAndErrata.lean#L261-L321).
   - **Formalization**: Since $y_i = (1 - z_i)^{-1} \ge 1$ on $[0, 1)$, the projection onto $[1, \infty)$ is
     $$y_i^* = \max \left\{ 1,\; \frac{\bar B_i(y_{-i})}{\bar A_i(y_{-i}) \pi_i \sigma_i^2} \right\},$$
     which gives $z_i^* = 1 - (y_i^*)^{-1} = \max\left\{0,\; 1 - \frac{A_i(z_{-i}) \pi_i \sigma_i^2}{B_i(z_{-i})}\right\}$ (Equation (28)), formalized in [`bestResponseSet_eq_singleton_of_otherStubbornSet_eq_empty`](Papers/arxiv_2506_18195/BestResponseNash.lean#L365-L370).

3. **Global vs. stubborn-set variance maximality in Proposition 5 (Section 4, Proposition 5, line 539 vs. Theorem 2, line 608)**
   - **Printed claim**: Proposition 5 assumes $\sigma_j^2 \le \sigma_i^2$ for **all** $j \in \mathcal{V}$, whereas Theorem 2 applies Proposition 5 to $i \in \arg\max_{\ell \in \mathcal{S}(z)} \sigma_\ell^2$.
   - **Counterexample**: On $\mathcal{V} = \{0, 1, 2\}$ with $\sigma^2 = (1, 2, 10)$ and $z = (0, 1, 0)$, agent $i = 1$ maximizes $\sigma_\ell^2$ over $\mathcal{S}(z) = \{1\}$ ($\mathcal{S}(z_{-1}) = \emptyset$), so $\sigma_j^2 \le \sigma_1^2$ holds for all $j \in \mathcal{S}(z_{-1})$ while failing globally at the regular agent $j = 2$ ($\sigma_2^2 = 10 > 2 = \sigma_1^2$). Verified in [`erratum_prop_reachable_global_vs_local_counterexample`](Papers/arxiv_2506_18195/NumericalExampleAndErrata.lean#L330-L345).
   - **Formalization**: The hypothesis $\sigma_j^2 \le \sigma_i^2$ is required only for $j \in \mathcal{S}(z_{-i})$. Both the localized characterization [`one_mem_bestResponseSet_tfae`](Papers/arxiv_2506_18195/BestResponseNash.lean#L604-L611) and the global-maximum corollary [`one_mem_bestResponseSet_tfae_of_minimal_wisdom`](Papers/arxiv_2506_18195/BestResponseNash.lean#L656-L664) are formalized.

## Source & Attribution

- **Title**: *Wisdom of Crowds Through Myopic Self-Confidence Adaptation*
- **Author(s)**: Giacomo Como, Fabio Fagnani, Anton Proskurnikov
- **Copyright**: Copyright © 2025 Giacomo Como, Fabio Fagnani, Anton Proskurnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.18195v1 (`arXiv:2506.18195v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
