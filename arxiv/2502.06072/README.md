# Lean 4 Formalization of `arXiv:2502.06072v6`

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of *Projection-based Lyapunov method for fully heterogeneous weakly-coupled MDPs* by Xiangcheng Zhang, Yige Hong, and Weina Wang (`arXiv:2502.06072v6`). All formalized definitions, lemmas, propositions, theorems, algorithms, and remark generalizations are proved cleanly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or unproven assumptions.

## Source & Attribution

- **Title**: *Projection-based Lyapunov method for fully heterogeneous weakly-coupled MDPs*
- **Author(s)**: Xiangcheng Zhang, Yige Hong, Weina Wang
- **Copyright**: Copyright © 2026 Xiangcheng Zhang, Yige Hong, Weina Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06072 (`arXiv:2502.06072v6`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Every mathematical definition, algorithm, assumption, lemma, proposition, theorem, and asymptotic generalization remark in `main.tex` and `Appendix.tex` (Sections 2–4 and Appendices B.2, C–I), together with a concrete heterogeneous 2-arm, 2-state, 2-action, 2-constraint domain witness jointly instantiating Assumption 1, Theorem 1, and Proposition 1.
- **Experimental plots**: Numerical experiment simulations and plots in Section 5 (`sec:experiments`) and Appendix B.1 (`app:exp_details`) are non-theorem empirical simulations outside the mathematical theorem formalization, while the baseline Expected-Reward-Ordered (ERC) policy defined in Appendix B.2 (`app:erc_details`) is formalized in `IDPolicy.lean`.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`Papers/arxiv_2502_06072.lean`](Papers/arxiv_2502_06072/) | Public root module exporting the full paper formalization |
| [`Basic.lean`](Papers/arxiv_2502_06072/Basic.lean) | `WCMDP`, policies, Ionescu–Tulcea `pathLaw`, average reward limits, fluid LP relaxation, Lemma `lem:lp upper bound` (Section 2, Appendix C) |
| [`IDReassignment.lean`](Papers/arxiv_2502_06072/IDReassignment.lean) | Single-arm optimal policy $\bar{\pi}_i^*$, active constraints $\mathcal{A}$, remaining budgets $\overline{C}_k^*(D)$, Algorithm 1 (`reassignIDs`), Lemma `lem:positiveC` (Section 3, Appendix D) |
| [`ReindexTransport.lean`](Papers/arxiv_2502_06072/ReindexTransport.lean) | Policy conjugation, `pathLaw_unreindex`, finite-horizon and optimal reward invariance under ID reassignment (Section 3) |
| [`Mixing.lean`](Papers/arxiv_2502_06072/Mixing.lean) | Operator $\infty$-norms, Assumption 1 (`IsUniformlyMixingUnichain`), Lemma `lem:cgamma`, finite-product Doob $L^2$ maximal inequality (Section 4, Appendix B.1) |
| [`SubsetLyapunov.lean`](Papers/arxiv_2502_06072/SubsetLyapunov.lean) | Subset Lyapunov function $h(\bm{x}, D)$, constants $L_h, C_h$, Lemma `lem:drift` (Appendix E, Appendix F.2) |
| [`IDSubsetLyapunov.lean`](Papers/arxiv_2502_06072/IDSubsetLyapunov.lean) | ID upper-envelope Lyapunov $h_{\mathrm{ID}}(\bm{x}, m)$, Lemma `lem:hID drift`, projection & coupling perturbation bounds (Appendix E, Appendix F.3) |
| [`IDPolicy.lean`](Papers/arxiv_2502_06072/IDPolicy.lean) | Ideal action distribution, conforming number $N_t^*$, Algorithm 2 (`idPolicyWithReassignment`), baseline `ercPolicy`, mixing reindex invariance (Section 3, Appendix B.2, Appendix G) |
| [`StateSigma.lean`](Papers/arxiv_2502_06072/StateSigma.lean) | State-indicator embedding, system-state $\sigma$-algebra $\sigma(\bm{X}_t)$, finite-pullback `condExp` (Appendices E, G, H) |
| [`ExecutionLaw.lean`](Papers/arxiv_2502_06072/ExecutionLaw.lean) | Coupled ideal/actual execution law `idExecLaw`, pushforward equivalence to `pathLaw`, Markov conditional expectations (Appendices E, G, H) |
| [`FocusSet.lean`](Papers/arxiv_2502_06072/FocusSet.lean) | Focus set $[Nm(\bm{x})]$, constants $K_{\mathrm{conf}}, K_{\mathrm{mono}}, K_{\mathrm{cov}}$, Lemmas `lem:majority_conformal`, `lem:focus set drift`, `lem:non-shrinking`, `lem:coverage` (Appendix G) |
| [`MainLyapunov.lean`](Papers/arxiv_2502_06072/MainLyapunov.lean) | Main Lyapunov function $V(\bm{x})$, drift rate $\rho_V$, constants $K_V, C_{\mathrm{ID}}, C_{\mathrm{finite}}$, Cesàro limit existence (Section 4, Appendix E, Appendix H) |
| [`OptimalityGap.lean`](Papers/arxiv_2502_06072/OptimalityGap.lean) | Lemma `lem:optimality gap`, Lemma `lem:drift-V`, **Theorem 1** (`thm:opt-gap-bound`) (Section 4, Appendices E & H) |
| [`FiniteTimeBound.lean`](Papers/arxiv_2502_06072/FiniteTimeBound.lean) | **Proposition 1** (`prop:finite-time-bound`), exact zero gap for vacuous budgets ($c_{\max} \le \alpha_{\min}$), explicit polynomial $O(K^5 \max\{r_{\max}, c_{\max}\}^7 \tau^4 / \alpha_{\min}^6)$ bound on $C_{\mathrm{ID}}$ (Section 4, Appendices H–I) |
| [`Generalization.lean`](Papers/arxiv_2502_06072/Generalization.lean) | Sub-WCMDP reduction, policy lifting, marginal path projection, and **Remark 1** asymptotic optimality with a $g(N)$ fraction of unbounded-mixing arms and $\tau = o(N^{1/8})$ (Section 4) |
| [`DomainWitness.lean`](Papers/arxiv_2502_06072/DomainWitness.lean) | Concrete heterogeneous 2-arm, 2-state, 2-action, 2-constraint WCMDP witness jointly satisfying LP optimality, Assumption 1, Theorem 1, and Proposition 1 |
