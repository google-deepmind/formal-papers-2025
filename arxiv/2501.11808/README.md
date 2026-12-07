# Distributed Saddle-Point Dynamics in Multilayer Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christian D. Rodríguez-Camargo, Andrés F. Urquijo-Rodríguez, and Eduardo Mojica-Nava, *Distributed Saddle-Point Dynamics in Multilayer Networks* (`arXiv:2501.11808v2`, `mainMultiplex.tex`).

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2501_11808` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`Papers/arxiv_2501_11808/NetworkTensors.lean`](Papers/arxiv_2501_11808/NetworkTensors.lean): canonical basis tensors (`singleBasisTensor`, `basis2`, `basis4`), all-ones tensors (`singleAllOnes`, `allOnes2`), single-layer and rank-4 multilayer adjacency tensors (`singleAdjacencyTensor`, `multilayerAdjacencyTensor`), strength/multistrength vs. degree/multidegree equivalences (`singleStrengthTensor_eq_singleDegreeTensor`, `multistrengthTensor_eq_multidegreeBasisTensor`), combinatorial Laplacian tensors (`singleLaplacianTensor`, `multilayerLaplacian`) bridged to `SimpleGraph.weightedLapMatrix`, positive semidefiniteness and kernel/range characterizations on connected undirected multilayer networks (`quadForm_multilayerLaplacian_nonneg`, `multilayerLaplacian_mulVec_eq_zero_iff`, `exists_multilayerLaplacian_mulVec_eq_of_dot_allOnes_eq_zero`), and continuous-time matrix-exponential diffusion ODEs (`hasDerivAt_singleDiffusionSol`, `hasDerivAt_multilayerDiffusionSol`).
- [`Papers/arxiv_2501_11808/SaddlePointLagrangian.lean`](Papers/arxiv_2501_11808/SaddlePointLagrangian.lean): primal and consensus-lifted convex optimization problems (`primalObjective`, `liftedObjective`, `primal_min_iff_consensus_lifted_min`), Assumption 1 (`HasLipschitzGrad`), primal optimality and existence/uniqueness (`isMinOn_primalObjective_iff_sum_deriv_eq_zero`, `exists_isMinOn_primalObjective_of_tendsto_cocompact`, `unique_isMinOn_primalObjective_of_strictConvex`), augmented tensor-Lagrangian (`augmentedLagrangian`, `IsSaddlePoint`), Lemma 1 (`lemma1_dual_shift`, `lemma1_primal_opt`, `lemma1_saddle_point_iff`, `lemma1_exists_saddle_point`, `lemma1_existsUnique_orthogonal_dual`), continuous-time primal-dual saddle-point dynamics (`primalRhs`, `dualRhs`, `IsSaddlePointTrajectory`, `isSaddlePointTrajectory_iff_componentwise`), and conservation of the dual average (`dualAverage_const`).
- [`Papers/arxiv_2501_11808/ConvergenceAnalysis.lean`](Papers/arxiv_2501_11808/ConvergenceAnalysis.lean): global existence and uniqueness of continuous-time saddle-point trajectories under Assumption 1 (`lipschitzWith_saddlePointVectorField`, `existsUnique_saddlePointTrajectory`), the quadratic Lyapunov function (`lyapunovFunction`) and its exact dissipation derivative (`hasDerivAt_lyapunovFunction`), and Theorem 1 (`theorem2_convergence`), proving global asymptotic convergence of every trajectory `(Y(t), Λ(t))` to `(x^\star U, \bar{\Lambda} + \mathrm{average}(\Lambda(0)) U)` via LaSalle's invariance principle.
- [`Papers/arxiv_2501_11808/ExamplesAndErrata.lean`](Papers/arxiv_2501_11808/ExamplesAndErrata.lean): Section V quadratic local cost family (`quadraticAgentCost`, `hasLipschitzGrad_quadraticAgentCost`, `isMinOn_primalObjective_quadraticAgentCost`, `theorem2_quadratic_convergence`), the 2-layer heterogeneous network (`twoLayerHeterogeneousNet`), the 2-layer multiplex network and its supra-Laplacian block specialization (`multiplexNetwork`, `multiplexLaplacian_apply_same_layer`, `multiplexLaplacian_apply_diff_layer`), and the constructive counterexample for the Appendix C gradient-sign misprint (`appendixC_plus_sign_diverges`).

## Paper-to-Lean Correspondence

| Paper Reference (`mainMultiplex.tex`) | Lean Declaration (`Papers.arxiv_2501_11808.*`) |
| --- | --- |
| Sec. II.A.1–II.B.1, Eqs. `(7)`–`(8)`, `(12)`–`(16)` & App. A | `singleAdjacencyTensor`, `singleStrengthTensor_eq_singleDegreeTensor`, `singleLaplacianTensor`, `hasDerivAt_singleDiffusionSol` |
| Sec. II.A.2–II.B.2, Eqs. `(9)`–`(11)`, `(17)`–`(20)` & App. A.1 | `NodeLayer`, `MultilayerNetwork`, `multilayerAdjacencyTensor`, `multistrengthTensor_eq_multidegreeBasisTensor`, `multilayerLaplacian`, `hasDerivAt_multilayerDiffusionSol` |
| Sec. III, Eqs. `(21)`–`(24)` | `primalObjective`, `liftedObjective`, `primal_min_iff_consensus_lifted_min` |
| Sec. III, `Assumption 1` (`mainMultiplex.tex:361`) | `HasLipschitzGrad` |
| Sec. IV, Eqs. `(25)`–`(29)` | `augmentedLagrangian`, `IsSaddlePoint`, `primalRhs`, `dualRhs`, `IsSaddlePointTrajectory` |
| Sec. IV, Lemma 1 (`mainMultiplex.tex:429`) | `lemma1_dual_shift`, `lemma1_primal_opt`, `lemma1_saddle_point_iff`, `lemma1_exists_saddle_point`, `lemma1_existsUnique_orthogonal_dual` |
| Sec. IV, Theorem 1 (`mainMultiplex.tex:449`) & App. B | `existsUnique_saddlePointTrajectory`, `lyapunovFunction`, `hasDerivAt_lyapunovFunction`, `theorem2_convergence` |
| Sec. V.A–C, Eq. `(30)` & Figs. 3, 8 | `quadraticAgentCost`, `theorem2_quadratic_convergence`, `twoLayerHeterogeneousNet`, `multiplexNetwork`, `multiplexLaplacian_apply_same_layer`, `multiplexLaplacian_apply_diff_layer` |
| App. C (`mainMultiplex.tex:740`) | `isSaddlePointTrajectory_iff_componentwise`, `appendixC_plus_sign_diverges` |

## Scope

- All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- In `theorem2_convergence`, the paper's standing connected undirected multilayer network assumptions, Assumption 1 (`HasLipschitzGrad`), existence of a primal minimizer `xstar`, and strict convexity (used in Appendix B, `mainMultiplex.tex:677`) are stated explicitly.
- Empirical simulation plots in Section V (Figs. 4, 6, 7, 9) are outside scope; the underlying quadratic cost model, heterogeneous two-layer topology, and multiplex supra-Laplacian reduction are formalized in `ExamplesAndErrata.lean`.

## Formalization Notes

1. **Contravariant diffusion contraction (`mainMultiplex.tex`, Sec. II.B.1–2, Eqs. `(12)`–`(15)` & `(17)`–`(20)`)**:
   - The combinatorial Laplacian tensors `singleLaplacianTensor` ($L^\alpha_\beta = (\sum_k w_{k\beta}) \delta^\alpha_\beta - w_{\alpha\beta}$) and `multilayerLaplacian` ($\mathcal{L}^{\alpha\tilde{\mu}}_{\beta\tilde{\nu}}$) have zero column sums (`sum_col_multilayerLaplacian_eq_zero`), so contracting the upper index with a covariant state vector ($L^\alpha_\beta x_\alpha$ and $\mathcal{L}^{\alpha\tilde{\mu}}_{\beta\tilde{\nu}} X_{\alpha\tilde{\mu}}$) corresponds to transpose matrix-vector multiplication $L^\mathsf{T} x$ and $\mathcal{L}^\mathsf{T} X$.
   - Accordingly, `singleDiffusionSol` / `hasDerivAt_singleDiffusionSol` and `multilayerDiffusionSol` / `hasDerivAt_multilayerDiffusionSol` use `(singleLaplacianTensor w)ᵀ` and `(multilayerLaplacian net)ᵀ`, which preserve constant equilibria (`singleLaplacianTensor_transpose_mulVec_allOnes`, `multilayerLaplacian_transpose_mulVec_allOnes`) even for asymmetric/directed weights and coincide with `L *ᵥ x` on undirected/symmetric networks.

2. **Gradient sign in the explicit componentwise primal ODE (`mainMultiplex.tex`, Appendix C, line `740`)**:
   - **Compiled statement in `arXiv:2501.11808v2`**: Equation `(28)` (`mainMultiplex.tex:414-416`) writes the primal saddle-point dynamics with a minus sign in front of the objective gradient:
     $$\dot{Y}_{\beta\tilde{\nu}}(t) = -\frac{\partial \tilde{f}(Y)}{\partial Y^{\beta\tilde{\nu}}} - \mathcal{L}^{\alpha\tilde{\mu}}_{\beta\tilde{\nu}} Y_{\alpha\tilde{\mu}}(t) - \mathcal{L}^{\alpha\tilde{\mu}}_{\beta\tilde{\nu}} \Lambda_{\alpha\tilde{\mu}}(t),$$
     and Appendix C (`mainMultiplex.tex:723`) expands $\frac{\partial \tilde{f}(Y)}{\partial Y^{\beta\tilde{\nu}}} = \sum_{\tilde{h},\tilde{k}} \sum_{i,j} \frac{\partial f_{j\tilde{k}}}{\partial y_{i\tilde{h}}} e_\beta(i) e_{\tilde{\nu}}(\tilde{h})$. However, when substituting this expression into Equation `(28)` at `mainMultiplex.tex:740`, the leading minus sign is omitted, printing $+\sum_{\tilde{k}=1}^M \sum_{j=1}^{N(M)} \frac{\partial f_{j\tilde{k}}}{\partial y_{i\tilde{h}}}$ instead of $-\sum_{\tilde{k}=1}^M \sum_{j=1}^{N(M)} \frac{\partial f_{j\tilde{k}}}{\partial y_{i\tilde{h}}}$.
   - **Counterexample (`Papers.arxiv_2501_11808.appendixC_plus_sign_diverges` in [`ExamplesAndErrata.lean`](Papers/arxiv_2501_11808/ExamplesAndErrata.lean))**: On the connected undirected single-layer, single-node network `oneNodeNet` ($\mathcal{L} = 0$) with the strongly convex, Lipschitz-gradient quadratic cost $f(y) = \frac{1}{2} y^2$ (unique primal minimizer $x^\star = 0$ and unique zero-mean saddle point $(Y^\star, \Lambda^\star) = (0, 0)$), the curve $(y(t), \lambda(t)) = (e^t, 0)$ solves the printed Appendix C equation $\dot{y}(t) = +f'(y(t)) = y(t)$ for all $t \in \mathbb{R}$, and $y(t) \to +\infty$ as $t \to +\infty$ rather than converging to $x^\star = 0$.
   - **Repair (`Papers.arxiv_2501_11808.isSaddlePointTrajectory_iff_componentwise` in [`SaddlePointLagrangian.lean`](Papers/arxiv_2501_11808/SaddlePointLagrangian.lean))**: Retaining the minus sign $-\sum_{\tilde{k}, j} \frac{\partial f_{j\tilde{k}}}{\partial y_{i\tilde{h}}}$ from Equation `(28)` restores the exact equivalence between the tensor ODE and its componentwise form (yielding $y(t) = e^{-t} \to 0$ on `oneNodeNet`).

## Source & Attribution

- **Title**: *Distributed Saddle-Point Dynamics in Multilayer Networks*
- **Author(s)**: Christian D. Rodríguez-Camargo, Andrés F. Urquijo-Rodríguez, Eduardo Mojica-Nava
- **Copyright**: Copyright © 2025 Christian D. Rodríguez-Camargo, Andrés F. Urquijo-Rodríguez, Eduardo Mojica-Nava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.11808 (`arXiv:2501.11808`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
