# Formalization of *Polynomial Optimization via Random Projection and Consensus* (`arXiv:2509.12859v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, conic and measure-theoretic duality theory,
subspace-projection properties, cone-dimension formulas, and analytical benchmark witnesses from
Etienne Buehrle and Christoph Stiller, *Polynomial Optimization via Random Projection and
Consensus* (`arXiv:2509.12859v1`, 2025).

## Source & Attribution

- **Title**: *Polynomial Optimization via Random Projection and Consensus*
- **Author(s)**: Etienne Buehrle, Christoph Stiller
- **Copyright**: Copyright © 2025 Etienne Buehrle, Christoph Stiller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.12859 (`arXiv:2509.12859v1`, version `arXiv:2509.12859v1`, submitted 2025-09-16); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, and theorems are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero
external theorem assumptions.

- **Formalized mathematical content**:
  - **Standard and projected consensus semidefinite programming** (Sections 2–3.1): standard primal
    and dual SDPs (`\eqref{eq:sdp}`, `\eqref{eq:sdp-dual}`), Fejér self-duality of the positive
    semidefinite cone, weak duality, Karush–Kuhn–Tucker complementary slackness, primal/dual Slater
    strong duality, congruence compression $X \mapsto U^\top X U$ and outer-product lift
    $S \mapsto U S U^\top$, forward positive semidefiniteness preservation, reverse indefiniteness
    witnesses ($v^\top X v < 0 \implies \exists U, \hat{v}$ with $U\hat{v} = v$ and
    $\hat{v}^\top U^\top X U \hat{v} < 0$), measure monotonicity of random subspace indefiniteness
    detection in projection rank $r$, unconditional closedness and mutual inner duality of the
    projected primal cone $\{X : \forall i,\, U_i^\top X U_i \succeq 0\}$ and outer-product dual
    cone $\{\sum_i U_i S_i U_i^\top : S_i \succeq 0\}$, consensus variable equivalence, and
    projected CSDP weak and Slater strong duality (`\eqref{eq:csdp}`, `\eqref{eq:csdp-dual}`).
  - **Sum-of-squares polynomial optimization and dual probability measures** (Sections 1.1, 4.1,
    Appendix A): bounded-degree, global, and quadratic-module SOS lower-bound programs
    (`\eqref{eq:pop}`), multivariate and univariate canonical monomial Gram representations
    (Footnote 1), dual Borel measure formulation (`\eqref{eq:pop-dual}`), weak duality, Putinar
    compact-box strong duality, almost-everywhere support concentration of optimal dual probability
    measures on global minimizers, projected Gram-SOS optimization over `projectedDualCone`, exact
    cone dimensions $\dim_{\mathbb{R}} \mathbb{S}^r = r(r+1)/2$ for all ten ranks in Table 1, and
    the bivariate degree-8 polynomial with four double zeros (`fourDoubleZerosPoly`), including its
    rank-1 ($-\infty$) versus rank-2 ($0$) projected SOS threshold.
  - **Polynomial optimal control and dual occupation measures** (Section 4.2, Appendix B): Bellman
    subsolution SOS programs (`\eqref{eq:poc}`), constant-shift invariance of $V \in \mathrm{SOS}(\mathcal{X})$
    on box-bounded state domains, continuous-time ODE trajectories $\dot{x} = f(x, u)$ and the
    chain-rule / Fundamental Theorem of Calculus lower bound $V(x_0) - V(x_T) \le \int_0^T c(x(t), u(t))\,dt$,
    the dual occupation-measure program under the distributional continuity equation
    $\nabla \cdot (f\mu) = \delta_{x_0} - \delta_{x_T}$, automatic vanishing of any state-SOS
    Lagrange multiplier measure, weak duality across all four primal SOS formulations, and an
    explicit continuous-time optimal control benchmark attaining exact strong duality and
    exhibiting the low-rank $-\infty$ versus finite recovery threshold.
- **Empirical evaluations outside formal theorem scope**:
  The numerical interior-point solver runs for $N = 100$ random subspace draws, external figure
  files (`figures/*.pdf`, not included in the arXiv LaTeX archive), and dataset-specific floating-
  point objective values (`-0.3` at $r = 3$ in Table 1, and `151.9`, `177.0`, `177.6` in Table 2
  for the traffic-roundabout cost function from external driving data) are empirical benchmarks
  rather than mathematical theorem statements.

## Section-to-Module Mapping

| Paper Section / Label | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 1.1 (`\eqref{eq:pop}`, Footnote 1) | SOS lower-bound POP and canonical monomial Gram matrix | `PolynomialOptimization.lean` (`popBoundedSOSFeasible`, `popBoundedSOSOptVal`, `popSOSOptVal`, `popQuadModOptVal`, `mem_popBoundedSOSFeasible_iff_exists_gramPoly`, `uniMonomialVec`, `uniGramPoly`, `exists_mem_psdCone_uniGramPoly_iff`) |
| Section 2 & 2.1 (`\eqref{eq:sdp}`, `\eqref{eq:sdp-dual}`) | Standard primal/dual SDP, self-duality, weak & Slater strong duality | `ProjectedSDP.lean` (`sdpPrimalObj`, `sdpDualObj`, `sdpPrimalFeasible`, `sdpPrimalOptVal`, `sdpDualPairFeasible`, `sdpDualOptVal`, `sdpDualOptVal_le_sdpPrimalOptVal`, `sdpDualOptVal_eq_sdpPrimalOptVal_of_primalSlater`) |
| Section 3 (`\eqref{eq:csdp}`) | Subspace compression $U^\top X U$, reverse indefiniteness witness, rank monotonicity, consensus SDP | `ProjectedSDP.lean` (`subspaceCompress`, `subspaceCompress_mem_psdCone`, `exists_subspaceCompress_indefinite_of_neg_quadForm`, `measure_indefiniteDetection_mono`, `projectedPrimalCone`, `csdpPrimalFeasible`, `csdpPrimalOptVal`, `mem_csdpPrimalFeasible_iff_consensus`) |
| Section 3.1 (`\eqref{eq:csdp-dual}`) | Outer-product dual cone $\sum_i U_i S_i U_i^\top$, cone closedness, mutual inner duality, CSDP duality | `ProjectedSDP.lean` (`subspaceLift`, `projectedDualCone`, `innerDual_projectedDualCone`, `innerDual_projectedPrimalCone`, `csdpDualPairFeasible`, `csdpDualOptVal`, `csdpDualOptVal_eq_csdpPrimalOptVal_of_primalSlater`) |
| Section 4.1 (`\ref{tab:pop}`) | Cone sizes $r(r+1)/2$, degree-8 four-double-zero POP, projected Gram-SOS rank threshold | `ProjectedSDP.lean` (`finrank_symmFrobenius`, `table1_cone_sizes`, `fin2_rankOne_unbounded_and_consensus_exact`), `PolynomialOptimization.lean` (`fourDoubleZerosPoly`, `totalDegree_fourDoubleZerosPoly`, `eval_fourDoubleZerosPoly_eq_zero_iff`, `posDef_hessian_fourDoubleZerosPoly`, `popBoundedSOSOptVal_fourDoubleZerosPoly`, `fourDoubleZeroMixture`), `OptimalControl.lean` (`projectedPopSOSOptVal`, `fourDoubleZerosPoly_projectedPopSOS_threshold`) |
| Section 4.2 (`\eqref{eq:poc}`, `\ref{tab:poc}`) | Bellman subsolution optimal control SDP, trajectories, projection threshold | `OptimalControl.lean` (`polyLieDeriv`, `pocObj`, `pocSOSOptVal`, `pocBoundedSOSOptVal`, `projectedPocSOSOptVal`, `pocQuadModOptVal`, `pocQuadModOptVal_eq_unconstrainedV_of_box_bounds`, `IsControlTrajectory`, `pocObj_le_trajectory_cost`, `pocBenchmark_strongDuality_and_projection_threshold`) |
| Appendix A (`\ref{sec:pop-dual}`, `\eqref{eq:pop-dual}`) | Dual Borel probability measure program, weak & box strong duality, minimizer support | `PolynomialOptimization.lean` (`measurePairing`, `popMeasureFeasible`, `popMeasureOptVal`, `mem_popMeasureFeasible_iff_isProbabilityMeasure`, `popSOSOptVal_le_popMeasureOptVal`, `popMeasureOptVal_eq_sInf_eval`, `measurePairing_eq_min_iff_ae_eq`, `popQuadModOptVal_eq_popMeasureOptVal_of_box_bounds`) |
| Appendix B (`\ref{sec:poc-dual}`) | Dual occupation-measure continuity program $\nabla \cdot (f\mu) = \delta_{x_0} - \delta_{x_T}$ and weak duality | `OptimalControl.lean` (`IsContinuityMeasure`, `pocMeasureFeasible`, `pocMeasureOptVal`, `eq_zero_of_poc_lagrangian_stationarity`, `occupationMeasure`, `occupationMeasure_mem_pocMeasureFeasible`, `pocSOSOptVal_le_pocMeasureOptVal`, `pocQuadModOptVal_le_pocMeasureOptVal`) |
