# Formal Verification of Markov Processes with Learned Parameters (`arXiv:2501.15767v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical theory from:

> Muhammad Maaz and Timothy C. Y. Chan,
> *Formal Verification of Markov Processes with Learned Parameters*,
> `arXiv:2501.15767v2` (2025), https://arxiv.org/abs/2501.15767.

## Source & Attribution

- **Title**: *Formal Verification of Markov Processes with Learned Parameters*
- **Author(s)**: Muhammad Maaz, Timothy C. Y. Chan
- **Copyright**: Copyright © 2025 Muhammad Maaz, Timothy C. Y. Chan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15767 (`arXiv:2501.15767v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, lemmas, theorems, corollaries, worked examples, and algorithmic
optimality/feasibility preservation guarantees from `arXiv:2501.15767v2` are formalized inside
`namespace Papers.arxiv_2501_15767` on canonical shared carriers (`Matrix.rowStochastic`,
`Convexity.StdSimplex`, `TauCeti.IsConvexPolyhedron`, `NumericalAnalysis.RealInterval`,
`NumericalAnalysis.IntervalMatrix`, and
`PaperLib.NumericalAnalysis.IntervalArithmetic.IntervalMatrix.GaussSeidel`), together with exact
counterexamples and repaired theorems for three source-statement discrepancies documented under
`## Formalization Notes`:

* **Section 3 & Appendix A Definitions (`Papers/arxiv_2501_15767/Defs.lean`)**:
  * Finite-state discrete-time Markov chains, Markov reward processes, absorbing and transient
    states, and full-chain transient/target partition restrictions (`IsSubstochasticVec`,
    `IsUniformStrictlyRowSubstochastic`, `IsRectRowSubstochastic`, `IsAbsorbingState`,
    `IsTransientState`, `transientSubmatrix`, `targetTransitionMatrix`, `transientInitVec`).
  * Core verification quantities (`reachabilityValueVec`, `reachabilityProb`,
    `hittingTimeValueVec`, `expectedHittingTime`, `discountedValueVec`, `discountedReward`,
    `discountedRewardSeries`).
  * Matrix vectorization (`vecMatrix`, `unvecMatrix`, `vecMatrixEquiv`, `vecMatrixLinearEquiv`),
    multi-model concatenation (`concatModelOutputs`), MILP-representable sets and functions on
    `TauCeti.IsConvexPolyhedron` (`IsMILPRepresentableSet`, `IsMILPRepresentableFun`), and bilinear
    optimization and `EReal`-window feasibility programs (`DiscountedRewardProgram`,
    `ReachabilityProgram`, `HittingTimeProgram` and their assignments and feasibility predicates).
* **Section 3, Section 3.1 & Appendix A Theory (`Papers/arxiv_2501_15767/Formulation.lean`)**:
  * Full-chain transient/target decomposition, Perron-root `< 1` reachability conditions
    (`perronRoot_transientSubmatrix_lt_one_of_tendsto_zero`,
    `perronRoot_transientSubmatrix_lt_one_of_reaches`), hitting-time step-weighted absorption
    series (`hasSum_step_mul_prob_eq_expectedHittingTime`), Neumann series expansions and
    Bellman fixed-point equivalences (`hasSum_reachabilityProb`, `hasSum_expectedHittingTime`,
    `hasSum_discountedReward`, `discountedRewardSeries_eq_discountedReward`,
    `reachability_bellman_iff`, `hittingTime_bellman_iff`, `discounted_bellman_iff`).
  * MILP-representability closures (`IsPiecewiseAffineOnPolyhedra`, `isMILPRepresentableFun_relu`,
    `IsPiecewiseAffineOnPolyhedra.comp`, `isMILPRepresentableFun_twoLayerReLU`,
    `isMILPRepresentableFun_concatModelOutputs`, `IsMILPRepresentableSet.isClosed`) and structural
    MILP decompositions (`isMILPRepresentableSet_thetaSubproblem`,
    `isMILPRepresentableSet_discountedRewardLinearPart`,
    `isMILPRepresentableSet_reachabilityLinearPart_uniform`,
    `isMILPRepresentableSet_hittingTimeLinearPart_uniform`,
    `not_isMILPRepresentableSet_strictRowSubstochastic`).
* **Appendix E & Appendix F.3 (`Papers/arxiv_2501_15767/SpecialCases.lean`)**:
  * All six fixed-parameter algebraic reductions from Table 2 (`\label{tab:special_cases}`,
    `fixedPiObjectiveLinearMap`, `fixedPBellmanResidualLinearMap`, `bellmanBilinearMap`,
    `specialCase_fixedPi_decomposition`, `specialCase_fixedP_linear`, `specialCase_fixedR_residual`,
    `specialCase_fixedPiP_linear`, `specialCase_fixedPiR_decomposition`,
    `fixedPRReducedObjectiveLinearMap`, `specialCase_fixedPR_reduction`).
  * Non-degenerate `Fin 2` concrete joint-hypothesis witnesses for discounted reward (following
    Appendix F.3), reachability, and expected hitting time (`exampleDiscountedReward_witness`,
    `exampleReachability_witness`, `exampleHittingTime_witness`).
* **Section 4 & Appendices B, D (`Papers/arxiv_2501_15767/BoundPropagation.lean`)**:
  * Lemma 4.1: exact componentwise affine bound propagation
    `affineLowerBound`, `affineUpperBound`, attainment/sharpness over parameter boxes, and
    `affineIntervalBound`.
  * Lemma 4.2: nonnegativity, `[0, 1/(1-λ)]` entry bounds, and
    exact `1/(1-λ)` row sums of `(I - λ P)⁻¹` (`inverse_bounds_of_mem_rowStochastic`).
  * Lemma 4.3: initial discounted value-vector bounds
    (`v_bounds_of_mem_rowStochastic`, `v_bounds_of_bellman_eq`).
  * Appendix D Lemma D.1 (`strictlyRowSubstochastic_resolvent_bounds`), Corollaries D.2–D.3 in
    all valid forms (`_maxRowSum`, `_uniform`, `_upperMatrix`), program-level propagated enclosures,
    and full-program tight-box counterexamples when `maxRowSum QMax > 1`.
* **Sections 4.1–4.2 & Appendices B, C, D (`Papers/arxiv_2501_15767/IntervalGaussSeidel.lean`)**:
  * Zero-division freedom for `(I - λ P)` and clamped `(I - Q)` (`diag_lo_pos_oneSub_smul`,
    `diag_lo_pos_oneSub_clamped`), weak and nonsingular interval M-matrix spectral
    characterizations for Theorem 4.4 and Corollary D.4 (`isWeakIntervalMMatrix_oneSub_smul_iff`,
    `isIntervalMMatrix_oneSub_smul_iff`, `isWeakIntervalMMatrix_oneSub_iff`,
    `isIntervalMMatrix_oneSub_iff`), boundary singular counterexamples, and exact hull and
    Gauss-Seidel convergence theorems (`isSolutionHull_oneSub_smul`, `tendsto_gaussSeidelIter_*`).
  * Example 4.5 (`example45_first_case_not_isIntervalMMatrix`,
    `example45_second_case_isIntervalMMatrix_and_hull`, `example45_printed_bounds_discrepancy`).
  * Algorithm 1 and Appendix D.2: feasibility, `EReal`-window feasibility,
    and global objective-set invariance under bound propagation and `k`-sweep interval Gauss-Seidel
    tightening for discounted reward, reachability, and hitting time
    (`isPropagatedDiscountedRewardFeasible_iff`, `propagatedDiscountedReward_objectiveSet_eq`,
    `isPropagatedReachabilityFeasible_iff`, `propagatedReachability_objectiveSet_eq`,
    `isPropagatedHittingTimeFeasible_iff`, `propagatedHittingTime_objectiveSet_eq`).

Empirical runtime benchmarks and the Python/Gurobi software package descriptions (Sections 5–7 and
Appendices F.1–F.2, G) contain no additional mathematical theorems beyond the supported MILP model
classes and concrete two-state witnesses formalized in `Formulation.lean` and `SpecialCases.lean`.

## Formalization Notes

Three statement/numerical discrepancies in `main.tex`
(`arXiv:2501.15767v2`) are formalized collegially alongside concrete counterexamples on genuine
Markov matrices and programs satisfying every standing hypothesis of the paper:

1. **Maximum Row-Sum Parameter $\alpha$ in Appendix D, Corollaries D.2 and D.3
   (`main.tex:681-710`, `arXiv:2501.15767v2`)**:
   In Lemma D.1 (`main.tex:671`), $\alpha = \max_i \sum_j Q_{ij} < 1$ is the maximum row sum of
   $\mat{Q}$ (so `main.tex:679` notes $\alpha < 1$). Corollaries D.2 (`main.tex:681-698`) and D.3
   (`main.tex:700-710`) instead write $\alpha = \max_i \sum_j Q_{ij}^{\max}$ while still calling
   $\alpha$ *"the maximum row sum of $\mat{Q}$"*. Under the elementwise bounds
   $0 \le Q_{ij}^{\min} \le Q_{ij} \le Q_{ij}^{\max} < 1$ of Appendix A.2–A.3
   (`main.tex:535-540, 581-584`), the row sums of $\mat{Q}^{\max}$ can exceed $1$, making
   $\frac{1}{1 - \alpha} < 0$ while the true value vector is positive (e.g., for $Q_{ij} = 1/4$,
   $Q_{ij}^{\max} = 3/4$, $R_{i,0} = 1/2$, we get $\alpha_{\max} = 3/2 > 1$ with hitting time
   $v_0 = 2 > -2$ and reachability $v_0 = 1 > -1$, and in tight-box affine programs we get
   $\alpha_{\max} = 11/8 > 1$ with $1/(1 - \alpha_{\max}) = -8/3$). As noted on `main.tex:711`
   (which uses a uniform row-sum offset $\sum_j Q_{ij} \le 1 - \epsilon$, default $\epsilon = 10^{-6}$),
   using a uniform row-sum bound $\sum_j Q_{ij} \le \alpha < 1$, the exact maximum row sum
   $\alpha = \max_i \sum_j Q_{ij} < 1$, or adding $\max_i \sum_j Q_{ij}^{\max} < 1$ restores the
   inequality. We prove all three valid forms (`reachability_v_bounds_maxRowSum`,
   `reachability_v_bounds_uniform`, `reachability_v_bounds_upperMatrix`, and their hitting-time
   counterparts) together with matrix-level and full-program tight-box counterexamples.
2. **Spectral-Radius Boundary in Section 4.1 Theorem 4.4 (`main.tex:302-307, 632-636`,
   `arXiv:2501.15767v2`) and Appendix D Corollary D.4 (`main.tex:715-720`, `arXiv:2501.15767v2`)**:
   Line 302 defines an interval M-matrix $[\mat{M}^{\min}, \mat{M}^{\max}]$ to require
   $\mat{M}^{\min}$ to be a **(non-singular)** real M-matrix and $\mat{M}^{\max}$ a Z-matrix
   (following Neumaier 1984). Theorem 4.4 and Corollary D.4 state the weak inequality
   $\rho(\mat{P}^{\max}) \le 1/\lambda$ (respectively $\rho(\mat{Q}^{\max}) \le 1$), matching the
   general (possibly singular) M-matrix condition quoted on `main.tex:635` (while `main.tex:309, 357`
   apply the strict inequality). At the boundary $\rho(\mat{P}^{\max}) = 1/\lambda$ (respectively
   $\rho(\mat{Q}^{\max}) = 1$), $\mat{I} - \lambda \mat{P}^{\max}$ (respectively
   $\mat{I} - \mat{Q}^{\max}$) is a singular M-matrix with determinant $0$ (e.g., $\lambda = 1/2$,
   $P = \frac{1}{2}\mathbf{1}\mathbf{1}^\top$, $P^{\max} = \mathbf{1}\mathbf{1}^\top$; or
   $Q = \frac{1}{4}\mathbf{1}\mathbf{1}^\top$, $Q^{\max} = \frac{1}{2}\mathbf{1}\mathbf{1}^\top$).
   We formalize both the weak characterization (`isWeakIntervalMMatrix_oneSub_smul_iff`,
   `isWeakIntervalMMatrix_oneSub_iff`) and the strict nonsingular characterization
   (`isIntervalMMatrix_oneSub_smul_iff`, `isIntervalMMatrix_oneSub_iff`), together with `Fin 2`
   boundary counterexamples.
3. **Printed Numerical Bounds in Section 4.1 Example 4.5 (`main.tex:311-358`, `arXiv:2501.15767v2`)**:
   For $\lambda = 0.97$ and $\mat{r} \in [[0, 100], [0, 100]]$, Lemma 4.3 yields initial bounds
   $[0, \frac{10000}{3}] \approx [0, 3333.33]$ rather than the printed $[0, 6666.67]$, and taking
   $\mat{r} = \mat{0}$ shows $\mat{0}$ belongs to the linear solution set for both cases, so the
   exact solution-hull lower bound is $0$ rather than the printed positive lower bounds
   ($39.36 / 39.37$ and $104.50$); in the second case the exact solution hull is
   $([0, 90300000/33589], [0, 70900000/33589])^\top \approx ([0, 2688.38], [0, 2110.81])^\top$
   rather than $([39.37, 4694.80], [104.50, 3746.86])^\top$. The qualitative interval M-matrix
   claims of Example 4.5 ($\rho(\mat{P}^{\max,1}) > 1/\lambda$ in the first case and
   $\rho(\mat{P}^{\max,2}) < 1 < 1/\lambda$ in the second) hold verbatim and are formalized in
   `example45_first_case_not_isIntervalMMatrix` and
   `example45_second_case_isIntervalMMatrix_and_hull`, while `example45_printed_bounds_discrepancy`
   records the exact numerical bounds.

### Summary of Counterexamples and Repaired Theorems

* **Appendix D, Corollaries D.2–D.3 (`main.tex:681-710`, `arXiv:2501.15767v2`)** under the literal
  formula $\alpha = \max_i \sum_j Q_{ij}^{\max}$ without $\max_i \sum_j Q_{ij}^{\max} < 1$:
  counterexamples formalized in
  `Papers.arxiv_2501_15767.exists_strictlyRowSubstochastic_maxRowSum_upper_gt_one_counterexample`,
  `Papers.arxiv_2501_15767.exists_reachabilityProgram_tight_box_maxRowSum_upper_gt_one_counterexample`,
  and `Papers.arxiv_2501_15767.exists_hittingTimeProgram_tight_box_maxRowSum_upper_gt_one_counterexample`,
  with repaired theorems `_maxRowSum`, `_uniform`, and `_upperMatrix` proved unconditionally.
* **Section 4.1 Theorem 4.4 (`main.tex:304-307`, `arXiv:2501.15767v2`) and Appendix D Corollary D.4
  (`main.tex:715-717`, `arXiv:2501.15767v2`)** at the equality boundary $\rho(\mat{P}^{\max}) = 1/\lambda$
  and $\rho(\mat{Q}^{\max}) = 1$ for nonsingular `IsIntervalMMatrix`: counterexamples formalized in
  `Papers.arxiv_2501_15767.exists_rowStochastic_perronRoot_eq_inv_lam_not_isIntervalMMatrix` and
  `Papers.arxiv_2501_15767.exists_strictlyRowSubstochastic_perronRoot_eq_one_not_isIntervalMMatrix`,
  with both `IsWeakIntervalMMatrix` and `IsIntervalMMatrix` equivalences proved.
* **Section 4.1 Example 4.5 (`main.tex:311-358`, `arXiv:2501.15767v2`)**: printed initial and
  lower bounds vs. exact Lemma 4.3 and solution hull formalized in
  `Papers.arxiv_2501_15767.example45_printed_bounds_discrepancy` and
  `Papers.arxiv_2501_15767.example45_second_case_isIntervalMMatrix_and_hull`.

All downstream results in Section 4.1–4.2 and Appendix D.2 are formalized and proved on the sharp
repaired statements.

## Section-to-Module Mapping

| Paper Section | Content | Lean 4 Module |
| :--- | :--- | :--- |
| Section 3, Section 3.1, Appendix A | Predicates, partitions, core quantities, vectorization, multi-model concat, MILP defs, bilinear optimization and `EReal`-window feasibility programs | `Papers/arxiv_2501_15767/Defs.lean` |
| Section 3, Definitions 3.1–3.3, Section 3.1, Appendix A | Full-chain restrictions, Neumann series, Bellman equivalences, MILP-representability closures (`IsPiecewiseAffineOnPolyhedra`, ReLU), structural decompositions | `Papers/arxiv_2501_15767/Formulation.lean` |
| Appendix E (`\label{sec:app:special_cases}`, Table 2) & Appendix F.3 | Six fixed-parameter special cases and non-degenerate `Fin 2` witnesses for all three programs | `Papers/arxiv_2501_15767/SpecialCases.lean` |
| Section 4, Lemmas 4.1–4.3, Appendix B & Appendix D Lemma D.1, Corollaries D.2–D.3 | Affine bound propagation, discounted and strictly row-substochastic resolvent bounds, initial value bounds, program enclosures, and tight-box counterexamples | `Papers/arxiv_2501_15767/BoundPropagation.lean` |
| Section 4.1 (`\label{subsec:tightening_bounds}`, Example 4.5), Section 4.2, Appendix B, C, D.2 & Corollary D.4 | Zero-division freedom, weak & nonsingular interval M-matrix criteria, boundary counterexamples, exact hull convergence, Example 4.5, and Algorithm 1 optimality/feasibility invariance | `Papers/arxiv_2501_15767/IntervalGaussSeidel.lean` |
| Umbrella | Top-level paper entry point | `Papers/arxiv_2501_15767.lean` |
