# Expressive Power of Implicit Models: Rich Equilibria and Test-Time Scaling

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Expressive Power of Implicit Models: Rich Equilibria and Test-Time Scaling*
- **Author(s)**: Jialin Liu, Lisang Ding, Stanley Osher, Wotao Yin
- **Copyright**: Copyright © 2026 Jialin Liu, Lisang Ding, Stanley Osher, Wotao Yin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.03638 (`arXiv:2510.03638v4`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All mathematical definitions, intermediate lemmas, propositions, theorems, and corollaries of
`arXiv:2510.03638v4` (Sections 1–2, Case Studies 1–3 in Sections 3.1–3.3, and the theoretical
Appendices A–E) are formalized inside `namespace Papers.arxiv_2510_03638` and verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and
zero open-conjecture hypotheses.

Case Study 4 (Section 3.4, empirical looped-transformer experiments on natural-language prompt
pairs), Section 4, and the training, experimental-detail, and discussion appendices (Appendices F–J,
with empirical setups in Appendices G, H, and I) report empirical measurements or contextual
remarks without mathematical theorems or proofs and are outside the scope of formalization.

Reusable tubular nearest-point projection differential calculus for $C^k$ embedded Euclidean
submanifolds of positive Federer reach ($C^1$ regularity of `Metric.nearestPointProj`, $C^2$
regularity of squared distance, orthogonal tangent/normal decomposition, symmetry, and Weingarten
curvature bounds) is developed in `PaperLib/Geometry/Euclidean/TubularProjection.lean`.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2510.03638v4`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 1–2.1: Picard iterates, 1-step Lipschitz bound, naive & `1/x` operators, Definition 2.1, Assumption 2.2, Definition 2.3 | `Papers/arxiv-2510.03638/Defs.lean` | `implicitIterate`, `lipschitzModulus_implicitIterate_one`, `tendsto_norm_implicitIterate_sub_div`, `naiveImplicitOp`, `IsLocallyLipschitzTarget`, `IsRegularImplicitOp`, `isRegularImplicitOp_iff_linearGrowth_and_pos_contraction`, `implicitFixedPoint`, `isRegularImplicitOp_recipEuclideanOp` |
| Sec. 2.2 & App. A.1: Lemma A.2, Lemma A.3, Theorem A.1, Theorem A.4, Theorem 2.4 (Sufficiency), `1/x` singular witness | `Papers/arxiv-2510.03638/Sufficiency.lean` | `singularSet`, `isClosed_singularSet`, `exists_lipschitzOnWith_and_bound_of_isCompact`, `exists_damping_of_isBounded`, `exists_damping_of_locallyLipschitzOn`, `adaptiveImplicitOp`, `exists_isRegularImplicitOp_of_locallyLipschitzOn`, `exists_isRegularImplicitOp_invEuclideanMap` |
| Sec. 2.2 & App. A.2, App. B: Theorem A.5, Theorem 2.5 (Necessity), sharp equivalence, `√|x|` non-realizability, Corollary B.1 (encoder–decoder) | `Papers/arxiv-2510.03638/Necessity.lean` | `closureImplicitOp`, `locallyLipschitzOn_implicitFixedPoint_of_isBounded`, `locallyLipschitzOn_implicitFixedPoint`, `existsUnique_fixedPt_and_locallyLipschitzOn`, `exists_isRegularImplicitOp_iff_locallyLipschitzOn`, `not_exists_isRegularImplicitOp_sqrtAbsEuclideanMap`, `locallyLipschitzOn_encoderDecoder_readout`, `exists_encoderDecoder_of_locallyLipschitzOn` |
| Sec. 3.1 & App. C.1: Reach-tube proximal residual, Theorem C.1, PGD & HQS implicit operators | `Papers/arxiv-2510.03638/ProximalManifold.lean` | `openReachTube`, `closedReachTube`, `proxManifold`, `proxResidual`, `proxManifold_isUniqueMin_of_mem_openReachTube`, `norm_proxResidual_sub_le_of_mem_openReachTube`, `pgdImplicitOp`, `hqsLinearStep_isUniqueMin`, `hqsImplicitOp` |
| Sec. 3.1 & App. C: Assumption 3.1, Definition 3.2, Theorem 3.3, Theorem 3.4, Corollary 3.5, unit-circle prior witness | `Papers/arxiv-2510.03638/InverseProblems.lean` | `IsBiLipschitzManifoldPrior`, `admissibleNoiseRadius`, `admissibleObsSet`, `thm_inverse_lip_1a`, `thm_inverse_lip_1b`, `cor_inverse_prob_1a`, `cor_inverse_prob_1b`, `isBiLipschitzManifoldPrior_unitCirclePrior`, `unitCirclePrior_regularImplicitModels` |
| Sec. 3.2 & App. D: Periodic zero-mean solenoidal spaces $\mathbb{H}, \mathbb{V}$ on $[0, 2\pi]^2$, Leray projector, vorticity & Biot–Savart recovery | `Papers/arxiv-2510.03638/PeriodicSolenoidal.lean` | `nsSpaceH`, `lerayProj`, `NsSpaceV`, `vorticity2D`, `norm_vorticity2D_eq`, `velocity_eq_of_vorticity2D` |
| Sec. 3.2 & App. D: Steady 2D Navier–Stokes Theorem 3.6, cell-average operators $\mathcal{R}_h, \mathcal{E}_h$, Corollary 3.7, periodic grid witness | `Papers/arxiv-2510.03638/NavierStokes.lean` | `nsTrilinear`, `IsPeriodicWeakSteadyNSSolution`, `nsForcingBall`, `nsSteadySolution`, `exists_smallData_steadyNS_and_dense_locallyLipschitz`, `CellPartition2D`, `cellRestrictionScalarCLM`, `cellLiftingVecCLM`, `nsDiscreteMap`, `locallyLipschitzOn_and_exists_regularImplicitOp_nsDiscreteMap`, `coro_ns_discrete`, `uniformTorusGrid`, `exists_nontrivial_solenoidal_in_nsDiscreteDomain` |
| App. E: Lemma E.3 (parametric NLP KKT strong regularity) & subspace-avoidance / matrix-rank perturbation lemmas | `Papers/arxiv-2510.03638/ParametricLP.lean` | `nlpGradY`, `nlpLagrangian`, `nlpLagrangianHessY`, `IsNLPKKTPoint`, `nlpActiveI1`, `nlpActiveI2`, `nlpActiveI3`, `lemma_lp_regular`, `exists_dist_lt_notMem_submodules`, `exists_close_fullRowRank` |
| App. E: Standard-form LP Optimal Basis Theorem, Theorem E.1 (regularity), Theorem E.2 (density), witness | `Papers/arxiv-2510.03638/StandardFormLP.lean` | `StdLPParam`, `stdLPFeasibleBoundedSet`, `IsStdLPBasis`, `IsStdLPOptimalBFS`, `stdLPRegularSet`, `stdLPSolutionMap`, `exists_optimal_bfs_complementary_dual`, `thm_lp_regular`, `thm_lp_dense`, `stdLPWitness_mem_regularSet` |
| Sec. 3.3 & App. E: General-form LP, shift/slack equivalence with standard form, parametric KKT formulation | `Papers/arxiv-2510.03638/GeneralFormLP.lean` | `RelOp`, `GenLPParam`, `IsGenLPFeasible`, `IsGenLPOptimal`, `genLPFeasibleBoundedSet`, `genLPSolutionMap`, `isGenLPFeasible_iff_stdLP`, `isGenLPOptimal_iff_stdLP`, `genLPRegularSet` |
| Sec. 3.3 & App. E: Theorem 3.8, Corollary 3.9, bipartite LP graph (`gnn-deq.tikz`) & implicit GNN encoder–decoder, witness | `Papers/arxiv-2510.03638/LinearProgramming.lean` | `thm_lp`, `coro_lp`, `lpBipartiteGraph`, `isBipartite_lpBipartiteGraph`, `coro_lp_encoderDecoder`, `genLPWitness_mem_regularSet` |
