# LMask: Learn to Solve Constrained Routing Problems with Lazy Masking

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, algorithms, and theoretical guarantees in Tianyou Li, Haijun Zou, Jiayuan Wu, and Zaiwen Wen, *LMask: Learn to Solve Constrained Routing Problems with Lazy Masking* (`arXiv:2505.17938`, ICLR 2026 camera-ready LaTeX source `camera_ready.tex`).

## Formalization Notes

Reference source: `camera_ready.tex` (`arXiv:2505.17938`, ICLR 2026 camera-ready source, dated 2026-04-03).

### 1. Missing `1/\lambda` factor on `-f^*(\mathcal{P})` in `eq:KLmin`

- **Source location**: Section 2.2, `camera_ready.tex`, lines 271 and 274.
- **Source statement**: For a feasible policy distribution $p_\theta$ supported on $C$ and constrained Gibbs distribution
  $$q_\lambda(\pi; \mathcal{P}) = \frac{1}{Z_\lambda} \exp\!\left(-\frac{f(\pi; \mathcal{P}) - f^*(\mathcal{P})}{\lambda}\right) \mathbf{1}_C(\pi),$$
  equation `eq:KLmin` writes
  $$\mathrm{KL}(p_\theta \parallel q_\lambda) = \mathbb{E}_{p_\theta}[\log p_\theta] + \frac{1}{\lambda}\mathbb{E}_{p_\theta}[f(\pi; \mathcal{P})] + \log Z_\lambda - f^*(\mathcal{P}),$$
  and line 274 correspondingly refers to dropping `(\log Z_\lambda - f^*(\mathcal{P}))` before multiplying by $\lambda$.
- **Note**: Expanding $-\log q_\lambda(\pi; \mathcal{P}) = \log Z_\lambda + (f(\pi; \mathcal{P}) - f^*(\mathcal{P})) / \lambda$ yields the constant term $-f^*(\mathcal{P}) / \lambda$ rather than $-f^*(\mathcal{P})$ (which becomes $-f^*(\mathcal{P})$ only after multiplying the entire identity by $\lambda$ to form $L(\theta; \mathcal{P})$). Whenever $f^*(\mathcal{P}) \neq 0$ and $\lambda \neq 1$, the unscaled right-hand side differs from $\mathrm{KL}(p_\theta \parallel q_\lambda)$ by $f^*(\mathcal{P}) (1/\lambda - 1)$. The subsequent loss function $L(\theta; \mathcal{P}) = \mathbb{E}_{p_\theta}[f] + \lambda \mathbb{E}_{p_\theta}[\log p_\theta]$ and all downstream results (Proposition 4.1, Theorem 4.3) are unaffected.
- **Lean counterexample**: `Papers.arxiv_2505_17938.errata_eq_KLmin_counterexample` in `Papers/arxiv_2505_17938/Errata.lean` instantiates the 3-node Euclidean TSPTW instance `tsptwDilemmaInstance` (`f^* = 4`, `Z_2 = 1`) at `\lambda = 2` with `p = q_2`, where `KL(p \parallel q_2) = 0` while the unscaled right-hand side equals `-2`.
- **Formalized statement**: `Papers.arxiv_2505_17938.RoutingProblem.discreteKLDiv_gibbsDist` (and its `\lambda`-scaled form `RoutingProblem.mul_discreteKLDiv_gibbsDist`) in `Papers/arxiv_2505_17938/Basic.lean`.

## Source & Attribution

- **Title**: *LMask: Learn to Solve Constrained Routing Problems with Lazy Masking*
- **Author(s)**: Tianyou Li, Haijun Zou, Jiayuan Wu, Zaiwen Wen
- **Copyright**: Copyright © 2026 Tianyou Li, Haijun Zou, Jiayuan Wu, Zaiwen Wen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.17938 (`arXiv:2505.17938v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, propositions, and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Formalized mathematical content**: The unified constrained routing formulation (Section 2.1), constrained Gibbs distribution and zero-temperature convergence (Section 2.2), repaired KL divergence expansion and entropy-regularized loss (Section 2.2), exact-mask auto-regressive model (Section 3.1), LazyMask backtracking decoding algorithm for unbounded and finite budgets (Section 3.2), Refinement Intensity Embedding features (Section 3.3, Appendix C.3), `\ell_1` penalty formulation and policy gradient identity with baseline (Section 3.4, Appendix B), Proposition 4.1 (`thm:feasi`), Assumption 4.2 (`asm:KLbound`), Theorem 4.3 (`thm:probmodel`), Euclidean TSPTW and TSPDL formulations (Appendix A.1), TSPTW feasibility dilemma (Appendix A.2), SSL/TSL lookahead overestimation validity (Appendix E.2), hard TSPTW generation feasibility (Appendix E.1.1), and the TSPDL draft-limit sorting feasibility characterization of Rakke et al. (2012) (`prop:tspdl-feasiblity`, Appendix E.1.2).
- **Excluded empirical / engineering sections**: Experimental benchmark evaluations, runtime tables, hyperparameter schedules, and neural transformer weight-architecture descriptions (Section 5, Appendix C.1–C.2, Appendix E.3–H) contain no mathematical theorems and are out of scope.
- **Statement discrepancy noted**: One scaling typo in the intermediate KL expansion (`eq:KLmin`, Section 2.2) is documented with a compiling TSPTW counterexample and amended identity in `## Formalization Notes`.

## Module Map

| Paper section / item | Module (`Papers.arxiv_2505_17938.*`) | Key declarations |
|:--- |:--- |:--- |
| §2.1 Unified routing formulation (`eq:route`), §2.2 Gibbs distribution & zero-temperature limit, KL expansion (`eq:KLmin`), §3.1 Constrained auto-regressive model (`eq:auto`) | `Basic` | `RoutingProblem`, `feasibleSet`, `optVal`, `optSet`, `suboptGap`, `potentialSet`, `targetDist`, `gibbsDist`, `tendsto_gibbsDist_nhdsWithin_zero`, `discreteKLDiv_gibbsDist`, `entropyRegLoss`, `maskedSoftmax`, `autoRegDist`, `autoRegDist_exactMaskedCond_pos_iff` |
| §3.2 LazyMask algorithm (`alg:lazy`), §4.1 & Appendix D.1 Proposition 4.1 (`thm:feasi`) | `LazyMask` | `IsValidOverestimator`, `stackPotential`, `lazyMaskPMF`, `lazyMaskPMF_feasible_of_mem_support`, `lazyMaskPMF_pos_of_feasible`, `proposition_lazyMask_validity`, `lazyMaskBoundedPMF`, `lazyMaskBoundedPMF_bijective_of_mem_support` |
| §4.2 & Appendix D.2 Assumption 4.2 (`asm:KLbound`), Theorem 4.3 (`thm:probmodel`) | `ProbabilisticModel` | `klDiv_toPMF_toMeasure_eq_ofReal_discreteKLDiv`, `tvDistVec_le_sqrt_half_discreteKLDiv`, `markov_finite`, `gibbs_tail_le_expected_gap_div_max`, `antitoneOn_mul_exp_neg_div`, `gibbs_expected_gap_le`, `KLApproxAssumption`, `probmodel_bound_single`, `theorem_probmodel`, `theorem_probmodel_toMeasure_real` |
| §3.3 RIE (Appendix C.3), §3.4 `\ell_1` penalty (Appendix B.1), Policy gradient (Appendix B.2, `eq:l1-penalty`) | `Training` | `RoutingProblem.l1Penalty`, `l1Penalty_eq_obj_iff`, `rieLocalFeature`, `rieGlobalFeature`, `rieFeature`, `rieFeature_forward_ne_backtracked`, `hasFDerivAt_entropyRegObjective_on`, `hasFDerivAt_entropyRegObjective`, `RoutingProblem.hasFDerivAt_penalizedEntropyLoss`, `expectation_mcPolicyGrad_eq`, `sum_sample_sub_sharedBaseline_eq_zero` |
| Appendix A.1 TSPTW (Eq. 4), Appendix A.2 Feasibility dilemma, Appendix E.1.1 Hard generation, Appendix E.2 TSPTW SSL/TSL | `TSPTW` | `TSPTWProblem`, `serviceTime`, `toRoutingProblem`, `tsptwSSL`, `tsptwTSL`, `isValidOverestimator_tsptwSSL`, `isValidOverestimator_tsptwTSL`, `tsptw_lazyMask_ssl_valid`, `tsptw_lazyMask_tsl_valid`, `mem_feasibleSet_of_cumulativeDuration_windows`, `tsptwDilemmaInstance`, `tsptwDilemmaInstance_ssl_strict_overestimator` |
| Appendix A.1 TSPDL (Eq. 5), Appendix E.1.2 Rakke et al. Proposition (`prop:tspdl-feasiblity`), Appendix E.2 TSPDL SSL/TSL, Joint non-vacuity witness | `TSPDL` | `TSPDLProblem`, `accumLoad`, `toRoutingProblem`, `tspdl_feasible_iff_sorted`, `tspdlSSL`, `tspdlTSL`, `isValidOverestimator_tspdlSSL`, `isValidOverestimator_tspdlTSL`, `tspdl_lazyMask_ssl_valid`, `tspdl_lazyMask_tsl_valid`, `tspdlThreePort`, `tspdlThreePort_theorem_probmodel_unif`, `tspdlThreePort_hasFDerivAt_penalizedEntropyLoss` |
| §2.2 Statement discrepancy witness (`eq:KLmin`) | `Errata` | `tsptwDilemmaInstance_optVal`, `tsptwDilemmaInstance_gibbsPartition`, `errata_eq_KLmin_counterexample` |
