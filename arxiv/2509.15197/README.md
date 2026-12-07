# Consistent Causal Discovery with Equal Error Variances: A Least-Squares Perspective (`arXiv:2509.15197v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Anamitra Chaudhuri, Yang Ni, and Anirban Bhattacharya, *"Consistent Bayesian causal discovery for structural equation models with equal error variances"* (`arXiv:2509.15197v2`, 2026-03-23 revision / 2026-03-25 update), derived from `uai2026-template.tex`.

## Scope & Verification Status

All compiled definitions, constructions, intermediate lemmas, theorems, and proofs in `uai2026-template.tex` (Sections 2–4 and Appendix) are formalized inside `namespace Papers.arxiv_2509_15197` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2509_15197.lean`](Papers/arxiv_2509_15197/): top-level umbrella module re-exporting all submodules below.
- [`Basic.lean`](Papers/arxiv_2509_15197/Basic.lean): parent finsets (`parentFinset`), finite acyclic digraphs (`AcyclicDigraph`, `dagFinset`), non-supergraph and strict-supergraph finsets (`nonSupergraphFinset`, `strictSupergraphFinset`), complete DAG characterization (`IsCompleteDAG`), and the shifted log-ratio contraction inequality (`abs_log_add_sub_log_add_le`, Appendix Lemma 2).
- [`StructuralModel.lean`](Papers/arxiv_2509_15197/StructuralModel.lean): nilpotency and determinant `1` for `(1 - B)` on acyclic digraphs, sink-elimination Gram identifiability (`eq_of_isAcyclic_of_transpose_one_sub_mul_self_eq`), the recursive linear equal-variance structural equation model (`LinearEqualVarSEM`), reduced-form representation `X = (1 - B)⁻¹ ε`, product-measure constructors, and parent-error independence across acyclic supergraphs.
- [`RiskIdentifiability.lean`](Papers/arxiv_2509_15197/RiskIdentifiability.lean): population covariance factorization `Σ = σ² (1 - B)⁻¹ (1 - B)⁻ᵀ` (`covMatrix_eq`), permuted Cholesky determinant (`prod_cholesky_diag_sq`), Pourahmadi's Cholesky-regression identity (`cholesky_diag_sq_eq_subsetRisk`, `cholesky_diag_sq_le_nodeRisk`), population least-squares risk minimization over supergraphs (`totalRisk_ge`, `totalRisk_eq_iff`, Theorem 1), minimum non-supergraph log-risk gap `δ*` (`minExcessLogRisk`, `minExcessLogRisk_pos`), and concrete 3-node non-Gaussian witnesses on `TauCeti.Probability.rademacherMeasure` (`chainSEMFinThree` and `completeSEMFinThree`).
- [`MarginalLikelihood.lean`](Papers/arxiv_2509_15197/MarginalLikelihood.lean): empirical design matrices (`parentDesignMatrix`), orthogonal projections (`parentProjectionMatrix`), nodewise and total empirical residual sums of squares (`empiricalNodeRSS`, `empiricalTotalRSS`), nested supergraph quadratic-form reduction (`empiricalNodeRSS_sub_of_le_of_eq_add`), Sherman–Morrison–Woodbury and matrix determinant identities (`woodbury_gProj_add_one_inv`, `det_gProj_add_one`), Gaussian working likelihood (`workingLikelihood`), Zellner DAG `g`-prior (`gPriorNodeDensity`), joint-integral marginal likelihood (`marginalLikelihood`, Fubini factorization `integral_workingLikelihood_mul_gPrior_eq_prod`, unconditional nonnegativity `marginalLikelihood_nonneg`), Appendix Woodbury form (`marginalLikelihood_eq_woodbury_form`), and closed-form marginal likelihood and Bayes factors (`marginalLikelihood_eq`, `bayesFactor_eq`, Section 3 Lemma 1).
- [`AsymptoticBounds.lean`](Papers/arxiv_2509_15197/AsymptoticBounds.lean): stochastic asymptotic calculus (`TendstoInProb` for `o_p(1)` and canonical `ProbabilityTheory.IsBigOProb` from `PaperLib.Probability.Concentration.StochasticOrder` for `O_p(1)`), high-probability event congruence lemmas (`isBigOProb_one_congr_of_tendsto_prob_one`, `tendstoInProb_congr_of_tendsto_prob_one`), scalar and multivariate continuous mapping theorems in probability, Weak Law of Large Numbers on product spaces (`tendstoInProb_empiricalMean_pi`), and convergence of empirical covariance entries, submatrix determinants, and Schur-complement risks.
- [`MisspecifiedWilks.lean`](Papers/arxiv_2509_15197/MisspecifiedWilks.lean): high-probability full-rank design event (`goodSampleEvent`, `tendsto_prob_goodSampleEvent`), convergence of `V_n` and `R_n^γ`, non-supergraph log-ratio convergence (`tendstoInProb_log_ratio_of_not_le`), and the shifted misspecified likelihood-ratio `IsBigOProb` bound (`isBigOProb_unshifted_lr_of_le`, `isBigOProb_shifted_lr_of_le`, Appendix Lemma 3).
- [`PosteriorConsistency.lean`](Papers/arxiv_2509_15197/PosteriorConsistency.lean): posterior odds and posterior DAG probabilities (`posteriorOdds`, `posteriorProb`, unconditional `posteriorProb_nonneg` and `posteriorProb_le_one`), unconditional pointwise posterior tail probability bounds (`posterior_inconsistency_bound`, `posterior_inconsistency_bound_of_isCompleteDAG`, and the empty-DAG boundary case `posterior_inconsistency_bound_of_eq_bot`, Section 4 Theorem 2), posterior DAG selection consistency (`tendstoInProb_posteriorProb_one`), and instantiations on `chainSEMFinThree` and `completeSEMFinThree` with `uniformDAGPrior`.

## Source Correspondence

| Source Reference (`uai2026-template.tex`) | Formalized Declarations |
|:--- |:--- |
| Section 2, DAG & SEM setup (Eq. (1)) | `parentFinset`, `AcyclicDigraph`, `LinearEqualVarSEM`, `LinearEqualVarSEM.weightMatrix`, `LinearEqualVarSEM.obs_eq_inv_mulVec_err` |
| Section 2 & Appendix A, covariance & Cholesky | `LinearEqualVarSEM.covMatrix_eq`, `LinearEqualVarSEM.prod_cholesky_diag_sq`, `LinearEqualVarSEM.cholesky_diag_sq_eq_subsetRisk`, `LinearEqualVarSEM.cholesky_diag_sq_le_nodeRisk` |
| Section 2, Theorem 1 | `LinearEqualVarSEM.totalRisk_ge`, `LinearEqualVarSEM.totalRisk_eq_iff`, `LinearEqualVarSEM.totalRisk_gt_of_not_le` |
| Section 2, empirical least-squares residuals | `parentDesignMatrix`, `parentProjectionMatrix`, `empiricalNodeRSS`, `empiricalTotalRSS` |
| Section 3, working model (Eq. (2)), `g`-prior (Eq. (3)), marginal likelihood (Eq. (4)), & Lemma 1 | `workingLikelihood`, `gPriorNodeDensity`, `marginalLikelihood`, `bayesFactor`, `integral_workingLikelihood_mul_gPrior_eq_prod`, `marginalLikelihood_eq_woodbury_form`, `marginalLikelihood_eq`, `bayesFactor_eq` |
| Section 4, posterior probability (Eq. (5)) & Theorem 2 | `posteriorOdds`, `posteriorProb`, `posterior_inconsistency_bound`, `posterior_inconsistency_bound_of_isCompleteDAG`, `posterior_inconsistency_bound_of_eq_bot`, `tendstoInProb_posteriorProb_one` |
| Appendix, Lemma 2 | `abs_log_add_sub_log_add_le` |
| Appendix, Lemma 3 | `isBigOProb_unshifted_lr_of_le`, `isBigOProb_shifted_lr_of_le` |

## Source & Attribution

- **Title**: *Consistent Bayesian causal discovery for structural equation models with equal error variances*
- **Author(s)**: Anamitra Chaudhuri, Yang Ni, Anirban Bhattacharya
- **Copyright**: Copyright © 2026 Anamitra Chaudhuri, Yang Ni, Anirban Bhattacharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.15197 (`arXiv:2509.15197v2`, 2026-03-23 revision / 2026-03-25 update); arXiv `math.ST` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
