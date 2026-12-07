# Formalization of `arxiv-2502.06071`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ryokichi Tanaka's paper establishing mixing-time cutoff for Glauber
congestion dynamics and the associated unlabeled load profile Markov chain, together with the
Appendix A analysis of uniform sampling on discrete M-convex sets.

## Source & Attribution

- **Title**: *Cutoff for congestion dynamics and related generalized exclusion processes*
- **Author(s)**: Ryokichi Tanaka
- **Copyright**: Copyright © 2025 Ryokichi Tanaka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06071 (`arXiv:2502.06071v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, constructions, lemmas, propositions, theorems, and remarks from
`20250207congestion.tex` (`arXiv:2502.06071v1`) are formalized and
verified in `namespace Papers.arxiv_2502_06071` with zero `sorry`s.

One minor domain omission in the source statement of Lemma `Lem:general` ($N > 0$ vs.
$N \ge \lambda$) is documented under `## Formalization Notes` below, together with verified
counterexamples for $0 < N < \lambda$ and the sharp proof for all $N \ge \lambda$; all downstream
results hold without modification.

## Formalization Notes

- **Domain bound $N \ge \lambda$ in Lemma `Lem:general`**
  (`20250207congestion.tex:473–487`, `arXiv:2502.06071v1`):
  The source statement quantifies over all real $N > 0$ (lines 476 and 483): given $\lambda, C > 0$
  and a process $\{x_t\}_{t \in \mathbb{Z}_+}$ satisfying
  $x_{t+1} \le (1 - \lambda / N) x_t + M_{t+1}$ with $|M_{t+1}| \le C / N$ and
  $|\mathbb{E}[M_{t+1} \mid \mathcal{F}_t]| \le C / N^2$ almost surely, it asserts constants
  $c, R_0 > 0$ such that for all $R \ge R_0$, $t \in \mathbb{Z}_+$, and $N > 0$,
  $$\mathbb{P}_{x_0}\!\left(x_t \ge \left(1 - \frac{\lambda}{N}\right)^t x_0 + \frac{R}{\sqrt{N}}\right) \le e^{-c R^2}.$$
  When $0 < N < \lambda$, the contraction factor $1 - \lambda / N$ is strictly negative, so the
  inductive comparison $x_t \le \bar{x}_t$ (line 494) reverses sign after one step and taking
  $x_0 = -K < 0$ with $x_1 = x_2 = 0$ and $M_{t+1} = 0$ violates the tail bound at $t = 2$ with
  probability $1$.
  - **Verified counterexamples (standard Lean axioms):**
    `Papers.arxiv_2502_06071.exists_counterexample_lem_general_lt_lam` and
    `Papers.arxiv_2502_06071.exists_counterexample_lem_general_of_lt_lam`
    (`Papers/arxiv_2502_06071/ContractingDrift.lean`) exhibit deterministic counterexamples on the
    genuine configuration carrier `ConfigSpace 2 1 1` for every $0 < N < \lambda$ and any candidate
    constants $c, R_0 > 0$.
  - **Sharp repair and downstream impact:**
    `Papers.arxiv_2502_06071.measureReal_ge_pow_mul_add_div_sqrt_le_exp`
    (`Papers/arxiv_2502_06071/ContractingDrift.lean`) proves the full Gaussian concentration
    inequality for all $N \ge \lambda$ (including the endpoint $N = \lambda$) with explicit
    constants `lemGeneralRate` and `lemGeneralThreshold`. Every downstream invocation in
    Sections 2 and 3 (`Lem:load_good`, `Lem:burning-in`, `Lem:load_matrix_good`) applies
    `Lem:general` in the regime $N \to \infty$ (where $N \ge \lambda$ holds automatically), so all
    downstream theorems (`Thm:load_upper`, `Thm:load_lower`, `Thm:load`, `Thm:upper`, `Thm:lower`,
    `Thm:Gibbs`) hold unmodified.

## Module Structure

Root umbrella: [`Papers/arxiv_2502_06071.lean`](Papers/arxiv_2502_06071/)

| Module | Contents |
|---|---|
| `CongestionModel.lean` | Labeled configuration space $\mathcal{S}_n$, Gibbs distribution $\mu_n$, Glauber dynamics, reversibility, irreducibility, primitivity. |
| `LoadModel.lean` | Load profile space $\Xi_{n,S,\kappa}$, load chain, intertwining with Glauber dynamics, conditional binomial stationary law $\pi_n$, particle-hole duality, log M-concavity and `DiscreteConvex.IsMConvex` equivalence. |
| `ContractingDrift.lean` | Contracting-drift Gaussian tail bound (`Lem:general`) for $N \ge \lambda$, plus $0 < N < \lambda$ counterexamples. |
| `HittingTime.lean` | Variance-based supermartingale hitting-time expectation and tail bounds (Levin–Peres Propositions 17.19–17.20) with good-event localization. |
| `SmoothedNorm.lean` | Peres–Tanaka–Zhai smoothed Euclidean norm $\varphi_n$, convexity, subadditivity, quadratic Taylor upper bound, and Fréchet differentiability. |
| `MConvexUniform.lean` | M-convex sets and `DiscreteConvex.IsMConvexSet` equivalence, discrete simplex $B^{(Q)}(n)$, uniform matroid bases, natural exchange Markov chain, uniform stationarity, and tilted geometric representation. |
| `MConvexSimplexCutoff.lean` | Four-case coupling $O_\varepsilon(n^2)$ mixing bound (`Prop:uniform`), matching $\Omega(n^2)$ lower bound for all $Q \ge 2$, and $Q = 2$ reflected-path absence of cutoff (`Eq:nocutoff`). |
| `ChainDefs.lean` | Shared path-space laws (`TauCeti.Probability.markovChainLaw`), finite-kernel conditional expectation and coupling bridges, and Section 2–3 observables. |
| `LoadCoupling.lean` | Figure 1 occupancy–vacancy alignment coupling (`Lem:coupling`), marginal preservation, absorption, nonpositive drift, and conditional variance lower bound. |
| `MatrixCoupling.lean` | Figure 2 load-matrix alignment coupling (`Lem:coupling_matrix`), marginal preservation, absorption, nonpositive drift, and conditional variance lower bound. |
| `LoadDrift.lean` | Section 2 drift equations, coordinate mean/variance bounds, typical-set stability (`Lem:load_good`), burning-in, and square-root fluctuation bounds (`Lem:square_root`). |
| `LoadCutoff.lean` | Section 2 cutoff upper and lower bounds (`Thm:load_upper`, `Thm:load_lower`), mixing-time cutoff (`Thm:load`), and `ProbabilityTheory.HasCutoff`. |
| `LoadMatrix.lean` | Permutation invariance (`Lem:TV_stationary`), burning-in (`Lem:burning-in`), and one-step load-matrix drift equations (`Eq:load_matrix`, `Eq:Delta_matrix`). |
| `LoadMatrixBounds.lean` | Load-matrix typical-set stability (`Lem:load_matrix_good`) and square-root fluctuation bounds (`Lem:load_matrix_square_root`). |
| `CongestionLower.lean` | Section 3 cutoff lower bound (`Thm:lower`) via balanced initial configuration, summed row variances, and diagonal mean approximation. |
| `CongestionCutoff.lean` | Section 3 cutoff upper bound (`Thm:upper`), main mixing-time cutoff (`Thm:Gibbs`), `ProbabilityTheory.HasCutoff`, and joint non-vacuity witness. |

## Statement Correspondence

All Lean declarations below reside in `namespace Papers.arxiv_2502_06071`.

| Paper item (`20250207congestion.tex`) | Lean declaration(s) | Module |
|---|---|---|
| Section 1 & 1.2: $\mathcal{S}_n$, $\mu_n$, Glauber chain | `ConfigSpace`, `gibbsDist`, `glauberMatrix`, `isReversibleMeasure_glauberMatrix_gibbsDist`, `isPrimitive_glauberMatrix`, `glauberMixingTime` | `CongestionModel.lean` |
| Section 1 & 1.2: $\Xi_{n,S,\kappa}$, $\pi_n$, intertwining, duality, log M-concavity | `LoadSpace`, `loadMatrix`, `vecMul_glauberMatrix_pow_toLoad`, `loadStationaryDist_eq_cond_binomial`, `loadStationaryDist_dualLoad`, `isLogMConcave_loadStationaryDist`, `isLogMConcave_iff_discreteConvex`, `discreteConvex_negLogPotential_loadStationaryDist` | `LoadModel.lean` |
| Theorem `Thm:Gibbs` (lines 133–142) | `glauberMixingTime_cutoff`, `hasCutoff_glauberMaxTvDist`, `joint_nonvacuity_glauberCutoff` | `CongestionCutoff.lean` |
| Theorem `Thm:load` (lines 169–180) | `loadMixingTime_cutoff`, `loadMixingTime_cutoff_general`, `loadMixingTime_cutoff_N_form`, `hasCutoff_loadMaxTvDist` | `LoadCutoff.lean` |
| Lemma `Lem:general` (lines 473–487) | `measureReal_ge_pow_mul_add_div_sqrt_le_exp` (repaired $N \ge \lambda$); `exists_counterexample_lem_general_lt_lam`, `exists_counterexample_lem_general_of_lt_lam` ($0 < N < \lambda$; see `## Formalization Notes`) | `ContractingDrift.lean` |
| Lemma `Lem:load_good` (lines 543–550) | `loadGoodSet_stay_bound` | `LoadDrift.lean` |
| Lemma `Lem:square_root` (lines 572–578) | `load_square_root_bound`, `load_square_root_bound_of_law`, `load_stationary_square_root_bound` | `LoadDrift.lean` |
| Lemma `Lem:coupling` & Fig. 1 (lines 613–851) | `loadCouplingMatrix`, `loadCouplingKernel_isCoupling`, `loadCoupling_condExp_nonpos`, `loadCoupling_condVar_ge`, `loadCoupling_condProb_jump_ge` | `LoadCoupling.lean` |
| Theorem `Thm:load_upper` (lines 852–862) | `loadMaxTvDist_upper_explicit`, `loadMaxTvDist_upper_window_bound`, `tendsto_limsup_loadMaxTvDist_upper` | `LoadCutoff.lean` |
| Theorem `Thm:load_lower` (lines 958–966) | `loadMaxTvDist_lower_window_bound`, `loadMaxTvDist_lower_window_bound_eps`, `tendsto_liminf_loadMaxTvDist_lower` | `LoadCutoff.lean` |
| Lemma `Lem:TV_stationary` (lines 1083–1089) | `tvDistVec_glauber_eq_loadMatrix` | `LoadMatrix.lean` |
| Lemma `Lem:burning-in` (lines 1142–1156) | `configGoodSet_burningIn_bound`, `configGoodSet_stay_bound`, `configGoodSet_stay_bound_n` | `LoadMatrix.lean` |
| Lemma `Lem:load_matrix_good` (lines 1250–1258) | `loadMatrixGoodConstant`, `configMatrixGoodSet_stay_bound` | `LoadMatrixBounds.lean` |
| Lemma `Lem:load_matrix_square_root` (lines 1358–1368) | `configMatrixGoodSet_square_root_bound`, `configMatrixGoodSet_square_root_bound_of_law`, `configMatrixGoodSet_stationary_square_root_bound` | `LoadMatrixBounds.lean` |
| Lemma `Lem:coupling_matrix` & Fig. 2 (lines 1473–1792) | `matrixCouplingMatrix`, `matrixCouplingKernel_isCoupling`, `matrixCoupling_condExp_nonpos`, `matrixCoupling_condVar_ge`, `matrixCoupling_condProb_jump_ge` | `MatrixCoupling.lean` |
| Theorem `Thm:upper` (lines 1795–1805) | `glauberMaxTvDist_upper_explicit`, `glauberMaxTvDist_upper_window_bound`, `tendsto_limsup_glauberMaxTvDist_upper` | `CongestionCutoff.lean` |
| Theorem `Thm:lower` (lines 1912–1923) | `glauberMaxTvDist_lower_window_bound`, `tendsto_liminf_glauberMaxTvDist_lower` | `CongestionLower.lean` |
| Appendix A setup (lines 2028–2107) | `IsMConvexSet`, `isMConvexSet_iff_discreteConvex`, `isMConvexSet_simplexMConvex`, `discreteConvex_isMConvexSet_simplexMConvex`, `discreteConvex_isMConvexSet_uniformBinaryBases`, `uniformFinMatroid`, `mConvexMatrix`, `isIrreducible_mConvexMatrix`, `eq_mConvexUniformDist_of_isStationaryMeasure`, `uniformBoundedLoadDist_eq_tilted` | `MConvexUniform.lean` |
| Proposition `Prop:uniform` (lines 2110–2116) | `lazySimplexCoupling`, `lazySimplexCoupling_drift_nonpos`, `lazySimplexCoupling_condVar_ge`, `maxTvDist_lazySimplexMatrix_le`, `mixingTime_lazySimplexMatrix_le_sq` | `MConvexSimplexCutoff.lean` |
| Remark `Eq:nocutoff` (lines 2232–2238) | `maxTvDist_lazySimplexMatrix_ge_of_le`, `mixingTime_lazySimplexMatrix_ge_sq`, `simplexMatrix_two_reindex_eq`, `maxTvDist_lazySimplexMatrix_two_ge`, `not_exists_hasCutoff_lazySimplexMatrix_two` | `MConvexSimplexCutoff.lean` |
