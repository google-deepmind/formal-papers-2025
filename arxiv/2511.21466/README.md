# Formalization of `arXiv:2511.21466v3`: Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based Optimization

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All formalization notes below refer strictly to the compiled text of `main.tex` in `arXiv:2511.21466v3` (lines 1–688, stopping at `\end{document}`). All Lean results and counterexamples cited below are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 5.1, Proposition 2 (`main.tex` lines 429–443; proof lines 445–479)

- **Source location**: Section 5.1 (*The infinite width model ($M \to \infty$)*), Proposition 2 (`main.tex`, lines 429–443), referencing Eq. (32) (`main.tex` line 388), in `arXiv:2511.21466v3`.
- **Statement in the paper**: Proposition 2 states that given $N$ uniform $M$-atom empirical measures
  $$\hat{\mu}_n = \frac{1}{M}\sum_{i=1}^{M}\delta(x - \bm{x}_{n,i}) \in \mathcal{P}_2(\mathbb{R}^d), \qquad n = 1, \dots, N,$$
  the quadratic Wasserstein barycenter $\bar{\mu}$ in Eq. (32) is given by a uniform $M$-atom empirical measure
  $$\bar{\mu} = \frac{1}{M}\sum_{j=1}^{M}\delta(y - \bm{y}_j) \in \mathcal{P}_2(\mathbb{R}^d), \qquad \bm{y}_j = \sum_{n=1}^{N}\beta(\hat{\mu}_n)\sum_{i=1}^{M}(\pi_n^*)_{j,i}\bm{x}_{n,i},$$
  where $\pi_n^* \in \mathbb{R}^{M \times M}$ is a permutation matrix.
- **Note**: In the proof (`main.tex` lines 450–473), the minimization of Eq. (44) is restricted to uniform $M$-atom candidate measures Eq. (43). Over the full Wasserstein space $\mathcal{P}_2(\mathbb{R}^d)$, a Wasserstein barycenter of $N$ uniform $M$-atom empirical measures need not be a uniform $M$-atom measure when $N \ge 3$ and $d \ge 2$: its optimal support size can strictly exceed $M$.
- **Lean counterexample (`Papers/arxiv-2511.21466/EmpiricalBarycenterCounterexample.lean`)**:
  On the canonical carrier `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 3))` with $N = 3$, $M = 3$, $d = 3$, equal weights $\beta(\hat{\mu}_n) = 1/3$ (realized by positive inverse temperature $\alpha = 1$ and constant empirical risk $\hat{R} = 0$), and the explicit 3-point configurations:
  - `counterexampleConfigA`: $\{(-1, -3, -1), (-3, 1, -1), (3, 1, 1)\}$,
  - `counterexampleConfigB`: $\{(1, -2, 2), (-1, 0, -3), (-1, 2, 2)\}$,
  - `counterexampleConfigC`: $\{(-2, -1, 2), (2, -1, -1), (1, 3, -1)\}$,
  the formalization proves:
  1. `le_weightedQuadraticFrechetEnergy_counterexample_empirical`: every uniform 3-atom empirical measure in $\mathcal{P}_2(\mathbb{R}^3)$ has weighted quadratic Fréchet energy at least $22/9$.
  2. `weightedQuadraticFrechetEnergy_counterexampleSevenMeasure_le`: the explicit 7-atom probability measure `counterexampleSevenMeasure` (supported on 7 index triples with weights $(2/9, 1/9, 2/9, 1/9, 1/9, 1/9, 1/9)$) achieves energy at most $7/3 = 21/9 < 22/9$.
  3. `not_isMinOn_weightedQuadraticFrechetEnergy_counterexample_empirical`, `not_isFrechetBarycenter_counterexample_empirical`, and `not_isMinOn_gibbs_counterexample_perm_formula`: no uniform 3-atom empirical measure—and in particular no candidate produced by the permutation formula for any $(\sigma_1, \sigma_2, \sigma_3) \in S_3^3$—minimizes `weightedQuadraticFrechetEnergy` or is a Fréchet barycenter in $\mathcal{P}_2(\mathbb{R}^3)$.
- **Sharp amended statements (`Papers/arxiv-2511.21466/EmpiricalBarycenterRepairs.lean`)**:
  1. **Restricted $M$-atom minimization (finite-dimensional real normed spaces, arbitrary $N, M > 0$)**: `exists_isMinOn_empiricalBarycenterSupportEnergy` and `eq_sum_smul_perm_of_isMinOn_empiricalBarycenterSupportEnergy` establish that restricting Eq. (32) to the $M$-atom empirical class yields an optimizer satisfying the permutation-matrix barycenter formula.
  2. **Unrestricted validity for $N = 2$ (separable real Banach spaces, arbitrary $M > 0$)**: `exists_perm_isMinOn_weightedQuadraticFrechetEnergy_fin_two` and `exists_perm_isFrechetBarycenter_empirical_fin_two` prove that for two uniform $M$-atom measures, a Birkhoff-optimal permutation produces a genuine unrestricted global minimizer in $\mathcal{P}_2(E)$.
  3. **Unrestricted unique validity in dimension $d = 1$ ($\mathbb{R}$ and `EuclideanSpace ℝ (Fin 1)`, arbitrary $N, M > 0$)**: `isFrechetBarycenter_empirical_real_of_monotone`, `isFrechetBarycenter_empirical_real_sort`, `isMinOn_weightedQuadraticFrechetEnergy_empirical_real_sort`, and `isMinOn_weightedQuadraticFrechetEnergy_empirical_euclidean_one` prove that sorting each empirical configuration yields the unique unrestricted quadratic Wasserstein barycenter.

## Source & Attribution

- **Title**: *Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based Optimization*
- **Author(s)**: William De Deyn, Michael Herty, Giovanni Samaey
- **Copyright**: Copyright © 2026 William De Deyn, Michael Herty, Giovanni Samaey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.21466 (`arXiv:2511.21466v3`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the mathematical definitions, algorithms, inequalities, propositions, and mean-field analyses of **Sections 1–3 and 5.1–5.3** of `arXiv:2511.21466v3` (`main.tex`, compiled lines 1–688 up to `\end{document}`). All Lean 4 declarations reside inside `namespace Papers.arxiv_2511_21466`, build over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s or custom axioms.

- **Exact formalized version**: `arXiv:2511.21466v3` (`v1`).
- **Source discrepancy and repairs**: The unrestricted empirical Wasserstein barycenter statement in Section 5.1, Proposition 2 fails for $N \ge 3$ and $d \ge 2$; `EmpiricalBarycenterCounterexample.lean` proves an explicit $N = 3, M = 3, d = 3$ counterexample, and `EmpiricalBarycenterRepairs.lean` proves three sharp amended theorems (restricted $M$-atom optimization, unrestricted $N = 2$, and unrestricted $d = 1$). See `## Formalization Notes` for details.
- **Empirical experiments omitted**: Numerical benchmark runs, training datasets, and simulation plots in Section 4 (Examples 1–3: Sine, MNIST, and Multi-Task Sine) and the empirical PyTorch curves in Section 5.3 (Example 4, Figures 8–9) are outside formalization scope; Section 5.3's discrete empirical OT-CBO update equations, permutation optimal-transport coupling equivalence, noisy variance floor, and geometric noise-schedule convergence are formalized in `DiscreteOptimalTransportCBO.lean`.

## Module Map

| Source section (`main.tex`) | Lean module | Main formalized topics & declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv-2511.21466.lean` | Public export of all 17 paper modules |
| Sections 1–2 (Eqs. (1)–(6)) | `BarronNeuralNet.lean` | `ParamSpace d`, `paramW`/`paramB`/`paramC`/`paramMk`/`paramEquiv`, `twoLayerNet`, `scaledTwoLayerNet`, `fnEmpiricalRisk`, `meanFieldNet`, empirical measure equivalence |
| Section 2 (Eq. (7)) | `BarronSpace.lean` | `neuronBarronCost`, `barronMeasureCost`, `barronNormOn`, `MemBarronOn`, homogeneity, triangle inequality, `unitCube` |
| Section 2 (Fourier synthesis) | `BarronFourierSynthesis.lean` | `fourierSynth`, `hasGradientAt_fourierSynth`, `relu_taylor_exp_re`, branch Barron estimates |
| Section 2 (Fourier bound) | `BarronFourierBound.lean` | `barronNormOn_le_of_fourierSynth`, `barronNormOn_le_sInf_fourierSynth`, `barronNormOn_le_fourier` ($8\pi^2$ unitary conversion) |
| Section 2 (Eq. (9)) | `BarronApproximation.lean` | $O(M^{-1/2})$ approximation bounds (`exists_scaledTwoLayerNet_integral_sq_le_three_barronNorm_sq_div`), single-neuron & $M^{-1}$ sharpness witnesses |
| Sections 3.1–3.2 | `GradientOptimization.lean` | `ProbabilityTheory.populationRisk`, `empiricalRisk`, `MeasureTheory.uniformProbMeasure`, `sqLoss`, `Finset.softmax`, `crossEntropyLoss`, `gdStep`, `minibatchGradient`, minibatch unbiasedness |
| Section 3.2 (Adam) | `AdamOptimizer.lean` | `Optimization.hadamard`, `Optimization.AdamParams`, `Optimization.AdamState`, `Optimization.adamStep`, `Optimization.adamRollout`, EMA expansions, bias-correction exactness, Euclidean step bounds |
| Section 3.3 (Eqs. (21)–(22)) | `ConsensusBasedOpt.lean` | `cboWeights`, `cboConsensusPoint`, `cboParticleStep`, `cboStep`, `ConsensusBased.empiricalMean`, `expected_ensembleVariance_cboStep_le` ($2\lambda > \tilde{\sigma}^2$ contraction) |
| Section 3.3 (Laplace principle) | `LaplacePrinciple.lean` | `discreteLaplaceFreeEnergy_tendsto_min`, `helmholtzFreeEnergy_tendsto_sInf_metric`, `meanFieldSoftmin_tendsto_of_unique_minimizer`, quadratic witness |
| Section 3.4 (Eq. (28)) | `CboVariations.lean` | `hybridAdamCboStep`, `multiTaskWeightedRisk`, `multiTaskConsensusPoint`, `multiTaskCboStep`, `blockTaskAssign`, `multiTaskAssignedCboStep` |
| Section 5.1 (Proposition 1 & OT-CBO) | `OptimalTransportCBO.lean` | `isWeightVec_softmax_gibbs`, `otGibbsWeightsNN`, `weightedQuadraticFrechetEnergy`, Proposition 1 (`isMinOn_weightedQuadraticFrechetEnergy_wasserstein_iff_isFrechetBarycenter`), `otCboUpdate`, geodesic contraction, Brenier maps, `otMultiTaskCboStep` |
| Section 5.1 (Proposition 2 refutation) | `EmpiricalBarycenterCounterexample.lean` | Explicit $N = 3, M = 3, d = 3$ refutation (`counterexampleMeasures`, `counterexampleSevenMeasure`, $7/3 < 22/9$) |
| Section 5.1 (Proposition 2 repairs) | `EmpiricalBarycenterRepairs.lean` | Restricted $M$-atom optimization, unrestricted $N = 2$ exactness, unrestricted $d = 1$ monotone quantile uniqueness |
| Section 5.2 (WoW & Assumptions 1–2) | `WassersteinOverWasserstein.lean` | `WassersteinOverWasserstein E`, `MeasureTheory.diracWassersteinLaw`, `populationFrechetEnergy`, barycenter existence (Assumption 1) and uniqueness under a.e. Haar-AC (Assumption 2), `otMeanFieldMinVariance` |
| Section 5.2 ($\Psi_{\Delta t}$ & 1-step decay) | `MeanFieldMap.lean` | `canonicalOtMeanFieldMap`, `otMeanFieldVariance_map_le`, `continuousAt_canonicalOtMeanFieldMap_of_ac`, `aemeasurable_canonicalOtMeanFieldMap_of_ae_ac`, `absolutelyContinuous_canonicalOtMeanFieldMap` |
| Section 5.2 (Proposition 3 & witness) | `MeanFieldVarianceDecay.lean` | `otMeanFieldTrajectory`, `ae_absolutelyContinuous_otMeanFieldTrajectory`, geometric variance decay `otMeanFieldMinVariance_trajectory_le`, `tendsto_otMeanFieldMinVariance_trajectory`, `nonvacuous_otMeanFieldTrajectory_witness` |
| Section 5.3 (Discrete OT-CBO) | `DiscreteOptimalTransportCBO.lean` | `empiricalParamMeasure`, `otDiscreteDetW`/`B`/`C`, Kantorovich map correspondence (`exists_isKantorovichOptimalTransportMap_empiricalParamMeasure`), `otDiscreteNoisyW`/`B`/`C`, `expected_wassersteinDist_sq_otDiscreteNoisy_le`, `tendsto_zero_of_otDiscreteNoisy_schedule` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2511_21466'
lake exe axioms --module 'Papers.arxiv_2511_21466'
```
