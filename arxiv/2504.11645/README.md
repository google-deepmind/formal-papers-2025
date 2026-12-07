# Formalization of `arXiv:2504.11645v1` (`FedHSA`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Achieving Tighter Finite-Time Rates for Heterogeneous Federated Stochastic Approximation under Markovian Sampling* (`arXiv:2504.11645v1`) inside `namespace Papers.arxiv_2504_11645`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *Achieving Tighter Finite-Time Rates for Heterogeneous Federated Stochastic Approximation under Markovian Sampling*
- **Author(s)**: Feng Zhu, Aritra Mitra, Robert W. Heath
- **Copyright**: Copyright © 2025 Feng Zhu, Aritra Mitra, Robert W. Heath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.11645 (`arXiv:2504.11645v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Bibliographic note: the arXiv submission metadata lists authors as Feng Zhu, Aritra Mitra, Robert W. Heath; the LaTeX title block in `arxiv_v1.tex` lists Feng Zhu, Robert W. Heath Jr., and Aritra Mitra.)*

## Overview & Scope

- **Axioms**: Every theorem in `Papers.arxiv_2504_11645` and its supporting `PaperLib` module (`PaperLib.Probability.MarkovChain.GeometricMixing`) is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **0 axiomatized external pillars** and **0 formalization notes** (`## Formalization Notes`).
- **Compiled formal coverage**: All 19 compiled mathematical items in `arxiv_v1.tex` (Working Assumptions 1–4, Proposition 1, Algorithm 1 `FedHSA`, Theorems 1–2, Corollaries 1–3, Lemmas 1–7, and the Markovian Bias Control informal claim) are formalized in Lean 4, together with non-degenerate heterogeneous witnesses confirming joint satisfiability of the hypotheses.
- **Outside formal theorem scope**: Section 5 reports empirical simulation experiments and plots (`comp_*.pdf`), and the `\iffalse ... \fi`-guarded `coro::iid` remark in Section 3 is uncompiled in the source LaTeX; neither is formalized as theorem statements.
- **Explicit universal constants & mild domain guards**: Where the preprint writes $\mathcal{O}(\cdot)$ or existential universal constants ($C, C'$), the formalization proves explicit universal numerical constants (`iidStepConst`, `iidMSEConst`, `markovStepConst`, `markovInitConst`, `markovMSEConst`, `markovCoroConst`, etc.) together with matching existential theorems (`exists_universal_*`). Agent/round counts carry natural positivity guards (`0 < M`, `0 < H`) and finite-state measurability (`MeasurableSingletonClass S`), and Corollary 1 (`coro_markov`) includes explicit horizon preconditions `2 ≤ T`, `1 ≤ barTau`, and `2 * barTau ≤ T` matching the paper's $T \ge 2\bar\tau$ and $\log(MHT) > 0$ regime.

## Module Map

All paper declarations live in `namespace Papers.arxiv_2504_11645` and are re-exported by [`Papers/arxiv_2504_11645.lean`](Papers/arxiv_2504_11645/):

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2504_11645/Defs.lean) | Operators `localTrueOp`, `avgTrueOp`, Working Assumptions 1–4, geometric mixing times (`agentMixingTime`, `slowestMixingTime`, `maxMixingRate`), vanilla affine `Local SA` (`vanillaLocalStep`, `vanillaGlobal`, `hetBiasVec`), and `FedHSA` (`fedhsaLocalStep`, `fedhsaGlobal`, `fedhsaMSE`). |
| [`BasicResults.lean`](Papers/arxiv_2504_11645/BasicResults.lean) | Appendix A Euclidean/Cauchy–Schwarz/Young inequalities, Lipschitz and linear-growth bounds, Corollary 2 (`corr_diff`), client-drift Lemma 1 (`lem_drift`), and initial-phase growth bounds (`fedhsaMSE_le_of_step_bound`). |
| [`HeterogeneityBias.lean`](Papers/arxiv_2504_11645/HeterogeneityBias.lean) | Schur-stable Neumann series, Proposition 1 (`prop_hetbias`) asymptotic bias of vanilla `Local SA`, homogeneous vanishing check, and concrete heterogeneous non-vanishing bias witness. |
| [`IIDAnalysis.lean`](Papers/arxiv_2504_11645/IIDAnalysis.lean) | Coordinate-level independence, martingale-difference zero-mean and Pythagorean identities, Lemma 2 (`lem_onestep_iid`), and Theorem 1 (`thm_iid_mse`). |
| [`MarkovVariance.lean`](Papers/arxiv_2504_11645/MarkovVariance.lean) | Finite-state TV decay Corollary 3 (`corr_markov`), joint-history tower conditioning, Markovian variance-reduction Lemma 3 (`lem_vr_markov`), and Lemma 4 (`lem_onestep_markov`). |
| [`MarkovDelay.lean`](Papers/arxiv_2504_11645/MarkovDelay.lean) | Expected drift sum, plugged squared round-update bound (`integral_roundUpdate_plugged_le`), and delayed-iterate MSE bound Lemma 5 (`lem_diff_tau`). |
| [`MarkovBias.lean`](Papers/arxiv_2504_11645/MarkovBias.lean) | Markovian bias term `markovBiasTerm`, sharp bound `markovBiasTerm_le_sharp`, Lemma 6 (`lem_markov_bias`), and the Markovian Bias Control claim (`claim_markov_bias_control`). |
| [`IntendedDomainWitness.lean`](Papers/arxiv_2504_11645/IntendedDomainWitness.lean) | Concrete 2-agent 2D non-stationary heterogeneous Markovian and i.i.d. `FedHSA` witnesses (`witnessTransition`, `witnessOp`, `witnessObs`, `witnessMarkovMeasure`, `witnessIIDMeasure`, and horizon lemmas). |
| [`MarkovConvergence.lean`](Papers/arxiv_2504_11645/MarkovConvergence.lean) | Combined one-step recursion Lemma 7 (`lem_theorem_markov`), Theorem 2 (`theorem_markov_mse`), linear speedup Corollary 1 (`coro_markov`, `exists_universal_theorem_and_coro_markov`), and joint witness instantiations (`witness_theorem_markov_mse`, `witness_coro_markov`). |

Supporting reusable library contribution (proved under standard Lean axioms):
- [`PaperLib/Probability/MarkovChain/GeometricMixing.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MarkovChain/GeometricMixing.lean): Doeblin minorization (`Matrix.doeblinMass`), canonical geometric mixing rate (`Matrix.IsPrimitive.geomMixingRate`) for finite primitive (irreducible and aperiodic) stochastic matrices, dual normed-space TV expectation bound (`ProbabilityTheory.norm_sum_smul_sub_le_two_mul_tvDistVec`), and two-state mixing/periodicity witnesses.

## Paper-to-Lean Correspondence

| Compiled Source Item (`arxiv_v1.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Working Assumption 1 (`ass::smoothness`, `eqn::uniform_bound`) | `IsSmoothNoisyOp` | `Defs.lean` |
| Working Assumption 2 (`ass::strong_monotonicity`) | `IsOnePointStronglyMonotone` | `Defs.lean` |
| Working Assumption 3 (`ass::irreducible`, `eqn::tv`) | `IsIrreducibleAperiodicFamily`, `IsIrreducibleAperiodicFamily.eqn_tv_measure`, `slowestMixingTime`, `maxMixingRate` | `Defs.lean` |
| Working Assumption 4 (`ass::independence`) | `AreAgentsIndependent`, `IsIIDStationarySampling`, `IsMarkovChainSampling` | `Defs.lean` |
| Proposition 1 (`prop:hetbias`, `eqn:localSA`) | `prop_hetbias`, `hetBiasVec_eq_zero_of_localAffineRoot_eq`, `exists_heterogeneous_localSA_nonvanishing_bias` | `HeterogeneityBias.lean` |
| Algorithm 1 (`algo:FedHSA`, `eqn::FedHSA_update`, `eqn::simple_average`) | `noisyGlobalOp`, `fedhsaLocalStep`, `fedhsaDelta`, `fedhsaGlobal`, `fedhsaLocal`, `fedhsaMSE`, `noiselessFedHSAGlobal_eq_root` | `Defs.lean` |
| Theorem 1 (`thm::iid_mse`) | `thm_iid_mse`, `exists_universal_thm_iid_mse` | `IIDAnalysis.lean` |
| Theorem 2 (`theorem::markov_mse`, `eqn::markov`) | `theorem_markov_mse`, `exists_universal_theorem_markov_mse` | `MarkovConvergence.lean` |
| Corollary 1 (`coro::markov`) | `coro_markov`, `exists_universal_coro_markov`, `exists_universal_theorem_and_coro_markov` | `MarkovConvergence.lean` |
| Claim (Informal) (Markovian Bias Control) | `claim_markov_bias_control` | `MarkovBias.lean` |
| Corollary 2 (`corr:diff`) | `corr_diff`, `norm_noisy_sub_localTrueOp_le`, `norm_noisyGlobalOp_le` | `BasicResults.lean` |
| Lemma 1 (`lem::drift`) | `lem_drift`, `norm_fedhsaLocal_sub_fedhsaGlobal_le`, `exists_universal_lem_drift` | `BasicResults.lean` |
| Lemma 2 (`lem::onestep_iid`) | `lem_onestep_iid`, `exists_universal_lem_onestep_iid` | `IIDAnalysis.lean` |
| Corollary 3 (`corr::markov`, `eqn::mixing_time`) | `corr_markov`, `norm_markovRowOp_sub_localTrueOp_le` | `MarkovVariance.lean` |
| Lemma 3 (`lem::vr_markov`) | `lem_vr_markov` | `MarkovVariance.lean` |
| Lemma 4 (`lem::onestep_markov`, `eqn::U2`) | `lem_onestep_markov`, `integral_roundUpdate_norm_sq_le` | `MarkovVariance.lean` |
| Lemma 5 (`lem::diff_tau`) | `lem_diff_tau`, `exists_universal_lem_diff_tau` | `MarkovDelay.lean` |
| Lemma 6 (`lem::markov_bias`) | `markovBiasTerm_le_sharp`, `lem_markov_bias`, `exists_universal_lem_markov_bias` | `MarkovBias.lean` |
| Lemma 7 (`theorem::markov`) | `lem_theorem_markov`, `exists_universal_lem_theorem_markov` | `MarkovConvergence.lean` |

## Canonical Carriers & Non-Vacuity

- **Canonical carriers reused**: `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`), finite Markov chain primitives (`ProbabilityTheory.IsStochasticMatrix`, `IsStationaryMeasure`, `IsProbDist`, `Matrix.IsIrreducible`, `Matrix.IsPrimitive`, `Matrix.IsAperiodic`, `Matrix.IsUnichain`, `Matrix.IsPrimitive.geomMixingRate`, `ProbabilityTheory.norm_sum_smul_sub_le_two_mul_tvDistVec`), trajectory laws (`TauCeti.Probability.markovChainLaw`), independence (`ProbabilityTheory.IndepFun`, `iIndepFun`), conditional expectation (`MeasureTheory.condExp`), and discrete Lyapunov stability (`Matrix.IsSchurStable`).
- **Joint non-vacuity**: [`IntendedDomainWitness.lean`](Papers/arxiv_2504_11645/IntendedDomainWitness.lean) and [`MarkovConvergence.lean`](Papers/arxiv_2504_11645/MarkovConvergence.lean) (`witness_theorem_markov_mse`, `witness_coro_markov`) instantiate Theorem 2 and Corollary 1 jointly on a concrete 2-agent, 2-dimensional heterogeneous system ($M = 2$, $H = 2$, $d = 2$, $S = \mathrm{Fin}\,2$, $L = 1$, $\mu = 1$, $\sigma_i = 3$) with distinct local roots ($\bar G_0(0) \ne \bar G_1(0)$, $\bar G(0) = 0$) and distinct non-i.i.d. irreducible aperiodic 2-state Markov chains.

## Verification

```bash
lake build PaperLib.Probability.MarkovChain.GeometricMixing
lake exe runLinter --no-build PaperLib.Probability.MarkovChain.GeometricMixing
lake exe module-system 'Papers.arxiv_2504_11645' PaperLib.Probability.MarkovChain.GeometricMixing
lake exe axioms --module 'Papers.arxiv_2504_11645'
lake exe axioms --module PaperLib.Probability.MarkovChain.GeometricMixing
```
