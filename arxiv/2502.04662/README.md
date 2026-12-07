# Formalization of Maity & Mitra (`arXiv:2502.04662v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental Limits** by Sreejeet Maity and Aritra Mitra (`arXiv:2502.04662v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This file records mathematical statement discrepancies observed in the compiled source `Main.tex` (`arXiv:2502.04662v1`) during Lean 4 formalization under standard Lean axioms.

### 1. Appendix B, Lemma 4 (`\label{lemma:bernstein}`, `Main.tex:536–542`): Uncentered Scale Term in Bernstein's Inequality

### Source statement (`arXiv:2502.04662v1`, `Main.tex:536–542`)

Lemma 4 states that if $X_1, X_2, \ldots, X_N$ are independent random variables with $\mathbb{P}(|X_i| \le c) = 1$, common mean $\mu$, and average variance $\sigma^2 = \frac{1}{N} \sum_{i=1}^N \mathrm{Var}(X_i)$, then for any $\varepsilon > 0$:
$$\mathbb{P}(|\bar{X}_N - \mu| > \varepsilon) \le 2 \exp\!\left\{ -\frac{N\varepsilon^2}{2\sigma^2 + \frac{2c\varepsilon}{3}} \right\},$$
where $\bar{X}_N = \frac{1}{N} \sum_{i=1}^N X_i$.

### Discrepancy note

Standard two-sided Bernstein's inequality with denominator $2\sigma^2 + \frac{2c\varepsilon}{3}$ requires a uniform bound on the centered deviations $|X_i - \mu| \le c$ almost surely. Under the uncentered hypothesis $|X_i| \le c$ with nonzero common mean $\mu \ne 0$, the centered summands $X_i - \mu$ can have magnitude up to $2c$ (for instance, when $\mu \approx c$ and an outcome takes value $-c$). Consequently, the literal bound with denominator $2\sigma^2 + \frac{2c\varepsilon}{3}$ can strictly underestimate the two-sided deviation probability.

### Formalized counterexample

In `Papers/arxiv_2502_04662/ConcentrationAndCoupling.lean`, theorem `Papers.arxiv_2502_04662.exists_counterexample_uncentered_bernstein` constructs a product probability space on `Fin 200 → Bool` with $N = 200$ i.i.d. random variables $X_i(\omega) \in \{-1, 1\}$ taking value $-1$ with probability $1/50$ and $+1$ with probability $49/50$. Here:

- $|X_i| \le c$ holds everywhere for $c = 1$;
- the common mean is $\mu = 24/25$ and each variance is $49/625$ ($\sigma^2 = 49/625$);
- at deviation threshold $\varepsilon = 31/125 > 0$, the exact event with $29$ negative draws satisfies $|\bar{X}_N - \mu| = 67/250 > 31/125$ and gives
  $$2 \exp\!\left( -\frac{N \varepsilon^2}{2\sigma^2 + \frac{2 c \varepsilon}{3}} \right) < \mathbb{P}(|\bar{X}_N - \mu| > \varepsilon).$$

### Formalization

Both sharp amended versions are proved in `Papers/arxiv_2502_04662/ConcentrationAndCoupling.lean`:

1. **Centered version (`|X i - μ| ≤ c`, linear scale term `2 * c * ε / 3`)**: `measureReal_abs_sampleMean_sub_gt_le_bernstein_centered`. This is the form invoked in `Papers/arxiv_2502_04662/RobustMeanEstimation.lean` (`bernoulli_corruption_tail_le`), where the centered Bernoulli corruption indicators satisfy $|W_i - \epsilon| \le 1$ pointwise.
2. **Uncentered version (`|X i| ≤ c`, linear scale term `4 * c * ε / 3`)**: `measureReal_abs_sampleMean_sub_gt_le_bernstein_uncentered`, using the sharp bound $|X_i - \mu| \le 2c$.

## Source & Attribution

- **Title**: *Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental Limits*
- **Author(s)**: Sreejeet Maity, Aritra Mitra
- **Copyright**: Copyright © 2025 Sreejeet Maity, Aritra Mitra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04662 (`arXiv:2502.04662v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All compiled definitions, assumptions, algorithms (`TD(0)`, `RUMEM`, and `Robust-TD`), lemmas, theorems, and proofs from Sections 2–6 and Appendices B–F of `Main.tex` (`arXiv:2502.04662v1`) are formalized in namespace `Papers.arxiv_2502_04662`, together with concrete non-vacuity witnesses on two-state chains (`Fin 2`).
- **Simulation plots**: Section 3 (Figure 1) and Appendix G (`\label{app:Sims}`, Figures 2–3, `\label{fig:sim1}` and `\label{fig:sim2}`) present synthetic empirical MSE plots rather than mathematical theorems and are outside formal theorem scope.
- **Note**: One literal statement discrepancy in Appendix B (`\label{lemma:bernstein}`, `Main.tex:536–542`) is documented with a compiling counterexample and adjusted formulations in `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2502_04662` and are re-exported by [`Papers/arxiv_2502_04662.lean`](Papers/arxiv_2502_04662/):

- `Model.lean` — Markov reward processes, discounted value functions (`policyBellman`, `valueFunction`), trajectory integral representation, linear value function approximation (`featureMatrix`, `approxValue`, `IsNormalizedFeature`, `HasFullColumnRank`), single-sample `TD(0)` operators (`tdMatrix`, `tdRewardVec`, `tdDirection`, `tdStep`), and operator norm bound `norm_tdMatrix_le_two`.
- `SteadyState.lean` — Steady-state covariance (`featureCovCLM`), eigenvalue coercivity (`IsMinEigenvalueBound`), steady-state operators (`steadyTDMatrix`, `steadyTDRewardVec`, `steadyTDDirection`), Lemma 2 (`inner_sub_steadyTDDirection_ge`), unique projected Bellman fixed point `tdFixedPoint`, and Assumption 1 (`IsErgodicMarkovChain`, `pos_of_isErgodicMarkovChain`).
- `AlgorithmDefs.lean` — Total-variation mixing time (`markovMixingTime`), `RUMEM` estimator and schedule (`rumemGap`, `rumemSubsampleCount`, `rumemEffectiveCorruption`, `rumemBucketCount`, `rumem`), operator mixing time (`condExpectedTDMatrix`, `operatorMixingTime`), and `Robust-TD` dynamic thresholding and iteration (`robustTDThreshold`, `robustRewardVec`, `robustTDDirection`, `robustTDIter`).
- `ConcentrationAndCoupling.lean` — Hoeffding's inequality, centered and uncentered Bernstein inequalities with a `Fin 200 → Bool` product-measure counterexample to the literal uncentered $2c\varepsilon/3$ bound (`exists_counterexample_uncentered_bernstein`), geometric total-variation mixing decay, `RUMEM` subsampling error bound, and sequential maximal coupling of subsampled Markov chains (`exists_coupling_subsampled_markov_iid`).
- `MinimaxLowerBound.lean` — Tabular Huber-contaminated MRP observation model (`TabularHuberMRP`) and information-theoretic minimax lower bound (`minimax_tabular_value_lower_bound`, `exists_minimax_tabular_value_lower_bound`, with explicit constant $\tilde{c} = 1/8$).
- `MarkovLinearSA.lean` — Almost-sure convergence of single-trajectory Markovian linear `TD(0)` under Robbins–Monro step sizes via geometric-resolvent Poisson potential and Robbins–Siegmund supermartingale convergence (`ae_tendsto_tdTrajectory_tdFixedPoint_of_robbinsMonro`).
- `Vulnerability.lean` — Theorem 1 (vulnerability of vanilla `TD(0)` under Huber reward contamination): almost-sure convergence to the convexly perturbed fixed point `corruptedTDFixedPoint`, explicit target-hitting attack vector `adversarialCorruptionVec` (`exists_corruptedReward_ae_tendsto_vanillaTDIter`), and a `Fin 2` witness.
- `RobustMeanEstimation.lean` — Theorem 2 (performance of `RUMEM` under noisy Huber-contaminated Markovian data) with explicit universal constant `rumemUniversalConst = 150` (`rumem_error_prob_le_of_huberProcess`, `exists_rumem_error_bound`) and a `Fin 2` witness.
- `RobustTDError.lean` — Logarithmic operator mixing-time bound (`operatorMixingTime_le_of_isErgodicMarkovChain`), canonical online Huber-TD trajectory law (`onlineHuberTDLaw`), Markov history $\sigma$-algebra (`tdHistorySigma`), adversarial reward-vector perturbation bound (Lemma 1 / Lemma 6, `integral_norm_robustRewardVec_sub_sq_le`), and one-step expected MSE recursion (Lemma 7, `integral_tdErrorSq_succ_le`).
- `RobustTDMarkovBias.lean` — Deterministic pathwise drift bounds (Lemma 8, `norm_robustTDIter_sub_lag_sq_le`, `tdErrorSq_burnIn_add_lag_le`) and conditional Markovian bias expectation bound (Lemma 9, `integral_markovBiasTerm_le`).
- `RobustTDConvergence.lean` — Theorem 3 (finite-time MSE convergence bound for `Robust-TD`: `robustTD_mse_bound_of_huberProcess`, `robustTD_mse_bound_onlineLaw`, `exists_robustTD_mse_bound`) and an explicit two-state non-vacuity witness (`witness_flipChainFinTwo_robustTD`).
