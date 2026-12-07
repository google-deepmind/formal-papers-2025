# Robust Density Estimation over Star-Shaped Density Classes (`arXiv:2501.10025v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Xiaolong Liu and Matey Neykov**, *Robust density estimation over star-shaped density classes*, `arXiv:2501.10025v1` (`math.ST`, `main.tex`, compiled lines 1–1198 ending at `\end{document}`).

All declarations are packaged in `namespace Papers.arxiv_2501_10025`, exported via [`Papers/arxiv_2501_10025.lean`](Papers/arxiv_2501_10025/), and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization record for **Xiaolong Liu and Matey Neykov**, *Robust density estimation over star-shaped density classes*, `arXiv:2501.10025v1` (`main.tex`, compiled lines 1–1198 ending at `\end{document}`). All counterexample and repaired proofs below rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing Star-Center Hypothesis in Proposition 2.21 (`main.tex:605-607`, `190-192`, `611-613`)

### Source Claim and Discrepancy

In **Proposition 2.21** (*Extending results to $\mathcal{F}_B^{[0,\beta]}$*, `main.tex:605-607`; see also the remarks at `main.tex:190-192` and `main.tex:611-613`), the paper states that for a star-shaped class $\mathcal{F} \subseteq \mathcal{F}_B^{[0,\beta]}$ satisfying Condition 1 (`main.tex:128-134`), if there exists at least one density $f_\alpha \in \mathcal{F}$ bounded below by $\alpha > 0$, then the robust minimax squared-$L_2$ rate remains $\max\{\tau^{*2} \wedge d^2, \epsilon \wedge d^2\}$.

The half-lift argument sketched in the remark (`main.tex:611-613`, adapting Proposition 13 of Shrotriya and Neykov 2023) considers the transformed class $\mathcal{G} := \{(f_\alpha + f)/2 : f \in \mathcal{F}\} \subseteq \mathcal{F}_B^{[\alpha/2,\beta]}$. While this step preserves $\mathcal{G} \subseteq \mathcal{F}$ automatically when $\mathcal{F}$ is convex, for a merely **star-shaped** class $\mathcal{F}$ it requires $f_\alpha$ itself to be a **star center** of $\mathcal{F}$ (`StarConvex ℝ f_α F`). When $\mathcal{F}$ is star-shaped only around another density $f_0 \in \mathcal{F}$ that vanishes on part of $B$, the midpoint $(f_\alpha + f)/2$ need not lie in $\mathcal{F}$, and the minimax rate can drop strictly below $\tau^{*2} \wedge d^2$.

### Formalized Counterexample (Standard Lean Axioms)

- **Class construction** (`Papers/arxiv_2501_10025/ZeroLowerBoundClass.lean`): On $B = [0, 1]$ with the normalized Lebesgue probability measure `unitIntervalProbMeasure`, `zeroLowerStarClass` is the union of line segments from `zeroCenterDensity` (equal to $2$ on $[0, 1/2]$ and $0$ on $(1/2, 1]$) to `constOneDensity` ($x \mapsto 1$) and to $2^s$ disjoint dyadic spike perturbations `spikeDensity s k` supported on $(3/4, 1]$ for all $s \ge 1$.
  - `zeroLowerStarClass` lies in `ambientDensityClass unitIntervalProbMeasure 0 2`, is star-shaped around `zeroCenterDensity`, contains the $\alpha$-lower-bounded density `constOneDensity` ($\alpha = 1$), and satisfies `IsConditionOptimal unitIntervalProbMeasure zeroLowerStarClass N ε (1 / 4) 8` for all $N \ge 1$ and $\epsilon \le 1/3$ (`isConditionOptimal_zeroLowerStarClass`).
  - Near `zeroCenterDensity`, the dyadic spikes generate local $L_2$ packing entropy at least $s \log 2$, giving $((s \log 2) / (2 N_s)) \le \min(\tau^{*2}, d^2)$ along calibrated sample sizes $N_s =$ `spikeSampleSize s` (`mul_log_two_div_le_min_tauStar_sq_zeroLowerStarClass`).
- **Disproof** (`Papers/arxiv_2501_10025/ZeroLowerBoundCounterexample.lean`):
  - `Papers.arxiv_2501_10025.proposition_zero_lower_bound_counterexample` constructs the two-regime estimator `fastStarEstimator` (which identifies an active spike on $(3/4, 1]$ from a single sample hit) and proves that for every $c \ge 1$ and every proposed lower-bound constant $C_{\mathrm{lo}} > 0$, there exists $N \ge 1$ at $\epsilon = 0$ where:
    $$\mathrm{uncorruptedMinimaxRisk} = \mathrm{robustMinimaxRiskDet} = \mathrm{robustMinimaxRiskRand} < C_{\mathrm{lo}} \cdot \max\{\min(\tau^{*2}, d^2), \min(0, d^2)\}.$$

### Adjusted Formulation and Downstream Results

Adding the explicit hypothesis that the $\alpha$-lower-bounded density $f_\alpha \in \mathcal{F}$ is a star center of $\mathcal{F}$ (`StarConvex ℝ f_α F`) makes $\mathcal{G} = \mathrm{halfLiftClass}\,f_\alpha\,\mathcal{F} \subseteq \mathcal{F}$ valid and yields the full two-sided optimal minimax rate:

- **Half-lift structural transfer & minimax lower bound** (`Papers/arxiv_2501_10025/ZeroLowerBoundReduction.lean`):
  - `halfLiftClass_subset`, `starConvex_halfLiftClass`, `halfLiftClass_subset_ambient`, `l2Diam_halfLiftClass`, `localPackingNumber_halfLiftClass`, `tauStar_halfLiftClass_le`, `isConditionOptimal_halfLiftClass`.
  - `robust_minimax_rate_zero_lower_bound_lower` proves $(1/4) \cdot C_{\mathrm{lo}}(\alpha/2, c, c_0/4) \cdot \mathrm{rate}_{\mathcal{F}} \le \mathrm{robustMinimaxRiskDet} \le \mathrm{robustMinimaxRiskRand}$.
- **Randomized coin-flip coupling estimator & minimax upper bound** (`Papers/arxiv_2501_10025/ZeroLowerBoundCoupling.lean`, `Papers/arxiv_2501_10025/ZeroLowerBoundRepair.lean`):
  - `coinFlipSieveKernel` mixes the observed sample with auxiliary draws from $P_{f_\alpha}^N$ using independent $\mathrm{Bernoulli}(1/2)$ coin flips, evaluates the multistage sieve estimator on `halfLiftClass f_α F`, and rescales $u \mapsto 2u - f_\alpha$.
  - `robust_minimax_rate_zero_lower_bound_upper` establishes the matching $4 \cdot C_{\mathrm{up}}(\alpha/2, \beta, c, \varphi) \cdot \mathrm{rate}_{\mathcal{F}}$ upper bound.
  - `robust_minimax_rate_zero_lower_bound_repaired` establishes the full two-sided minimax rate sandwich under `StarConvex ℝ f_α F`, and `zeroLowerBoundRepair_nonvacuity` exhibits a concrete non-vacuity witness on `ambientDensityClass unitIntervalProbMeasure 0 2`.

## Source & Attribution

- **Title**: *Robust density estimation over star-shaped density classes*
- **Author(s)**: Xiaolong Liu, Matey Neykov
- **Copyright**: Copyright © 2025 Xiaolong Liu, Matey Neykov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.10025 (`arXiv:2501.10025`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

- **Standard Lean axioms**: Every theorem in `Papers.arxiv_2501_10025` compiles without `sorry` and depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Compiled source boundary**: Only the compiled document in `main.tex` up to `\end{document}` (`main.tex:1198`) is in scope; uncompiled text after `\end{document}` is excluded.
- **Zero-lower-bound formalization note & adjusted formulation** (see [Formalization Notes](#formalization-notes)): Proposition 2.21 (`main.tex:605-607`; remarks `main.tex:190-192, 611-613`) omits requiring the $\alpha$-lower-bounded density $f_\alpha \in \mathcal{F}$ to be a star center of $\mathcal{F}$.
  - [`proposition_zero_lower_bound_counterexample`](Papers/arxiv_2501_10025/ZeroLowerBoundCounterexample.lean) constructs an explicit counterexample class `zeroLowerStarClass` on `[0, 1]` satisfying every stated assumption (with $f_\alpha = 1 \in \mathcal{F}$ not a star center) where the minimax risk at $\epsilon = 0$ is $O(1/N) \ll \tau^{*2} \wedge d^2$.
  - [`robust_minimax_rate_zero_lower_bound_repaired`](Papers/arxiv_2501_10025/ZeroLowerBoundRepair.lean) proves the repaired two-sided optimal minimax rate under the sharp hypothesis `StarConvex ℝ f_α F`, using the half-lift reduction `halfLiftClass f_α F` and randomized coin-flip coupling kernel `coinFlipSieveKernel`, together with the concrete witness `zeroLowerBoundRepair_nonvacuity`.

## Module Overview

- [`Papers/arxiv_2501_10025.lean`](Papers/arxiv_2501_10025/): Top-level export module publicly importing all 14 leaves.
- [`Papers/arxiv_2501_10025/Defs.lean`](Papers/arxiv_2501_10025/Defs.lean): Ambient bounded density class `ambientDensityClass`, $L_2(\mu)$-pseudometric carrier `L2Member`, total variation and $L_2$ diameters, packing numbers, `localMetricEntropy`, $\tau^*$, TV–$L_2$ modulus `xiEpsilon`, `IsConditionOptimal`, adversarial corruption models `IsDetCorrupt` / `IsRandCorrupt`, minimax risks, and concrete `[0, 1]` witness `piecewiseOptimalDensity`.
- [`Papers/arxiv_2501_10025/KLEquivalence.lean`](Papers/arxiv_2501_10025/KLEquivalence.lean): $h(\gamma)$ integral representation, KL–$L_2$ equivalence (`kl_l2_lower`, `kl_l2_upper`, `kl_l2_equivalence`), squared Hellinger–$L_2$ equivalence (`hellingerSq_l2_lower`, `hellingerSq_l2_upper`), and log-likelihood second-moment bound.
- [`Papers/arxiv_2501_10025/LowerBounds.lean`](Papers/arxiv_2501_10025/LowerBounds.lean): Fano's inequality for bounded densities (`fano_inequality_density`), general local-metric-entropy minimax lower bound (`minimax_lower_bound_general`, `minimax_lower_bound_general_det`), two-sided `xiEpsilon` bounds, adversarial corruption lower bound (`corruption_lower_bound_det`), and Condition-1 corollary (`corruption_lower_bound_of_conditionOptimal_det`).
- [`Papers/arxiv_2501_10025/TreeSieve.lean`](Papers/arxiv_2501_10025/TreeSieve.lean): Greedy $L_2(\mu)$ pruning (`pruneList`), `PrunedSieveTree` construction (`buildPrunedSieveTree`), offspring and ball cardinality bounds (`prunedTree_offspring_card_le`, `prunedTree_level_ball_card_le`, `prunedTree_levelSet_inter_ball_encard_le`), path diameter bounds, and `[0, 1]` non-vacuity witness.
- [`Papers/arxiv_2501_10025/LikelihoodConcentration.lean`](Papers/arxiv_2501_10025/LikelihoodConcentration.lean): Group log-likelihood test (`groupBetterProp`, `canonicalGroups`), single-group and full-partition Bernstein/Chernoff concentration (`group_likelihood_concentration_exact`, `group_likelihood_concentration`), and tournament selection concentration (`bestCandidateIdx`, `maximum_likelihood_concentration`).
- [`Papers/arxiv_2501_10025/SieveEstimator.lean`](Papers/arxiv_2501_10025/SieveEstimator.lean): Dyadic sieve thresholds `sieveRateThreshold`, stopping level `sieveStopLevel`, tree-traversal estimator `sieveEstimatorKernel`, Borel measurability (`measurable_sieveEstimatorL2`), and level concentration (`sieve_level_concentration`).
- [`Papers/arxiv_2501_10025/UpperBound.lean`](Papers/arxiv_2501_10025/UpperBound.lean): Integrated tail risk bound (`sieve_expected_sq_error_bound`), randomized and deterministic sieve minimax upper bounds (`multistage_sieve_upper_bound_rand`, `multistage_sieve_upper_bound_det`, `multistage_sieve_upper_bound_tree_uncond`), and local-entropy parameter matching (`sieveStopLevel_le_of_two_mul`).
- [`Papers/arxiv_2501_10025/MinimaxRate.lean`](Papers/arxiv_2501_10025/MinimaxRate.lean): High-corruption group concentration up to $\epsilon < 1/2$ (`gammaCorruptRate`), small-$\epsilon$ domination lemma (`minimax_rate_small_epsilon_lemma`), full two-sided minimax rate theorem (`robust_minimax_rate_tree`, `robust_minimax_rate`), and concrete non-vacuity witness `minimax_rate_nonvacuity`.
- [`Papers/arxiv_2501_10025/LossExtensions.lean`](Papers/arxiv_2501_10025/LossExtensions.lean): Proper estimator risks (`robustProperMinimaxRiskDet`, `robustProperMinimaxRiskRand`) and minimax rate extensions for proper $L_2(\mu)$, forward KL, reverse KL, and squared Hellinger losses (`robust_minimax_rate_proper_l2`, `robust_minimax_rate_kl`, `robust_minimax_rate_kl_rev`, `robust_minimax_rate_hellinger`, `loss_extensions_nonvacuity`).
- [`Papers/arxiv_2501_10025/ZeroLowerBoundClass.lean`](Papers/arxiv_2501_10025/ZeroLowerBoundClass.lean): Counterexample star-shaped density class `zeroLowerStarClass` on `[0, 1]`, verification of all standing/Condition-1 hypotheses (`isConditionOptimal_zeroLowerStarClass`), and dyadic spike local-entropy lower bound.
- [`Papers/arxiv_2501_10025/ZeroLowerBoundCounterexample.lean`](Papers/arxiv_2501_10025/ZeroLowerBoundCounterexample.lean): Fast two-regime estimator `fastStarEstimator`, $O(1/N)$ uncorrupted minimax risk bound, zero-corruption minimax risk identities, and main disproof `proposition_zero_lower_bound_counterexample`.
- [`Papers/arxiv_2501_10025/ZeroLowerBoundReduction.lean`](Papers/arxiv_2501_10025/ZeroLowerBoundReduction.lean): Small-$\epsilon$ TV–$L_2$ realization (`exists_pair_probTvDist_eq_of_lt_half_tvDiam`), half-lift map/class structural transfer (`halfLiftMap`, `halfLiftClass`), and zero-lower-bound minimax lower bound (`robust_minimax_rate_zero_lower_bound_lower`).
- [`Papers/arxiv_2501_10025/ZeroLowerBoundCoupling.lean`](Papers/arxiv_2501_10025/ZeroLowerBoundCoupling.lean): Coin-flip coupling kernel `coinFlipSieveKernel`, Markov kernel instance proof, diameter bound, and coupled tail risk bound `halfEstKernel_sieve_risk_bound`.
- [`Papers/arxiv_2501_10025/ZeroLowerBoundRepair.lean`](Papers/arxiv_2501_10025/ZeroLowerBoundRepair.lean): Repaired zero-lower-bound upper bound (`robust_minimax_rate_zero_lower_bound_upper`), full two-sided repaired minimax rate (`robust_minimax_rate_zero_lower_bound_repaired`), and non-vacuity witness (`zeroLowerBoundRepair_nonvacuity`).

## Source Correspondence

| Source Item (`main.tex`) | Line Range | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Condition 1 (Condition for optimality) | 128–134 | `xiEpsilon`, `IsConditionOptimal` | `Defs.lean` |
| Remark (modulus bounds) | 136–138 | `xiEpsilon_le_three_mul_sub_mul`, `eps_sq_le_xiEpsilon` | `LowerBounds.lean` |
| Remark (example satisfying Condition 1) | 140–154 | `piecewiseOptimalDensity`, `isConditionOptimal_piecewiseOptimal` | `Defs.lean` |
| Definition (Ambient density class $\mathcal{F}_B^{[\alpha,\beta]}$) | 159–172 | `ambientDensityClass`, `L2Member`, `l2Diam` | `Defs.lean` |
| Remark (small-$\epsilon$ TV–$L_2$ modulus) | 174–176 | `exists_pair_probTvDist_eq_of_lt_half_tvDiam` | `ZeroLowerBoundReduction.lean` |
| Core Problem & Minimax Rate | 182–188, 577–580 | `IsDetCorrupt`, `IsRandCorrupt`, `robustMinimaxRiskDet`, `robustMinimaxRiskRand`, `tauStar` | `Defs.lean` |
| Definition 2.1 (KL-divergence) | 243–249 | `toReal_klDiv_densityMeasure_eq` | `KLEquivalence.lean` |
| Lemma 2.2 (KL–$L_2$ equivalence) | 252–266 | `hRatio`, `klLowerConst`, `kl_l2_lower`, `kl_l2_upper`, `kl_l2_equivalence` | `KLEquivalence.lean` |
| Lemma 2.3 (Fano's inequality) | 271–279 | `mutualInfoSample_le_mul_mutualInfoSingle`, `fano_inequality_density` | `LowerBounds.lean` |
| Definitions 2.4–2.5 (Packing numbers & local metric entropy) | 294–308 | `l2PackingNumber`, `localPackingNumber`, `localMetricEntropy` | `Defs.lean` |
| Lemma 2.6 / Lemma A.1 (General minimax lower bound) | 312–316, 632–648 | `minimax_lower_bound_general`, `minimax_lower_bound_general_det` | `LowerBounds.lean` |
| Lemma 2.8 / Lemma A.2 (Corruption lower bound) | 324–330, 650–806 | `corruption_lower_bound_det` | `LowerBounds.lean` |
| Corollary 2.9 (Condition-1 corruption lower bound) | 343–348 | `corruption_lower_bound_of_conditionOptimal_det` | `LowerBounds.lean` |
| Remark 2.10 (group size $\epsilon < 1/2$) | 360–362 | `gammaCorruptRate`, `gammaCorruptDeltaConst`, `group_likelihood_concentration_of_gamma_exact`, `group_likelihood_concentration_gt_one_third` | `MinimaxRate.lean` |
| Remark 2.11 (log-likelihood well-definedness) | 366–372 | `log_div_mem_Icc_of_mem_ambient` | `LikelihoodConcentration.lean` |
| Lemma 2.12 / Lemma B.1 (Group log-likelihood concentration) | 374–407, 809–907 | `group_likelihood_concentration_exact`, `group_likelihood_concentration` | `LikelihoodConcentration.lean` |
| Lemma 2.13 / Lemma B.2 (Maximum likelihood concentration) | 412–426, 910–952 | `bestCandidateIdx`, `maximum_likelihood_concentration` | `LikelihoodConcentration.lean` |
| Algorithm 1 (Pruned tree multistage sieve estimator) | 430–499 | `PrunedSieveTree`, `buildPrunedSieveTree`, `sieveEstimatorKernel` | `TreeSieve.lean`, `SieveEstimator.lean` |
| Lemma 2.14 (Offspring cardinality bound) | 527–529 | `prunedTree_offspring_card_le`, `prunedTree_offspring_cover` | `TreeSieve.lean` |
| Lemma 2.15 (Level ball cardinality bound) | 531–533 | `prunedTree_level_ball_card_le`, `prunedTree_levelSet_inter_ball_encard_le` | `TreeSieve.lean` |
| Lemma B.3 (Concentration for large $\delta$) | 954–996 | `sieve_level_concentration_clean_event`, `sieve_level_concentration` | `SieveEstimator.lean` |
| Lemma B.4 (Integrated tail risk bound) | 998–1048 | `sieve_expected_sq_error_bound` | `UpperBound.lean` |
| Theorem 2.16 / Theorem B.5 (Upper bound rate) | 549–563, 1052–1115 | `multistage_sieve_upper_bound_rand`, `multistage_sieve_upper_bound_det`, `multistage_sieve_upper_bound_tree_uncond` | `UpperBound.lean` |
| Remark 2.17 (local-entropy parameter matching) | 568–574 | `sieveCondProp_le_of_two_mul`, `sieveStopLevel_le_of_two_mul` | `UpperBound.lean` |
| Lemma 2.18 / Lemma C.1 (Small-$\epsilon$ minimax rate lemma) | 583–587, 1118–1131 | `minimax_rate_small_epsilon_lemma` | `MinimaxRate.lean` |
| Theorem 2.19 / Theorem C.2 (Minimax rate) | 591–596, 1133–1196 | `robust_minimax_rate_tree`, `robust_minimax_rate`, `minimax_rate_nonvacuity` | `MinimaxRate.lean` |
| Remark 2.20 (KL and Hellinger loss extensions) | 598–600 | `robust_minimax_rate_proper_l2`, `robust_minimax_rate_kl`, `robust_minimax_rate_kl_rev`, `robust_minimax_rate_hellinger` | `LossExtensions.lean` |
| Proposition 2.21 (Extending results to $\mathcal{F}_B^{[0,\beta]}$) & Remarks | 605–607, 190–192, 611–613 | Counterexample: `proposition_zero_lower_bound_counterexample`; Repaired (`StarConvex ℝ f_α F`): `robust_minimax_rate_zero_lower_bound_lower`, `robust_minimax_rate_zero_lower_bound_upper`, `robust_minimax_rate_zero_lower_bound_repaired` | `ZeroLowerBoundCounterexample.lean`, `ZeroLowerBoundReduction.lean`, `ZeroLowerBoundRepair.lean` |
