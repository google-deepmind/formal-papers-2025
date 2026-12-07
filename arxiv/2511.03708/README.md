# The Adaptivity Barrier in Batched Nonparametric Bandits (`arXiv:2511.03708v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Rong Jiang and Cong Ma, *"The Adaptivity
Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown Margin"*,
`arXiv:2511.03708v2` (2025-11-10).

## Source & Attribution

- **Title**: *The Adaptivity Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown Margin*
- **Author(s)**: Rong Jiang, Cong Ma
- **Copyright**: Copyright © 2025 Rong Jiang, Cong Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03708 (`arXiv:2511.03708`, version `arXiv:2511.03708v2`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

- **Compiled source coverage**: Formalizes every formalizable compiled definition, distributional assumption, algorithm, proposition, lemma, theorem, and corollary in `main.tex` (`arXiv:2511.03708v2`, lines 1–3528 up to `\end{document}`), including:
  - Problem setup, distributional classes (`HasBoundedDensity`, `IsHolderSmooth`, `HasMargin`), adaptive `M`-batch policies (`BatchedPolicy`), regret inflation `RI(Γ, π)`, and Proposition 1 (`propo_alpha`, `propo_alpha_gt`, `propo_alpha_le`).
  - Oracle minimax rates for both `α = ∞` and `α ≤ d / β` (`thm_lower_bound_extend`, `proposition_oracle_rate`).
  - Full convex/variational analysis of `ψ_{M, K}^\star` (`proposition_opt_prop`, `prop_equiv_variational`, `prop_optexp_control`, `lemma_precondition`, `lemma_delta_ratio`, `prop_monot`, and monotonicity in `d, β`).
  - Both literal `BaSEDB` (`paperBaSEDBPolicy`) and the repaired neighbor-regularized `RoBIN` (`roBINPolicy`, instantiated into the concrete fixed-grid policy `rbalgPolicy`), clean events, tree regret decomposition (`lem_basedb_regret_finite`, `lem_basedb_regret_top`), and the upper bound `thm_c_ratio_upper`.
  - Complete lower-bound machinery (`StripeLayout`, `hardBandit`, prefix TV and coin-model χ²/Pinsker bounds, `lemma_consecutive_family_tv`, `lemma_exist_i`, `thm_main_lower`).
  - Main regret inflation characterization (`thm_main`), doubly logarithmic batch phase transition (`corollary_log_log_T`), and general knowledge-set extensions (`thm_general_K_adaptive`, `thm_general_K_fixed`).
- **Illustrations and draft comments**: Numerical simulation figures in Section 3.5 and Appendix B.2.4 (Figures 1–2 and the last/second-last `γ` plots) and commented-out draft TeX remarks are not theorem claims and lie outside formal proof scope. Non-asymptotic threshold conditions are made explicit alongside small-horizon complements, and four statement discrepancies found in the compiled text are accompanied by machine-checked counterexamples and repaired variants documented in [`## Formalization Notes`](#formalization-notes).

## Module Map

- [`Papers/arxiv_2511_03708/`](Papers/arxiv_2511_03708/) — standalone Lean 4 module tree (35 modules, no umbrella `.lean`).
- [`ProblemSetup.lean`](Papers/arxiv_2511_03708/ProblemSetup.lean) — unit cube covariates, `ContextualBandit`, distributional assumptions (`envClass`), adaptive `BatchedPolicy`, `runPolicy`, `expectedRegret`, `oracleRegret`, `regretInflation`, `batchGamma`, `oracleExponent`, `propo_alpha_gt`.
- `CoinModel/`:
  - [`Laws.lean`](Papers/arxiv_2511_03708/CoinModel/Laws.lean) — coin-model null/alternative laws (`coinNullLaw`, `coinParamLaw`, `coinAltLaw`) and multinomial coin counts.
  - [`Moments.lean`](Papers/arxiv_2511_03708/CoinModel/Moments.lean) — signed/symmetrized likelihood-ratio factors (`coinFactor`, `symCoinFactor`, `coinMixFactor`), first/second binomial moments, and Radon–Nikodym formulas.
  - [`ChiSqTV.lean`](Papers/arxiv_2511_03708/CoinModel/ChiSqTV.lean) — multinomial negative association, hypergeometric MGF second-moment bound, Pearson `χ²` bound, and Pinsker TV bound (`probTvDist_coinNullLaw_coinAltLaw_le`).
- `Variational/`:
  - [`GeomPoly.lean`](Papers/arxiv_2511_03708/Variational/GeomPoly.lean) — feasible `γ`-interval `[gMin, gMax]` and derivatives/convexity of `hFun`.
  - [`Objective.lean`](Papers/arxiv_2511_03708/Variational/Objective.lean) — exponent grid `uGrid`, `uGridInterior`, `psiObj`, `optExp`, continuity, convexity, existence of minimizers, positivity.
  - [`Structure.lean`](Papers/arxiv_2511_03708/Variational/Structure.lean) — Danskin subdifferential, `normalCone`, `lemma_no_missing_dir`, `lemma_active_lessthan_max`, `proposition_opt_prop`.
  - [`System.lean`](Papers/arxiv_2511_03708/Variational/System.lean) — univariate envelope `phiM`, unique minimizer `optGridStd`, `prop_equiv_variational`, `lemma_u1_lb_strengthen`, `lem_u1_upper_bound`, `prop_optexp_control`, `lemma_delta_ratio`.
  - [`Precondition.lean`](Papers/arxiv_2511_03708/Variational/Precondition.lean) — `lemma_uM_greater_one`, `lemma_g_shift_bound`, `lemma_direct_last_ineq`, and `lemma_precondition` (`M ≥ 3`).
  - [`Monotonicity.lean`](Papers/arxiv_2511_03708/Variational/Monotonicity.lean) — monotonicity of `optExpStd` in `(d, β)` and strict decrease `optExpStd d (M + 1) β < optExpStd d M β` for `1 ≤ M ≤ 4` (`prop_monot`).
- `Algorithm/`:
  - [`CovariateTree.lean`](Papers/arxiv_2511_03708/Algorithm/CovariateTree.lean) — hierarchical split-factor cells and `3^d`-neighbor bounded-density mass lower bound.
  - [`BaSEDB.lean`](Papers/arxiv_2511_03708/Algorithm/BaSEDB.lean) — empirical statistics, literal `paperBaSEDBPolicy`, smooth neighbor-regularized `roBINPolicy`, split-factor/grid maps.
  - [`CleanEvents.lean`](Papers/arxiv_2511_03708/Algorithm/CleanEvents.lean) — multiplicative Chernoff visit concentration (`lemma_clean_event_1`, `roBIN_clean_visits_prob`).
  - [`CylinderHoeffding.lean`](Papers/arxiv_2511_03708/Algorithm/CylinderHoeffding.lean) — visit-index cylinder Hoeffding deviation bounds.
  - [`PaperElimEvents.lean`](Papers/arxiv_2511_03708/Algorithm/PaperElimEvents.lean) — literal `BaSEDB` elimination events, repaired `lemma_clean_event_2`, and two formalization-note counterexamples.
  - [`RoBINElimEvents.lean`](Papers/arxiv_2511_03708/Algorithm/RoBINElimEvents.lean) — unconditional `RoBIN` Hoeffding and smooth elimination guarantees.
  - [`RegretUpperBound.lean`](Papers/arxiv_2511_03708/Algorithm/RegretUpperBound.lean) — tree regret decomposition, `lem_basedb_regret_finite`, `lem_basedb_regret_top`, `refinePolicy`.
  - [`UpperBound.lean`](Papers/arxiv_2511_03708/Algorithm/UpperBound.lean) — greedy schedule analysis, `roBINSmallPolicy`, `roBINRefinedPolicy`, `rbalgPolicy`, `robin_upper_bound_with_budget`, `robin_fixedGrid_upper_bound`, `thm_c_ratio_upper`.
- `LowerBound/`:
  - [`StripeGeometry.lean`](Papers/arxiv_2511_03708/LowerBound/StripeGeometry.lean) — `StripeLayout`, `equalStripeSpec`, `splitStripeSpec`, `hardCovariateLaw`, `HasBoundedDensity`.
  - [`HardInstances.lean`](Papers/arxiv_2511_03708/LowerBound/HardInstances.lean) — `bumpPhi`, `bumpConst`, `hardBandit`, smoothness/margin verification (`prop_smooth_margin`), `propo_alpha_le`, `propo_alpha`, and two formalization-note counterexamples.
  - [`PrefixTV.lean`](Papers/arxiv_2511_03708/LowerBound/PrefixTV.lean) — prefix causality, `badBatchEvent` partition, single-bin TV bound, Step 3 Le Cam localization (`step3_leCam_microBall_lower_bound`).
  - [`Schedule.lean`](Papers/arxiv_2511_03708/LowerBound/Schedule.lean) — lower-bound schedule `lowerCut`, `LowerHorizonCond`, single-bin TV and coin-model thresholds.
  - [`Indistinguishability.lean`](Papers/arxiv_2511_03708/LowerBound/Indistinguishability.lean) — `mixFullLaw`, `mixPrefixSampleLaw`, `lemma_consecutive_family_tv`, `lemma_exist_i`.
  - [`RegretLowerBound.lean`](Papers/arxiv_2511_03708/LowerBound/RegretLowerBound.lean) — mixture decomposition, `small_T_or_singleton_lower_bound`, `lower_of_mixFullLaw_badBatch`, `thm_main_lower`.
  - [`GeneralKSchedule.lean`](Papers/arxiv_2511_03708/LowerBound/GeneralKSchedule.lean) — general-`K` schedules, fixed-grid determinism (`runPolicy_grid_const_of_isFixedGrid`), `lemma_exist_i_fixed_grid`.
  - [`GeneralKIndistinguishability.lean`](Papers/arxiv_2511_03708/LowerBound/GeneralKIndistinguishability.lean) — adaptive general-`K` coin TV and `lemma_exist_i_gen`.
  - [`GeneralKLowerBound.lean`](Papers/arxiv_2511_03708/LowerBound/GeneralKLowerBound.lean) — `thm_general_K_fixed_lower`, `thm_general_K_adaptive_lower`.
- `OracleRates/`:
  - [`FiniteLayout.lean`](Papers/arxiv_2511_03708/OracleRates/FiniteLayout.lean), [`TwoPointTop.lean`](Papers/arxiv_2511_03708/OracleRates/TwoPointTop.lean), [`Upper.lean`](Papers/arxiv_2511_03708/OracleRates/Upper.lean), [`OnlineLower.lean`](Papers/arxiv_2511_03708/OracleRates/OnlineLower.lean), [`Lower.lean`](Papers/arxiv_2511_03708/OracleRates/Lower.lean), and [`OracleRates.lean`](Papers/arxiv_2511_03708/OracleRates.lean) — `lemma_se_mab`, `thm_lower_bound_extend`, `proposition_oracle_rate`.
- [`MainTheorems.lean`](Papers/arxiv_2511_03708/MainTheorems.lean) — `thm_main` and `corollary_log_log_T`.
- [`Extensions.lean`](Papers/arxiv_2511_03708/Extensions.lean) — `thm_general_K_adaptive` and `thm_general_K_fixed`.

Canonical reusable components were factored into the `PaperLib` library modules:
`PaperLib.Probability.Independence.Multinomial`, `PaperLib.Optimization.Minimax.CompactDanskinSubdiff`, `PaperLib.InformationTheory.KullbackLeibler.{BinaryJeffreys,DivergenceBounds,ProductTotalVariation}`, `PaperLib.MeasureTheory.Group.TranslationOverlap`, `PaperLib.Probability.StatisticalMechanics.DobrushinRetraction`, and `PaperLib.Probability.Concentration.MultiplicativeChernoff`.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Assumption 1 (Bounded density) (L328–338) | `HasBoundedDensity` | `ProblemSetup.lean` |
| Assumption 2 (Smoothness) (L343–348) | `IsHolderSmooth` | `ProblemSetup.lean` |
| Assumption 3 (Margin) (L355–361) | `HasMargin`, `envClass` | `ProblemSetup.lean` |
| Proposition 1 (L372–380) | `propo_alpha_gt`, `propo_alpha_le`, `propo_alpha` | `ProblemSetup.lean`, `LowerBound/HardInstances.lean` |
| Proposition 2, Eq. (4) (L424–430) | `proposition_oracle_rate`, `proposition_oracle_rate_policy` | `OracleRates.lean` |
| Definition 1 (Regret inflation) (L443–453) | `marginKnowledgeSet`, `oracleRegret`, `regretInflation` | `ProblemSetup.lean` |
| Theorem 1 (L525–542) | `thm_main`, `thm_main_lower`, `thm_c_ratio_upper` | `MainTheorems.lean` |
| Proposition 3 (L561–574) | `proposition_opt_prop`, `optExp_pos_of_nontrivial` | `Variational/Structure.lean`, `Variational/Objective.lean` |
| Proposition 4 (L588–593) | `prop_optexp_control` | `Variational/System.lean` |
| Corollary 1 (Section 3.4) (L602–608) | `corollary_log_log_T` | `MainTheorems.lean` |
| Algorithm 1 (`RoBIN`) (L679–702) | `paperBaSEDBPolicy`, `roBINPolicy`, `rbalgPolicy` | `Algorithm/BaSEDB.lean`, `Algorithm/UpperBound.lean` |
| Algorithm 2 (Node splitting and arm elimination) (L751–779) | `seEliminate`, `paperPostBatchArms`, `roBINPostArms` | `Algorithm/BaSEDB.lean` |
| Theorem 2 (L845–853) | `rbalgPolicy`, `thm_c_ratio_upper` | `Algorithm/UpperBound.lean` |
| Lemma 1 (L872–877) | `lem_basedb_regret_finite`, `lem_basedb_regret_top` | `Algorithm/RegretUpperBound.lean` |
| Proposition 5 (L921–931) | `prop_equiv_variational` | `Variational/System.lean` |
| Proposition 6 (L1088–1090) | `prop_smooth_margin`, `prop_smooth_margin_equalStripe` | `LowerBound/HardInstances.lean` |
| Lemma 2 (L1439–1442) | `probTvDist_prefixSampleLaw_hardBandit_le` | `LowerBound/PrefixTV.lean` |
| Lemma 3 (L1463–1467) | `lemma_exist_i` | `LowerBound/Indistinguishability.lean` |
| Lemma 4 (L1535–1541) | `lemma_consecutive_family_tv`, `lemma_consecutive_family_obs_tv` | `LowerBound/Indistinguishability.lean` |
| Lemma 5 (L1633–1637) | `chiSqDiv_coinAltLaw_coinNullLaw_le`, `probTvDist_coinNullLaw_coinAltLaw_le` | `CoinModel/ChiSqTV.lean` |
| Lemma 6 (L1758–1763) | `integral_symCoinFactor_binomial`, `integral_sq_symCoinFactor_binomial` | `CoinModel/Moments.lean` |
| Lemma 7 (L1811–1815) | `integral_rpow_card_inter_le_exp` | `PaperLib.Probability.Independence.Multinomial` |
| Theorem 3 (L1899–1910) | `thm_general_K_adaptive`, `thm_general_K_adaptive_lower` | `Extensions.lean`, `LowerBound/GeneralKLowerBound.lean` |
| Theorem 4 (L1923–1934) | `thm_general_K_fixed`, `thm_general_K_fixed_lower`, `robin_fixedGrid_upper_bound` | `Extensions.lean`, `LowerBound/GeneralKLowerBound.lean` |
| Proposition 7 (L1946–1948) | `prop_monot`, `optExpStd_one` | `Variational/Monotonicity.lean` |
| Lemma 8 (L2020–2025) | `lemma_se_mab`, `proposition_oracle_rate_top` | `OracleRates/TwoPointTop.lean` |
| Proposition 8 (L2073–2084) | `thm_lower_bound_extend`, `proposition_oracle_rate_finite_lower` | `OracleRates.lean`, `OracleRates/Lower.lean` |
| Lemma 9 (L2323–2327) | `lemma_no_missing_dir` | `Variational/Structure.lean` |
| Lemma 10 (L2396–2400) | `lemma_active_lessthan_max` | `Variational/Structure.lean` |
| Lemma 11 (L2514–2518) | `lemma_u1_lb_strengthen` | `Variational/System.lean` |
| Lemma 12 (L2550–2555) | `lem_u1_upper_bound` | `Variational/System.lean` |
| Lemma 13 (L2598–2603) | `lemma_precondition` | `Variational/Precondition.lean` |
| Lemma 14 (L2607–2608) | `lemma_delta_ratio` | `Variational/System.lean` |
| Lemma 15 (L2805–2811) | `lemma_uM_greater_one` | `Variational/Precondition.lean` |
| Lemma 16 (L2814–2819) | `lemma_g_shift_bound` | `Variational/Precondition.lean` |
| Lemma 17 (L2916–2925) | `lemma_direct_last_ineq` | `Variational/Precondition.lean` |
| Lemma 18 (L3313–3321) | `lemma_clean_event_1` (repaired), `roBIN_clean_visits_prob` | `Algorithm/CleanEvents.lean` |
| Lemma 19 (L3384–3389) | `lemma_clean_event_2` (repaired), `roBIN_clean_elim` | `Algorithm/PaperElimEvents.lean`, `Algorithm/RoBINElimEvents.lean` |

## Formalization Notes

The items below document mathematical statement discrepancies found in the compiled source `main.tex` (`arXiv:2511.03708v2`, 2025-11-10) together with machine-checked counterexamples and the repairs used in `Papers.arxiv_2511_03708`:

1. **Unhalved bump constant in Eq. (17) (`main.tex:1071`, `main.tex:2155`)**:
   - **Compiled statement**: Both Section 5.2 (Eq. (17), `main.tex:1071`) and Appendix A.4.1 (`main.tex:2155`) define the bump amplitude scaling constant as `D_φ = min(4^{-β} L, 1 / 4)` and claim that the multi-cell reward difference `f^{(1)}_{S,σ,i} - 1/2` is `(β, L)`-Hölder smooth.
   - **Discrepancy**: Because adjacent micro-cells `C_{m, j}` and `C_{m', j'}` can carry opposite signs `σ_{m, j} = +1` and `σ_{m', j'} = -1`, the difference `|f^{(1)}(x) - f^{(1)}(x')|` spans `2 D_φ w^β` across Euclidean distance `w / 2` (between points at radius `w / 4` inside adjacent cells). For `D_φ = 4^{-β} L`, this gives `2 D_φ w^β = 2 L (w / 4)^β = 2^{1 - β} L (w / 2)^β > L (w / 2)^β` whenever `β < 1`, violating the `(β, L)`-Hölder bound by a factor of `2^{1 - β}`.
   - **Compiling counterexample**: `Papers.arxiv_2511_03708.exists_unrepaired_bumpConst_not_holder` (`Papers/arxiv_2511_03708/LowerBound/HardInstances.lean`) constructs `d = 2`, `M = 2`, `β = 1/2`, `L = 1/2`, where `D_raw = min(4^{-1/2} · (1/2), 1/4) = 1/4`, yet two points in adjacent opposite-sign micro-cells violate `IsHolderSmooth f_raw (1/2) (1/2)`.
   - **Formalization repair**: Replacing `D_φ` with `bumpConst β L = min(4^{-β} L / 2, 1/4)` keeps all reward values in `[1/4, 3/4]` and establishes global `(β, L)`-Hölder smoothness (`StripeLayout.isHolderSmooth_hardBandit`) for every `0 < β ≤ 1` and `L > 0`.

2. **Level-`1` equal-width stripe margin threshold in Proposition 6 (`main.tex:1033–1035`, `main.tex:1088–1090`)**:
   - **Compiled statement**: Section 5.2 partitions `[0, 1]^d` into `M` equal-width stripes of width `1 / M` with `z_1 = 1` (`main.tex:1031–1035`), and Proposition 6 (`main.tex:1088–1090`) states that every `f^{(1)}_{S,σ,i} ∈ \mathcal{F}_i` satisfies the Tsybakov margin condition with parameter `α_i`, in particular `α_1 = ∞` (`\mathcal{F}_1 ⊆ Env_∞`).
   - **Discrepancy**: For `α_1 = ∞`, the Tsybakov margin condition requires `P_X(0 < |f^{(1)} - f^{(-1)}| ≤ δ) = 0` for all `δ ∈ (0, δ₀]`. Under equal stripe width `w_1 = 1 / M`, level-`1` bumps have height `δ_1 = D_φ M^{-β}`. Whenever `M` satisfies `D_φ M^{-β} ≤ δ₀` (which necessarily holds for large `M` under any `M`-independent `δ₀`), the level-`1` active micro-balls have positive `P_X`-mass while their separation `δ_1` lies inside `(0, δ₀]`.
   - **Compiling counterexample**: `Papers.arxiv_2511_03708.exists_equalStripe_level_one_not_hasMargin` (`Papers/arxiv_2511_03708/LowerBound/HardInstances.lean`) shows that for any equal-width stripe partition with `z_1 = 1`, nonempty `S_1`, and `bumpConst β L · M^{-β} ≤ δ₀`, level `1` fails `HasMargin ... ⊤ δ₀ D₀`, and exhibits an explicit `d = 1, M = 2, β = 1, L = 1, δ₀ = 1/4` witness.
   - **Formalization repair**: `splitStripeSpec` assigns stripe `1` width `1 / 2` (`z_1 = 1`) and splits the remaining `[1 / 2, 1]` equally among stripes `2, …, M` (each of width `1 / (2 (M - 1))`). Level `1` then has `M`-independent separation `δ_1 = D_φ 2^{-β}`, yielding both full class membership (`prop_smooth_margin`) and `M`-independent parameter compatibility (`δ₀ < D_φ 2^{-β}`, `cLow ≤ (1/4)^d`, `4^d ≤ cHigh`, `3 D_φ^{-d/β} ≤ D₀`).

3. **Boundary-grazing bins in Lemma 18 (`main.tex:3313–3340`)**:
   - **Compiled statement**: Lemma 18 (`main.tex:3313–3321`) claims that under Assumption 1 (`HasBoundedDensity`), with probability at least `1 - 1 / T`, every batch `i` and every active bin `C` satisfies `(1/2) m_{C, i}^\star ≤ m_{C, i} ≤ (3/2) m_{C, i}^\star`, deducing `m_{C, i}^\star ≥ c |C|^{-2β}` whenever `P_X(C) > 0` (`main.tex:3331–3339`).
   - **Discrepancy**: Assumption 1 (`main.tex:328–338`) only lower bounds `P_X(B_∞(x, r)) ≥ cLow r^d` for centers `x ∈ supp(P_X)`. A dyadic/grid bin `C` can overlap `supp(P_X)` on an arbitrarily thin boundary sliver (`0 < P_X(C) ≪ cLow |C|^d`), giving `0 < m_{C, i}^\star < 2 / 3`. When `0 < m_{C, i}^\star < 2 / 3`, the interval `[(1/2) m_{C, i}^\star, (3/2) m_{C, i}^\star]` contains no integers (`(0, 1)`), so the integer visit count `m_{C, i}` can never lie in `[(1/2) m^\star, (3/2) m^\star]` and `cleanVisitEvent` has probability `0`.
   - **Compiling counterexample**: `Papers.arxiv_2511_03708.exists_grazing_bin_clean_event_1_counterexample` (`Papers/arxiv_2511_03708/Algorithm/PaperElimEvents.lean`) constructs `d = 1`, `M = T = 2`, `g ≡ 2`, and `P_X = Unif([0, 3/5]) ∈ Env_∞`, where bin `[1/2, 1]` has `P_X(C) = 1/6 > 0` and `m^\star = 1/6 < 2/3`, causing `cleanVisitEvent` to hold with probability `0 < 1 - 1 / T`.
   - **Formalization repair**: Two complementary formalizations are provided:
     1. `lemma_clean_event_1` (`Papers/arxiv_2511_03708/Algorithm/CleanEvents.lean`) repairs the literal statement on `paperBaSEDBPolicy` under the explicit per-bin mass lower bound `12 * log(2 T^2) ≤ m_{C, i}^\star` whenever `0 < P_X(C)`.
     2. `roBIN_clean_visits_prob` (`Papers/arxiv_2511_03708/Algorithm/CleanEvents.lean`) removes any extra bin-mass condition on `envClass` by having `roBINPolicy` fall back to the densest surviving `3^d`-neighbor bin (`bestNeighbor`), which always has mass at least `(cLow / 3^d) |C|^d` (`exists_areNeighborBins_measureReal_ge`).

4. **Omitted Hölder oscillation buffer and fixed schedule edge cases in Lemma 19 / Theorem 2 (`main.tex:817–853`, `main.tex:3372–3389`)**:
   - **Compiled statement**: For literal `BaSEDB` (Algorithm 1–2), `paperUncertaintyLevel` eliminates arm `k` against the empirical best arm at threshold `paperUncertaintyLevel = 4 √(log(2 T |C|^d) / τ)` (without an `L |C|^β` bias term), Eq. (11)–(12) (`main.tex:818–825`) sets `g_i = ⌊T^{(u_{i+1}^\star - u_i^\star)/(2β+d)}⌋` and `t_i - t_{i-1} = ⌊l_i w_i^{-(2β+d)} log(T w_i^d)⌋`, and Lemma 19 (`main.tex:3384–3389`) asserts that on `E ∩ \mathcal{G}_C`, `underlineArms ⊆ I_C' ⊆ overlineArms` holds with failure probability at most `4 m_{C, i}^\star / (T |C|^d)`.
   - **Discrepancy**: In `C`, conditional arm mean differences `|binCondMean P C k - binCondMean P C k'|` can still differ from pointwise optimality gaps `sup_{x ∈ C} (f^\star(x) - f^{(k)}(x))` by up to `2 L d^{β/2} |C|^β` (`(β, L)`-Hölder oscillation over `[0, |C|]^d`). When `τ` is large enough that `paperUncertaintyLevel < 1/4` while `f^{(true)} - f^{(false)} = 1/4` everywhere on `C` with `|C| = 1/2` (`c_0 |C|^β ≥ 1/4`), the suboptimal arm lies in `underlineArms` (`≤ c_0 |C|^β`) yet is eliminated almost surely by `paperBaSEDBPolicy`. In addition, literal `g_i` in Eq. (11) can collapse to `1` when `M` is large relative to `T` or when `T` is small, and the batch durations in Eq. (12) can exceed the horizon `T` at small horizons (while Lemma 19's generic bound also requires `1 ≤ 2 T w_i^d` so `log(2 T w_i^d) ≥ 0`).
   - **Compiling counterexample**: `Papers.arxiv_2511_03708.exists_holder_bias_clean_event_2_counterexample` (`Papers/arxiv_2511_03708/Algorithm/PaperElimEvents.lean`) constructs `d = 1`, `M = 2`, `T = 2^{30}`, `t_1 = 2^{15}`, `g ≡ 2`, uniform `[0, 1]` covariates, and deterministic rewards `(3/4, 1/2)`, showing that `E ∩ \mathcal{G}_C ∩ \mathcal{A}_C^c` occurs with probability at least `1 - 1/T > 4 m_{C, 1}^\star / (T w_1)`.
   - **Formalization repair**: Two complementary formalizations are provided:
     1. `lemma_clean_event_2` (`Papers/arxiv_2511_03708/Algorithm/PaperElimEvents.lean`) proves the literal failure bound under explicit uncertainty-calibration guards on `τ ∈ [m^\star / 2, 3 m^\star / 2]` (`c₀ w_i^β ≤ (7 / 4) √(log(2 T w_i^d) / τ)` and `(25 / 4) √(log(2 T w_i^d) / τ) ≤ (14 L d^{β/2} + 8) w_i^β`) together with `2 ≤ m^\star / 2` and `1 ≤ 2 T w_i^d` (jointly satisfiable for every `(d, β, L)` and `m^\star ≥ 4`, and verified at `(d, β, L) = (1, 1, 1)` for arbitrarily large `T` by `exists_lemma_clean_event_2_witness`).
     2. `rbalgPolicy` (`thm_c_ratio_upper`, `Theorem 2`, `main.tex:845–853`) directly instantiates `roBINPolicy` (`smoothUncertainty` + `bestNeighbor` + `roBIN_clean_elim`) at `optGridStd` using an adaptive greedy split schedule `g` with `refinePolicy` padding to `M` batches (and `roBINSmallPolicy` for `T < T₀`), closing `thm_c_ratio_upper` and `thm_main` unconditionally across all of `envClass`; the general `roBINRefinedPolicy` / `roBINPolicy` construction (`robin_upper_bound_with_budget`, `robin_fixedGrid_upper_bound`) likewise closes `corollary_log_log_T`, `thm_general_K_adaptive`, and `thm_general_K_fixed`.

5. **Additional formalization notes and notation clarifications**:
   - **Standing parameter ranges and class-constant compatibility**: Smoothness (Assumption 2, `main.tex:343–348`) and oracle regret formulas presuppose `1 ≤ d`, `0 < β ≤ 1`, and `2 ≤ M ≤ T`. In addition, the `M, T`-independent class-constant compatibility hypotheses `cLow ≤ (1/4)^d`, `4^d ≤ cHigh`, `δ₀ < bumpConst β L * 2^(-β)`, and `3 * bumpConst β L ^ (-d/β) ≤ D₀` formalize the implicit non-degeneracy assumptions of `main.tex:328–362` (which rule out empty or degenerate classes `envClass`, and in particular cover every sufficiently small `cLow, δ₀` and large `cHigh, D₀` for fixed `(d, β, L)`).
   - **Supercritical margin on disconnected support (Proposition 1, `main.tex:372–380`)**: For `α > d / β`, `HasMargin` implies `f^{(1)}(x) = f^{(-1)}(x) ∨ δ₀' < |f^{(1)}(x) - f^{(-1)}(x)|` for all `x ∈ supp(P_X)` (`propo_alpha_gt`). On disconnected supports, both alternatives may occur on distinct connected components.
   - **Bad-batch event index `i = 1` (Eq. (15), `main.tex:984`)**: Since `t_0 = T_0 = 0`, `t_0 < T_0` is always false; the partition `A_i` is formally defined at `i = 0` (`1`-indexed `i = 1`) as `{T_1 ≤ t_1}` (`badBatchEvent` in `Papers/arxiv_2511_03708/LowerBound/PrefixTV.lean`), preserving `∑_i P(A_i) = 1`.
   - **Inverse-power vs positive-power sum typo in Appendix B.2 (`main.tex:2669`, `main.tex:2685–2690`)**: Appendix B.2 defines `S_n(a) = ∑_{k=0}^{n-1} a^{-k}`, whereas lines `2669` and `2685–2690` in the proof of Proposition 7 apply `S_n` to both positive-power sums (`geomPoly n a = ∑_{k=0}^{n-1} a^k`) and inverse-power denominators. `Papers/arxiv_2511_03708/Variational/Monotonicity.lean` uses `geomPoly` and proves `prop_monot` cleanly for all `1 ≤ M ≤ 4`.
   - **Section 3.4 Corollary (`main.tex:602–608`)**: Requires `3 ≤ T` (so `log log T > 0`) and `M ≤ T` (`corollary_log_log_T` in `Papers/arxiv_2511_03708/MainTheorems.lean`).
   - **General-`K` nonemptiness and non-asymptotic horizon guards**: Theorem 3 and Theorem 4 (`main.tex:1899–1934`) require `K.Nonempty` (otherwise `regretInflation` is `sSup ∅ = 0`). Non-asymptotic lower bounds complement explicit large-horizon guards (`LowerHorizonCond`, `GenHorizonCond`) with explicit small-horizon / singleton bounds (`small_T_or_singleton_lower_bound`), and `proposition_oracle_rate_finite_lower` handles the small-horizon regime internally without an external horizon guard.
