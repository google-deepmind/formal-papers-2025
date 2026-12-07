# Queues with Inspection Cost: To See or Not to See? (`arXiv:2503.13232v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Jake Clarkson, Konstantin Avrachenkov, and Eitan Altman,
*"Queues with inspection cost: To see or not to see?"*, `arXiv:2503.13232v1` (2025),
*Queueing Systems* (`DOI: 10.1007/s11134-025-09940-7`).

## Scope & Verification

- **Coverage**: Formalizes the complete strategic `M/M/1` queue-inspection model (`\lambda < \mu`,
  `R > c_w / \mu`, `C_I \ge 0`), steady-state distribution `\pi_i` and expected utilities
  `U_I, U_J, U_{J-I}`, likelihood-ratio and first-order stochastic dominance (`Lemma 1`), payoff
  monotonicity (`Lemma 2`, `Corollary 3`, `Remark 4`), uniqueness of symmetric Nash equilibria
  (`nashEquilibrium_unique`, `Section 4`), Scenario 1–3 threshold partition (`Lemma 5`,
  `Proposition 6`), boundary curves `C_{I,0}`, `C_{I,1}`, `\widehat{C}_{B,0}^2`, and `C_{J,0}^3`
  (`Appendices A–B`), equilibrium classifications (`Propositions 7, 8, 10`, `Corollary 9`),
  universal existence and uniqueness of symmetric Nash equilibria across all parameter regimes
  (`existsUnique_nashEquilibrium`), equilibrium social welfare comparative statics (`Section 5`,
  `Lemma 11`, `Theorem 12`, `Lemma 13`), and a rational witness for the Braess-type social welfare
  paradox (`Corollary 14`).

## Formalization Notes

Every theorem and lemma in this formalization is proved unconditionally under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Five discrepancies in
the compiled preprint `PriceofInfo.tex` (`arXiv:2503.13232v1`)
are documented below together with machine-checked counterexamples on valid parameter tuples and
strategies in `Papers/arxiv_2503_13232/ErrataCounterexamples.lean` and sharp repaired theorems in
the main modules:

1. **Lemma 1 `(i)` — Boundary Equality for Tail Probabilities (`lem:monoPandE`, `PriceofInfo.tex:205–213`, `arXiv:2503.13232v1`)**:
   - *Source statement*: Asserts that whenever both `\rho_L` and `\rho_U` increase (with at
     least one strict increase), `\mathbb{P}(Q \ge x)` strictly increases for every
     `x \in \{0, 1, 2, \ldots\}`.
   - *Clarification*: At `x = 0`, `\mathbb{P}(Q \ge 0) = 1` for every valid strategy pair
     `(P_I, P_J)`. Moreover, when `P_J = P_J' = 0` (`\rho_U = \rho_U' = 0`) and `P_I < P_I'`, the
     steady-state distribution is supported on `\{0, 1, \ldots, n_e\}`, so `\mathbb{P}(Q \ge x) = 0`
     on both sides for all `x > n_e`.
   - *Lean formalization*: Refuted in unrestricted form by
     `Papers.arxiv_2503_13232.erratum1_lemma1_part_i_boundary_counterexample` and
     `Papers.arxiv_2503_13232.lemma1_part_i_unrestricted_false` (`\lambda = 1/2`, `\mu = 1`,
     `R = 3/2`, `c_w = 1`, `n_e = 1`, comparing `(0, 0)` and `(1/2, 0)` at `x = 0` and `x = 2`).
     Sharply proved via `Papers.arxiv_2503_13232.lemma1_probQueueGe_mono` (non-strict
     monotonicity for all `x \in \mathbb{N}`) and
     `Papers.arxiv_2503_13232.lemma1_probQueueGe_strictMono` (strict monotonicity for
     `1 \le x \le n_e` and for all `x \ge 1` whenever `\rho_U' > 0`), preserving all downstream
     results.

2. **Corollary 3 `(b)` — Threshold-Boundary Degeneracy of `U_{J-I}` (`corol:mono_diff`, `PriceofInfo.tex:259–270`, `arXiv:2503.13232v1`)**:
   - *Source statement*: Asserts that `U_{J-I}(P_I, P_J)` is strictly decreasing in `P_I` (i.e.
     `U_{J-I}(P_I, P_J) > U_{J-I}(P_I + x, P_J)` for `x > 0`) for every valid strategy
     `(P_I, P_J)`.
   - *Clarification*: When `P_J = 0` (`\rho_U = 0`) and `R \mu = (n_e + 1) c_w` (the upper
     endpoint of the threshold interval for `n_e`), an inspector who joins at queue length `n_e`
     receives net utility `R - (n_e + 1) c_w / \mu = 0`, matching balking, so
     `U_J(P_I, 0) - U_I(P_I, 0) = C_I` is constant in `P_I \in [0, 1]`.
   - *Lean formalization*: Refuted in unrestricted form by
     `Papers.arxiv_2503_13232.erratum2_corollary3_part_b_boundary_counterexample` and
     `Papers.arxiv_2503_13232.corollary3_part_b_unrestricted_false` (`\lambda = 1/2`, `\mu = 1`,
     `R = 2`, `c_w = 1`, `C_I = 1/4`, `n_e = 1`, comparing `(0, 0)` and `(1/2, 0)`). Sharply
     proved via `Papers.arxiv_2503_13232.corollary3_utilityDiff_mono_b_nonneg` (unconditional
     non-strict monotonicity) and `Papers.arxiv_2503_13232.corollary3_utilityDiff_mono_b`
     (strict monotonicity whenever `P_J > 0` or `R \mu < (n_e + 1) c_w`), preserving all
     downstream results.

3. **Proposition 10 — Waiting-Cost Factor `c_w` in `C_{J,0}^3(R)` (`prop:pI,0:class`, defining display for `C_{J,0}^3(R)`, `PriceofInfo.tex:509–547`, `arXiv:2503.13232v1`)**:
   - *Source statement*: The defining display for `C_{J,0}^3(R)` in Proposition 10 (`PriceofInfo.tex:512`) and line 544
     define `C_{J,0}^3(R) \equiv (R \mu - c_w)(2 c_w - R \mu) / \mu` (and line 546 writes
     `2 c_w - R \mu \in (0, 1)`).
   - *Clarification*: In Scenario 3 (`n_e = 1`, `c_w < R \mu < 2 c_w`), solving `U_I(P_I^*, 0) = 0`
     yields `P_I^* = ((R - c_w / \mu) / C_I - 1) \mu / \lambda`, and the blind-joining condition
     `U_J(P_I^*, 0) \le 0` rearranges to `C_I \le (R \mu - c_w)(2 c_w - R \mu) / (c_w \mu)` (with
     `2 c_w - R \mu \in (0, c_w)`). Omitting `c_w` in the denominator shifts the threshold by a
     factor of `c_w` whenever `c_w \ne 1`; whenever `c_w > 1` and
     `(R \mu - c_w)(2 c_w - R \mu) / (c_w \mu) < C_I < (R \mu - c_w)(2 c_w - R \mu) / \mu`, the
     candidate `P_I^*` is still positive (`P_I^* < 1`) but `U_J(P_I^*, 0) > 0`, so no Nash
     equilibrium has `P_J = 0`.
   - *Lean formalization*: Refuted for the printed formula
     `Papers.arxiv_2503_13232.costNoBlindJoin3Paper` by
     `Papers.arxiv_2503_13232.erratum3_proposition10_costNoBlindJoin3_counterexample` and
     `Papers.arxiv_2503_13232.proposition10_printed_threshold_false` (`\lambda = 3/10`,
     `\mu = 4/5`, `c_w = 2`, `R = 125/44`, `C_I = 297/1000`, where
     `C_{J,0}^3(R) = 285/968 < 297/1000 < 3/10 = C_{I,0}^{2,3}(R)` and `297/1000 < 285/484`).
     Sharply proved with the exact threshold `Papers.arxiv_2503_13232.costNoBlindJoin3` in
     `Papers.arxiv_2503_13232.proposition10_scenario3_no_blind_join`.

4. **Appendix C.2 Proof of Theorem 12 — Factor `n_e` in `\widehat{g}(R)` (`append:proof:prop:inc_rew_no_thres_cross`, `PriceofInfo.tex:787–790`, `arXiv:2503.13232v1`)**:
   - *Source statement*: Line 787 displays
     `\widehat{g}(R) \equiv \sqrt{(R + d)^2 + 4 C_I c_w / \mu}`, whereas the expanded derivative
     expression in Appendix C.2 (`PriceofInfo.tex:790`) expands `\widehat{g}(R)(\widehat{g}(R) - R - d) + 2 d C_I` using
     `\sqrt{(R + d)^2 + 4 C_I c_w n_e / \mu}`.
   - *Clarification*: For `n_e \ge 2`, line 787 omits the factor `n_e` arising from
     `(\rho^{-n_e} - 1)/(1 - \rho) = \sum_{i=1}^{n_e} \rho^{-i} > n_e`, which is properly
     restored in line 790. Theorem 12 itself holds unconditionally when `\widehat{g}(R)` includes
     `n_e`.
   - *Lean formalization*: The omitted `n_e` factor in line 787 is witnessed on valid parameters
     by `Papers.arxiv_2503_13232.erratum4_appendix_c2_ghat_missing_ne_counterexample` and
     `Papers.arxiv_2503_13232.appendix_c2_ghat_missing_ne_valid_counterexample` (`\lambda = 1/2`,
     `\mu = 1`, `R = 3`, `c_w = 1`, `C_I = 1/10`, `n_e = 2`), and Theorem 12 is proved
     unconditionally in `Papers.arxiv_2503_13232.theorem12_cyan_inc_reward_no_threshold_cross`
     and `Papers.arxiv_2503_13232.theorem12_inc_reward_no_threshold_cross`.

5. **Appendix C.3 Proof of Lemma 13 — Regime Transitions Across Thresholds (`append:proof:prop:equil_prob_cross_threshold`, `PriceofInfo.tex:615–617`, `800–844`, `arXiv:2503.13232v1`)**:
   - *Source statement*: Lemma 13 (`prop:equil_prob_cross_threshold`, `PriceofInfo.tex:615–617`)
     states that when the equilibrium at `R = x c_w / \mu` (`x \in \{2, 3, \ldots\}`) satisfies
     `P_B = 0` and `P_I, P_J < 1`, there exists `\varepsilon_x > 0` such that increasing `R` to
     `x c_w / \mu + \varepsilon` (`\varepsilon \in (0, \varepsilon_x)`) strictly decreases `P_J^*`.
     Its proof in Appendix C.3 (`PriceofInfo.tex:804–807`, `839–843`; also printing
     `R < c_w(\mu - \lambda)` on line 839 instead of `R < c_w / (\mu - \lambda)`) characterizes
     the equilibrium `P_{J,\varepsilon}^*` at `R' = x c_w / \mu + \varepsilon` as the positive root
     of the no-balking Cyan quadratic `g(y) = 0`, assuming `P_B = 0` persists whenever
     `C_I < C_{I,0}^1(x c_w / \mu)`.
   - *Clarification*: Even when the equilibrium at `R = x c_w / \mu` lies in the Cyan region
     (`P_B = 0`, `P_I, P_J < 1`), the equilibrium at `R' = x c_w / \mu + \varepsilon` need not
     remain in the Cyan region for arbitrarily small `\varepsilon > 0`:
     1. If `C_I < s(x)` (the sawtooth height `C_{I,1}^{1,2}(x c_w / \mu^+)`), the equilibrium jumps
        into the Blue region (`P_I^* = 1`, `P_J^* = 0`) for all small `\varepsilon > 0`, whereas
        `g(y) = 0` gives `(1 - y_{\varepsilon}^*)/\rho > 0`.
     2. Even when `s(x) < C_I < C_{I,0}^{2,3}(R') < C_{I,0}^1(R')` in Scenario 2, `U_I(1 - P_J^*, P_J^*)`
        can jump below `0` when `n_e` increases from `x - 1` to `x`, causing the equilibrium to jump
        into the Brown region (`P_I^* > 0`, `P_J^* > 0`, `P_B^* > 0`) for every small
        `\varepsilon > 0`.
   - *Lean formalization*: Non-persistence of `P_B = 0` is witnessed by
     `Papers.arxiv_2503_13232.erratum5_appendix_c3_no_balk_persistence_counterexample`
     (`\lambda = 1/2`, `\mu = 4/5`, `c_w = 1`, `x = 2`, `R = 5/2`, `C_I = 57/100`, where
     `s(2) = 125/516 < 57/100 < 5/8 = C_{I,0}^{2,3}(5/2) < C_{I,0}^{2,3}(R') < C_{I,0}^1(R')`
     for all `\varepsilon \in (0, 1/100)` yet `P_I^*(R'), P_J^*(R'), P_B^*(R') > 0`), and
     Lemma 13 is proved unconditionally across all three transitions (Cyan, Blue, and Brown) in
     `Papers.arxiv_2503_13232.lemma13_equil_prob_cross_threshold`.

## Module Map

- `Papers/arxiv_2503_13232.lean` — Top-level umbrella module exporting all paper modules.
- `Papers/arxiv_2503_13232/Defs.lean` — Model parameters (`IsValidBaseParams`, `IsValidParams`),
  mixed strategies (`IsValidStrategy`, `balkProb`), Naor threshold `n_e`, effective traffic
  intensities `\rho_L, \rho_U`, steady-state queue-length probabilities `\pi_i` / `\pi_0`,
  conditional and unconditional queue-length expectations and tail probabilities, utilities
  `U_I, U_J, U_{J-I}`, and symmetric Nash equilibrium (`IsNashEquilibrium`).
- `Papers/arxiv_2503_13232/UtilityAlgebra.lean` — Detailed balance, steady-state normalization
  (`hasSum_steadyStateProb`), and closed-form geometric series reductions for `U_I`, `U_J`, and
  `U_{J-I}` (Section 2, Eqs. (4)–(14)), `n_e = 1`
  specializations (Section 4.3, Eqs. (28)–(29)), and the no-balking `U_I` formula
  (Appendix C.2).
- `Papers/arxiv_2503_13232/StochasticOrder.lean` — Canonical `PMF ℕ` (`steadyStatePMF`),
  `Measure ℕ` (`steadyStateNatMeasure`), Borel pushforward (`steadyStateMeasure`), Bochner integral
  identities via `ProbabilityTheory.cond`, likelihood-ratio dominance
  (`ProbabilityTheory.IsLikelihoodRatioDominated`), and unconditional/conditional first-order
  stochastic dominance (`ProbabilityTheory.IsStochasticallyDominated`, via
  `PaperLib.Probability.Coupling.{StochasticOrder,ConditionalLikelihoodRatio}`, Shaked &
  Shanthikumar Theorems 1.C.1 and 1.C.6) for Lemma 1 (`lem:monoPandE`).
- `Papers/arxiv_2503_13232/MonotonicityAndEquilibrium.lean` — Payoff monotonicity (`Lemma 2`,
  `Corollary 3`, `Remark 4`) and uniqueness of symmetric Nash equilibria (`nashEquilibrium_unique`,
  `Section 4`).
- `Papers/arxiv_2503_13232/ScenariosAndNoInspect.lean` — Scenario 1–3 partition (`Lemma 5`,
  `Proposition 6`), boundary curves `C_{I,0}^1`, `C_{I,0}^{2,3}`, `C_{I,0}`, and no-inspection
  equilibrium threshold `\tilde{P}_J`.
- `Papers/arxiv_2503_13232/BoundaryProperties.lean` — Continuity, piecewise differentiability and
  breakpoint non-differentiability of `C_{I,0}`, sawtooth discontinuity and nonnegativity of
  `C_{I,1}` (`Appendices A–B`), no-balking upper bound `\widehat{C}_{B,0}^2` (`Corollary 9`), and
  Scenario 3 threshold `C_{J,0}^3` (`Proposition 10`) and proportion monotonicity
  (`scenario3NoBlindJoinProp_props`).
- `Papers/arxiv_2503_13232/EquilibriumExistence.lean` — Complete equilibrium characterizations
  (`Propositions 7, 8, 10`, `Corollary 9`, `C_I = 0` full-inspection equilibrium, Scenario 1/2
  quadratic (Eq. (24)), interior three-strategy equilibrium condition
  `U_I = U_J = 0`), continuity of `U_I, U_J`, and global existence and uniqueness
  (`existsUnique_nashEquilibrium`).
- `Papers/arxiv_2503_13232/SocialWelfare.lean` — Equilibrium social welfare `SW`, Green and Blue
  region sensitivities (`Sections 5.1–5.2`, including `P[Q < n_e] → 1` as `n_e → ∞` / `R → ∞`),
  positive quadratic root monotonicity (`Lemma 11`, `Appendix C.1`), Cyan region sensitivity in
  `C_I` (Section 5.3), and the closed-form equilibrium `U_I` expression and its derivative with
  respect to `R` (Appendix C.2).
- `Papers/arxiv_2503_13232/SocialWelfareParadox.lean` — Reward monotonicity without threshold
  crossing (`Theorem 12`, `Appendix C.2`) and rational witness for social welfare decrease upon
  increasing reward (`Corollary 14`).
- `Papers/arxiv_2503_13232/ThresholdCrossing.lean` — Unconditional blind-joining probability drop
  across reward thresholds (`Lemma 13`, `Appendix C.3`, covering Cyan, Blue, and Brown
  transitions).
- `Papers/arxiv_2503_13232/ErrataCounterexamples.lean` — Machine-checked counterexamples and
  boundary witnesses on valid parameter tuples and strategies for the five source discrepancies
  documented in `## Formalization Notes`.
- `Papers/arxiv_2503_13232/NonVacuityAndBridges.lean` — Canonical `IsGreatest` (`n_e`) and
  `GameTheory` (`PopulationGame`, `IsNashEquilibrium`, `IsNashEquilibriumOn`, `scaledSimplex`,
  `Convexity.StdSimplex`) bridges, Section 5.4 comparative-statics summary
  (`socialWelfare_sensitivity_summary`), and joint-hypothesis non-vacuity witnesses across every
  regime (including interior Brown equilibria and positive-balking branches).

## Source & Attribution

- **Title**: *Queues with inspection cost: To see or not to see?*
- **Author(s)**: Jake Clarkson, Konstantin Avrachenkov, Eitan Altman
- **Copyright**: Copyright © 2025 Jake Clarkson, Konstantin Avrachenkov, Eitan Altman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.13232 (`arXiv:2503.13232v1`); DOI: https://doi.org/10.1007/s11134-025-09940-7; arXiv cs.GT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
