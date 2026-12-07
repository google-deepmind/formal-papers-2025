# On the Expected Duration of a Generalized Bingo Game

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vu Phan and Ilie Ugarcovici, *"On the Expected Duration of a Generalized Bingo Game"* (`arXiv:2511.20932v1`, November 25, 2025).

## Source & Attribution

- **Title**: *On the Expected Duration of a Generalized Bingo Game*
- **Author(s)**: Vu Phan, Ilie Ugarcovici
- **Copyright**: Copyright © 2025 Vu Phan, Ilie Ugarcovici (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.20932 (`arXiv:2511.20932v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, CDF/PMF equations, Theorem 1, the non-linearity remark in `n`, exact `n = 3` rational values and monotonicity `1 - S_3 < 1 - S_5` (`216 / 455 < 1 - S_5`), Bernoulli(`p`) integral representations, Theorem 2, the fixed-card `m`-linearity remark, and the Section 5 Four Corners variation in `arXiv:2511.20932v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In the paper, Section 2 and Table 1 treat classical generalized `(n, m)`-Bingo cards of odd size `n × n` with a marked center free space (so `S_3 = 43 / 70 ≈ 0.61428571`), whereas the abstract and the Monte Carlo comparison in Table 2 treat full `n × n` grids in which all `n` cells per line require called numbers (so `S_3 = 659 / 1260 ≈ 0.52301587`). Similarly, Figure 2 plots slopes `≈ 2.72` (`n = 5`) and `≈ 4.38` (`n = 7`) under the center-free-space convention alongside slope `≈ 1.43` (`n = 3`) under the full-grid convention. Both conventions—as well as the Section 5 Four Corners Bingo variation—are formalized as concrete specializations of a unified finite-pool pattern-completion framework. The 8-decimal Table 1 approximations for `n ∈ {5, 7, 9, 11}` (beyond `216 / 455 < 1 - bingoSum 5` and `1 - bingoSum 3 < 1 - bingoSum 5`), the Figure 2 plotted slope values (`n = 5, 7`), the 100,000-trial Monte Carlo simulation averages and relative errors in Table 2, and the Section 5 open research questions are empirical benchmarks, plots, or open directions outside the formal theorem scope.

## Module Structure & Source Mapping

| Source Section (`arXiv:2511.20932v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| General inclusion-exclusion & Bernoulli integral engine (Sections 2–5) | `Papers/arxiv_2511_20932/PatternFramework.lean` | `CallerOrder`, `callerMeasure`, `lineCompletionTime`, `patternHittingTime`, `patternCdf_eq_inclusion_exclusion`, `patternCdf_eq_sum_choose`, `patternPmf_eq_sum_choose_pred`, `patternPmf_eq_sum_mul_choose`, `patternExpectedCalls_eq`, `bernoulliMarkingMeasure`, `bernoulliMarkingMeasure_none_eq`, `one_sub_patternAlternatingSum_eq_integral`, `one_sub_patternAlternatingSum_pos_and_lt_one` |
| Section 2 & Section 5 card and pattern geometry | `Papers/arxiv_2511_20932/Cards.lean` | `callPool`, `columnRange`, `BingoCard`, `canonicalBingoCard`, `BingoCard.widenColumnRange`, `bingoGridLines`, `card_bingoGridLines`, `cardWinningLines`, `fullGridLines`, `cardFullWinningLines`, `cardFourCorners` |
| Section 2 (`eq:expect`, CDF/PMF derivations) & Section 3 (Theorem 1, Table 1, non-linearity in `n`, probabilistic interpretation of `1 - S_n`) | `Papers/arxiv_2511_20932/SinglePlayer.lean` | `bingoSum`, `bingoCalls`, `bingoCalls_cdf_eq_sum_choose`, `bingoCalls_pmf_eq_sum_choose_pred`, `expectedBingoCalls_eq_double_sum`, `expectedBingoCalls_eq`, `expectedRandomCardBingoCalls_eq`, `expectedRandomCardBingoCalls_linear_in_m`, `bingoSum_one_ne_bingoSum_three`, `one_sub_bingoSum_three_lt_five`, `not_affine_in_n_expectedRandomCardBingoCalls`, `one_sub_bingoSum_eq_integral`, `one_sub_bingoSum_pos_and_lt_one`, `bingoSum_three`, `expectedFullBingoCalls_eq`, `fullBingoSum_three` |
| Section 4 (Theorem 2, fixed-card `m`-linearity remark, probabilistic interpretation of `1 - S_{n,N}`) & Section 5 (Four Corners Bingo) | `Papers/arxiv_2511_20932/Multiplayer.lean` | `multiplayerUniqueLines`, `multiplayerBingoCalls`, `multiplayerBingoCalls_eq_inf_players`, `jointMultiplayerMeasure`, `multiplayerCondMeasure`, `multiplayerBingoCdf_cond_eq`, `multiplayerBingoPmf_cond_eq`, `expectedMultiplayerBingoCalls_eq`, `expectedMultiplayerBingoCalls_cond_eq`, `multiplayerBingoSum_widenColumnRange`, `expectedMultiplayerBingoCalls_widenColumnRange_linear`, `one_sub_multiplayerBingoSum_eq_integral`, `one_sub_multiplayerBingoSum_pos_and_lt_one`, `expectedMultiplayerFullBingoCalls_eq`, `expectedMultiplayerFourCornersCalls_eq` |
| Paper umbrella | `Papers/arxiv_2511_20932.lean` | Re-exports all four modules above |
