# Competing Bandits in Matching Markets via Super Stability (`arXiv:2506.15926v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Competing Bandits in Matching Markets via Super Stability*
- **Author(s)**: Soumya Basu
- **Copyright**: Copyright © 2026 Soumya Basu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.15926 (`arXiv:2506.15926v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all mathematical definitions, propositions, lemmas, theorems, corollaries, and algorithms in `arXiv:2506.15926v2`, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture assumptions.

- **Non-theorem content outside scope**: Numerical simulation plots (Appendix `experiment.tex`, Figures 1–3) and the literature comparison table (`table.tex`, Table 1) are empirical/survey material and are not formalized as theorems.

## Shared Library Modules (`PaperLib`)

General two-sided matching and super-stability foundations used by this paper live in reusable paper-independent modules:

- `PaperLib.Optimization.GameTheory.StableMatching`: one-to-one stable matchings on `PEquiv`, Gale–Shapley deferred acceptance (`userOptimalMatching`, `armOptimalMatching`), optimality / pessimality, and Rural Hospitals invariance.
- `PaperLib.Optimization.GameTheory.SuperStableMatching`: acyclic partial preference rankings (`IsPartialRank`), weak blocking pairs, Irving's super-stability (`superStableMatchings`), compatible linear extensions via Szpilrajn's theorem, Spieker's intersection theorem, and admissible partial rankings (`admissiblePartialRanks`).

## Module Map (`Papers.arxiv_2506_15926`)

All paper declarations live inside `namespace Papers.arxiv_2506_15926` and are re-exported by `Papers/arxiv-2506.15926.lean`:

| Module | Source sections | Key declarations |
| :--- | :--- | :--- |
| `Defs.lean` | §§2–3.1, App. A | `HasNoTies`, `expectedUserRegret`, `expectedArmRegret`, `expectedBinaryStableRegret`, `prop_spieker`, `corr_super_stable`, `minGap`, `admissibleGap`, `overlapWidth`, `lemm_structural_main`, `motivatingSeparation_superStable_and_gap`, `motivatingSeparation_ratio` |
| `Concentration.lean` | §3, App. B (`lemm:bad-event-prob`) | `IsTwoSidedSubGaussianBandit`, `ucbLcbUserDag`, `ucbLcbArmDag`, `goodEvent`, `lemm_bad_event_prob`, `sum_inv_succ_sq_le`, `exists_two_three_subGaussianBandit_noTies` |
| `ExtendedGS.lean` | App. A (`alg:extended-GS`), App. B (`lemm:oracle_correctness`) | `Alg2State`, `extendedGS`, `extendedGSSteps`, `extendedGS_sound`, `extendedGS_complete`, `extendedGSSteps_le`, `extendedGSSteps_le_sq_add_one`, `lemm_oracle_correctness` |
| `Centralized.lean` | §3 (`alg:centralized`, `thm:centralized_main`), App. B | `exploreMatching`, `IsCentralizedMatch`, `centralizedExec`, `lemm_contains_true`, `lemm_admissible`, `lemm_explore`, `thm_centralized_main`, `exists_centralized_two_three_subGaussianBandit` |
| `Decentralized.lean` | §4, App. A (`alg:decentralizedArm`, `alg:decentralizedUser`) | `Alg34State`, `alg34RoundStep`, `alg34PhaseRun`, `alg34PhaseLen`, `alg34PhaseSuccess`, `IsDecentralizedExec`, `decentralizedExec`, `alg34RoundStep_bisim`, `pullCount_ge_div_of_isDecentralizedExec` |
| `DecentralizedAdaptive.lean` | §4 (`thm:decentralized_main`), App. B | `decExploreCount_le_of_goodEvent`, `decBadCard_le`, `decBinaryStableRegretSum_le`, `thm_decentralized_main`, `thm_decentralized_main_sq`, `exists_decentralized_two_two_subGaussianBandit` |
| `LowerModel.lean` | §5 (`def:locked_edges`, `eq:bad_set`), App. E (`lemm:alternative_domination`) | `BanditParams`, `lockedPairs`, `badParams`, `badParamsEq5`, `exists_compatible_inter_stable_not_mem_iUnion_admissible`, `exists_mem_badParamsEq5_not_mem_badParams`, `lemm_alternative_domination`, `primalLowerVal_eq_primalLowerValEq5` |
| `LowerBound.lean` | §5 (`thm:centralized_lower`), App. D (`thm:centralized_lower_combes`) | `Traj`, `Policy`, `trajMeasure`, `klDiv_trajMeasure_eq`, `IsUniformlyGood`, `thm_centralized_lower_combes`, `thm_centralized_lower`, `exists_pos_primalLowerVal` |
| `LowerCases.lean` | §5 (`cor:serial_lower`, `cor:redundant_lower`), App. D.1 | `cyclicRotationBandit`, `warmCentralizedExec`, `warmCentralized_regret_isBigO_rpow`, `warmCentralized_regret_O1_of_lockedPairs_eq_univ`, `corr_serial_dictatorship`, `corr_redundant_arm` |
| `WideSubLogPolicy.lean` | App. D–E (`corr:wide_sub_log`) | `exists_uniformlyGood_O1_of_all_locked_partialRank` |
| `CoverBound.lean` | §5, Apps. D–E (`lemm:lambda_decomp`, `corr:wide_sub_log`, `def:cover`, `def:cover_group`, `lemm:dual_lower`, `lemm:opt_lambda_c`, `thm:centralized_lower_final`) | `IsThetaLocked`, `boundaryAdmissibleRanks`, `lemm_lambda_decomp`, `corr_wide_sub_log`, `coverRealizeSet`, `IsMinimalCover`, `coverKL`, `coverKL_pos_of_isMinimalCover`, `IsMatchingDisjointCoverGroup`, `lemm_dual_lower`, `lemm_opt_lambda_c`, `thm_centralized_lower_final_part1`, `thm_centralized_lower_final`, `exists_two_cover_exclusive_group_fin1_3`, `exists_wide_sub_log_fin2_2` |
