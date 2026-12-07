# Quantum Prime Factorization: A Novel Approach Based on Fermat Method (`arXiv:2508.10041`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Julien Mellaerts, *Quantum Prime Factorization: A Novel Approach Based on
Fermat Method* (`arXiv:2508.10041`), covering every mathematical claim in Sections 2–4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum Prime Factorization: A Novel Approach Based on Fermat Method*
- **Author(s)**: Julien Mellaerts
- **Copyright**: Copyright © 2025 Julien Mellaerts (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.10041 (`arXiv:2508.10041v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2508_10041` and are re-exported by
`Papers/arxiv_2508_10041.lean`:

| Module | Source Coverage | Main Contents |
| :--- | :--- | :--- |
| `Defs.lean` | §2–§4 | `ceilSqrt`, `IsFermatRep`, `fermatXMax`, `fermatYMax`, `fermatParamK`, `isFermatMod4Candidate`, `isFermatSec3Candidate`, `fermatSearch`, `IsingModel`, `QuboModel`, `fermatObjective`, `sumOfOddsObjective`, `patternObjective` |
| `FermatClassical.lean` | §2.1, §2.2, §3 | Classical Fermat representation & bounds, search correctness, Xiang mod-4 halving, Somsuk mod-6 constraints, Section 3 mod-8/mod-16 characterization and exact 4-fold reduction |
| `IsingQubo.lean` | §4 intro | Spin–binary bijection, exact Ising ↔ QUBO Hamiltonian and global-minimizer equivalence, upper-triangular QUBO matrix form, squared-affine QUBO compiler, base Fermat objective |
| `SumOfOddsQubo.lean` | §4.1 | Odd-sum square identity, monotonicity penalty, exact degree-2 QUBO compilation and zero-energy equivalence, RSA variable-count and `O(2^(n/2))` bounds, and §4.1 formalization-note witnesses |
| `SquarePatternQubo.lean` | §4.2 | Binary square ending patterns (`00`, `01`, `1 + k·0`, `1 + k·0 + 1`, plus §3 extensions), binary-pattern QUBO compilation and completeness, 24-bit `8,689,739` verification, and `O(log₂ N)` space complexity |

## Result Mapping

| Source Location (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| §2.1 (`163–176`): Fermat difference of squares & search | `IsFermatRep.mul_factors`, `exists_isFermatRep_of_odd_mul`, `exists_nontrivial_isFermatRep_of_odd_composite`, `fermatSearch_nontrivial_of_odd_composite` |
| §2.1 (`179–183`): Bounds `x_min`, `x_max`, `δ_min = 3`, RSA `δ_min`, `y_max` | `ceilSqrt_le_of_isFermatRep`, `x_le_fermatXMax`, `x_le_fermatXMax_three`, `rsa_deltaMin_le_of_odd`, `fermatYMax_eq_div`, `y_le_fermatYMax` |
| §2.2 (`190–229`): Xiang mod-4 parity & 2-fold halving | `odd_mod_four`, `even_iff_sq_mod_four`, `odd_iff_sq_mod_four`, `fermatRep_parity_of_mod_four_one`, `fermatRep_parity_of_mod_four_three`, `card_fermatMod4Candidate_Ico` |
| §2.2 (`232–237`): Somsuk et al. mod-6 rules | `prime_gt_three_mod_six`, `somsuk_mod_six_same_sign`, `somsuk_mod_six_opp_sign`, `somsuk_x_mod_three_of_primes` |
| §3 (`241–282`): `N ≡ -1 (mod 4)` mod-8 rule & 4-fold reduction | `four_mul_fermatParamK_of_mod_four_three`, `even_iff_sq_mod_eight`, `odd_iff_sq_mod_eight`, `mod_eight_of_mod_four_three`, `fermatRep_sq_mod_eight_of_mod_four_three`, `fermatRep_x_mod_four_of_mod_four_three`, `card_fermatSec3Candidate_mod_four_three_Ico` |
| §3 (`285–314`): `N ≡ 1 (mod 4)` mod-16 rule & 4-fold reduction | `four_mul_fermatParamK_of_mod_four_one`, `even_iff_sq_mod_sixteen`, `odd_iff_sq_mod_sixteen`, `mod_sixteen_of_mod_four_one`, `fermatRep_sq_mod_sixteen_of_mod_four_one`, `fermatRep_x_mod_eight_of_mod_four_one`, `card_fermatSec3Candidate_mod_four_one_Ico`, `card_fermatSec3Candidate_Ico`, `fermatSearchSec3_eq_fermatSearch` |
| §4 (`323–345`): Ising & QUBO Hamiltonians and equivalence | `IsingModel.energy_eq_toQubo`, `QuboModel.energy_eq_toIsing`, `ising_globalMin_iff_toQubo`, `qubo_globalMin_iff_toIsing`, `QuboModel.energy_eq_dotProduct_mulVec`, `affineSq_eq_quboEnergy_add_const` |
| §4 (`347–359`): Fermat objective `f(x, y) = (x^2 - y^2 - N)^2` | `fermatObjective_nonneg`, `fermatObjective_eq_zero_iff`, `fermatObjective_globalMin_iff_isFermatRep` |
| §4.1 (`365–405`): Sum-of-odds identity, monotonicity penalty & QUBO | `sum_odds_range_eq_sq`, `sum_odds_Icc_eq_sq`, `shifted_sum_odds_eq_sq`, `monotonePenalty_eq_zero_iff`, `isBinary_and_isPrefixMonotone_iff_indicator`, `sumOfOddsObjective_eq_qubo_add_const`, `sumOfOddsObjective_eq_zero_iff`, `sumOfOddsObjective_exists_zero_of_isFermatRep` |
| §4.1 (`408–413`): Sum-of-odds RSA space complexity | `sumOfOdds_rsa_space_bounds`, `sumOfOdds_space_isBigO` |
| §4.2 (`416`): Binary ending patterns of squares | `even_sq_ends_00`, `odd_sq_ends_01`, `even_pattern_sq_mod`, `even_pattern_sq_testBit`, `odd_pattern_sq_mod`, `odd_pattern_sq_testBit`, `odd_pattern_k_zero_sharp`, `sec3_ending_patterns_mod_eight`, `sec3_ending_patterns_mod_sixteen` |
| §4.2 (`419–431`): Binary-pattern QUBO & completeness | `pattern_exact_expansion`, `patternObjective_eq_qubo_add_const`, `patternObjective_eq_zero_iff`, `patternObjective_exists_zero_of_isFermatRep`, `patternObjective_nonSquare_zero_example` |
| §4.2 (`434`): 24-bit quantum annealer factorization `8,689,739` | `factor_8689739_verified` |
| §4.2 (`437–453`): Logarithmic space complexity `O(log₂ N)` | `pattern_log2_xMaxSq_eq`, `pattern_yMaxSq_eq`, `pattern_total_log2_eq`, `pattern_rsa_bitlength_bound`, `pattern_y_space_isBigO`, `pattern_total_space_isBigO`, `pattern_combined_log2_isBigO` |

## Formalization Notes

During formalization of `arXiv:2508.10041` (`main.tex`), several
literal formula discrepancies were identified, verified with compiling counterexamples under
standard Lean axioms, and repaired so that all downstream results hold in full:

1. **Outer modular reductions in Section 3 (`main.tex:270, 274, 277` and `main.tex:302, 306, 309`)**:
   The displayed formulas omit the outer modular reductions `mod 8` and `mod 16`, so as literal
   integer equalities they fail whenever `N ≡ 7 (mod 8)` (where `0 ≠ 7 + 1 = 8`, witnessed at
   `N = 15 = 4^2 - 1^2` by `sec3_mod_eight_literal_eq_counterexample`) or `N ≡ 13 (mod 16)`
   (where `1 ≠ 13 + 4 = 17`, witnessed at `N = 45 = 7^2 - 2^2` by
   `sec3_mod_sixteen_literal_eq_counterexample`). Stated as congruences modulo `8` and `16`, both
   characterizations and the fourfold reduction hold unconditionally
   (`fermatRep_sq_mod_eight_of_mod_four_three`, `fermatRep_sq_mod_sixteen_of_mod_four_one`,
   `card_fermatSec3Candidate_Ico`).
2. **Base index in the Section 4.1 odd-sum increments (`main.tex:379`)**:
   The text defines `x_lo = ⌈√N⌉^2` and then uses `x_lo` inside the odd increments
   `2(x_lo + j) - 1`, which produces non-squares (witnessed at `N = 21`, giving `25 + 51 = 76`,
   and `N = 15`, giving `16 + 33 + 35 = 84`, in `sumOfOdds_literal_xlo_not_square`). Replacing
   `x_lo` inside the increments by `r₀ = ⌈√N⌉` restores the exact shifted-square identity
   `r₀^2 + ∑_{j=1}^m (2(r₀ + j) - 1) = (r₀ + m)^2` (`shifted_sum_odds_eq_sq`,
   `sumOfOddsObjective_eq_zero_iff`).
3. **Sign in the Section 4.1 upper bound `x_up` (`main.tex:379, 382`)**:
   The displayed expression `x_up = ⌊(N - δ_min^2) / (2 δ_min)⌋` reverses the sign of
   `x_max = (N + δ_min^2) / (2 δ_min)` from §2.1 (`main.tex:179`), giving `x_up = 1 < 4 = x` and
   `x_up^2 - N = -14 < 0` at `N = 15 = 3 · 5, δ_min = 3` (`xup_literal_minus_sign_counterexample`).
   Using `x_max` with the `+` sign restores both `x ≤ x_max` and
   `y_max = √(x_max^2 - N) = (N - δ_min^2) / (2 δ_min)` (`x_le_fermatXMax`, `fermatYMax_eq_div`).
4. **Expanded linear terms in the Section 4.1 QUBO objective (`main.tex:390`)**:
   The displayed expansion `x'^2 + y'^2 - 2 x' y' + 2 x' N - 2 y' N` omits the `x_lo` cross terms
   and flips the signs of `2 x' N` and `2 y' N`; at `N = 15, x_lo = 16` this expression assigns a
   strictly lower value (`-225`) to the non-solution `(0, 15)` than to the Fermat solution `(0, 1)`
   (`-29`), as verified by `sumOfOdds_qubo_literal_expansion_counterexample`. The exact expansion
   `x'^2 + y'^2 - 2 x' y' + 2 (x_lo - N) x' - 2 (x_lo - N) y' + (x_lo - N)^2`
   (`sumOfOdds_exact_expansion`) yields the faithful QUBO compilation
   (`sumOfOddsObjective_eq_qubo_add_const`).
5. **Iteration-count formula typo in Section 4.1 (`main.tex:410`)**:
   The text writes `x_max - ⌈N⌉` where `x_max - ⌈√N⌉` is intended (`fermatXMax 15 3 - 15 = -11 < 0`
   in `xMax_sub_N_neg_counterexample`); using `⌈√N⌉` yields the exact RSA variable-count bounds in
   `sumOfOdds_rsa_space_bounds`.
6. **Boundary condition and low-bit pattern offset in Section 4.2 (`main.tex:416, 419`)**:
   The odd-square ending-pattern rule `1 + k·0 + 1 ↦ 1 + (k + 1)·0 + 1` requires `k ≥ 1`
   (`odd_pattern_sq_mod`, `odd_pattern_sq_testBit`); at `k = 0`, `3 = (11)_2` squares to
   `9 ≡ 1 ≢ 5 (mod 8)` and no square satisfies `n^2 ≡ 5 (mod 8)` (`odd_pattern_k_zero_sharp`).
   In the binary-pattern QUBO (`main.tex:419`), explicitly including the fixed low-bit pattern
   constants `p_x, p_y` alongside the `m_x, m_y` free upper bits gives the exact QUBO compilation
   (`patternObjective_eq_qubo_add_const`) and completeness for all Fermat solutions
   (`patternObjective_exists_zero_of_isFermatRep`); because low-bit patterns alone can admit
   non-square solutions to `X - Y = N` (`patternObjective_nonSquare_zero_example`), post-checking
   squareness of `(X, Y)` is required when extracting factors.
