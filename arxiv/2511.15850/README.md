# Elementary Bounds on Digital Sums of Powers, Factorials, and LCMs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David G. Radcliffe, *Elementary Bounds on Digital Sums of Powers, Factorials, and LCMs* (`arXiv:2511.15850`, 2026).

## Source & Attribution

- **Title**: *Elementary Bounds on Digital Sums of Powers, Factorials, and LCMs*
- **Author(s)**: David G. Radcliffe
- **Copyright**: Copyright © 2026 David G. Radcliffe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.15850 (`arXiv:2511.15850v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable definitions, lemmas, theorems, corollaries, and quantitative remarks in Sections 2–6 of `arXiv:2511.15850` inside `namespace Papers.arxiv_2511_15850`, built directly on canonical `Nat.digitSum` (`PaperLib.NumberTheory.CarmichaelNumber.DigitSum`), `Nat.lcmUpto` (`Mathlib.NumberTheory.Chebyshev` / `TauCeti.NumberTheory.LcmUpto`), `Nat.digits`, `padicValNat`, `Nat.factorial`, and `Irrational`, together with the rational Baker–Wüstholz linear-forms-in-logarithms corollary in `PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz`.

## Module Map

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2 Notation and terminology | `Papers/arxiv_2511_15850/Digits.lean` | `nonzeroDigitCount`, `nonzeroDigitCount_le_digitSum`, `digitSum_le_mul_nonzeroDigitCount`, `digitSum_add_le`, `nonzeroDigitCount_add_le`, `digitSum_base_pow_digits_sum`, `exists_ordered_nonzero_digits` |
| §3 Digital sums of powers of two | `Papers/arxiv_2511_15850/PowersOfTwo.lean` | `digit_sum_bound_two_pow`, `digit_sum_bound_two_pow_le_digitSum`, `even_powers_base_ten_limit`, `even_powers_base_ten_limit_digitSum` |
| §4 Digital sums of powers in other bases | `Papers/arxiv_2511_15850/PowersOtherBases.lean` | `multiples_of_powers`, `multiples_powers_log_bound_of_lt`, `multiples_powers_log_bound`, `nu_p_estimate`, `smallestCoprimeDivisor`, `general_digit_sum`, `general_digit_sum_digitSum`, `exists_pow_ten_add_eight_dvd_and_digits` |
| §5 Digital sums of factorials and LCMs | `Papers/arxiv_2511_15850/FactorialsAndLcms.lean` | `balog_dartyge_lemma`, `factorial_digit_sum_ge_of_pow_sub_one_le`, `lcm_range_digit_sum_ge_of_pow_sub_one_le`, `factorial_digit_sum_log_bound`, `lcm_range_digit_sum_log_bound` |
| §6 Stewart's Theorem | `Papers/arxiv_2511_15850/StewartsTheorem.lean` | `rational_log_ratio_sparse_pow`, `digit_position_growth`, `baker_wustholz_three_int_log`, `baker_wustholz_three_int_log_48_pow_ten`, `stewart_digit_lower_bound`, `stewart_digitSum_lower_bound` |
| Root export | `Papers/arxiv_2511_15850.lean` | Re-exports all five modules above |
