# Every Fifth Real Number is Evil (`arXiv:2510.03940v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Doron Zeilberger, *"Every Fifth Real Number is Evil"* (`arXiv:2510.03940v1`, Oct. 4, 2025).

## Source & Attribution

- **Title**: *Every Fifth Real Number is Evil*
- **Author(s)**: Doron Zeilberger
- **Copyright**: Copyright © 2025 Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.03940 (`arXiv:2510.03940v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2510_03940` and are verified solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero unproved conjecture hypotheses.

- **Formalized scope**: Every compiled mathematical definition, golden-ratio claim, exact base-`10` computation (`Fact` and Footnote 1), univariate and bivariate probability generating function theorem (**Theorem 1** and **Theorem 2**), Euler differential operator identity, denominator root bound (`|ζ| > 1`), asymptotic expansion (**Theorem 3 (i)–(v)**), standardized moment limit (skewness `→ 0`, kurtosis `→ 3`, and scaled fifth central moment `→ 0`), normal-number digit-word frequency bridge, and Champernowne-constant normality remark in `hodes.tex` (`arXiv:2510.03940v1`).
- **External output files referenced by URL**: The source article links external Maple output files hosted on the author's website (`oHodes6.txt` listing central moments of orders `6` through `16`, and empirical tabulations `oHodes7b.txt` and `oHodes2.txt` testing prime multiples `p · π` and `π √x` for `1 ≤ x ≤ 10000`). Those external web files are not part of the `arXiv:2510.03940v1` LaTeX source bundle and are outside the scope of this formalization.

## Formalization Notes

All symbolic theorems in `arXiv:2510.03940v1` (**Theorem 1**, **Theorem 2**, and **Theorem 3 (i)–(v)** together with its skewness, kurtosis, and fifth-moment corollaries) hold exactly as stated. During formalization we noted two minor numerical slips in specific base-`10` numerical illustrations:

1. **Constant fraction in the `b = 10, n = 666` illustration of Theorem 3 (i)** (`hodes.tex:181`, `arXiv:2510.03940v1`):
   Theorem 3 (i) gives the asymptotic expected `evil-location` as $\frac{2}{b - 1} n + \frac{b - 5}{3(b - 1)} + O(\alpha_b^n)$, while the parenthetical check on line 181 writes $\frac{2}{9}\cdot 666 + \frac{10}{27} = 148.1851852\dots$ (differing by $8.054743192\times 10^{-62}$ from the exact value). Specializing $(b - 5)/(3(b - 1))$ at $b = 10$ gives $5/27$, yielding $\frac{2}{9}\cdot 666 + \frac{5}{27} = 4001/27 = 148.185185185\dots$, which matches both the printed decimal expansion and the $8.054743192\times 10^{-62}$ remainder, whereas $\frac{2}{9}\cdot 666 + \frac{10}{27} = 4006/27 = 148.370370\dots$ differs from the exact conditional expectation by more than $1/10$.
   - Disproofs against `10 / 27`: `Papers.arxiv_2510_03940.moment_evilLocReal_ten_666_ico1_ne_line181_typo`, `Papers.arxiv_2510_03940.moment_evilLocReal_ten_666_ico01_ne_line181_typo`, `Papers.arxiv_2510_03940.moment_evilLocReal_ten_666_ico1_typo_discrepancy`, `Papers.arxiv_2510_03940.moment_evilLocReal_ten_666_ico01_typo_discrepancy`, and `Papers.arxiv_2510_03940.line181_asymptotic_discrepancy`.
   - Sharp `10`-digit enclosure with the intended `5 / 27` constant term (`8.054743192 × 10^{-62} < |E[X] - (2/9 · 666 + 5/27)| < 8.054743193 × 10^{-62}`): `Papers.arxiv_2510_03940.moment_evilLocReal_ten_666_ico1_error_bounds` and `Papers.arxiv_2510_03940.moment_evilLocReal_ten_666_ico01_error_bounds`.

2. **Final decimal digit in Footnote 1** (`hodes.tex:30`, `arXiv:2510.03940v1`):
   Footnote 1 refines "Every Fifth Real Number is Evil" to `5.000...005415558` (`62` zeros after the decimal point, i.e., $5 + 5415558/10^{69}$), while the `Fact` display on lines 85–87 prints `5.000...0054155...`. Exact rational evaluation of $a_{10}(666)^{-1}$ gives `5.000...005415556709...`, satisfying $5 + 5415556/10^{69} \le a_{10}(666)^{-1} < 5 + 5415557/10^{69}$, so the `69`-th decimal digit rounds to `7` (`...5415557`) rather than `8` (`...5415558`).
   - Disproofs of `...5415558`: `Papers.arxiv_2510_03940.inv_evilProb_ten_666_lt_footnote` and `Papers.arxiv_2510_03940.inv_evilProb_ten_666_ne_footnote` (connected to normalized Lebesgue measure on `[1, 10)` and `[0, 1)` via `Papers.arxiv_2510_03940.normLebIco1_isEvilAt_toReal` and `Papers.arxiv_2510_03940.volume_Ico_isEvilAt_toReal`).
   - Sharp `69`-decimal and `67`-decimal enclosures: `Papers.arxiv_2510_03940.inv_evilProb_ten_666_lower`, `Papers.arxiv_2510_03940.inv_evilProb_ten_666_upper`, `Papers.arxiv_2510_03940.inv_evilProb_ten_666_fact_lower`, and `Papers.arxiv_2510_03940.inv_evilProb_ten_666_fact_upper`.

## Module Map

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv-2510.03940/EvilReals.lean` | Hodes' post-radix decimal `666`-evilness (`IsHodesEvil`, `IsHodesEvilAtLoc`) and Zeilberger's base-point-free significant base-`b` `n`-evilness (`significantDigits`, `IsEvilAt`, `IsEvilAtLoc`); pushforward equivalence between normalized Lebesgue measure on `[1, b)` / `[0, 1)` (`normLebIco1`, `normLebIco01`) and `evilDigitMeasure`; certified decimal expansions proving `isHodesEvilAtLoc_goldenRatio`, `not_isEvil_goldenRatio`, and `isEvilAtLoc_goldenRatio_sub_one`. |
| `Papers/arxiv-2510.03940/DigitPolynomials.lean` | Base-`b` evilness probability `evilProb` (`a_b(n)`) and hitting-time distribution `evilHitProb` (`A_b(n, k)`), total probability `tsum_evilHitProb`, single-digit PGFs (`leadPoly`, `tailPoly`, `hitTailPoly`, `slicePoly`), and `coeff_slicePoly_eq_evilHitProb`. |
| `Papers/arxiv-2510.03940/GeneratingFunctions.lean` | **Theorem 1** (`theorem1_powerSeries`, `theorem1_complex`, `theorem1_real`), linear recurrence `evilProb_recurrence`, strict positivity `evilProb_pos`, and base-`10` rational series `evilSeries_ten_inverse`, `evilProb_ten_666_eq_coeff`, and `evilSeries_ten_tsum_real`. |
| `Papers/arxiv-2510.03940/BivariateGenerating.lean` | **Theorem 2** (`evilBivarSeries`, `theorem2_bivarPowerSeries`, `theorem2_complex`, `theorem2_real`) on `‖x‖ < 1`, `‖t‖ ≤ 1`, and the `t = 1` specialization (`theorem2_eval_one_eq_theorem1`, `theorem1_complex_from_theorem2`). |
| `Papers/arxiv-2510.03940/EvilLocation.lean` | Conditional `evil-location` random variables (`seqEvilLocReal`, `evilLocReal`) on `condEvilDigitMeasure`, `condEvilLebIco1`, and `condEvilLebIco01`, `MemLp` integrability for all `p : ℕ`, raw/central moment and variance bridges, and the iterated Euler operator identities `iterate_eulerOp_bivarSum_eq` and `iterate_eulerOp_theorem2_rhs_eq`. |
| `Papers/arxiv-2510.03940/BaseTenComputations.lean` | Exact base-`b` first-moment generating series `rawMomentSeries_one_eq_mul_evilSeries_sq`; certified `89`-, `69`-, and `67`-decimal enclosures for `a_{10}(666)` and `a_{10}(666)⁻¹` (`evilProb_ten_666_lower`/`_upper`, `inv_evilProb_ten_666_lower`/`_upper`, `inv_evilProb_ten_666_lt_footnote`, `inv_evilProb_ten_666_ne_footnote`, `normLebIco1_ten_666_bounds`, `volume_Ico_ten_666_bounds`); `10`-digit asymptotic-error bounds at `b = 10, n = 666` (`moment_evilLocReal_ten_666_ico1_error_bounds`); normal-number word-frequency bridge `exists_word_of_isNormalInBase` and base-`b` Champernowne normality `isNormalInBase_champernowneReal`. |
| `Papers/arxiv-2510.03940/RawMomentAsymptotics.lean` | Quotient denominator `quotDenomPoly` (`reducedDenomPoly b = (1 - X) * quotDenomPoly b`), complex root modulus bound `norm_gt_one_of_mem_roots_quotDenomPoly`, open-disc analyticity `exists_onOpenDisc_inverse_quotDenomPoly`, `evilProb_asymptotic` (`a_b(n) = 2 / b + O(α^n)`), and conditional raw moment asymptotics (`i = 0..5`). |
| `Papers/arxiv-2510.03940/CentralMomentAsymptotics.lean` | **Theorem 3 (i)–(v)** (`theorem3_part_i_ico1` through `theorem3_part_v_ico1`, `_ico01`, `_digit`, and unified `theorem3_joint_ico1` / `theorem3_joint_ico01` / `theorem3_joint_digit` with common `0 < α_b < 1`), variance positivity for all `n ≥ 2` (`variance_evilLocReal_ico1_pos`) and sharpness at `n = 0, 1`, and Gaussian standardized moment limits (`tendsto_skewness_evilLocReal_ico1`, `tendsto_kurtosis_evilLocReal_ico1`, `tendsto_scaledCentralMoment_five_evilLocReal_ico1`). |
