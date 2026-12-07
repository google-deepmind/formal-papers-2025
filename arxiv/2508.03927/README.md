# Elementary Proofs of Recent Congruences for Overpartitions Wherein Non-Overlined Parts are Not Divisible by 6

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bishnu Paudel, James A. Sellers, and Haiyang Wang,
*Elementary Proofs of Recent Congruences for Overpartitions Wherein Non-Overlined Parts are Not Divisible by 6*
(`arXiv:2508.03927`, compiled source `Overpartitions6-regular.tex`, lines 1–528).

## Scope

- Every compiled definition, example, generating series identity, 2- and 3-dissection, inductive claim, congruence, and closing remark in `Overpartitions6-regular.tex` (lines 1–528) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- All declarations live inside `namespace Papers.arxiv_2508_03927` and are re-exported by `Papers/arxiv_2508_03927.lean`.

## Section-to-Module Mapping

| Paper Section / Result | Source Location (`Overpartitions6-regular.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1: $\overline{R_\ell^*}(n)$, small examples, generating series | Lines 124–149 | `Papers/arxiv_2508_03927/Basic.lean` | `IsOverpartitionNonDiv`, `overpartitionsNonDiv`, `overpartitionNonDivCount`, `overpartitionsNonDivEquiv`, `card_partition_four`, `overpartitionCount_four`, `overpartitionNonDivCount_three_four`, `overpartitionNonDivSeries`, `overpartitionNonDivSeries_mul_pentagonalSeries_sq` |
| Section 1: $f_k$, Jacobi's cube identity, Frobenius congruence mod $p^k$ | Line 148, Lemma 1.3 (eq. (4)), Lemma 1.6 (eq. (13)) | `Papers/arxiv_2508_03927/FSeriesBase.lean` | `fSeries`, `invFSeries`, `fSeries_one_cube_eq_jacobiCubeSeries`, `fSeries_pow_zmod`, `invFSeries_pow_zmod`, `C_mul_map_eq_of_map_eq` |
| Section 1: 2-dissections of $f_1 / f_3^3$ and $f_1^3 / f_3$ | Lemma 1.4, eqs. (5)–(6) (lines 198–206) | `Papers/arxiv_2508_03927/TwoDissections.lean` | `fSeries_one_mul_invFSeries_three_cube`, `fSeries_one_cube_mul_invFSeries_three` |
| Section 1: Basic 3-dissections of $f_1^2/f_2$, $f_2^2/f_1$, $f_1 f_2$, $f_1^3$ | Lemma 1.5, eqs. (7), (8), (10), (11) (lines 208–221) | `Papers/arxiv_2508_03927/ThreeDissectionsBase.lean` | `fSeries_one_sq_mul_invFSeries_two`, `fSeries_two_sq_mul_invFSeries_one`, `fSeries_one_mul_fSeries_two`, `fSeries_one_cube_dissect_three` |
| Section 1 & 2: Cubic norm identities and remaining 3-dissections | Lemma 1.5, eqs. (9), (12); Section 2, eq. (14) (lines 212–216, 235–243) | `Papers/arxiv_2508_03927/CubicNorms.lean`, `Papers/arxiv_2508_03927/ThreeDissections.lean` | `fSeries_cube_norm_phi`, `fSeries_cube_norm_psi`, `fSeries_cube_norm_cube`, `fSeries_two_mul_invFSeries_one_sq`, `invFSeries_one_cube`, `overpartitionNonDivSeries_six_eq`, `dissect_three_two_overpartitionNonDivSeries_six` |
| Section 2: $(9n+2)$-dissection mod $128$, $T_1 + T_2$ split, $k = 0$ base | Section 2, eqs. (15)–(17) and $k = 0$ display (lines 242–285) | `Papers/arxiv_2508_03927/Theorem1Base.lean` | `T1Series`, `T1Count`, `T2Series`, `T2Count`, `T2Series_zmod_128`, `dissect_nine_two_overpartitionNonDivSeries_six_zmod_128`, `lIndex`, `overpartitionNonDivCount_lIndex_modEq_zero`, `T1Count_fiftyFour_add_thirtyEight_mod_128` |
| Section 2: Induction for $T_1$ and vanishing $T_1(l_{n,k}) \equiv 0 \pmod{128}$ | Section 2, Claim 2.1 (eq. (21)), eq. (18) (lines 288–384) | `Papers/arxiv_2508_03927/Theorem1T1.lean` | `dissect_T1Series_zmod_128`, `T1Count_lIndex_mod_128` |
| Section 2: Induction for $T_2$ and vanishing $T_2(l_{n,k}) \equiv 0 \pmod{128}$ | Section 2, Claim 2.2 (eq. (22)), eq. (19) (lines 387–441) | `Papers/arxiv_2508_03927/Theorem1T2.lean` | `dissect_T2Series_zmod_128`, `T2Count_lIndex_mod_128` |
| Section 3: Congruences mod $64$ and mod $24$ | Section 3, Theorem 1.2 (eqs. (2)–(3)), closing remark (lines 444–521) | `Papers/arxiv_2508_03927/Theorem2.lean` | `overpartitionNonDivCount_six_twentySeven_add_eleven_mod_64`, `overpartitionNonDivCount_six_eightyOne_add_fortySeven_mod_8`, `overpartitionNonDivCount_six_eightyOne_add_fortySeven_mod_3`, `overpartitionNonDivCount_six_eightyOne_add_fortySeven_mod_24`, `overpartitionNonDivCount_six_eightyOne_add_seventyFour_mod_24` |
| Main Theorems | Section 1, Theorem 1.1 (eq. (1)), Theorem 1.2 (eqs. (2)–(3)) (lines 167–181) | `Papers/arxiv_2508_03927.lean` | `overpartitionNonDivCount_six_lIndex_mod_128`, `overpartitionNonDivCount_six_fiftyFour_add_thirtyEight_mod_128`, `overpartitionNonDivCount_six_congruences_mod_64_and_24` |

## Formalization Notes

Target compiled source: Bishnu Paudel, James A. Sellers, Haiyang Wang,
*Elementary Proofs of Recent Congruences for Overpartitions Wherein Non-Overlined Parts are Not Divisible by 6*,
`arXiv:2508.03927`, `Overpartitions6-regular.tex` (lines 1–528).

### 1. Missing Leading Factor `4` in Section 3 Display (`Overpartitions6-regular.tex`, line 484)

- **Location**: Section 3 (*Proof of Theorem 1.2*), unnumbered display on lines 482–485:
  $$\begin{aligned}
  \sum_{n=0}^\infty \overline{R_6^*}(9n+2) q^n &\equiv 4f_2^3 \pmod{8} \\
  &= \sum_{m\ge 0} (-1)^m (2m+1)q^{m(m+1)} \quad \text{(thanks to eq. (4))}.
  \end{aligned}$$
- **Note**: Substituting $q \mapsto q^2$ into Jacobi's cube identity (Lemma 1.3, eq. (4), $f_1^3 = \sum_{m \ge 0} (-1)^m (2m+1) q^{m(m+1)/2}$) gives $f_2^3 = \sum_{m \ge 0} (-1)^m (2m+1) q^{m(m+1)}$, so $4 f_2^3 = 4 \sum_{m \ge 0} (-1)^m (2m+1) q^{m(m+1)}$; the second line omits the leading factor `4`.
- **Counterexample in Lean**: `Papers.arxiv_2508_03927.erratum_line484_missing_factor_four` in `Papers/arxiv_2508_03927/Theorem2.lean` proves that at $n = 0$ in $\mathbb{Z}/8\mathbb{Z}$, the constant term of $4 f_2^3$ is $4 \not\equiv 1 \pmod{8}$, whereas the constant term of $\sum_{m \ge 0} (-1)^m (2m+1) q^{m(m+1)}$ is $1$.
- **Formalized statement**: Retaining the factor `4` gives
  $$4 f_2^3 = 4 \sum_{m \ge 0} (-1)^m (2m+1) q^{m(m+1)},$$
  whose $(9n + 5)$-th and $(9n + 8)$-th coefficients still vanish modulo $8$ because $m(m + 1) = 9n + 5$ and $m(m + 1) = 9n + 8$ have no integer solutions (`overpartitionNonDivCount_six_eightyOne_add_fortySeven_mod_8` and `overpartitionNonDivCount_six_eightyOne_add_seventyFour_mod_8` in `Papers/arxiv_2508_03927/Theorem2.lean`).

## Source & Attribution

- **Title**: *Elementary Proofs of Recent Congruences for Overpartitions Wherein Non-Overlined Parts are Not Divisible by 6*
- **Author(s)**: Bishnu Paudel, James A. Sellers, Haiyang Wang
- **Copyright**: Copyright © 2025 Bishnu Paudel, James A. Sellers, Haiyang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.03927 (`arXiv:2508.03927v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
