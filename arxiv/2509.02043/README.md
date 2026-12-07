# Characteristic Quasi-Polynomials of Deletions of Shi Arrangements of Type C and Type D (`arXiv:2509.02043v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Akihiro Higashitani, Masato Konoike, Norihiro Nakashima, and Satoshi Ono, *Characteristic quasi-polynomials of deletions of Shi arrangements of type C and type D* (`arXiv:2509.02043v3`, 2026-11-11).

## Source & Attribution

- **Title**: *Characteristic quasi-polynomials of deletions of Shi arrangements of type C and type D*
- **Author(s)**: Akihiro Higashitani, Masato Konoike, Norihiro Nakashima, Satoshi Ono
- **Copyright**: Copyright © 2026 Akihiro Higashitani, Masato Konoike, Norihiro Nakashima, Satoshi Ono (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.02043 (`arXiv:2509.02043v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Carriers

- **Namespace & Carriers**: Every declaration lives in `namespace Papers.arxiv_2509_02043`. Hyperplanes, quasi-polynomials, intersection posets, and linear/arithmetic carriers build directly on `Mathlib` (`Module.Dual ℤ (Fin m → ℤ)`, `ZMod q`, `Submodule ℚ (Fin m → ℚ)`, `Polynomial ℤ`, `Matrix`, `EuclideanSpace ℝ (Fin m)`) and `PaperLib` (`PaperLib.Combinatorics.Enumerative.QuasiPolynomial`, `PaperLib.Geometry.HyperplaneArrangement.{Basic,AffineArrangement,FiniteField}`).
- **Completeness**: Faithfully formalizes all definitions, equations, Remark 1.3 (basis transformation between simple roots and the standard basis), lemmas, theorems, and corollaries compiled in `main_ver2.tex` (`arXiv:2509.02043v3`), including Theorem 1.2, Theorem 1.5 (recalling `[HN2024, Theorem 1.3]` for type B), Theorems 1.6–1.7, Corollaries 1.8–1.9 (resolving Question 1.4), and Corollary 1.10, with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization & Indexing Notes

1. **0-based `Fin m` indexing**: Paper coordinate indices `1 ≤ i < j ≤ m` are represented in `Fin m` (`0 ≤ i.1 < j.1 < m`), so `i - 1 ↦ i.1`, `m - i ↦ m - (i.1 + 1)`, and `j - i - 1 ↦ j.1 - i.1 - 1`.
2. **Boundary `i = 1` (`i.1 = 0`) in Theorems 1.5, 1.7, and 3.2**: For odd `q`, the paper writes `(T+2)^{i-1} - (T+1)^{i-2}` for `B_m^{\{x_i + x_j = 0\}}` and `(T+4)^{i-1} - (T+3)^{i-2}` for `D_m^{\{x_i + x_j = 0\}}` (`T = q - 2m`), interpreted at `i = 1` as `1 - (T+1)^{-1} = T/(T+1)` and `(T+2)/(T+3)`, cancelling one factor of `T+1` or `T+3`. Because `ℕ` subtraction truncates negative exponents, Lean separates the `if i.1 = 0` branch explicitly (`(q - 2 * m) ^ (m - j.1) * (q - 2 * m + 1) ^ (j.1 - 1)` and `(q - 2 * m + 2) ^ (m - j.1) * (q - 2 * m + 3) ^ (j.1 - 1)`), matching the algebraic value over `ℚ` for all `i`.
3. **Reflected-index conditions `x_i ± x_{m+1-i}` (Corollaries 1.8(2), 1.9(1)–(2))**: The conditions `1 ≤ i ≤ ⌊m/2⌋` with `j = m + 1 - i` are encoded in 0-based `Fin m` indexing as `i < j` with `i.1 + j.1 + 1 = m`, and `2i = m + 1` (for odd `m` in Corollary 1.9(1)) is encoded as `2 * i.1 + 1 = m`.
4. **Type B restriction to `{x_i = 0}` (Theorem 1.5)**: In `arXiv:2509.02043v3`, Theorem 1.5 gives the exact formula `|M((B_m^{\{x_i = 0\}})_q)| = (T + 1)^{m - i} (T + 2)^{i - 1}`, proved in [`TypeBCoord.lean`](Papers/arxiv_2509_02043/TypeBCoord.lean) as `resCharQuasiPoly_shiTypeB_coordHyp_zero`. Earlier pre-v3 preprint drafts stated `(T + 2)^{m - 1}`; [`TypeBCoord.lean`](Papers/arxiv_2509_02043/TypeBCoord.lean) also retains concrete evaluations at `(m, i, q) = (2, 0, 5)` and `(3, 0, 7)` (`resCharQuasiPoly_shiTypeB_coordHyp_zero_m2_q5`, `..._m3_q7`) and `not_resCharQuasiPoly_shiTypeB_coordHyp_zero_pow_sub_one` verifying the sharpness of the `i`-dependent exponents.

## Module Architecture

| Module | Role |
| --- | --- |
| [`Papers/arxiv_2509_02043.lean`](Papers/arxiv_2509_02043/) | Root module re-exporting all 19 submodules |
| [`Defs.lean`](Papers/arxiv_2509_02043/Defs.lean) | Integral affine hyperplanes mod `±1`, mod-`q` complements/restrictions, deletion-restriction (Eq. (1.5)) |
| [`ShiArrangement.lean`](Papers/arxiv_2509_02043/ShiArrangement.lean) | `shiTypeB`, `shiTypeC`, `shiTypeD` (Def 1.1), parallelism, flat irreducibility, simple-root determinants (Remark 1.3) |
| [`BoxCounting.lean`](Papers/arxiv_2509_02043/BoxCounting.lean) | `circleVal`/`circleEquiv`, `boxEquiv`, boundary lemmas, `shiftAntipodalBoxEquiv`, `adjDiffBoxEquiv` |
| [`TypeBBasic.lean`](Papers/arxiv_2509_02043/TypeBBasic.lean) | Counting/half-modulus helpers and `charQuasiPoly_shiTypeB` (Eq. (1.1)) |
| [`TypeBCoord.lean`](Papers/arxiv_2509_02043/TypeBCoord.lean) | `B_m` restrictions/deletions on `{x_i = 0}` (with `m = 2, 3` sharpness witnesses) and `{x_i = 1}` |
| [`TypeBFlat.lean`](Papers/arxiv_2509_02043/TypeBFlat.lean) | Codimension-2 flat restrictions `(B_m ∪ {x_j = -1})^{\{x_i - x_j = 0, x_j = -1\}}` (Lemma 3.5) and `...^{\{x_i + x_j = 1, x_j = -1\}}` (Lemma 3.7) |
| [`TypeBDiff.lean`](Papers/arxiv_2509_02043/TypeBDiff.lean) | `B_m` restriction and deletion on `{x_i - x_j = 0}` |
| [`TypeBDiffOne.lean`](Papers/arxiv_2509_02043/TypeBDiffOne.lean) | `B_m` restriction and deletion on `{x_i - x_j = 1}` |
| [`TypeBSumZero.lean`](Papers/arxiv_2509_02043/TypeBSumZero.lean) | `B_m` restriction and deletion on `{x_i + x_j = 0}` |
| [`TypeBSumOne.lean`](Papers/arxiv_2509_02043/TypeBSumOne.lean) | `B_m` restriction and deletion on `{x_i + x_j = 1}` |
| [`TypeCSingle.lean`](Papers/arxiv_2509_02043/TypeCSingle.lean) | `|M((C_m)_q)| = (q - 2m)^m` (Thms 1.2(1), 2.1) and restrictions/deletions on `{2x_i = 0}`, `{2x_i = 1}` (Thms 2.2, 2.3) |
| [`TypeCPairDiff.lean`](Papers/arxiv_2509_02043/TypeCPairDiff.lean) | `C_m` restrictions/deletions on `{x_i - x_j = 0}`, `{x_i - x_j = 1}` (Thms 2.4, 2.5) |
| [`TypeCPairSum.lean`](Papers/arxiv_2509_02043/TypeCPairSum.lean) | `C_m` restrictions/deletions on `{x_i + x_j = 0}`, `{x_i + x_j = 1}` (Thms 2.6, 2.7) and combined Theorem 1.6 |
| [`PeriodCollapseC.lean`](Papers/arxiv_2509_02043/PeriodCollapseC.lean) | Polynomiality of `C_m` and Type `C` single/double deletion period collapse (Corollaries 1.8(1), 1.9(1)) |
| [`TypeDBijection.lean`](Papers/arxiv_2509_02043/TypeDBijection.lean) | Coordinate bijections `φ`/`ψ` (Section 3.1) reducing `D_m` complements and restrictions to `B_m` at `q + 2` |
| [`TypeD.lean`](Papers/arxiv_2509_02043/TypeD.lean) | `|M((D_m)_q)| = (q - 2m + 2)^m` (Thms 1.2(2), 3.1) and `D_m` restrictions/deletions (Thms 1.7, 3.2–3.4, 3.6) |
| [`PeriodCollapseD.lean`](Papers/arxiv_2509_02043/PeriodCollapseD.lean) | `B_m`/`D_m` polynomiality, Type `D` ↔ Type `B` period-collapse bridge, and Corollaries 1.8(2), 1.9(2) |
| [`RealArrangement.lean`](Papers/arxiv_2509_02043/RealArrangement.lean) | Real Shi arrangements in `EuclideanSpace ℝ (Fin m)`, mod-`p` bridges, poset invariance of `charPolySet`, and `m = 1` witness |
| [`IntersectionPoset.lean`](Papers/arxiv_2509_02043/IntersectionPoset.lean) | Characteristic polynomials of `B_m`/`C_m` restrictions and Corollary 1.10 |

## Source-to-Lean Theorem Correspondence

| Source Item (`main_ver2.tex`) | Lean Declaration(s) (`Papers.arxiv_2509_02043`) | Module |
| --- | --- | --- |
| Def 1.1 (`108–125`) | `shiTypeB`, `shiTypeC`, `shiTypeD` | [`ShiArrangement.lean`](Papers/arxiv_2509_02043/ShiArrangement.lean) |
| Eq. `(1.1)` (`130–132`) | `charQuasiPoly_shiTypeB` | [`TypeBBasic.lean`](Papers/arxiv_2509_02043/TypeBBasic.lean) |
| Thm 1.2 (`136–144`) & Eqs. `(1.2)`–`(1.3)` | `charQuasiPoly_shiTypeC`, `charQuasiPoly_shiTypeD` | [`TypeCSingle.lean`](Papers/arxiv_2509_02043/TypeCSingle.lean), [`TypeD.lean`](Papers/arxiv_2509_02043/TypeD.lean) |
| Remark 1.3 (`146–161`) | `typeCSimpleRootMatrix`, `typeDSimpleRootMatrix`, `det_typeCSimpleRootMatrix`, `det_typeDSimpleRootMatrix` | [`ShiArrangement.lean`](Papers/arxiv_2509_02043/ShiArrangement.lean) |
| Eq. `(1.5)` (`189–191`) | `charQuasiPoly_erase_eq_add_resCharQuasiPoly`, `charQuasiPoly_eq_sub_resCharQuasiPoly`, `resCharQuasiPoly_eq_insert_add_flatRes` | [`Defs.lean`](Papers/arxiv_2509_02043/Defs.lean) |
| Thm 1.5 (`199–222`, recalling `[HN2024]` Thm 1.3) | `resCharQuasiPoly_shiTypeB_coordHyp_zero`, `resCharQuasiPoly_shiTypeB_coordHyp_one`, `resCharQuasiPoly_shiTypeB_diffHyp_zero`, `resCharQuasiPoly_shiTypeB_diffHyp_one`, `resCharQuasiPoly_shiTypeB_sumHyp_zero`, `resCharQuasiPoly_shiTypeB_sumHyp_one` | [`TypeBCoord.lean`](Papers/arxiv_2509_02043/TypeBCoord.lean), [`TypeBDiff.lean`](Papers/arxiv_2509_02043/TypeBDiff.lean), [`TypeBDiffOne.lean`](Papers/arxiv_2509_02043/TypeBDiffOne.lean), [`TypeBSumZero.lean`](Papers/arxiv_2509_02043/TypeBSumZero.lean), [`TypeBSumOne.lean`](Papers/arxiv_2509_02043/TypeBSumOne.lean) |
| Thm 1.6 (`225–252`) | `resCharQuasiPoly_shiTypeC_main` | [`TypeCPairSum.lean`](Papers/arxiv_2509_02043/TypeCPairSum.lean) |
| Thm 1.7 (`256–281`) | `resCharQuasiPoly_shiTypeD_main` | [`TypeD.lean`](Papers/arxiv_2509_02043/TypeD.lean) |
| Cor 1.8(1) (`285–291`, `1721–1738`) | `periodCollapse_shiTypeC_erase_iff`, `minEventualQuasiPeriod_shiTypeC_erase_eq_one_iff` | [`PeriodCollapseC.lean`](Papers/arxiv_2509_02043/PeriodCollapseC.lean) |
| Cor 1.8(2) (`292–300`, `1739–1747`) | `periodCollapse_shiTypeD_erase_iff`, `minEventualQuasiPeriod_shiTypeD_erase_eq_one_iff` | [`PeriodCollapseD.lean`](Papers/arxiv_2509_02043/PeriodCollapseD.lean) |
| Cor 1.9(1) (`302–309`, `1749–1783`) | `periodCollapse_shiTypeC_sdiff_pair_iff`, `minEventualQuasiPeriod_shiTypeC_sdiff_pair_eq_one_iff` | [`PeriodCollapseC.lean`](Papers/arxiv_2509_02043/PeriodCollapseC.lean) |
| Cor 1.9(2) (`310–316`, `1784–1790`) | `periodCollapse_shiTypeD_sdiff_pair_iff`, `minEventualQuasiPeriod_shiTypeD_sdiff_pair_eq_one_iff` | [`PeriodCollapseD.lean`](Papers/arxiv_2509_02043/PeriodCollapseD.lean) |
| Cor 1.10 (`321–323`, `1792–1800`) | `not_nonempty_orderIso_setAffineFlat_shiTypeB_shiTypeC` (with `nonempty_orderIso_setAffineFlat_shiTypeB_shiTypeC_one`) | [`IntersectionPoset.lean`](Papers/arxiv_2509_02043/IntersectionPoset.lean), [`RealArrangement.lean`](Papers/arxiv_2509_02043/RealArrangement.lean) |
| Thm 2.1 (`359–365`) | `charQuasiPoly_shiTypeC_odd`, `charQuasiPoly_shiTypeC_even`, `charQuasiPoly_shiTypeC` | [`TypeCSingle.lean`](Papers/arxiv_2509_02043/TypeCSingle.lean) |
| Thm 2.2 (`464–474`) | `resCharQuasiPoly_shiTypeC_doubleCoordHyp_zero`, `charQuasiPoly_shiTypeC_erase_doubleCoordHyp_zero` | [`TypeCSingle.lean`](Papers/arxiv_2509_02043/TypeCSingle.lean) |
| Thm 2.3 (`579–589`) | `resCharQuasiPoly_shiTypeC_doubleCoordHyp_one`, `charQuasiPoly_shiTypeC_erase_doubleCoordHyp_one` | [`TypeCSingle.lean`](Papers/arxiv_2509_02043/TypeCSingle.lean) |
| Thm 2.4 (`635–641`) | `resCharQuasiPoly_shiTypeC_diffHyp_zero`, `charQuasiPoly_shiTypeC_erase_diffHyp_zero` | [`TypeCPairDiff.lean`](Papers/arxiv_2509_02043/TypeCPairDiff.lean) |
| Thm 2.5 (`705–711`) | `resCharQuasiPoly_shiTypeC_diffHyp_one`, `charQuasiPoly_shiTypeC_erase_diffHyp_one` | [`TypeCPairDiff.lean`](Papers/arxiv_2509_02043/TypeCPairDiff.lean) |
| Thm 2.6 (`773–783`) | `resCharQuasiPoly_shiTypeC_sumHyp_zero`, `charQuasiPoly_shiTypeC_erase_sumHyp_zero` | [`TypeCPairSum.lean`](Papers/arxiv_2509_02043/TypeCPairSum.lean) |
| Thm 2.7 (`886–896`) | `resCharQuasiPoly_shiTypeC_sumHyp_one`, `charQuasiPoly_shiTypeC_erase_sumHyp_one` | [`TypeCPairSum.lean`](Papers/arxiv_2509_02043/TypeCPairSum.lean) |
| Sec 3.1 (`1076–1178`) & Thm 3.1 | `shiTypeDComplementEquiv`, `charQuasiPoly_shiTypeD_eq_shiTypeB_add_two`, `charQuasiPoly_shiTypeD_of_pos` | [`TypeDBijection.lean`](Papers/arxiv_2509_02043/TypeDBijection.lean), [`TypeD.lean`](Papers/arxiv_2509_02043/TypeD.lean) |
| Thm 3.2 (`1187–1197`) | `shiTypeDRestSumZeroEquiv`, `resCharQuasiPoly_shiTypeD_sumHyp_zero`, `charQuasiPoly_shiTypeD_erase_sumHyp_zero` | [`TypeDBijection.lean`](Papers/arxiv_2509_02043/TypeDBijection.lean), [`TypeD.lean`](Papers/arxiv_2509_02043/TypeD.lean) |
| Thm 3.3 (`1283–1289`) | `shiTypeDRestDiffOneEquiv`, `resCharQuasiPoly_shiTypeD_diffHyp_one`, `charQuasiPoly_shiTypeD_erase_diffHyp_one` | [`TypeDBijection.lean`](Papers/arxiv_2509_02043/TypeDBijection.lean), [`TypeD.lean`](Papers/arxiv_2509_02043/TypeD.lean) |
| Thm 3.4 (`1319–1331`) | `shiTypeDRestDiffZeroEquiv`, `resCharQuasiPoly_shiTypeD_diffHyp_zero`, `charQuasiPoly_shiTypeD_erase_diffHyp_zero` | [`TypeDBijection.lean`](Papers/arxiv_2509_02043/TypeDBijection.lean), [`TypeD.lean`](Papers/arxiv_2509_02043/TypeD.lean) |
| Lem 3.5 (`1359–1365`) | `flatResCharQuasiPoly_shiDiffZeroNegOneFlat` | [`TypeBFlat.lean`](Papers/arxiv_2509_02043/TypeBFlat.lean) |
| Thm 3.6 (`1502–1515`) | `shiTypeDRestSumOneEquiv`, `resCharQuasiPoly_shiTypeD_sumHyp_one`, `charQuasiPoly_shiTypeD_erase_sumHyp_one` | [`TypeDBijection.lean`](Papers/arxiv_2509_02043/TypeDBijection.lean), [`TypeD.lean`](Papers/arxiv_2509_02043/TypeD.lean) |
| Lem 3.7 (`1528–1535`) | `flatResCharQuasiPoly_shiSumOneNegOneFlat` | [`TypeBFlat.lean`](Papers/arxiv_2509_02043/TypeBFlat.lean) |
| Sec 4 (`1717–1800`) | `eventuallyIsQuasiPolynomialOfPeriod_shiTypeD_erase_iff_shiTypeB`, `periodCollapse_shiTypeB_erase_iff`, `periodCollapse_shiTypeB_sdiff_pair_iff`, `not_nonempty_orderIso_setAffineFlat_shiTypeB_shiTypeC` | [`PeriodCollapseC.lean`](Papers/arxiv_2509_02043/PeriodCollapseC.lean), [`PeriodCollapseD.lean`](Papers/arxiv_2509_02043/PeriodCollapseD.lean), [`IntersectionPoset.lean`](Papers/arxiv_2509_02043/IntersectionPoset.lean) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2509_02043
```

## Formalization Notes

None.
