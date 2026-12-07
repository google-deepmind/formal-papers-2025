# The Littlewood Decomposition via Colored Frobenius Partitions (`arxiv-2503.03121`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, construction, theorem, proposition, generating
function identity, and worked example in Hyunsoo Cho, Eunmi Kim, and Ae Ja Yee, *The Littlewood
decomposition via colored Frobenius partitions* (`arXiv:2503.03121`,
DOI: `10.1007/s11139-025-01186-4`), proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Littlewood decomposition via colored Frobenius partitions*
- **Author(s)**: Hyunsoo Cho, Eunmi Kim, Ae Ja Yee
- **Copyright**: Copyright © 2025 Hyunsoo Cho, Eunmi Kim, Ae Ja Yee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.03121 (`arXiv:2503.03121v2`); DOI: https://doi.org/10.1007/s11139-025-01186-4; The Ramanujan Journal (Rank #211)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Complete formalization of all compiled results from Sections 1–4 of
`Littlewood_decomposition_via_colored_Frobenius_partitions_re.tex`
on canonical `YoungDiagram` and `Nat.Partition` carriers, including all six numbered statements
(Theorems `main2`, `main1`, `thm3.1`, the hooks-of-length-$t$ theorem, Olsson's Proposition 3.5,
and Garvan–Kim–Stanton's Bijection 3), every generating-function identity (`eq:Frob`, `JTP`,
`bijection1`, `new-bijection1`, `char`, `bijection2`, and the even/odd-$t$ formulas for $sc(n)$
and $dd(n)$), the exact identification with the James–Kerber $t$-abacus decomposition, and all
worked examples (Figures 2.1–2.2, $2$-colored Frobenius partitions of $2$, and the three $t = 3$
partition examples).

## Module Map

All declarations live in `namespace Papers.arxiv_2503_03121` and are re-exported by
`Papers/arxiv_2503_03121.lean`.

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2503_03121/ColoredFrobenius.lean` | Section 2.1 | $t$-colored integers `ColoredNat`, total order, $t$-colored Frobenius partitions `ColoredFrobeniusPartition`, all $9$ $2$-colored Frobenius partitions of $2$, Kolitsch's bijection `kolitschEquiv` ($\mathfrak{CF}_t$), color splitting `youngColorSlicesEquiv` ($\mathfrak{C}(\lambda_{(j)})$), weight & transpose formulas, and the $t = 3$ example $\lambda = (8,7,7,4,4,2)$. |
| `Papers/arxiv_2503_03121/WrightMap.lean` | Section 2.2 | Two-rowed array charge `arrayCharge`, staircase partition `wrightStaircase`, Wright's map `wrightPartition` and bijection `wrightEquiv`, shifted $\beta$-set identification, conjugation symmetry `wrightPartition_swap`, weight identity, corner-count formula `hookCount_one_wrightPartition`, and Figures 2.1–2.2 (`wrightMap_fig2_1`, `wrightMap_fig2_2`). |
| `Papers/arxiv_2503_03121/FrobeniusCore.lean` | Section 3.2 | Three-case hook-length analysis (Cases 1–3, including `hookLength_case2_bounds` and `hookLength_case3_bounds`), Frobenius characterization of $t$-cores (`isCore_iff_frobenius`, `partition_isCore_iff_frobenius`), and Kolitsch's $t$-colored Frobenius characterization (`isCore_iff_kolitschMap`, `partition_isCore_iff_kolitschMap`). |
| `Papers/arxiv_2503_03121/LittlewoodBijection.lean` | Section 3.1 | Characteristic vector `characteristicVector`, core reconstruction `coreOfCharge` and `coreEquivZeroSumVec`, Littlewood bijection `littlewoodEquiv` and `partitionLittlewoodEquiv`, weight identities (`card_eq_card_littlewoodCore_add_mul_sum_littlewoodQuotient`, `partitionLittlewoodEquiv_weight`), exact coincidence with `YoungDiagram.pCoreQuotientEquiv`, and the $t = 3$ example $\lambda = (8,7,7,4,4,2)$. |
| `Papers/arxiv_2503_03121/HooksOfLengthT.lean` | Section 3.3 | Three-case Frobenius proof that the number of hooks of length $t$ in $\lambda$ equals the total number of hooks of length $1$ in its $t$-quotient (`hookCount_eq_sum_hookCount_one_littlewoodQuotient`, `partition_hookCount_eq_sum_hookCount_one_littlewoodQuotient`, `natPartition_hookCount_eq_sum_hookCount_one_littlewoodQuotient`). |
| `Papers/arxiv_2503_03121/SelfConjugateAndDoubled.lean` | Sections 4.1–4.2 | Self-conjugate partitions on canonical `YoungDiagram.IsSelfConjugate` (`isSelfConjugate_iff_frobeniusTop_eq_frobeniusBot`), Olsson Proposition 3.5 (`isSelfConjugate_iff_littlewood`, `littlewood_of_isSelfConjugate`, `isSelfConjugate_iff_pCoreQuotientEquiv`), doubled distinct partitions `IsDoubledDistinct`, `doubledDistinctCount_two_mul`, `doubledDistinctCount_two_mul_add_one`, Garvan–Kim–Stanton Bijection 3 (`isDoubledDistinct_iff_littlewood`, `littlewood_of_isDoubledDistinct`, `isDoubledDistinct_iff_pCoreQuotientEquiv`), and both $t = 3$ worked examples. |
| `Papers/arxiv_2503_03121/GeneratingFunctions.lean` | Sections 1, 2.2, 3, 4.1–4.2 | Constant-term operator `constTermZ`, Jacobi's triple product identity (`jacobi_triple_product_laurent`, `jacobi_triple_product_eq_partitionSeries_mul`), Eq. `eq:Frob` (`partitionSeries_eq_constTermZ`), Eqs. `bijection1`–`bijection2` (`partitionSeries_eq_coreSeries_mul_expand_pow`, `partitionSeries_eq_expand_pow_mul_tsum_zeroSumVec`, `coreSeries_eq_tsum_zeroSumVec`), and the even/odd-$t$ generating-function identities for canonical `Nat.Partition.selfConjugateSeries` ($sc(n)$) and `doubledDistinctSeries` ($dd(n)$). |

## Main Source-to-Lean Correspondence

| Paper Result | Lean Declaration (`Papers.arxiv_2503_03121.*`) |
| :--- | :--- |
| Theorem `main2` (Littlewood bijection $\varphi$ & weight identity) | `littlewoodEquiv`, `card_eq_card_littlewoodCore_add_mul_sum_littlewoodQuotient`, `partitionLittlewoodEquiv`, `partitionLittlewoodEquiv_weight` |
| Theorem `main1` (Frobenius characterization of $t$-cores) | `isCore_iff_frobenius`, `isCore_iff_frobenius_modEq`, `partition_isCore_iff_frobenius` |
| Theorem `thm3.1` (Kolitsch's Theorem 1 for $t$-cores) | `isCore_iff_kolitschMap`, `partition_isCore_iff_kolitschMap` |
| Section 3.3 Theorem (hooks of length $t$ vs. $1$-hooks in $t$-quotient) | `hookCount_eq_sum_hookCount_one_littlewoodQuotient`, `partition_hookCount_eq_sum_hookCount_one_littlewoodQuotient`, `natPartition_hookCount_eq_sum_hookCount_one_littlewoodQuotient` |
| Section 4.1 Proposition (Olsson, Proposition 3.5) | `isSelfConjugate_iff_littlewood`, `littlewood_of_isSelfConjugate`, `partitionLittlewoodEquiv_of_conjugate_eq`, `isSelfConjugate_iff_pCoreQuotientEquiv` |
| Section 4.2 Proposition (Garvan–Kim–Stanton, Bijection 3) | `isDoubledDistinct_iff_littlewood`, `littlewood_of_isDoubledDistinct`, `partitionLittlewoodEquiv_of_isDoubledDistinct`, `isDoubledDistinct_iff_pCoreQuotientEquiv` |
| Eqs. `eq:Frob`, `JTP`, `bijection1`, `new-bijection1`, `char`, `bijection2` | `partitionSeries_eq_constTermZ`, `jacobi_triple_product_eq_partitionSeries_mul`, `partitionSeries_eq_coreSeries_mul_expand_pow`, `partitionSeries_eq_expand_pow_mul_tsum_zeroSumVec`, `coreSeries_eq_tsum_zeroSumVec` |
| Section 4.1–4.2 generating functions for $sc(n)$ and $dd(n)$ | `selfConjugateSeries_eq_expand_partitionSeries_even`, `selfConjugateSeries_eq_expand_partitionSeries_odd`, `doubledDistinctSeries_eq_expand_partitionSeries_odd`, `doubledDistinctSeries_eq_expand_partitionSeries_even` |
