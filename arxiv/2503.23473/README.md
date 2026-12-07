# Heterogeneous Stirling Numbers and Heterogeneous Bell Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Heterogeneous Stirling numbers and heterogeneous Bell polynomials*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2025 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23473 (`arXiv:2503.23473v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, explicit formulas, generating functions, recurrences,
Dobinski-like formulas, Spivey-like convolution identities, normal ordering identities, and
$r$-analogues in `arXiv:2503.23473v1` (`main.tex`, Sections 1–3),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2503_23473`.

All definitions and theorems are stated directly on canonical enumerative combinatorics types
from `PaperLib.Combinatorics.Enumerative` (`Nat.stirlingFirst`, `Nat.signedStirlingFirst`,
`Nat.stirlingSecond`, `Nat.lahNumber`, `ascPochhammer`, `descPochhammer`,
`degenerateDescFactorial`, `degenerateDescPochhammer`, `degenerateStirlingFirst`,
`degenerateStirlingSecond`, `degenerateBellPoly`, `Combinatorics.touchardBellPoly`,
`Nat.rStirlingSecond`, `Combinatorics.rBellPoly`, `PowerSeries.degExp`, and `Real.degenerateExp`).

## Module & Section Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2, `\eqref{13}`–`\eqref{14}`, `\eqref{18}`, Thm 2.2, Rem 2.3 | `Papers/arxiv_2503_23473/Stirling.lean` | `degenerateAscFactorial`, `heterogeneousStirlingSecond`, `tendsto_heterogeneousStirlingSecond_zero`, `tendsto_heterogeneousStirlingSecond_one`, `heterogeneousStirlingSecond_eq_inv_factorial_mul_sum` |
| Sec. 2, Thm 2.5, Rem 2.6, Thm 2.10, Rem 2.11 | `Papers/arxiv_2503_23473/Stirling.lean` | `heterogeneousStirlingSecond_succ_succ`, `heterogeneousStirlingSecond_eq_sum_stirlingSecond_mul_stirlingFirst` |
| Sec. 2, `\eqref{19}`–`\eqref{20}`, Thm 2.7, Rem 2.8, Thms 2.12–2.13, Rem 2.14 | `Papers/arxiv_2503_23473/Stirling.lean` | `heterogeneousStirlingFirst`, `sum_heterogeneousStirlingSecond_mul_first`, `sum_heterogeneousStirlingFirst_mul_second`, `heterogeneousStirlingFirst_succ_succ`, `lahNumber_eq_sum_degenerateStirlingSecond_mul_unsignedDegenerateStirlingFirst`, `lahNumber_eq_sum_heterogeneousStirlingSecond_mul_unsignedDegenerateStirlingFirst` |
| Sec. 2, Thm 2.1 (formal & real EGF for $H_\lambda(n, k)$) | `Papers/arxiv_2503_23473/Generating.lean` | `hetStirlingSecondPow`, `hetStirlingSecondPow_eq_inv_factorial_smul`, `hasSum_heterogeneousStirlingSecond_div_factorial`, `tsum_heterogeneousStirlingSecond_add_div_factorial` |
| Sec. 2, Thm 2.4 (formal & real EGF for $G_\lambda(n, k)$) | `Papers/arxiv_2503_23473/Generating.lean` | `kimDegLog`, `hetStirlingFirstPow`, `hetStirlingFirstPow_eq_inv_factorial_smul_kimDegLog_neg_pow`, `hasSum_heterogeneousStirlingFirst_div_factorial`, `tsum_heterogeneousStirlingFirst_add_div_factorial` |
| Sec. 2, `\eqref{25}`, Thm 2.9, Thm 2.15, Rem 2.16 | `Papers/arxiv_2503_23473/Bell.lean` | `heterogeneousBellPoly`, `heterogeneousBellNum`, `hetBellSeries`, `hasSum_heterogeneousBellPoly`, `tsum_heterogeneousBellPoly_dobinski`, `tsum_lahBellPoly_dobinski`, `tsum_touchardBellPoly_dobinski` |
| Sec. 2–3, Thm 2.17, Rem 2.18, `\eqref{38}`–`\eqref{39}`, Thm 3.1 | `Papers/arxiv_2503_23473/Bell.lean` | `heterogeneousBellNum_add`, `bell_add_spivey`, `lahBellNum_add_spivey`, `heterogeneousBellPoly_add` |
| Sec. 3, `\eqref{38}`, `\eqref{41}` (normal ordering on $A[X]$, $C^\infty(\mathbb{R})$, and $e^{ixt}$) | `Papers/arxiv_2503_23473/NormalOrdering.lean` | `degAscOp`, `degAscOp_xDerivLin_eq_sum_iteratedDerivative`, `degAscReal`, `degAscReal_exp`, `degAscReal_eq_sum_iteratedDeriv`, `degAscComplex`, `degAscComplex_exp_I_mul` |
| Sec. 3, `\eqref{42}`–`\eqref{46}` ($r$-Stirling numbers) | `Papers/arxiv_2503_23473/FurtherRemarks.lean` | `rHeterogeneousStirlingSecond`, `degenerateAscPochhammer_add_natCast_eq_sum_rHeterogeneousStirlingSecond`, `rHetStirlingSecondPow`, `hasSum_rHeterogeneousStirlingSecond_div_factorial`, `rHeterogeneousStirlingSecond_succ_succ`, `rHeterogeneousStirlingSecond_succ_zero` |
| Sec. 3, `\eqref{47}`–`\eqref{50}` ($r$-Bell polynomials & degree shift) | `Papers/arxiv_2503_23473/FurtherRemarks.lean` | `rHeterogeneousBellPoly`, `rHeterogeneousBellNum`, `rHetBellSeries`, `hasSum_rHeterogeneousBellPoly`, `derivative_hetBellSeries`, `heterogeneousBellPoly_succ_eq_mul_sum`, `heterogeneousBellPoly_succ_eq_sum_Icc`, `exists_nontrivial_heterogeneous_witness` |
