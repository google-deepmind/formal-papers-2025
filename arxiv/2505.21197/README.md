# Formalization of `arXiv:2505.21197v1`: Some identities which involve Stirling numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Some identities which involve Stirling numbers*
- **Author(s)**: Stefano Frixione
- **Copyright**: Copyright © 2025 Stefano Frixione (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21197 (`arXiv:2505.21197v1`); arXiv hep-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Status

This formalization covers **all** compiled mathematical definitions, constructions, identities, generating-function formulas, and numerical examples across Sections 1–3 of `strid.tex` (`arXiv:2505.21197v1`), proved in Lean 4 (`Papers.arxiv_2505_21197`) with zero `sorry`s and relying only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4 (`sec:concl`) contains only prose concluding remarks and acknowledgements.

All formalizations are built on canonical shared carriers from `Mathlib` and `PaperLib` (including `Nat.stirlingFirst`, `Nat.stirlingSecond`, `Nat.signedStirlingFirst`, `Nat.Partition`, `Composition`, `Finset.Nat.antidiagonalTuple`, `Combinatorics.weakCompositions`, `Nat.Partition.partitionSeries`, `Combinatorics.completeBellPoly`, `Real.Gamma`, `Real.lambertW`, and Euler tree series).

## Module Map

| Module | Paper Section / Equations | Key Formalized Results |
| :--- | :--- | :--- |
| [`Papers/arxiv_2505_21197.lean`](Papers/arxiv_2505_21197/) | Root export | Re-exports all five section modules |
| [`Notation.lean`](Papers/arxiv_2505_21197/Notation.lean) | §1 (`sec:not`, eqs. `defs`–`kq2`) | `choose_eq_coeff_one_add_X_pow`, `stirlingFirst_eq_coeff_ascPochhammer`, `stirlingFirst_eq_card_perm_orbitCount`, `stirlingSecond_eq_card_finpartition`, `pow_eq_sum_stirlingSecond_descPochhammer`, `signedStirlingFirst_eq_neg_one_pow`, `card_composition_eq_formula`, `ofComposition_surjective`, `card_partition_le_card_composition`, `partitionSeries_mul_tprod_one_sub_eq_one`, `card_partition_zero`..`card_partition_six`, `antidiagonalTupleEquivWeakCompositions`, `card_antidiagonalTuple_eq_choose`, `multiplicitySet`, `partitionEquivMultiplicitySet`, `card_multiplicitySet` |
| [`StirlingFirst.lean`](Papers/arxiv_2505_21197/StirlingFirst.lean) | §2 (`sec:S1`, eqs. `S1id1`–`WKs1` & `(7,3)` examples) | `compPrefixProd`, `stirlingFirst_add_eq_sum_composition` (`ℚ`), `stirlingFirst_add_eq_sum_composition_gamma` (`ℝ` / `Real.Gamma`), `signedStirlingFirst_sub_eq_sum_multiplicitySet`, `signedStirlingFirst_eq_double_sum`, `stirlingFirst_eq_esymm`, `stirlingFirst_eq_sum_powersetCard`, `stirlingFirst_seven_three_eq`, `stirlingFirst_seven_three_s1id1_terms`, `stirlingFirst_seven_three_wks1_terms`, `stirlingFirst_seven_three_double_sum_terms`, `stirlingFirst_seven_three_vieta_terms` |
| [`StirlingSecondBasic.lean`](Papers/arxiv_2505_21197/StirlingSecondBasic.lean) | §3 part 1 (`sec:S2`, eqs. `cjcffmod`–`hcdef`) | `cCoeff`, `cCoeff_eq_div`, `cBar`, `risingFactorialWeight`, `ascFactorial_one_add_eq_gamma_div`, `hatC`, `hatC_eq_ring_choose`, `sum_cCoeff_mul_pow`, `stirlingSecond_prod_one_sub_eq_one`, `hatCSeries_mul_prod_eq_one`, `cBar_risingWeight_eq_coeff_of_mul_eq`, `cBar_one_eq`, `cBar_one_eq_double_sum`, `stirlingSecond_eq_sum_antidiagonalTuple`, `cBar_single_eq`, `cBar_single_eq_risingFactorialWeight` |
| [`StirlingSecondMulti.lean`](Papers/arxiv_2505_21197/StirlingSecondMulti.lean) | §3 part 2 (`sec:S2`, eqs. `albegawl`–`albegaw2`) | `rRatio`, `cBar_single_mul_rRatio_eq`, `prod_rescale_invOneSubPow_eq_sum`, `prod_rescale_invOneSubPow_eq_cyclic_sum`, `cBar_multi_eq`, `cBar_multi_eq_nested_sum`, `cBar_two_eq`, `cBar_multi_reduce_one`, `cBar_multi_reduce_one_ring_choose` |
| [`BellAndSidi.lean`](Papers/arxiv_2505_21197/BellAndSidi.lean) | §3 part 3 (`sec:S2`, eqs. `hcwBj`–`SS2Sidi`) | `logLinearAux`, `iteratedDeriv_logLinearAux`, `hatC_hasSum`, `hatC_tsum_eq_exp`, `hatC_eq_inv_factorial_mul_completeBellPoly`, `hatC_eq_completeBellPoly_iteratedDeriv`, `completeBellPoly_factorial_mul_const_mul_pow`, `completeBellPoly_factorial_mul_const_mul_pow_eq_gamma_div`, `tendsto_mul_gamma_div_nhds_one`, `hatC_eq_partialFraction_sum`, `completeBellPoly_sum_logLinearAux_eq`, `stirlingSecond_eq_completeBellPoly`, `sidiCoeff`, `stirlingSecond_eq_sum_sidiCoeff`, `sidiCoeff_one`..`sidiCoeff_four`, `sidiEGF`, `sidiEGFFormula`, `sidiEGFFormula_eq_sidiEGF`, `hasSum_sidiEGF`, `hasSum_sidiEGF_powerSeries_x`, `iteratedDeriv_sidiEGF_eq_sidiCoeff`, `iteratedDeriv_sidiEGF_swap_eq_sidiCoeff`, `stirlingSecond_eq_sidiEGF`, `stirlingSecond_eq_sidiEGF_swap` |

## Build & Verification

To build the complete formalization and inspect axioms:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2505_21197'
```

See [Formalization Notes](#formalization-notes) for source accuracy notes.

## Formalization Notes

All compiled mathematical definitions, partition bijections, combinatorial and generating-function identities, and concrete numerical examples in Stefano Frixione, *Some identities which involve Stirling numbers* (`arXiv:2505.21197v1`, `strid.tex`) hold as stated under natural integer-domain bounds (such as $1 \le q$ in eq. `(brhodef)`, $p < n$ in eq. `(WKs1)`, $l \le n$ in eqs. `(bcsolmod)`–`(albegaw2)`, $1 \le k \le n$ in the $l = 0$ formula and eq. `(SS2Sidi)`, and $k_i \ge m_i \ge 1$ in eq. `(albegawl)`) and standard analytic continuation across $x y = 0$ for the bivariate Lambert-$W$ exponential generating function eq. `(WEGF)`.
