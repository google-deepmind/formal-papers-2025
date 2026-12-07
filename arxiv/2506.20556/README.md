# On the Erdős–Ko–Rado Problem of Flags with Type `{1, n - 3}` of Finite Sets (`arXiv:2506.20556v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Erdős–Ko–Rado problem of flags with type $\{1, n-3\}$ of finite sets*
- **Author(s)**: Philipp Heering (Justus-Liebig-Universität Gießen)
- **Copyright**: Copyright © 2025 Philipp Heering (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.20556 (`arXiv:2506.20556v1`, `EKR_flags_1,n-3_Heering.tex`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Axioms**: Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope and Formalized Results

This formalization covers all definitions, lemmas, examples, small-`n` evaluations, and main
theorems of `arXiv:2506.20556v1` for arbitrary finite ground types `V` (`[Fintype V]`):

1. **Main Theorem (`Theorem 1.3`)**: For every finite type `V` with `9 ≤ Fintype.card V`,
   $$\alpha(\Gamma(V, 1, |V| - 3)) = \alpha(\Gamma(V, \{1, |V| - 3\})) = \binom{|V|}{4} + 42$$
   (`indepNum_twoFlagGraph_one_sub_three` and `indepNum_setFlagGraph_one_sub_three`).
2. **Metsch's Theorems (`Theorems 1.1 & 1.2`)**:
   - Cycle-method regime (`Theorem 1.1`): for `|V| < 2b` and `a + 3b ≤ 2|V|`,
     $\alpha(\Gamma(V, \{a, b\})) = \binom{|V| - 1}{b}\binom{b}{a}$
     (`indepNum_setFlagGraph_of_lt_two_mul_of_add_three_mul_le`).
   - Type `{1, n - 2}` (`Theorem 1.2`): for `5 ≤ Fintype.card V`,
     $\alpha(\Gamma(V, \{1, |V| - 2\})) = \binom{|V|}{3} + 2$
     (`indepNum_twoFlagGraph_one_sub_two` and `indepNum_setFlagGraph_one_sub_two`).
3. **Extremal Families (`Section 3`)**: Metsch's constructions $\mathcal{F}_i(n, a, b)$
   (`TwoFlag.metschExample`), their independence, weights, exact cardinalities, and the two
   distinct maximum independent sets $\mathcal{F}_{n-9}(n, 1, n-3)$ and
   $\mathcal{F}_{n-10}(n, 1, n-3)$ of size $\binom{n}{4} + 42$ (`Remark 3.3`,
   `exists_two_distinct_max_indepSet_one_sub_three`).
4. **Small Cases (`Section 4`, `Table 2`)**: All values of $\alpha(\Gamma(n, 1, n - 3))$ for
   $5 \le n \le 10$ ($8, 30, 60, 105, 168, 252$), including pure mathematical proofs for $n = 9$
   (answering Problem 2 of Metsch, 2022) and $n = 10$ obtained by sharpening the left-shifted
   weight inequalities in Section 5 without relying on external computer searches.

## Section-to-Module Mapping

| Paper Section (`EKR_flags_1,n-3_Heering.tex`) | Lean Module | Key Declarations |
|---|---|---|
| Section 1 (`Theorems 1.1, 1.2, 1.3`) | `Papers/arxiv_2506_20556/Main.lean` | `indepNum_twoFlagGraph_one_sub_three`, `indepNum_setFlagGraph_one_sub_three`, `indepNum_twoFlagGraph_one_sub_two`, `indepNum_setFlagGraph_one_sub_two` |
| Section 1 & Section 2 (`Lemma 2.1`, weights) | `Papers/arxiv_2506_20556/Defs.lean` | `AreOppositeSets`, `SetFlag`, `setFlagGraph`, `TwoFlag`, `twoFlagGraph`, `TwoFlag.upperWeight`, `TwoFlag.lowerWeight` |
| Section 1 (`Theorem 1.1`, `n = 5..8`) | `Papers/arxiv_2506_20556/CycleBound.lean` | `indepNum_twoFlagGraph_of_lt_two_mul_of_add_three_mul_le`, `indepNum_setFlagGraph_of_lt_two_mul_of_add_three_mul_le` |
| Section 2.1 (`Lemmas 2.3, 2.4, 2.6`) & Section 5 (`Lemmas 5.1, 5.2`) | `Papers/arxiv_2506_20556/Weights.lean` | `TwoFlag.upperWeight_le_choose_sub_of_lt`, `TwoFlag.lowerWeight_le_choose_three_sub_of_lt`, `TwoFlag.le_card_notMem_of_eq_lower_card_compl_two`, `TwoFlag.le_card_notMem_of_two_max_upperWeight` |
| Section 2.2 (`Lemmas 2.7, 2.8, 2.9`) | `Papers/arxiv_2506_20556/Shifting.lean` | `shiftSet`, `TwoFlag.shift`, `TwoFlag.shiftFamily`, `TwoFlag.IsLeftShifted`, `TwoFlag.exists_isLeftShifted_isNIndepSet_indepNum` |
| Section 3 (`Example 3.1`, `Remarks 3.2, 3.3`) | `Papers/arxiv_2506_20556/Examples.lean` | `TwoFlag.metschExample`, `TwoFlag.isIndepSet_metschExample`, `TwoFlag.card_metschExample_sub_nine`, `TwoFlag.card_metschExample_sub_ten` |
| Section 4 (`Table 2`, `n = 9, 10`) | `Papers/arxiv_2506_20556/SmallCases.lean` | `indepNum_twoFlagGraph_nine_one_six`, `indepNum_twoFlagGraph_ten_one_seven`, `indepNum_twoFlagGraph_one_sub_three_ne_of_lt_nine` |
| Section 5 (`Lemma 5.3`) | `Papers/arxiv_2506_20556/KeyLemma.lean` | `TwoFlag.exists_two_flags_compl_two_of_isLeftShifted`, `TwoFlag.card_image_upper_filter_zero_notMem_le` |
| Section 5 (`Lemma 5.4`, `Corollary 5.5`) | `Papers/arxiv_2506_20556/Induction.lean` | `TwoFlag.lowerWeight_singleton_zero_eq_of_isLeftShifted_indepNum`, `indepNum_twoFlagGraph_one_sub_three_le_step`, `indepNum_twoFlagGraph_one_sub_three_le_of_ten_le` |
