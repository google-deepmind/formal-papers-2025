# On a Family of Nested Recurrences and Their Arithmetical Solutions (`arXiv:2506.00093`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Benoit Cloitre,
*On a Family of Nested Recurrences and Their Arithmetical Solutions* (`arXiv:2506.00093`,
publication date `2025-05-30`, formalized from `nested_V4.tex`; no
separate versioned `arxiv_metadata.json` revision suffix is recorded locally).

## Formalization Notes

None.

All formalizable definitions, lemmas, and theorems in `nested_V4.tex` (`arXiv:2506.00093`, 2025-05-30) hold verbatim and are formalized without statement modifications or extra axioms.

Note on informal proof prose (`nested_V4.tex`):
- In Section 5, Case 5.2 (`case:key_identity_internal`, lines 227–233), the informal contradiction ruling out $a_{\mathrm{sol}}^{(m)}(n_0) = T_k^{\star}$ for $T_k^{\star} \le n_0 < T_{k+1}^{\star} - 1$ substitutes $h(a_{\mathrm{sol}}^{(m)}(n_0)) = k$ into the target identity $h(n_0 + 1) - 1 = h(a_{\mathrm{sol}}^{(m)}(n_0))$ that Case 5.2 is in the process of proving. Both the bound $a_{\mathrm{sol}}^{(m)}(n_0) < T_k^{\star}$ and the Key Identity itself hold unconditionally and are proved non-circularly in [`ArithmeticalLemmas.lean`](Papers/arxiv_2506_00093/ArithmeticalLemmas.lean) (`iterate_aSol_lt_tStar_of_lt`) by splitting on whether any intermediate iterate $a_{\mathrm{sol}}^{(j)}(n_0)$ ($j < m$) drops below $T_k^{\star}$.

## Source & Attribution

- **Title**: On a Family of Nested Recurrences and Their Arithmetical Solutions
- **Author**: Benoit Cloitre
- **Copyright**: Copyright © 2025 Benoit Cloitre (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2506.00093> (`arXiv:2506.00093v1`, 2025-05-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2506_00093/`, `README.md`,
  `## Formalization Notes`, and `Papers/arxiv_2506_00093.lean`) is an AI-generated Lean 4 formalization adapted
  from the source preprint, translating all definitions, arithmetical lemmas, the Key Identity, the
  Main Theorem, combinatorial counting interpretations, $m = 2$ partial sums, and 0-indexed
  variants into Lean 4. Property $P1_\star$ is generalized to all $m \ge 0$, and the interior case
  of the Key Identity is proved non-circularly by tracking intermediate iterates. No endorsement by
  or affiliation with the original author or copyright holder is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2506_00093.lean`](Papers/arxiv_2506_00093/)
  (`'Papers.arxiv_2506_00093'`, declarations in `namespace Arxiv250600093`).
- Every formalizable definition, lemma, and theorem in `nested_V4.tex`
  is formalized completely under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero extra axioms and zero `sorry`s.

| Module | Source section (`nested_V4.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Solution.lean`](Papers/arxiv_2506_00093/Solution.lean) | Section 2 (lines 90–120) | `tOrig`, `tStar`, `tStar_eq_sum`, `hSeq`, `hSeq_eq_iff`, `IsAppearanceSeq`, `hSeq_isAppearanceSeq`, `eq_hSeq_of_isAppearanceSeq`, `aSol`, `hSeq_eq_natFloor`, `hSeq_eq_intFloor`, `aSol_eq_natFloor`, `aSol_eq_intFloor` |
| [`ArithmeticalLemmas.lean`](Papers/arxiv_2506_00093/ArithmeticalLemmas.lean) | Sections 4–5 (lines 152–240) | `aSol_mono`, `iterate_aSol_mono`, `hSeq_iterate_aSol_tStar_succ_sub_one`, `iterate_aSol_tStar_succ_sub_one`, `hSeq_iterate_aSol_tStar`, `iterate_aSol_tStar`, `key_identity`, `hSeq_succ_eq_hSeq_iterate_add_one` |
| [`MainTheorem.lean`](Papers/arxiv_2506_00093/MainTheorem.lean) | Section 3 (lines 122–150) | `SatisfiesNestedRecurrence`, `aSol_satisfiesNestedRecurrence`, `aSol_recurrence_int`, `eq_aSol_of_satisfiesNestedRecurrence`, `satisfiesNestedRecurrence_iff_eq_aSol`, `aSolPNat`, `existsUnique_pnat_nestedRecurrence`, `eq_explicit_floor_of_nestedRecurrence` |
| [`Combinatorics.lean`](Papers/arxiv_2506_00093/Combinatorics.lean) | Sections 1 & 6.1 (lines 58–89, 244–261) | `IsSlowIncrementSeq`, `isSlowIncrementSeq_mono`, `isSlowIncrementSeq_eq_ncard_sdiff`, `isSlowIncrementSeq_eq_sub_ncard`, `polygonalSet`, `hSeq_eq_ncard_polygonalSet`, `aSol_eq_one_add_ncard_sdiff`, `aSol_isSlowIncrementSeq`, `satisfiesNestedRecurrence_of_isSlowIncrementSeq`, `tOrig_one_left`, `tOrig_two_left`, `tOrig_three_left`, `tOrig_four_left`, `hSeq_one_values`, `aSol_one_values` |
| [`PartialSums.lean`](Papers/arxiv_2506_00093/PartialSums.lean) | Section 6.2 (lines 263–277) | `partialSum`, `hSeq_two_eq`, `aSol_two_eq`, `natCeil_sqrt_sub_one_eq_natFloor_sqrt_sub_one`, `partialSumPairSet`, `combPartialSumTwo`, `partialSum_aSol_two_eq` |
| [`ZeroIndexed.lean`](Papers/arxiv_2506_00093/ZeroIndexed.lean) | Section 7 (lines 278–290) | `hZeroIdx`, `hZeroIdx_encard`, `hZeroIdx_eq_natFloor`, `hSeq_eq_hZeroIdx_sub_one`, `aZeroIdx`, `aZeroIdx_eq_aSol_succ_sub_one`, `iterate_aZeroIdx_eq_iterate_aSol_succ_sub_one`, `aZeroIdx_recurrence`, `eq_aZeroIdx_of_recurrence` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2506_00093'
```
