# Forbidden Sidon Subsets of Perfect Difference Sets (`arXiv:2510.19804v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Forbidden Sidon subsets of perfect difference sets, featuring a human-assisted proof"* by Boris Alexeev and Dustin G. Mixon (`arXiv:2510.19804v2`, `2026-01-16`).

## Source & Attribution

- **Title**: *Forbidden Sidon subsets of perfect difference sets, featuring a human-assisted proof*
- **Authors / Creators**: Boris Alexeev and Dustin G. Mixon
- **Source**: https://arxiv.org/abs/2510.19804 (`arXiv:2510.19804v2`, dated `2026-01-16`)
- **Copyright**: Copyright © 2025–2026 Boris Alexeev and Dustin G. Mixon, retained under the Creative Commons Attribution 4.0 International license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as-is" and without warranties of any kind, as set forth in Section 5 of `CC BY 4.0`.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2510.19804.lean` and `Papers/arxiv-2510.19804/*.lean`) together with `README.md` constitute an AI-generated formalization in Lean 4 adapted from the source preprint.
- **Non-Endorsement**: Nothing in this formalization implies any endorsement by Boris Alexeev or Dustin G. Mixon.

## Formalization Notes

None.

## Mathematical Scope & Foundations

Every mathematical definition, observation, claim, construction, lemma, proposition, theorem, and corollary in the compiled source (`arXiv:2510.19804v2`, Sections 1–6 and 8; Section 7 is narrative commentary on artificial intelligence) is formalized in `namespace Papers.arxiv_2510_19804` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Resolution of Erdős Problem #707 (`not_natErdosProblem707`, `not_erdosProblem707`, `not_erdosProblem707Prime`)**:
   - The first four terms `{1, 2, 4, 8}` of the Mian–Chowla greedy Sidon sequence do not extend to any finite perfect difference set modulo `v = p^2 + p + 1` for any prime `p`, established both by the direct elementary involution-bijection argument of Section 3 (`not_isPerfectDifferenceSetMod_one_two_four_eight_prime_direct`, paired with the composite prime-power sharpness example `{1, 2, 4, 8, 16, 32, 64, 55, 37} mod 73` at `q = 8`) and by the projective-plane polarity method of Sections 4–5 (`not_isPerfectDifferenceSetMod_one_two_four_eight_prime`).
   - The first five terms `{1, 2, 4, 8, 13}` of the Mian–Chowla sequence do not extend to a finite perfect difference set modulo any `v > 0` (`not_isPerfectDifferenceSetMod_one_two_four_eight_thirteen`, `mianChowlaFive_forbidden`).
   - Marshall Hall, Jr.'s 1947 five-element Sidon set `{-8, -6, 0, 1, 4}` (`not_isPerfectDifferenceSetMod_hallSet`) and its positive translate `{1, 3, 9, 10, 13}` (`not_isPerfectDifferenceSetMod_shiftedHallSet`) likewise admit no finite perfect difference set extension modulo any `v > 0`.
2. **Baer Polarities, Cyclic Projective Planes, and Singer's Construction**:
   - Projective-plane order parameters (`exists_order_params`, `exists_order_params_finite`), Hall's (1947) construction of cyclic and translate-development projective planes of order `q` from planar `(q^2 + q + 1, q + 1, 1)`-difference sets (`IsPerfectDifferenceSetMod.cyclicProjectivePlane`, `IsPerfectDifferenceSetMod.developmentProjectivePlane`), Desarguesianness over arbitrary fields (`isDesarguesianProjectivePlane_ofField`), Hall's (1938) third-order linear recurrence zero-locus construction over finite fields (`exists_singerRecurrence_isPerfectDifferenceSetMod`), Singer's (1938) planar difference set theorem (`exists_isPerfectDifferenceSetMod_of_isPrimePow`), and the canonical polarity `x ↔ D - x` with `q + 1` absolute points `2x ∈ D` (`IsPerfectDifferenceSetMod.card_absolutePoints_cyclicPolarity`).
   - All six Baer (1945, 1946) polarity propositions (`existsUnique_absolutePoint_mem_of_isAbsoluteLine`, `even_card_nonAbsolutePoints_on_line`, `isAbsoluteLine_iff_card_absolutePoints_eq_one`, `card_absolutePoints_on_line_le_two`, `odd_card_absolutePoints_on_line`, `exists_line_forall_isAbsolutePoint_imp_mem`) built on `PaperLib/Combinatorics/Configuration/Polarity.lean`.
3. **Infinite Difference Sets & Extremal Forbidden Cardinality**:
   - Complete formalization of the four-cell finite/infinite extension table in Section 2 (`Papers/arxiv-2510.19804/InfiniteExtensions.lean`), including the greedy extension of every finite Sidon set to an infinite perfect difference set in `ℤ` (`exists_isAddPerfectDifferenceSet_superset`, `exists_isPerfectDifferenceSetMod_zero`, showing why `v ≠ 0` is essential in `NatErdosProblem707`) and the Cilleruelo–Nathanson infinite Sidon counterexample `2 · B` (`exists_infinite_isAddSidon_not_extendable`).
   - Proof of the extremal bounds `3 ≤ minForbiddenSidonCard ≤ 5` and `3 ≤ natMinForbiddenSidonCard ≤ 5` (`natMinForbiddenSidonCard_eq_minForbiddenSidonCard`) from Section 8, using Singer's theorem to extend every Sidon set of size `≤ 2`.

Open conjectures discussed for context in the paper (`ErdosProblem329` and `CyclicDesarguesConjecture`) are defined as `Prop` predicates; none of the paper's theorems assume them.

## Section-to-Module Correspondence

All declarations below live in `namespace Papers.arxiv_2510_19804`.

| Source Section (`arXiv:2510.19804v2`) | Source Items | Lean Module(s) | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section 1 (`section:intro`) | `def:sidon`, `obs:plusminus`, `problem:340`, `conjecture:329`, `obs:pds_sidon`, `conjecture:707`, Figure 1 | `Defs.lean`, `InfiniteExtensions.lean` | `isAddSidon_iff_injOn_sub_offDiag`, `image_mianChowlaSeq_range_four`, `image_mianChowlaSeq_range_five`, `image_mianChowlaSeq_range_eleven`, `ErdosProblem329`, `IsAddPerfectDifferenceSet`, `IsPerfectDifferenceSetMod`, `IsPerfectDifferenceSetMod.isAddSidon`, `isPerfectDifferenceSetMod_fig1`, `ErdosProblem707`, `NatErdosProblem707`, `ErdosProblem707Prime` |
| Section 2 (`section:infinite`) | `claim:v=0`, infinite Sidon non-extension table | `InfiniteExtensions.lean` | `exists_isAddPerfectDifferenceSet_superset`, `exists_isPerfectDifferenceSetMod_zero`, `not_isPerfectDifferenceSetMod_of_infinite`, `not_isAddPerfectDifferenceSet_of_image_two_mul_subset`, `exists_infinite_isAddSidon_not_extendable` |
| Section 3 (`section:direct`) | Direct proof of `1248`, Remark (`v = 73`) | `DirectProof.lean` | `IsAddPerfectDifferenceSet.diffInvolution`, `IsAddPerfectDifferenceSet.exists_bijective_two_mul_sub_one_partner`, `not_isPerfectDifferenceSetMod_one_two_four_eight_prime_direct`, `isPerfectDifferenceSetMod_reducedTwoPow_seventyThree`, `isPerfectDifferenceSetMod_twoPow_seventyThree` |
| Section 4 (`section:plane`) | `obs:order`, `projective_plane`, `conjecture:desargues`, `construction` | `ProjectivePlanes.lean` | `exists_order_params`, `exists_order_params_finite`, `IsPerfectDifferenceSetMod.cyclicProjectivePlane`, `IsPerfectDifferenceSetMod.developmentProjectivePlane`, `IsDesarguesianProjectivePlane`, `isDesarguesianProjectivePlane_ofField`, `CyclicDesarguesConjecture`, `exists_singerRecurrence_isPerfectDifferenceSetMod`, `exists_isPerfectDifferenceSetMod_of_isPrimePow` |
| Section 5 (`section:main`) | `polarity`, `absolute_n+1`, `absolute1`, `not_absolute`, `odd1`, `odd2`, `even1`, `even2`, `1248`, `theorem:main`, `86014`, `139AD` | `ProjectivePlanes.lean`, `MainTheorems.lean` | `IsPerfectDifferenceSetMod.isPolarity_cyclicPolarity`, `IsPerfectDifferenceSetMod.card_absolutePoints_cyclicPolarity`, `existsUnique_absolutePoint_mem_of_isAbsoluteLine`, `even_card_nonAbsolutePoints_on_line`, `isAbsoluteLine_iff_card_absolutePoints_eq_one`, `card_absolutePoints_on_line_le_two`, `odd_card_absolutePoints_on_line`, `exists_line_forall_isAbsolutePoint_imp_mem`, `not_isPerfectDifferenceSetMod_one_two_four_eight_prime`, `not_isPerfectDifferenceSetMod_one_two_four_eight_thirteen`, `not_isPerfectDifferenceSetMod_hallSet`, `not_isPerfectDifferenceSetMod_shiftedHallSet` |
| Section 6 (`section:lean`) & Section 8 (`section:future`) | `erdos_707`, `not_erdos_707AM`, smallest forbidden Sidon size `s` | `MainTheorems.lean` | `not_natErdosProblem707_of_counterexample`, `not_natErdosProblem707`, `not_erdosProblem707`, `not_erdosProblem707Prime`, `exists_isPerfectDifferenceSetMod_of_ncard_le_two`, `minForbiddenSidonCard`, `three_le_minForbiddenSidonCard`, `minForbiddenSidonCard_le_five`, `natMinForbiddenSidonCard`, `three_le_natMinForbiddenSidonCard`, `natMinForbiddenSidonCard_le_five` |

## Related formalizations

- **Erdos707.lean (Lean 4 formalization by Boris Alexeev and Dustin G. Mixon)** ([https://borisalexeev.com/papers/Erdos707.lean](https://borisalexeev.com/papers/Erdos707.lean)) — Authors' original ChatGPT-assisted Lean 4 formalization accompanying arXiv:2510.19804 (PNAS 123(21) e2531760123, 2026), also distributed as arXiv v2 ancillary files (https://arxiv.org/src/2510.19804v2/anc/Erdos707.lean) and in https://github.com/plby/lean-proofs/blob/main/src/v4.24.0/ErdosProblems/Erdos707.lean; this Lean 4 package is an independent AI-generated formalization from the paper.
