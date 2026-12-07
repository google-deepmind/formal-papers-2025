# Finite Groups with Nearly Half as Many Cyclic Subgroups as Elements (`arXiv:2506.21163v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vaibhav Chhajer, Sumana Hatui, and Palash Sharma, *Finite groups with
nearly half as many cyclic subgroups as elements* (`arXiv:2506.21163v2`), proved **under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional
axioms.

## Source & Attribution

- **Title**: *Finite groups with nearly half as many cyclic subgroups as elements*
- **Author(s)**: Vaibhav Chhajer, Sumana Hatui, Palash Sharma
- **Copyright**: Copyright © 2025 Vaibhav Chhajer, Sumana Hatui, Palash Sharma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.21163 (`arXiv:2506.21163v2`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes 100% of the compiled theorems, lemmas, structural classifications, concrete group
models, and proof arguments from Sections 1–3 of `Classification.tex`
(`arXiv:2506.21163v2`). All finite-group GAP enumerations cited in the paper's proofs are replaced
by complete constructive group-theoretic classifications inside Lean 4. Two motivating open
problems stated in prose in Section 1 are noted as open questions rather than claimed theorems.

## Reusable Library Extensions

* [`PaperLib.GroupTheory.ElementOrderSum.CyclicSubgroupNum`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/ElementOrderSum/CyclicSubgroupNum.lean) — total cyclic subgroup count `Group.numCyclicSubgroups`, involution count `Group.numInvolutions`, identity/involution partitions, `G × C_p` doubling, two-sided involution bounds, and dihedral/cyclic/quaternion formulas.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers.arxiv_2506_21163`](Papers/arxiv_2506_21163/) | Root export importing all concrete formalization modules |
| [`ConcreteGroups`](Papers/arxiv_2506_21163/ConcreteGroups.lean) | Explicit models & invariants for $C_8 \times C_2$, $M_{16}$, $Q_{12}$, $Q_{24}$, $S_3$, `SmallGroup20_1`, `SmallGroup32_{10,13,14}`, `SmallGroup48_{12,13}`, and direct products |
| [`KeyStep`](Papers/arxiv_2506_21163/KeyStep.lean) | Lemma 1.6, Lemma 2.1, key-step excess sum, Theorem 2.2 ($G \times C_p$), and Theorem 1.1 |
| [`TwoGroupUniqueInv`](Papers/arxiv_2506_21163/TwoGroupUniqueInv.lean) | $p$-group subgroup orders, $2$-groups with $\mathcal{O}_2(G) = 1$, order-$8$/$16$ recognizers |
| [`TwoGroupThreeInvolutions`](Papers/arxiv_2506_21163/TwoGroupThreeInvolutions.lean) | Elimination of $2$-groups of order $\ge 64$ with $\mathcal{O}_2(G) \le 3$ and $1 \le n_8 \le 2$ |
| [`HalfOrderOneInvolution`](Papers/arxiv_2506_21163/HalfOrderOneInvolution.lean) | Section 3.1 Property $(P)$, Lemma 3.1, Lemma 3.2, Theorem 1.2(1) |
| [`HalfOrderThreeProps`](Papers/arxiv_2506_21163/HalfOrderThreeProps.lean) | Section 3.2 Properties $(P_1)$/$(P_2)$, Lemma 3.3, Lemma 3.4 |
| [`HalfOrderThreeOrder32`](Papers/arxiv_2506_21163/HalfOrderThreeOrder32.lean) | Lemma 3.5 ($2$-groups with $n_8(G) = 2$ and $\mathcal{O}_2(G) = 3$) |
| [`HalfOrderThreeOrder48`](Papers/arxiv_2506_21163/HalfOrderThreeOrder48.lean) | Lemma 3.6 ($\{2,3\}$-groups with $n_{12}(G) = 2$), `propertyP2_smallGroup48_12` |
| [`HalfOrderMinusOne`](Papers/arxiv_2506_21163/HalfOrderMinusOne.lean) | Section 3.4 Properties $(P_3)$/$(P_4)$, Lemma 3.7, Lemma 3.8 |
| [`HalfOrderMinusOneAndOdd`](Papers/arxiv_2506_21163/HalfOrderMinusOneAndOdd.lean) | Section 3.3, Theorem 1.2(3)–(4), Theorem 1.5, Lemma 3.9 prime-divisor lemma |
| [`HalfOrderPlusMinusOne`](Papers/arxiv_2506_21163/HalfOrderPlusMinusOne.lean) | Section 3.5, Theorem 1.3, Theorem 1.4 |
| [`MainResults`](Papers/arxiv_2506_21163/MainResults.lean) | Rational-division Theorem 1.1, full Theorem 1.2, pairwise non-isomorphisms, subtraction-guarded Lemma 3.9(2) |

## Result Inventory

| Compiled Paper Item (`Classification.tex` v2) | Lean Declaration(s) |
| :--- | :--- |
| Theorem 1.1 (`\label{mainresult}`, lines 183–185) | `theorem_mainresult`, `theorem_mainresult_rat`, `infinitely_many_half_card`, `infinitely_many_card_div_prime_pow`, `infinitely_many_card_div_prime`, `infinitely_many_card_div_prime_rat`, `infinitely_many_half_add_two_pow` |
| Theorem 1.2 (`\label{mainresult_2}`, lines 198–213) | `theorem_mainresult_2`, `theorem_mainresult_2_rat`, `theorem_mainresult_2_part_{one,two,three,four}`, `theorem_mainresult_2_part_{one,two,three,four}_rat`, `half_card_and_numInvolutions_eq_{one,three,half_sub_three}_iff` |
| Theorem 1.3 (`\label{mainresult_3}`, lines 215–227) | `theorem_mainresult_3`, `theorem_mainresult_3_rat` |
| Theorem 1.4 (`\label{mainresult_4}`, lines 230–239) | `theorem_mainresult_4`, `theorem_mainresult_4_rat`, `theorem_mainresult_4_full`, `theorem_mainresult_4_full_rat` |
| Theorem 1.5 (`\label{mainresult_5}`, lines 241–250) | `theorem_mainresult_5`, `theorem_mainresult_5_rat` |
| Lemma 1.6 (`\label{bound}`, lines 254–257) | `lemma_bound`, `lemma_bound_rat`, `numInvolutions_gt_of_half_add`, `numInvolutions_gt_of_half_add_rat` |
| Lemma 2.1 (`\label{normal}`, lines 265–267) | `normal_of_unique_cyclic`, `normal_of_cyclicSubgroupCount_eq_one` |
| Key Step (`\label{keystep}`, lines 270–304) | `keyStep_excess_sum`, `totient_even_of_two_lt`, `two_le_totient_of_two_lt`, `totient_eq_{two,four,six}_iff` |
| Theorem 2.2 (`\label{\|G\|/p}`, lines 307–309) | `numCyclicSubgroups_prod_prime` |
| Lemma 3.1 (`\label{lemma1}`, lines 368–381) | `lemma1` (`PropertyP`, `propertyP_zmod8`) |
| Lemma 3.2 (`\label{Lemma2}`, lines 393–403) | `lemma2_part_one`, `lemma2_part_two`, `lemma2` |
| Lemma 3.3 (`\label{lemma4}`, lines 455–457) | `lemma4`, `not_propertyP1` |
| Lemma 3.4 (`\label{lemma5}`, lines 463–476) | `lemma5`, `cyclicSubgroupCount_eight_or_twelve_of_propertyP2` |
| Lemma 3.5 (`\label{lemma6}`, lines 497–499) | `lemma6_of_cyclicSubgroupCount`, `lemma6` |
| Lemma 3.6 (`\label{lemma7}`, lines 505–507) | `lemma7_of_cyclicSubgroupCount`, `lemma7`, `propertyP2_smallGroup48_12` |
| Lemma 3.7 (`\label{lemma8}`, lines 599–612) | `lemma8` |
| Lemma 3.8 (`\label{lemma9}`, lines 623–625) | `lemma9` |
| Lemma 3.9 (unlabelled lemma, lines 721–727) | `section4_lemma_part_one`, `section4_lemma_part_two`, `section4_lemma_part_two'`, `section4_lemma_part_two_sub` |

## Formalization Notes

None.
