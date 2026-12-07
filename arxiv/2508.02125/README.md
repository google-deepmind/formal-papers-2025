# The zero blocking numbers of generalized Kneser graphs and generalized Johnson graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hau-Yi Lin, Wu-Hsiung Lin, and Gerard Jennhwa Chang,
*The zero blocking numbers of generalized Kneser graphs and generalized Johnson graphs*
(`arXiv:2508.02125v1`).

## Source & Attribution

- **Title**: *The zero blocking numbers of generalized Kneser graphs and generalized Johnson graphs*
- **Author(s)**: Hau-Yi Lin, Wu-Hsiung Lin, Gerard Jennhwa Chang
- **Copyright**: Copyright © 2025 Hau-Yi Lin, Wu-Hsiung Lin, Gerard Jennhwa Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02125 (`arXiv:2508.02125v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled definition, lemma, proposition, theorem, and
boundary remark in `arXiv:2508.02125v1`
(`2025-07-18-zero_blocking-K_n,k,a_-J_n,k,a_-whlin.tex`),
including the cited Afzali–Ghodrati–Maimani results for Kneser and Johnson graphs and the
Fetcie–Jacob–Saavedra twin characterization, with zero `sorry`s.

## Formalization Notes

None. All compiled definitions, propositions, lemmas, theorems, and boundary remarks in
`arXiv:2508.02125v1` hold as stated under the paper's standing finite nonempty graph
conventions and parameter range `n ≥ k > a ≥ 0`.

## Module Map

- `Papers.arxiv_2508_02125` (`Papers/arxiv_2508_02125.lean`): root entrypoint exporting all
  paper modules.
- `Papers.arxiv_2508_02125.Basic`: component minimum, isolated-vertex (`B = 1`) and twin
  (`B = 2`) characterizations, generalized Johnson complement duality, and finite-subset /
  ceiling-division utilities.
- `Papers.arxiv_2508_02125.GeneralizedKneserSmall`: characterizations of `B(K(n, k, a)) ≤ 2`
  vs. `≥ 3`, disjoint-sets upper bound, `n > 2k - a` lower-bound core, and weak upper bound
  for `a ≥ 1 ∨ n = k`.
- `Papers.arxiv_2508_02125.GeneralizedJohnsonSmall`: characterizations of `B(J(n, k, a)) ≤ 2`
  vs. `≥ 3`, upper bound `max a (k - a) + 2`, and common-neighbor set-difference bound.
- `Papers.arxiv_2508_02125.KneserJohnsonBounds`: Afzali–Ghodrati–Maimani exact values for
  `K(n, k)` and `J(n, k)`, boundary cases (`k = 1`, `n = 2k`, `k ≤ n < 2k`, `k = n`), and
  complement duality for `J(n, k)` (`k + 1 ≤ n < 2k`).
- `Papers.arxiv_2508_02125.GeneralizedJohnsonExact`: intersection-avoidance lemma and exact
  formulas for `B(J(n, k, a))` for `a ≥ k/2` and `1 ≤ a < k/2` under large `n`.
- `Papers.arxiv_2508_02125.GeneralizedKneserExact`: full ceiling lower bound, exact value
  `B(K(n, k, a)) = ⌈(k - a) / (a + 1)⌉ + 2`, full weak upper bound `k - a + 2`, monotonicity in
  `n` for `n ≥ 3k - 2a + 1`, and complement upper bound for `J(n, k, a)`.

Shared domain foundations reused from `PaperLib`:
- `PaperLib.Combinatorics.FailedZeroForcing.ZeroBlocking` (`SimpleGraph.IsZeroBlockingSet`,
  `SimpleGraph.zeroBlockingNumber`, `SimpleGraph.IsMinimumZeroBlockingSet`, duality
  `F(G) + B(G) = |V(G)|`).
- `PaperLib.Combinatorics.SimpleGraph.Kneser` (`SimpleGraph.kneserGraph`,
  `SimpleGraph.johnsonGraph`, and boundary/functorial APIs).
- `PaperLib.Combinatorics.SimpleGraph.GeneralizedJohnson`
  (`SimpleGraph.generalizedJohnsonGraph`, complement isomorphism, and finite-subset lemmas).
- `PaperLib.Combinatorics.SimpleGraph.GeneralizedKneser` (`SimpleGraph.generalizedKneserGraph`
  and its adjacency, boundary, functorial, and complement-isomorphism API).
- `PaperLib.Combinatorics.StructuralDecomposition.Twin` (`SimpleGraph.AreTwins`,
  `SimpleGraph.HasTwinPair`, and module characterizations).

## Result Correspondence

| Paper Reference | Lean Declaration(s) (in `Papers.arxiv_2508_02125`) |
| :--- | :--- |
| Section 1, Prop. (`components`) | `zeroBlockingNumber_eq_sInf_connectedComponent`, `zeroBlockingNumber_eq_inf'_of_equiv_connectedComponent`, `zeroBlockingNumber_disjointUnion` |
| Section 1, Prop. (`isolated`) | `zeroBlockingNumber_ge_one`, `zeroBlockingNumber_eq_one_iff_exists_isIsolated` |
| Section 1, Prop. (`twins`) | `zeroBlockingNumber_eq_two_iff_hasTwinPair` |
| Section 1, Thm. (`2024agm`) | `zeroBlockingNumber_kneserGraph_eq_add_two`, `zeroBlockingNumber_johnsonGraph_fin_four_two`, `zeroBlockingNumber_johnsonGraph_eq_add_one`, `zeroBlockingNumber_kneserGraph_and_johnsonGraph_agm2024` |
| Section 1, Boundary remarks | `zeroBlockingNumber_kneserGraph_one`, `zeroBlockingNumber_kneserGraph_two_mul`, `zeroBlockingNumber_kneserGraph_of_le_two_mul_sub_one`, `zeroBlockingNumber_johnsonGraph_one`, `zeroBlockingNumber_johnsonGraph_self` |
| Section 1, Prop. (`change k a`) | `zeroBlockingNumber_generalizedJohnsonGraph_compl`, `zeroBlockingNumber_johnsonGraph_of_lt_two_mul`, `zeroBlockingNumber_generalizedJohnsonGraph_compl_and_johnsonGraph` |
| Section 2, Prop. (`small`) | `zeroBlockingNumber_generalizedKneserGraph_of_le_two_mul_sub_one`, `zeroBlockingNumber_generalizedKneserGraph_pred`, `zeroBlockingNumber_generalizedKneserGraph_two_mul_zero`, `three_le_zeroBlockingNumber_generalizedKneserGraph` |
| Section 2, Lem. (`Lemma 1`) | `zeroBlockingNumber_generalizedKneserGraph_le_of_mul_le` |
| Section 2, Lem. (`Lemma 2`) | `ceil_sub_div_add_one_add_two_le_zeroBlockingNumber_generalizedKneserGraph` |
| Section 2, Thm. (`exact value`) | `zeroBlockingNumber_generalizedKneserGraph_eq_ceil_add_two` |
| Section 2, Thm. (`weak bound`) | `zeroBlockingNumber_generalizedKneserGraph_le_sub_add_two` |
| Section 2, Thm. (monotonicity in `n`) | `zeroBlockingNumber_generalizedKneserGraph_succ_le` |
| Section 3, Prop. (`small2`) | `zeroBlockingNumber_generalizedJohnsonGraph_of_le_two_mul_sub_one`, `zeroBlockingNumber_generalizedJohnsonGraph_one_or_pred`, `zeroBlockingNumber_generalizedJohnsonGraph_two_mul_zero`, `zeroBlockingNumber_generalizedJohnsonGraph_four_mul_pos`, `three_le_zeroBlockingNumber_generalizedJohnsonGraph` |
| Section 3, Thm. (`upper bound`) | `zeroBlockingNumber_generalizedJohnsonGraph_le_max_add_two` |
| Section 3, Remark (complement upper bound) | `zeroBlockingNumber_generalizedJohnsonGraph_le_compl_max_add_two` |
| Section 3, Lem. (`bound`) | `card_sdiff_le_two_mul_of_common_neighbor` |
| Section 3, Lem. (`S1 S2`) | `exists_subset_card_eq_and_inter_ne` |
| Section 3, Thm. (`a ≥ k/2`) | `zeroBlockingNumber_generalizedJohnsonGraph_eq_add_two_of_le` |
| Section 3, Thm. (`1 ≤ a < k/2`) | `zeroBlockingNumber_generalizedJohnsonGraph_eq_sub_add_two_of_lt` |
