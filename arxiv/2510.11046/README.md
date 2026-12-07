# A Recursive Definition for the Polymatroid Tutte Polynomial (`arXiv:2510.11046`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Xiaxia Guan, Xian'an Jin, and Weiling Yang,
> *A recursive definition for the polymatroid Tutte polynomial*,
> `arXiv:2510.11046` (2025).

## Scope

All definitions, preliminary propositions, claims, case analyses, and main theorems of the paper
are formalized and proved unconditionally inside `namespace Papers.arxiv_2510_11046` on canonical
`BasePolymatroid`, `Polymatroid`, and `Matroid` carriers.

Specifically, the formalization establishes:

1. **Order-independence and deletion–contraction–slice recalls (Theorems 1.7 and 1.10,
   Propositions 2.1 and 2.2)**: 1-to-1 recalls of `tuttePolyOrd_indep`,
   `matroid_tuttePoly_eq_toBasePolymatroid`, `tuttePoly_tutteRecStep`, `eraseSlice_rank_formula`,
   and all four minor commutation identities (`delete_delete_comm`, `delete_contract_comm`,
   `contract_delete_comm`, `contract_contract_comm`).
2. **Choice-independent recursive definition (Theorem 1.12, first claim)**: evaluating the
   deletion–contraction–slice recurrence `tutteRecStep` by strong induction on `|P.E|` along any
   element-selection rule `choose` yields a well-defined bivariate polynomial
   `recTuttePoly P : MvPolynomial (Fin 2) ℤ` independent of `choose` (`recTuttePolyWith_congr`),
   proved directly via two-step expansion symmetry (`tutteRecStep_two_step_comm`) without invoking
   `BasePolymatroid.tuttePoly`, together with uniqueness (`existsUnique_isRecTuttePoly`,
   `existsUnique_tutteRecStep`).
3. **Coincidence with the Bernardi–Kálmán–Postnikov Tutte polynomial (Theorem 1.12, second claim)**:
   `recTuttePoly P = P.tuttePoly` for every signed integer base polymatroid `P`
   (`recTuttePoly_eq_tuttePoly`), together with ground-set relabeling invariance
   (`mapEquiv_recTuttePoly`) and specializations to nonnegative polymatroids
   (`recTuttePoly_polymatroid_eq_tuttePoly`) and finite matroids (`recTuttePoly_matroid_eq_tuttePoly`).

## Module Structure

- [`Papers/arxiv_2510_11046.lean`](Papers/arxiv_2510_11046/): top-level umbrella importing all
  formalization modules.
- [`Defs.lean`](Papers/arxiv_2510_11046/Defs.lean): coordinate intervals `coordRange`, single-step recursive operator
  `tutteRecStep`, choice-dependent recursive evaluation `recTuttePolyWith`, canonical recursive
  Tutte polynomial `recTuttePoly`, specification predicate `IsRecTuttePoly`, recalls of
  order-independence `tuttePolyOrd_indep` (Theorem 1.7), matroid specialization
  `matroid_tuttePoly_eq_toBasePolymatroid`, the recursive formula `tuttePoly_tutteRecStep`
  (Theorem 1.10), projected-slice rank formula `eraseSlice_rank_formula` (Proposition 2.1), and
  all four minor commutation lemmas `delete_delete_comm`, `delete_contract_comm`,
  `contract_delete_comm`, and `contract_contract_comm` (Proposition 2.2).
- [`SliceAnalysis.lean`](Papers/arxiv_2510_11046/SliceAnalysis.lean): coordinate-interval endpoints under single-element
  deletion, contraction, and projected slices; commutation of projected slices with deletion
  (`eraseSlice_delete_comm`, Claim 1); and the interior-coordinate trichotomy
  (`eraseSlice_maxCoord_eq_minCoord_iff`, `card_coordRange_eraseSlice_eq_one_iff` for Claims 2–3,
  and `subcase_3_2_1_props`).
- [`FiberIdentities.lean`](Papers/arxiv_2510_11046/FiberIdentities.lean): fiber-wise slice–deletion (`sum_eraseSlice_delete_eq`),
  slice–contraction (`sum_eraseSlice_contract_eq`), double-slice symmetry (`double_eraseSlice_eq`,
  `sum_double_eraseSlice_eq`), and boundary-collapse indicator (`sum_interior_deg_indicator_eq`)
  identities.
- [`Commutativity.lean`](Papers/arxiv_2510_11046/Commutativity.lean): full two-step expansion symmetry
  `tutteRecStep_two_step_comm` across all coordinate-interval cases for distinct elements `s, t ∈ P.E`.
- [`WellDefinedness.lean`](Papers/arxiv_2510_11046/WellDefinedness.lean): strong-induction proof of choice independence
  `recTuttePolyWith_congr` (Theorem 1.12), universal recursive relation `recTuttePoly_eq_tutteRecStep`,
  uniqueness `eq_recTuttePoly_of_isRecTuttePoly`, `existsUnique_isRecTuttePoly`, and
  `existsUnique_tutteRecStep`, equivalence `recTuttePoly_eq_tuttePoly` with `P.tuttePoly`
  (Theorem 1.12), ground-set relabeling invariance `mapEquiv_recTuttePoly`, specializations to
  `Polymatroid` and `Matroid`, and the non-degenerate verification `nondegenerate_uniformTop_witness`.

## Source & Attribution

- **Title**: *A recursive definition for the polymatroid Tutte polynomial*
- **Authors**: Xiaxia Guan, Xian'an Jin, Weiling Yang
- **Source**: `arXiv:2510.11046v1` (submitted 2025-10-13), <https://arxiv.org/abs/2510.11046>
- **Copyright**: Copyright © 2025 Xiaxia Guan, Xian'an Jin, and Weiling Yang (retained under CC BY 4.0).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Provided without warranties in accordance with Section 5 of the
  Creative Commons Attribution 4.0 International Public License
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2510_11046.lean`,
  `Papers/arxiv_2510_11046/*.lean`, `Papers/arxiv_2510_11046/README.md`, and
  `## Formalization Notes`) is an AI-generated adaptation translating the mathematical
  definitions, lemmas, and proofs of the source preprint into Lean 4.
- **Non-Endorsement**: No endorsement of this formalization by the original authors is implied.
