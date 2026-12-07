# Theorem Provers: One Size Fits All? (`arXiv:2509.15015`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Theorem Provers: One Size Fits All?*
- **Author(s)**: Harrison Oates, Hyeonggeun Yun, Nikhila Gurusinghe
- **Copyright**: Copyright © 2025 Harrison Oates, Hyeonggeun Yun, Nikhila Gurusinghe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.15015 (`arXiv:2509.15015v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes in Lean 4 (`v4.36.0`) the formal mathematical benchmark developed in
Sections 3.2–3.3 of *Theorem Provers: One Size Fits All?* (`arXiv:2509.15015`): the correctness of
polymorphic insertion sort via multisets (in both the Coq `List`-based formulation and the Idris2
dependently typed length-indexed `Vect` formulation), together with their computational equivalence
and a compiling formalization-note counterexample for a base-case discrepancy in the introductory
Haskell snippet.

All definitions and theorems live inside `namespace Papers.arxiv_2509_15015` and are proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`, reusing canonical upstream carriers from `Mathlib` (`List.IsChain`, `List.orderedInsert`,
`List.insertionSort`, `List.Pairwise`, `List.SortedLE`, `Multiset.ofList`, `Multiset.count`,
`List.Vector`) and `Cslib` (`List.insertionSortM`).

The remainder of the paper consists of qualitative usability comparisons between Coq and Idris2,
installation reports (Section 3.1), extracted-code runtime benchmarks (Section 3.3), and community
metrics (Section 3.4, Table 1; Section 5, Table 2), which are non-mathematical empirical prose
outside the formalization scope.

## Module Structure

- [`Papers/arxiv_2509_15015.lean`](Papers/arxiv_2509_15015/): Top-level umbrella re-exporting all
  modules below.
- [`Papers/arxiv_2509_15015/ListSort.lean`](Papers/arxiv_2509_15015/ListSort.lean): Polymorphic list insertion sort,
  inductive adjacent-pair sortedness (`Sorted`), multiset `contents`, Lemmas (4)–(6), Main Theorem
  (`main.tex:352–408`), Coq hypothesis bridges (`leq_dec`, `leq_trans`, `leq_total`), agreement
  with `Cslib`'s `List.insertionSortM`, concrete witnesses, and the Haskell base-case
  counterexample (`main.tex:343–349`).
- [`Papers/arxiv_2509_15015/VectSort.lean`](Papers/arxiv_2509_15015/VectSort.lean): Length-indexed `List.Vector`
  certified insertion sort mirroring the Idris2 development (`VectSorted`, `ElemsAreSame`,
  `HeadIs`, `ofList`, `vectInsertAux`, `vectInsert`, `vectInsertionSort`,
  `main.tex:411–448, 490–495, 531–541`), order-preserving `List`/`Vector` conversions,
  computational equivalence with `ListSort`, and verification of the paper's `[2, 1, 3]` example.

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2509_15015.*`) |
| :--- | :--- |
| Inductive `sorted`, eqs. (1)–(3) (`main.tex:353–357, 383–387`) | `Sorted`, `sorted_nil`, `sorted_singleton`, `sorted_cons` |
| Multiset `contents` & multiplicity extensionality (`main.tex:359–360`) | `contents`, `contents_eq_iff_count_eq`, `contents_eq_iff_perm` |
| Coq `leq_dec`, `leq_trans`, `leq_total` (`main.tex:390–392`) | `total_of_coq_total`, `coq_total_of_total`, `refl_of_coq_total` |
| Coq `Fixpoint insert` & `sort` (`main.tex:396–406`) | `insert`, `sort`, `insert_nil`, `insert_cons`, `sort_nil`, `sort_cons` |
| Lemma (4): `contents (insert x l) = contents (x :: l)` (`main.tex:364`) | `contents_insert` |
| Lemma (5): `sorted l → sorted (insert x l)` (`main.tex:365`) | `sorted_insert`, `pairwise_insert` |
| Lemma (6): `contents l = contents (sort l)` (`main.tex:366`) | `contents_sort` |
| Main Theorem (`main.tex:370–372`) | `insertion_sort_correct`, `insertion_sort_correct_of_coq_hyps`, `insertion_sort_pairwise_correct_of_coq_hyps`, `insertion_sort_correct_linearOrder` |
| Idris2 `IsSorted`, `ElemsAreSame`, `HeadIs` (`main.tex:413–438`) | `VectSorted`, `isSortedZero`, `isSortedOne`, `isSortedMany`, `ElemsAreSame`, `HeadIs`, `mkHeadIs` |
| Idris2 `insert'`, `insert`, `insertionSort` (`main.tex:428–438, 491–494, 533–536`) | `vectInsertAux`, `vectInsert`, `vectInsertionSort`, `vectInsertionSort_sorted`, `vectInsertionSort_elemsAreSame` |
| `fromList`/`toList` support & `List`/`Vect` agreement (`main.tex:442`) | `ofList`, `toList_ofList`, `ofList_getElem`, `vectInsertionSort_val_toList`, `vectInsertionSort_ofList_toList`, `vectInsertionSort_ofList_correct` |
| Concrete benchmark example (`main.tex:539–540`) | `sort_example_213`, `vectInsertionSort_example_213` |
| Non-degenerate joint-hypothesis witnesses | `insertion_sort_nonvacuity_int`, `insertion_sort_nonvacuity_preorder`, `vectInsertionSort_nonvacuity_int` |

## Formalization Notes

1. **Base case in the introductory Haskell `insert` snippet (`main.tex:343–349`, `arXiv:2509.15015`):**
   In the introductory Haskell listing at `main.tex:344`, the empty-list clause is printed as
   `insert i [] = []` rather than `insert i [] = [i]`. Under the printed clause (transcribed as
   `Papers.arxiv_2509_15015.haskellInsert` and `Papers.arxiv_2509_15015.haskellSort`), every
   list is mapped to `[]` (`haskellSort_eq_nil`), which violates multiset preservation in Lemma (4)
   (`haskellInsert_contents_ne`, concrete witness `haskellInsert_contents_counterexample`) and in
   Lemma (6) and the Main Theorem (`haskellSort_contents_ne`, concrete witness
   `haskellSort_contents_counterexample`). The paper's actual Coq (`main.tex:398`, `| [] => [i]`)
   and Idris2 (`main.tex:432–433`, `([y] ** (IsSortedOne y, XsIsXs [y]))`) implementations both
   return the singleton list `[i]`; the main formalization follows that specification via
   `List.orderedInsert` and `List.insertionSort`.
2. **Transitivity in adjacent-pair vs. all-pairs sortedness (`main.tex:390–392`, `arXiv:2509.15015`):**
   The Coq development lists three hypotheses on `leq`: `leq_dec`, `leq_trans`, and `leq_total`.
   For the inductive adjacent-pair predicate `Sorted` (`List.IsChain`), decidability and totality
   alone already suffice for `sorted_insert`, `sorted_sort`, and `insertion_sort_correct`. When
   transitivity `leq_trans` (`IsTrans α leq`) is also assumed, `sorted_iff_pairwise` shows that
   `Sorted` coincides with all-pairs `List.Pairwise`, giving the strengthened theorem
   `insertion_sort_pairwise_correct_of_coq_hyps`.
