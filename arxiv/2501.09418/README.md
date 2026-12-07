# Verified and Optimized Implementation of Orthologic Proof Search

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Simon Guilloud and Clément Pit-Claudel,
*Verified and Optimized Implementation of Orthologic Proof Search* (`arXiv:2501.09418`),
entirely inside `namespace Papers.arxiv_2501_09418` under standard Lean axioms.

## Source & Attribution

- **Title**: *Verified and Optimized Implementation of Orthologic Proof Search*
- **Author(s)**: Simon Guilloud, Clément Pit-Claudel
- **Copyright**: Copyright © 2025 Simon Guilloud, Clément Pit-Claudel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.09418 (`arXiv:2501.09418v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2501_09418` | Public umbrella exporting all submodules |
| `Papers.arxiv_2501_09418.Ortholattice` | Ortholattice class, Table 1 variety equivalence (`V1`–`V9` and duals), Boolean embedding, non-distributive ortholattice `MO₂` |
| `Papers.arxiv_2501_09418.SequentCalculus` | `Term`, `AnTerm`, `Sequent`, 13-rule calculus `OLProof`, soundness, Lindenbaum-algebra completeness |
| `Papers.arxiv_2501_09418.CutElimination` | Constructive cut elimination (`cutElimination`), subformula property, cycle pruning, quadratic depth bound `4 n²` |
| `Papers.arxiv_2501_09418.DecisionProcedure` | Baseline `decideOL_base` (Figure 2), proof-producing `proveOL_base`, completeness at fuel `4 n²`, rule invertibility, optimized `decideOL_opti` |
| `Papers.arxiv_2501_09418.Memoization` | State-monad combinators `mor`/`mand`, `LawfulMemoMap`, association-list (`OL+o+l`) and `Std.TreeMap` (`OL+o+m`) memoization, `O(n²)` cache-domain bound |
| `Papers.arxiv_2501_09418.Pointers` | `TermPointer`, preorder `addPointerSeq` with injectivity and explicit address-lookup inverse `lookupPointer`, `decideOL_pointers` / `decideOL_withPointers` (`OL+o+m+φ`) |
| `Papers.arxiv_2501_09418.Examples` | Orthologic-accelerated DPLL solver `olTauto`, Section 8 swap family, reflection certifications, `MO₂` non-vacuity witness |

## Main Formalized Results

All declarations below live in `namespace Papers.arxiv_2501_09418`.

| Paper Reference (`main.tex`, `arXiv:2501.09418`) | Lean Declaration(s) |
| --- | --- |
| Section 2, Table 1 (`V1`–`V9`, `V1'`–`V9'`, `main.tex:290-331`) | `Ortholattice`, `OrtholatticeVariety`, `Ortholattice.toVariety`, `Ortholattice.ofVariety`, `Ortholattice.ofBooleanAlgebra`, `MO2`, `MO2.not_distributive` |
| Section 2, Orthologic syntax & sequents (`main.tex:333-369`) | `Term`, `Term.eval`, `AnTerm`, `AnTerm.evalL`, `AnTerm.evalR`, `Sequent`, `Sequent.ValidIn`, `Sequent.Valid` |
| Section 2, 13-rule sequent calculus (`main.tex:355-398`) | `OLProof`, `OLProof.sound`, `OLProof.sound_le`, `OLProof.sound_eq`, `Lindenbaum`, `OLProof.complete`, `OLProof.provable_iff_valid`, `OLProof.le_iff_valid`, `OLProof.eq_iff_valid`, `not_olProof_distrib` |
| Section 3, Cut elimination & contraction edge case (`sect:cutelim`, `main.tex:400-521`) | `CFProof`, `CFProof.cut`, `cutElimination`, `innerCutElim`, `contractRightOrLeftOrCut` |
| Section 4, Figure 2 baseline decision procedure `OL` (`sect:tactic`, `main.tex:523-572`) | `decideOL_base`, `proveOL_base`, `proveOL_base_isSome_eq`, `decideOL_base_correct`, `canonicalFuel`, `decideOL_base_complete`, `decideOL_base_iff_provable`, `decideLeq_iff_valid`, `decideEq_iff_valid` |
| Section 4, Quadratic proof-depth bound (`sect:tactic`, `main.tex:566-571`) | `OLProof.prune_cycles`, `OLProof.card_sequents_le_four_sq`, `exists_cutFree_depth_le` |
| Section 4, Reflection & invertible-rule optimization `OL+o` (`sect:tactic`, `main.tex:573-623`) | `rightAnd_iff`, `leftOr_iff`, `rightNot_iff`, `leftNot_iff`, `decideOL_opti`, `decideOL_opti_sound`, `decideOL_opti_complete`, `exists_decideOL_opti_iff_provable`, `eval_le_of_decideOL_opti`, `eval_eq_of_decideOL_opti` |
| Section 5, Theorem (Subformula Property) (`sect:memoization`, `main.tex:636-638`) | `SubformulaClosed`, `OLProof.onlySubterms`, `subformula_property` |
| Section 5, Verified memoization `OL+o+l` & `OL+o+m` (`sect:memoization`, `main.tex:640-690`) | `mor`, `mand`, `mor_correct`, `mand_correct`, `LawfulMemoMap`, `ListMemoMap`, `compareTerm`, `compareAnTerm`, `compareSequent`, `FMapMemo`, `decideOL_memoGen`, `decideOL_memo`, `decideOL_fmap`, `decideOL_memoGen_correct`, `decideOL_memo_correct`, `decideOL_fmap_correct`, `decideOL_memoGen_domain_subterms` |
| Section 6, Reference equality & `OL+o+m+φ` (`sect:pointers`, `main.tex:691-738`) | `Pointer`, `TermPointer`, `AnPointer`, `AnTermPointer`, `forgetPointer`, `getPointer`, `getAnPointer`, `compareAnPointerPair`, `PointerMemoMap`, `addPointerAux`, `addPointerSeq`, `addPointerSeq_subterm_range`, `addPointerSeq_injective`, `lookupPointer`, `getPointer_lookupPointer`, `lookupPointer_getPointer`, `addPointerSeq_invertible`, `decideOL_pointers`, `decideOL_pointers_correct`, `decideOL_withPointers`, `decideOL_withPointers_correct`, `eval_le_of_decideOL_withPointers`, `eval_eq_of_decideOL_withPointers` |
| Section 7, Proof-producing search, `test_tauto02_0`, and `oltauto` (`sect:ocaml`, `main.tex:739-765`) | `proveOL_base`, `olTauto`, `olTauto_iff_valid`, `test_tauto02_0_norm_eq`, `distrib_classical_tauto` |
| Section 8, Parametric swap equality family & examples (`sect:bench`, `main.tex:249, 576, 779-786`) | `swapFamilyLHS`, `swapFamilyRHS`, `swapFamily_provable`, `swapFamily_eval_eq`, `swapFamily_two_certified`, `example_intro_ortholattice`, `example_intro_bool`, `example_reflection_ortholattice`, `example_reflection_bool`, `ortholattice_nonvacuous` |

## Upstream Reuse

- `Mathlib.Order.BooleanAlgebra.Defs` (`Ortholattice.ofBooleanAlgebra`, embedding every Boolean algebra into `Ortholattice`)
- `Mathlib.Data.Finset.Card` (finite subformula sets, `sequentsOver`, and the `4 n²` depth bound)
- `Std.Data.TreeMap.{Basic,Lemmas}` (verified balanced search trees backing `FMapMemo` and `PointerMemoMap`, matching Coq's AVL maps `FMapAVL`)

## Scope Notes

- All mathematical definitions, algorithms, soundness and completeness theorems, cut elimination, subformula property, verified memoization, preorder pointer assignment with explicit inverse, and the orthologic-accelerated Boolean validity solver `olTauto` from `arXiv:2501.09418` are formalized unconditionally under standard Lean axioms.
- As noted in the paper (`main.tex:673`), fuel-based memoization (`decideOL_memo`, `decideOL_fmap`, `decideOL_pointers`) can cache `false` on fuel exhaustion; accordingly, soundness is proved for all memoized variants (`decideOL_memo_correct`, `decideOL_fmap_correct`, `decideOL_pointers_correct`, `decideOL_withPointers_correct`), while completeness is proved for `decideOL_base` (at explicit fuel `4 n²`) and `decideOL_opti` (existential fuel).
- Coq-specific OCaml plugin tactics (`olcert_goal`, `olnormalize`) and empirical wall-clock runtime measurements on Intel Core i9 hardware (Tables/Figures in Sections 7–8) are outside pure Lean 4 theorem-proving scope; the underlying proof-producing search (`proveOL_base`), orthologic-accelerated DPLL solver (`olTauto`), `test_tauto02_0` ortholattice normalization equality, and Section 8 benchmark equality family are formalized and proved.
