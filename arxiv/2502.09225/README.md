# A Coq Formalization of Unification Modulo Exclusive-Or (`arXiv:2502.09225`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yichi Xu, Daniel J. Dougherty, and Rose Bohrer, *A Coq Formalization of Unification Modulo Exclusive-Or* (`arXiv:2502.09225`, published in EPTCS 416, 2025, pp. 267–273, `doi:10.4204/EPTCS.416.23`).

## Formalization Notes

Source: Yichi Xu, Daniel J. Dougherty, and Rose Bohrer, *A Coq Formalization of Unification Modulo Exclusive-Or*, `arXiv:2502.09225` (published in EPTCS 416, 2025, pp. 267–273, `doi:10.4204/EPTCS.416.23`; `main.tex`).

None.

## Source & Attribution

- **Title**: A Coq Formalization of Unification Modulo Exclusive-Or
- **Authors**: Yichi Xu, Daniel J. Dougherty, and Rose Bohrer (Worcester Polytechnic Institute)
- **Source**: `arXiv:2502.09225v1` ([https://arxiv.org/abs/2502.09225](https://arxiv.org/abs/2502.09225)), EPTCS 416, 2025, pp. 267–273, DOI: [10.4204/EPTCS.416.23](https://doi.org/10.4204/EPTCS.416.23), publication date `2025-02-13` (staged source without a version-pinned metadata file; corresponds to the published EPTCS 416 / `arXiv:2502.09225` TeX)
- **Copyright**: Copyright © 2025 Yichi Xu, Daniel J. Dougherty, and Rose Bohrer (retained by the authors under the license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2502_09225.lean`, `Papers/arxiv_2502_09225/*.lean`, and `README.md`) is an AI-generated adaptation translating and proving the definitions, algorithms, and theorems from `main.tex` in Lean 4.
- **Non-Endorsement**: No endorsement of this formalization by Yichi Xu, Daniel J. Dougherty, Rose Bohrer, or the licensor is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or unproven conjectures.
- **Coverage**: Formalizes the full term syntax, XOR congruence relation, list-shaped term representation (`LTerm`), intrinsic list XOR equivalence (`LEqv`), round-trip lemmas (Lemmas 1–2), canonical normalizing rewrite system (`normalizeLTerm`, Theorem 1) with decidable equivalence checker, constructor disequalities, modified Liu–Lynch two-rule rewrite system (`Trivial` and `Variable Substitution`), terminating executable algorithm `xorUnification`, and all five correctness theorems (soundness, most-general unifier, idempotence, completeness for unifiable problems, and `none` for non-unifiable problems).
- **Signature boundary (matching the paper)**: As stated in Sections 1 and 5 of the paper, the formalized term signature consists of natural-number constants (`0` as the XOR unit), string variables, and binary XOR (`⊕`), without uninterpreted or homomorphic function symbols.
- **Formalization notes**: None (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source Section | `main.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Entire paper | `Papers.arxiv_2502_09225` | Re-exports `Defs`, `ListTerm`, `Unification` |
| Section 3 (Background: Vernam cipher, XOR axioms, zero-RHS reduction) & Section 4.1 (Figures 1–2) & Section 4.3 (constructor disequalities) | Lines 147–268, 364–370 | `Papers.arxiv_2502_09225.Defs` | `XORUnification.Term`, `XORUnification.zeroTerm`, `XORUnification.Eqv`, `XORUnification.Eqv.oplus_eqv_zero_iff`, `XORUnification.vernam_decrypt`, `XORUnification.hard_example1_eqv_zero`, `XORUnification.hard_example2_eqv_zero`, `XORUnification.Atom`, `XORUnification.Term.toFinset`, `XORUnification.Eqv.toFinset_eq`, `XORUnification.not_eqv_const_one_var`, `XORUnification.not_eqv_const_one_const_two`, `XORUnification.Subst`, `XORUnification.SolvesProblems`, `XORUnification.ProblemsUnifiable`, `XORUnification.IsMGU`, `XORUnification.Subst.IsIdempotent` |
| Section 4.2 (XOR-Rewrite System: `lTerm`, $f_{tlt}$, $f_{ltt}$, $\approx\approx$, Lemmas 1–2, $f_R$, Theorem 1, syntactic checker) | Lines 258–298 | `Papers.arxiv_2502_09225.ListTerm` | `XORUnification.LTerm`, `XORUnification.termToList`, `XORUnification.listToTerm`, `XORUnification.LEqv`, `XORUnification.eqv_iff_termToList_leqv`, `XORUnification.leqv_iff_listToTerm_eqv`, `XORUnification.IsCanonical`, `XORUnification.normalizeLTerm`, `XORUnification.leqv_iff_normalizeLTerm_eq`, `XORUnification.eqvBool`, `XORUnification.eqvBool_eq_true_iff`, `XORUnification.instDecidableRelEqv`, `XORUnification.ltermSubst` |
| Section 3 (Equations (2)–(3): **Trivial** & **Variable Substitution**) & Section 4.3 (Figures 3–4: algorithm & correctness) | Lines 165–195, 300–349 | `Papers.arxiv_2502_09225.Unification` | `XORUnification.RewriteStep`, `XORUnification.IsSolvedForm`, `XORUnification.IsValidState`, `XORUnification.RewriteStep.preserves_solves`, `XORUnification.RewriteStep.preserves_isValidState`, `XORUnification.unifyStep`, `XORUnification.unifyLoop`, `XORUnification.xorUnification`, `XORUnification.xorUnification_solves`, `XORUnification.xorUnification_mgu`, `XORUnification.xorUnification_strictIdempotent`, `XORUnification.xorUnification_idpt`, `XORUnification.unifiable_return_sub`, `XORUnification.not_unifiable_return_none`, `XORUnification.benchmark_unifiable_three_var_system`, `XORUnification.benchmark_nonunifiable_system` |

## Related formalizations

- **Original Rocq/Coq/Isabelle/AFP formalization (Yichi Xu, Daniel J. Dougherty, Rose Bohrer)** — Original Rocq/Coq/Isabelle/AFP formalization described in arXiv:2502.09225; this Lean 4 package is an independent AI-generated formalization from the paper.
