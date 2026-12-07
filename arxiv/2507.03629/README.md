# Towards Automatic Error Recovery in Parsing Expression Grammars

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Towards Automatic Error Recovery in Parsing Expression Grammars* (`arXiv:2507.03629`, SBLP'18, DOI `10.1145/3264637.3264638`) by Sérgio Queiroz de Medeiros and Fabio Mascarenhas, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Towards Automatic Error Recovery in Parsing Expression*
- **Author(s)**: Sérgio Queiroz de Medeiros, Fabio Mascarenhas
- **Copyright**: Copyright © 2018 Sérgio Queiroz de Medeiros, Fabio Mascarenhas (`\copyrightyear{2018}`, rights retained)
- **Source**: https://arxiv.org/abs/2507.03629 (`arXiv:2507.03629v1`); DOI: https://doi.org/10.1145/3264637.3264638
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, semantics, algorithms, soundness properties, and grammar case studies from `main.tex` inside `namespace Papers.arxiv_2507_03629`, exported via `Papers/arxiv_2507_03629.lean`:

- **Section 2 (`sec:pegs`, `main.tex:211-450`)**: Syntax and big-step operational semantics of PEGs with labeled failures and recovery expressions, conservative extension over standard PEGs, synchronizing recovery `(!S .)*`, and the tiny Java grammar case study (Figures 1–3).
- **Section 3 (`sec:algo`, `main.tex:451-630`)**: `FIRST`, `FOLLOW`, and `calck` sets via Knaster–Tarski least fixed points, Algorithm 1 (`alg:annotate`: `annotate`, `labexp`, `addlab`), sublanguage monotonicity, LL(1) language preservation and zero-error recovery, and the dangling-else analysis on Figure 1/Figure 2.
- **Section 4 (`sec:eval`, `main.tex:631-987`)**: Formal grammar case studies from Section 4.1 (`castexp` left-factoring, error production `&(exp ASSIGN) ⇑^{ExpAssign}`, Figure 4 non-LL(1) language shrinkage and syntactic-predicate repair) and Section 4.2 (modified repetition recovery `(!flw [p₁]^l)*`).
- **Empirical evaluation note**: Table 1 (`main.tex:889-967`) and surrounding prose in Section 4 report empirical error-recovery counts on the external Titan compiler test suite; those experimental corpus benchmarks are outside mathematical formalization, whereas every formal mechanism, grammar phenomenon, and algorithm modification discussed in Section 4 is proved as a theorem.

### Upstream Reuse

- `Mathlib.Computability.Language` (`Language T`) is used for `LabeledPEG.fullLanguage` and `LabeledPEG.prefixLanguage`.
- `Mathlib.Order.FixedPoints` (`OrderHom.lfp`) is used to define `firstNT` and `followNT` as least fixed points on complete lattices without finite-type restrictions, paired with a kernel-computable list-set fixed-point engine proved equal to `OrderHom.lfp`.

## Module Structure

| Module | Contents & Main Results | Source (`main.tex`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2507_03629/Defs.lean` | `ParsingExpr`, `LabeledPEG`, `ParseOutcome`, non-recovering `Eval` and recovering `EvalRec`, `fullLanguage`/`prefixLanguage : Language T`, determinism (`eval_deterministic`, `evalRec_deterministic`), suffix invariants (`eval_isSuffix`, `evalRec_isSuffix`), conservative extension (`eval_unlabeled_ne_err`), synchronizing recovery (`skipUntil`, `eval_recoveryStar`), and sound fuel-bounded evaluators (`evalFuel_sound`, `evalRecFuel_sound`). | `§2` (`250-449`) |
| `Papers/arxiv_2507_03629/FirstFollow.lean` | `Lookahead T`, set-level `firstNT := (firstStep G).lfp`, `first`, `calck`, `followNT := (followStep G).lfp`, operational soundness (`eval_ok_first_sound`, `eval_ok_headLookahead_mem_calck`), and computable list-set fixed points proved exact (`setOf_firstNTList_eq_firstNT`, `setOf_firstExprList_eq_first`, `setOf_calckList_eq_calck`, `setOf_followNTList_eq_followNT`). | `§3` (`451-553`) |
| `Papers/arxiv_2507_03629/Algorithm.lean` | Synchronizing recovery `recoveryExpr` (`eval_recoveryExpr`, `evalRec_recoveryExpr`), Algorithm 1 (`addlab`, `labexp`, `annotateLoop`, `annotateSubsetWithState`, `annotateWithState`, `annotate`), Section 4.2 `modifiedStarExpr` (`eval_modifiedStar_of_head_mem`, `eval_modifiedStar_throws_of_fail_off_follow`), sublanguage monotonicity (`annotate_fullLanguage_subset`, `annotate_prefixLanguage_subset`), LL(1) language preservation (`annotate_fullLanguage_eq_of_isLL1`), zero-error recovery (`evalRec_annotate_zero_errors_of_isLL1`), and recursive non-vacuity witness (`isLL1Grammar_nonvacuity`). | `§3` (`460-618`), `§4.2` (`870-882`) |
| `Papers/arxiv_2507_03629/JavaExample.lean` | Tiny Java PEG (`javaGrammar`, Figure 1), labeled version (`javaLabeledGrammar`, Figure 2, 26 labels via `javaLabels_count_eq_26`), Figure 3 error reporting & recovery (`javaError_noRecovery_throws_rpw`, `javaError_withRpwRecovery_throws_semia`, `javaError_fullRecovery_completes`), dangling-else non-disjointness (`javaGrammar_dangling_else`), Algorithm 1 matching 25/26 Figure 2 labels (`annotate_javaGrammar_matches_fig2_except_else`), and end-to-end automatic recovery (`annotate_javaGrammar_recovers_fig3`). | `Figs. 1–3` (`215-445, 612-618`) |
| `Papers/arxiv_2507_03629/TitanExamples.lean` | Section 4.1 `castexp` left-factoring (`annotate_castGrammar_no_labels`, `annotate_castFactored_labels_type`), error production (`errorProd_catches_invalid_lvalue`), Figure 4 non-LL(1) language shrinkage and predicate repair (`annotate_titanUnlabeled_shrinks_language`, `annotate_titanWithPreds_accepts_valid_inputs`), and Section 4.2 repetition recovery (`repRecovery_standard_fails_vs_modified_recovers`). | `§4.1–4.2`, `Fig. 4` (`706-882`) |

## Main Theorems

All declarations live in `namespace Papers.arxiv_2507_03629`:

- `eval_deterministic`, `evalRec_deterministic`: Both non-recovering and recovering PEG evaluations are deterministic.
- `eval_unlabeled_ne_err`: Conservative extension — unlabeled PEGs never produce labeled failures.
- `eval_ok_first_sound`, `eval_ok_headLookahead_mem_calck`: Operational soundness of `FIRST` and `calck` with respect to successful PEG derivations.
- `setOf_firstNTList_eq_firstNT`, `setOf_followNTList_eq_followNT`: Exact agreement between the computable list-set fixed-point algorithm and the lattice-theoretic `OrderHom.lfp` definitions.
- `annotate_fullLanguage_subset`, `annotate_prefixLanguage_subset`: Algorithm 1 never accepts strings outside the original language on any predicate-free PEG.
- `annotate_fullLanguage_eq_of_isLL1`: For every finite LL(1) PEG `G`, Algorithm 1 preserves the exact full-input language: `(annotate nonTerms terms G).fullLanguage = G.fullLanguage`.
- `evalRec_annotate_zero_errors_of_isLL1`: On every finite LL(1) PEG `G`, every valid input `w ∈ G.fullLanguage` is parsed to `.ok []` with an empty error log even with all automatically generated recovery expressions active.
- `isLL1Grammar_nonvacuity`: Unconditional non-degenerate witness on a recursive multi-nonterminal arithmetic expression PEG (`Expr ← Term ('+' Term)*`, `Term ← '(' Expr ')' / 'n'`).
- `javaError_noRecovery_throws_rpw`, `javaError_withRpwRecovery_throws_semia`, `javaError_fullRecovery_completes`: Step-by-step formal verification of Figure 3 error reporting and recovery.
- `javaGrammar_dangling_else`, `annotate_javaGrammar_matches_fig2_except_else`, `annotate_javaGrammar_recovers_fig3`: Formal verification that Algorithm 1 inserts 25 labels matching Figure 2 on every rule except the dangling-else `[Stmt]^else`, and automatically recovers both Figure 3 errors end-to-end.
- `annotate_castGrammar_no_labels`, `annotate_castFactored_labels_type`: Left-factoring `castexp` enables Algorithm 1 to annotate `type` while preserving the language.
- `errorProd_catches_invalid_lvalue`: The syntactic-predicate error production `&(exp ASSIGN) ⇑^{ExpAssign}` rejects invalid assignment targets while accepting valid assignments and expressions.
- `annotate_titanUnlabeled_shrinks_language`, `annotate_titanWithPreds_accepts_valid_inputs`: Formal witness of Figure 4 showing that Algorithm 1 strictly shrinks the language of non-LL(1) choices (`local x = import "foo"`), and that adding `!(IMPORT / FOREIGN)` and `!FOREIGN` restores zero-error acceptance.
- `repRecovery_standard_fails_vs_modified_recovers`: Formal comparison showing that Section 4.2's `(!flw [p₁]^l)*` recovers from stray trailing tokens where standard Algorithm 1 fails without recovery.
