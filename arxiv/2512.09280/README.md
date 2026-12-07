# A Modular Lean 4 Framework for Confluence and Strong Normalization of Lambda Calculi with Products and Sums

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2512.09280` (*A Modular Lean 4 Framework for Confluence and Strong Normalization of Lambda Calculi with Products and Sums*, by Arthur Ramos, Anjolina Oliveira, Ruy de Queiroz, and Tiago de Veras). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero megatheorem axioms.

## Source & Attribution

- **Title**: *A Modular Lean 4 Framework for Confluence and Strong Normalization of Lambda Calculi with Products and Sums*
- **Author(s)**: Arthur Ramos, Anjolina Oliveira, Ruy de Queiroz, Tiago de Veras
- **Copyright**: Copyright © 2025 Arthur Ramos, Anjolina Oliveira, Ruy de Queiroz, Tiago de Veras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.09280 (`arXiv:2512.09280v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The formalization covers all definitions, meta-theorems, and case studies in `arXiv:2512.09280`:

1. **Generic Abstract Rewriting Systems Framework** (`Papers.arxiv_2512_09280.Rewriting`, Sections 2–3): Directly reuses `Cslib.Foundations.Relation` (`Relation.ReflTransGen`, `Relation.Join`, `Relation.Diamond`, `Relation.LocallyConfluent`, `Relation.Confluent`, `Relation.Terminating`, `Relation.Commute`, `Relation.SN`) to provide `diamond_strip`, repaired `confluent_of_diamond`, `newman`, and `hindley_rosen`.
2. **Untyped Lambda Calculus with De Bruijn Indices** (`Papers.arxiv_2512_09280.Lambda`, Section 4.1 & Appendix A): Complete de Bruijn shifting and substitution lemmas (`shift_zero`, `shift_shift`, `shift_shift_comm`, `shift_shift_succ`, `shift_subst_le`, `shift_subst_ge`, `subst_shift_cancel`, `subst_subst_gen`, `subst_subst`), parallel reduction (`ParRed`), Takahashi's complete development (`parRed_complete`), one-step diamond (`parRed_diamond`), and Church-Rosser confluence (`beta_confluent`).
3. **Combinatory Logic** (`Papers.arxiv_2512_09280.Combinatory`, Section 4.2): SK combinatory logic (`S`, `K`, application) with parallel reduction, complete development, and confluence (`step_confluent`).
4. **Term and String Rewriting via Newman's Lemma** (`Papers.arxiv_2512_09280.CaseStudies`, Section 4.3): Arithmetic expression rewriting (`0 | 1 | e + e | e × e`) and `{a, b}*` idempotent string rewriting (`aa → a`, `bb → b`), each proved terminating by a structural measure, locally confluent via critical pair analysis, and confluent via `Rewriting.newman`.
5. **Simply Typed Lambda Calculus** (`Papers.arxiv_2512_09280.STLC`, Section 5): Typing derivations on de Bruijn terms, weakening, typing substitution, `subject_reduction`, Tait-Girard reducibility candidates (`cr1`, `cr2`, `cr3`), `fundamental_lemma`, and `strong_normalization`.
6. **Extended STLC with Products and Sums** (`Papers.arxiv_2512_09280.STLCext.Syntax` & `STLCext.StrongNorm`, Section 6 & Appendices B–D): Extended types (`base`, `arr`, `prod`, `sum`) and terms (pairs, projections, injections, and binding `case`), complete de Bruijn shifting and parallel substitution lemmas, all 5 computational and 12 congruence reduction rules, all 9 typing rules, `subject_reduction`, `progress`, candidate properties `cr1`–`cr3`, repaired `reducible_case` / `reducible_case_arr`, `fundamental_lemma`, and `strong_normalization`.

## Module Structure

- `Papers/arxiv_2512_09280.lean`: Root umbrella module re-exporting all submodules.
- `Papers/arxiv_2512_09280/Rewriting.lean`: Generic ARS framework on `Cslib.Foundations.Relation`.
- `Papers/arxiv_2512_09280/Lambda.lean`: Untyped de Bruijn lambda calculus and Church-Rosser confluence.
- `Papers/arxiv_2512_09280/Combinatory.lean`: SK combinatory logic confluence via parallel reduction.
- `Papers/arxiv_2512_09280/CaseStudies.lean`: Arithmetic term rewriting and `{a, b}*` string rewriting via Newman's lemma.
- `Papers/arxiv_2512_09280/STLC.lean`: Simply typed lambda calculus, subject reduction, and strong normalization.
- `Papers/arxiv_2512_09280/STLCext/Syntax.lean`: Extended STLC syntax, de Bruijn infrastructure, typing, subject reduction, and progress.
- `Papers/arxiv_2512_09280/STLCext/StrongNorm.lean`: Extended STLC logical relations, candidate properties, case reducibility, and strong normalization.

## Main Formalized Results

| Source item (`main.tex`) | Lean declaration |
| :--- | :--- |
| Definition (Key Properties, §2, `main.tex:171-178`) | `Rewriting.{Star, Joinable, OneStepDiamond, LocalConfluent, Confluent, Terminating}` |
| Theorem `confluent_of_diamond` (§3.1, `main.tex:207-209`) | `Rewriting.confluent_of_diamond` (repaired; counterexample `Rewriting.not_confluent_of_locallyConfluent`) |
| Theorem Newman's Lemma (§3.2, `main.tex:218-220`) | `Rewriting.newman` |
| Theorem Hindley-Rosen (§3.3, `main.tex:228-230`) | `Rewriting.hindley_rosen` |
| Theorem Shifting Lemmas (§4.1 & App. A.1, `main.tex:283-290, 678-690`) | `Lambda.{shift_zero, shift_shift, shift_shift_comm, shift_shift_succ}` |
| Shift-Substitution Interaction (App. A.2, `main.tex:695-703`) | `Lambda.{shift_subst_le, shift_subst_ge, subst_shift_cancel}` |
| Theorem Substitution Composition (§4.1 & App. A.3, `main.tex:292-294, 710-719`) | `Lambda.{subst_subst_gen, subst_subst}` |
| Theorem Takahashi's Method (§4.1, `main.tex:324-327`) | `Lambda.{parRed_complete, parRed_diamond, parRed_confluent, beta_confluent}` |
| Combinatory Logic (§4.2, `main.tex:329-335`) | `Combinatory.{parRed_complete, parRed_diamond, step_confluent}` |
| Term & String Rewriting (§4.3, `main.tex:337-344`) | `CaseStudies.{arith_confluent, str_confluent}` |
| Theorem `subject_reduction` (§5.1, `main.tex:365-367`) | `STLC.subject_reduction` |
| CR1–CR3 (§5.2, `main.tex:390-403`) | `STLC.{cr1, cr2, cr3}` |
| Theorem `fundamental_lemma` (§5.2, `main.tex:411-415`) | `STLC.fundamental_lemma` |
| Theorem `strong_normalization` (§5.2, `main.tex:417-424`) | `STLC.strong_normalization` |
| CR1–CR3 for STLCext (App. B, `main.tex:721-741`) | `STLCext.{cr1, cr2, cr3, cr3_nonIntro}` |
| Theorem `reducible_case` & `reducible_case_arr` (§6.4 & App. B.2, `main.tex:519-528, 751-766`) | `STLCext.{reducible_case, reducible_case_arr, reducible_case_core}` (repaired; counterexamples `not_reducible_case_without_sum_reducible`, `not_reducible_case_arr_without_sum_reducible`) |
| Theorem `strong_normalization` for STLCext (§6.4, `main.tex:551-553`) | `STLCext.{fundamental_lemma, strong_normalization}` |
| Theorem `progress` (§6.5, `main.tex:559-561`) | `STLCext.progress` (plus `STLCext.subject_reduction`) |

## Formalization Notes

During formalization of `arXiv:2512.09280`, four statement discrepancies in the compiled preprint (`main.tex`) required clarification and repair so that the theorems hold as formalized; each literal printed formulation is paired with a compiling counterexample under standard Lean axioms alongside its repaired theorem and full downstream proofs:

1. **One-step diamond vs. local confluence (`main.tex:174, 181-193, 207-209`)**: Section 2 defines `Diamond r` as multi-step local confluence (`∀ a b c, r a b → r a c → Joinable r b c`, explicitly equating it with local confluence in the note at lines 181–184), and Theorem `confluent_of_diamond` (lines 207–209) states `Diamond r → Confluent r` without a termination hypothesis. Local confluence alone does not imply confluence without termination: `Papers.arxiv_2512_09280.Rewriting.not_confluent_of_locallyConfluent` exhibits the standard 4-state counterexample (`0 ↔ 1`, `0 → 2`, `1 → 3`). The repaired theorem `Papers.arxiv_2512_09280.Rewriting.confluent_of_diamond` takes the one-step diamond property (`Relation.Diamond` from `Cslib.Foundations.Relation.Defs`), which is precisely what Takahashi's method (`Lambda.parRed_diamond`) and SK parallel reduction (`Combinatory.parRed_diamond`) establish.

2. **Double-shifting in the printed `subst` listing (`main.tex:273-278`)**: The printed definition of `subst k N` applies `shift k 0 N` in the `n = k` branch while also shifting `N` via `shift 1 0 N` when descending under `lam`. Under that literal definition (`Lambda.substLiteral`), substituting under binders shifts `N` twice, which falsifies Theorem `Substitution Composition` (`main.tex:292-294, 718`; counterexample `Papers.arxiv_2512_09280.Lambda.not_substLiteral_subst`) and `subject_reduction` (`main.tex:365-367`; counterexample `Papers.arxiv_2512_09280.STLC.not_subject_reduction_substLiteral`). Omitting the redundant `shift k 0` in the `n = k` branch (`Lambda.subst`, keeping `shift 1 0 N` in the `lam` branch) restores `subst_subst` verbatim together with Takahashi's method, `subject_reduction`, and `strong_normalization`.

3. **Printed shifting and substitution identities in Section 4.1 and Appendix A (`main.tex:268-271, 286, 681, 696-698, 711-715`)**:
   - The printed `shift (d : Int)` listing (`main.tex:268-271`) does not satisfy `shift_shift` (`main.tex:286, 681`) for negative shift amounts even without index underflow (`Lambda.not_shiftInt_shift` at `d1 = 1, d2 = -1, c = 1, M = var 1`). Restricting to non-negative shift amounts (`d : Nat`) matches all uses in the paper and yields `Lambda.{shift_zero, shift_shift, shift_shift_comm, shift_shift_succ}`.
   - The printed `shift_subst` identity (`main.tex:696-698`), `shift d c (subst k N M) = subst (k + d) (shift d c N) (shift d (c + 1) M)`, combines the index update for `c ≤ k` with the cutoff update for `k ≤ c` and fails in both regimes (`Lambda.not_printed_shift_subst`). It is formalized cleanly as the two standard lemmas `Lambda.shift_subst_le` (`c ≤ k`, cutoff `c`) and `Lambda.shift_subst_ge` (`k ≤ c`, index `k`).
   - The printed `subst_subst_gen_full` identity (`main.tex:711-715`) fails at `l = k = j = 0, M = var 1, N = var 0, P = var 10` (`Lambda.not_printed_subst_subst_gen_full`). The repaired generalization `Lambda.subst_subst_gen` specializes directly at `k = j = 0` to `Lambda.subst_subst` (`main.tex:292-294, 718`).

4. **Scrutinee reducibility hypothesis in `reducible_case` and `reducible_case_arr` (`main.tex:519-528, 751-755`)**: The printed statements assume only `SN M` (rather than `Reducible (A + B) M`) alongside the guarded branch implications `∀ V, M →* inl V → Reducible A V → Reducible C (N₁[V])` (and similarly for `inr`). When `M = inl (λ. 0 0)` and `A = base 0 → base 0`, `M` is a normal form (hence `SN M`) whose payload `λ. 0 0` is not reducible at `A`, making the branch implication vacuous while `case M (0 0) 0` reduces to the diverging term `(λ. 0 0) (λ. 0 0)` (`STLCext.not_reducible_case_without_sum_reducible` and `STLCext.not_reducible_case_arr_without_sum_reducible`). Replacing `SN M` with `Reducible (Ty.sum A B) M` (which is what the inductive hypothesis provides in `fundamental_lemma`) gives the repaired theorems `STLCext.reducible_case` and `STLCext.reducible_case_arr` (as well as `STLCext.reducible_case_core` with unguarded branch hypotheses), completing `STLCext.fundamental_lemma` and `STLCext.strong_normalization`.
