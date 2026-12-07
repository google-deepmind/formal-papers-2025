# Gödel Mirror: A Formal System for Contradiction-Driven Recursion (`arXiv:2509.16239`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jhet Chan, *Gödel Mirror: A Formal System for
Contradiction-Driven Recursion* (`arXiv:2509.16239`), verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Gödel Mirror: A Formal System For Contradiction-Driven Recursion*
- **Author(s)**: Jhet Chan
- **Copyright**: Copyright © 2025 Jhet Chan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.16239 (`arXiv:2509.16239v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This package formalizes all definitions, operational semantics, meta-theoretic claims,
Mirror-Completion properties, and case-study execution traces from `main.tex`
(Sections 3, 5, 6, and 7; Section 4 is an informal denotational perspective explicitly deferred by the
paper to future work, and Sections 1, 2, 8, 9, and Appendix A are prose/open-problem discussions).

Formal verification of the exact literal operational semantics of Section 3.3 (`main.tex:129-156`)
establishes the sound core properties (determinism and confluence of `Step`, irreducibility of
`base` and `selfRef`, stratification of all unary `MirrorSystem` terms, and non-termination),
**refutes** the literal statements of all four main claims under the published rules as written,
and proves **sharp repaired versions** where repairable (Progress normal-form dichotomy, guarded
Label Preservation, and the three-step Controlled Reaction to Paradox under the outer-redex
re-entry rule described in the paper's proof sketches at `main.tex:214` and `main.tex:281`).
Proposition 1 (Weak Normalization for Stratified Terms, `main.tex:239-241`) is irreparably false
under both the literal and repaired operational semantics.

All proofs use strictly **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero megatheorems.

## Formalization Notes

All counterexamples and repairs below are proved unconditionally under standard Lean axioms on the
exact literal syntax (`MirrorSystem`), paradox predicate (`IsParadox`), operational semantics
(`Step`), and completion procedure (`complete`) defined in `main.tex` (`arXiv:2509.16239`). No
strictly dependent downstream results were omitted: all subsequent claims (including Proposition 1
and the Section 7 case study) are addressed directly under both `Step` and `StepRepaired`.

1. **Theorem 1 (Progress, `main.tex:185-187`, `arXiv:2509.16239`)**:
   The statement asserts that every `t : MirrorSystem` is either `base` or reducible. However,
   Section 3.3 (`main.tex:156`) already notes that `self_ref` is irreducible, and in addition
   `named "a" base` is stuck because `[Reduction-Named]` (`main.tex:152`) requires the inner term
   to step while `base` is irreducible; under literal `[Reduction-Reentry]` (`main.tex:142`),
   `enter (named s self_ref)` is also stuck. These counterexamples are formally proved in
   `Papers.arxiv_2509_16239.not_progress_literal` (single-step `Step`),
   `Papers.arxiv_2509_16239.not_progress_literal_multiStep` (`MultiStep`),
   `Papers.arxiv_2509_16239.not_progress_base_or_selfRef` (even when `selfRef` is included as a
   value), and `Papers.arxiv_2509_16239.not_progress_repaired` (even under `StepRepaired`). The
   exact normal-form sets (`IsIrreducible` for `Step`, `IsIrreducibleRepaired` for `StepRepaired`)
   and sharp progress dichotomies are proved in
   `Papers.arxiv_2509_16239.normal_step_iff_isIrreducible`,
   `Papers.arxiv_2509_16239.progress_exact`, `normal_stepRepaired_iff`, and
   `Papers.arxiv_2509_16239.progress_repaired_exact`.

2. **Theorem 2 (Label Preservation, `main.tex:197-199`, `arXiv:2509.16239`)**:
   The statement omits the side condition `¬ is_paradox (named s t)` (equivalently `t ≠ self_ref`).
   When `t = self_ref`, `[Reduction-Paradox]` (`main.tex:130-133`) fires and produces
   `cap (named s self_ref)` (witnessed by `named "Liar" selfRef → cap (named "Liar" selfRef)`),
   which does not have `named s` at the head
   (`Papers.arxiv_2509_16239.not_label_preservation_literal` for `Step`,
   `Papers.arxiv_2509_16239.not_label_preservation_multiStep` for `MultiStep`, and
   `Papers.arxiv_2509_16239.not_label_preservation_repaired` for `StepRepaired`). Adding
   `¬ IsParadox (.named s t)` makes Label Preservation true for single-step `Step` and (because
   `self_ref` is never produced by any rule, `not_step_selfRef`) for `ReflTransGen Step` and
   `MultiStep` as well (`Papers.arxiv_2509_16239.label_preservation_of_not_isParadox`,
   `label_preservation_reflTransGen_of_not_isParadox`,
   `Papers.arxiv_2509_16239.label_preservation_multiStep_of_not_isParadox`, and
   `Papers.arxiv_2509_16239.label_preservation_repaired_of_not_isParadox`).

3. **Theorem 3 (Controlled Reaction to Paradox, `main.tex:207-212`, `arXiv:2509.16239`) and
   `[Reduction-Reentry]` (`main.tex:140-143`)**:
   In Section 3.3 (`main.tex:142`), `[Reduction-Reentry]` is stated as
   `enter(t) → node(t) if ¬ is_paradox(t)`, placing the negation guard on the inner term `t`.
   For a paradoxical term `t = named s self_ref`, the first two steps
   `t → cap(t) → enter(t)` fire deterministically (`paradox_first_two_steps_literal`), but
   `is_paradox(t)` remains true inside `enter(t)`, so literal `[Reduction-Reentry]` cannot fire
   and `enter(t)` is stuck (`Papers.arxiv_2509_16239.normal_enter_of_isParadox`,
   `Papers.arxiv_2509_16239.not_step_enter_node_of_isParadox`,
   `Papers.arxiv_2509_16239.not_relatesInSteps_three_of_isParadox`,
   `Papers.arxiv_2509_16239.not_multiStep_node_of_isParadox`,
   `Papers.arxiv_2509_16239.not_controlled_reaction_literal`). The proof sketch at `main.tex:214`
   and trace narrative at `main.tex:281` explain that the intended guard is
   `¬ is_paradox(enter(t))` (which holds unconditionally because the outer constructor is `enter`).
   Under the resulting repaired semantics `StepRepaired`, Theorem 3 and the Section 7.2 execution
   trace hold deterministically in exactly three steps
   (`Papers.arxiv_2509_16239.controlled_reaction_repaired`,
   `Papers.arxiv_2509_16239.relatesInSteps_three_of_isParadox_repaired`,
   `Papers.arxiv_2509_16239.unique_relatesInSteps_three_of_isParadox_repaired`,
   `paradoxicalTerm_repaired_trace`).

4. **Proposition 1 (Weak Normalization for Stratified Terms, `main.tex:239-241`, `arXiv:2509.16239`)**:
   Because every constructor of `MirrorSystem` (`main.tex:96-102`) has arity 0 or 1, every term
   contains at most one paradoxical subterm and zero nested paradoxes (`forall_isStratified`,
   `subterm_isParadox_unique`). Nevertheless, `complete t` is not in general irreducible under
   either `Step` or `StepRepaired`:
   - On paradox-free terms such as `node base`, `complete (node base) = node base`, which reduces
     infinitely via `[Reduction-Node]` (`not_normal_complete_node_base`,
     `Papers.arxiv_2509_16239.not_weak_normalization_stratified`,
     `Papers.arxiv_2509_16239.not_weak_normalization_stratified_normalizable`,
     `Papers.arxiv_2509_16239.not_weak_normalization_stratified_repaired`,
     `Papers.arxiv_2509_16239.not_weak_normalization_stratified_normalizable_repaired`).
   - On every term `t` containing a paradoxical subterm (including `named "Liar" self_ref`),
     replacing `p` by `node p` (`main.tex:231`) both leaves `p` present as a subterm
     (`hasParadoxSubterm_complete_of_hasParadoxSubterm`) and places a `node` constructor that
     triggers non-terminating `[Reduction-Node]` growth, so `complete t` is neither normal nor
     weakly normalizable under either `Step` or `StepRepaired`
     (`Papers.arxiv_2509_16239.not_weak_normalization_paradox`,
     `Papers.arxiv_2509_16239.not_normal_complete_of_hasParadoxSubterm`,
     `Papers.arxiv_2509_16239.not_normalizable_complete_of_hasParadoxSubterm`,
     `not_normal_repaired_complete_of_hasParadoxSubterm`,
     `not_normalizable_repaired_complete_of_hasParadoxSubterm`).
   - `complete t` is normal (under both `Step` and `StepRepaired`) if and only if `t` belongs to
     the pure value fragment `IsIrreducibleRepaired`
     (`Papers.arxiv_2509_16239.normal_step_complete_iff`,
     `Papers.arxiv_2509_16239.normal_stepRepaired_complete_iff`).

5. **Non-Vacuity Witnesses**:
   Unconditional non-degenerate witnesses verifying that `IsParadox`, `IsStratified`, the guarded
   Label Preservation hypotheses, and all five reduction rules of `Step` are jointly inhabited are
   proved in `witness_paradox_and_stratified`, `witness_label_preservation_hypotheses`, and
   `witness_all_five_step_rules`.

## Structure & Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2509_16239` | Status |
| :--- | :--- | :--- |
| §3.1 Syntax (`main.tex:96-102`) | `MirrorSystem` | Faithful |
| §3.2 State Classification (`main.tex:112-121`) | `MirrorState`, `classify`, `IsParadox`, `classify_eq_paradox_iff` | Faithful |
| §3.3 Operational Semantics (`main.tex:125-156`) | `Step`, `MultiStep`, `step?`, `step_iff_step?_eq_some`, `step_rightUnique`, `step_confluent`, `mirrorLTS`, `normal_base`, `normal_selfRef` | Faithful |
| §3.3 Repaired Re-entry (`main.tex:214, 281`) | `StepRepaired`, `MultiStepRepaired`, `stepRepaired?`, `stepRepaired_rightUnique`, `stepRepaired_confluent` | Companion repair |
| §5.1 Theorem 1: Progress (`main.tex:185-187`) | `not_progress_literal`, `not_progress_literal_multiStep`, `not_progress_base_or_selfRef`, `not_progress_repaired`; `IsIrreducible`, `normal_step_iff_isIrreducible`, `progress_exact`, `progress_repaired_exact` | Refuted + exact dichotomy |
| §5.2 Theorem 2: Label Preservation (`main.tex:197-199`) | `not_label_preservation_literal`, `not_label_preservation_multiStep`, `not_label_preservation_repaired`; `label_preservation_of_not_isParadox`, `label_preservation_multiStep_of_not_isParadox` | Refuted + sharp repair |
| §5.3 Theorem 3: Controlled Reaction to Paradox (`main.tex:207-212`) | `paradox_first_two_steps_literal`, `normal_enter_of_isParadox`, `not_controlled_reaction_literal`, `not_relatesInSteps_three_of_isParadox`, `not_multiStep_node_of_isParadox`; `controlled_reaction_repaired`, `relatesInSteps_three_of_isParadox_repaired`, `unique_relatesInSteps_three_of_isParadox_repaired` | Refuted literally + repaired under `StepRepaired` |
| §6.1 Mirror-Completion (`main.tex:226-233`) | `DirectSubterm`, `Subterm`, `ProperSubterm`, `HasParadoxSubterm`, `IsStratified`, `complete`, `complete_of_isParadox`, `complete_eq_self_of_not_hasParadoxSubterm`, `forall_isStratified`, `subterm_isParadox_unique` | Faithful |
| §6.2 Proposition 1: Weak Normalization (`main.tex:239-241`) | `not_weak_normalization_stratified`, `not_weak_normalization_stratified_normalizable`, `not_weak_normalization_stratified_repaired`, `not_normalizable_complete_of_hasParadoxSubterm`, `normal_step_complete_iff`, `normal_stepRepaired_complete_iff` | Refuted irreparably |
| §7 Case Study (`main.tex:252-284`) | `paradoxicalTerm`, `isParadox_paradoxicalTerm`, `classify_paradoxicalTerm`, `paradoxicalTerm_literal_trace_stuck`, `paradoxicalTerm_repaired_trace` | Faithful trace analysis |

## Upstream Declarations Reused

- **Mathlib** (`Mathlib.Logic.Relation`): `Relation.TransGen`, `Relation.ReflTransGen`, `Relator.RightUnique`.
- **Cslib** (`Cslib.Foundations.Relation.{Defs, RelatesInSteps, Termination, Confluence}`, `Cslib.Foundations.Semantics.LTS.{Basic, Relation}`): `Relation.Normal`, `Relation.Normalizable`, `Relation.Terminating`, `Relation.Confluent`, `Relation.RelatesInSteps`, `Relation.RightUnique.to_confluent`, `Relation.Normal.reflTransGen_eq`, `Relation.Terminating.to_normalizing`, `Cslib.LTS`, `Cslib.LTS.Relation.toLTS`, `Cslib.LTS.Deterministic`.
