# Propositional Measure Logic (`arXiv:2505.14693v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Francisco Aragão, *Propositional Measure Logic*
(`arXiv:2505.14693v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Propositional Measure Logic*
- **Author(s)**: Francisco Aragão
- **Copyright**: Copyright © 2025 Francisco Aragão (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.14693v1 (`arXiv:2505.14693v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Propositional Measure Logic (PML) equips classical propositional formulas with a real-valued
logical measure `μ(φ) ∈ [0, 1]` obtained by lifting a basic weight distribution `p̄` over a finite
collection `C` of classical truth valuations to binary tree-structured *well-formed sequences*
(`WFS`) whose shape mirrors the formula's syntax.

This formalization covers all definitions, worked examples, and theorems of `main.tex` (primarily
English, with brief Portuguese passages in Definition 6 `def:PML` and the concluding section
`Conclusão`), building directly on canonical upstream libraries:

- **`Cslib` & `CslibFrontier`**: classical propositional syntax (`Cslib.Logic.PL.Proposition`),
  Boolean valuation semantics (`CslibFrontier.Logics.Propositional.Semantics`), and Hilbert/Frege
  derivations (`CslibFrontier.Logics.Propositional.Frege`).
- **`Mathlib`**: measurable spaces (`MeasurableSpace`), probability mass functions (`PMF`), and
  probability measures (`MeasureTheory.Measure`, `MeasureTheory.IsProbabilityMeasure`).

## Module Structure

All declarations live inside `namespace Papers.arxiv_2505_14693` and are re-exported by
`Papers/arxiv_2505_14693.lean`:

- **`Papers/arxiv_2505_14693/Defs.lean`**: Propositional formulas (`Formula`), classical
  semantics bridged to `Cslib.Logic.PL.Proposition` (`Formula.toProposition`, `Formula.evalCL`,
  `IsClassicalTautology`, `ClassicalEntails`), well-formed sequences (`WFS`, `WFS.GeneratedFrom`,
  `constWFS`), syntactic association (`Associated`, `associatedFinset`, countability/infinitude
  theorems), semantic justification (`Justifies`, `justifyingFinset`, `justifies_constWFS_iff`),
  and the PML system pair (`pml`).
- **`Papers/arxiv_2505_14693/Measure.lean`**: Aleatory elementary events (`AleatoryEvent`),
  finite discrete sample spaces (`SampleSpace`), basic weight distributions (`BasicWeightDist`,
  `BasicWeightDist.toPMF`, `dirac`, `twoPoint`), recursive weight allotment (`weightAllotment`),
  the logical measure (`logicalMeasure`) realized as a Mathlib probability measure
  (`sampleMeasure`, `logicalMeasure_eq_sampleMeasure_real`), normalization (`0 ≤ μ(φ) ≤ 1`), exact
  connective calculus (`logicalMeasure_neg`, `logicalMeasure_or`, `logicalMeasure_imp`,
  `logicalMeasure_and`), Dirac reduction (`logicalMeasure_dirac`), and strict-interior behavior
  (`logicalMeasure_mem_Ioo_of_atoms`).
- **`Papers/arxiv_2505_14693/Soundness.lean`**: Probabilistic Soundness
  (`probabilistic_soundness`, `logicalMeasure_ge_of_evalCL`, inductive step lemmas, and the
  Hilbert/Frege bridge `probabilistic_soundness_of_frege_proof`), probabilistic entailment
  (`ProbabilisticModusPonensAt`, `probabilisticModusPonensGe_at_one`,
  `logicalMeasure_concl_lower_bound`, `exists_not_probabilisticModusPonensAt`,
  `not_convex_imp_superlevel`), Probabilistic Correctness (`IsProbabilisticallyCorrect`),
  Classical Connection at `k = 1` (`classicalConnection_nilsson_correct`,
  `classicalConnection_nilsson_complete`, `classicalConnection_nilsson_iff`,
  `classicalConnection_pml_correct`, `pmlDiracEntails_one_iff_classicalEntails`,
  `exists_pml_correct_complete_not_deriving_tautology`), and non-completeness relative to
  classical tautologies (`exists_pos_logicalMeasure_not_tautology`,
  `exists_pos_logicalMeasure_contradiction`).
- **`Papers/arxiv_2505_14693/Examples.lean`**: Two-atom valuation space `C = {v₀, v₁, v₂, v₃}`,
  Examples 5, 11, and 14 (`example5_justifyingFinset`, `example9_sampleSpace_card`,
  `example9_justifyingFinset_card`, `example11_logicalMeasure_or_neg`,
  `example11_logicalMeasure_and_neg`), discrepancy witnesses, and unconditional non-degenerate
  joint-hypothesis non-vacuity witnesses (`nonvacuity_probabilistic_soundness`,
  `nonvacuity_classicalConnection`).

## Source-to-Lean Correspondence

Item numbers below follow the compiled LaTeX shared `[theorem]` counter in `main.tex`.

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2505_14693` |
| :--- | :--- |
| Definition 1 (`def:Formula`, L83–95) | `Formula`, `Formula.and`, `Formula.toProposition`, `Formula.evalCL` |
| Definition 2 (`def:SequenceBemFormada`, L111–124) | `WFS`, `WFS.GeneratedFrom` |
| Definition 3 (`def:associacao`, L130–152) | `Associated`, `associatedSet`, `associatedFinset`, `card_associatedFinset` |
| Countability/infinitude of `S*` & `A_φ` (L163–164, L172–173) | `infinite_wfs_generatedFrom`, `countable_wfs_generatedFrom`, `finite_associatedSet`, `infinite_nonAssociatedSet`, `countable_nonAssociatedSet` |
| Definition 4 (`def:justificacaoBis`, L178–209) | `Justifies`, `justifyingFinset`, `justifies_constWFS_iff` |
| Example 5 (`Ex:justificationExemploUnico`, L221–251) | `twoAtomValuations`, `example5_justifyingFinset`, `example5_printed_tuples_not_justifying` |
| Definition 6 (`def:PML`, L255–261) | `pml` |
| Definitions 7–8 (`def:sigmaalgebra`, `def:measure`, L266–285) | Mathlib `MeasurableSpace`, `MeasureTheory.Measure`, `MeasureTheory.IsProbabilityMeasure` |
| Definitions 9–10 (`def:AleatoryEvent`, `def:SampleSpace`, L294–308) | `AleatoryEvent`, `SampleSpace`, `instMeasurableSpaceAleatoryEvent` |
| Example 11 (`ex:ElementaryAleatoryEventOfaFormulaDISJUNCAO`, L311–324) | `example9_sampleSpace_card`, `example9_justifyingFinset_card` |
| Definition 12 (Weight Allotment, L342–356) | `BasicWeightDist`, `BasicWeightDist.toPMF`, `weightAllotment`, `sum_associatedFinset_weightAllotment_eq_one` |
| Definition 13 (`def:LogicalMeasure`, L374–388) | `logicalMeasure`, `samplePMF`, `sampleMeasure`, `logicalMeasure_eq_sampleMeasure_real`, `logicalMeasure_nonneg`, `logicalMeasure_le_one` |
| Example 14 (`Ex:LogicalMeasure03`, L394–419) | `example11_logicalMeasure_or_neg`, `example11_logicalMeasure_and_neg`, `example11_justifyingFinset_card` |
| Definition 15 (Probabilistic Entailment, L438–442) & surface note (L453) | `ProbabilisticModusPonensAt`, `ProbabilisticModusPonensGeAt`, `probabilisticModusPonensGe_at_one`, `logicalMeasure_concl_lower_bound`, `exists_not_probabilisticModusPonensAt`, `not_convex_imp_superlevel` |
| Theorem 16 (Probabilistic Soundness, L460–462 & proof L498–554) | `probabilistic_soundness`, `logicalMeasure_ge_of_evalCL`, `probabilistic_soundness_of_frege_proof` |
| Definition 17 (Probabilistic Correctness, L474–476) & completeness (L478–484) | `IsProbabilisticallyCorrect`, `IsProbabilisticallyComplete`, `ProbabilisticSemEntails` |
| Theorem 18 (Classical Connection, L487–496) | `classicalConnection_nilsson_correct`, `classicalConnection_nilsson_complete`, `classicalConnection_nilsson_iff`, `classicalConnection_pml_correct`, `pmlDiracEntails_one_iff_classicalEntails`, `exists_pml_correct_complete_not_deriving_tautology` |
| Subsection 4.3 (About Completeness, L557–564) | `exists_pos_logicalMeasure_not_tautology`, `exists_pos_logicalMeasure_contradiction` |

## Formalization Notes

The formalization notes below record minor typographical slips and semantic clarifications
identified while formalizing `arXiv:2505.14693v1` (`main.tex`):

1. **Disjunction justification clause (Definition 4, `main.tex:200-203`, `def:justificacaoBis`)**:
   In the printed clause for `α ∨ β`, the second disjunct writes `|≈(s_i, β)` instead of
   `|≈(s_j, β)` even though `main.tex:182-183` specifies that `s_i` and `s_j` are associated with
   `α` and `β` respectively. The formalization uses `(s₂, β)` in `Justifies`, which matches the
   intended binary association structure and yields `μ(α ∨ β) = μ(α) + μ(β) - μ(α)μ(β)`.

2. **Derived conjunction (Definition 1 & Example 5, `main.tex:83-95, 221, 538-554`)**:
   Definition 1 lists atomic letters, `¬`, `∨`, and `→`, while Example 5 and the soundness proof
   also write `α ∧ β`. Defining `Formula.and α β := (α.neg.or β.neg).neg` keeps the primitive
   syntax faithful to Definition 1 while reproducing the exact binary association shape
   (`associated_and_pair_iff`), conjunctive justification (`justifies_and_pair_iff`), and product
   measure law (`logicalMeasure_and`).

3. **Printed tuple and set listings in Examples 5, 11, and 14**:
   - **Example 5 (`main.tex:221-251`, `Ex:justificationExemploUnico`)**: For `φ = A ∧ ¬B`, the
     text states the correct criterion `v_i(A) = 1` and `v_j(B) ≠ 1` (`main.tex:237`), whose
     exact justifying set is `{⟨v₂, v₀⟩, ⟨v₂, v₂⟩, ⟨v₃, v₀⟩, ⟨v₃, v₂⟩}`
     (`example5_justifyingFinset`). The printed list at `main.tex:241-249` instead contains
     `⟨v₂, v₁⟩`, `⟨v₂, v₃⟩`, and `⟨v₃, v₃⟩`, which violate `v_j(B) ≠ 1` as formally witnessed by
     `example5_printed_tuples_not_justifying`.
   - **Example 11 (`main.tex:311-324`, `ex:ElementaryAleatoryEventOfaFormulaDISJUNCAO`)**: For
     `φ = A ∨ B` over `C = {v₀, v₁, v₂, v₃}`, the full sample space `A_{A ∨ B}` has cardinality
     `4² = 16` (`example9_sampleSpace_card`) and the justifying set `J_{A ∨ B}` has cardinality
     `12` (`example9_justifyingFinset_card`), whereas `main.tex:315-322` prints a 4-element subset.
   - **Example 14 (`main.tex:394-419`, `Ex:LogicalMeasure03`)**: For `φ = A ∨ ¬B`, the justifying
     set `J_{A ∨ ¬B}` has cardinality `12` (`example11_justifyingFinset_card`) and logical measure
     `1 - (p̄(v₀) + p̄(v₁))(p̄(v₁) + p̄(v₃))` (`example11_logicalMeasure_or_neg`). The 4-element
     set `{⟨v₂, v₀⟩, ⟨v₂, v₂⟩, ⟨v₃, v₀⟩, ⟨v₃, v₂⟩}` printed at `main.tex:401-408` is `J_{A ∧ ¬B}`,
     whose measure is `(p̄(v₂) + p̄(v₃))(p̄(v₀) + p̄(v₂))` (`example11_logicalMeasure_and_neg`).

4. **Probabilistic modus ponens at thresholds `0 < k < 1` (Definition 15, `main.tex:438-442`)**:
   Under `logicalMeasure`, threshold modus ponens (`μ(P) ≥ k` and `μ(P → Q) ≥ k` implying
   `μ(Q) ≥ k`) holds unconditionally at `k = 1` (`probabilisticModusPonensGe_at_one`), while for
   every `k ∈ (0, 1)` the sharp lower bound is `1 - (1 - k)/μ(P) ≤ μ(Q)`
   (`logicalMeasure_concl_lower_bound`) and strict preservation above `k` fails on concrete basic
   weight distributions (`exists_not_probabilisticModusPonensAt`).

5. **Classical Connection at `k = 1`: Nilsson vs. unrestricted PML semantics (Theorem 18, `main.tex:487-496`)**:
   In Subsection 4.1, Probabilistic Correctness and Completeness are introduced following Nilsson
   (1986) and Fagin–Halpern–Megiddo (1990), without specifying a concrete proof system `⊢_P`
   (deferred to Section 6.4, `main.tex:618-622`).
   - Under Nilsson's classical probability semantics (`nilssonProb`), threshold-`1` semantic
     entailment is equivalent to classical entailment (`nilssonEntails_one_iff_classicalEntails`),
     yielding both branches of Theorem 18 (Classical Connection): correctness implies classical
     soundness (`classicalConnection_nilsson_correct`) and completeness implies that classical
     entailment is contained in `⊢_P` (`classicalConnection_nilsson_complete`).
   - Under PML's `logicalMeasure`, correctness at `k = 1` still implies classical soundness via
     Dirac distributions (`classicalConnection_pml_correct`), and deterministic/Dirac completeness
     at `k = 1` recovers classical entailment (`pmlDiracEntails_one_iff_classicalEntails`).
     However, over *unrestricted* basic weight distributions, every formula lies strictly in
     `(0, 1)` under the uniform two-valuation distribution (`logicalMeasure_mem_Ioo_of_atoms`,
     `not_pmlEntails_one_empty`), so a logic complete for unrestricted PML entailment at `k = 1`
     need not derive classical tautologies such as `A ∨ ¬A` (witnessed by
     `exists_pml_correct_complete_not_deriving_tautology`).
