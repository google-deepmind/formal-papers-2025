# Undecidability of the First-Order Theory of the Remainder (`arXiv:2506.03204`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Mihai Prunescu, *On the first-order theory of the remainder* (`arXiv:2506.03204`), proving under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that the complete first-order theory of `(ℕ, mod)` is undecidable.

## Formalization Notes

Notes on statement discrepancies between `modundecidable.tex` (`arXiv:2506.03204`) and the Lean 4 formalization.

### 1. Typographical Variable Swap in Displayed Successor Formula (`modundecidable.tex:124`)

- **Source location**: `modundecidable.tex` (`arXiv:2506.03204`), Proof of the unnumbered Lemma, line 124.
- **Note**: The proof gives the following first-order formula to define `x = S(y) = y + 1` in `(ℕ+, <)`:
  $$x = S(y) \text{ if } x > y \wedge \forall z\, (z > x \to (z = y \vee z > y)).$$
  Inside the universal clause, `x` and `y` are swapped relative to the intended condition
  $$y < x \wedge \forall z\, (y < z \to (z = x \vee x < z)).$$
  Whenever `y < x < z`, transitivity of `<` already gives `y < z`, so the displayed clause `z > x → (z = y ∨ z > y)` holds automatically for every `x > y` in `ℕ+`. Consequently, the displayed formula characterizes `x > y` rather than `x = y + 1`.
- **Lean counterexample**: `Papers.arxiv_2506_03204.erratum_swapped_succFormula_counterexample` in `Papers/arxiv_2506_03204/RobinsonDefinability.lean` witnesses this discrepancy on `ℕ+` at `y = 1` and `x = 3`, where `Papers.arxiv_2506_03204.swappedSuccFormula` holds while `3 ≠ 1 + 1`.
- **Repair used in formalization**: `Papers.arxiv_2506_03204.pnatSuccFormula` defines `x = y + 1` via `y < x ∧ ∀ z, y < z → (z = x ∨ x < z)`, proved equivalent to `x = y + 1` on `ℕ+` in `Papers.arxiv_2506_03204.realize_pnatSuccFormula` and used to interpret `(ℕ+, S, ∣)` inside `(ℕ+, <, ∣)` in `Papers.arxiv_2506_03204.orderDvdToSuccDvdInterp`.

## Source & Attribution

- **Title**: *On the first-order theory of the remainder*
- **Author(s)**: Mihai Prunescu
- **Copyright**: Copyright © 2025 Mihai Prunescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03204 (`arXiv:2506.03204v1`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, cited external definability theorems, and undecidability results in `modundecidable.tex` (up to `\end{document}`), proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms:

- Julia Robinson (1949) Theorem 1.1 (`+` definable in `(ℕ+, *, S)` and in `(ℕ+, *, <)`) and Theorem 1.2 (`*` definable in `(ℕ+, S, ∣)` via Chinese Remainder Theorem and Dirichlet/prime congruence witnesses) are proved directly on `ℕ+`.
- Undecidability of true arithmetic `(Language.arithmetic.completeTheory ℕ).IsUndecidable` and interpretation transfer of undecidability (`Theory.isUndecidable_completeTheory_of_interprets_of_finite`) are proved directly via `PaperLib.ModelTheory.Decidability.InterpretationTransfer`.
- A minor typographical variable swap in the displayed successor formula at line 124 of `modundecidable.tex` is documented with a compiling counterexample and repaired in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2506_03204.lean`: Root export importing the paper formalization modules.
- `Papers/arxiv_2506_03204/Languages.lean`: Computable first-order languages `remLanguage`, `orderDvdLanguage`, `mulSuccLanguage`, `mulLtLanguage`, and `succDvdLanguage` with `ComputableLanguage` and `Finite` symbol instances, canonical structures on `ℕ` and `ℕ+`, and the abstract remainder axioms `IsRemLike` (including equivalence of condition `(1)` with `∀ y : ℕ, op y y = 0` via `isRemLike_cond1_iff_forall_self`).
- `Papers/arxiv_2506_03204/RobinsonDefinability.lean`:
  - First-order definability of successor `S` from `<` on `ℕ+` (`pnatSuccFormula`, `realize_pnatSuccFormula`) and the counterexample `erratum_swapped_succFormula_counterexample` to the displayed line-124 formula `swappedSuccFormula`.
  - Robinson (1949) Theorem 1.1 (`pnatAddFormula`, `robinsonThm1_1_add_in_mulSucc`, `mulLtToMulSuccInterp`, `robinsonThm1_1_add_in_mulLt`) and Theorem 1.2 (`pnatMulFormula`, `robinsonThm1_2_mul_in_succDvd`).
  - Definability of `+` and `*` in `(ℕ+, <, ∣)` (`orderDvdAddFormula`, `orderDvdMulFormula`), syntactic interpretation `orderDvdToArithInterp` of `Language.arithmetic` on `ℕ` in `(ℕ+, <, ∣)`, and undecidability of `orderDvdLanguage.completeTheory ℕ+` (`tarski_mostowski_robinson_orderDvd_undecidable`).
- `Papers/arxiv_2506_03204/Main.lean`:
  - Definability of `x = 0` (`isZeroFormula`), the positive-integer domain `ℕ+` (`x ≠ 0`), strict order `<`, and divisibility `∣` in `(ℕ, op)` for any `IsRemLike op` (`remToOrderDvdInterp`, `remToOrderDvdInterp_interprets`).
  - Unnumbered Lemma (`lemma_rem_undecidable`): undecidability of `(remLanguage.completeTheory ℕ)` for any `IsRemLike op`.
  - Verification of `IsRemLike Nat.mod` (`natMod_isRemLike`, with `n % 0 = n`), unnumbered Corollary (`corollary_mod_undecidable`), concrete paper examples (`natMod_paper_examples`), and sharpness check for the totalized value at `0` (`natMod_zero_choice_sharpness`).
- Supporting reusable library module: `PaperLib.ModelTheory.Decidability.InterpretationTransfer` (computability of `SyntacticInterpretation.translateSentence` and decidability/undecidability transfer between interpreted complete theories, plus undecidability of true arithmetic).

## Source-to-Lean Correspondence

| Compiled Source Item (`modundecidable.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Remainder examples & `n mod 0 := n` (lines 98–108) | `Papers.arxiv_2506_03204.natMod_paper_examples`, `natMod_zero_choice_sharpness` |
| Remainder conditions `(1)`–`(3)` & `(1) ↔ ∀ y, y # y = 0` (lines 114–119) | `Papers.arxiv_2506_03204.IsRemLike`, `isRemLike_cond1_iff_forall_self` |
| Unnumbered Lemma (lines 112–121) | `Papers.arxiv_2506_03204.lemma_rem_undecidable` |
| Robinson (1949) Thm 1.1 & Thm 1.2 (line 123) | `robinsonThm1_1_add_in_mulSucc`, `robinsonThm1_1_add_in_mulLt`, `robinsonThm1_2_mul_in_succDvd` |
| Successor from `<` (line 124; repaired) | `pnatSuccFormula`, `realize_pnatSuccFormula`, `swappedSuccFormula`, `erratum_swapped_succFormula_counterexample` |
| Definability of `(+, *)` & TMR undecidability of `(ℕ+, <, ∣)` (lines 125–126) | `orderDvdAddFormula`, `orderDvdMulFormula`, `orderDvdToArithInterp`, `tarski_mostowski_robinson_orderDvd_undecidable` |
| Interpretation of `(ℕ+, <, ∣)` in `(ℕ, #)` (lines 127–134) | `isZeroFormula`, `remToOrderDvdInterp`, `remToOrderDvdInterp_interprets`, `pnat_lt_iff_coe_lt`, `pnat_dvd_iff_coe_dvd` |
| Unnumbered Corollary (lines 138–142) | `natMod_isRemLike`, `corollary_mod_undecidable` |
