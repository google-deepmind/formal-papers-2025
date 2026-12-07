# Formalization of *Classical Fibonacci compositions* (`arXiv:2509.04493v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Brian Hopkins's paper *Classical Fibonacci compositions* (`arXiv:2509.04493v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized theorems.

## Source & Attribution

- **Title**: *Classical Fibonacci compositions*
- **Author(s)**: Brian Hopkins
- **Copyright**: Copyright © 2025 Brian Hopkins (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.04493 (`arXiv:2509.04493v1`); DOI: https://doi.org/10.1080/00150517.2025.2556149; Fibonacci Quart. 64(2) (2026) 311-318
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proposition, theorem, identity, and concrete figure example in `CFCx2.tex` is formalized in `namespace Papers.arxiv_2509_04493` on top of canonical `Composition n` (`Mathlib.Combinatorics.Enumerative.Composition`, `PaperLib.Combinatorics.Enumerative.Composition`) and `Nat.fib` (`Mathlib.Data.Nat.Fib.Basic`).

## Module Map

- [Papers/arxiv_2509_04493.lean](Papers/arxiv_2509_04493/) — root export module re-exporting all five submodules.
- [Compositions.lean](Papers/arxiv_2509_04493/Compositions.lean) — restricted composition predicates (`IsOneTwoComposition`, `IsOddComposition`, `IsAtLeastTwoComposition`), subtypes (`OneTwoComp`, `OddComp`, `AtLeastTwoComp`), counts (`c12`, `codd`, `chat1`, `compCount`), MacMahon's `c(n) = 2^{n-1}`, concrete `C(5)`, and block-level composition constructors.
- [Conjugation.lean](Papers/arxiv_2509_04493/Conjugation.lean) — MacMahon cut/join sequences (`CutJoin`, `cutJoinSeq`, `cutJoinEquiv`, `cutJoinFunEquiv`), combinatorial proof `compCount_eq_two_pow_via_cutJoin`, MacMahon conjugation `conjugate c = cᶜ`, boundary duality between `C_{\hat{1}}(n)` and `C_{12}(n)` with endpoints `1`, and concrete checks for Figures `\ref{311}` and `\ref{conj}`.
- [Enumeration.lean](Papers/arxiv_2509_04493/Enumeration.lean) — bijective recurrence proofs and closed-form Fibonacci enumerations for Propositions `\ref{C12}`, `\ref{Codd}`, and `\ref{Chat1}`, plus concrete `n = 5, 6, 7` checks for `C(5)` and Figures `\ref{qm}`, `\ref{C12ex}`, `\ref{Coddex}`, and `\ref{Chat1ex}`.
- [Identities.lean](Papers/arxiv_2509_04493/Identities.lean) — combinatorial bijective proofs of all four Section 4 Fibonacci identities (`\ref{fodd}`, `\ref{feven}`, `\ref{fthrover}`, `\ref{PasFib}`).
- [Bijection.lean](Papers/arxiv_2509_04493/Bijection.lean) — Theorem `\ref{newthm}` (`C_{12}(n) ≃ C_{\hat{1}}(n) ⊕ C_o(n)` for `n ≥ 2`), numerical realization `F_{n+1} = F_{n-1} + F_n`, non-disjointness of `C_{\hat{1}}(n)` and `C_o(n)`, and Figure `\ref{newthmex}` (`n = 5`).
- `## Formalization Notes` — formalization notes log (`None.`).

## Source Correspondence

| Source Reference (`CFCx2.tex`) | Lean Declarations (`Papers.arxiv_2509_04493`) | Description |
|:--- |:--- |:--- |
| Section 1 (`CFCx2.tex:79–88`) | `compCount`, `compCount_eq_two_pow`, `compCount_zero`, `compCount_succ`, `compCount_five_eq_sixteen`, `composition_five_blocks` | Unrestricted count `c(n) = 2^{n-1}` (`c(0) = 1`) and explicit enumeration of `C(5)` |
| Section 1 & Fig `\ref{311}` (`CFCx2.tex:88–104`) | `CutJoin`, `cutJoinSeq`, `cutJoinEquiv`, `cutJoinFunEquiv`, `compCount_eq_two_pow_via_cutJoin`, `cutJoinSeq_three_one_one`, `cutJoinSeq_two_two_one`, `cutJoinSeq_five` | MacMahon cut/join sequence bijection and examples `(3,1,1)`, `(2,2,1)`, `(5)` |
| Section 2 & Fig `\ref{qm}` (`CFCx2.tex:117–139`) | `OneTwoComp`, `oneTwoComps`, `c12`, `oneTwoComps_five_blocks`, `c12_five_eq_eight` | `{1, 2}`-compositions `C_{12}(n)` and concrete 8-element `C_{12}(5)` |
| Proposition `\ref{C12}` & Fig `\ref{C12ex}` (`CFCx2.tex:141–176`) | `oneTwoRecurrenceEquiv`, `c12_recurrence`, `c12_eq_fib_succ`, `card_oneTwoComps_of_one_le`, `oneTwoRecurrenceEquiv_five_examples` | `c_{12}(n) = F_{n+1}` (`n ≥ 1`) via `C_{12}(n-1) ⊕ C_{12}(n-2) ≃ C_{12}(n)` (`n ≥ 3`) |
| Proposition `\ref{Codd}` & Fig `\ref{Coddex}` (`CFCx2.tex:187–243`) | `OddComp`, `oddComps`, `codd`, `oddRecurrenceEquiv`, `codd_recurrence`, `card_oddComps`, `oddComps_five_blocks`, `codd_five_eq_five`, `oddRecurrenceEquiv_six_examples` | `c_o(n) = F_n` (`n ≥ 1`) via `C_o(n-1) ⊕ C_o(n-2) ≃ C_o(n)` (`n ≥ 3`) |
| Proposition `\ref{Chat1}` & Fig `\ref{Chat1ex}` (`CFCx2.tex:215–229, 247–269`) | `AtLeastTwoComp`, `atLeastTwoComps`, `chat1`, `atLeastTwoRecurrenceEquiv`, `chat1_recurrence`, `card_atLeastTwoComps`, `atLeastTwoComps_five_blocks`, `chat1_five_eq_three`, `atLeastTwoRecurrenceEquiv_seven_examples` | `c_{\hat{1}}(n) = F_{n-1}` (`n ≥ 2`) via `C_{\hat{1}}(n-1) ⊕ C_{\hat{1}}(n-2) ≃ C_{\hat{1}}(n)` (`n ≥ 4`) |
| Equation `\eqref{fodd}` (`CFCx2.tex:276–279`) | `oddTwoMulEquiv`, `sum_fib_two_mul_add_one` | `F_1 + F_3 + ⋯ + F_{2n-1} = F_{2n}` via `C_o(2n)` |
| Equation `\eqref{feven}` (`CFCx2.tex:282–285`) | `oddTwoMulAddOneEquiv`, `one_add_sum_fib_two_mul_add_two`, `sum_fib_two_mul_add_two` | `F_2 + F_4 + ⋯ + F_{2n} = F_{2n+1} - 1` via `C_o(2n + 1)` |
| Equation `\eqref{fthrover}` (`CFCx2.tex:286–289`) | `atLeastTwoThreeMulAddOneEquiv`, `two_mul_sum_fib_three_mul_add_one`, `sum_fib_three_mul_add_one_eq_half` | `F_1 + F_4 + ⋯ + F_{3n-2} = (1 / 2) F_{3n}` via `C_{\hat{1}}(3n + 1)` |
| Equation `\eqref{PasFib}` (`CFCx2.tex:291–294`) | `atLeastTwoLengthEquiv`, `card_atLeastTwoComp_filter_length_eq_choose`, `atLeastTwoLengthSigmaEquiv`, `atLeastTwoHalfLengthSigmaEquiv`, `sum_choose_eq_fib`, `sum_choose_half_eq_fib` | `∑_k \binom{n - 1 - k}{k} = F_n` via `C_{\hat{1}}(n + 1)` |
| Section 4 & Fig `\ref{conj}` (`CFCx2.tex:298–308, 344`) | `conjugate`, `cutJoinSeq_conjugate`, `isOneTwoComposition_conjugate_of_isAtLeastTwo`, `isAtLeastTwoComposition_conjugate_of_isOneTwo`, `conjugate_three_one_one`, `conjugate_two_three` | MacMahon conjugation `cᶜ` and boundary duality between `C_{\hat{1}}(n)` and `C_{12}(n)` |
| Theorem `\ref{newthm}` & Fig `\ref{newthmex}` (`CFCx2.tex:312–357`) | `atLeastTwoToOneTwo`, `oddToOneTwo`, `atLeastTwoSumOddEquiv`, `oneTwoEquivAtLeastTwoSumOdd`, `c12_eq_chat1_add_codd`, `fib_succ_eq_fib_pred_add_fib_via_bijection`, `single_mem_atLeastTwo_inter_odd`, `five_mem_atLeastTwo_inter_odd`, `conjugate_five_examples`, `atLeastTwoToOneTwo_five_examples`, `oddToOneTwo_five_examples` | Bijection `C_{12}(n) ≃ C_{\hat{1}}(n) ⊕ C_o(n)` (`n ≥ 2`), non-disjointness of `C_{\hat{1}}(n)` and `C_o(n)`, and `n = 5` checks |

## Verification

To build and verify the formalized package:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2509_04493'
```
