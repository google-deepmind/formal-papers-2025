# On the Number of Words of Length $N$ over a Three-Letter Alphabet

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pablo Serra, *On the Number of Words of Length $N$ over a Three-Letter
Alphabet* (`arXiv:2512.22362v3`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *On the Number of Words of Length $N$ over a Three-Letter Alphabet*
- **Author(s)**: Pablo Serra
- **Copyright**: Copyright © 2026 Pablo Serra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.22362 (`arXiv:2512.22362v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2512.22362v3`
(Sections 1–4 of `SERRA-three_letters_alphabet.tex`) are formalized under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero unproven conjecture
hypotheses, and zero custom or megatheorem axioms.

Following the paper's indexing conventions:
- For `N = 3 * n`, the closed-form formulas `\label{ecAt}`–`\label{ecDt}` and decoupled
  recurrences hold for
  `n ≥ 1` (since `C_{000}(0) = 1` while `C_{111}(0) = C_{222}(0) = C_{210}(0) = 0`), while the
  coupled recurrences (`\label{erpa}`–`\label{erpd}`) hold for all `n ≥ 0`.
- For `N = 3 * n + 1` and `N = 3 * n + 2`, the one-letter extension identities
  (`\label{ss100}`–`\label{ss221}`) and closed-form formulas (`\label{ec100}`–`\label{ec221}`) hold
  for every `n : ℕ` (including `n = 0`), and all 10 rational generating functions in the Section 1
  Corollary match the exact sequences `C_{\alpha\beta\gamma}(n)` starting from `n = 0`.
- In the trinomial sum definitions (`countA`–`countD` and `count100`–`count221`), the summation
  index `(k₁, k₂, k₃)` ranges over `Finset.finAntidiagonal 3 (n - s)` where `3 * s = α + β + γ - (N % 3)`,
  ensuring `(3 * k₁ + α) + (3 * k₂ + β) + (3 * k₃ + γ) = N` in `Nat.trinomial` and matching the
  word-class cardinalities `card_isCase*_eq_count*` for every `n : ℕ`.

## Mathematical Summary

Given a three-letter alphabet (`Fin 3`), every word `w : Fin N → Fin 3` of length `N` has letter
multiplicities `(n₁, n₂, n₃)` summing to `N`. All declarations live in
`namespace Papers.arxiv_2512_22362`:

1. **`N = 3 * n` (`3 ∣ N`)**:
   - **Case A** (`IsCaseA`, $C_{000}$, OEIS A391468): $n_1 \equiv n_2 \equiv n_3 \equiv 0 \pmod 3$,
     counted by `countA n`.
   - **Case B** (`IsCaseB`, $C_{111}$, OEIS A391469): $n_1 \equiv n_2 \equiv n_3 \equiv 1 \pmod 3$,
     counted by `countB n`.
   - **Case C** (`IsCaseC`, $C_{222}$, OEIS A391470): $n_1 \equiv n_2 \equiv n_3 \equiv 2 \pmod 3$,
     counted by `countC n`.
   - **Case D** (`IsCaseD`, $C_{210}$): $(n_1 \bmod 3, n_2 \bmod 3, n_3 \bmod 3)$ is a permutation
     of $(2, 1, 0)$, counted by `countD n`.
2. **`N = 3 * n + 1` ($N \equiv 1 \pmod 3$)**:
   - **Case (1, 0, 0)** (`IsCase100`, $C_{100}$), **Case (2, 1, 1)** (`IsCase211`, $C_{211}$), and
     **Case (2, 2, 0)** (`IsCase220`, $C_{220}$), counted by `count100 n`, `count211 n`, `count220 n`.
3. **`N = 3 * n + 2` ($N \equiv 2 \pmod 3$)**:
   - **Case (2, 0, 0)** (`IsCase200`, $C_{200}$), **Case (1, 1, 0)** (`IsCase110`, $C_{110}$), and
     **Case (2, 2, 1)** (`IsCase221`, $C_{221}$), counted by `count200 n`, `count110 n`, `count221 n`.

Iterating the trinomial Pascal identity three times gives a coupled first-order system for
`(C_{000}, C_{111}, C_{222}, C_{210})`, which decouples into `C_{210}(n+1) = 27 C_{210}(n)` and
the shared third-order recurrence `u(n+3) = 27(u(n+2) - u(n+1) + 27 u(n))` with characteristic roots
`27`, `3√3 i`, and `-3√3 i`. Both direct strong induction and characteristic-root Binet expansions
establish the closed forms for `3 ∣ N`, one-letter extension bijections deduce all six closed forms
for `N ≡ 1, 2 (mod 3)`, and formal power series / convergent series on `|x| < 1 / 27` establish all
ten generating functions of the Section 1 Corollary.

## Section-to-Module Mapping

| Paper Section (`arXiv:2512.22362v3`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Top-level paper module | `Papers/arxiv_2512_22362.lean` | Re-exports all eleven paper submodules |
| Section 1 (`\label{ecgntc}`, lines 99–133) | `Papers/arxiv_2512_22362/MultinomialProfiles.lean` | `letterCount`, `card_words_with_letterCount_of_sum_eq`, `card_words_eq_sum_multinomial`, `IsProfileA`–`IsProfileD`, `IsCaseA`–`IsCaseD`, `word_mod_three_partition`, `isCase_pairwise_disjoint` |
| Section 1 (`3 ∣ N` counts, lines 125–205) | `Papers/arxiv_2512_22362/WordCounts.lean` | `countA`–`countD`, `card_isCaseA_eq_countA`–`card_isCaseD_eq_countD`, `countA_add_countB_add_countC_add_countD`, `countA_zero`–`countD_two` |
| Section 1, 3, 4 (`N ≡ 1, 2 (mod 3)` counts & extensions, lines 134–205, 594–705) | `Papers/arxiv_2512_22362/ModOneTwoCounts.lean` | `IsProfile100`–`IsProfile221`, `IsCase100`–`IsCase221`, `word_mod_one_partition`, `word_mod_two_partition`, `count100`–`count221`, `card_isCase100_eq_count100`–`card_isCase221_eq_count221`, `count100_add_count211_add_count220`, `count200_add_count110_add_count221`, `count100_eq_three_mul_countA_add_countD`–`count221_eq_two_mul_count211_add_count220` |
| Section 2.1 (`\label{erct}`, lines 238–275) | `Papers/arxiv_2512_22362/TrinomialIdentities.lean` | `intTrinomial`, `intTrinomial_succ`, `intTrinomial_add_three`, `sum_finAntidiagonal_intTrinomial_add_three` |
| Section 2.1 (`\label{erpa}`–`\label{erpd}`, lines 276–295) | `Papers/arxiv_2512_22362/CoupledRecurrences.lean` | `countA_succ`–`countD_succ` |
| Section 2.2–2.3 (lines 380–385, 538–546) | `Papers/arxiv_2512_22362/WordExtensions.lean` | `appendThree`, `one_absent_iff_isProfileD`, `threeLetter_block_trichotomy`, `threeLetter_extension_same`, `threeLetter_extension_allDiff`, `threeLetter_extension_oneAbsent`, `threeLetter_extension_D_reachable` |
| Section 2.2–2.3 (`\label{erpbd}`–`\label{err222}`, lines 299–378, 548–592) | `Papers/arxiv_2512_22362/DecoupledRecurrences.lean` | `countD_eq_elim_countB_countA`–`elim_countA_countB_two`, `countD_recurrence`, `countA_recurrence`–`countC_recurrence`, `abcRecurrence`, `rootX₁`–`rootX₃`, `binetSeq`, `existsUnique_binetCoeff_abc`, `countA_binet`–`countD_binet` |
| Section 1 Theorem (`\label{ecAt}`–`\label{ecDt}`) & Section 2.3 (lines 387–536) | `Papers/arxiv_2512_22362/ClosedForms.lean` | `countA_closedForm`–`countD_closedForm`, `countA_add_countB_add_countC_add_countD_closedForm`, `countA_four_eq_closedForm`–`countD_two_eq_closedForm`, `countA_closedForm_by_induction`–`countD_closedForm_by_induction` |
| Section 1 Theorem (`\label{ec1}`, `\label{ec100}`–`\label{ec221}`) & Sections 3–4 (lines 158–195, 594–705) | `Papers/arxiv_2512_22362/ModOneTwoClosedForms.lean` | `count100_closedForm`–`count221_closedForm`, `count100_add_count211_add_count220_closedForm`, `count200_add_count110_add_count221_closedForm` |
| Section 1 Corollary (`3 ∣ N`, lines 209–222) | `Papers/arxiv_2512_22362/GeneratingFunctions.lean` | `powerSeries_countA_eq`–`powerSeries_countD_eq`, `powerSeries_countA_partialFraction`–`powerSeries_countC_partialFraction`, `hasSum_countA_generating`–`hasSum_countD_generating`, `tsum_countA_generating`–`tsum_countD_generating`, `tsum_countA_generating_partialFraction`–`tsum_countC_generating_partialFraction` |
| Section 1 Corollary (`N ≡ 1, 2 (mod 3)`, lines 223–228) | `Papers/arxiv_2512_22362/ModOneTwoGeneratingFunctions.lean` | `powerSeries_count100_mul_denom`–`powerSeries_count221_mul_denom`, `powerSeries_count100_eq`–`powerSeries_count221_eq`, `hasSum_count100_generating`–`hasSum_count221_generating`, `tsum_count100_generating`–`tsum_count221_generating` |
