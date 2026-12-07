# `arxiv-2501.13645` — Cornerless, Peakless, Valleyless Motzkin Paths (Regular and Skew) and Applications to Bargraphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helmut Prodinger, *Cornerless, peakless, valleyless Motzkin paths (regular and skew) and applications to bar graphs* (`arXiv:2501.13645v1`).

## Source & Attribution

- **Title**: *Cornerless, peakless, valleyless Motzkin paths (regular and skew) and applications to bargraphs*
- **Author(s)**: Helmut Prodinger
- **Copyright**: Copyright © 2025 Helmut Prodinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.13645 (`arXiv:2501.13645v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, bijections, automata, functional equations, kernel-method factorizations, closed-form generating series, symbolic bivariate/univariate/open-end expansions, and OEIS specializations from Sections 1–3 of `arXiv:2501.13645v1` (`main.tex`), built on canonical lattice-path and formal power-series carriers (`Combinatorics.MotzkinStep`, `Combinatorics.MotzkinPath`, `Nat.motzkin`, `PowerSeries.motzkinSeries`, `PowerSeries.posSqrt`, and Mathlib `PowerSeries`).

Four repairable typographical discrepancies in `arXiv:2501.13645v1` are documented in [Formalization Notes](#formalization-notes), together with formal counterexamples refuting the literal printed formulas and full proofs of the repaired statements and all downstream results.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2501_13645.Defs` | Peak (`UD`) and valley (`DU`) counts on `Combinatorics.MotzkinPath`, peakless/valleyless/cornerless predicates, `IsElevatedMotzkin`, `Bargraph`, right-append lemmas, and 3-layer regular automaton generating series (`regFSeries`, `regGSeries`, `regHSeries`, `regFGen`, `regGGen`, `regHGen`, `regW`, `regR2`, `regZR1`, `regKernelDenom`). |
| `Papers.arxiv_2501_13645.Bargraphs` | Height lifting/lowering, `elevatedMotzkinEquiv`, reversal and elevation invariance of `UD`/`DU` counts, the Deutsch–Elizalde bijection `cornerlessEquivBargraph`, non-intersecting planar embedding `Bargraph.coord_injective`, semi-perimeter identity `cornerlessEquivBargraph_semiperimeter`, and length-4 enumeration (`card_cornerless_four`, `card_bargraph_four`). |
| `Papers.arxiv_2501_13645.KernelMethod` | Formal power-series cancellation lemmas (`mul_left_cancel_X`, `mul_left_cancel_X_pow`, `mul_left_cancel_X_sub_C`), evaluation ring homomorphism `evalZeroHom`, and bad-factor cancellation `cancel_bad_factor`. |
| `Papers.arxiv_2501_13645.RegularAutomaton` | Combinatorial equivalence `regLayerWeight_eq_sum` / `regTotalWeight_eq_sum`, counting specializations (including `regExcursionSeries_one_one` = `motzkinSeries`), univariate layer recursions, bivariate functional equations (`regFGen_eq`, `regGGen_eq`, `X_mul_regHGen_eq`), and Cramer elimination (`regKernelDenom_mul_regFGen/GGen/HGen`). |
| `Papers.arxiv_2501_13645.RegularKernel` | Regular kernel discriminant and root factorization (`regKernelDenom_eq_mul`), reduced equations after cancelling `u - r_2` (`regReducedDenom_mul_regFGen/GGen/HGen`), closed forms for `G(0)`, `H(0)`, and `G(0) + H(0)` (`regG0_closed`, `regH0_closed`, `regExcursionSeries_closed`), and full bivariate closed forms in terms of `R = r_2` (`regClosedDenom_mul_regFGen/GGen/HGen`). |
| `Papers.arxiv_2501_13645.RegularSpecializations` | Bivariate and open-end weights (`regBivWeight`, `regOpenWeight`), bargraph link `card_bargraph_eq_regTotalWeight_zero_zero`, closed-form specializations for `(σ, τ) ∈ {0, 1}^2` (including `regExcursionSeries_one_zero_eq_one_add_X_mul_zero_one`), symbolic series expansions up to `z^7`, and OEIS sequences A004148, A004149, A001006, A091964, A308435, and A005773. |
| `Papers.arxiv_2501_13645.SkewDefs` | Skew Motzkin steps (`U, H, D, L`), `SkewMotzkinPath`, admissibility (`IsSkewAdmissible`, forbidding `UL` and `LU`), `skewCountUD`/`skewCountDU`, and 4-layer skew automaton generating series. |
| `Papers.arxiv_2501_13645.SkewAutomaton` | Step decompositions (`equivSuccLeft`, `equivSuccRight`), `Fintype` instance, 4-layer combinatorial equivalence (`skewLayerWeight_eq_sum`, `skewTotalWeight_eq_sum`), counting specializations, univariate recursions, bivariate functional equations, and Cramer elimination (`skewKernelDenom_mul_skewFGen/GGen/HGen/KGen`). |
| `Papers.arxiv_2501_13645.SkewKernel` | Skew discriminant and kernel factorization (`skewKernelDenom_eq_mul`), bad-root cancellation (`skewReducedDenom_mul_skewFGen/GGen/HGen/KGen`), total skew generating function `F(u) + G(u) + H(u) + K(u) = 𝒜 / ℬ` (`skewTotalDenom_mul_sum_eq_skewTotalNum`), excursion expansions up to `z^8`, open-path expansions up to `z^7`, and OEIS A082582 (`skewExcursion_oeis_A082582`). |
| `Papers.arxiv_2501_13645.Errata` | Formal counterexamples refuting the four repairable discrepancies in `arXiv:2501.13645v1` (`regGGen_literal_ne`, `regTotalWeight_prose_swap_ne`, `regTotalWeight_zero_one_ne_card_peakless`, `skewTotalWeight_prose_swap_ne`, `skewTotalWeight_zero_one_ne_card_peakless`, `regTotalWeight_one_zero_two_zero_ne_printed`, `regBiv_one_zero_two_ne_printed`, `skewReducedNumH_literal_ne_general`). |

## Formalization Notes

This note records four repairable typographical discrepancies identified in the compiled LaTeX source `main.tex` of Helmut Prodinger, *Cornerless, peakless, valleyless Motzkin paths (regular and skew) and applications to bar graphs* (`arXiv:2501.13645v1`). In each case, the literal printed expression is refuted formally under standard Lean axioms, the intended statement is proved, and all downstream results in the paper go through unchanged.

### 1. Missing factor `z` in the bivariate equation for `G(u)` (`main.tex:872`)

- **Printed statement (`arXiv:2501.13645v1`, `main.tex:872`)**:
  `G(u) = 1 + z F(u) + z G(u) + H(u)`.
- **Discrepancy**: Summing the layer recursion `g_i = [i = 0] + z f_i + z g_i + z h_i` (`main.tex:862`) over `i ≥ 0` yields a factor `z` on `H(u)` as well; omitting `z` fails already at `(σ, τ) = (1, 1)` in coefficient `[u^0 z^2]`. The subsequent Cramer-elimination formulas (`main.tex:878–926`) solve the true equation with `z H(u)`.
- **Formal counterexample**: `Papers.arxiv_2501_13645.regGGen_literal_ne` (`Errata.lean`).
- **Repaired theorem**: `Papers.arxiv_2501_13645.regGGen_eq` (`RegularAutomaton.lean`), proving `G(u) = 1 + z F(u) + z G(u) + z H(u)`.

### 2. Swapped prose roles of `σ` and `τ` (`main.tex:522–524, 590, 970, 978, 996, 1002, 1016, 1020, 1084`)

- **Printed prose (`arXiv:2501.13645v1`, `main.tex:522–524, 590, 1084` and labels at `970, 978, 996, 1002, 1016, 1020`)**:
  The prose states that `σ` counts occurrences of `UD` (peaks) and `τ` counts occurrences of `DU` (valleys), and correspondingly labels `(σ = 0, τ = 1)` as peakless and `(σ = 1, τ = 0)` as valleyless. (Separately, `main.tex:395` repeats `UD` in the prose definition of valleyless, immediately clarified in `main.tex:92` and `main.tex:396`.)
- **Discrepancy**: In both the regular automaton recursions (`main.tex:860–864`) and the skew automaton recursions (`main.tex:1182–1187`), the transition from layer `H` (last step `D`) to layer `F` (step `U`, forming a valley `DU`) carries weight `σ z`, whereas the transition from layer `F` (last step `U`) to layer `H` (step `D`, forming a peak `UD`) carries weight `τ z`. All derived closed forms and series expansions in Sections 2 and 3 follow this automaton convention: each path `ω` carries weight `σ ^ (#DU(ω)) * τ ^ (#UD(ω))`, so `(σ = 0, τ = 1)` enumerates valleyless paths and `(σ = 1, τ = 0)` enumerates peakless paths.
- **Formal counterexamples**: `Papers.arxiv_2501_13645.regTotalWeight_prose_swap_ne`, `Papers.arxiv_2501_13645.regTotalWeight_zero_one_ne_card_peakless`, `Papers.arxiv_2501_13645.skewTotalWeight_prose_swap_ne`, and `Papers.arxiv_2501_13645.skewTotalWeight_zero_one_ne_card_peakless` (`Errata.lean`), each witnessed at length `2`, height `0` (`2 ≠ 1`).
- **Repaired theorems**: `Papers.arxiv_2501_13645.regTotalWeight_eq_sum`, `regTotalWeight_one_zero` (peakless), `regTotalWeight_zero_one` (valleyless) (`RegularAutomaton.lean`), and `Papers.arxiv_2501_13645.skewTotalWeight_eq_sum`, `skewTotalWeight_one_zero` (peakless), `skewTotalWeight_zero_one` (valleyless) (`SkewAutomaton.lean`).

### 3. Duplicated bivariate expansion for `σ = 1, τ = 0` (`main.tex:978–984`)

- **Printed statement (`arXiv:2501.13645v1`, `main.tex:978–984`)**:
  Under `σ = 1, τ = 0`, the paper prints the exact same bivariate expansion as for `σ = 0, τ = 1` (`main.tex:972–976`), beginning `1 + (1 + u) z + (2 u + u^2 + 2) z^2 + ...`.
- **Discrepancy**: At `σ = 1, τ = 0`, the `[z^2]` coefficient is `1 + 2 u + u^2` (whose `u = 0` constant term is `1`, matching the paper's own `u = 0` series at `main.tex:1005` and `u = 1` series at `main.tex:1022`), not `2 + 2 u + u^2`.
- **Formal counterexamples**: `Papers.arxiv_2501_13645.regTotalWeight_one_zero_two_zero_ne_printed` and `Papers.arxiv_2501_13645.regBiv_one_zero_two_ne_printed` (`Errata.lean`).
- **Repaired theorems**: `Papers.arxiv_2501_13645.regBivWeight_one_zero_0` through `regBivWeight_one_zero_6` (`RegularSpecializations.lean`), giving the exact coefficients up to `z^6`:
  `1 + (1 + u) z + (1 + 2 u + u^2) z^2 + (2 + 3 u + 3 u^2 + u^3) z^3 + (4 + 6 u + 6 u^2 + 4 u^3 + u^4) z^4 + (8 + 13 u + 13 u^2 + 10 u^3 + 5 u^4 + u^5) z^5 + (17 + 28 u + 30 u^2 + 24 u^3 + 15 u^4 + 6 u^5 + u^6) z^6`.

### 4. Missing leading minus sign in reduced skew `H(u)` (`main.tex:1253`)

- **Printed statement (`arXiv:2501.13645v1`, `main.tex:1253`)**:
  `H(u) = z^2 (-1 + τ + G(0) + H(0) + K(0)) / (z (u - r_1))`.
- **Discrepancy**: Dividing `u - r_2` out of `ℋ` (`main.tex:1213–1214`) produces a leading minus sign: `-z^2 (-1 + τ + G(0) + H(0) + K(0))`. The subsequent total generating function `𝒜 / ℬ` (`main.tex:1259–1274`) uses the corrected signed formula.
- **Formal counterexamples**: `Papers.arxiv_2501_13645.skewReducedNumH_literal_ne` (`SkewKernel.lean`, concrete `(σ, τ) = (1, 1)` over `ℚ`) and `Papers.arxiv_2501_13645.skewReducedNumH_literal_ne_general` (`Errata.lean`, arbitrary `σ, τ` over any nontrivial commutative ring with `Invertible (2 : R)`).
- **Repaired theorem**: `Papers.arxiv_2501_13645.skewReducedDenom_mul_skewHGen` (`SkewKernel.lean`).
