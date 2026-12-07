# On the number of MUSs crossing a position (`arXiv:2508.16092`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of *On the number of MUSs crossing a position* by Hiroto Fujimaru, Takuya Mieno, and Shunsuke Inenaga (`arXiv:2508.16092`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the number of MUSs crossing a position*
- **Author(s)**: Hiroto Fujimaru, Takuya Mieno, Shunsuke Inenaga
- **Copyright**: Copyright © 2025 Hiroto Fujimaru, Takuya Mieno, Shunsuke Inenaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.16092 (`arXiv:2508.16092v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

A substring `w` of a string `T` is a *minimal unique substring* (MUS) if `w` occurs exactly once in `T` and every proper substring of `w` occurs at least twice in `T` (equivalently, both `w.dropLast` and `w.tail` occur at least twice). Writing `MUS(T, i)` for the set of MUSs whose unique occurrence contains position `i`, Fujimaru, Mieno, and Inenaga prove that `|MUS(T, i)| = O(√n)` for every string `T` of length `n` and every position `i`, and that this bound is tight (`Θ(√n)`) over any alphabet with at least two characters.

Strings over an arbitrary universe-polymorphic alphabet `α : Type u` are represented as `List α` with 0-based indexing: the half-open slice `slice T l r = (T.drop l).take (r - l)` corresponds to the paper's 1-based closed interval `T[l+1..r]`, and 0-based position `p` corresponds to 1-based position `p + 1` (for example, `lowerBoundPos m = 2 * m + 3` corresponds to `p = 2m + 4` in Section 3.2). The Fine–Wilf periodicity lemma (`List.HasPeriod.gcd`) is imported directly from `Mathlib.Data.List.PeriodicityLemma`.

## Modules

- `Papers/arxiv_2508_16092.lean` — Root entry point re-exporting all modules below.
- `Papers/arxiv_2508_16092/Defs.lean` — Slices, occurrence sets `occPositions`, occurrence counts `occ` (with `occ T [] = T.length + 1`), `IsUnique`, `IsRepeat`, `IsMUS`, `musSet`, `musCrossing`, `maxMusCrossing`, non-nesting, `|MUS(T)| ≤ |T|`, and Fact 1 (`fact_three_overlap`).
- `Papers/arxiv_2508_16092/KeyLemma.lean` — Lemma 1 (`lem_u_not_overlapped`), the four-case non-overlap lemma for three ordered MUSs crossing a position.
- `Papers/arxiv_2508_16092/UpperBound.lean` — Marked positions, pairwise distinctness (`markedPos_injective`), Lemma 2 (`lem_ik_interval`), the explicit quadratic bound `|MUS(T, pos)|² ≤ 15 * |T|`, `|MUS(T, pos)| ≤ 4 * √|T|`, and `maxMusCrossing α n = O(√n)`.
- `Papers/arxiv_2508_16092/LowerBound.lean` — The binary family `T_m = a b^{2m} a b^{2m+2} S_{m,1} ⋯ S_{m,m-1}` of length `2m² + 4m + 2`, Lemma 3 (`lem_lowerbound`), the padded extension to all lengths `n ≥ 72` (`maxMusCrossing_isOmega`), Theorem 1 (`theo_upper_bound_crossing_mus` / `maxMusCrossing_isTheta`), and the Figure 8 (`m = 5`) instance (`fig8_m5_crossing_mus`).

## Formalized Results

All declarations live in `namespace Papers.arxiv_2508_16092`.

| Source item (`main.tex`) | Lean declaration(s) | Statement summary |
| :--- | :--- | :--- |
| Fact 1 (`fact:threeoverlap`, L170–174) | `fact_three_overlap` | Three overlapping occurrences of `S` at `i < j < k < i + S.length` induce positive period `gcd (j - i) (k - j)` on `slice T i (k + S.length)` and `S`, and `T[j - 1] = T[k - 1]`. |
| Non-nesting (Section 2, L184–186) | `mus_no_nesting`, `mus_start_lt_iff_end_lt` | Distinct MUS occurrences do not nest; start and end positions are strictly co-monotone. |
| Lemma 1 (`lem:u_NOT_overlapped`, L222–232) | `lem_u_not_overlapped` | For three ordered MUSs crossing `pos` and non-original occurrences of `s₁, s₂, s₃`, at least two of the induced occurrences `U₁, U₂, U₃` of `u` do not overlap. |
| Lemma 2 (`lem:ik_interval`, L374–377) | `markedPos_injective`, `lem_ik_interval` | Marked positions are pairwise distinct, and for their sorting permutation `f`, `i_{f(x+2)} - i_{f(x)} > h - (ω + 1)` with `ω = max {f(x), f(x+1), f(x+2)}` (0-based). |
| Lemma 3 (`lem:lowerbound`, L410–414) | `length_lowerBoundString`, `card_musCrossing_lowerBoundString_ge`, `lowerBoundString_isOmega`, `lem_lowerbound` | Over any `[Nontrivial α]`, `|T_m| = 2m² + 4m + 2`, `|MUS(T_m, 2m + 3)| ≥ m - 2`, and `|MUS(T_m, 2m + 3)| = Ω(√|T_m|)`. |
| Theorem 1 (`theo:upper_bound_crossing_MUS`, L190–194) | `card_musCrossing_sq_le`, `card_musCrossing_le_four_sqrt`, `maxMusCrossing_isBigO`, `maxMusCrossing_isOmega`, `maxMusCrossing_isTheta`, `theo_upper_bound_crossing_mus` | `|MUS(T, i)| ≤ 4√|T|` and `maxMusCrossing α n = O(√n)` for all alphabets `α`; over any `[Nontrivial α]`, `maxMusCrossing α n = Θ(√n)`. |
| Figure 8 (`fig:lowerex`, L439–445) | `fig8_m5_crossing_mus` | Concrete binary instance `m = 5` with `|T_5| = 72`, `p = 13` (1-based `14`), and `b²ab⁹, b³ab⁸, b⁴ab⁷ ∈ MUS(T_5, 13)`. |
