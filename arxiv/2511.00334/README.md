# Multiple breaks of log-concavity in the independence polynomials of trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2511.00334` by César Bautista-Ramos, proving that for every positive
integer $m$ and every sufficiently large integer $t$, the independence polynomial of the tree
$TG_{m,t}$ breaks log-concavity at $m$ distinct indices (answering a question of D. Galvin).

## Formalization Notes

### 1. Boundary Case `m = 0` in Lemma 1

- **Location**: `TreeMultipleBLCarXiv.tex` (`arXiv:2511.00334`), Lemma 1 (lines 169–175).
- **Statement in source**: "Let $m$ and $t$ be two nonnegative integers. Then, $I(S_{2,t}) = I(P_2)^t + x I(P_1)^t$, $I(T_{m,t}) = I(S_{2,t})^m + x I(P_2)^{mt}$ and $\alpha(S_{2,t}) = t + 1$, $\alpha(T_{m,t}) = m(t + 1)$."
- **Note**: At $m = 0$ (which is included by the hypothesis that $m$ and $t$ are nonnegative integers, matching Definition 1), the tree $T_{0,t}$ consists of a single root vertex $v$ with $0$ children (isomorphic to $P_1$). Its independence polynomial is $I(T_{0,t}) = 1 + x$, so its independence number is $\alpha(T_{0,t}) = 1$, whereas $m(t + 1) = 0 \cdot (t + 1) = 0 \ne 1$.
- **Formal counterexample**: `Papers.arxiv_2511_00334.indepNum_tTree_zero` and `Papers.arxiv_2511_00334.indepNum_tTree_zero_ne` in `Papers/arxiv_2511_00334/Trees.lean` prove `(tTree 0 t).indepNum = 1` and `(tTree 0 t).indepNum ≠ 0 * (t + 1)` for every `t : ℕ` (with `isTree_tTree 0 t` establishing that `tTree 0 t` satisfies all standing tree hypotheses).
- **Formalization**: Requiring `1 ≤ m` restores the stated formula: `Papers.arxiv_2511_00334.indepNum_tTree` proves `(tTree m t).indepNum = m * (t + 1)` for all `1 ≤ m` and `t : ℕ`. Because subsequent sections invoke $\alpha(T_{m,t})$ only at $m = 3$, all later equations, lemmas, and the main theorem hold without modification.

## Source & Attribution

- **Title**: *Multiple breaks of log-concavity in the independence polynomials of trees*
- **Author(s)**: César Bautista-Ramos
- **Copyright**: Copyright © 2025 César Bautista-Ramos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00334 (`arXiv:2511.00334v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, the main theorem, and the three
concrete computational examples ($TG_{2,5}$, $TG_{4,6}$, and $TG_{5,6}$) from
`TreeMultipleBLCarXiv.tex` (`arXiv:2511.00334`) are formalized and proved with zero `sorry`s.
One boundary-case discrepancy in Lemma 1 at $m = 0$ is documented with a
formal counterexample and adjusted formulation (`1 ≤ m`) in `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2511_00334` across five modules under
`Papers/arxiv_2511_00334/`:

| Module | Paper correspondence | Key declarations |
|:--- |:--- |:--- |
| `Trees.lean` | Definition 1, Figure 1, Eqs. (1)–(6), Lemma 1, Definitions 2–3 | `starlikeTree`, `tTree`, `tgTree`, `isTree_tgTree`, `independencePolynomial_starlikeTree`, `independencePolynomial_tTree`, `indepNum_starlikeTree`, `indepNum_tTree`, `indepNum_tTree_zero_ne`, `independencePolynomial_tgTree`, `indepNum_tgTree`, `reverse_add_of_natDegree_eq`, `reflectedCoeff`, `reverse_independencePolynomial_starlikeTree`, `reverse_independencePolynomial_tTree_three`, `reverse_independencePolynomial_tgTree` |
| `AsymptoticSeries.lean` | Definition 4, Proposition 1 | `IsEventuallyNonnegSeries`, `SeriesThetaMod`, `SeriesThetaMod.add`, `SeriesThetaMod.mul`, `seriesThetaMod_add_and_mul`, `isTheta_choose_pow`, `isLittleO_pow_two_pow` |
| `AsymptoticEstimates.lean` | Lemma 2 (i)–(viii), Lemma 3 | `lemma_comp_i` – `lemma_comp_viii`, `lemma_coeffTG`, `reflectedCoeff_isTheta` |
| `Examples.lean` | Figure 1 (`TG_{2,5}`), Section 2 final-paragraph examples (`TG_{4,6}`, `TG_{5,6}`) | `tgTree_2_5_indepNum`, `tgTree_2_5_isLogConcaveBrokenAt_iff`, `tgTree_4_6_isLogConcaveBrokenAt_iff`, `tgTree_5_6_isLogConcaveBrokenAt_iff` |
| `MainResults.lean` | Theorem 1 and Section 1 | `reflectedCoeff_break_diff_isTheta`, `tgTree_isLogConcaveBrokenAt_eventually`, `tgTree_multiple_breaks_of_logConcavity`, `tgTree_not_isLogConcaveIndepSeq_eventually`, `exists_tree_logConcavity_broken_at_card` |
