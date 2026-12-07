# Efficient Algorithm for Linear Diophantine Equations in Two Variables (`arXiv:2507.23216`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mayank Deora and Pinakpani Pal, *"Efficient algorithm for linear
diophantine equations in two variables"* (`arXiv:2507.23216`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Efficient algorithm for linear diophantine equations in two variables*
- **Author(s)**: Mayank Deora, Pinakpani Pal
- **Copyright**: Copyright © 2025 Mayank Deora, Pinakpani Pal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.23216 (`arXiv:2507.23216v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

Every mathematical definition, algorithm, recurrence, equivalence, call-count theorem, and
Appendix 6.1 bit-cost comparison result in `main.tex` is formalized
inside `namespace Papers.arxiv_2507_23216` across three modules re-exported by
`Papers/arxiv_2507_23216.lean`:

- [`Papers/arxiv_2507_23216/Defs.lean`](Papers/arxiv_2507_23216/Defs.lean): Bézout's solvability criterion for
  `a * x + b * y = c` (`eq1`), the 0-indexed Euclidean remainder and floor-quotient sequences
  `euclidSeq` / `euclidQuot` (where index `n` corresponds to `a_{n+1}` / `q_{n+1}` in the paper's
  1-indexed notation), the special sets `InSpecialSet` (`c_{i+1}`) and first-special-index
  predicate `IsFirstSpecialIndex`, Algorithms 1–3 (`deaR`, `deaOptd`, `deaOptdi`), and recursive
  call counters (`deaRCalls`, `deaOptdCalls`, `euclidCalls`, `euclidTerminal`).
- [`Papers/arxiv_2507_23216/Algorithms.lean`](Papers/arxiv_2507_23216/Algorithms.lean): Solvability and soundness of
  `DEA-R`, `DEA-OPTD`, and `DEA-OPTDI`; early-stopping at the first special index; equation
  sequence `Eq_seq1`; back-substitution identity; **Lemma 1** (`lem1`, eq. `eq3`); piecewise
  recurrence `receq1`; exact equivalences between `DEA-OPTDI`, `DEA-OPTD`, and `DEA-R`; quotient
  array specification for `DEA-OPTDI`; call-count equality `DEA-OPTD = DEA-R`; comparison against
  the Euclidean algorithm; and logarithmic recursion-depth upper bound.
- [`Papers/arxiv_2507_23216/CostComparison.lean`](Papers/arxiv_2507_23216/CostComparison.lean): Strict monotonicity of
  positive Euclidean sequences, non-vanishing and strict sign alternation of `DEA-R` return values,
  the Appendix 6.1 base-2 logarithmic bit-cost comparison chain through `cond15`, `cond16`, and
  `cond17`, inequality `ineq17`, sign characterizations, sufficient conditions for `DEA-OPTD` to
  incur strictly lower per-step bit cost than `DEA-R`, and concrete non-degenerate witnesses.

Section 4 (`Implementation`, `main.tex:305-380`) reports empirical C/GMP CPU-cycle measurements
(`__rdtsc()`) on random 10-bit inputs and contains no mathematical theorems to formalize.

## Formalized Results

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2507_23216`) |
| :--- | :--- |
| Eq. (1) `\label{eq1}` & Bézout's lemma (`L85-89`) | `IsDiophantineSol`, `bezout_solvable_iff`, `bezout_solvable_iff_zero_or_dvd` |
| Section 2 Euclidean sequence, quotients & sets `c_i` (`L105-115`) | `euclidSeq`, `euclidQuot`, `euclidSeq_division`, `InSpecialSet`, `IsFirstSpecialIndex` |
| Section 3.1 Algorithm 1 (`DEA-R`, `L125-155`) | `deaR`, `deaR_isSome_iff_gcd_dvd`, `deaR_solves`, `deaR_none_not_solvable`, `deaR_early_stop` |
| Section 3.2 `Eq_seq1` & back-substitution (`L160-177`) | `deaRVal_at_stop`, `deaRVal_step_eq`, `deaRVal_step_mul`, `deaRVal_pred_stop` |
| Section 3.2 Lemma 1 `\label{lem1}` / `\label{eq3}` (`L179-196`) | `deaR_second_order_recurrence` |
| Section 3.2 Piecewise recurrence `\label{receq1}` (`L198-207`) | `deaR_piecewise_recurrence` |
| Section 3.2 Algorithm 2 (`DEA-OPTD`, `L210-243`) | `deaOptd`, `deaOptd_correct`, `deaOptd_isSome_iff_gcd_dvd`, `deaOptd_snd_eq_deaR`, `deaOptd_eq_pair_deaR` |
| Section 3.3 Algorithm 3 (`DEA-OPTDI`, `L247-289`) | `deaOptdiForward`, `deaOptdiBackward`, `deaOptdi`, `deaOptdi_eq_deaOptd`, `deaOptdi_correct`, `deaOptdiForward_quotients` |
| Section 3.4 & Abstract call-count comparisons (`L78, 90, 97, 294-299, 384`) | `deaOptdCalls_eq_deaRCalls`, `deaRCalls_le_euclidCalls`, `deaOptdCalls_le_euclidCalls`, `deaRCalls_lt_euclidCalls_of_gcd_dvd`, `deaRCalls_eq_euclidCalls_of_not_gcd_dvd`, `euclidCalls_log_bound`, `deaOptdCalls_log_bound` |
| Appendix 6.1 Bit-cost equivalence chain (`L398-450`, `cond15`–`cond17`) | `addCost`, `mulCost`, `deaOptdStepCost`, `deaRStepCost`, `stepCost_le_iff_exp`, `stepCost_le_iff_cond15`, `stepCost_le_iff_cond17`, `stepCost_lt_iff_cond17` |
| Appendix 6.1 Inequality `\label{ineq17}` (`L452-458`) | `appendix_ineq17` |
| Appendix 6.1 Sign conditions & sufficient bounds (`L461-471`) | `appendixAlpha_neg_iff`, `appendixBeta_neg_iff`, `appendixCrossTerm_pos_iff`, `cond17_of_alpha_sq_add_cross_nonneg`, `cond17_of_opposite_signs` |
| Concrete non-degenerate joint witnesses | `witness_solvable_cond1`, `witness_solvable_cond2`, `witness_unsolvable` |

## Formalization Notes

1. **Standing minimality hypothesis in Lemma 1 (`main.tex:159, 179-182`, `arXiv:2507.23216`)**:
   Section 3.2 begins (`main.tex:159`) with the standing assumption that `i` is the smallest index
   such that `c ∈ c_i` ("if `c` belongs to any `c_j` other than `c_i`, then `j` would be greater
   than `i`"). Lemma 1 (`main.tex:179-182`) states only `c ∈ c_i` locally, while its proof uses
   the recursive branch of `DEA-R` at both `j` and `j + 1`. We formalize Lemma 1
   (`Papers.arxiv_2507_23216.deaR_second_order_recurrence`) under the Section 3.2 standing
   minimality hypothesis `IsFirstSpecialIndex a b c i`. When `i` is not minimal, the recurrence
   need not hold: `Papers.arxiv_2507_23216.witness_lemma1_requires_minimality` verifies on
   `(a, b, c) = (13, 8, 33)` that `c ∈ c_4` and `c ∈ c_2`, while
   `f(13, 8) = -4 ≠ -19 = f(5, 3) - f(8, 5) * q_1`.
2. **Base-case return value in Section 3.2 (`main.tex:211`, `arXiv:2507.23216`)**:
   The prose at `main.tex:211` states that `DEA-OPTD` returns `(f(a_2, a_3), f(a_1, a_2))`. This
   holds whenever at least one recursive call occurs (`c ∉ c_1`, proved in
   `Papers.arxiv_2507_23216.deaOptd_eq_pair_deaR`). In the immediate base case `c ∈ c_1`
   (`(c - a) mod b = 0`), `DEA-OPTD` returns `(1, (c - a) / b)` directly (which satisfies
   `a * x + b * y = c` and agrees with `DEA-R` in the second coordinate,
   `Papers.arxiv_2507_23216.deaOptd_snd_eq_deaR`).
3. **Integer division convention and domain generality (`main.tex:130, 216, 250, 452-462`)**:
   Using integer floor division and floor remainder (`Int.fdiv`, `Int.fmod`, matching
   `⌊a / b⌋` in Algorithms 2–3), `DEA-R`, `DEA-OPTD`, and `DEA-OPTDI` terminate and are proved
   sound and equivalent for all integers `a, b, c` with `b ≠ 0`, generalizing the `a > b > 0, c ≠ 0`
   input setting. In Appendix 6.1, positivity and strict decrease of the remainder sequence
   (`a > b > 0`, matching `main.tex:452-462`) imply automatically that every intermediate value
   `f(a_m, a_{m+1})` (`m ≤ i`, `i ≥ 2`) and `c - f(a_{j+1}, a_{j+2}) a_j` (`j < i`) is nonzero
   (`deaRVal_ne_zero`, `sub_deaRVal_mul_ne_zero`), so every base-2 logarithm in `main.tex:404-450`
   is evaluated at a strictly positive real argument.
4. **Real powers of signed expressions in Appendix 6.1 (`main.tex:418-437`, `arXiv:2507.23216`)**:
   Exponentiating `log₂ |c / a_j - x| * log₂ |a_{j+1}|` yields
   `|c| * |c / a_j - x|^{log₂ |a_{j+1}|}` with the absolute value inside the base of the real
   power, avoiding real exponents of negative bases while squaring identically to `cond17`
   (`main.tex:445-450`).
5. **Cross-term duplication at `main.tex:463` (`arXiv:2507.23216`)**:
   Line 463 prints `2 * α * α > 0` (repeating the first factor `(c a_{j+2} - c a_j) / (a_j a_{j+2})`)
   rather than the cross-term `2 * α * β > 0` from Equation `cond17` (`main.tex:449`) and
   `main.tex:471`, whereas lines 461–462 immediately above determine the signs of `α` and `β`. We
   prove `Papers.arxiv_2507_23216.appendixCrossTerm_pos_iff` for the intended cross-term
   `2 * α * β > 0` and record `Papers.arxiv_2507_23216.witness_line463_duplication_counterexample`
   showing that the literal duplicated expression `2 * α * α > 0` does not imply opposite signs of
   `c` and `f(a_{j+2}, a_{j+3})`.
