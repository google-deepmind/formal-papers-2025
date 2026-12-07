# Monochromatic Products in Random Integer Sets (`arXiv:2512.04916v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Roger Lidón, Darío Martínez, Patrick Morris, and Miquel Ortega, *Monochromatic products in random integer sets* (`arXiv:2512.04916v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2512_04916`.

## Formalization Notes

The notes below record minor statement discrepancies between `main.tex` (`arXiv:2512.04916v2`) and the formalized Lean 4 declarations in `Papers/arxiv_2512_04916/`.

1. **Exclusion of `1` in Observation 2.2 (`\label{lemma:success_greedy}`, `main.tex:353--363`, `arXiv:2512.04916v2`)**:
   - **Preprint statement**: Observation 2.2 states that if Algorithm 1 terminates successfully on a finite subset $S \subset [n]$, then $S$ is not product-Schur.
   - **Discrepancy and counterexample**: When $1 \in S$, Algorithm 1 places $1$ into $R$ on its first step (since $1 \notin (\varnothing \cdot \varnothing) \cup (\varnothing \cdot \varnothing \cdot \varnothing)$) and terminates successfully on $S = \{1\} \subseteq [2]$ (`runGreedyColoring_singleton_one` in `GreedyAlgorithm.lean`), whereas $\{1\}$ is two-color product-Schur via the monochromatic triple $1 \cdot 1 = 1$ (`productSchur_singleton_one` in `GreedyAlgorithm.lean`).
   - **Formalization**: `not_productSchur_of_runGreedyColoring_eq_some` and `not_productSchur_of_runGreedyColoring_isSome` (`GreedyAlgorithm.lean`) include the hypothesis `1 ∉ S`. In the proof of Theorem `\label{thm:2_col_0_statement}` (`main.tex:433` and `tendsto_zero_productSchur_of_noForbidden` in `GreedyAlgorithm.lean`), the event $1 \in [n]_p$ is already separated out via $\Pr(1 \in [n]_p) = p = o(1)$, so Theorem `\label{thm:2_col_0_statement}` and Theorem `\label{thm: 2 col}` are unaffected.

2. **Three-Color Schur and Double-Sum Schur Numbers (`main.tex:289`, `main.tex:1191`, `arXiv:2512.04916v2`)**:
   - **Preprint statement**: Section 1 (`main.tex:289`) writes $S'(3) = S(3) = 15$, and Remark 4.2 (`\label{rmrk}`, `main.tex:1191`) writes parenthetically `(while S'(3) = 13)` and `(when S'(4) = 40)` in place of the maximum double-sum-free interval lengths $S'(r) - 1$.
   - **Discrepancy and counterexample**: The partition $\{1, 4, 7, 10, 13\} \cup \{2, 3, 11, 12\} \cup \{5, 6, 8, 9\}$ of $[1, 13]$ avoids all monochromatic sums (`not_isSchurRamsey_thirteen_three` in `Defs.lean`), while every $3$-coloring of $[1, 14]$ contains a monochromatic sum (`isSchurRamsey_fourteen_three` in `Defs.lean`). Hence $S(3) = S'(3) = 14$ (`schurNumber_three` and `doubleSumSchurNumber_three` in `Defs.lean`), and the maximum double-sum-free interval length for $r = 3$ is $S'(3) - 1 = 13$ (while for $r = 4$, $S'(4) = 41$ gives $S'(4) - 1 = 40$; see `forty_one_le_doubleSumSchurNumber_four` in `SmallColorRefinement.lean`). Note that `main.tex:293` already uses the values $14$ and $196 = 14^2$, and neither parenthetical value affects the exponents $-1/19$ and $-1/55$ in Remark 4.2.

3. **Logarithmic $(\log n)^{-1/3}$ Factor in Remark 4.2 (`\label{rmrk}`, `main.tex:296--297`, `main.tex:1189--1191`, `arXiv:2512.04916v2`)**:
   - **Preprint statement**: Section 1 (`main.tex:296--297`) and Remark 4.2 (`\label{rmrk}`, `main.tex:1191`) state the improved `(0)`-bounds for $r \in \{3, 4\}$ as $n^{-1/19}$ and $n^{-1/55}$ without a logarithmic factor, whereas `main.tex:1189` writes $[p^{-3+o(1)}]_p$ for the union bound over monochromatic products in $I_1 \cup I_2 \subseteq [2, \lfloor n^{3/(M+1)} \rfloor]$ ($M = 18, 54$).
   - **Discrepancy and counterexample**: Because the number of triples $a < b$ in $I_1 = (n^{1/(M+1)}, n^{2/(M+1)}]$ with $a b \in I_2 = (n^{2/(M+1)}, n^{3/(M+1)}]$ is $\Theta(n^{3/(M+1)} \log n)$, the union bound over $I_1 \cup I_2$ requires $p = o(n^{-1/(M+1)} (\log n)^{-1/3})$ (consistent with $[p^{-3+o(1)}]_p$ on `main.tex:1189`). Conversely, `BlockColoringSharpness.lean` proves via Janson's inequality (`tendsto_one_monochromatic_product_color18` and `tendsto_one_monochromatic_product_color54`) that for `blockCounterexampleProb M n = min(1, n^{-1/(M+1)} (\log n)^{-1/6}) = o(n^{-1/(M+1)})` ($M = 18, 54$), $[n]_{p(n)}$ asymptotically almost surely contains $a < b$ in $I_1$ with $a b \in I_2$, so Remark 4.2's $I_1$-$I_2$ same-color block coloring (`color18` for $r = 3$, `color54` for $r = 4$) asymptotically almost surely produces a non-degenerate monochromatic product.
   - **Formalization**: `remark_rmrk_three` and `remark_rmrk_four` (`SmallColorRefinement.lean`) establish the `(0)`-statement under the sharp hypothesis $p = o(n^{-1/19} (\log n)^{-1/3})$ ($r = 3$) and $p = o(n^{-1/55} (\log n)^{-1/3})$ ($r = 4$), with polynomial-slack specializations `remark_rmrk_three_of_rpow_sub` and `remark_rmrk_four_of_rpow_sub` for $p(n) \le n^{-1/19 - \varepsilon}$ and $p(n) \le n^{-1/55 - \varepsilon}$ ($\varepsilon > 0$).

## Source & Attribution

- **Title**: *Monochromatic products in random integer sets*
- **Author(s)**: Roger Lidón, Darío Martínez, Patrick Morris, Miquel Ortega
- **Copyright**: Copyright © 2026 Roger Lidón, Darío Martínez, Patrick Morris, Miquel Ortega (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.04916 (`arXiv:2512.04916v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All theorems, propositions, lemmas, observations, remarks, and conjectures from `main.tex` (`arXiv:2512.04916v2`) are formalized under standard Lean axioms with zero `sorry`s and zero external axioms:

- **Main Two-Color Threshold**:
  - `(0)`-statement (`theorem_2_col_0_statement`, `theorem_1_2_zero_of_rpow_sub`, and first clause of `theorem_1_2` in `TwoColorThreshold.lean`): for $p(n) \le n^{-1/9} \omega(n)^{-1} = n^{-1/9 - o(1)}$ where $\omega(n) = D(n)^{100}$, the binomial random subset $[n]_{p(n)}$ is asymptotically almost never two-color product-Schur.
  - `(1)`-statement (`tendsto_one_exists_schurPattern`, `theorem_1_2_one_nondegen`, `theorem_1_2_one` in `OneStatementTwoColors.lean`, and second clause of `theorem_1_2` in `TwoColorThreshold.lean`): for $n^{-1/11} = o(p(n))$, $[n]_{p(n)}$ asymptotically almost surely contains a 14-element configuration $S_{a,b,c,d}$ with $a, b, c, d \in [1, n]$ and pairwise distinct elements, and is therefore asymptotically almost surely non-degenerate two-color product-Schur (and hence two-color product-Schur).
- **Greedy Coloring & Forbidden Configuration Case Analysis**:
  - `GreedyAlgorithm.lean` formalizes Algorithm 1, its product-freeness invariants (for $1 \notin S$), the 12-tuple forbidden configurations, failure obstruction (`exists_isForbiddenConfig_of_runGreedyColoring_eq_none`), and reduction to $[n]_{p(n)} \cap (n^{1/9}, n]$.
  - `TailForbidden.lean` and `CountingBounds.lean` establish the union bound `\eqref{eq:union_bound}`, Lemma `\label{ei}` (`card_tuples_pow_le`, `lemma_ei`), Corollary `\label{macro}` (`card_tailForbidden_of_counts_le`, `macro_tail_bound`, explicitly tracking the $7^6$ partition multiplicity and $D(n)^2$ divisor factor absorbed by $\omega(n)^s = D(n)^{100s}$), and perfect-power cardinality bounds.
  - `ForbiddenGroup1And2.lean` and `ForbiddenGroup3.lean` establish vanishing appearance probabilities across all 14 cases of Table 1 (`Cases 1.1–1.3`, `2.1–2.4`, `3.1–3.7` plus $(d, e, f)$ permutation symmetry; note that Case 1.3 at $s = 3$ is proved outright empty in `isTailForbiddenGroup1_three_empty`), yielding `proposition_noForbidden_tail` and `proposition_noForbidden` in `TwoColorThreshold.lean`.
- **Multicolor Thresholds & Small-Color Refinements**:
  - `Defs.lean` formalizes $r$-product-Schur predicates, compactness and measurability on `Set ℕ`, double-sum Schur numbers $S'(r)$ (including $S'(2) = 5$, $S'(3) = 14$, and the Abbott–Hanson bound $3S(r-1)-1 \le S'(r) \le S(r)$), and `ProductSchurThresholdConjecture` (Conjecture `\label{conj:2col}`).
  - `MoreColors.lean` proves `theorem_more_colors_zero` ($p = o(n^{-1/S'(r)})$), `theorem_more_colors_one` ($n^{-1/S(r)^2} = o(p)$), and `theorem_more_colors`.
  - `SmallColorRefinement.lean` proves the small-color improvements `remark_rmrk_three` ($p = o(n^{-1/19} (\log n)^{-1/3})$ for $r = 3$ via `color18`) and `remark_rmrk_four` ($p = o(n^{-1/55} (\log n)^{-1/3})$ for $r = 4$ via `color54`), while `BlockColoringSharpness.lean` proves via Janson's inequality that omitting $(\log n)^{-1/3}$ causes Remark 4.2's block coloring to produce monochromatic products asymptotically almost surely (`tendsto_one_monochromatic_product_color18`, `tendsto_one_monochromatic_product_color54`).

## Module Layout

- `Papers/arxiv_2512_04916.lean`: root umbrella importing all paper modules.
- `Papers/arxiv_2512_04916/Defs.lean`: core predicates, double-sum Schur numbers, divisor bounds, set-Bernoulli independence helpers, and `ProductSchurThresholdConjecture`.
- `Papers/arxiv_2512_04916/GreedyAlgorithm.lean`: Algorithm 1, forbidden configurations, and reductions to `(n^{1/9}, n]`.
- `Papers/arxiv_2512_04916/TailForbidden.lean`: union bounds, divisor absorption, and tail-supported forbidden tuple properties.
- `Papers/arxiv_2512_04916/CountingBounds.lean`: multiplicative tuple counting, Corollary `\label{macro}`, and perfect-power bounds.
- `Papers/arxiv_2512_04916/ForbiddenGroup1And2.lean`: Group 1 (`a = b`) and Group 2 (`a ≠ b`, `d, e, f` distinct) vanishing bounds.
- `Papers/arxiv_2512_04916/ForbiddenGroup3.lean`: Group 3 (`a ≠ b`, `d, e, f` not distinct) vanishing bounds.
- `Papers/arxiv_2512_04916/OneStatementTwoColors.lean`: the 14-element pattern $S_{a,b,c,d}$ and two-color `(1)`-statement.
- `Papers/arxiv_2512_04916/TwoColorThreshold.lean`: Propositions `\label{lem:NoForbidden}`, and Theorems `\label{thm:2_col_0_statement}` and `\label{thm: 2 col}`.
- `Papers/arxiv_2512_04916/MoreColors.lean`: multicolor `(0)`- and `(1)`-statements.
- `Papers/arxiv_2512_04916/SmallColorRefinement.lean`: nearly double-sum-free colorings (`color18`, `color54`) and small-color `(0)`-refinements.
- `Papers/arxiv_2512_04916/BlockColoringSharpness.lean`: Janson-inequality counterexample establishing sharpness of the $(\log n)^{-1/3}$ factor in Remark 4.2's block coloring.
