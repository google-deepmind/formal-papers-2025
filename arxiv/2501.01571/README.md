# Minimum Packing Density for Sets of Four Integers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cindy Li, David Offner, and Iris Ye, *Minimum packing density for sets of
four integers* (`arXiv:2501.01571v1`, 2025), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

This section documents mathematical statement notes and clarifications identified while formalizing
Cindy Li, David Offner, and Iris Ye, *Minimum packing density for sets of four integers*
(`arXiv:2501.01571v1`, `main.tex`).

### 1. Nonnegativity hypothesis in Proposition 2 (`main.tex`, line 149)

- **Source location**: Section 2 (*An upper bound on packing density*), Proposition 2, `main.tex`,
  line 149 (`arXiv:2501.01571v1`).
- **Note**: Proposition 2 states:
  > If $\{0, \dots, n\} \subseteq \mathrm{diff}(S)$ for some $n \in \mathbb{Z}$, then
  > $d_p(S) \le \frac{1}{n + 1}$.

  Without the hypothesis $0 \le n$ (implicitly assumed in the proof's construction of the blocks
  $I(t) = \{t(n + 1), \dots, t(n + 1) + n\}$ of $n + 1$ consecutive integers), the statement
  fails for every negative integer $n \le -1$: for $n \le -2$, the interval $\{0, \dots, n\}$ is
  empty and vacuously contained in $\mathrm{diff}(S)$ for any $S \subseteq \mathbb{Z}$, while
  $1 / (n + 1) < 0 \le d_p(S)$ (and at $n = -1$ the denominator $n + 1$ is zero).
- **Lean verification**:
  - `Papers.arxiv_2501_01571.not_basis_of_neg_two` (`Papers/arxiv_2501_01571/UpperBound.lean`)
    verifies under standard Lean axioms that at $n = -2$ and $S = \{0\}$,
    $\{0, \dots, -2\} \subseteq \mathrm{diff}(\{0\})$ holds while
    $d_p(\{0\}) = 1 \not\le 1 / (-2 + 1) = -1$ (and
    `Papers.arxiv_2501_01571.not_basis_of_le_neg_two` extends this to every subset
    $S \subseteq \mathbb{Z}$ and every $n \le -2$).
  - `Papers.arxiv_2501_01571.packingDensity_le_of_Icc_subset_diffSet`
    (`Papers/arxiv_2501_01571/UpperBound.lean`) formalizes the amended proposition with the
    explicit hypothesis `0 ≤ n`, and all downstream results in the paper follow from it.

## Source & Attribution

- **Title**: *Minimum packing density for sets of four integers*
- **Author(s)**: Cindy Li, David Offner, Iris Ye
- **Copyright**: Copyright © 2025 Cindy Li, David Offner, Iris Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01571v1 (`arXiv:2501.01571v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every definition, proposition, lemma, corollary, worked example, and the
main theorem of `arXiv:2501.01571v1` (`main.tex`) under standard Lean
axioms:

- **Section 1 (Introduction)**: Translate notation $S + t = t + S$, $S$-packing sets (`IsPacking`),
  $S$-covering sets (`IsCovering`), upper/lower/asymptotic densities (`upperDensity`,
  `lowerDensity`, `HasDensity`) via symmetric interval ratios on $[-n, n]$, packing and covering
  densities (`packingDensity`, `coveringDensity`), the nonnegative difference set
  $\mathrm{diff}(S)$ (`diffSet`) with $|\mathrm{diff}(S)| \le \binom{|S|}{2} + 1$
  (`ncard_diffSet_le_choose_add_one`), the example $7\mathbb{Z}$ for $\{0, 1, 4, 6\}$
  (`isPacking_zero_one_four_six_seven_multiples`, `hasDensity_seven_multiples`), the difference-set
  computations for $\{0, 1, 3\}$ and $\{0, 2, 7\}$, and Proposition 1
  (`isPacking_iff_diffSet`). Background literature references on $|S| = 3$ and $k \ge 5$ are prose
  context not used in the proofs.
- **Section 2 (An Upper Bound on Packing Density)**: Proposition 2 repaired with the
  explicit hypothesis $0 \le n$ (`packingDensity_le_of_Icc_subset_diffSet`, together with the
  negative-integer counterexample `not_basis_of_neg_two` and `not_basis_of_le_neg_two`; see
  `## Formalization Notes`), and Corollary 3 giving
  $d_p(\{0, 1, 4, 6\}) \le 1 / 7$ (`packingDensity_zero_one_four_six_le`).
- **Section 3 (A Lower Bound on Packing Density)**: The greedy packing algorithm (`greedyFinset`,
  `greedySeq`, `greedyInfSet`), Lemma 4 (`greedySeq_le_mul_ncard_diffSet`),
  periodic and $a$-forward-periodic set densities (`hasDensity_of_periodic`), integer diameter
  $\mathrm{diam}(S)$ (`intDiam`), Lemma 5 (`exists_isForwardPeriodic_greedyInfSet`),
  Lemma 6 (`tendsto_intervalDensity_zero_int_of_isForwardPeriodic`), the periodic
  extension `greedyPeriodicSet` and Proposition 7
  (`greedyPeriodicSet_packing_and_density_lb`), Corollary 8
  (`inv_ncard_diffSet_le_packingDensity`, with the standard nonemptiness hypothesis $S \neq \emptyset$
  so $|\mathrm{diff}(S)| > 0$) and Corollary 9 (`le_packingDensity_zero_one_four_six`),
  the Main Theorem (`packingDensity_ge_one_seventh_of_ncard_eq_four`,
  `packingDensity_zero_one_four_six`, `main_theorem`), and full verifications of the greedy
  constructions for $\{0, 4, 5\}$ and $\{0, 1, 4, 6\}$.

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sections 1 and 3 (Definitions) | `Papers/arxiv_2501_01571/Defs.lean` | `diffSet`, `IsPacking`, `IsCovering`, `symmIntervalRatio`, `upperDensity`, `lowerDensity`, `HasDensity`, `packingDensity`, `coveringDensity`, `intervalDensity`, `IsForwardPeriodic`, `intDiam` |
| Sections 1 and 3 (Lemma 6) | `Papers/arxiv_2501_01571/Density.lean` | `hasDensity_of_periodic`, `hasDensity_seven_multiples`, `tendsto_intervalDensity_zero_int_of_isForwardPeriodic`, `tendsto_intervalDensity_zero_of_isForwardPeriodic` |
| Sections 1 and 2 (Propositions 1 and 2, Corollary 3) | `Papers/arxiv_2501_01571/UpperBound.lean` | `ncard_diffSet_le_choose_add_one`, `ncard_diffSet_le_seven_of_ncard_eq_four`, `isPacking_iff_diffSet`, `isPacking_zero_one_four_six_seven_multiples`, `packingDensity_le_of_Icc_subset_diffSet`, `not_basis_of_neg_two`, `not_basis_of_le_neg_two`, `packingDensity_zero_one_four_six_le` |
| Section 3 (Lemmas 4 and 5, Proposition 7) | `Papers/arxiv_2501_01571/GreedyPacking.lean` | `greedyFinset`, `greedySeq`, `greedyInfSet`, `isPacking_greedyFinset`, `isPacking_greedyInfSet`, `greedySeq_le_mul_ncard_diffSet`, `exists_isForwardPeriodic_greedyInfSet`, `greedyPeriodicSet`, `isPacking_greedyPeriodicSet`, `hasDensity_greedyPeriodicSet`, `greedyPeriodicSet_packing_and_density_lb` |
| Sections 1 and 3 (Corollaries 8 and 9, Main Theorem) | `Papers/arxiv_2501_01571/MainTheorem.lean` | `inv_ncard_diffSet_le_packingDensity`, `le_packingDensity_zero_one_four_six`, `packingDensity_ge_one_seventh_of_ncard_eq_four`, `packingDensity_zero_one_four_six`, `main_theorem`, `greedySeq_zero_one_four_six`, `greedyPeriodicSet_zero_one_four_six`, `greedySeq_zero_four_five_eq`, `greedyPeriodicSet_zero_four_five`, `packingDensity_zero_one_two_three` |
| Root export | `Papers/arxiv_2501_01571.lean` | Re-exports all five modules in `namespace Papers.arxiv_2501_01571` |
