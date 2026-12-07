# Lean 4 Formalization of `arXiv:2506.18103v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Benoit Cloitre's paper *A study of a family of self-referential sequences: Asymptotics, exact forms and combinatorial connections* (`arXiv:2506.18103v2`), including source boundary-condition repairs and counterexamples documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *A study of a family of self-referential sequences*
- **Author(s)**: Benoit Cloitre
- **Copyright**: Copyright © 2025 Benoit Cloitre (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.18103 (`arXiv:2506.18103v2`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2506_18103` and are re-exported by `Papers/arxiv-2506.18103.lean`:

- [`Papers/arxiv-2506.18103/Defs.lean`](Papers/arxiv_2506_18103/Defs.lean): Definition 1.1 (`cloitreSeq`), Remark 1.2 generalized $(j, x, y, z)$-hiccup sequences (`hiccupSeq`, `hiccupSeq_zero`, `hiccupSeq_one`, `hiccupSeq_add_two`), the exact hit-count telescoping identity (`cloitreSeq_eq_hitCount`), strict monotonicity (`cloitreSeq_strictMonoOn`), linear growth bounds, the $z = 1, x \in \{0, 1\}$ boundary formula (`cloitreSeq_eq_of_z_eq_one_le_one`), and `CompleteKaryTree`.
- [`Papers/arxiv-2506.18103/DensityDuality.lean`](Papers/arxiv_2506_18103/DensityDuality.lean): Lemma 2.2 (`lem:density`) — the counting function `countingFn`, discrete-continuous `limsup`/`liminf` bridge theorems, the real-valued linear-growth form (`density_counting_duality`), and the `ENNReal`-valued duality theorem (`density_counting_duality_ennreal`) assuming only strict monotonicity and divergence to $+\infty$.
- [`Papers/arxiv-2506.18103/AsymptoticLinearity.lean`](Papers/arxiv_2506_18103/AsymptoticLinearity.lean): Section 2 — `slopeRoot`, Theorem 2.1 (`tendsto_cloitreSeq_div_slopeRoot`) proving $\lim_{n \to \infty} S(x, y, z)(n)/n = r_0 = \frac{z + \sqrt{z^2 + 4(y - z)}}{2}$ for $y > z > 0$ ($z \ge 2 \lor x \ge 2$), the degenerate boundary limit (`tendsto_cloitreSeq_div_one_of_z_eq_one`), and the $(1, 2, 1)$ counterexample (`cloitreSeq_z_eq_one_counterexample`).
- [`Papers/arxiv-2506.18103/BeattySlope.lean`](Papers/arxiv_2506_18103/BeattySlope.lean): Section 3 algebraic slope identities, irrationality (`irrational_slopeA`, `irrational_slopeB`), and inductive non-homogeneous Beatty verification engines (`slopeA`, `slopeB`, `familyA_beatty_induction`, `familyB_beatty_induction`).
- [`Papers/arxiv-2506.18103/BeattyFamilies.lean`](Papers/arxiv_2506_18103/BeattyFamilies.lean): Section 3 — Proposition 3.1 (`cloitreSeq_familyA_zero_two`, `cloitreSeq_familyA_zero_of_three_le`, `cloitreSeq_familyA_one`, `cloitreSeq_familyA_of_two_le`), Theorem 3.2 (`cloitreSeq_familyA_special`), Proposition 3.3 (`cloitreSeq_familyB_zero`, `cloitreSeq_familyB_one`, `cloitreSeq_familyB_of_two_le`), and Theorem 3.4 (`cloitreSeq_familyB_special`), plus sharp-domain counterexamples (`cloitreSeq_familyA_counterexample`, `cloitreSeq_familyB_counterexample`).
- [`Papers/arxiv-2506.18103/LinearRecurrence.lean`](Papers/arxiv_2506_18103/LinearRecurrence.lean): Section 4 — Theorem 4.1 (`cloitreSeq_zero_hit_modEq`, `cloitreSeq_zero_hit_eventually_mem_iff`, `cloitreSeq_zero_hit_eventually_sub_pred`, `cloitreSeq_zero_hit_linear_recurrence`, `tendsto_cloitreSeq_zero_hit_div`) establishing modular invariance, ultimate periodicity, the linear recurrence $a(k) - a(k-1) - a(k-z) + a(k-z-1) = 0$, and asymptotic slope $z - 1$ for $S(x, 0, z)$ ($z \ge 2$).
- [`Papers/arxiv-2506.18103/VanishingDiscriminant.lean`](Papers/arxiv_2506_18103/VanishingDiscriminant.lean): Section 5 — vanishing discriminant parametrization (`vanishing_discriminant_iff`), Theorem 5.1 (`cloitreSeq_ramsey_eq`, `mem_range_cloitreSeq_ramsey_iff`, `cloitreSeq_ramsey_one_not_mem`, Figure 1 `triangularGridIndex_mem_range_iff`), and Theorem 5.2 closed form and image characterization (`cloitreSeq_thumbtack_eq`, `mem_range_cloitreSeq_thumbtack_iff`).
- [`Papers/arxiv-2506.18103/SpiralGrid.lean`](Papers/arxiv_2506_18103/SpiralGrid.lean): Section 5.2 & Figure 2 (`fig:spiral`) — outward unit-square spiral on $\mathbb{Z}^2$ (`spiralSquare`, `spiralSquares`, `spiralSquare_initial_values`, `spiralSquares_card`), vertex count `spiral_gridUnionVertices_card`, and global vertex minimality `spiral_vertex_minimality`.
- [`Papers/arxiv-2506.18103/HexagonalSnowflake.lean`](Papers/arxiv_2506_18103/HexagonalSnowflake.lean): Section 5.3 & Figure 3 (`fig:hex`) — Theorem 5.3 (`cloitreSeq_hex_eq`, `mem_range_cloitreSeq_hex_iff`) and exact classification on $[1, 19]$ (`hex_misses_up_to_nineteen`, `hex_tikz_secondary_miss_counterexample`).
- [`Papers/arxiv-2506.18103/KaryTreeForest.lean`](Papers/arxiv_2506_18103/KaryTreeForest.lean): Section 6.1 (`ruskey-deugau`) — greedy complete $k$-ary tree forest (`greedyKaryForest`, `ruskeyLeafCount`), canonical height-profile uniqueness (`IsCanonicalForest`, `canonical_leaves_eq_ruskeyLeafCount`), and Theorem 6.1 (`ruskey_deugau_formula`) proving $S(k+1, 1, k+1)(n) = n + k \cdot a_{0,k}(n)$.
- [`Papers/arxiv-2506.18103/CombinatorialConnections.lean`](Papers/arxiv_2506_18103/CombinatorialConnections.lean): Remark 2.3 morphic adjacency matrix characteristic polynomial and root verification (`morphicAdjMatrix`, `charpoly_morphicAdjMatrix`, `aeval_slopeRoot_charpoly`), Section 6.2 (`S(1, 2, 4)` as `0`-positions in the infinite fixed point of $0 \mapsto 01, 1 \mapsto 1101$: `wordMorphism0124_iterates`, `cloitreSeq_1_2_4_initial`, `cloitreSeq_1_2_4_eq_zero_pos`, `fixedWord0124_zero_pos_iff`), and Appendix A Table 1 (`hiccupSeq_one_eq_cloitreSeq_sub_one`, `oeis_compendium_initial_values` over all 26 entries).
- [Formalization Notes](#formalization-notes): Summary of source-paper boundary discrepancies, sharp repairs, and counterexamples.

## Scope

- Every compiled definition, lemma, proposition, theorem, figure construction, and appendix compendium entry in `arXiv:2506.18103v2` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Minor source-paper boundary discrepancies (upper bounds on $x$ in Propositions 3.1 and 3.3, the $z = 1, x \in \{0, 1\}$ regime in Theorem 2.1, the $j = 0$ missed value $1$ in Theorem 5.1, and secondary-miss labels in the Figure 3 TikZ source) are proved under sharp hypotheses with explicit counterexamples recorded in [Formalization Notes](#formalization-notes).
- Section 7 ("Open Problems") states open research questions rather than proved theorems and is accordingly not asserted as proved.

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source (`xyx_new_V16.tex`, `arXiv:2506.18103v2`) during Lean 4 formalization, together with concrete counterexamples and the exact hypotheses under which each statement holds.

### 1. Upper Bound on $x$ in Proposition 3.1 (`prop:beatty-a`, Section 3.1)

- **Source location**: `xyx_new_V16.tex`, Proposition 3.1 (`prop:beatty-a`, lines 380–384).
- **Published statement**: For all integers $x \ge 2$ and $Z \ge 2$, $S(x, Z+1, Z)(n) = \lfloor r_A n - \frac{(Z - x)r_A - 1}{r_A + 1} \rfloor$ for all $n \ge 1$, where $r_A = \frac{Z + \sqrt{Z^2 + 4}}{2}$.
- **Discrepancy**: Using $r_A^2 = Z r_A + 1$, at $n = 1$ the argument of the floor simplifies to
  $$r_A - \frac{(Z - x)r_A - 1}{r_A + 1} = x + \frac{r_A - x + 2}{r_A + 1}.$$
  Since $Z < r_A < Z + 1$, the fractional offset $\frac{r_A - x + 2}{r_A + 1}$ lies in $[0, 1)$ if and only if $2 \le x \le Z + 2$. When $x \ge Z + 3$, the floor at $n = 1$ is strictly smaller than $x = S(x, Z+1, Z)(1)$.
- **Counterexample**: Take $Z = 2$, $x = 5$, and $n = 1$ (see `cloitreSeq_familyA_counterexample` in `Papers/arxiv-2506.18103/BeattyFamilies.lean`). Definition 1.1 gives $S(5, 3, 2)(1) = 5$, whereas $r_A = 1 + \sqrt{2}$ yields
  $$\left\lfloor r_A \cdot 1 - \frac{(2 - 5)r_A - 1}{r_A + 1} \right\rfloor = \left\lfloor 5 + \frac{\sqrt{2} - 2}{2 + \sqrt{2}} \right\rfloor = 4 \neq 5.$$
- **Resolution**: Formalized in `cloitreSeq_familyA_of_two_le` (`BeattyFamilies.lean`) under the sharp range $2 \le x \le Z + 2$.

### 2. Upper Bound on $x$ in Proposition 3.3 (`prop:beatty-b`, Section 3.2)

- **Source location**: `xyx_new_V16.tex`, Proposition 3.3 (`prop:beatty-b`, lines 451–455).
- **Published statement**: For all integers $x \ge 2$ and $Z \ge 2$, $S(x, Z, Z+1)(n) = \lfloor r_B n - \frac{(Z - x)r_B + 1}{r_B - 1} \rfloor$ for all $n \ge 1$, where $r_B = \frac{Z + 1 + \sqrt{Z^2 + 2Z - 3}}{2}$.
- **Discrepancy**: Using $r_B^2 = (Z + 1)r_B - 1$, at $n = 1$ the argument of the floor simplifies to
  $$r_B - \frac{(Z - x)r_B + 1}{r_B - 1} = x + \frac{x - 2}{r_B - 1}.$$
  Since $Z - 1 < r_B - 1 < Z$, the offset $\frac{x - 2}{r_B - 1}$ lies in $[0, 1)$ if and only if $2 \le x \le Z + 1$. When $x \ge Z + 2$, the floor at $n = 1$ is strictly greater than $x = S(x, Z, Z+1)(1)$.
- **Counterexample**: Take $Z = 2$, $x = 4$, and $n = 1$ (see `cloitreSeq_familyB_counterexample` in `Papers/arxiv-2506.18103/BeattyFamilies.lean`). Definition 1.1 gives $S(4, 2, 3)(1) = 4$, whereas $r_B = \frac{3 + \sqrt{5}}{2}$ yields
  $$\left\lfloor r_B \cdot 1 - \frac{(2 - 4)r_B + 1}{r_B - 1} \right\rfloor = \left\lfloor 4 + \frac{2}{\frac{1 + \sqrt{5}}{2}} \right\rfloor = 5 \neq 4.$$
- **Resolution**: Formalized in `cloitreSeq_familyB_of_two_le` (`BeattyFamilies.lean`) under the sharp range $2 \le x \le Z + 1$.

### 3. Degenerate Initial Condition $z = 1, x \in \{0, 1\}$ in Theorem 2.1 (`thm:main`, Section 2)

- **Source location**: `xyx_new_V16.tex`, Theorem 2.1 (`thm:main`, lines 211–216).
- **Published statement**: For $S(x, y, z)$ with $y > z > 0$, $\lim_{n \to \infty} a(n)/n = r_0 = \frac{z + \sqrt{z^2 + 4(y - z)}}{2}$.
- **Discrepancy**: Definition 1.1 permits $x \in \mathbb{N}$ including $0$ and $1$. When $z = 1$ and $x \in \{0, 1\}$ (with any $y > 1$), no hits ever occur ($a(n) = n - 1 + x$ for all $n \ge 1$), so $\lim_{n \to \infty} a(n)/n = 1$, whereas $r_0 = \frac{1 + \sqrt{4y - 3}}{2} > 1$.
- **Counterexample**: For $x = 1, y = 2, z = 1$ (see `cloitreSeq_z_eq_one_counterexample` in `Papers/arxiv-2506.18103/AsymptoticLinearity.lean`), $S(1, 2, 1)(n) = n$ for all $n \ge 1$, so $\lim_{n \to \infty} a(n)/n = 1 \neq \frac{1 + \sqrt{5}}{2}$.
- **Resolution**: Formalized with the exact non-degeneracy hypothesis $z \ge 2 \lor x \ge 2$ (`tendsto_cloitreSeq_div_slopeRoot` in `AsymptoticLinearity.lean`), together with the exact degenerate limit `tendsto_cloitreSeq_div_one_of_z_eq_one` when $z = 1$ and $x \in \{0, 1\}$.

### 4. Lower Index $j = 0$ in Theorem 5.1 (`thm:ramsey`) and TikZ Miss Labels in Figure 3 (`fig:hex`)

- **Source location**: `xyx_new_V16.tex`, Theorem 5.1 (`thm:ramsey`, line 544) and Figure 3 (`fig:hex`, line 732).
- **Details**:
  1. In Theorem 5.1, $\operatorname{im}(S(3, 1, 2)) = \{3, 5, 6, 8, \dots\}$ omits $1 = \frac{0(0+1)}{2} + 1$ in addition to $\frac{j(j+1)}{2} + 1$ for $j \ge 1$; the avoided positive integers are $\{\frac{j(j+1)}{2} + 1 \mid j \ge 0\}$ (`mem_range_cloitreSeq_ramsey_iff` and `cloitreSeq_ramsey_one_not_mem` in `Papers/arxiv-2506.18103/VanishingDiscriminant.lean`).
  2. In the TikZ source of Figure 3 (`fig:hex`), `\secondarymisses` lists `2,3,6,8,9,13,15,16,17`, whereas $9 = S(5, 1, 2)(3)$, $15 = S(5, 1, 2)(7)$, and $17 = S(5, 1, 2)(8)$ are hits in $\operatorname{im}(S(5, 1, 2))$; the actual misses in $\{1, \dots, 19\}$ are primary misses $\{1, 4, 10, 19\}$ and secondary misses $\{2, 3, 6, 8, 13, 16\}$ (`hex_misses_up_to_nineteen` and `hex_tikz_secondary_miss_counterexample` in `Papers/arxiv-2506.18103/HexagonalSnowflake.lean`).
