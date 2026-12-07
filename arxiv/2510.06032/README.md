# Formalization of `arXiv:2510.06032`: A Generalisation on Erdős Distinct Subset Sums Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of all definitions, lemmas, propositions,
and main asymptotic lower-bound theorems in Zijie Gu's preprint *"A Generalisation on Erdős Distinct
Subset Sums Problem"* (`arXiv:2510.06032`, 2025-10-07). Every declaration lives inside
`namespace Papers.arxiv_2510_06032`, compiles with zero `sorry`s, and depends solely on standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external megatheorems.

Three minor statement discrepancies between the literal preprint text and rigorous Euclidean /
lattice-discretization / numerical bounds — Proposition `\ref{thm:pnorm-surface}`,
Lemma `\ref{lem:pnorm}`, and the method-optimality remark on $4 < k \le 6$ (Remark
`[Theorem \ref{mainthe}]` and Figure 1) — are proved with explicit counterexamples and sharp
repairs and documented in `## Formalization Notes`. Every main lower bound in the paper (Theorem
`\ref{thm:first}`, Theorem `\ref{thm:third}`, Theorem `\ref{mainthe}`, and the Costa–Dalai–Della
Fiore $p = 2$ variance bound) holds unconditionally as proved here.

## Formalization Notes

The notes below record mathematical discrepancies found in Zijie Gu's preprint *"A Generalisation on
Erdős Distinct Subset Sums Problem"* (`arXiv:2510.06032`, `main.tex`),
together with their formal counterexamples and repairs in `Papers/arxiv_2510_06032/`. All
disproof and comparison theorems listed below are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

### 1. Proposition `\ref{thm:pnorm-surface}` (`main.tex:131-136`): Radial Volume Derivative vs. Euclidean Surface Area

- **Source claim**: The surface area $S_{k,p}(R)$ of the boundary of the $k$-dimensional $p$-norm
  ball $B_{k,p}(R) = \{x \in \mathbb{R}^k : \|x\|_p \le R\}$ equals
  $$\frac{d}{dR} V_{k,p}(R) = \frac{k [2\Gamma(1 + 1/p)]^k}{\Gamma(1 + k/p)} R^{k-1}.$$
- **Note**: The derivative $\frac{d}{dR} V_{k,p}(R)$ is the $p$-norm Minkowski boundary
  content (radial rate of change of Lebesgue volume), which is the quantity needed for radial
  layer-cake integration. For $k \ge 2$ and $p \neq 2$, it does not agree with the $(k-1)$-dimensional
  Euclidean Hausdorff measure $\mathcal{H}^{k-1}(\partial B_{k,p}(R))$ on $\mathbb{R}^k$.
- **Formal witness**: `Papers.arxiv_2510_06032.pNormSurface_euclidean_counterexample`
  (`Papers/arxiv_2510_06032/Defs.lean`) proves for $k = 2$, $p = 1$, and $R = 1$ that the
  $1$-dimensional Euclidean Hausdorff measure of $\{x \in \mathbb{R}^2 : |x_0| + |x_1| = 1\}$ is
  strictly unequal to `pNormSurfaceArea 2 1 1 = 4` (specifically $\mathcal{H}^1 \ge 4\sqrt{2} > 4$).
- **Resolution**: `Papers/arxiv_2510_06032/Defs.lean` formalizes `pNormSurfaceArea` as the exact
  radial derivative (`hasDerivAt_pNormBallVolume`) and Minkowski boundary limit
  (`tendsto_pNormBallVolume_minkowski`). All downstream packing and moment lower bounds use unit-cube
  volume packing and one-dimensional radial integration directly, requiring no Hausdorff surface
  measure identification.

### 2. Lemma `\ref{lem:pnorm}` (`main.tex:138-158`): Exact Finite-$n$ Equality vs. Asymptotic Equivalence

- **Source claim**: Let $A$ be the set of $2^n$ integer lattice points in $\mathbb{Z}^k$ closest to
  the origin in $\|\cdot\|_p$, and let $R$ be the minimal radius of an origin-centered $p$-norm ball
  containing $A$. Lemma `\ref{lem:pnorm}` states the exact identity
  $$\sum_{s \in A} \|s\|_p^p = 2^n \cdot \frac{k}{k+p} \cdot R^p.$$
- **Note**: For finite $n$, lattice discretization prevents this exact equality from holding
  in general (the proof replaces the discrete lattice sum over $A$ by a continuous integral over a
  ball of volume $2^n$).
- **Formal witnesses** (`Papers/arxiv_2510_06032/ClosestLattice.lean`):
  - `Papers.arxiv_2510_06032.exists_isClosestLatticePoints_and_enclosingRadius`: proves that for
    every `k > 0`, `n`, and `p > 0`, a closest `2^n`-point lattice subset `A` and its minimal
    enclosing radius `R` jointly exist (confirming non-vacuity of the disproof hypotheses).
  - `Papers.arxiv_2510_06032.lem_pnorm_counterexample_k1_p3_n1`: for $k = 1$, $p = 3$, and
    $n = 1$, any `IsClosestLatticePoints 1 1 3 A` with minimal enclosing radius
    `IsEnclosingRadius 1 3 A R` satisfies $\sum_{s \in A} \|s\|_3^3 = 1 \neq \frac{1}{2} = 2^1 \cdot \frac{1}{1+3} R^3$.
  - `Papers.arxiv_2510_06032.lem_pnorm_counterexample_k2_p1_n2`: for $k = 2$, $p = 1$, and
    $n = 2$, any `IsClosestLatticePoints 2 2 1 A` with minimal enclosing radius
    `IsEnclosingRadius 2 1 A R` satisfies $\sum_{s \in A} \|s\|_1^1 = 3 \neq \frac{8}{3} = 2^2 \cdot \frac{2}{2+1} R^1$.
- **Formalization**:
  - `Papers.arxiv_2510_06032.closest_lattice_moment_tendsto_one`
    (`Papers/arxiv_2510_06032/ClosestLattice.lean`) proves the asymptotic form of Lemma
    `\ref{lem:pnorm}` for every $k > 0$ and $p \ge 1$:
    $$\frac{\sum_{s \in A_n} \|s\|_p^p}{2^n \cdot \frac{k}{k+p} \cdot R_n^p} \to 1 \quad (n \to \infty).$$
  - For the downstream applications to Theorems `\ref{thm:first}`, `\ref{thm:third}`, and
    `\ref{mainthe}`, `Papers.arxiv_2510_06032.shifted_lattice_moment_lower_bound` and
    `Papers.arxiv_2510_06032.expectation_pNormVec_rpow_ge`
    (`Papers/arxiv_2510_06032/LatticeMoments.lean`) establish the $(1 - \varepsilon)$ asymptotic lower
    bound directly over arbitrary $2^n$-point subsets of any shifted lattice $\mathbb{Z}^k - c$.

### 3. Remark `[Theorem \ref{mainthe}]` and Figure 1 (`main.tex:247-263`, `comparison.png`): Optimality on $4 < k \le 6$

- **Source claim**: Remark `[Theorem \ref{mainthe}]` (`main.tex:247-256`) and Figure 1
  (`comparison.png`, `main.tex:258-263`) assert that among the first-moment bound
  (Theorem `\ref{thm:first}`), third-moment bound (Theorem `\ref{thm:third}`), and variance bound
  (Costa–Dalai–Della Fiore), the third-moment bound yields the largest lower-bound constant for
  $4 < k \le 6$.
- **Note**: For both integer dimensions in $(4, 6]$, namely $k = 5$ and $k = 6$, the exact
  third-moment constant `thirdMomentConst k` from Theorem `\ref{thm:third}` (`main.tex:208-212`) is
  strictly smaller than both the first-moment constant `firstMomentConst k` and the variance constant
  `varianceConst k`:
  - At $k = 5$: $C_3(5) < C_2(5) < C_1(5)$ (so the first-moment constant is strictly largest).
  - At $k = 6$: $C_3(6) < C_1(6) < C_2(6)$ (so the variance constant is strictly largest).
- **Formal witnesses** (`Papers/arxiv_2510_06032/MainTheorem.lean`):
  - `Papers.arxiv_2510_06032.thirdMomentConst_lt_varianceConst_five` ($C_3(5) < C_2(5)$)
  - `Papers.arxiv_2510_06032.varianceConst_lt_firstMomentConst_five` ($C_2(5) < C_1(5)$)
  - `Papers.arxiv_2510_06032.thirdMomentConst_lt_firstMomentConst_six` ($C_3(6) < C_1(6)$)
  - `Papers.arxiv_2510_06032.firstMomentConst_lt_varianceConst_six` ($C_1(6) < C_2(6)$)
- **Impact on Theorem `\ref{mainthe}`**: Theorem `\ref{mainthe}` (`main.tex:65-83`, formalized as
  `main_theorem_bound` and `main_theorem_min_bound`) itself remains completely valid as a lower
  bound for every $k > 0$, since a smaller positive constant on $4 < k \le 6$ still yields a valid
  lower bound; only the optimality claim in the remark and Figure 1 does not hold at $k = 5, 6$.

## Source & Attribution

- **Title**: *A Generalisation on Erdős Distinct Subset Sums Problem*
- **Author(s)**: Zijie Gu
- **Copyright**: Copyright © 2025 Zijie Gu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.06032 (`arXiv:2510.06032v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [Papers/arxiv_2510_06032.lean](Papers/arxiv_2510_06032/): Entrypoint re-exporting all modules of the
  formalization.
- [Defs.lean](Papers/arxiv_2510_06032/Defs.lean): Definition 1.1 (`IsBoundedDistinctSubsetSum`,
  `minDistinctSubsetSumBound`), Section 2 centered $\pm 1/2$ conversion (`uniformSignMeasure`,
  `subsetSumShiftVec`, `injective_subsetSumShiftVec`, `subsetSumShiftVec_mem_shiftedLattice`),
  canonical `PiLp` $p$-normed space (`pNormSpace`, `pNormVec`, `pNormBall`), Proposition
  `\ref{thm:pnorm-volume}` (`volume_pNormBall`), and Proposition `\ref{thm:pnorm-surface}`
  (`hasDerivAt_pNormBallVolume`, `tendsto_pNormBallVolume_minkowski`, plus
  `pNormSurface_euclidean_counterexample`).
- [LatticeMoments.lean](Papers/arxiv_2510_06032/LatticeMoments.lean): Unit-cube packing (`unitCubeAt`,
  `card_shiftedLattice_inter_pNormBall_le`), layer-cake lower bound (`sum_rpow_ge_integral_packing`),
  and the general $p \ge 1$ statistical bridge lower bound (`shifted_lattice_moment_lower_bound`,
  `expectation_pNormVec_rpow_ge`).
- [ClosestLattice.lean](Papers/arxiv_2510_06032/ClosestLattice.lean): Formalization of closest lattice point sets and
  minimal enclosing radii (`IsClosestLatticePoints`, `IsEnclosingRadius`,
  `exists_isClosestLatticePoints_and_enclosingRadius`), finite-$n$ disproofs of literal Lemma
  `\ref{lem:pnorm}` (`lem_pnorm_counterexample_k1_p3_n1`, `lem_pnorm_counterexample_k2_p1_n2`),
  covering lower bound (`card_int_inter_pNormBall_ge`), radius sandwich (`enclosingRadius_bounds`),
  and the sharp asymptotic repair `closest_lattice_moment_tendsto_one`.
- [CoordinateMoments.lean](Papers/arxiv_2510_06032/CoordinateMoments.lean): Coordinatewise convexity on $[0, M]^n$ and Jensen
  subset monotonicity giving the general $p \ge 1$ statistical bridge upper bound
  (`expectation_abs_subset_sign_sum_rpow_le`, `expectation_abs_weighted_sign_sum_rpow_le`,
  `expectation_pNormVec_rpow_le`, `sum_abs_sign_sum_rpow_eq_binom`).
- [FirstMoment.lean](Papers/arxiv_2510_06032/FirstMoment.lean): Exact first-moment telescoping identity
  (`sum_choose_abs_sub_half`, `expectation_abs_sign_sum_eq`), monotonicity in $n$
  (`choose_mid_div_two_pow_mono`), non-asymptotic and Wallis asymptotic upper bounds
  (`expectation_pNormVec_one_le`, `expectation_abs_sign_sum_asymp_le`), and Theorem
  `\ref{thm:first}` (`firstMomentConst`, `first_moment_bound`, `first_moment_min_bound`).
- [ThirdMoment.lean](Papers/arxiv_2510_06032/ThirdMoment.lean): Exact cubic telescoping binomial identities
  (`sum_choose_mul_sub_two_mul_cube`, `sum_choose_abs_sub_half_cube_even`,
  `sum_choose_abs_sub_half_cube_odd`), parity-split exact third moments and upper bounds
  (`expectation_abs_sign_sum_cube_even`, `expectation_abs_sign_sum_cube_odd`,
  `expectation_pNormVec_three_le`), Wallis asymptotic upper bound
  (`expectation_abs_sign_sum_cube_asymp_le`), and Theorem `\ref{thm:third}` (`thirdMomentConst`,
  `third_moment_bound`, `third_moment_min_bound`).
- [MainTheorem.lean](Papers/arxiv_2510_06032/MainTheorem.lean): Unconditional proof of the $p = 2$ Costa–Dalai–Della Fiore
  variance lower bound (`expectation_abs_sign_sum_sq_eq`, `varianceConst`, `variance_bound`,
  `variance_min_bound`), Theorem `\ref{mainthe}` (`mainBoundConst`, `main_theorem_bound`,
  `main_theorem_min_bound`), non-vacuity witnesses (`isBoundedDistinctSubsetSum_nonvacuous`,
  `witness_2d_isBoundedDistinctSubsetSum`, `minDistinctSubsetSumBound_2_2_le`), and exact constant
  comparisons at $k = 5, 6$ (`thirdMomentConst_lt_varianceConst_five`,
  `varianceConst_lt_firstMomentConst_five`, `thirdMomentConst_lt_firstMomentConst_six`,
  `firstMomentConst_lt_varianceConst_six`).

## Source Scope Notes

- Section 5 (`main.tex:265-276`, *"Open Problems and Future Directions"*) poses three open questions
  and makes no theorem claims.
- Section 6 (`main.tex:278-281`, *"Comment"*) is a prose summary of Sections 1–4.
- Figure 1 (`comparison.png`, `main.tex:258-263`) illustrates the
  method comparison discussed in Remark `[Theorem \ref{mainthe}]`; see `## Formalization Notes` §3.

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
```
