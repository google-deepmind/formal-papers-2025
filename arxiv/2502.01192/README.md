# Sparsity-driven Aggregation of Mixed Integer Programs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Liding Xu, Gioni Mexi, and Ksenia Bestuzheva, *"Sparsity-driven Aggregation of Mixed Integer Programs"* (`arXiv:2502.01192`).

## Formalization Notes

All source citations refer to `lipics-v2021-sample-article.tex` (`arXiv:2502.01192`, Liding Xu, Gioni Mexi, and Ksenia Bestuzheva, *Sparsity-driven Aggregation of Mixed Integer Programs*, publication date `2025-02-03`). All counterexamples and amended statements below are formalized and verified in [`Errata.lean`](Papers/arxiv_2502_01192/Errata.lean) and [`Algorithm.lean`](Papers/arxiv_2502_01192/Algorithm.lean).

### 1. Omitted Upper Bounds and Upper-Bound Integrality in c-MIR Knapsack Sets

- **Source location**: Section 2 (`\section{Notation and c-MIR cuts}`), `\eqref{eq.mks}` (line 354), `\eqref{eq.mks2}` (line 361), `\eqref{ineq.cmir}` (line 366), and line 373 (`lipics-v2021-sample-article.tex`, lines 351–374).
- **Note**:
  1. Equation `\eqref{eq.mks2}` defines the complemented single-row relaxation $X'$ over $(s, z) \in \mathbb{R}_+ \times \mathbb{Z}_+^q$ using complemented expressions $u_j - z_j$ ($j \in U$) without retaining the upper bounds $z_j \le u_j$ ($j \in U$), yet line 373 asserts that the c-MIR inequality `\eqref{ineq.cmir}` is valid for $X'$. Without $z_j \le u_j$ on $U$, the nonnegativity condition $u_j - z_j \ge 0$ needed by the MIR subadditive function fails.
  2. Equation `\eqref{eq.mks}` does not assume that the upper bounds $u_j$ are integers. Even when $(s, z) \in X \cap X'$ and $z_j \le u_j$, complementing a variable $j \in U$ with non-integral $u_j$ makes $u_j - z_j$ non-integral, so `\eqref{ineq.cmir}` can fail without rounding $u_j$ down to $\lfloor u_j \rfloor$.
- **Compiling Lean counterexamples** (`Papers.arxiv_2502_01192`):
  - [`erratum_complKnapsack_omits_upperBound`](Papers/arxiv_2502_01192/Errata.lean): exhibits a `Fin 1` instance ($a = (1/2)$, $u = (0)$, $b = 1/2$, $\delta = 1$, $T = \varnothing$, $U = \{0\}$, $s = 0$, $z = (1)$) satisfying $0 < \delta$, $(T, U)$ partitioning `[1]`, $s \ge 0$, $z \ge 0$, and $(s, z) \in X'$, for which the left-hand side of `\eqref{ineq.cmir}` equals $1$ while the right-hand side equals $0$.
  - [`erratum_mixedKnapsack_nonintegral_upperBound`](Papers/arxiv_2502_01192/Errata.lean): exhibits a `Fin 1` instance ($a = (1)$, $u = (1/2)$, $b = 0$, $\delta = 1$, $T = \varnothing$, $U = \{0\}$, $s = 0$, $z = (0)$) satisfying $(s, z) \in X$, $(s, z) \in X'$, and $z_0 \le u_0$, for which the unfloored c-MIR inequality `\eqref{ineq.cmir}` yields $-1/2 \le -1$.
- **Amended statements**:
  - [`erratum_complKnapsack_repaired`](Papers/arxiv_2502_01192/Errata.lean) / [`cmir_valid_complKnapsack`](Papers/arxiv_2502_01192/Defs.lean): requires $u : q \to \mathbb{Z}$ and $\forall j \in U,\ z_j \le u_j$ on $X'$.
  - [`erratum_mixedKnapsack_floor_repaired`](Papers/arxiv_2502_01192/Errata.lean) / [`cmir_valid_mixedKnapsack_floor`](Papers/arxiv_2502_01192/Defs.lean): for arbitrary real upper bounds $u : q \to \mathbb{R}$, replaces $u_j$ in the complementation and c-MIR cut with $\lfloor u_j \rfloor$, which is equivalent on $X$ since $z_j \in \mathbb{Z}$.

### 2. Iterative Reweighting Rule Zeroing Already-Eliminated Coordinates

- **Source location**: Section 5 (`\section{An Optimization-Driven Aggregation Algorithm}`), `\eqref{lp.iter}` (lines 607–610), `\eqref{eq.reweight}` (lines 616–623), and `\Cref{algo.lp}` line 644 (`lipics-v2021-sample-article.tex`, lines 600–652).
- **Note**: Equation `\eqref{lp.iter}` minimizes $\|W \lambda_{I'}^\top A_{I',J}\|_1 = \sum_{j \in J} w_j |a_j|$ where $w = (w_j)_{j \in J}$ weights bad variables $j \in J$ and $a_j = (\lambda_{I'}^\top A_{I',:})_j$. Equation `\eqref{eq.reweight}` writes
  $$w_i = \begin{cases} w_i / (\varepsilon + \lambda_i), & \lambda_i \ne 0, \\ 0, & \lambda_i = 0, \end{cases}$$
  which (i) uses row indices $i \in I'$ and factors $\lambda_i$ instead of bad-variable indices $j \in J$ and absolute surrogate coefficients $|a_j|$, and (ii) sets the updated weight to $0$ on zero entries instead of $w_j / (\varepsilon + |a_j|)$ as in Candès–Wakin–Boyd (2008). Assigning weight $0$ to a zero coordinate drops its $\ell_1$ penalty from `\eqref{lp.iter}`, allowing the next reweighted LP to reintroduce zeroed bad variables and strictly increase $\ell_0$-sparsity.
- **Compiling Lean counterexample** (`Papers.arxiv_2502_01192`):
  - [`reweightExA`](Papers/arxiv_2502_01192/Errata.lean) and [`reweightEx_assumptions`](Papers/arxiv_2502_01192/Errata.lean) construct a feasible $2 \times 3$ MILP instance (rows $(1, 0, 1)$ and $(-1, 1, -1)$, $b = (0, 0)$, $\tilde{x} = 0$, upper bounds $u = (2, 1, 2)$, all three variables bad with positive bound distances $(2, 1, 2)$, both rows useful, starting row $i_0 = 0$) whose Stage 1 lasso LP has the unique minimizer $\lambda_0 = (1, 1)$ with full active support `activeRows lam₀ = {0, 1}` and aggregated row $a_0 = (0, 1, 0)$ of $\ell_0$-sparsity $1$ and weighted cosparsity $1$.
  - [`erratum_reweight_zero_branch_increases_l0`](Papers/arxiv_2502_01192/Errata.lean) proves that for every $\varepsilon > 0$, applying the zero-at-zero rule [`paperZeroReweight`](Papers/arxiv_2502_01192/Errata.lean) at $a_0$ produces weights $(0, 1/(\varepsilon + 1), 0)$, under which Stage 2 on `activeRows lam₀ = {0, 1}` admits a minimizer and every minimizer $\lambda^*$ satisfies $\lambda^*_1 = 0$ and $\lambda^*_0 \ge 1$, yielding $(\lambda^*_0, 0, \lambda^*_0)$ of $\ell_0$-sparsity $2 > 1$ (and initial-weight cosparsity $4 > 1$).
- **Formalized statement**:
  - Using the Candès–Wakin–Boyd update [`cwbReweight`](Papers/arxiv_2502_01192/Algorithm.lean) (`w j / (ε + |a (.inl j)|)`), [`erratum_reweight_cwb_preserves_l0`](Papers/arxiv_2502_01192/Errata.lean) proves on the same Stage 2 active set `activeRows lam₀ = {0, 1}` that $\lambda_0 = (1, 1)$ remains the unique global minimizer preserving $\ell_0$-sparsity $1$ and weighted cosparsity $1$ for every $\varepsilon > 0$, and [`exists_lpAggrTrace`](Papers/arxiv_2502_01192/Algorithm.lean) establishes valid finite multi-round execution of Algorithm 3.

## Source & Attribution

- **Title**: *Sparsity-driven Aggregation of Mixed Integer Programs*
- **Author(s)**: Liding Xu, Gioni Mexi, Ksenia Bestuzheva
- **Copyright**: Copyright © 2025 Liding Xu, Gioni Mexi, and Ksenia Bestuzheva (retained under CC BY 4.0; source macro `\Copyright{CC-BY}`)
- **Source**: https://arxiv.org/abs/2502.01192 (`arXiv:2502.01192v2`, arXiv math.OC, publication date `2025-02-03`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithms, examples, and theorems are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and all paper-specific declarations placed inside `namespace Papers.arxiv_2502_01192`.

Scope boundaries relative to the source preprint (`lipics-v2021-sample-article.tex`, `arXiv:2502.01192`):

1. **Theoretical results (Sections 1–6)**: All mathematical models, cutting-plane validity theorems (CG, zero-half, mod-$k$, projected CG, MIR, c-MIR, and two-variable split cuts), bound distances and bound substitution, Marchand–Wolsey preprocessing and stepwise heuristic (`Algorithm 1`–`Algorithm 2`), `Example 1` and its failure analysis, cosparsity/lasso LP formulations and global LP attainment, extreme-point sparsity for equality-row splitting, unified normal-plus-bound aggregation, the two-stage LP aggregation algorithm (`Algorithm 3`), `Example 2` weight-perturbation stability, and Section 6 scaling-invariance, pure-ILP, and sparsity/ratio bounds are formalized.
2. **Empirical SCIP benchmarks (Section 6.2, Tables 1–2)**: The runtime, node-count, and average-sparsity measurements from SCIP runs on MIPLIB 2017 are empirical computational experiments rather than mathematical theorems; only the underlying structural properties (starting-row positive-scale invariance, pure-ILP behavior, active-row nonzero upper bounds, and bad-column cardinality/ratio bounds) are formalized.
3. **Figure 1 (`bound-distance-example.png`)**: The image asset referenced at line 418 of `lipics-v2021-sample-article.tex` is not present in the staged source directory; the two-variable mixed-integer split-cut geometry and strict violation antitonicity explained in Section 3 are formalized directly from the compiled text.
4. **Statement discrepancies (`## Formalization Notes`)**: Two mathematical omissions/discrepancies identified during formalization (the omitted complemented upper bounds and upper-bound integrality hypotheses in Section 2, and the zero-at-zero iterative reweighting branch in Section 5) are refuted by Lean counterexamples and repaired in [`Errata.lean`](Papers/arxiv_2502_01192/Errata.lean) and [`Algorithm.lean`](Papers/arxiv_2502_01192/Algorithm.lean). Also note that Section 5 (`Example 2`, Eq. (16)) explicitly sets row slack penalties to zero directly to isolate the bad-variable $\ell_1$ objective.

## Section-to-Module Mapping

| Source section | Lean module | Key formalized items |
|:--- |:--- |:--- |
| Section 1 (`Introduction`) | [`Defs.lean`](Papers/arxiv_2502_01192/Defs.lean) | `milpUnrestrictedRegion`, `milpNonnegRegion`, `surrogate_valid_milpUnrestricted`, `cgCut_valid_pureInt`, `cgCut_valid_of_mem_cgClosure`, `IsZeroHalfFactor`, `zeroHalfCut_valid`, `IsModKFactor`, `modKCut_valid`, `projCgCut_valid_milpNonneg` |
| Section 2 (`Notation and c-MIR cuts`) | [`Defs.lean`](Papers/arxiv_2502_01192/Defs.lean), [`Errata.lean`](Papers/arxiv_2502_01192/Errata.lean) | `mirFun_eq_paper`, `mixedKnapsack_subset_complKnapsack`, `cmir_valid_complKnapsack`, `cmir_valid_mixedKnapsack_floor`, `mir_valid_mixedKnapsack`, `erratum_complKnapsack_omits_upperBound`, `erratum_mixedKnapsack_nonintegral_upperBound` |
| Section 3 (`The Marchand-Wolsey Heuristic`) | [`Defs.lean`](Papers/arxiv_2502_01192/Defs.lean), [`MarchandWolsey.lean`](Papers/arxiv_2502_01192/MarchandWolsey.lean) | `boundRegion`, `boundDist`, `badVars`, `usefulRows`, `boundSubst_sound_nonneg`, `cmir_valid_after_boundSubst`, `mwPipeline_cmir_valid`, `twoVarSplit_valid`, `twoVarSplit_zeroSlack_pos_violation`, `twoVarSplit_cutoff_iff`, `prepBadVars`, `prepUsefulRows`, `MwState`, `runMw`, `MwInvariant`, `runMw_monotone`, `ex1_sol_aggrFactor`, `ex1_mw_trace_row0_row1`, `ex1_mw_always_fails` |
| Section 4 (`Cardinality Formulation`) | [`Defs.lean`](Papers/arxiv_2502_01192/Defs.lean), [`MarchandWolsey.lean`](Papers/arxiv_2502_01192/MarchandWolsey.lean) | `aggrSubmatrix`, `boundWeights`, `slackPenalties`, `cosparsityProb`, `regCosparsityProb`, `lassoProb`, `lifted_regCosparsity_eq`, `lifted_lasso_eq`, `lasso_attainment_of_feasible`, `lasso_penalty_eq_surrogate_slack`, `lasso_eqRow_split_le`, `lasso_eqRow_split_lt`, `lassoEpigraphSet`, `mem_extremePoints_lassoEpigraph_eqRow_zero` |
| Section 5 (`Optimization-Driven Aggregation`) | [`Algorithm.lean`](Papers/arxiv_2502_01192/Algorithm.lean), [`Errata.lean`](Papers/arxiv_2502_01192/Errata.lean) | `UnifiedRow`, `unifiedMatrix`, `unifiedRhs`, `mem_milpNonnegRegion_unified_iff`, `boundSubst_neg_eq_unified_surrogate`, `unified_free_bound_multipliers_witness`, `activeRows`, `restrict_activeRows_equiv`, `badDensity`, `reweightedProb_attainment`, `cwbReweight`, `LpAggrTrace`, `exists_lpAggrTrace`, `ex2_sol_optimal_all_nonneg_weights`, `ex2_minimizer_eliminates_all_pos_weights`, `erratum_reweight_zero_branch_increases_l0`, `erratum_reweight_cwb_preserves_l0` |
| Section 6 (`Experimental Comparison`) | [`Algorithm.lean`](Papers/arxiv_2502_01192/Algorithm.lean) | `surrogate_pos_scale_invariant`, `boundSubst_smul`, `pureIlp_cosparsity_zero`, `activeRows_surrogate_nnz_le`, `badColsInAggr`, `totalBadColsInRows`, `badCols_ratio_mem_Icc` |
| Root export | [`../arxiv-2502.01192.lean`](Papers/arxiv_2502_01192/) | Re-exports `Defs`, `MarchandWolsey`, `Algorithm`, and `Errata` |

## Reusable Infrastructure Built Alongside This Formalization

This formalization builds directly on reusable mixed-integer rounding, split-cut, and sparse LP aggregation libraries in:

- `PaperLib.Optimization.IntegerProgramming.MixedIntegerRounding`: scalar `Optimization.mirFun`, mixed and complemented knapsack sets, c-MIR validity, two-variable split-cut reductions, and separation/sharpness witnesses.
- `PaperLib.Optimization.LinearProgramming.SparseAggregation`: surrogate row generation, `nnz`-based support sparsity bounds, weighted $\ell_0$ cosparsity and $\ell_1$ lasso aggregation objectives, unconditional LP attainment via epigraph strong duality, and equality-row splitting cancellation.
