# Formalization of *Proximal Operators of Sorted Nonconvex Penalties* (`arXiv:2506.15315v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, and boundary analyses of Anne
Gagneux, Mathurin Massias, and Emmanuel Soubies, *Proximal Operators of Sorted Nonconvex Penalties*
(`arXiv:2506.15315v1`, source file `TSP_clean.tex`).

## Formalization Notes

Recorded below are discrepancies observed when formalizing compiled claims of Anne Gagneux,
Mathurin Massias, and Emmanuel Soubies, *Proximal Operators of Sorted Nonconvex Penalties*
(`arXiv:2506.15315v1`, `TSP_clean.tex`). Every entry is paired
with a compiled counterexample on genuine carriers satisfying all standing hypotheses of the paper
and a sharp amended statement.

### 1. Set equality in Proposition `\label{prop:prox_cone}` (`TSP_clean.tex`, lines 719–737)

- **Source claim**: For any `y ∈ \gK_p^+` (`y_1 ≥ ⋯ ≥ y_p ≥ 0`),
  `\prox_{\eta \Psi}(y) = \argmin_{x ∈ \gK_p^+} P_{\eta \psi}(x; y)`.
- **Observation**: Proposition `\label{prop:mono}` (`TSP_clean.tex`, line 1918) only constrains
  `p_i ≤ p_j` when `x_i < x_j`. When `y ∈ \gK_p^+` has tied entries (`y_i = y_j` for some
  `i < j`), permuting the tied entries of a minimizer yields another point in
  `\prox_{\eta \Psi}(y)` that lies outside `\gK_p^+`, breaking full set equality.
- **Counterexample**: [`prox_cone_tie_errata_counterexample`](Papers/arxiv_2506_15315/ConcaveWeights.lean) constructs
  `p = 3`, `ψ(z; λ) = λ z^{1/2}`, `lam = (2, 2, 1)` (strictly decreasing), and
  `y = (c, c, 0) ∈ \gK_3^+` at `c = T(2)` where `(0, x^*, 0) ∈ \prox_\Psi(y) \setminus \gK_3^+`.
- **Formalized statement**: [`proxMapReal_sortedPenalty_inter_cone`](Papers/arxiv_2506_15315/Basic.lean) proves the exact
  intersection identity `\prox_{\eta \Psi}(y) ∩ \gK_p^+ = \argmin_{x ∈ \gK_p^+} P_{\eta \psi}(x; y)`,
  [`exists_mem_cone_of_mem_proxMapReal`](Papers/arxiv_2506_15315/Basic.lean) shows sorting the magnitudes of any proximal
  point yields a constrained minimizer, and
  [`proxMapReal_sortedPenalty_eq_argmin_cone_of_strictAnti`](Papers/arxiv_2506_15315/Basic.lean) recovers full set
  equality when `y` is strictly decreasing.

### 2. Sorted MCP breakpoint inequalities (`\label{ex:smcp}`, `TSP_clean.tex`, lines 849–868)

- **Source claim**: In Example `\label{ex:smcp}`, with
  `v_i := [|B| \gamma - \eta(i - q + 1)] \lambda_i + \eta \sum_{j=q}^i \lambda_j`, the active
  interval condition for `\chi(B)` is written `|B| v_{i+1} ≤ \bar y_B < |B| v_i` with terminal
  convention `v_{r+1} = 0` (and `\sum_{j=q}^i \lambda_i` in the numerator of `\chi(B)`).
- **Observation**: Setting `f_B(\gamma \lambda_i) = 0` yields
  `\eta f_B(\gamma \lambda_i) = v_i - |B| \bar y_B`, so the block-size factor `|B|` multiplies
  `\bar y_B` rather than `v_i` and `v_{i+1}`: the active interval is `v_{i+1} ≤ |B| \bar y_B < v_i`.
  Moreover, the zero-threshold occurs at `\eta f_B(0) = \eta \sum_{j=q}^r \lambda_j - |B| \bar y_B = 0`,
  corresponding to terminal breakpoint `v_{r+1} = \eta \sum_{j=q}^r \lambda_j` rather than `0`.
- **Counterexample**: [`mcp_breakpoint_errata_counterexample`](Papers/arxiv_2506_15315/WeaklyConvexExamples.lean) checks
  `p = 2`, `B = {0, 1}` (`|B| = 2`), `\gamma = 2`, `\eta = 1`, `lam = (2, 1)`, and
  `y = (3, 2) ∈ \gK_2^+`: here `v_1 = 5 ≤ |B| \bar y_B = 5 < v_0 = 8` and `\chi(B) = 2`, whereas
  the literal condition `|B| v_1 = 10 ≤ \bar y_B = 5/2` fails.
- **Formalized statement**: [`mcpBlockDeriv_eq_zero_iff_on_interval`](Papers/arxiv_2506_15315/WeaklyConvexExamples.lean),
  [`weakChi_mcpKernel_eq_of_breakpoint_interval`](Papers/arxiv_2506_15315/WeaklyConvexExamples.lean), and
  [`weakChi_mcpKernel_eq_of_lt_last_breakpoint`](Papers/arxiv_2506_15315/WeaklyConvexExamples.lean) establish the sharp
  breakpoint classification.

### 3. Scalar variation boundary and log-sum `\tau(\lambda)` (`\label{prop:variation_scalar}`, `TSP_clean.tex`, lines 982–1050)

- **Source claims**:
  1. `\label{prop:variation_scalar}` (ii) states that `0` and `\rho^+(y; \lambda)` are both local
     minimizers for `\tau(\lambda) ≤ y ≤ \lambda \psi_0'(0)`, that `\rho^+(y; \lambda)` is the
     unique minimizer for `y ≥ \lambda \psi_0'(0)`, and writes `\rho^+(y; \lambda) ≥ m(\lambda) > 0`.
  2. Section IV-A Log-sum example (`TSP_clean.tex`, line 1042) states
     `\tau(\lambda) = \min(2 \sqrt{\lambda} - \varepsilon, \lambda / \varepsilon)`.
- **Observation**:
  1. At `y = \tau(\lambda)` with `m(\lambda) > 0`, `m(\lambda)` is a horizontal inflection point
     where `F` is strictly increasing on `[0, ∞)`, so `0` is the unique local minimizer of `F`.
  2. When `\psi_0'(0^+) < ∞` and `\tau(\lambda) < \lambda \psi_0'(0^+)` (so `m(\lambda) > 0`), at
     `y = \lambda \psi_0'(0^+)` we have `F'(0^+) = 0` and `F'' < 0` on `(0, m(\lambda)]`, so `F`
     strictly decreases on `[0, m(\lambda)]` and `0` is not a local minimizer.
  3. Whenever `0 < \lambda ≤ \varepsilon^2` for log-sum, `m(\lambda) = max(\sqrt{\lambda} - \varepsilon, 0) = 0`,
     while `2\sqrt{\lambda} - \varepsilon ≤ \lambda/\varepsilon` holds for all `\lambda, \varepsilon > 0`
     (since `(\sqrt{\lambda} - \varepsilon)^2 ≥ 0`). The actual local-minimizer threshold for
     log-sum is `\tau(\lambda) = 2\sqrt{\lambda} - \varepsilon` when `\lambda > \varepsilon^2`,
     and `\tau(\lambda) = \lambda / \varepsilon` when `0 < \lambda ≤ \varepsilon^2`.
- **Counterexamples**: [`localMin_at_localThreshold_errata_counterexample`](Papers/arxiv_2506_15315/ConcaveWeights.lean)
  (`lqKernel (1/2)`, `λ = 1`, `y = \tau(1)`),
  [`localMin_at_derivZeroLim_errata_counterexample`](Papers/arxiv_2506_15315/ConcaveWeights.lean) (`logSumKernel 1`,
  `λ = 4`, `y = 4 = λ \psi_0'(0^+)`), and [`logSum_localThreshold_min_errata_counterexample`](Papers/arxiv_2506_15315/ConcaveWeights.lean)
  (`logSumKernel 1`, `λ = 1/4 < 1`, where `\tau(1/4) = 1/4 ≠ 0 = min(2√(1/4) - 1, 1/4)`).
- **Amended statements**: [`isLocalMinOn_scalarProxObj_iff`](Papers/arxiv_2506_15315/ScalarNonconvex.lean) (strict `<` on
  `y < \lambda \psi_0'(0^+)` and `\tau(\lambda) < y`), [`inflectionPoint_logSumKernel`](Papers/arxiv_2506_15315/ScalarExamples.lean),
  and [`localThreshold_logSumKernel`](Papers/arxiv_2506_15315/ScalarExamples.lean).

### 4. Sufficiency in Theorem `\label{theorem:ell_q_local}` (`TSP_clean.tex`, lines 1153–1179)

- **Source claim**: Theorem `\label{theorem:ell_q_local}` asserts `u ∈ \gL_p` iff on each maximal
  block `B = \intervalle{q}{r}` of `u`, (i) `u_B ∈ {\chi(B), 0}` and (ii) when `u_B = \chi(B)`,
  for all `j ∈ \intervalle{q}{r-1}` either (10) `\chi(\intervalle{q}{j}) ≤ \chi(B) ≤ \chi(\intervalle{j+1}{r})`
  or (11) `\chi(\intervalle{q}{j}) ≥ \chi(\intervalle{j+1}{r}) ≥ \chi(B)` (followed by a *"Moreover"*
  monotonicity clause on `F_{q:j}` and `F_{j+1:r}`).
- **Observation**:
  1. On a maximal zero block (`\chi(B) = 0`), (11) alone (`\chi(\intervalle{q}{j}) ≥ \chi(\intervalle{j+1}{r}) ≥ 0`)
     can hold even when `0` is not a local minimizer of a prefix objective `F_{q:j}` (as noted in
     the proof on `TSP_clean.tex`, line 2143: `0` must lie on an increasing part of every
     sub-function over the last block).
  2. On a positive maximal block (`\chi(B) > 0`), (10) or (11) without the *"Moreover"* monotonicity
     clause admits degenerate ties `\chi(\intervalle{q}{j}) = \chi(\intervalle{j+1}{r}) = \chi(B)`
     where `\chi(B) < m(\bar \lambda_{q:j})` is a strict local maximum of `F_{q:j}` rather than a
     point on an increasing branch.
- **Counterexamples**: [`zero_block_not_localMinSet_logSum_counterexample`](Papers/arxiv_2506_15315/LocalMinimizers.lean)
  (`logSumKernel 1`, `p = 2`, `lam = (2, 1)`, `y = (5/2, 0)`, `u = (0, 0)`) and
  [`degenerate_tie_not_localMinSet_lq_counterexample`](Papers/arxiv_2506_15315/LocalMinimizers.lean) (`lqKernel (1/2)`,
  `p = 4`, `lam = (9, 1, 1, 1)`, `y = (11/2, 3/2, 3/2, 3/2)`, `u = (1, 1, 1, 1)`).
- **Formalized statement**: [`IsLocalMinMaximalBlock`](Papers/arxiv_2506_15315/LocalMinimizers.lean) and
  [`mem_localMinSet_iff`](Papers/arxiv_2506_15315/LocalMinimizers.lean) require `0` to be a local minimizer of every prefix
  `F_{q:j}` on maximal zero blocks and include the split monotonicity condition for positive
  maximal blocks (`pavAlgo` satisfies both via [`pavSplitInv_implies_strictMono_strictAnti`](Papers/arxiv_2506_15315/LocalMinimizers.lean)).

### 5. Nonnegativity of `\tau` at `x^* = 0` in Appendix A (`\label{app:details_clustering}`, `TSP_clean.tex`, lines 1601–1604)

- **Source claim**: For every solution `x^*` of `\min_x g(x) + \Psi(x)`, there exists `\tau > 0`
  such that `x^*` solves `\min_x g(x)` subject to `\Psi(x) ≤ \tau`.
- **Observation**: If `x^* = 0` minimizes `g + \Psi` with `\Psi(0) = 0`, while `0` does not
  unconditionally minimize `g`, then for any `\tau > 0` the ball `{\Psi ≤ \tau}` contains small
  perturbations with strictly smaller `g` value; the sharp condition is `\tau ≥ 0` (taking `\tau = \Psi(x^*)`).
- **Counterexample**: [`penalized_to_constrained_pos_tau_counterexample`](Papers/arxiv_2506_15315/ConcaveWeights.lean)
  (`p = 2`, `lam = (2, 1)`, SLOPE penalty `\Psi`, smooth convex `g(x) = -x_0`).
- **Formalized statement**: [`exists_nonneg_constrainedOpt_of_isMinOn_penalized`](Papers/arxiv_2506_15315/Basic.lean) proves
  existence of `\tau ≥ 0` (namely `\tau = \Psi(x^*)`).

## Source & Attribution

- **Title**: *Proximal Operators of Sorted Nonconvex Penalties*
- **Author(s)**: Anne Gagneux, Mathurin Massias, Emmanuel Soubies
- **Copyright**: Copyright © 2025 Anne Gagneux, Mathurin Massias, Emmanuel Soubies (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.15315 (`arXiv:2506.15315v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All definitions, theorems, lemmas, propositions, and algorithms from Sections I–IV and the
corresponding Appendices of `arXiv:2506.15315v1` (`TSP_clean.tex`) are formalized in Lean 4
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`
and zero custom axioms. All declarations live strictly inside `namespace Papers.arxiv_2506_15315`
over canonical shared carriers (`EuclideanSpace ℝ (Fin p)`, `TauCeti.moreauYosidaResolvent`,
`TauCeti.decSort`, `NonsmoothOptimization.IsWeaklyConvexOn`, and `Tuple.sortDesc`).

Experimental/empirical benchmarks and figures (the synthetic MM vs. proximal gradient experiments
in Section III-B / Appendix `appendix:mm`, numerical experiments in Section V, and empirical
sampling/SLSQP benchmarks in Appendix `appendix:expe_limits`) are empirical evaluations rather than
mathematical theorems and are outside the formal theorem-proving scope; the 2D structural
counterexample illustrating Figure 4 is proved constructively in
`DecomposedPAV.lean`. Boundary and hypothesis-precision adjustments to compiled statements are
documented with compiling genuine-carrier counterexamples in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2506_15315.lean`](Papers/arxiv_2506_15315/): Umbrella module importing all twelve
  paper modules.
- [`Basic.lean`](Papers/arxiv_2506_15315/Basic.lean) (Sections I, II-A, Appendices A, F): SLOPE and general sorted penalty
  kernels (`IsSortedWeights`, `IsSortedPenaltyKernel`, `sortedPenalty`), proximal map carrier
  (`proxMap`, `proxMapReal`), non-emptiness (`proxMap_nonempty`), sign/monotonicity reductions
  (`mem_proxMapReal_sign`, `mem_proxMapReal_mono`, `proxMapReal_sortedPenalty_eq_sign_perm`),
  isotonic cone reductions (`proxMapReal_sortedPenalty_inter_cone`,
  `exists_mem_cone_of_mem_proxMapReal`, `proxMapReal_sortedPenalty_eq_argmin_cone_of_strictAnti`),
  and the penalized-to-constrained reduction (`exists_nonneg_constrainedOpt_of_isMinOn_penalized`).
- [`PAV.lean`](Papers/arxiv_2506_15315/PAV.lean) (Section II-B, Appendices B, G): Contiguous index blocks (`Block`), maximal
  constant blocks (`IsMaximalBlock`, `maximalBlockOf`), split-monotonicity invariant
  (`HasPAVSplitInv`, `IsPoolBracketRule`), stack-based Pool Adjacent Violators algorithm
  (`pavInsert`, `pavStackAux`, `pavBlocks`, `pavAlgo`), PAV invariant preservation
  (`pavBlocks_hasPAVSplitInv`, `pavAlgo_maximal_block_split_bounds`), and `blockAvg` identities.
- [`WeaklyConvex.lean`](Papers/arxiv_2506_15315/WeaklyConvex.lean) (Section III): Weak convexity hypothesis
  (`IsWeaklyConvexPenalty`), strong convexity and coercivity of `unsortedProxObj` for stepsizes
  `0 < η < 1 / μ`, and existence/uniqueness of the proximal point
  (`existsUnique_mem_proxMapReal_of_weaklyConvex`,
  `proxMapReal_sortedPenalty_eq_argmin_cone_of_weaklyConvex`).
- [`WeaklyConvexPAV.lean`](Papers/arxiv_2506_15315/WeaklyConvexPAV.lean) (Section III-A): Block pooling operator
  `weakChi`, KKT and block-averaged scalar proximal characterizations (`weakChi_eq_avg_prox`,
  `weakChi_eq_separable_prox`), and PAV exactness (`pavAlgo_weakChi_mem_proxMapReal`,
  `proxMapReal_sortedPenalty_eq_sign_perm_pavAlgo_weakChi`).
- [`WeaklyConvexExamples.lean`](Papers/arxiv_2506_15315/WeaklyConvexExamples.lean) (Sections III-A, III-B): Sorted MCP
  (`mcpKernel`, DC decomposition `sortedPenalty_mcpKernel_dc_decomp`, MM majorization and descent
  `sortedPenalty_mcpKernel_mm_majorizes` / `sortedPenalty_mcpKernel_mm_descent`, active-prefix
  breakpoints `mcpBreakpoint`, piecewise closed form, and the `|B|`-factor formalization notes counterexample)
  and Sorted Log-Sum (`sortedLogSumKernel`, explicit quadratic-root formula
  `weakChi_sortedLogSumKernel`).
- [`ScalarNonconvex.lean`](Papers/arxiv_2506_15315/ScalarNonconvex.lean) (Section IV-A, Appendix C): Scalar nonconvex
  penalty hypothesis (`IsNonconvexScalarPenalty`), concavity-convexity inflection point
  `inflectionPoint`, strict concavity/convexity regions of `scalarProxObj`, thresholds
  `localThreshold` and `globalThreshold`, positive local minimizer branch `posLocalMin`, joint and
  marginal continuity and monotonicity (`continuousOn_posLocalMin`, `posLocalMin_strictMonoOn_y`,
  `posLocalMin_anti_lam`), and sharp local and global minimizer classifications
  (`isLocalMinOn_scalarProxObj_iff`, `scalarProxObj_at_most_two_localMin`,
  `isMinOn_scalarProxObj_zero_of_lt_globalThreshold`, `isMinOn_scalarProxObj_of_eq_globalThreshold`,
  `isMinOn_scalarProxObj_posLocalMin_of_gt_globalThreshold`).
- [`ScalarExamples.lean`](Papers/arxiv_2506_15315/ScalarExamples.lean) (Section IV-A): Explicit verification of
  `IsNonconvexScalarPenalty` and closed-form thresholds/minimizers for `lqKernel` (`0 < q < 1`)
  and `logSumKernel` (`ε > 0`).
- [`NonconvexPooling.lean`](Papers/arxiv_2506_15315/NonconvexPooling.lean) (Section IV-B, Appendix G): Separable kernel
  bridge (`separableKernel`), nonconvex isotonic problem `(P_p)` (`nonconvProxObj`, `localMinSet`,
  `globalMinSet`), block objective `blockNonconvObj`, largest-local-minimizer pooling rule
  `nonconvChi`, and block-merging bounds (`nonconvChi_merge_bracket`, `nonconvChi_merge_le_max`,
  `isPoolBracketRule_nonconvChi`).
- [`LocalMinimizers.lean`](Papers/arxiv_2506_15315/LocalMinimizers.lean) (Section IV-B, Appendix G): Necessary and
  sufficient maximal-block characterization of local minimizers (`IsLocalMinMaximalBlock`,
  `mem_localMinSet_iff`), local optimality of PAV outputs (`pavSplitInv_implies_strictMono_strictAnti`,
  `pavAlgo_nonconvChi_mem_localMinSet`), and boundary counterexamples for `\label{theorem:ell_q_local}`.
- [`ConcaveWeights.lean`](Papers/arxiv_2506_15315/ConcaveWeights.lean) (Section IV-C): Global-minimizer weight regime
  (`IsGlobalMinWeightRegime`), prefix stability, verification for sorted `lqKernel` under concave
  weights (`isGlobalMinWeightRegime_lqKernel_of_concaveOn_Icc`,
  `isGlobalMinWeightRegime_lqKernel_oscarWeights`,
  `isGlobalMinWeightRegime_lqKernel_powerConcaveWeights`), and boundary counterexamples for
  `\label{prop:prox_cone}`, and `\label{prop:variation_scalar}`.
- [`GlobalCandidates.lean`](Papers/arxiv_2506_15315/GlobalCandidates.lean) (Section IV-C, Appendix G): Block-merging
  exclusion (`not_nonconvChi_gt_and_ge_of_isMinOn`, `not_merging_strict_chain`), necessary
  conditions on global minimizers (`IsFeasibleLastBlockStart`, `optimalLastBlockStart`,
  `globalCandidateSet`, `globalMinSet_subset_globalCandidateSet`), and exact last-block recovery
  by PAV (`pavBlocks_getLast_lo_eq_optimalLastBlockStart`, `pavAlgo_correct_last_block`,
  `pavAlgo_correct_last_block_of_mem_globalMinSet`).
- [`DecomposedPAV.lean`](Papers/arxiv_2506_15315/DecomposedPAV.lean) (Section IV-C, Figure 4): Sequential D-PAV algorithm
  (`dpavPrefixCandidate`, `dpavCandidateFinset`, `dpavCone`, `dpavAlgo`), objective dominance over
  `0` and `pavAlgo`, exact global optimality in dimension `p = 2` (`dpavCone_mem_globalMinSet_dim_two`,
  `dpavAlgo_mem_proxMapReal_dim_two`), and explicit 2D sorted-$\ell_{1/2}$ OSCAR suboptimality
  witness for `pavAlgo` vs. global optimality of `dpavCone`
  (`exists_lq_oscar_pavAlgo_suboptimal_dpavCone_globalMin_dim_two`).
