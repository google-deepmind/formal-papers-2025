# Mixed-Integer Optimization for Loopless Flux Distributions in Metabolic Networks (`arXiv:2502.00807`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source
`loopless_fluxes_with_mixed_integer_optimization.tex` of
`arXiv:2502.00807` (`2025-05-12` staged revision; SEA 2025, LIPIcs Vol. 338, Art. 7; no
`arxiv_metadata.json` version number is present in the source archive).

### 1. Shared Flux-Bound Big-$M$ Constant Applied to Gibbs Energy Differences in `\label{ll-FBA (big-M)}`

- **Source location**: `arXiv:2502.00807`
  (`loopless_fluxes_with_mixed_integer_optimization.tex`, Section 3.1,
  lines 334–344).
- **Note**: In `\label{ll-FBA (big-M)}`, the same scalar constant $M$ is used both
  in the reaction flux constraints $-M(1 - a_i) \le v_i \le M a_i$ (line 339) and in the Gibbs free
  energy difference constraints
  $-M a_i + \epsilon(1 - a_i) \le \Delta^\mu_i \le -\epsilon a_i + M(1 - a_i)$ (line 338), with
  $\epsilon = 1$ and $M$ specified on line 343 as *"the maximal absolute value of the flux bounds
  $\mathbf{l}, \mathbf{u}$."* While $M_v = \max_j \max(|l_j|, |u_j|)$ (`fluxBoundBigM l u`) bounds
  every FBA-feasible reaction flux (`abs_le_fluxBoundBigM_of_isFBAFeasible`), thermodynamic driving
  forces $\boldsymbol{\Delta^\mu} = \mathbf{S}_{\mathcal{I}}^\intercal \boldsymbol{\mu}$ scale with
  $\epsilon$ and internal path length independently of $(\mathbf{l}, \mathbf{u})$: along an active
  forward series pathway of $L$ internal reactions ($v_i > 0$, forcing $\Delta^\mu_i \le -\epsilon$)
  paralleled by a single internal bypass reaction, Kirchhoff's second law forces
  $\Delta^\mu_{\mathrm{bypass}} \le -L \epsilon$, which violates $-M \le \Delta^\mu_{\mathrm{bypass}}$
  whenever $\max_j \max(|l_j|, |u_j|) < L \epsilon$.
- **Standing-assumption counterexample**: In `Papers/arxiv_2502_00807/Reformulations.lean`, the
  four-metabolite, six-reaction unimolecular pathway-with-bypass network `bypassExampleS` has all
  nonzero stoichiometric columns (`bypassExampleS_col_ne_zero`), four internal reactions
  `bypassExampleInternal`, flux bounds $\mathbf{l} = \mathbf{0}$ and $\mathbf{u} = \mathbf{2}$
  (`fluxBoundBigM = 2`), and $\epsilon = 1$. Its unique `ll-FBA` optimal flux distribution
  `bypassExampleFlux = (2, 2, 2, 0, 2, 2)` achieves objective value `6`
  (`isLooplessOptimal_bypassExampleFlux`, `eq_bypassExampleFlux_of_isLooplessOptimal`), whereas
  `bigMFluxSet` at $M = \mathrm{fluxBoundBigM} = 2$ excludes `bypassExampleFlux`
  (`bypassExampleFlux_notMem_bigMFluxSet_fluxBoundBigM`,
  `bigMFluxSet_fluxBoundBigM_ssubset_looplessFluxSet`) and attains maximum objective value `0`
  (`isBigMOptimal_zero_fluxBoundBigM`).
- **Amended formulation and scope impact**: Decoupling flux and thermodynamic bounds into
  $(M_v, M_\Delta)$ (`IsDecoupledBigMFeasible`, `decoupledBigMFluxSet`) with $M_v \ge
  \mathrm{fluxBoundBigM}(\mathbf{l}, \mathbf{u})$ and sufficiently large $M_\Delta$
  (`exists_thermodynamic_bigM_exact`, or $M_\Delta = 3$ on `bypassExampleS` in
  `decoupledBigMFluxSet_bypassExample_three_eq_looplessFluxSet`), or choosing a sufficiently large
  single constant `bigM` (`exists_unified_bigM_exact`, `bigMFluxSet_bypassExample_three_eq_looplessFluxSet`),
  recovers `looplessFluxSet` exactly. Notably, in the Combinatorial Benders' master problem `(MP)`
  of Section 3.2 (`CombinatorialBenders.lean`), $M$ bounds only fluxes $\mathbf{v}$ and **not**
  $\boldsymbol{\Delta^\mu}$, so $M = \mathrm{fluxBoundBigM}(\mathbf{l}, \mathbf{u})$ is already
  exact (`decomposedMasterBigMFluxSet_eq_looplessFluxSet`,
  `bypassExampleFlux_mem_decomposedMasterBigMFluxSet_fluxBoundBigM`).

### 2. Right-Hand Side Normalization Sign in the MIS Dual Linear Program `\label{eq:mis_lp}`

- **Source location**: `arXiv:2502.00807`
  (`loopless_fluxes_with_mixed_integer_optimization.tex`, Section 3.2,
  lines 418–429).
- **Note**: In the standard primal inequality form
  $\tilde{\mathbf{A}} \boldsymbol{\mu} \le \tilde{\mathbf{b}}$ (lines 407–420), every coordinate of
  $\tilde{\mathbf{b}}$ equals $-\epsilon$. In the associated MIS dual linear program
  `\eqref{eq:mis_lp}` (lines 424–429), $\boldsymbol{\lambda} \ge \mathbf{0}$ is paired with the
  normalization constraint $\tilde{\mathbf{b}}^\intercal \boldsymbol{\lambda} = 1$ (line 428). For
  any $\epsilon > 0$ (in particular $\epsilon = 1$, line 343) and $\boldsymbol{\lambda} \ge
  \mathbf{0}$, $\tilde{\mathbf{b}}^\intercal \boldsymbol{\lambda} = -\epsilon \sum_i \lambda_i \le 0
  < 1$, so the displayed constraint set is empty even when `(SP)` is infeasible.
- **Standing-assumption counterexample**: `not_exists_isPrintedMISDualFeasible_of_pos` and
  `not_exists_isPrintedMISDualFeasible_loopExample` in `Papers/arxiv_2502_00807/MISDuality.lean`
  prove that `IsPrintedMISDualFeasible` has no solution for any $\epsilon > 0$, in particular on the
  paper's five-reaction benchmark network `loopExampleS` at $\epsilon = 1$ and master indicator
  `loopExampleBadIndicator = (1, 1, 0)` where the thermodynamic subproblem is infeasible
  (`not_exists_isSubproblemFeasible_loopExample`).
- **Formalized statement**: Following the cited Gleeson–Ryan (1990) and Codato–Fischetti (2006)
  normalization $\tilde{\mathbf{b}}^\intercal \boldsymbol{\lambda} = -1$ (equivalently
  $\epsilon \sum_i \lambda_i = 1$), `IsMISDualFeasible` and `misDualPolyhedron` in `MISDuality.lean`
  establish exact Farkas infeasibility duality (`infeasible_subproblem_iff_misDualPolyhedron_nonempty`),
  compactness and vertex attainment (`exists_mem_extremePoints_isMaxOn_misDualPolyhedron`), and the
  bijection between extreme points of `misDualPolyhedron` and minimal infeasible subsystems
  (`bijOn_dualSupport_extremePoints_isMinimalInfeasibleSubsystem`).

### 3. Omitted Perspective Variable Bounds in the Displayed Disaggregated Convex Hull System

- **Source location**: `arXiv:2502.00807`
  (`loopless_fluxes_with_mixed_integer_optimization.tex`, Section 3.3, lines 449–460).
- **Note**: The displayed disaggregated hull system writes $y_i + y_{i + |\mathcal{I}|}
  = 1$, $v_i = v_{i_1} + v_{i_2}$, $\Delta^\mu_i = \Delta^\mu_{i_1} + \Delta^\mu_{i_2}$,
  $-v_{i_1} \le 0$, $v_{i_2} \le 0$, $\Delta^\mu_{i_1} \le -y_i$, and $-\Delta^\mu_{i_2} \le
  -y_{i + |\mathcal{I}|}$ without printing the Balas perspective upper/lower variable bounds linking
  $(v_{i_1}, \Delta^\mu_{i_1})$ to $y_i$ and $(v_{i_2}, \Delta^\mu_{i_2})$ to $y_{i + |\mathcal{I}|}$
  from both sides (which in bounded-variable disjunctive programming packages are generated from
  finite variable bounds on each disjunct). Without those perspective variable bounds, setting
  $y_i = 1$, $y_{i + |\mathcal{I}|} = 0$, $v_{i_1} = \max(v_i, 0)$, $v_{i_2} = \min(v_i, 0)$, and
  $\Delta^\mu_{i_1} = -1$, $\Delta^\mu_{i_2} = 1$ satisfies all displayed constraints for every
  FBA-feasible flux $\mathbf{v}$ with $\boldsymbol{\mu} = \mathbf{0}$.
- **Standing-assumption counterexample**: `printedHullFluxSet_eq_fbaFeasibleSet`,
  `loopExampleFBAOpt_mem_printedHull_and_notMem_loopless`, and
  `convexHull_unboundedForward_union_unboundedBackward` in `Papers/arxiv_2502_00807/ConvexHull.lean`
  prove that the flux projection `printedHullFluxSet` equals `fbaFeasibleSet` identically (admitting
  the cyclic FBA optimum `loopExampleFBAOpt = (10, 30, 30, -20, 10)` on `loopExampleS`) and that the
  convex hull of the unbounded single-reaction disjuncts in $\mathbb{R}^2$ is all of $\mathbb{R}^2$.
- **Formalized statement**: Including the Balas perspective variable bounds
  $0 \le v_{i_1} \le \max(u_i, 0)\,y_i$, $\min(l_i, 0)\,y_{i + |\mathcal{I}|} \le v_{i_2} \le 0$,
  $-M_\Delta y_i \le \Delta^\mu_{i_1} \le -\varepsilon y_i$, and
  $\varepsilon y_{i + |\mathcal{I}|} \le \Delta^\mu_{i_2} \le M_\Delta y_{i + |\mathcal{I}|}$
  (`IsBalasHullReaction`, `IsBalasHullMIPFeasible`) yields the exact disjunctive convex hull
  (`balasHullReactionSlice_eq_convexHull`), LP relaxation dominance over Big-$M$
  (`balasHullReactionSlice_subset_bigMReactionLPSet`, `balasHullNetworkLPSet_subset_bigMNetworkLPSet`),
  and exact MIP equivalence with `ll-FBA` for sufficiently large $M_\Delta$
  (`exists_isBalasHullMIPFeasible_iff_isLooplessFeasible`,
  `exists_MΔ_balasHullMIPFluxSet_eq_looplessFluxSet`).

## Source & Attribution

- **Title**: *Mixed-Integer Optimization for Loopless Flux Distributions in Metabolic Networks*
- **Author(s)**: Hannah Troppens, Mathieu Besançon, St. Elmo Wilken, and Sebastian Pokutta
- **Copyright**: Copyright © 2025 Hannah Troppens, Mathieu Besançon, St. Elmo Wilken, and Sebastian Pokutta (`\Copyright{Hannah Troppens, and Mathieu Besançon, and St.~Elmo Wilken, and Sebastian Pokutta}`, retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2502.00807](https://arxiv.org/abs/2502.00807) (`arXiv:2502.00807v2`, `2025-05-12` staged source `loopless_fluxes_with_mixed_integer_optimization.tex`; SEA 2025, LIPIcs Vol. 338, Art. 7; arXiv `math.OC`, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original work is provided "as-is" and "as-available", without warranties or conditions of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2502_00807.lean` and `Papers/arxiv_2502_00807/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from `arXiv:2502.00807`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

All mathematical formulations, equivalences, polyhedral and duality characterizations, cutting-plane decompositions, cut-selection operators, finite-termination guarantees, and worked metabolic network examples in `arXiv:2502.00807` (`loopless_fluxes_with_mixed_integer_optimization.tex`, Sections 1–5 and Appendix B.2) are formalized in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`; zero custom axioms, zero megatheorems, and zero unproven conjecture hypotheses):

1. **Flux Balance Analysis, Thermodynamic Loop Law, Worked Network, and Enzyme Extension (`LooplessFBA.lean`)**:
   - Classical FBA steady-state polytope $\mathbf{S}\mathbf{v} = \mathbf{0}$, $\mathbf{l} \le \mathbf{v} \le \mathbf{u}$, half-space polyhedron realization, compactness, and LP attainment.
   - Internal reaction submatrices $\mathbf{S}_{\mathcal{I}}$, internal loops, Kirchhoff's second law $\boldsymbol{\Delta^\mu} = \mathbf{S}_{\mathcal{I}}^\intercal \boldsymbol{\mu} \iff \mathbf{B}^\intercal \boldsymbol{\Delta^\mu} = \mathbf{0}$ for any basis $\mathbf{B}$ of $\mathrm{null}(\mathbf{S}_{\mathcal{I}})$, and the Noor–Lewis–Milo equivalence between strict-sign thermodynamic feasibility and absence of active internal loops.
   - $\varepsilon$-separated disjunctive `ll-FBA`, positive $\varepsilon$-scaling invariance, agreement with strict-sign `ll-FBA` when internal columns are nonzero, compactness, solvability, exact verification of the five-reaction benchmark network (`loopExampleS`, FBA optimum `40` with internal cycle `20` vs. loopless optimum `20`), and enzyme-constrained FBA (`ENZ`).
2. **Indicator and Big-$M$ Mixed-Integer Reformulations (`Reformulations.lean`)**:
   - Unconditional equivalence between indicator `ll-FBA` and disjunctive `ll-FBA`, flux-bound scalar `fluxBoundBigM`, single-constant and decoupled $(M_v, M_\Delta)$ Big-$M$ MIPs, global existence of exact finite Big-$M$ thresholds, benchmark exactness on `loopExampleS`, and the unimolecular pathway-with-bypass counterexample `bypassExampleS` at $M = \mathrm{fluxBoundBigM}(\mathbf{l}, \mathbf{u})$.
3. **Disjunctive Convex Hull Reformulation (`ConvexHull.lean`)**:
   - Analysis of the literal displayed disaggregated system without perspective bounds alongside the bounded Balas perspective hull formulation, proving single-reaction exact convex-hull equality, strict LP relaxation tightening over Big-$M$, and network-level MIP equivalence with `ll-FBA`.
4. **Thermodynamic Subproblem and Gleeson–Ryan MIS Duality (`MISDuality.lean`)**:
   - Parameterized thermodynamic subproblem `(SP)`, minimal infeasible subsystems (MIS), standard primal inequality form $\tilde{\mathbf{A}} \boldsymbol{\mu} \le \tilde{\mathbf{b}}$, Farkas infeasibility duality, compactness and extreme-point attainment on `misDualPolyhedron` under diversification weights `misSearchWeight`, and the Gleeson–Ryan bijection between extreme points of `misDualPolyhedron` and minimal infeasible subsystems.
5. **Combinatorial Benders' Decomposition, Cut Dominance, Cut Selection, and Total Solver (`CombinatorialBenders.lean`, `CombinatorialBendersSolver.lean`)**:
   - Indicator, Big-$M$, and combined master problem formulations `(MP)`, proving exact equivalence at $M = \mathrm{fluxBoundBigM}(\mathbf{l}, \mathbf{u})$ with zero thermodynamic $M_\Delta$ cutoff.
   - No-good cuts and Combinatorial Benders' MIS cuts, soundness, subset dominance on $[0, 1]^{|\mathcal{I}|}$, and exact binary hypercube exclusion count $2^{|\mathcal{I}| - |\mathcal{C}|}$.
   - Multi-cut `MIS p%` budgets (`misPercentBudget`), extreme-point MIS search (`computeMIS`), Appendix B.2 cut-selection rules (`selectDistinctCuts`, `selectSmallestCuts`, `selectDensityBoundedCuts`), iterate-level finite termination in at most $2^{|\mathcal{I}|}$ steps (`combinatorialBenders_finite_termination`), total well-founded recursive solver `combinatorialBendersSolve`, enzyme-constrained `ll-FBA` reduction, and end-to-end two-iteration and zero-cut traces on `loopExampleS`.

**Experimental boundary**: Empirical wall-clock runtime comparisons, geometric mean solve times, solver numerical tolerance behaviors, and model size tables in Section 4 (Tables 1–2, Figures 3–6) and Appendix A–B.1 (Tables 3–4, Figure 7) depend on external `Julia` / `SCIP` 9.0 / `HiGHS` 1.8.1 executions over external BiGG and yeast database files not included in the paper's LaTeX source, and are therefore outside the scope of mathematical formalization.

## Section-to-Module Mapping

| Paper Section (`loopless_fluxes_with_mixed_integer_optimization.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 Introduction (`\label{eq:FBA}`, internal loops, notation) | `Papers/arxiv_2502_00807/LooplessFBA.lean` | `IsFBAFeasible`, `fbaFeasibleSet`, `IsFBAOptimal`, `fbaFeasibleSet_eq_halfspacePolyhedron`, `exists_isFBAOptimal_of_nonempty`, `internalMatrix`, `IsInternalLoop`, `IsActiveInternalLoop` |
| §2 Loopless-FBA (`\label{eq:llfba_original}`, benchmark) | `Papers/arxiv_2502_00807/LooplessFBA.lean` | `kirchhoff_potential_iff_basisMatrix_mulVec_eq_zero`, `exists_thermodynamic_potential_iff_no_active_loop`, `IsLooplessFeasible`, `looplessFluxSet`, `looplessFluxSet_eq_origLooplessFluxSet_of_col_ne_zero`, `exists_isLooplessOptimal_of_nonempty`, `loopExampleS`, `isFBAOptimal_loopExampleFBAOpt`, `isLooplessOptimal_loopExampleLooplessOpt`, `enzymeMatrix`, `exists_isEnzymeFBAFeasible_iff` |
| §3.1 Big-$M$ and Indicator Reformulations | `Papers/arxiv_2502_00807/Reformulations.lean` | `IsIndicatorFeasible`, `indicatorFluxSet_eq_looplessFluxSet`, `fluxBoundBigM`, `IsBigMFeasible`, `IsDecoupledBigMFeasible`, `exists_thermodynamic_bigM_exact`, `exists_unified_bigM_exact`, `bypassExampleS`, `bypassExampleFlux_notMem_bigMFluxSet_fluxBoundBigM` |
| §3.2 Decomposing `ll-FBA`: `(SP)`, MIS, Dual LP | `Papers/arxiv_2502_00807/MISDuality.lean` | `IsSubproblemFeasible`, `IsMinimalInfeasibleSubsystem`, `subproblemMatrix`, `IsPrintedMISDualFeasible`, `not_exists_isPrintedMISDualFeasible_of_pos`, `misDualPolyhedron`, `infeasible_subproblem_iff_misDualPolyhedron_nonempty`, `bijOn_dualSupport_extremePoints_isMinimalInfeasibleSubsystem` |
| §3.2 & §4.2 Master Problem `(MP)`, Decomposition, No-Good & CB Cuts | `Papers/arxiv_2502_00807/CombinatorialBenders.lean` | `IsMasterIndicatorFeasible`, `IsMasterBigMFeasible`, `IsMasterCombinedFeasible`, `isMasterBigMFeasible_iff_isMasterIndicatorFeasible`, `decomposedMasterBigMFluxSet_eq_looplessFluxSet`, `cbCutLHS`, `noGoodCutLHS`, `one_le_cbCutLHS_of_isSubproblemFeasible`, `cbCutLHS_mono_subset`, `ncard_excluded_binary_cbCut`, `IsCutMasterOptimal` |
| §3.2 Algorithm 1, §4.2 Multi-Cut & Enzyme `ll-FBA`, Appendix B.2 | `Papers/arxiv_2502_00807/CombinatorialBendersSolver.lean` | `misPercentBudget`, `computeMIS`, `computeMIS_eq_empty_iff_exists_isSubproblemFeasible`, `selectDistinctCuts`, `selectSmallestCuts`, `selectDensityBoundedCuts`, `combinatorialBenders_finite_termination`, `combinatorialBendersSolve`, `combinatorialBendersSolve_eq_none_iff`, `combinatorialBendersSolve_eq_some`, `enzymeLooplessFluxSet_eq_looplessFluxSet`, `loopExample_combinatorialBenders_iter0`, `loopExample_combinatorialBenders_iter1`, `loopExample_enzyme_zero_cuts` |
| §3.3 Convex Hull Reformulation & §4.2 LP Tightness | `Papers/arxiv_2502_00807/ConvexHull.lean` | `IsPrintedHullFeasible`, `printedHullFluxSet_eq_fbaFeasibleSet`, `IsBalasHullReaction`, `balasHullReactionSlice_eq_convexHull`, `balasHullReactionSlice_subset_bigMReactionLPSet`, `IsBalasHullMIPFeasible`, `exists_MΔ_balasHullMIPFluxSet_eq_looplessFluxSet` |
| Paper Umbrella | `Papers/arxiv_2502_00807.lean` | Public re-export of all six modules above |
