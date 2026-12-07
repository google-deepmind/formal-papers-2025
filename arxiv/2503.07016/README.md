# Inverse Single Facility Location Problem in the Plane with Variable Coordinates

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line and label references below refer to the compiled LaTeX source `inverse-singl-cont-6-3-25.tex` of `arXiv:2503.07016v1` (*Inverse single facility location problem in the plane with variable coordinates*, Nazanin Tour-Savadkoohi and Jafar Fathali).

### 1. Global Optimality Claims in Section 3 under Incremental Subproblem Updates

- **Affected compiled items**: Section 3, subproblems `(A_3^{(t)})` (`\eqref{obj}`–`\eqref{bhat1}`, lines 110–122) and `(A_4^{(t)})` (lines 169–181), Algorithm `ISFLP1` (, lines 128–165), Algorithm `ISFLP2` (line 168), Theorem 3.1 (, lines 185–202), Corollary 3.2 (, lines 206–208), and Theorem 3.3 (, lines 214–230).
- **Note**: Theorem 3.1, Corollary 3.2, and Theorem 3.3 assert that if one of the stopping criteria (`f(\bar{\mathbf{x}}, \mathbf{w}, \mathbf{P}^{(t)}) = f(\mathbf{x}^{(t)}, \mathbf{w}, \mathbf{P}^{(t)})`, `\bar{\mathbf{x}} = \mathbf{x}^{(t)}`, or `\mathbf{P}^{(t+1)} = \mathbf{P}^{(t)}`) holds at an arbitrary iteration `t`, then `\mathbf{P}^{(t)}` is a globally optimal solution of the semi-infinite inverse problem `(A_2)`. However, subproblems `(A_3^{(t)})` and `(A_4^{(t)})` express `\hat{\mathbf{P}} = \mathbf{P}^{(t)} + \mathbf{r} - \mathbf{s}` relative to the current iterate `\mathbf{P}^{(t)}` (lines 115–116 and 151) and minimize the single-step modification cost `g^{(t)}(\mathbf{r}, \mathbf{s})`, whereas feasibility for `(A_2)` requires `\mathbf{P}' = \mathbf{P}^{(0)} + \mathbf{r}' - \mathbf{s}'` relative to the initial configuration `\mathbf{P}^{(0)}` (lines 194–200). Because coordinate modifications chosen in earlier iterations are committed irrevocably in incremental `(A_3^{(t)})`/`(A_4^{(t)})` steps, a solution `(\mathbf{P}', \mathbf{r}', \mathbf{s}')` that is feasible for `(A_2)` relative to `\mathbf{P}^{(0)}` generally requires negative as well as positive re-adjustments if shifted from `\mathbf{P}^{(t)}`, so its cost relative to `\mathbf{P}^{(0)}` is not bounded below by the cumulative incremental cost along `\mathbf{P}^{(0)} \to \dots \to \mathbf{P}^{(t)}`.
- **Lean counterexample (`ce_not_optimal_at_two` in [`Optimality.lean`](Papers/arxiv_2503_07016/Optimality.lean))**: Consider the 5-point rectilinear minisum instance (`cePoints`, `ceWeights`, `ceCPlus`, `ceCMinus`, `ceXBar`):
  - `P_0 = (0, 0)`, `P_1 = (0, 0)`, `P_2 = (0, 0)`, `P_3 = (1, 0)`, `P_4 = (3, 0)`, with strictly positive weights `\mathbf{w} = (3, 2, 1, 2, 2)` and target `\bar{\mathbf{x}} = (2, 0)`.
  - Unit shift costs are `c^+_{0,1} = 14`, `c^+_{1,1} = 7`, `c^+_{2,1} = 8`, and `200` on all remaining positive and negative coordinate components.
  - Along both literal incremental algorithms `ISFLP1` and `ISFLP2` (`ce_isISFLP1Run`, `ce_isISFLP2Run`), iteration `k = 0` moves `P_1` to `(2, 0)` at unique optimal subproblem cost `14` (resulting in forward minimizer `\mathbf{x}^{(1)} = (1, 0)`), and iteration `k = 1` moves `P_2` to `(2, 0)` at unique optimal subproblem cost `16` (resulting in forward minimizer `\mathbf{x}^{(2)} = (2, 0) = \bar{\mathbf{x}}`). At `t = 2`, all three stopping conditions hold simultaneously (`ce_stop_at_two`), yet the cumulative cost is `14 + 16 = 30`, strictly exceeding the global `(A_2)` minimum `28` obtained by moving `P_0` from `(0, 0)` to `(2, 0)` (`cePStar`, produced as `\mathbf{P}^{(2)}` at subproblem step `k = 1` of the anchored cumulative-cut run `ce_isAnchoredISFLP1Run`, corresponding to `ce_global_optimal_PStar`).
- **Exact scope and proved repairs (`Optimality.lean`)**:
  1. **Unconditional `(A_2)` feasibility (`IsISFLP1Run.isInverseFeasible_*`, `IsISFLP2Run.isInverseFeasible_*`)**: Every stopping criterion implies `(A_2)` feasibility of `\mathbf{P}^{(t)}` (with cumulative shifts) for every `t : \mathbb{N}`.
  2. **Low-iteration optimality (`isInverseOptimal_t0`, `IsISFLP1Run.isInverseOptimal_t1_*`, `IsISFLP2Run.isInverseOptimal_t1_*`)**: Global `(A_2)` optimality holds unconditionally at `t = 0` (when `c^+, c^- \ge 0`) and at `t = 1` (when `0 \le c^+_{ij} + c^-_{ij}`).
  3. **Anchored master formulation (`IsAnchoredISFLP1Run.isInverseOptimal_*`, `IsAnchoredISFLP2Run.isInverseOptimal_*`)**: Replacing `\hat{\mathbf{P}} = \mathbf{P}^{(t)} + \mathbf{r} - \mathbf{s}` in `(A_3^{(t)})`/`(A_4^{(t)})` by `\hat{\mathbf{P}} = \mathbf{P}^{(0)} + \mathbf{r} - \mathbf{s}` (row-generation relative to the initial client coordinates, matching the paper's proof argument at lines 194–200) restores global `(A_2)` optimality for all iterations `t : \mathbb{N}` (explicitly inhabited by `ce_isAnchoredISFLP1Run` and `ce_isAnchoredISFLP2Run`).

### 2. Minor Notational Clerical Typo in Step 9 of Algorithm `ISFLP1`

- **Affected compiled item**: Step 9 of Algorithm `ISFLP1` (, line 160).
- **Description**: Line 160 writes `\sum_{i=1}^{n} r_{i1}^{(k-1)}` (summing over the point index `i` rather than the iteration index up to `k - 1`) for `(r_{i1}^*, r_{i2}^*, s_{i1}^*, s_{i2}^*)`. In [`Defs.lean`](Papers/arxiv_2503_07016/Defs.lean) and [`Optimality.lean`](Papers/arxiv_2503_07016/Optimality.lean), cumulative coordinate shifts up to iteration `t` are modeled by the mathematically intended iteration sum `\sum_{j=0}^{t-1} r^{(j)}` (`∑ k ∈ Finset.range t, rSeq k`).

## Source & Attribution

- **Title**: *Inverse single facility location problem in the plane with variable coordinates*
- **Author(s)**: Nazanin Tour-Savadkoohi, Jafar Fathali
- **Copyright**: Copyright © 2025 Nazanin Tour-Savadkoohi, Jafar Fathali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.07016 (`arXiv:2503.07016v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains the Lean 4 formalization of `arXiv:2503.07016v1`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It formalizes:

1. **General planar inverse model (`Papers.arxiv_2503_07016.Defs`)**: planar client configurations in `EuclideanSpace ℝ (Fin 2)` (with isometric bridge `rectilinearDist_eq_piLp_dist` to `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`), coordinate shifts `(r, s)`, linear modification cost `modCost`, minimum canonical configuration cost `minConfigCost`, the semi-infinite inverse problem `(A_2)` bridged to `Optimization.SemiInfiniteProgram`, finite-cut subproblems `(A_3^{(t)})` and `(A_4^{(t)})`, literal incremental and initial-configuration-anchored trajectories for `ISFLP1` and `ISFLP2`, and planar minisum objectives under squared Euclidean, Euclidean, and rectilinear distances.
2. **Algorithmic optimality and stopping conditions (`Papers.arxiv_2503_07016.Optimality`)**: unconditional `(A_2)` feasibility upon termination for all iterations `t`, unconditional global `(A_2)` optimality at `t = 0` and `t = 1`, unconditional global `(A_2)` optimality across all iterations `t` when subproblems are anchored at the initial configuration `P` (with concrete anchored run witnesses `ce_isAnchoredISFLP1Run` and `ce_isAnchoredISFLP2Run`), and an explicit 5-point rectilinear minisum counterexample (`cePoints`) refuting global `(A_2)` optimality at `t = 2` under literal incremental updates (`30 > 28`; see `## Formalization Notes`).
3. **Inverse minisum facility location (`Papers.arxiv_2503_07016.Minisum`)**: exact parallel-axis variance decomposition and uniqueness of the center of gravity for the squared Euclidean norm, exact linear programming reformulation of squared-Euclidean cut constraints, universal feasibility of the variable-coordinate inverse minisum problem contrasted with the convex-hull/bounding-box obstructions in the variable-weight model, and complete exact verification of Example 4.1 including the closed-form optimal squared-Euclidean cost `√2 / 3 + 1` (resolving `C^* = ??` in Table 3 of the preprint).

**Non-theorem experimental tables and figures**: Numerical benchmark experiments (Tables 6–14 for the 18-point, Ruspini 75, and Bongartz 287 instances) and empirical convergence plots (`InitialPointsBongartz`, `FinalBongartzL2`, `FinalBongartzL1`) are computational experiments outside the formal theorem scope.

## Modules

- [`Papers/arxiv_2503_07016.lean`](Papers/arxiv_2503_07016/): Top-level export module.
- [`Defs.lean`](Papers/arxiv_2503_07016/Defs.lean): Planar carriers, coordinate shifts, `modCost`, `minConfigCost`, semi-infinite inverse model and `Optimization.SemiInfiniteProgram` bridge, subproblems `(A_3^{(t)})` and `(A_4^{(t)})`, `ISFLP1`/`ISFLP2` trajectories, and minisum objectives.
- [`Optimality.lean`](Papers/arxiv_2503_07016/Optimality.lean): Section 3 stopping theorems, low-iteration optimality (`t = 0, 1`), anchored-master global optimality for all `t`, and the explicit 5-point `t = 2` counterexample.
- [`Minisum.lean`](Papers/arxiv_2503_07016/Minisum.lean): Sections 4 and 5.1 center of gravity method, squared-Euclidean LP cut reformulation, universal feasibility vs. variable-weight obstructions, and exact formalization of Example 4.1.
- `## Formalization Notes`: Formal record of mathematical discrepancies identified in `arXiv:2503.07016v1`.
