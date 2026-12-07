# A Parallelized Cutting-Plane Algorithm for Computationally Efficient Modelling to Generate Alternatives

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, decomposition theorems, cutting-plane algorithms, cut-sharing strategies, and objective-partitioning guarantees from Section 2 of *A Parallelized Cutting-Plane Algorithm for Computationally Efficient Modelling to Generate Alternatives* (`arXiv:2510.26029v1`).

## Source & Attribution

- **Title**: *A Parallelized Cutting-Plane Algorithm for Computationally Efficient Modelling to Generate Alternatives*
- **Author(s)**: Michael Lau, Filippo Pecci, Jesse D. Jenkins
- **Copyright**: Copyright © 2025 Michael Lau, Filippo Pecci, Jesse D. Jenkins (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26029 (`arXiv:2510.26029v1`, formalized version `arXiv:2510.26029v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All formalized theorems and proofs are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Monolithic vs. Decomposed MGA Equivalence (Section 2.1–2.2, Theorem 1)**: Models the least-cost capacity expansion problem (Problem (1)), monolithic MGA problem (Problem (2)) with relative cost slack budget (Equation (3)), periodwise operational cut-generating subproblems (Problem (4)) with polyhedral attainment and Lagrangian Benders cuts, and the decomposed MGA budget (Equation (8)) and master problem (Problem (9)), proving general polyhedral/compact attainment, feasibility projection/lifting, and optimality equivalence together with a non-vacuous two-period, two-technology polyhedral capacity expansion witness.
- **Least-Cost Benders & MGA Cutting-Plane Algorithms (Section 2.2, Algorithms 1–2)**: Formalizes the piecewise-linear subproblem lower approximation (Equation (6)), least-cost Benders master problem (Problem (7)) and unconditional compact/polyhedral step-existence and relative-gap termination certificates (Algorithm 1), approximated MGA master problem (Problem (12)) with unconditional master attainment, exact and $\delta_{\mathrm{MGA}}$-approximate step-or-stop dichotomies, finite termination over finite candidate cut pools (Algorithm 2), and valid cut transfer across the two-stage continuous-to-integer investment relaxation.
- **Cut Sharing, Objective Partitioning & End-to-End CGA (Section 2.2–2.3, Algorithm 3)**: Formalizes objective- and budget-independent shared Benders cuts, pool-initialized master attainment and finite-pool termination, the three cut-sharing strategies (least-cost cuts only, all cuts, and first $n$ cuts) with unconditional compact/polyhedral lower-bound ordering, intrinsic subgradient and Lipschitz cut accuracy bounds as a function of capacity deviation, pairwise-disjoint directional objective partitioning and clustering-fiber instantiation, and unconditional end-to-end exact and $\delta_{\mathrm{MGA}}$-approximate correctness of the Parallelized Cutting-Plane to Generate Alternatives (CGA) algorithm (Algorithm 3).

**Scope boundary**: Empirical solver runtime, memory allocation, iteration count, and $k$-means clustering benchmarks on 3- to 26-zone United States electricity system capacity expansion instances (Figures 1–2 in Section 2, and Tables 1–6 and Figures 3–5 in Section 3 of `arXiv:2510.26029v1`) are outside the mathematical scope of this formalization. One statement discrepancy in Equation (5) is documented with a compiling two-period, two-technology counterexample and repair under `## Formalization Notes` below.

## Formalization Notes

1. **Subsection 2.2, Equation (5) — Omission of fixed planning cost in least-cost Benders upper bound**:
   - **Source statement**: In `Sections/Section2.tex` (lines 54–57, Equation (5) of `arXiv:2510.26029v1`), the upper bound $\mathrm{UB}^k$ on the optimal value of the least-cost Problem (1) is written as
     $$\mathrm{UB}^k = \min_{j=1,\ldots,k} \sum_{p \in P} f_p(x^j).$$
   - **Formalization note**: The objective function of Problem (1) is total system cost $c^\top x + \sum_{p \in P} d_p^\top y_p$, which includes the fixed planning cost $c^\top x$ in addition to the summed operational subproblem costs $\sum_{p \in P} f_p(x)$ (as reflected in Problem (7), Equation (8), and Problem (9)). Omitting $c^\top x^j$ inside the minimum over $j = 1, \ldots, k$ allows $\min_{j=1,\ldots,k} \sum_{p \in P} f_p(x^j)$ to lie strictly below the optimal value of Problem (1) whenever $c^\top x^j > 0$.
   - **Counterexample & repair**: `Papers.arxiv_2510_26029.exists_counterexample_paperSubproblemSumUB_lt_leastCostOptimalValue` in [`CuttingPlane.lean`](Papers/arxiv_2510_26029/CuttingPlane.lean) constructs a two-period (`P = Fin 2`), two-technology (`n = m = r = Fin 2`) polyhedral capacity expansion problem with complete operational recourse ($c = (1, 2)$, $d_p = (1, 1)$, $X = Y_p = \{v \in \mathbb{R}_{\ge 0}^2 \mid v_0 + v_1 \ge 1\}$, $y_p \le x$, least-cost optimum $x_{\mathrm{LS}} = (1, 0), y_{\mathrm{LS},p} = (1, 0)$ of total optimal value $3$, where $x_{\mathrm{LS}}$ also minimizes the no-cut master objective $c^\top x$ over $X$) on which evaluating at $x^1 = x_{\mathrm{LS}}$ yields the literal Equation (5) value `paperSubproblemSumUB` $= f_0(x_{\mathrm{LS}}) + f_1(x_{\mathrm{LS}}) = 2 < 3$, whereas including the fixed planning cost via `Papers.arxiv_2510_26029.leastCostBendersUB` ($= \min_{j=1,\ldots,k} (c^\top x^j + \sum_{p \in P} f_p(x^j)) = 3 \ge 3$) restores valid upper bounding (`Papers.arxiv_2510_26029.leastCostOptimalValue_le_leastCostBendersUB`).

## Module Map

- [`Papers/arxiv_2510_26029.lean`](Papers/arxiv_2510_26029/): Root umbrella module re-exporting all submodules under `namespace Papers.arxiv_2510_26029`.
- [`Formulation.lean`](Papers/arxiv_2510_26029/Formulation.lean): Problem formulations (1)–(4), (8)–(9), subproblem strong duality and Lagrangian cuts, polyhedral and compact attainment, Theorem 1 equivalence, and non-vacuity witness.
- [`CuttingPlane.lean`](Papers/arxiv_2510_26029/CuttingPlane.lean): Piecewise-linear approximation (6), least-cost Benders bounds and Algorithm 1 stopping, approximated MGA problem (12) and Algorithm 2 stopping/termination, two-stage mixed-integer relaxation, and the Equation (5) counterexample.
- [`CuttingPlaneAttainment.lean`](Papers/arxiv_2510_26029/CuttingPlaneAttainment.lean): General polyhedral, compact, bounded convex polyhedral, and mixed-integer attainment for the least-cost and approximated MGA master problems, and unconditional Algorithm 1 and Algorithm 2 execution guarantees.
- [`CutSharing.lean`](Papers/arxiv_2510_26029/CutSharing.lean): Shared cut pools, pool-initialized approximated MGA master problem, compact/polyhedral master attainment and finite-pool termination, and cut-sharing strategies 1–3 with unconditional lower-bound monotonicity.
- [`ObjectivePartitioning.lean`](Papers/arxiv_2510_26029/ObjectivePartitioning.lean): Intrinsic and Lipschitz local cut accuracy bounds, pairwise-disjoint objective partitioning, conditional and unconditional end-to-end Algorithm 3 theorems, and strict improvement witness.
- [`PaperLib/Optimization/Benders/PolyhedralMasterAttainment.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Benders/PolyhedralMasterAttainment.lean): Reusable polyhedral, compact, and lower-cut/budget-cut master attainment theory imported by `Formulation.lean` and used across `Formulation.lean`, `CuttingPlaneAttainment.lean`, and `CutSharing.lean`.
