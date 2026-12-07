# Coherent Local Explanations for Mathematical Optimization (`arXiv:2502.04840`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical optimization framework, coherence conditions, coherence
regularizer convexity result, and guaranteed objective coherence theorem for weighted least-squares
linear predictors from Daan Otto, Jannis Kurtz, and S. Ilker Birbil, *Coherent Local Explanations
for Mathematical Optimization* (`arXiv:2502.04840`).

## Formalization Notes

1. **Appendix A.1, Capacitated Vehicle Routing Problem MTZ Formulation (`Clemo_arxiv.tex`, lines 684–694)**
   - **Printed source statement (`arXiv:2502.04840`)**:
     - Line 691 prints the Miller–Tucker–Zemlin subtour-elimination inequality as
       $u_j - u_j + M x_{jk} \le M - d_k$ for $j, k \in [n]_1$, $j \neq k$.
     - Lines 685–688 print the depot degree bounds using vertex index $1$:
       $\sum_{k=1}^n x_{1k} \le m$, $\sum_{j=1}^n x_{j1} \le m$,
       $\sum_{k=1}^n x_{1k} \ge 1$, and $\sum_{j=1}^n x_{j1} \ge 1$.
   - **Note**:
     - Because $u_j - u_j = 0$, the printed inequality on line 691 simplifies to
       $M x_{jk} \le M - d_k$. For any instance with positive client demands $d_k > 0$ and binary
       variables $x_{jk} \in \{0, 1\}$, this forces $x_{jk} = 0$ for all distinct clients
       $j, k \in [n]_1$, prohibiting every client-to-client arc (see
       `Papers.arxiv_2502_04840.cvrp_printed_mtz_forbids_client_arcs` in
       `Papers/arxiv_2502_04840/LinearCoherence.lean`). The standard Miller–Tucker–Zemlin
       subtour-elimination constraint (Kara, Laporte, and Bektaş, 2004, cited in Appendix A.1) is
       $u_j - u_k + M x_{jk} \le M - d_k$.
     - Similarly, the problem setup (Section 4.3 and lines 684, 689–690, 693) designates vertex $0$
       ($v_0$) as the depot and $[n]_1 = \{1, \dots, n\}$ as the $n$ client nodes; using index $1$
       instead of $0$ in lines 685–688 excludes valid single-vehicle tours such as
       $0 \to 1 \to 2 \to 0$ on $n = 2$ clients with $m = 1$ vehicle (see
       `Papers.arxiv_2502_04840.cvrp_printed_depot_index_infeasible`).
   - **Formalized formulation**: `Papers.arxiv_2502_04840.cvrpMTZFeasible` uses depot index $0$
     ($x_{0k}, x_{j0}$) in the depot degree constraints and $u_j - u_k + M x_{jk} \le M - d_k$ for
     distinct clients $j, k \in [n]_1$.

## Source & Attribution

- **Title**: *Coherent Local Explanations for Mathematical Optimization*
- **Author(s)**: Daan Otto, Jannis Kurtz, S. Ilker Birbil
- **Copyright**: Copyright © 2025 Daan Otto, Jannis Kurtz, S. Ilker Birbil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04840 (`arXiv:2502.04840v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations and theorems in this formalization are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

- **Formalized**:
  - Parameterized mathematical optimization models, objective coherence, feasibility coherence, and
    joint coherence (Sections 2–3).
  - Radial basis function sample weights, squared Euclidean accuracy loss, binary logistic
    cross-entropy loss (with simplification $\ln(1 + e^z) - y z$ and convexity proof), mixed
    continuous/binary accuracy loss, the coherence regularizer $R_C$, the constraint-violation
    distance $\delta(x, \theta) = \sum_t \max(0, \gamma_t(x, \theta))$, and linear surrogate
    parameterizations (Section 3).
  - **Proposition 3.1**: convexity of the coherence regularizer $R_C(\beta^\top \theta)$ and of
    the full weighted CLEMO empirical objective with respect to the linear surrogate parameters
    $\beta$ when $x \mapsto f(x; \theta)$ is affine and $x \mapsto \delta(x, \theta)$ is convex
    (including the constraint-defined specialization and global optimality of any local minimizer).
  - **Theorem A.1**: normal-equation characterization, global optimality, uniqueness, and
    guaranteed objective coherence $f(g_x(\theta; \beta^*); \theta) = g_f(\theta; \beta^*)$ for
    independent weighted least-squares linear predictors under a fixed linear objective
    $f(x; \theta) = \hat{c}^\top x$ when $\Theta^\top W \Theta$ is invertible (Section 3 and
    Appendix A.3).
  - The Section 1 two-variable linear programming counterexample illustrating feasibility
    incoherence despite objective coherence, the parametric shortest path LP relaxation
    formulation (`SPPInstance`) and its regularizer convexity, the corrected Miller–Tucker–Zemlin
    formulation for the capacitated vehicle routing problem (`CVRPInstance`, Appendix A.1), and the
    $(k, j)$-concordance and feature stability index bounds (`concordance`, `kFSI`, `fsi`,
    Appendix A.4).
- **Out of scope**: Empirical solver benchmarks and experimental plots in Section 4 (Dijkstra's
  algorithm, Gurobi, Google OR-Tools routing heuristics, and SciPy `SLSQP` numerical experiments).

## Module Structure

- `Papers/arxiv_2502_04840.lean`: Root export module.
- `Papers/arxiv_2502_04840/Coherence.lean`: Parameterized optimization problems, coherence
  predicates, losses, coherence regularizer, linear surrogate models, and Proposition 3.1.
- `Papers/arxiv_2502_04840/LinearCoherence.lean`: Theorem A.1 (provable objective coherence for
  weighted least-squares linear predictors), the Section 1 linear programming counterexample,
  Appendix A.1 formulations (`SPP` and `CVRP-MTZ`), and Appendix A.4 stability indices.
- `## Formalization Notes`: Formalization notes on index discrepancies in the printed
  Appendix A.1 CVRP-MTZ formulation.
