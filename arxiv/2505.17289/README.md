# The Poisson's Problems on graphs (`arXiv:2505.17289`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified mathematical discrepancies found during formalization of *The Poisson's Problems on graphs* (`arXiv:2505.17289v1`, submitted `2025-05-22`), together with compiling counterexamples and amended statements proved in Lean 4.

### 1. Vertex Degree Weights in Fundamental Solution Symmetry (Section 2, Theorem 4)

- **Source location**: `Poison_problem.tex`, Section 2, Theorem 4 (lines 633–661).
- **Source statement**: For the fundamental solution $\Phi_x(v)$ solving $-\Delta \Phi_x = 1_x$ on $V \setminus \{\infty\}$ with $\Phi_x(\infty) = 0$, the theorem states $\Phi_x(v) = \Phi_v(x)$ for $x \neq v$. In the proof, evaluating the degree-weighted integral
  $$
  \int_V \Phi_x(z)\,\Delta\Phi_v(z)\,dz = \sum_{z \in V} \Phi_x(z)\,\Delta\Phi_v(z)\,\#\partial\{z\}
  $$
  against $-\Delta \Phi_v(z) = 1_v(z)$ drops the factor $\#\partial\{v\}$, writing $-\Phi_x(v)$ instead of $-\#\partial\{v\}\,\Phi_x(v)$.
- **Counterexample**: On the connected path graph $P_3$ (`SimpleGraph.pathGraph 3`, vertices $\{0, 1, 2\}$, edges $\{0,1\}$ and $\{1,2\}$) with $\infty = 2$, $x = 0$, and $v = 1$, we have $\deg(0) = 1$, $\deg(1) = 2$, $\Phi_0 = (2, 1, 0)$, and $\Phi_1 = (2, 2, 0)$, so $\Phi_0(1) = 1 \neq 2 = \Phi_1(0)$. This is proved in Lean as `Papers.arxiv_2505_17289.pathGraph_three_fundamentalSolution_counterexample` (`Papers/arxiv_2505_17289/FundamentalSolution.lean`).
- **Formalized statement**: On any finite connected simple graph, Green's second identity for the degree-weighted Laplacian (`Papers.arxiv_2505_17289.sum_mul_laplacian_mul_degree_symm`) yields
  $$
  \#\partial\{v\}\,\Phi_x(v) = \#\partial\{x\}\,\Phi_v(x)
  $$
  for all $x, v \neq \infty$ (`degree_mul_fundamentalSolution_symm`). The unweighted equality $\Phi_x(v) = \Phi_v(x)$ holds whenever $\#\partial\{x\} = \#\partial\{v\}$, in particular on regular graphs (`fundamentalSolution_symm_of_degree_eq`).

### 2. Neighbor Weighting and Mass Conservation in the Balayage Recursion (Section 3.2)

- **Source location**: `Poison_problem.tex`, Section 3.2, Theorem 6 display and Remark 5 (lines 740–746, 904).
- **Source statement**: The balayage measure recursion is stated as
  $$
  \mu_i(x) = \mu_{i-1}(x) + \mu_{i-1}(x_i)\,\Delta \delta_{x_i}(x)
  $$
  for $x \sim x_i$ or $x = x_i$, followed by the evaluation $\Delta \delta_{x_i}(x) = 1/\#\partial\{x_i\}$ for $x \sim x_i$ (and the accompanying remark that each neighbor receives $\mu_{n-1}(x_n)/\#\partial\{x_n\}$ and unweighted mass $\mu_0(D)$ accumulates on $\partial D$).
- **Discrepancy and counterexample**: By the paper's definition of the discrete Laplacian, at any neighbor $x \sim x_i$ one has
  $$
  \Delta \delta_{x_i}(x) = \frac{1}{\#\partial\{x\}} \sum_{w \sim x} (\delta_{x_i}(w) - \delta_{x_i}(x)) = \frac{1}{\#\partial\{x\}},
  $$
  with the degree of the receiving vertex $x$ in the denominator rather than the degree of $x_i$. Substituting $1/\#\partial\{x_i\}$ on the non-regular path graph $P_3$ with $D = \{0, 1\}$, $\infty = 2$, $\mu_0 = \delta_0$, and alternating sweep $x_n = n \bmod 2$ violates the residual invariant $-\Delta u_1 = \mu_0 - \mu_1$ at vertex $1$ (`-1/2 ≠ -1`) and causes $u_n$ to converge to $(2, 2, 0)$ (which solves $-\Delta u = \delta_1$, not $-\Delta u = \delta_0$). This is proved in Lean as `Papers.arxiv_2505_17289.pathGraph_three_balayage_denominator_counterexample` (`Papers/arxiv_2505_17289/Balayage.lean`).
- **Formalized statement**: Using the exact discrete Laplacian $\Delta \delta_{x_i}(x) = 1/\#\partial\{x\}$ (`laplacian_delta_of_adj`) in the recursion $\mu_i = \mu_{i-1} + \mu_{i-1}(x_i)\,\Delta\delta_{x_i}$ preserves the residual identity $-\Delta u_i = \mu_0 - \mu_i$ everywhere (`neg_laplacian_balayagePotential`), conserves the degree-weighted total mass $\sum_{v} \#\partial\{v\}\,\mu_i(v)$ (`sum_degree_mul_balayageMeasure`), transfers that weighted mass to $\partial D$ (`tendsto_boundary_weighted_mass`), and converges to the unique solution of $-\Delta u = \mu_0$ on $D$ with $u = 0$ on $\partial D$ (`balayage_solves_poisson`).

## Source & Attribution

- **Title**: *The Poisson's Problems on graphs*
- **Author(s)**: Diego Alexander Castro Guevara
- **Copyright**: Copyright © 2025 Diego Alexander Castro Guevara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.17289 (`arXiv:2505.17289v1`, submitted `2025-05-22`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formal definitions, theorems, and remarks of Diego Alexander Castro Guevara's preprint *The Poisson's Problems on graphs* (`arXiv:2505.17289v1`, compiled from `Poison_problem.tex`) in Lean 4 on Mathlib's `SimpleGraph V` with finite vertex sets (`[Fintype V]`). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

Two mathematical statement discrepancies in the preprint (unweighted vs. degree-weighted symmetry of the fundamental solution $\Phi_x$, and the $1/\#\partial\{x_i\}$ vs. $1/\#\partial\{x\}$ denominator in the balayage recursion) are documented in `## Formalization Notes`, proved false in general by explicit Lean counterexamples on `SimpleGraph.pathGraph 3`, and proved in their exact corrected forms.

## Source-to-Module Mapping

| Source section | Lean module | Main formalized declarations |
|:--- |:--- |:--- |
| Section 2: Graphs, orientations, boundaries | [`Papers/arxiv_2505_17289/Calculus.lean`](Papers/arxiv_2505_17289/Calculus.lean) | `EdgeOrientation`, `edgeOrientationOfLinearOrder`, `pathGraphOrientation`, `incidenceEdges`, `vertexPosBoundary`, `vertexNegBoundary`, `vertexBoundary`, `edgeBoundary`, `normal` |
| Section 2: Divergence Theorem & Integration by Parts | [`Papers/arxiv_2505_17289/Calculus.lean`](Papers/arxiv_2505_17289/Calculus.lean) | `grad`, `edgeAvg`, `measureSet`, `integralMeasure`, `degIntegral`, `div`, `boundaryIntegral`, `degIntegral_div_eq_boundaryIntegral`, `edgeDot`, `div_edgeAvg_mul`, `degIntegral_mul_div_eq_boundaryIntegral_sub` |
| Section 2: Discrete Laplacian & Maximum Principle | [`Papers/arxiv_2505_17289/Calculus.lean`](Papers/arxiv_2505_17289/Calculus.lean) | `laplacian`, `div_grad_eq_laplacian`, `IsSubharmonicOn`, `IsSuperharmonicOn`, `IsHarmonicOn`, `maximum_principle`, `minimum_principle`, `eq_on_closure_of_laplacian_eq_of_eq_on_boundary` |
| Section 2–3: Fundamental solution & Newtonian potential | [`Papers/arxiv_2505_17289/FundamentalSolution.lean`](Papers/arxiv_2505_17289/FundamentalSolution.lean) | `delta`, `IsFundamentalSolution`, `existsUnique_fundamentalSolution`, `fundamentalSolution`, `fundamentalSolution_nonneg`, `sum_mul_laplacian_mul_degree_symm`, `degree_mul_fundamentalSolution_symm`, `fundamentalSolution_symm_of_degree_eq`, `newtonianPotential`, `neg_laplacian_newtonianPotential`, `pathGraph_three_fundamentalSolution_counterexample` |
| Section 3.1: Perron's method | [`Papers/arxiv_2505_17289/Perron.lean`](Papers/arxiv_2505_17289/Perron.lean) | `perronClass`, `perronSolution`, `boundaryBarrier`, `harmonicLifting`, `isSubharmonicOn_harmonicLifting`, `isSubharmonicOn_perronSolution`, `isHarmonicOn_perronSolution`, `perronSolution_eq_on_boundary`, `exists_unique_harmonic_eq_on_boundary` |
| Section 3.2 & Eq. (1): Classical balayage & Poisson problem | [`Papers/arxiv_2505_17289/Balayage.lean`](Papers/arxiv_2505_17289/Balayage.lean) | `laplacian_delta_of_adj`, `balayageMeasure`, `balayagePotential`, `neg_laplacian_balayagePotential`, `sum_degree_mul_balayageMeasure`, `balayagePotential_le_newtonianPotential`, `canonicalSweep`, `balayageLimit`, `balayage_solves_poisson`, `balayage_existsUnique_poisson_solution`, `existsUnique_poisson_solution`, `pathGraph_three_balayage_witness`, `pathGraph_three_balayage_denominator_counterexample` |
| Package umbrella | [`Papers/arxiv_2505_17289.lean`](Papers/arxiv_2505_17289/) | Re-exports `Calculus`, `FundamentalSolution`, `Perron`, `Balayage` |
