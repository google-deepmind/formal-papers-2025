# RationalFunctionApproximation.jl: Rational Approximation On Discrete and Continuous Domains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations of `arXiv:2512.06140v1` by Tobin A. Driscoll, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three mathematical statement discrepancies in the compiled exposition of Tobin A. Driscoll, *"RationalFunctionApproximation.jl: Rational Approximation On Discrete and Continuous Domains"*, `arXiv:2512.06140v1` (`paper.tex`), together with the corresponding Lean 4 counterexamples on complex data satisfying all standing assumptions and the repaired general theorems.

---

### 1. Generic Degree of the $n$-Node Barycentric Formula (`paper.tex`, Subsection 2.1, line 67, `arXiv:2512.06140v1`)

- **Compiled source statement**: Immediately after Equation (1) (lines 63–66), for distinct interpolation nodes $z_1, \dots, z_n$, node values $y_1, \dots, y_n$, and barycentric weights $w_1, \dots, w_n$, line 67 states:
  > *"Generically, the function $r$ is of degree $n$ in both the numerator and denominator."*
- **Mathematical note**: Multiplying both numerator $\sum_{j=1}^n \frac{y_j w_j}{z - z_j}$ and denominator $\sum_{j=1}^n \frac{w_j}{z - z_j}$ by the degree-$n$ nodal polynomial $\prod_{k=1}^n (z - z_k)$ cancels $(z - z_j)$ in each summand, leaving
  $$P(z) = \sum_{j=1}^n y_j w_j \prod_{k \ne j} (z - z_k), \qquad Q(z) = \sum_{j=1}^n w_j \prod_{k \ne j} (z - z_k),$$
  each of which is a sum of $(n - 1)$-fold products and therefore has degree at most $n - 1$ (with leading $(n - 1)$-st coefficients $\sum_{j=1}^n y_j w_j$ and $\sum_{j=1}^n w_j$). Thus an $n$-node barycentric rational interpolant has reduced numerator and denominator degrees bounded by $n - 1$ and is generically of exact rational type $(n - 1, n - 1)$ (consistent with Berrut & Trefethen 2004 and Nakatsukasa, Sète & Trefethen 2018, where $n$ support points yield type $(n - 1, n - 1)$).
- **Lean counterexample**: `Papers.arxiv_2512_06140.barycentric_degree_two_nodes_counterexample` (`Papers/arxiv_2512_06140/BarycentricAAA.lean`) — for $n = 2$ distinct complex nodes $z = [0, 1]$, values $y = [1, 2]$, and nonzero weights $w = [1, 1]$ with $\sum_j y_j w_j = 3 \ne 0$, $\sum_j w_j = 2 \ne 0$, and coprime cleared polynomials $3X - 1$ and $2X - 1$, both the reduced numerator and reduced denominator of `barycentricRatFunc z y w` have exact degree $1 = n - 1 \ne 2$.
- **Amended Lean theorems**: `Papers.arxiv_2512_06140.degree_num_barycentricRatFunc_le`, `Papers.arxiv_2512_06140.degree_denom_barycentricRatFunc_le`, and `Papers.arxiv_2512_06140.degree_num_denom_barycentricRatFunc_eq` (`Papers/arxiv_2512_06140/BarycentricAAA.lean`).

---

### 2. Generic Rational Type of the $n$-Node Thiele Continued Fraction (`paper.tex`, Subsection 2.2, line 105, `arXiv:2512.06140v1`)

- **Compiled source statement**: Following Equations (5)–(6) (lines 93–104), for $n$ distinct nodes $z_1, \dots, z_n$, line 105 states:
  > *"Generically, $r$ interpolates the values $(z_j, f(z_j))$ for $j = 1, \ldots, n$ and is a rational function of type $(m, m)$ if $n = 2m - 1$ or type $(m + 1, m)$ if $n = 2m$."*
- **Mathematical note**: Both parity formulas are shifted upward by $(1, 1)$ relative to $n$:
  - For $n = 1$ ($m = 1$ in $n = 2m - 1$), $r(z) = d_1$ is constant of type $(0, 0) = (m - 1, m - 1)$.
  - For $n = 2$ ($m = 1$ in $n = 2m$), $r(z) = d_1 + (z - z_1)/d_2$ is affine of type $(1, 0) = (m, m - 1)$.
  - By induction along the continuant recurrence ($n$ free parameters matching $\mu + \nu + 1 = n$), for $n = 2m - 1$ ($m \ge 1$) the continuant denominator is monic of degree $m - 1$ and the continuant numerator has degree $m - 1$ whenever $\sum_{i=0}^{m-1} d_{2i+1} \ne 0$, giving generic type $(m - 1, m - 1)$; for $n = 2m$ ($m \ge 1$) the continuant numerator is monic of degree $m$ and the continuant denominator has degree $m - 1$ whenever $\sum_{i=0}^{m-1} d_{2i+2} \ne 0$, giving generic type $(m, m - 1)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2512_06140.thiele_odd_type_counterexample` (`Papers/arxiv_2512_06140/GreedyThiele.lean`) — for $m = 2$, $n = 2m - 1 = 3$ on $\mathbb{C}$ with distinct nodes $z = [0, 1, 2]$ and values $[1, 2, 4]$, all inverse-difference steps are non-degenerate ($d = [1, 1, -3]$), `thieleEval` and $P / Q$ interpolate all three nodes with coprime continuants, and `thieleRatFunc z d` has exact type $(1, 1) \ne (2, 2)$.
  - `Papers.arxiv_2512_06140.thiele_even_type_counterexample` (`Papers/arxiv_2512_06140/GreedyThiele.lean`) — for $m = 2$, $n = 2m = 4$ on $\mathbb{C}$ with distinct nodes $z = [0, 1, 2, 3]$ and values $[1, 2, 4, 8]$, all inverse-difference steps are non-degenerate ($d = [1, 1, -3, -2]$), `thieleEval` and $P / Q$ interpolate all four nodes with coprime continuants $P = X^2 + 3X + 6$ and $Q = -X + 6$, and `thieleRatFunc z d` has exact type $(2, 1) \ne (3, 2)$.
- **Amended Lean theorems**: `Papers.arxiv_2512_06140.degree_thieleRatFunc_odd_paper_le`, `Papers.arxiv_2512_06140.degree_num_thieleRatFunc_odd_paper_eq`, `Papers.arxiv_2512_06140.degree_thieleRatFunc_even_le`, and `Papers.arxiv_2512_06140.degree_num_thieleRatFunc_even_eq` (`Papers/arxiv_2512_06140/GreedyThiele.lean`).

---

### 3. Loop Bounds and Projection Index in the Vandermonde–Arnoldi Pseudocode (`paper.tex`, Subsection 2.3, lines 124–127 and 138–140, `arXiv:2512.06140v1`)

- **Compiled source statement**: In Subsection 2.3, the 0-indexed Vandermonde–Arnoldi orthogonalization pseudocode (lines 120–131) writes, for outer index $j = 0, \dots, N - 1$:
  ```text
  for k = 0, ..., j - 1
      H_{k,j} = q_j^* v / m
      v <- v - H_{k,j} q_k
  end for
  ```
  followed on line 132 by *"The vectors $\bm{q}_0, \ldots, \bm{q}_N$ form an orthonormal basis for the evaluated monomials"*, and the companion polynomial evaluation pseudocode (lines 133–144) likewise writes the inner loop as `for k = 0, ..., j - 1` (`v <- v - H_{k,j} q_k`).
- **Mathematical note**: Because the basis begins at index $0$ ($\bm{q}_0 = [1, \dots, 1]$), at outer step $j$ the vector $\bm{v} = \bm{t} \odot \bm{q}_j$ must be orthogonalized against all $j + 1$ previously constructed vectors $\bm{q}_0, \dots, \bm{q}_j$, so the inner loop must run over $k = 0, \dots, j$ rather than $k = 0, \dots, j - 1$ (which is empty at $j = 0$); moreover, the Modified Gram–Schmidt projection scalar onto $\bm{q}_k$ in line 125 is $H_{k,j} = \bm{q}_k^* \bm{v} / m$ (using inner index $k$ rather than outer index $j$; cf. Brubeck, Nakatsukasa & Trefethen 2021). Similarly, reconstructing $q_{j+1}(z)$ in the evaluation algorithm (lines 138–140) requires subtracting $H_{k,j} q_k$ for $k = 0, \dots, j$.
- **Lean counterexamples** (`Papers/arxiv_2512_06140/VandermondeArnoldi.lean`):
  - `Papers.arxiv_2512_06140.printedArnoldi_j0_nonorthogonal_counterexample` — on $m = 3$ distinct test points $t = [1, 2, 4]$, the empty `k = 0 .. -1` inner loop at $j = 0$ produces $\bm{q}_1$ with $\langle \bm{q}_0, \bm{q}_1 \rangle_m \ne 0$.
  - `Papers.arxiv_2512_06140.printedArnoldi_j1_inner_index_counterexample` — on $m = 3$ symmetric distinct test points $t = [-1, 0, 1]$ (where $\langle \bm{q}_0, \bm{q}_1 \rangle_m = 0$ holds at $j = 0$), at $j = 1$ using $\bm{q}_j^* \bm{v} / m$ instead of $\bm{q}_k^* \bm{v} / m$ leaves $\bm{q}_2$ non-orthogonal to $\bm{q}_0$ even if the inner loop range is widened to $k = 0, \dots, j$.
  - `Papers.arxiv_2512_06140.printedArnoldiPolyEval_j0_counterexample` — for $N = 1$ and $t = [1, 2, 4]$, running the evaluation inner loop over $k = 0, \dots, j - 1$ omits $H_{0,0} q_0$ at $j = 0$ and fails to reproduce `vandermondeArnoldiQ t 1 1` at every test point $t_i$.
- **Amended Lean theorems**: `Papers.arxiv_2512_06140.discreteInner_vandermondeArnoldiQ`, `Papers.arxiv_2512_06140.diagonal_mul_vandermondeArnoldiQ_eq`, `Papers.arxiv_2512_06140.span_vandermondeArnoldiQ_eq_monomial_span`, `Papers.arxiv_2512_06140.eval_arnoldiBasisPoly_apply`, and `Papers.arxiv_2512_06140.arnoldiPolyEval_eq_eval_sum` (`Papers/arxiv_2512_06140/VandermondeArnoldi.lean`).

## Source & Attribution

- **Title**: *RationalFunctionApproximation.jl: Rational Approximation On Discrete and Continuous Domains*
- **Author(s)**: Tobin A. Driscoll
- **Copyright**: Copyright © 2025 Tobin A. Driscoll (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.06140 (`arXiv:2512.06140v1`, submitted 2025-12-05); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

`arXiv:2512.06140v1` introduces the Julia package `RationalFunctionApproximation.jl` (`v0.2.4`) for rational approximation on discrete point sets and complex curves/domains via three methods: the Adaptive Antoulas–Anderson (AAA) barycentric algorithm, Salazar's greedy Thiele continued-fraction algorithm, and linear least-squares approximation with prescribed poles using Vandermonde–Arnoldi orthogonalization.

- **Formalized under standard Lean axioms** (zero custom axioms, zero external megatheorems, zero unproven hypotheses):
  - All mathematical representations, polynomial clearing and continuant identities, interpolation theorems, generic rational degree/type classifications, spectral arrowhead pole/root characterizations, simple-pole residue limits, circular trapezoidal residue convergence (`Res(r, z)`), singular-vector and normal-equations least-squares optimality theorems, greedy worst-residual node-promotion steps, tolerance/pole-allowance guarantees, and continuum half-distance pole discretization theorems across **Section 2** (Subsections 2.1–2.3) and **Section 3** (Subsections 3.2–3.4, Tables 1–2).
  - Compiling complex counterexamples and sharp amended statements for three exposition discrepancies in Section 2 (documented in `## Formalization Notes`).
- **Software and empirical material outside formal theorem scope**:
  - Mutable array storage details in Subsection 3.1 (`DiscretizedPath`), pretty-printing and abstract dispatch stubs in Tables 1–2, empirical floating-point benchmarks, timings, and plots in Section 4 (`Examples`), and qualitative literature overview / future-work remarks in Sections 1, 4, and 5.

## Section-to-Module Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_2512_06140` and are re-exported by `Papers/arxiv_2512_06140.lean`:

| Source section (`paper.tex`, `arXiv:2512.06140v1`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| **§2.1** AAA (Eqs. 1–4), **§3.3** Table 1, **§3.3.1** `Barycentric`, **§3.4** `Approximation` | `Papers/arxiv_2512_06140/BarycentricAAA.lean` | `barycentricRatFunc`, `barycentricClearedNum`, `barycentricClearedDen`, `barycentricEval_node_and_removable_singularity`, sharp `(n - 1, n - 1)` degree bounds & `degree_num_denom_barycentricRatFunc_eq`, `barycentric_degree_two_nodes_counterexample`, Lagrange reduction `barycentricRatFunc_lagrangeWeight_smul` & `barycentricEval_lagrangeWeight_smul`, Loewner matrix `aaaLoewnerMatrix_mulVec`, unit-sphere SVD characterization `aaaLoewnerMatrix_least_singularVector_iff`, arrowhead pole/root characterizations `isRoot_denom_barycentricRatFunc_iff_det_arrowheadMatrix` & `isRoot_num_barycentricRatFunc_iff_det_arrowheadMatrix`, simple-pole residue `tendsto_sub_mul_barycentricEval_of_simple_pole`, pole-free domain holomorphy `differentiableOn_barycentricEval_of_poles_disjoint`, greedy step `exists_aaaGreedyPoint` & `aaaResidualNorm_snoc_new_node`, and `aaa_intended_domain_rational_witness`. |
| **§2.2** Greedy Thiele (Eqs. 5–6) | `Papers/arxiv_2512_06140/ThieleContinuedFraction.lean` | `thieleEval`, continuant polynomials `thieleNumPoly` & `thieleDenPoly`, forward Wallis–Euler `Fin.snoc` recurrences `thieleNumPoly_snoc` & `thieleDenPoly_snoc`, `thieleRatFunc_eq_algebraMap_div`, inverse-difference iteration `thieleIter`, `thieleWeights` prefix stability `thieleWeights_snoc` & `thieleWeights_take`, backward-induction interpolation `thieleEval_node` & `thieleEval_last_node`, coprime all-node interpolation `forall_ratFunc_eval_thieleRatFunc_eq_of_isCoprime`, and `thiele_unattainable_point_witness`. |
| **§2.2** Thiele rational types, **§3.3** Tables 1–2, **§3.3.2** `Thiele`, **§3.4** `Approximation` | `Papers/arxiv_2512_06140/GreedyThiele.lean` | Sharp parity classification `(m - 1, m - 1)` for `n = 2m - 1` (`degree_num_thieleRatFunc_odd_paper_eq`) and `(m, m - 1)` for `n = 2m` (`degree_num_thieleRatFunc_even_eq`), `thiele_odd_type_counterexample`, `thiele_even_type_counterexample`, `ThieleInterpolant` (`nodes`, `values`, `weights`, `isRoot_denom_thieleInterpolant_iff`, `isRoot_num_thieleInterpolant_iff`), $O(n)$ incremental `ThieleInterpolant.addNode`, Salazar's greedy step `salazarGreedyStep_interpolates_new_node`, `thieleGreedy_lt_tol_iff`, `differentiableOn_thiele_div_of_poles_disjoint`, and `salazarGreedyStep_intended_domain_witness`. |
| **§2.3** Prescribed poles (Eq. 7), **§3.3** Table 1 (`Res(r, z)`), **§3.3.2–3.3.3** `PartialFractions` | `Papers/arxiv_2512_06140/PartialFractions.lean` | `partialFractionEval`, `partialFractionRatFunc`, reduced degrees & poles/roots (`degree_denom_partialFractionRatFunc`, `degree_num_partialFractionRatFunc`, `eval_denom_partialFractionRatFunc_eq_zero_iff`, `isRoot_num_partialFractionRatFunc_iff_of_notMem_range`), `tendsto_sub_mul_partialFractionEval`, circular trapezoidal quadrature `circleTrapezoidalQuad_partialFractionEval_single_pole` & `norm_circleTrapezoidalQuad_partialFractionEval_sub_le`, and general exponential convergence of `Res(r, z)` at isolated simple poles (`exists_exp_bound_circleTrapezoidalQuad_poly_div_simple_pole`, `exists_exp_bound_circleTrapezoidalQuad_ratFunc_eval_simple_pole`). |
| **§2.3** Vandermonde–Arnoldi, **§3.2** `ArnoldiBasis` & `ArnoldiPolynomial` (Listing 1) | `Papers/arxiv_2512_06140/VandermondeArnoldi.lean` | `discreteInner`, `discreteNorm`, printed pseudocode counterexamples (`printedArnoldi_j0_nonorthogonal_counterexample`, `printedArnoldi_j1_inner_index_counterexample`, `printedArnoldiPolyEval_j0_counterexample`), Modified Gram–Schmidt `vandermondeArnoldiQ` & `vandermondeArnoldiH`, Krylov bridge `toScaledEuclidean_vandermondeArnoldiQ`, discrete orthonormality `discreteInner_vandermondeArnoldiQ`, `diagonal_mul_vandermondeArnoldiQ_eq`, `span_vandermondeArnoldiQ_eq_monomial_span`, `arnoldiPolyEval_eq_eval_sum`, and global least-squares optimality `isLeast_arnoldiLeastSquaresPoly` (`B \ f`). |
| **§2.3** & **§3.4** Prescribed-poles linear least squares | `Papers/arxiv_2512_06140/PrescribedPolesArnoldi.lean` | `prescribedPolesDesignMatrix`, `prescribedPolesDesignMatrix_mulVec_apply`, normal equations `isLeast_norm_sq_mulVec_sub_iff_normalEquations`, full column rank `injective_prescribedPolesDesignMatrix_mulVec`, unique least-squares solution `existsUnique_prescribedPoles_leastSquares`, continuum half-distance pole discretization `norm_inv_sub_pole_le_two_mul_of_dist_le_half` & `exists_equispaced_half_distance_pole_discretization`, and `exists_prescribedPoles_intended_domain_witness`. |
