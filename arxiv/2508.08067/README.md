# Univariate Multinode Shepard Method for Caputo Fractional Derivatives and Bagley–Torvik Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Francesco Dell'Accio, Filomena Di Tommaso, and Ilde Ferrara, *The univariate multinode Shepard method for the Caputo fractional derivatives: from Approximation to the solution of Bagley-Torvik equation* (`arXiv:2508.08067v1`, https://arxiv.org/abs/2508.08067), proved `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Every statement discrepancy recorded below concerns compiled source text in `paper.tex` (`arXiv:2508.08067v1`) and is accompanied by an explicit compiling Lean counterexample on genuine carriers satisfying the standing assumptions of the paper together with a repaired formal declaration.

1. **Section 2.1, Properties (i) and (iii) (`arXiv:2508.08067v1`, `paper.tex`, lines 213, 215)**:
   - *Printed statement*: States $B_{\mu, k}(x_j) = 0$ ($\mu > 0$) and $B_{\mu, k}^{(m)}(x_j) = 0$ ($\mu > m \ge 1$) without restricting $j \notin F_k$ (whereas property (ii) sums over $k \in \mathcal{K}_i$).
   - *Amended statement*: `MultinodeCovering.multinodeBasis_node_of_not_mem` and `MultinodeCovering.iteratedDeriv_multinodeBasis_node_of_not_mem` in `MultinodeBasis.lean` require `j ∉ C.stencilSet k`.
   - *Lean counterexample*: `threeNodeCovering_multinodeBasis_four_zero_node_one` and `deriv_threeNodeCovering_multinodeBasis_four_zero_node_one` in `MultinodeShepard.lean` prove $B_{4, 0}(1) = 1/2 \ne 0$ and $B'_{4, 0}(1) = -2 \ne 0$ at the shared node $x_1 = 1 \in F_0 \cap F_1$ of `threeNodeCovering`.

2. **Section 2.2, General $r$-th derivative Leibniz recursion (`arXiv:2508.08067v1`, `paper.tex`, line 337)**:
   - *Printed statement*: Writes the upper summation index as $n - 1$ ($\sum_{i=0}^{n-1} \binom{r}{i} \cdots$) instead of $r - 1$.
   - *Amended statement*: `MultinodeCovering.iteratedDeriv_multinodeBasis_even_clearedFactor` and `MultinodeCovering.iteratedDeriv_multinodeBasis_even_polyClearedFactor` in `MultinodeBasis.lean` sum over `Finset.range r` ($0 \le i \le r - 1$).
   - *Lean counterexample*: `threeNodeCovering_iteratedDeriv_two_literal_range_counterexample`, `threeNodeCovering_iteratedDeriv_literal_range_counterexample`, and `threeNodeCovering_polyClearedFactor_literal_range_counterexample` in `MultinodeShepard.lean` prove on `threeNodeCovering` ($n = 3, \mu = 4, x = 1/2 \notin X$) at both $r = 2$ (where $n - 1 = 2 = r$, so every derivative order $r - i \ge 0$ is non-negative) and $r = 1$ that the $n - 1$ formula evaluates to $0$ whereas $B''_{4, 0}(1/2) = -80352/68921 \ne 0$ and $B'_{4, 0}(1/2) = -216/1681 \ne 0$.

3. **Section 2.3, Local Lagrange basis product index (`arXiv:2508.08067v1`, `paper.tex`, line 360)**:
   - *Printed statement*: Displays $l_{k, i}(x) = \prod_{\substack{j=1 \\ j \neq k_i}}^p \frac{x - x_j}{x_{k_i} - x_j}$, indexing $j$ over $1, \dots, p$ while excluding $k_i$ rather than indexing over the stencil nodes $x_{k_j}$ ($j \neq i$).
   - *Amended statement*: `MultinodeCovering.localLagrangePoly` and `MultinodeCovering.eval_localLagrangePoly` in `MultinodeShepard.lean` form $\prod_{r' \ne r} (x - x_{k_{r'}})/(x_{k_r} - x_{k_{r'}})$.
   - *Lean counterexample*: `threeNodeCovering_literal_lagrange_counterexample` in `MultinodeShepard.lean` proves on `threeNodeCovering` ($n = 3, s = 2, p = 2$, second stencil $F_1 = \{1, 2\}$, local index $r = 0$ with $k_0 = 1$) that all denominators $x_{k_0} - x_j$ ($j < p, j \ne k_0$) are nonzero ($1 - 0 = 1 \ne 0$), yet at the second stencil node $x_{k_1} = 2$ the literal product evaluates to $2 \ne 0$, violating Eq. (21) (`(threeNodeCovering.localLagrangePoly 1 0).eval 2 = 0`).

4. **Section 4.1, BVP right-hand side boundary index (`arXiv:2508.08067v1`, `paper.tex`, Eq. (34) line 478, Eq. (36) line 502, and Theorem 1 proof display line 545)**:
   - *Printed statement*: Subtracts $A_2(x_j) \gamma_2$ (and in line 545 adds $g_2(x)\gamma_2$) instead of the right-endpoint term $A_n(x_j) \gamma_2$ (and $g_n(x)\gamma_2$).
   - *Amended statement*: `MultinodeCovering.bvpCollocRHS` and `bvp_poly_exactness` in `BagleyTorvik.lean` use index `⟨n - 1, _⟩` ($x_{n-1} = T$ in 0-based indexing).
   - *Lean counterexample*: `bvpCollocRHSLiteral_ne_bvpCollocRHS`, `bvpExample1_threeNode_literal_approx_ne`, and `bvpExample1_threeNode_literal_display_ne` in `BagleyTorvik.lean` prove on `unitThreeNodeCovering` ($n = 3, p = 2, d = 1, \mu = 4$) and `bvpExample1` ($\phi(x) = 1 + x, \gamma_2 = 2$) that the literal right-hand side differs strictly from `bvpCollocRHS`, its reconstructed approximant `bvpCollocApproxLiteral` fails $\tilde{y}_{\mathrm{lit}}(1/2) = 3/2$, and the literal line-545 display evaluates at $x = 1$ to $0 \ne 2 = \phi(1)$.

5. **Section 5.2, Equispaced sliding-window index display (`arXiv:2508.08067v1`, `paper.tex`, line 676)**:
   - *Printed statement*: Prints $F_k = \{x_{(k-1)(d+1-q)}, \dots, x_{k(d+1)-(k-1)q}\}$ for $k = 2, \dots, s - 1$, which gives $d + 2$ nodes per window and exceeds $n = 40$ on the paper's benchmark $n = 40, d = 7, q = 1$.
   - *Amended statement*: `equispacedCovering` in `NodeCoverings.lean` defines window `k` (`0 < k < s - 1`) starting at 0-based index `k * (d - q)` with `d + 1` nodes and `q + 1`-node overlap.
   - *Lean counterexample*: `card_literalEquispacedIndexSet`, `card_literalEquispacedIndexSet_7_1_2`, and `mem_literalEquispacedIndexSet_7_1_6_out_of_range` in `NodeCoverings.lean` verify $|F_k^{\mathrm{lit}}| = d + 2$ (specifically $9 \ne 8$ at $d = 7, q = 1, k = 2$) and $43 \in F_6^{\mathrm{lit}}$ for $n = 40$.

6. **Section 6.1, Pointwise absolute error display (`arXiv:2508.08067v1`, `paper.tex`, line 728)**:
   - *Printed statement*: Prints $E^\alpha(\xi_k) = |y(\xi_k) - (D^\alpha \mathcal{M}_4[y])(\xi_k)|$ with an undifferentiated first term $y(\xi_k)$ instead of $(D^\alpha y)(\xi_k)$.
   - *Amended statement*: `MultinodeCovering.caputoPointwiseError` in `CaputoApproximation.lean` compares `(D^\alpha y)(\xi_k)` against `C.caputoShepardQuad 4 m α y \xi_k`.
   - *Lean counterexample*: `MultinodeCovering.caputoPointwiseError_exp_two_mul_zero_vs_literal` and `unitThreeNodeCovering_literal_pointwiseError_ne_zero` in `CaputoApproximation.lean` prove on the Section 6.1 exponential benchmark $f(t) = \mathrm{e}^{2t}$ at $\xi = 0 \in [0, 1]$ (for any covering $C$ and $\alpha < m$) and for $y(t) = 1$ at $\xi = 1$ that `caputoPointwiseError` equals $0$ whereas $|f(\xi) - (\widetilde{D}^\alpha \mathcal{M}_4[f])(\xi)| = 1 \ne 0$.

7. **Section 6.2, Example 9 (sixth BVP benchmark) left boundary condition (`arXiv:2508.08067v1`, `paper.tex`, line 1106)**:
   - *Printed statement*: Prints $y(0) = 0$ for the benchmark whose exact solution is $y(x) = (1 + x)^{-2}$.
   - *Amended statement*: `bvpExample6` in `AnalyticalSolutions.lean` sets $\gamma_1 = 1 = (1 + 0)^{-2}$, with `bvpExample6_isSolution` proved.
   - *Lean counterexample*: `not_bvpExample6Literal_isSolution` in `AnalyticalSolutions.lean` disproves `bvpExample6Literal.IsSolution bvpExample6Sol`.

8. **Section 6.3, Example 10 (first IVP benchmark) forcing coefficient (`arXiv:2508.08067v1`, `paper.tex`, line 1177)**:
   - *Printed statement*: Prints $h(x) = \frac{1}{200}x^{5/2} + \frac{3}{40\sqrt{\pi}}x + \frac{15}{4}\sqrt{x}$ for $y(x) = x^{5/2}$, whereas $\frac{1}{100}(D^{3/2} x^{5/2})(x) = \frac{1}{100}\frac{15\sqrt{\pi}}{8}x = \frac{3\sqrt{\pi}}{160}x$.
   - *Amended statement*: `ivpExample1Repaired` and `ivpExample1Repaired_isSolution` in `AnalyticalSolutions.lean` use $\frac{3\sqrt{\pi}}{160}x$.
   - *Lean counterexample*: `ivpExample1Literal_op_ne` and `not_ivpExample1Literal_isSolution` in `AnalyticalSolutions.lean` prove pointwise disagreement for all $x \in (0, 1]$ (since $\pi \ne 4$).

9. **Section 6.3, Example 12 (third IVP benchmark) Fresnel normalization mismatch (`arXiv:2508.08067v1`, `paper.tex`, lines 1226–1237)**:
   - *Printed statement*: Pairs the normalized-Fresnel formula $\sqrt{2}\omega^{3/2}(\cos(\omega x) S(\sqrt{2/\pi}(\omega x)^{1/2}) - \sin(\omega x) C(\sqrt{2/\pi}(\omega x)^{1/2}))$ with the unnormalized integrals $S(x) = \int_0^x \sin(t^2)\,\mathrm{d}t$, $C(x) = \int_0^x \cos(t^2)\,\mathrm{d}t$.
   - *Amended statement*: `ivpExample3Normalized` (using normalized `Real.fresnelS`/`Real.fresnelC`) and `ivpExample3Repaired` (using unnormalized `paperFresnelS`/`paperFresnelC` with prefactor $\frac{2}{\sqrt{\pi}}\omega^{3/2}$ and argument $(\omega x)^{1/2}$) in `AnalyticalSolutions.lean`, proved via `ivpExample3Normalized_isSolution` and `ivpExample3Repaired_isSolution`.
   - *Lean counterexample*: `ivpExample3Literal_op_ne_at_one_half` and `not_ivpExample3Literal_one_isSolution` in `AnalyticalSolutions.lean` prove at $\omega = 1, x = 1/2$ that the literal formula fails to solve the differential equation.

Explicit domain and regularity qualifiers made explicit in the Lean statements:
- `BagleyTorvikBVP.AdmissibleCollocation` and `BagleyTorvikIVP.AdmissibleCollocation` in `BagleyTorvik.lean` explicitly record $\mu > 2$ (matching Proposition 2 and Section 6's $\mu = 4$), $n \ge 3$ (BVP) / $n \ge 2$ (IVP), and $d + 1 \le p$ (for local polynomial reproduction up to degree $d$).
- `caputoDerivOrder_rpow_nine_halves` in `CaputoApproximation.lean` records the sharp integrability bound $m \le 5$ (so $(t^{9/2})^{(m)}$ is integrable on $(0, x)$; Section 6.1 uses $\alpha \le 9/5$, i.e., $m \le 2$).
- `ivpExample3Repaired_isSolution` and `ivpExample3Normalized_isSolution` in `AnalyticalSolutions.lean` assume $\omega \ge 0$ so that the real fractional powers $\omega^{3/2}$ and $(\omega x)^{1/2}$ in Example 12 (`paper.tex`, lines 1226–1232; experiments use $\omega \in \{1, 2\pi, 4\pi\}$) are real-valued without complex branch conventions.

## Source & Attribution

- **Title**: *The univariate multinode Shepard method for the Caputo fractional derivatives: from Approximation to the solution of Bagley-Torvik equation*
- **Author(s)**: Francesco Dell'Accio, Filomena Di Tommaso, Ilde Ferrara
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2508.08067 (`arXiv:2508.08067v1`); arXiv math.NA (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Truthful Scope

Every mathematical definition, derivative identity, polynomial reproduction theorem, Gauss–Jacobi Caputo quadrature formula, analytical Caputo evaluation, univariate node-covering construction, continuous Bagley–Torvik BVP/IVP formulation, polynomial solution uniqueness proof, exact analytical benchmark solution, and polynomial collocation exactness theorem across Sections 1–6 of `arXiv:2508.08067v1` is formalized and verified under standard Lean axioms (zero `megatheorem` axioms and zero open-conjecture hypotheses).

The following items are outside the deductive scope:
- Empirical MATLAB floating-point error plots, condition-number tables, and trial-and-error parameter searches in Section 6.
- General analytic existence/convergence theory or global nonsingularity proofs for arbitrary non-polynomial solutions and arbitrary-degree collocation matrices (Theorems 1 and 2 follow the source paper's explicit nonsingularity / full-rank hypotheses, while strict nonsingularity and full column rank are proved explicitly on the benchmark three-node covering `unitThreeNodeCovering`, and exact collocation system satisfaction is proved across all three Section 5 covering families: mixed Equispaced–Chebyshev, equispaced, and mixed Equispaced–Mock-Chebyshev).

## Module Overview

| Section(s) | Module | Main Contents |
|---|---|---|
| §§2.1–2.2 | [`MultinodeBasis.lean`](Papers/arxiv_2508_08067/MultinodeBasis.lean) | `MultinodeCovering`, `multinodeBasis`, partition of unity, $C^m$/$C^\infty$ regularity, $B'_{\mu, k}$, $B''_{\mu, k}$, repaired $r$-th derivative Leibniz recursion |
| §2.3 | [`MultinodeShepard.lean`](Papers/arxiv_2508_08067/MultinodeShepard.lean) | `localLagrangePoly`, `multinodeShepardOp`, `cardinalBasis`, degree-$< p$ polynomial reproduction, $m$-th derivatives, 3-node counterexamples |
| §§1, 3, 6.1 | [`CaputoApproximation.lean`](Papers/arxiv_2508_08067/CaputoApproximation.lean) | Caputo integral formula, Gauss–Jacobi quadrature `caputoShepardQuad`, polynomial exactness, `caputoPointwiseError`, `caputoDerivOrder_sin`, $x^{9/2}$, $e^{2x}$ |
| §§4, 6.2–6.3 | [`AnalyticalSolutions.lean`](Papers/arxiv_2508_08067/AnalyticalSolutions.lean) | `bagleyTorvikOp`, `BagleyTorvikBVP`/`VarBVP`/`IVP`, $\alpha = 3/2$ polynomial uniqueness, all 9 BVP/IVP benchmarks & formalization notes witnesses |
| §4 | [`BagleyTorvik.lean`](Papers/arxiv_2508_08067/BagleyTorvik.lean) | `bvpCollocMatrix`, `bvpCollocRHS`, `bvp_poly_exactness`, `ivpCollocMatrix`, `ivpCollocRHS`, `ivp_poly_exactness`, 3-node & Section 5 covering bridges |
| §5 | [`NodeCoverings.lean`](Papers/arxiv_2508_08067/NodeCoverings.lean) | `mixedECCovering`, `equispacedCovering`, `mixedEMCCovering`, `canonicalMockChebyshevSelector`, `standardMixedEMCCovering`, overlap & benchmark proofs |
