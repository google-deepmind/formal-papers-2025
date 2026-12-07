# Discrete Differential Principle for Continuous Smooth Function Representation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Guoyou Wang, Yihua Tan, and Shiqi Liu**, *Discrete Differential Principle for Continuous Smooth Function Representation*, `arXiv:2507.09480v1` (2025).

## Formalization Notes

Four statement discrepancies in `sn-article.tex` (`arXiv:2507.09480v1`) are documented in `## Formalization Notes` and backed by explicit counterexamples and amended theorems:
1. **Theorem 3 boundary when $K < 1$ ($N \in \{0, 1\}$)** (`sn-article.tex`, lines 937–974, 1701): counterexamples `theorem3_counterexample_N_eq_zero_K_eq_half` and `theorem3_counterexample_N_eq_one_K_eq_half`; verified verbatim for $N \ge 2$ (`abs_sub_estimatedFuncRepr_le_of_two_le`) and repaired for all $N$ via `abs_sub_estimatedFuncRepr_le_of_one_le` ($K \ge 1$) and `abs_sub_estimatedFuncRepr_le_of_max` ($|\zeta - x_0| \le \max(K, 1) h$).
2. **Omitted penultimate difference level in the difference pyramid** (`sn-article.tex`, line 354): counterexample `differencePyramid_source_last_level_counterexample`; repaired by including $D_m = G_{m-1} - U(G_m)$ before $D_{m+1} = G_m$ in `differencePyramid`.
3. **Missing $1 / i!$ factorial factor in bivariate Taylor coefficients and derivative recovery** (`sn-article.tex`, lines 1008, 1045, 1085, 1098): counterexample `bivariate_unscaled_taylor_counterexample`; repaired in `bivariateTaylorCoeff` and `estimatedBivariatePartialDeriv`.
4. **Off-by-one term count $m = (n^2 + 3n)/2$ in the triangular ZigZag expansion** (`sn-article.tex`, line 1045): verified by `triangularCount_source_off_by_one` and repaired to `triangularCount N = (N + 1) * (N + 2) / 2 = (N ^ 2 + 3 * N) / 2 + 1`.

This document records four mathematical statement discrepancies and minor typographical notes identified while formalizing **Guoyou Wang, Yihua Tan, and Shiqi Liu**, *Discrete Differential Principle for Continuous Smooth Function Representation* (`arXiv:2507.09480v1`, `sn-article.tex`).

---

### 1. Theorem 3: Derivative Bound Domain when $K < 1$ ($N \in \{0, 1\}$)

- **Source location**: `sn-article.tex` (`arXiv:2507.09480v1`), the unnumbered `Method` section, Theorem 3 (lines 937–974) and Appendix C (`Proof`, lines 1652–1705).
- **Statement in source**: Theorem 3 assumes that $|f^{(N+1)}(\zeta)| < M$ for all $\zeta$ satisfying $|\zeta - x_0| \le K h$ (where $K > 0$ and $h > 0$), that the $N + 1$ sample points satisfy $|x_r - x_s| \ge h$ ($\forall r \ne s$) and $|x_r - x_0| \le K h$, and concludes that for every evaluation point $x$ with $|x - x_0| \le h$,
  $$|f(x) - f_N^e(x)| \le M h^{N+1} \left( \frac{K^{N+1}(K+1)^N}{N!} + \frac{1}{(N+1)!} \right).$$
- **Formalization note**: In the second term of line 1701 of the proof, the Taylor remainder $|R_N(x)| = \left|\frac{f^{(N+1)}(\zeta)}{(N+1)!} (x - x_0)^{N+1}\right|$ at an evaluation point $|x - x_0| \le h$ has intermediate point $\zeta$ between $x_0$ and $x$ (so $|\zeta - x_0| \le |x - x_0| \le h$) and is bounded by $\frac{M h^{N+1}}{(N+1)!}$.
  - For every truncation degree $N \ge 2$, having $N + 1$ points with pairwise distance $\ge h > 0$ inside $[x_0 - K h, x_0 + K h]$ automatically implies $N \le 2 K$ (`Papers.arxiv_2507_09480.natCast_le_two_mul_of_pairwise_dist_ge`), and hence $K \ge N / 2 \ge 1$ (`Papers.arxiv_2507_09480.one_le_of_two_le_of_pairwise_dist_ge`). Consequently, $[x_0 - h, x_0 + h] \subseteq [x_0 - K h, x_0 + K h]$, and Theorem 3 holds verbatim under the paper's exact hypotheses for all $N \ge 2$.
  - When $N \in \{0, 1\}$ and $K < 1$ (for example, $K = 1/2$ with $x_0 = 0, h = 1$), the sampling interval $[x_0 - K h, x_0 + K h] = [-1/2, 1/2]$ is strictly smaller than the evaluation interval $[x_0 - h, x_0 + h] = [-1, 1]$, so bounding $|f^{(N+1)}(\zeta)|$ only on $|\zeta - x_0| \le K h$ does not bound $|f^{(N+1)}(\zeta)|$ on $(K h, h]$.
- **Lean counterexamples for $N = 0$ and $N = 1$ with $K = 1/2$**:
  - `Papers.arxiv_2507_09480.theorem3_counterexample_N_eq_zero_K_eq_half` in `Papers/arxiv-2507.09480/UnivariateOperator.lean` verifies that for $N = 0$, $x_0 = 0$, $h = 1$, $K = 1/2$, $M = 1$, single sample node `equidistantNodes 0 1 0` ($x_0 = 0$), $f(t) = \frac{7}{4} t^4$, and evaluation point $y = 1$: $|f'(\zeta)| = 7|\zeta|^3 \le 7/8 < 1 = M$ on $|\zeta| \le 1/2$, yet $|f(1) - f_0^e(1)| = 7/4 > 3/2 = M h^1 \left(\frac{K^1(K+1)^0}{0!} + \frac{1}{1!}\right)$.
  - `Papers.arxiv_2507_09480.theorem3_counterexample_N_eq_one_K_eq_half` in `Papers/arxiv-2507.09480/UnivariateOperator.lean` verifies that for $N = 1$, $x_0 = 0$, $h = 1$, $K = 1/2$, $M = 1$, symmetric equidistant sample nodes `equidistantNodes 0 1 1` ($\{-1/2, 1/2\}$), $f(t) = t^8$, and evaluation point $y = 1$: $|f''(\zeta)| = 56 \zeta^6 \le 7/8 < 1 = M$ on $|\zeta| \le 1/2$, yet $|f(1) - f_1^e(1)| = 255/256 > 7/8 = M h^2 \left(\frac{K^2(K+1)}{1!} + \frac{1}{2!}\right)$.
- **Verified Lean formulations**:
  - `Papers.arxiv_2507_09480.abs_sub_estimatedFuncRepr_le_of_two_le` (and `abs_sub_estimatedFuncRepr_le_of_two_le_of_lt`): proves Theorem 3 under the paper's verbatim hypotheses for all $N \ge 2$ (deriving $1 \le K$ automatically from node separation).
  - `Papers.arxiv_2507_09480.abs_sub_estimatedFuncRepr_le_of_one_le`: proves Theorem 3 for all $N \in \mathbb{N}$ when $1 \le K$.
  - `Papers.arxiv_2507_09480.abs_sub_estimatedFuncRepr_le_of_max`: proves Theorem 3 for all $N \in \mathbb{N}$ and all $K > 0$ when $|f^{(N+1)}(\zeta)| \le M$ holds on $|\zeta - x_0| \le \max(K, 1) h$.

---

### 2. Main Body (`The differential operator for function representation`): Omitted Penultimate Difference Level in the Difference Pyramid

- **Source location**: `sn-article.tex` (`arXiv:2507.09480v1`), the unnumbered `Main Body` section (lines 348–355).
- **Statement in source**: Starting from filtered signals $G_1, G_2, \dots, G_m$, the source defines the difference pyramid by
  $$D_1 = F - 2\times\mathrm{upsampling}(G_1), \quad D_2 = G_1 - 2\times\mathrm{upsampling}(G_2), \quad \dots, \quad D_{m-1} = G_{m-2} - 2\times\mathrm{upsampling}(G_{m-1}), \quad D_m = G_m.$$
- **Formalization note**: Jumping from $D_{m-1} = G_{m-2} - U(G_{m-1})$ directly to $D_m = G_m$ omits the difference level $G_{m-1} - U(G_m)$ (so $G_{m-1}$ fails to cancel against $U(G_{m-1})$ upon reconstruction). For $m$ filtered levels $G_1, \dots, G_m$, exact multi-resolution reconstruction requires $(m + 1)$ difference levels with $D_m = G_{m-1} - U(G_m)$ and $D_{m+1} = G_m$ (equivalently, an $m$-level difference pyramid $D_1, \dots, D_m$ uses $m - 1$ filtered levels $G_1, \dots, G_{m-1}$ with $D_m = G_{m-1}$).
- **Lean counterexample & amended theorems**:
  - `Papers.arxiv_2507_09480.differencePyramid_source_last_level_counterexample` in `Papers/arxiv-2507.09480/MultiResolutionPyramid.lean` exhibits $F(n) = n^2$ with the 3-tap mean filter `meanKernel3`, $2\times$ downsampling `downsample2`, and $2\times$ linear upsampling `linearUpsample2` at $m = 2$, where $(D_1 + U(D_2))(0) = 8/3 \ne 0 = F(0)$.
  - `Papers.arxiv_2507_09480.differencePyramid`, `Papers.arxiv_2507_09480.reconstructPyramid_differencePyramid`, `Papers.arxiv_2507_09480.sum_iter_linear_differencePyramid`, `Papers.arxiv_2507_09480.sum_linearUpsample2_differencePyramid_filteredPyramid`, and `Papers.arxiv_2507_09480.sum_differencePyramid_id` establish exact reconstruction for arbitrary (possibly nonlinear) and linear upsampling operators.

---

### 3. Appendix A (`The differential operator for multivariate functions`): Missing $1 / i!$ Factorial Factor in Bivariate Taylor Coefficients and Derivative Recovery

- **Source location**: `sn-article.tex` (`arXiv:2507.09480v1`), Appendix A ("The differential operator for multivariate functions", compiled Equations (31)–(41); lines 1005–1008, 1045, 1085, 1098).
- **Statement in source**: The source writes the degree-$N$ bivariate Taylor expansion as $f(x, y) = \sum_{i=0}^N \sum_{j=0}^i a_{i,j} h^j k^{i-j} + R_N$ with $a_{i,j} = C_i^j \frac{\partial^i f(x_0, y_0)}{\partial x^j \partial y^{i-j}}$, and consequently writes the exact and estimated partial derivative recovery formulas as $\frac{\partial^i f(x, y)}{\partial x^j \partial y^{i-j}}\big|_{(x_0, y_0)} = \frac{g_l(x_0, y_0)}{C_i^j}$ and ${\frac{\partial^i f(x, y)}{\partial x^j \partial y^{i-j}}\big|_{(x_0, y_0)}}^e = \frac{g_l^e(x_0, y_0)}{C_i^j}$.
- **Formalization note**: Since the degree-$i$ term of $(h \partial_x + k \partial_y)^i f / i!$ is $\frac{1}{i!} \binom{i}{j} \frac{\partial^i f}{\partial x^j \partial y^{i-j}} h^j k^{i-j} = \frac{1}{j!(i - j)!} \frac{\partial^i f}{\partial x^j \partial y^{i-j}} h^j k^{i-j}$, the factor $1 / i!$ is missing from $a_{i,j}$ (for $i \ge 2$), and correspondingly the partial derivative recovery formula requires multiplying by $i!$:
  $$\frac{\partial^i f(x_0, y_0)}{\partial x^j \partial y^{i-j}} = \frac{i! \, g_l(x_0, y_0)}{\binom{i}{j}} = j! (i - j)! \, g_l(x_0, y_0).$$
- **Lean counterexample & amended theorems**:
  - `Papers.arxiv_2507_09480.bivariate_unscaled_taylor_counterexample` in `Papers/arxiv-2507.09480/BivariateOperator.lean` verifies on $f(x, y) = x^2$ at $(0, 0)$ with $(h, k) = (1, 0)$ and $N = 2$ that the unscaled Taylor sum evaluates to $2 \ne 1 = f(1, 0)$ and $a_{2,2} / \binom{2}{2} = 1 \ne 2 = \frac{\partial^2 f}{\partial x^2}(0, 0)$.
  - `Papers.arxiv_2507_09480.bivariateTaylorCoeff` includes `/ (i.factorial : ℝ)`, bridged identically to `NumericalAnalysis.taylorPoly2D` in `Papers.arxiv_2507_09480.bivariateTruncatedTaylor_eq_taylorPoly2D`.
  - `Papers.arxiv_2507_09480.estimatedBivariatePartialDeriv` and `Papers.arxiv_2507_09480.exactBivariatePartialDeriv_eq` include the $i! = (p_l + q_l)!$ factor, and `Papers.arxiv_2507_09480.estimatedBivariatePartialDeriv_eq_partialDeriv2D_of_poly` in `Papers/arxiv-2507.09480/BivariateGridInversion.lean` proves exact recovery of `NumericalAnalysis.partialDeriv2D`.

---

### 4. Appendix A (`The differential operator for multivariate functions`): Off-by-One Term Count $m = \frac{n^2 + 3n}{2}$ in the Triangular ZigZag Expansion

- **Source location**: `sn-article.tex` (`arXiv:2507.09480v1`), Appendix A, line 1045.
- **Statement in source**: Indexing the triangular ZigZag order by $l = \frac{i^2 + i}{2} + j$ for $0 \le i \le n$ and $0 \le j \le i$, the source writes that the $m$-dimensional vector $G_m(x_0, y_0)$ has dimension $m = \frac{n^2 + 3n}{2}$ with $l = 0, 1, 2, \dots, m - 1$.
- **Formalization note**: The final degree-$n$ entry $(i, j) = (n, n)$ has 0-based index $l(n, n) = \frac{n(n + 1)}{2} + n = \frac{n^2 + 3n}{2}$, so the number of monomials of total degree at most $n$ is $l(n, n) + 1 = \frac{n^2 + 3n}{2} + 1 = \frac{(n + 1)(n + 2)}{2}$ (for example, $n = 0$ gives $1$ term rather than $0$, and $n = 2$ gives $6$ terms rather than $5$).
- **Lean verification & amended theorems**:
  - `Papers.arxiv_2507_09480.triangularCount_source_off_by_one` in `Papers/arxiv-2507.09480/BivariateOperator.lean` proves `zigzagIndex N N = (N ^ 2 + 3 * N) / 2` and `(N ^ 2 + 3 * N) / 2 < triangularCount N`.
  - `Papers.arxiv_2507_09480.triangularCount`, `Papers.arxiv_2507_09480.triangularEquiv`, `Papers.arxiv_2507_09480.triangularExps`, and `Papers.arxiv_2507_09480.bivariateTruncatedTaylor_eq_bivariatePolyEval_triangular` establish the exact bijection between `Fin (triangularCount N)` and `{(p, q) : ℕ × ℕ // p + q ≤ N}`.

---

### 5. Minor Typographical & Grid Non-Degeneracy Notes

- **Theorems 2 & 3 prose (`sn-article.tex`, lines 897, 902, 916, 942, 956)**: The prose repeats "from the neighborhood of 0" and "$\zeta$ is between $0$ and $x$" from Theorem 1 instead of $x_0$, and writes $f(x_0), \dots, f(x_N)$ in the column vector alongside 1-based sample points $x_1, \dots, x_{N+1}$. Our Lean definitions use canonical 0-based `Fin (N + 1) → ℝ` centered at arbitrary $x_0 \in \mathbb{R}$.
- **Line 1078 (`sn-article.tex`, `eqn:example of m=9 inverse`)**: Prints $G_9(x_0, y_0) = A_{9\times 9}^{-1} G_9(x_0, y_0)$ instead of $A_{9\times 9}^{-1} F_9$ (as written in `eqn: inverse` immediately below).
- **Invertibility of $A_{m\times m}$ (`sn-article.tex`, line 1080)**: Invertibility of the $N^2 \times N^2$ design matrix requires distinct horizontal and vertical grid offsets (for the symmetric $3 \times 3$ grid, $\det(A_{9\times 9}) = 64 h^9 k^9$, proved in `det_bivariateDesignMatrix_phi9`, which is nonzero iff $h \ne 0$ and $k \ne 0$, proved in `isUnit_bivariateDesignMatrix_phi9` and generalized to all $N \ge 1$ in `isUnit_bivariateDesignMatrix_tensorEquidistant`).

## Source & Attribution

- **Title**: *Discrete Differential Principle for Continuous Smooth Function Representation*
- **Author(s)**: Guoyou Wang, Yihua Tan, Shiqi Liu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2507.09480 (`arXiv:2507.09480v1`); arXiv cs.LG (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All mathematical definitions, theorems, propositions, equations, and analytical examples from the compiled paper (`arXiv:2507.09480v1`, `sn-article.tex`) are formalized in `namespace Papers.arxiv_2507_09480` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s, anchored on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Mathlib.Analysis.Calculus.Taylor`, `TauCeti.Analysis.Calculus.Taylor.Basic`, `Mathlib.LinearAlgebra.Vandermonde`, `Mathlib.LinearAlgebra.Matrix.Kronecker`, `Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution`, and `PaperLib.NumericalAnalysis.Approximation.BivariateTaylor`):

1. **Univariate Discrete Differential Operator & Vandermonde Inverse Theory**:
   - Truncated Taylor polynomial $f_N(x) = \sum_{n=0}^N a_n (x - x_0)^n$ with $a_n = f^{(n)}(x_0) / n!$ (`taylorCoeff`, bridged to `taylorCoeffWithin`) and Lagrange remainder $R_N(x) = \frac{f^{(N+1)}(\zeta)}{(N+1)!} (x - x_0)^{N+1}$.
   - Shifted Vandermonde matrix $W_N$ on $N + 1$ sample points $x_0, \dots, x_N$, estimated Taylor coefficient vector $a^e = W_N^{-1} (f(x_j))_{j=0}^N$, derivative estimator ${f^{(i)}(x_0)}^e = i! \, a^e_i$, local function representation $f_N^e(y) = \sum_{i=0}^N a^e_i (y - x_0)^i$, and exact residual decomposition $a^e = a + W_N^{-1} (R_N(x_j))_{j=0}^N$.
   - Explicit formula for the inverse Vandermonde matrix $(W_N^{-1})_{i,j} = \frac{(-1)^{N-i} e_{N-i}(\{y_0, \dots, y_N\} \setminus \{y_j\})}{\prod_{m \ne j} (y_j - y_m)}$ in terms of punctured elementary symmetric polynomials, and the entrywise upper bound $|(W_N^{-1})_{i,j}| \le \binom{N}{N-i} K^{N-i} h^{-i}$ under pairwise node spacing $|x_r - x_s| \ge h > 0$ and radius bound $|x_r - x_0| \le K h$.
   - Node-packing inequality $N \le 2 K$ for any $N + 1$ points separated by $\ge h > 0$ inside $[x_0 - K h, x_0 + K h]$ (implying $K \ge 1$ whenever $N \ge 2$), together with the symmetric equidistant sampling grid $x_j = x_0 + (j - N/2) h$ attaining $K = N / 2$ and its closed-form superfactorial Vandermonde determinant $\det(W_N) = h^{N(N+1)/2} \prod_{k=1}^N k!$.

2. **Error Bounds for Derivative Estimation and Function Representation (Theorems 1, 2, and 3)**:
   - **Theorem 1** (`abs_estimatedTaylorCoeff_zero_sub_le`, `abs_estimatedDeriv_zero_sub_le`): error bounds at $x_0 = 0$,
     $$|a^e_i - a_i| \le \frac{M \binom{N}{i} K^{2N+1-i} h^{N+1-i}}{N!}, \qquad \left|{f^{(i)}(0)}^e - f^{(i)}(0)\right| \le \frac{M K^{2N+1-i} h^{N+1-i}}{(N-i)!}.$$
   - **Theorem 2** (`abs_estimatedTaylorCoeff_sub_le`, `abs_estimatedDeriv_sub_le`, and equidistant specialization `abs_estimatedDeriv_equidistantNodes_sub_le`): error bounds at an arbitrary center $x_0 \in \mathbb{R}$,
     $$|a^e_i - a_i| \le \frac{M \binom{N}{i} K^{2N+1-i} h^{N+1-i}}{N!}, \qquad \left|{f^{(i)}(x_0)}^e - f^{(i)}(x_0)\right| \le \frac{M K^{2N+1-i} h^{N+1-i}}{(N-i)!}.$$
   - **Theorem 3** (`abs_sub_estimatedFuncRepr_le_of_two_le`, `abs_sub_estimatedFuncRepr_le_of_one_le`, `abs_sub_estimatedFuncRepr_le_of_max`, and equidistant specialization `abs_sub_estimatedFuncRepr_equidistantNodes_le`): local function representation error bound for $|y - x_0| \le h$,
     $$\left|f(y) - f_N^e(y)\right| \le M h^{N+1} \left(\frac{K^{N+1}(K+1)^N}{N!} + \frac{1}{(N+1)!}\right).$$
   - **Benchmark Non-Vacuity Witnesses**: concrete instantiations of Theorems 1–3 on the paper's experimental test signals $f(x) = e^{2x}$ ($N = 10, K = 5, h = 1/2$) and $f(x) = \sin(x)\sin(10x)$ ($N = 6, K = 3, h = 1/4$).

3. **Multi-Resolution Difference-Pyramid Encoding (`Main Body`)**:
   - Discrete convolution `discreteConv` (bridged to `DiscreteConvolution.addRingConvolution`), 3-tap symmetric mean filter `meanKernel3`, symmetric Gaussian filter `gaussianKernel3`, $2\times$ downsampling `downsample2`, $2\times$ linear upsampling `linearUpsample2` / `linearUpsample2LM`, and filtered pyramid $G_1, G_2, \dots$.
   - Difference pyramid $D_1 = F - U(G_1)$, $D_{k+1} = G_k - U(G_{k+1})$, $D_{m+1} = G_m$, bottom-up recursive reconstruction `reconstructPyramid_differencePyramid`, closed-form iterated linear reconstruction $\sum_{k=0}^{m+1} U^k(D_k) = F$ (`sum_iter_linear_differencePyramid`, `sum_linearUpsample2_differencePyramid_filteredPyramid`, `sum_differencePyramid_id`), levelwise Taylor estimator $a^e = \sum_{k} W_{N, D_k}^{-1} D_k(x^{(k)})$, and exact recovery theorems.

4. **Bivariate Differential Operator, ZigZag Basis & Kronecker-Vandermonde Recovery (Appendix A)**:
   - Bivariate Taylor coefficients $a_{i,j} = \binom{i}{j} \frac{\partial^i f(x_0, y_0)}{\partial x^j \partial y^{i-j}} / i!$ (`bivariateTaylorCoeff`), truncated Taylor polynomial $f_N(x_0 + h, y_0 + k)$ (`bivariateTruncatedTaylor`, bridged to `NumericalAnalysis.taylorPoly2D`), directional Lagrange remainder $R_N$ (`exists_bivariateRemainder_lagrange`), and the polar/Euclidean bound
     $$|R_N| \le \frac{M \rho^{N+1}}{(N+1)!} (|\cos\alpha| + |\sin\alpha|)^{N+1} \le \frac{2^{(N+1)/2}}{(N+1)!} M \rho^{N+1}.$$
   - ZigZag triangular scanning index $l(i, j) = \frac{i(i+1)}{2} + j$, exact triangular term count $\frac{(N+1)(N+2)}{2}$, explicit bijection `triangularEquiv`, bivariate monomial basis $\Phi_m(h, k)$, design matrix $A_{m \times m}$, equivalence between full rank (invertibility) of $A_{m \times m}$ and unique solvability of $A_{m \times m} G_m = F_m$ for all $F_m$, exact and estimated coefficient and partial derivative recovery, and Kronecker-Vandermonde proof that $A_{N^2 \times N^2}$ (including general $N \times N$ uniform Cartesian grids and the paper's concrete $m = 9$, $3 \times 3$ basis $\Phi_9(h, k) = [1, h, k, h^2, hk, k^2, h^2 k, h k^2, h^2 k^2]$) is invertible on any Cartesian grid of distinct offsets.

## Section-to-Module Mapping

| Paper Section (`arXiv:2507.09480v1`, `sn-article.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Main Body (`The differential operator for univariate functions` & `for function representation`, Eq. 1–7); Method (Eq. 9–12); Appendix B.3; Appendix C | `Papers/arxiv-2507.09480/VandermondeInverse.lean` | `taylorCoeff`, `monomialVec`, `truncatedTaylor`, `taylorRemainder`, `vandermondeMatrix`, `estimatedTaylorCoeff`, `estimatedDeriv`, `estimatedFuncRepr`, `estimatedTaylorCoeff_eq_add_inv_mulVec_remainder`, `puncturedEsymm`, `vandermonde_inv_apply`, `vandermondeMatrix_inv_apply`, `abs_vandermonde_inv_apply_le`, `abs_vandermondeMatrix_inv_apply_le`, `natCast_le_two_mul_of_pairwise_dist_ge`, `one_le_of_two_le_of_pairwise_dist_ge`, `equidistantNodes`, `det_vandermondeMatrix_equidistantNodes` |
| Method (Theorems 1–3, Eq. 13–30); Appendix B.1 (`Experiments on exponential function`) & B.2 (`Experiments on double sideband suppressed carrier modulated signal`); Appendix C (`Proof`) | `Papers/arxiv-2507.09480/UnivariateOperator.lean` | `exists_taylorRemainder_lagrange`, `abs_taylorRemainder_le`, `abs_taylorRemainder_le_of_ball`, `estimatedFuncRepr_eval_sample`, `estimatedTaylorCoeff_eq_taylorCoeff_of_taylorRemainder_eq_zero`, `abs_estimatedTaylorCoeff_zero_sub_le`, `abs_estimatedDeriv_zero_sub_le`, `abs_estimatedTaylorCoeff_sub_le`, `abs_estimatedDeriv_sub_le`, `abs_estimatedDeriv_equidistantNodes_sub_le`, `sum_choose_mul_pow_two_mul_add_one_sub`, `abs_sub_estimatedFuncRepr_le_of_max`, `abs_sub_estimatedFuncRepr_le_of_one_le`, `abs_sub_estimatedFuncRepr_le_of_two_le`, `abs_sub_estimatedFuncRepr_equidistantNodes_le`, `theorem3_counterexample_N_eq_zero_K_eq_half`, `theorem3_counterexample_N_eq_one_K_eq_half`, `expTwoX_satisfies_theorem2_and_theorem3`, `dsbModulatedSignal_satisfies_theorems` |
| Main Body (`Multi-resolution encoding method`, Eq. 8, lines 346–392) | `Papers/arxiv-2507.09480/MultiResolutionPyramid.lean` | `discreteConv`, `discreteConv_eq_addRingConvolution`, `meanKernel3`, `gaussianKernel3`, `downsample2`, `linearUpsample2`, `linearUpsample2LM`, `filteredPyramid`, `filteredPyramidFin`, `differencePyramid`, `reconstructPyramid`, `reconstructPyramid_differencePyramid`, `sum_iter_linear_differencePyramid`, `sum_linearUpsample2_differencePyramid_filteredPyramid`, `sum_differencePyramid_id`, `differencePyramid_source_last_level_counterexample`, `levelEstimatedTaylorCoeff`, `multiResEstimatedTaylorCoeff`, `multiResEstimatedDeriv`, `multiResEstimatedFuncRepr`, `multiResEstimatedTaylorCoeff_const_grid`, `multiResEstimatedTaylorCoeff_differencePyramid_id`, `multiResEstimatedTaylorCoeff_addMonoidHom_filteredPyramid`, `multiRes_pyramid_nonvacuity_witness` |
| Appendix A (`The differential operator for multivariate functions`, Figure 2, Eq. 31–35, lines 1003–1055) | `Papers/arxiv-2507.09480/BivariateOperator.lean` | `bivariateTaylorCoeff`, `bivariateTaylorCoeff_eq_inv_factorial_mul`, `dirDiff2D_eq_sum_pow_fst_snd`, `bivariateTruncatedTaylor`, `bivariateTruncatedTaylor_eq_taylorPoly2D`, `bivariateRemainder`, `exists_bivariateRemainder_lagrange`, `abs_bivariateRemainder_polar_le`, `abs_bivariateRemainder_polar_le_sqrt_two`, `abs_bivariateRemainder_le_sqrt_sq_add_sq`, `bivariate_unscaled_taylor_counterexample`, `zigzagIndex`, `zigzagIndex_injective_of_le`, `triangularCount`, `triangularCount_source_off_by_one`, `triangularEquiv`, `triangularExps`, `bivariateBasisVec`, `bivariatePolyEval`, `bivariateTruncatedTaylor_eq_bivariatePolyEval_triangular` |
| Appendix A (`The differential operator for multivariate functions`, Eq. 36–41, lines 1050–1099) | `Papers/arxiv-2507.09480/BivariateGridInversion.lean` | `bivariateDesignMatrix`, `bivariateDesignMatrix_mulVec`, `isUnit_bivariateDesignMatrix_iff_forall_existsUnique`, `inv_bivariateDesignMatrix_mulVec_eval`, `exactBivariateTaylorVec`, `exactBivariatePartialDeriv_eq`, `bivariateSampleVec`, `estimatedBivariateCoeff`, `estimatedBivariatePartialDeriv`, `estimatedBivariatePartialDeriv_eq_partialDeriv2D_of_poly`, `det_kronecker_vandermonde`, `isUnit_bivariateDesignMatrix_of_tensorGrid`, `tensorEquidistantGrid`, `isUnit_bivariateDesignMatrix_tensorEquidistant`, `phi9Exps`, `phi9Equiv`, `phi9SymmetricGrid`, `det_bivariateDesignMatrix_phi9`, `isUnit_bivariateDesignMatrix_phi9`, `bivariateExp_satisfies_remainder_bounds`, `phi9_partialDeriv2D_recovery_witness` |
| Top-level Paper Export | `Papers/arxiv-2507.09480.lean` | Re-exports all modules above |
