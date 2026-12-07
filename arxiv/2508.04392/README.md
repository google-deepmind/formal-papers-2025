# Explicit Construction of Approximate Kolmogorov Superpositions with $C^2$ Smoothness

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Explicit Construction of Approximate Kolmogorov Superpositions with C2 Smoothness** (`arXiv:2508.04392` / `arXiv:2508.04392v2`) by Lunji Song, Zilan Cheng, Juan Diego Toscano, and Li-Lian Wang.

## Scope & Foundations

All declarations live in `namespace Papers.arxiv_2508_04392` on canonical Mathlib carriers (`EuclideanSpace ℝ (Fin d)`, `HolderOnWith`, `ContDiff ℝ 2`, `ContDiffOn ℝ 2`, `iteratedDeriv 2`, and `Asymptotics.IsBigO`) and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero conjectural hypotheses:

- **Section 2 (Inner functions and Kolmogorov maps)**: shape functions $S$ (`shapeS`) and $P$ (`shapeP`, including Remark 2.1 rational preservation `shapeP_rat`), piecewise $C^2$ strictly increasing generator $\phi$ (`phi`, Lemma 2.1), shifted $C^2$ inner functions $\psi_q$ (Definition 2.1, `innerFun`), and $C^2$ Kolmogorov maps $\Psi_q$ (Definition 2.2 and Remark 2.2, `kolmogorovMap`).
- **Section 3 (Hypercube separation, parameter selection, and outer functions)**: relocated corners, centers, and $(N - d)$-level hypercube coverings (`HypercubeGeometry.lean`), row-major multi-index bijections and carry decompositions (`RowMajorIndexing.lean`), strict monotonicity of the active corner sequence $\boldsymbol{E}_q$ and full-grid center sequence $\boldsymbol{A}_q$ under admissible weights (Lemma 3.1, Remark 3.1, and Theorem 3.1 in `AdmissibleWeights.lean`, `ParameterChoices.lean`, and `RowMajorSeparation.lean`), small-$h$ parameter asymptotics for $\nu^*$ and $\boldsymbol{\lambda}^*$ (Corollary 3.1 in `ParameterChoices.lean`), and globally $C^2$-smooth outer functions $g_q$ and approximate Kolmogorov superpositions $f_N$ (Definition 3.1 and Remark 3.2 in `OuterApproximation.lean`).
- **Section 4 (Convergence rate, parallel evaluation algorithm, and singular benchmark)**: repaired Theorem 4.1 (`MainResult`) pointwise, $L^\infty$ supremum (`sSup`), and $N \to \infty$ uniform convergence bounds on `exactInteriorCube` ($[2h, 1 - 2h] \times [h, 1 - h]^{d-1}$, matching the verbatim constant of `(4.2)`), `interiorCube` ($[h, 1 - h]^d$), and `stripCube` ($[h, 1 - h] \times [0, 1]^{d-1}$), the two-block network ansatz error bound `(4.14)`–`(4.15)` (`twoBlockSuperposition_error_le`, `twoBlockSuperposition_supError_le`), verification of $\alpha$-Hölder continuity and $O(N^{-\alpha})$ convergence on the singular benchmark `(4.13)` (`singularTestFun`), and Algorithm 1 (`ParallelAlgorithm.lean`) cell recovery, gap snapping, exact agreement with $g_q \circ \Psi_q$ on covered non-boundary-row hypercubes, and uniform $O(N^{-\alpha})$ convergence on $[h, 1 - h]^d$.

Empirical surface plots and floating-point timing/error tables (Table 1 and the numerical experiments on `(3.41)` and `(4.12)`) are outside theorem scope; the analytical singular $\alpha$-Hölder test family `(4.13)` is formalized and instantiated in `MainConvergence.lean`. Boundary-cell and row-wrap refinements to Lemma 3.1 and Theorem 4.1, together with compiling counterexamples on $[0, 1]^2$, are documented in [Formalization Notes](#formalization-notes) and `ErrataCounterexamples.lean`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2508_04392/ShapeFunctions.lean` | `shapeS`, `shapeP`, `shapeP_rat` (Remark 2.1), derivatives, monotonicity, bounds, and 1D grid geometry |
| `Papers/arxiv_2508_04392/PiecewiseGenerator.lean` | Piecewise $C^2$ generator `phi`, `phi_contDiff`, `phi_strictMono`, and Lemma 2.1 |
| `Papers/arxiv_2508_04392/InnerFunctions.lean` | Shifted sets, uncovered-level bound, `innerFun` (Definition 2.1), and `kolmogorovMap` (Definition 2.2, Remark 2.2) |
| `Papers/arxiv_2508_04392/AdmissibleWeights.lean` | `IsSepCondition`, `admissibleLambdaSet`, `tailSum` recurrences, and `qLower` / `qUpper` bounds |
| `Papers/arxiv_2508_04392/ParameterChoices.lean` | `nuStar`, `lambdaStar`, closed-form weights (Theorem 3.1), and Corollary 3.1 asymptotics |
| `Papers/arxiv_2508_04392/HypercubeGeometry.lean` | Relocated corners/centers, `hypercubeSet`, mapped corners/centers, and $(N - d)$-level covering |
| `Papers/arxiv_2508_04392/RowMajorIndexing.lean` | Row-major bijections `rowMajorTuple` / `rowMajorIndex` and `activeRowMajorTuple` with carry decompositions |
| `Papers/arxiv_2508_04392/RowMajorSeparation.lean` | `cornerSeq`, `fullCornerSeq`, `abscissaSeq`, Lemma 3.1, Theorem 3.1, and Remark 3.1 |
| `Papers/arxiv_2508_04392/OuterApproximation.lean` | `clampedShapeS`, `sampledVal`, `sampleSeq`, `outerFun`, `approxKST` (Definition 3.1), and global $C^2$ smoothness (Remark 3.2) |
| `Papers/arxiv_2508_04392/MainConvergence.lean` | Repaired Theorem 4.1 (`approxKST_error_*`, `approxKST_supError_*`), two-block ansatz `(4.14)`–`(4.15)`, and singular benchmark `(4.13)` |
| `Papers/arxiv_2508_04392/ParallelAlgorithm.lean` | Algorithm 1 (`algCellIndex`, `algSnapPoint`, `algLayerEval`, `algApproxKST`), exact agreement, and $O(N^{-\alpha})$ convergence |
| `Papers/arxiv_2508_04392/ErrataCounterexamples.lean` | Compiling counterexamples on `EuclideanSpace ℝ (Fin d)` to the unrepaired boundary and row-wrap claims |

## Source & Attribution

- **Title**: *Explicit Construction of Approximate Kolmogorov Superpositions with C2 Smoothness*
- **Author(s)**: Lunji Song, Zilan Cheng, Juan Diego Toscano, Li-Lian Wang
- **Copyright**: Copyright © 2026 Lunji Song, Zilan Cheng, Juan Diego Toscano, Li-Lian Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.04392 (`arXiv:2508.04392` / `arXiv:2508.04392v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Notes on boundary-hypercube and row-major transition hypotheses in *Explicit Construction of Approximate Kolmogorov Superpositions with C2 Smoothness* (`arXiv:2508.04392` / `arXiv:2508.04392v2`). Every item below is accompanied by a compiling genuine-carrier counterexample in `Papers/arxiv_2508_04392/ErrataCounterexamples.lean` satisfying all standing assumptions of the paper, together with the sharp repaired theorem in `Papers/arxiv_2508_04392/`.

1. **Boundary-level endpoint corners in $\boldsymbol{E}_q$ (Eq. (3.12) and Lemma 3.1)**:
   - *Source statement*: Displays $\boldsymbol{E}_q$ over all indices $\boldsymbol{j} \in \{-1, \dots, N - 1\}^d$ and states that $\boldsymbol{E}_q$ is strictly increasing for $1 \le q \le N$ under Eq. (3.13) (while the proof notes removing the degenerate boundary rows when $q = 1, N$).
   - *Boundary behavior*: At $q = 1$, $v_1^{-1} = \tilde{v}_1^{-1} = 0$, so $e_1^{(-1,\dots,-1)} = \tilde{e}_1^{(-1,\dots,-1)} = 0$; at $q = N$, $v_N^{N-1} = \tilde{v}_N^{N-1} = 1$, so $e_N^{(N-1,\dots,N-1)} = \tilde{e}_N^{(N-1,\dots,N-1)} = \sum_{p=1}^d \lambda_p$.
   - *Counterexamples & repair*: Refuted on the full $\{-1, \dots, N - 1\}^d$ grid at $q = 1$ and $q = N$ by `fullCornerSeq_one_zero_eq_one`, `not_strictMono_fullCornerSeq_one`, `fullCornerSeq_last_end_eq`, `not_strictMono_fullCornerSeq_last`, and `not_strictMono_fullCornerSeq_star` (`ErrataCounterexamples.lean`). Proved strictly increasing for all $1 \le q \le N$ on the active non-degenerate hypercube grid `(activeIndexSet N q)^d` (`cornerSeq_strictMono`, `cornerSeq_strictMono_star`), on the full grid for $2 \le q \le N - 1$ (`fullCornerSeq_strictMono_interior`), and on the full $(N + 1)^d$ center sequence $\boldsymbol{A}_q$ for all $1 \le q \le N$ (`abscissaSeq_strictMono`, `abscissaSeq_strictMono_star` in `RowMajorSeparation.lean`).

2. **Boundary hypercube oscillation radius in the Theorem 4.1 proof**:
   - *Source statement*: Bounds $|f(\boldsymbol{x}) - f(\boldsymbol{c}_q^{\boldsymbol{j}})| \le c_\alpha \big(\sqrt{d}(N - 1)\delta / 2\big)^\alpha$ for any $\boldsymbol{x} \in \boldsymbol{C}_q^{\boldsymbol{j}}$.
   - *Boundary behavior*: Because boundary centers are relocated to $c_q^{-1} = 0$ and $c_q^{N-1} = 1$ (Section 3.1, following Eq. (3.4)) rather than geometric midpoints, $|x_p - c_q^{j_p}|$ in a boundary cell $j_p \in \{-1, N - 1\}$ reaches $(q - 1)\delta$ or $(N - q)\delta \le (N - 1)\delta$ rather than $(N - 1)\delta / 2$.
   - *Counterexample & repair*: Refuted at $d = 2, N = 2, q = 2, \alpha = 1, c_1 = 1$ for $f(x_1, x_2) = x_1$ and $\boldsymbol{x} = (\delta, c_2^0) \in \boldsymbol{C}_2^{(-1, 0)}$ by `counterexample_oscf2` (`ErrataCounterexamples.lean`). Repaired via `abs_sub_centerCoord_le_interior` ($\le (h - \delta)/2$ for $0 \le j_p \le N - 2$) and `abs_sub_centerCoord_le` ($\le (N - 1)\delta \le h$ for all $-1 \le j_p \le N - 1$) in `HypercubeGeometry.lean`.

3. **Adjacent center spacing in the Theorem 4.1 proof**:
   - *Source statement*: Bounds $|s_{k+1} - s_k| \le (c_\alpha / N)(N\delta)^\alpha$ for the piece $[\tau_k, \tau_{k+1}]$ containing $\Psi_q(\boldsymbol{x}; \boldsymbol{\lambda}^*)$ when $\boldsymbol{x} \in \boldsymbol{C}_q^{\boldsymbol{j}}$.
   - *Boundary behavior*: Within a row, the distance between the relocated boundary center $c_q^{-1} = 0$ and $c_q^0$ (or $c_q^{N-2}$ and $c_q^{N-1} = 1$) reaches $(3/2)h - \delta/2 > h = N\delta$. Moreover, when $j_1 = -1$ with $\Psi_q(\boldsymbol{x}) < a_q^{\boldsymbol{j}}$ or $j_1 = N - 1$ with $\Psi_q(\boldsymbol{x}) > a_q^{\boldsymbol{j}}$, the enclosing piece $[\tau_k, \tau_{k+1}]$ in $\boldsymbol{A}_q$ connects the end of one row $(N - 1, j_2, \dots)$ to the head of the next row $(-1, j_2', \dots)$, across which $\|\boldsymbol{c}_q^{(N-1,\dots)} - \boldsymbol{c}_q^{(-1,\dots)}\|_2 \ge 1$.
   - *Counterexamples & repair*: Refuted both within a boundary row (`counterexample_bqjest_same_row`) and across consecutive rows (`counterexample_bqjest_cross_row`) in `ErrataCounterexamples.lean`. Repaired via `centerCoord_succ_sub_interior` ($= h$ for $0 \le j \le N - 3$), `centerCoord_succ_sub_bounds` ($\le (3/2)h$ for $-1 \le j \le N - 2$), and `exists_same_row_piece_of_mem_hypercube` ($0 \le j_1 \le N - 2$) in `HypercubeGeometry.lean` and `OuterApproximation.lean` (and likewise for Algorithm 1 Lines 8–13 in `algLayerEval_eq_outerFun_of_mem_hypercube`, `ParallelAlgorithm.lean`).

4. **Covered-level cardinality direction in the Theorem 4.1 proof**:
   - *Source statement*: Writes $\sum_{q \in \mathcal{Q}} |\frac{f(\boldsymbol{x})}{N} - g_q \circ \Psi_q(\boldsymbol{x})| \le \frac{c_\alpha (N - d)}{N} \big(1 + \frac{d^{\alpha/2}}{2^\alpha}\big)(N\delta)^\alpha$ from the lower bound $|\mathcal{Q}| \ge N - d$.
   - *Boundary behavior*: Because $|\mathcal{Q}| \ge N - d$ is a lower bound whereas $|\mathcal{Q}| \le N$ is the upper bound, summing a nonnegative per-level estimate over $\mathcal{Q}$ multiplies by $|\mathcal{Q}| \le N$ (as subsequently used in Eq. (4.2)), and requires avoiding the $x_1 \notin [h, 1 - h]$ row-wrap boundary strip.
   - *Counterexample & repair*: Refuted across all covering sets $\mathcal{Q} \subseteq \{1, \dots, N\}$ of cardinality $\ge N - 2$ by `counterexample_term1_44` (`ErrataCounterexamples.lean`), and repaired using $|\mathcal{Q}| \le N$ inside `MainConvergence.lean`.

5. **Carry center distance in the Theorem 4.1 proof**:
   - *Source statement*: Bounds $\|\boldsymbol{c}_q^{\boldsymbol{i}} - \boldsymbol{c}_q^{\boldsymbol{i}'}\|_2 \le \sqrt{d - 1 + \delta^2}$ for consecutive centers in $\boldsymbol{A}_q$.
   - *Boundary behavior*: At a carry coordinate $p$, the step $c_q^{j_p + 1} - c_q^{j_p}$ between centers equals $h$ in the interior and up to $(3/2)h - \delta/2$ at a boundary-adjacent index (whereas $\delta$ is the gap width between adjacent corners $v_q^{j_p+1} - \tilde{v}_q^{j_p}$).
   - *Counterexample & repair*: Refuted at $d = 2, N = 2, q = 1$ ($k = 2 \to 3$) by `counterexample_cqi_est` (`ErrataCounterexamples.lean`). Repaired by `dist_hypercubeCenter_rowMajor_succ_le` ($\le \sqrt{(d - 1) + ((3/2)h)^2} \le \sqrt{d}$ for $N \ge 2$) in `MainConvergence.lean`, leaving the subsequent gap-level bound `(4.11)` unchanged.

6. **Uniform $L^\infty$ convergence near $x_1 \in \{0, 1\}$ in Theorem 4.1 (Eq. (4.2))**:
   - *Source statement*: Claims $\|f - f_N\|_{L^\infty([0, 1]^d)} \le \big(1 + \frac{d^{\alpha/2}}{2^\alpha} + \frac{2 d^{\alpha/2 + 1}}{N^{1-\alpha}}\big) \frac{c_\alpha}{N^\alpha}$ over the full closed cube $[0, 1]^d$.
   - *Boundary behavior*: For $d = 2$, $f(x_1, x_2) = x_1 \in \mathcal{H}^1([0, 1]^2)$ ($c_1 = 1$), and $\boldsymbol{x}_N = (0, h) \in [0, 1]^2$, one has $\Psi_q(\boldsymbol{x}_N; \boldsymbol{\lambda}^*) = \lambda_2^* h \in [\lambda_1^*, \lambda_2^* \psi_q(c_q^0)] = [a_q^{(N-1, -1)}, a_q^{(-1, 0)}]$ at all $\Theta(N)$ levels $q \ge \lceil (3N + 4)/4 \rceil$, where $g_q$ interpolates between $s_N = 1/N$ (from $x_1 = 1$) and $s_{N+1} = 0$ (from $x_1 = 0$), yielding $|f(\boldsymbol{x}_N) - f_N(\boldsymbol{x}_N)| \ge \frac{1}{6} S(1/9) > 0$ uniformly for all $N \ge 12$.
   - *Counterexamples & repair*: Refuted by `approxKST_boundary_error_ge`, `counterexample_unpatched_theorem_4_1`, and `not_tendsto_approxKST_sup_unitCube` (`ErrataCounterexamples.lean`). Repaired in `MainConvergence.lean` and `ParallelAlgorithm.lean` on three nested domains that exhaust $(0, 1)^d$ (and $(0, 1) \times [0, 1]^{d-1}$) as $N \to \infty$:
     - `approxKST_error_exactInteriorCube` and `approxKST_supError_exactInteriorCube`: verbatim bound `(4.2)` (`exactMainErrorConst`) on $[2h, 1 - 2h] \times [h, 1 - h]^{d-1}$ for $N \ge 4$;
     - `approxKST_error_interiorCube` and `approxKST_supError_interiorCube`: bound `interiorErrorConst` (with $(3/2)^\alpha$ in place of $1$) on $[h, 1 - h]^d$ for $N \ge 2$;
     - `approxKST_error_stripCube` and `approxKST_supError_stripCube`: bound `stripErrorConst` on the full transverse strip $[h, 1 - h] \times [0, 1]^{d-1}$ for $N \ge 2$, together with `approxKST_supError_tendsto_*` as $N \to \infty$;
     - `algPointwiseError_le_interiorCube` and `algPointwiseError_sSup_tendsto_zero`: $O(N^{-\alpha})$ uniform convergence of the gap-snapped parallel Algorithm 1 on $[h, 1 - h]^d$ for $N \ge 3$.
