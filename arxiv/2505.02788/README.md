# i-QLS: Quantum-supported Algorithm for Least Squares Optimization in Non-Linear Regression

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical formulation, QUBO reduction, iterative refinement algorithm, and convergence analysis of **i-QLS** from Supreeth Mysore Venkatesh, Antonio Macaluso, Diego Arenas, Matthias Klusch, and Andreas Dengel, *i-QLS: Quantum-supported Algorithm for Least Squares Optimization in Non-Linear Regression* (`arXiv:2505.02788`).

All definitions and theorems are verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems. All sound mathematical components of the paper (problem formulation, normal equations, big-endian binary discretization, exact QUBO reduction, i-QLS algorithm execution traces, exact exponential search-interval contraction, logarithmic interval-precision iteration complexity, and universal Cauchy convergence of weight iterates) are formally proved, while **Lemma 1** (`main.tex:345-347`) is **formally refuted** as stated for general correlated multivariate least squares problems ($d \ge 2$) across every bit precision $m \ge 1$, and **formally proved** on its sharp positive convergence domain (coordinatewise-nearest traces, orthogonal-column / positive-diagonal Gram matrices, and all well-posed 1-feature systems).

## Source & Attribution

- **Title**: *i-QLS: Quantum-supported Algorithm for Least Squares Optimization in Non-Linear Regression*
- **Author(s)**: Supreeth Mysore Venkatesh, Antonio Macaluso, Diego Arenas, Matthias Klusch, Andreas Dengel
- **Copyright**: Copyright © 2025 Supreeth Mysore Venkatesh, Antonio Macaluso, Diego Arenas, Matthias Klusch, Andreas Dengel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02788 (`arXiv:2505.02788v1`, v1); DOI: https://doi.org/10.1007/978-3-031-97629-2_2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### 1. Non-convergence of i-QLS for correlated multivariate features (Lemma 1, `main.tex:345-347`)

Lemma 1 (`main.tex:345-347`, `arXiv:2505.02788`) states that whenever the least squares problem is well-posed (there exists a unique $\mathbf{w}^*$ with $\mathbf{y} = \mathbf{X}\mathbf{w}^*$) and $w_i^* \in [\ell_i^{(0)}, u_i^{(0)}]$ for all $i$, the mean squared error of the i-QLS iterates converges exponentially to $0$ as $k \to \infty$.

The proof (`main.tex:355`) relies on the claim that minimizing the discretized QUBO objective selects the discrete grid point closest to $w_i^*$ in each coordinate. While this coordinatewise decoupling holds when $\mathbf{X}^\top \mathbf{X}$ is diagonal (orthogonal feature columns, including all 1-feature problems $d = 1$), it fails in general for $d \ge 2$ when columns of $\mathbf{X}$ are correlated, even under exact noiseless QUBO minimization and for every bit precision $m \ge 1$:

- Consider the invertible integer matrix $\mathbf{X} = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$ ($\det \mathbf{X} = 1$, symmetric positive definite $\mathbf{X}^\top \mathbf{X}$), unique solution $\mathbf{w}^* = (4/5, 3/5)^\top$, target $\mathbf{y} = \mathbf{X}\mathbf{w}^* = (2, 3/5)^\top$, and enclosing box $[0, 2^m - 1]^2$ (for any $m \ge 1$, containing $\mathbf{w}^*$ strictly in its interior).
- At iteration $k = 1$, the step size is $\delta_i^{(0)} = 1$, so the grid is $\{0, 1, \dots, 2^m - 1\}^2$. The unique global QUBO minimizer is $\mathbf{w}^{(1)*} = (0, 1)^\top$ with $S(0, 1) = 4/25 = 0.16$ (the only other integer point satisfying $w_1 + 2 w_2 = 2$ is $(2, 0)$ with $S(2, 0) = 9/25 = 0.36$, and all other grid points satisfy $S \ge 1$).
- Because the subsequent intervals contract by $q = f(m)(2^m - 1)$ per step, every iterate $k \ge 1$ of every valid trace satisfies $|w_1^{(k)*} - w_1^{(1)*}| < \Delta_1^{(0)} / (2(q - 1)) \le 3/4$ (`Papers.arxiv_2505_02788.IQLSTrace.abs_weight_sub_weight_one_lt` and `Papers.arxiv_2505_02788.counterexample_radius_le`). Thus $w_1^{(k)*} < 3/4 < 4/5 = w_1^*$ for all $k \ge 1$, keeping $\mathrm{SSE} > 1/2000$ and $\mathrm{MSE} > 1/4000$ uniformly for all $k \ge 1$.
- This is formally verified under all standing and local hypotheses in `Papers.arxiv_2505_02788.lemma_convergence_refuted` and `Papers.arxiv_2505_02788.not_lemma_convergence_general`, with joint standing-hypothesis inhabitation verified by `Papers.arxiv_2505_02788.wellPosed_nonvacuity_witness`. An affine rescaling (`Papers.arxiv_2505_02788.lemma_convergence_refuted_unit_box`) shows the same failure occurs inside the fixed symmetric initial box $[-1, 1]^2$ for every $m \ge 1$.
- No downstream results are omitted (Lemma 1 is the sole formal lemma in the compiled paper; the unconditional search-interval contraction `IQLSTrace.intervalWidth_eq` and logarithmic interval-width bound `IQLSTrace.intervalWidth_le_of_log_le` from Section 4 are formalized unconditionally, and exponential MSE convergence is proved on the orthogonal-column / positive-diagonal Gram and 1-feature domains).
- Conversely, whenever each step satisfies coordinatewise nearest-grid-point selection (`Papers.arxiv_2505_02788.IsCoordNearest`), exponential convergence holds for all $m \ge 1$ (`Papers.arxiv_2505_02788.IQLSTrace.tendsto_mse_zero_of_coordNearest`). In particular, exponential convergence holds unconditionally for all consistent systems with positive diagonal Gram matrix $\mathbf{X}^\top \mathbf{X}$ (`Papers.arxiv_2505_02788.IQLSTrace.tendsto_mse_zero_of_diag_gram`, inhabited by `Papers.arxiv_2505_02788.diag_gram_convergence_nonvacuity_witness`) and for every well-posed 1-feature problem (`Papers.arxiv_2505_02788.IQLSTrace.tendsto_mse_zero_one_dim`), including $m = 1$.

### 2. Clarified notations and minor typographical items

- **Algorithm 1 bound-update subscript (`main.tex:337`)**: Algorithm 1 prints $\delta_i^{(k)}$ in the bound-update step of loop iteration $k$, whereas line 323 computes $\delta_i^{(k-1)}$, Eq. (11) (`main.tex:291-309`) uses $\delta_i^{(k-1)}$, and the proof of Lemma 1 (`main.tex:357`) uses $\delta_i^{(k-1)}$. The formalization uses $\delta_i^{(k-1)}$ consistently in `nextLower`, `nextUpper`, and `IQLSTrace`.
- **MSE vs. SSE (`main.tex:346` vs. `main.tex:376`)**: Lemma 1 states convergence of the mean squared error while its proof writes $E^{(k)} = \|Xw^{(k)} - y\|^2$ (the sum of squared errors). Both `sse` and `mse` ($= N^{-1} \cdot \mathrm{sse}$) are defined and proved in parallel; all convergence and refutation theorems apply to both.
- **Empirical sections (`main.tex:531-589`)**: Section 3 reports empirical experiments on synthetic linear data and 20-knot linear splines (with the earlier spline-equation draft lines commented out in `main.tex:104-132`) and contains no additional formal mathematical theorems.

## Module Structure and Source Correspondence

| Module (`Papers/arxiv_2505_02788/`) | Compiled source (`main.tex`) | Key Lean declarations (`Papers.arxiv_2505_02788.*`) |
| :--- | :--- | :--- |
| `LeastSquares.lean` | §2.1 Problem Formulation (`L140-159`), Eq. (1) | `sse`, `mse`, `IsWellPosed`, `normalClosedForm`, `sse_eq_euclideanNorm_sq`, `isMin_sse_iff_normalEq`, `normalClosedForm_isUniqueMin`, `isWellPosed_iff_isUnit_gram`, `sse_eq_sum_diag_sq_of_diag_gram` |
| `QUBO.lean` | §2.2 Discretization & QUBO (`L161-253`), Eqs. (5), (10) | `intervalWidth`, `stepSize`, `binaryDecodeNat`, `binaryDecodeEquiv`, `discretizedWeight`, `quboConst`, `quboLinear`, `quboQuad`, `quboEnergy`, `discretizedSSE_eq_quboEnergy`, `exists_min_discretizedSSE` |
| `Algorithm.lean` | §2.3 i-QLS Algorithm (`L255-342`), Eq. (11), Algorithm 1, Eq. (12) (`L359-376`), §4 (`L619-623`) | `contractionScale`, `contractionFactor`, `nextLower`, `nextUpper`, `IQLSTrace`, `IQLSTrace.weight`, `exists_iqlsTrace`, `IQLSTrace.intervalWidth_eq`, `IQLSTrace.tendsto_intervalWidth_zero`, `IQLSTrace.intervalWidth_le_of_log_le`, `IQLSTrace.abs_weight_sub_weight_one_lt`, `IQLSTrace.exists_tendsto_weight`, `IQLSTrace.tendsto_mse_limit` |
| `Convergence.lean` | Lemma 1 (`L345-382`) | `lemma_convergence_refuted`, `lemma_convergence_refuted_unit_box`, `not_lemma_convergence_general`, `IsCoordNearest`, `isCoordNearest_of_diag_gram`, `IQLSTrace.tendsto_mse_zero_of_coordNearest`, `IQLSTrace.tendsto_mse_zero_of_diag_gram`, `IQLSTrace.tendsto_mse_zero_one_dim`, `wellPosed_nonvacuity_witness`, `diag_gram_convergence_nonvacuity_witness` |
