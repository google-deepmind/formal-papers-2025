# Formalization of *On a spherically lifted spin model at finite temperature* (`arXiv:2506.02220`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On a spherically lifted spin model at finite temperature*
- **Author(s)**: Xun Tang, Yuehaw Khoo, Lexing Ying
- **Copyright**: Copyright © 2025 Xun Tang, Yuehaw Khoo, Lexing Ying (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.02220v1 (`arXiv:2506.02220v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2506_02220` and are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero imported external axioms. All 11 theorem/proposition environments in `main.tex` (Theorems 1–5 and Propositions 2.1, 2.2, 2.3, 3.1, 3.2, 4.1) and their supporting identities are formalized, including direct Lean proofs of the cited external results from Eaton (1983, Propositions 7.3, 7.5, and 7.6), Evans–Gariepy (coarea radial shell limit), and Sun (1991, Theorem 1.1 local Cholesky perturbation bound).

Two local statement discrepancies in the compiled preprint (Proposition 3.2 missing a local quadratic curvature hypothesis, and Equation (25) transposing $R$ in the trace exponent), together with the radial-shell Dirac-delta normalization convention in `partitionFunction`, are documented in [Formalization Notes](#formalization-notes); all main theorems (Theorems 1–5) remain sound and are proved in full using the repaired versions.

### Radial Shell & Dirac-Delta Normalization Convention

In the formalization of `boltzmannWeight`, `partitionFunction`, `strictLowerDensity`, and `strictUpperDensity`, the spherical constraint $\prod_{i=1}^k \delta(1 - \|x_i\|^2)$ is interpreted via the radial shell limit $\lim_{t \to 0^+} t^{-1} \int_{\mathbb{R}^n} q(x)\,\mathbf{1}_{[1, 1+t]}(\|x\|)\,dx = \omega_n \int_{\mathbb{S}^{n-1}} q(\theta)\,d\sigma(\theta)$ of Proposition 2.2, matching the $2^k C_{n,k}$ prefactor explicitly written in Equation (7) (`main.tex:156`) and Equation (24) (`main.tex:589`). As in the paper, any constant factor cancels identically in both the normalized free energy $Q_n(\beta) = \ln(Z_n(\beta)/Z_n(0))$ and the normalized Gibbs probability measure `boltzmannMeasure n k β A`.

## Module Map

| Module | Mathematical Content & Source Correspondence |
| :--- | :--- |
| `Papers/arxiv_2506_02220/Model.lean` | Core model definitions: spin configurations `colsToMatrix`, `uniformSpinProdMeasure`, `boltzmannWeight` (Equation (1)), `partitionFunction`, `normalizedFreeEnergy`, `boltzmannMeasure`, `correlationMatrix`, regularized SDP (`gwRegularizedObj`, `gwOptimalValue`, `gwMaxCutValue`, Equation (2)) over `Matrix.elliptope`, `strictLowerSupport`, `wishartNormConst` (`wishartNormConst_eq_paper_formula`), `strictLowerDensity`, and $O(n)$-invariance |
| `Papers/arxiv_2506_02220/ShellLimits.lean` | Proposition 2.2: 1D/radial spherical shell limits (`tendsto_one_div_mul_integral_indicator_norm_Icc`) and quadratic-perturbation Dirac delta limits (`tendsto_one_div_mul_integral_indicator_Icc_quad*`) |
| `Papers/arxiv_2506_02220/ProductShellLimits.lean` | $k$-fold product-measure shell limits lifting `ShellLimits` (`tendsto_one_div_pow_integral_pi_shell`, `_cols_shell`, `_quad_shell`) |
| `Papers/arxiv_2506_02220/HomogeneousDensity.lean` | Proposition 2.1 (Eaton 1983 Prop. 7.6): pushforward density of $O(n)$-invariant matrix laws onto `TauCeti.symmetricLebesgue` |
| `Papers/arxiv_2506_02220/GramDistribution.lean` | Theorem 4: unnormalized/normalized Gram matrix integral formulas (`integral_boltzmannWeight_gram`, `partitionFunction_eq_integral_strictLowerDensity`, `integral_boltzmannMeasure_gram`, `boltzmannMeasure_map_gram`) and a.s. positive definiteness of $X^\top X$ |
| `Papers/arxiv_2506_02220/RegularizedSDP.lean` | Proposition 3.1: strict concavity, `gwMaximizer`, exact $\beta = 0$ solution (`gwOptimalValue_zero_eq_zero`, `gwMaximizer_zero_eq_one`), local quadratic curvature sandwich (`gwRegularizedObj_strictLower_quadratic_bounds`), and zero-temperature limit (`tendsto_trace_mul_gwMaximizer_atTop`, Equation (5)) |
| `Papers/arxiv_2506_02220/LaplaceAsymptotics.lean` | Proposition 3.2: multi-dimensional Laplace concentration (`laplace_concentration`, `laplace_concentration_euclidean`), logarithmic asymptotic (`laplace_log_integral_asymptotic`), and counterexample (`not_laplace_method_without_strongConcavity`) |
| `Papers/arxiv_2506_02220/OrthogonalQR.lean` | Gram-Schmidt QR (`gramSchmidtQ`, `gramSchmidtR`, `rightCholesky`), `uniformStiefelMeasure` on `Matrix.stiefelMatrixSet`, Proposition 2.3 (Eaton 1983 Prop. 7.3), and local Cholesky Lipschitz bound (`rightCholesky_local_lipschitz`, Sun 1991 Thm. 1.1) |
| `Papers/arxiv_2506_02220/UpperTriangularLebesgue.lean` | Lebesgue measure `upperTriangularLebesgue` on $G_U^+$, Proposition 4.1 (Eaton 1983 Prop. 7.5), strictly upper-triangular coordinates `upperTriangularOfStrictUpper`, `strictUpperSupport`, and repaired `strictUpperDensity` |
| `Papers/arxiv_2506_02220/UpperTriangularShell.lean` | Continuous determinant ramp cutoff `detCutoff` and truncated shell-limit bridge `integral_boltzmannWeight_detCutoff_gramSchmidtR` |
| `Papers/arxiv_2506_02220/UpperTriangularDensity.lean` | Theorem 5: integral and pushforward distribution of `gramSchmidtR` (`integral_boltzmannWeight_gramSchmidtR`, `boltzmannMeasure_map_gramSchmidtR`) and counterexample (`not_paperUpperDensity_proportional_strictUpperDensity`) for Equation (25) |
| `Papers/arxiv_2506_02220/MainTheorems.lean` | Main asymptotic theorems: Theorem 2 (`freeEnergy_asymptotic`), Theorem 3 (`tendsto_prob_gram_sub_gwMaximizer_frobenius`, `tendsto_correlationMatrix_atTop`, `characterization_of_correlation_function`), Theorem 1 (`indepFun_gramSchmidt_boltzmannMeasure`, `map_gramSchmidtQ_boltzmannMeasure`, `tendsto_prob_gramSchmidtR_sub_rightCholesky_frobenius`, `rightCholesky_gwMaximizer_spec`), and joint non-degeneracy witness (`exists_nondegenerate_model_witness`) |

## Key Formalized Results

- **Theorem 1**: `Papers.arxiv_2506_02220.indepFun_gramSchmidt_boltzmannMeasure`, `map_gramSchmidtQ_boltzmannMeasure`, `tendsto_prob_gramSchmidtR_sub_rightCholesky_frobenius`, `rightCholesky_gwMaximizer_spec`.
- **Theorem 2**: `Papers.arxiv_2506_02220.freeEnergy_asymptotic`.
- **Theorem 3**: `Papers.arxiv_2506_02220.characterization_of_correlation_function`, `tendsto_prob_gram_sub_gwMaximizer_frobenius`, `tendsto_correlationMatrix_atTop`, `tendsto_trace_mul_gwMaximizer_atTop`.
- **Theorem 4**: `Papers.arxiv_2506_02220.integral_boltzmannWeight_gram`, `partitionFunction_eq_integral_strictLowerDensity`, `integral_boltzmannMeasure_gram`, `boltzmannMeasure_map_gram`.
- **Theorem 5**: `Papers.arxiv_2506_02220.integral_boltzmannWeight_gramSchmidtR`, `partitionFunction_eq_integral_strictUpperDensity`, `integral_boltzmannMeasure_gramSchmidtR`, `boltzmannMeasure_map_gramSchmidtR`.
- **Non-degeneracy check**: `Papers.arxiv_2506_02220.exists_nondegenerate_model_witness` exhibits $n = 3$, $k = 2$, $\beta = 1$, $A = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$ satisfying all standing assumptions with `gwMaximizer 1 A ≠ 1`.

## Formalization Notes

All discrepancies and conventions below refer to the compiled LaTeX source of Xun Tang, Yuehaw Khoo, and Lexing Ying, *On a spherically lifted spin model at finite temperature* (`arXiv:2506.02220v1`, `main.tex`). The first two items are locally repairable statement discrepancies that do not invalidate Theorems 1–5; each is accompanied by a counterexample and repaired statement proved under standard Lean axioms. The third item documents the consistent Dirac-delta normalization convention used throughout the paper's proofs.

### 1. Missing Local Quadratic Curvature Hypothesis in Laplace's Method

- **Source location**: Proposition 3.2 (`main.tex:326-340`, proof at `main.tex:454`).
- **Discrepancy**: The literal statement of Proposition 3.2 assumes only that $P \subset \mathbb{R}^d$ is compact with nonempty interior, $f \colon P \to \mathbb{R}$ is smooth and strictly concave with a unique maximizer $x^\star \in \mathrm{int}(P)$, and $g \colon P \to \mathbb{R}_{\ge 0}$ is smooth and bounded with $g(x^\star) > 0$. In the proof (`main.tex:454`), the authors deduce from smoothness and strict concavity alone that there exist $m, M > 0$ such that $-M I_d \preceq \nabla^2 f(x^\star) \preceq -4m I_d$. That inference fails when $\nabla^2 f(x^\star)$ is degenerate.
- **Formal counterexample**: `Papers.arxiv_2506_02220.not_laplace_method_without_strongConcavity` (`Papers/arxiv_2506_02220/LaplaceAsymptotics.lean`). For $d = 1$ (`Fin 1 → ℝ`), $P = [-1, 1]$, $x^\star = 0$, $f(x) = -x_0^4$, and $g(x) = 1$, all literal hypotheses of Proposition 3.2 hold ($P$ is compact with $0 \in \mathrm{int}(P)$, $f \in C^\infty$ is globally strictly concave with unique maximizer $0$, and $g \in C^\infty$ is nonnegative with $g(0) = 1 > 0$), yet:
  1. Equation (12) fails: $\int_{-1}^1 e^{-n t^4}\,dt \asymp n^{-1/4}$, so $\ln\int_P e^{n f(x)} g(x)\,dx - (n f(x^\star) - \frac{1}{2}\ln n)$ diverges rather than remaining $O(1)$.
  2. Equation (11) fails at $b = 1/8$: the probability mass inside $B(0, n^{-1/2 + 1/8}) = B(0, n^{-3/8})$ is $O(n^{-1/8}) \to 0$ rather than converging to $1$.
- **Repair**: `laplace_concentration`, `laplace_concentration_euclidean`, and `laplace_log_integral_asymptotic` (`Papers/arxiv_2506_02220/LaplaceAsymptotics.lean`) include the explicit local two-sided quadratic bound around $x^\star$: there exist $m, M, \delta > 0$ with $B(x^\star, \delta) \subseteq P$ and
  $f(x^\star) - M\|x - x^\star\|^2 \le f(x) \le f(x^\star) - m\|x - x^\star\|^2$ on $B(x^\star, \delta)$.
  In the paper's applications (Theorems 1–3), this local curvature hypothesis holds genuinely for the regularized objective $\beta\,\mathrm{tr}(A S(L)) + \frac{1}{2}\log\det(S(L))$ around $L^\star_\beta$, proved in `gwRegularizedObj_strictLower_quadratic_bounds` (`Papers/arxiv_2506_02220/RegularizedSDP.lean`).

### 2. Index-Swapped Trace Exponent in Marginalized Density of `R`

- **Source location**: Equation (25) (`main.tex:599-603`).
- **Discrepancy**: After stating Theorem 5 (Equation (24)) with exponent $\beta n \sum_{i,j} \langle r_i, r_j \rangle A_{ij} = \beta n\,\mathrm{tr}(A R^\top R)$ where $r_i$ denotes the $i$-th column of $R$, the displayed marginalized density formula in Equation (25) writes
  $$p_U(\{R_{ij}\}_{i<j}) = \exp\left(\beta n \sum_{j=1}^k \sum_{i,i'=1}^j R_{ij} R_{i'j} A_{ii'}\right)\prod_{j=1}^k R_{jj}^{n - j - 1},$$
  which computes $\mathrm{tr}(A R R^\top)$ instead of $\mathrm{tr}(A R^\top R) = \sum_{j=1}^k \sum_{i,i'=j}^k R_{ji} R_{ji'} A_{ii'}$ (also omitting the overall factor $2^k C_{n,k}$ for the unnormalized density).
- **Formal counterexample**: `Papers.arxiv_2506_02220.not_paperUpperDensity_proportional_strictUpperDensity` (`Papers/arxiv_2506_02220/UpperTriangularDensity.lean`). Even up to an arbitrary overall scalar constant $c \in \mathbb{R}$, the literal expression `paperUpperDensity` is not proportional to the true marginalized density `strictUpperDensity` on `openStrictUpperSupport 2`: at $n = 3$, $k = 2$, $\beta = 1$, and symmetric $A = \mathrm{diag}(1, 0)$, `strictUpperDensity` is constant on `openStrictUpperSupport 2` whereas `paperUpperDensity` takes distinct values at $u = 0$ and $u = 1/2$.
- **Repair**: `strictUpperDensity` (`Papers/arxiv_2506_02220/UpperTriangularLebesgue.lean`) uses $\mathrm{tr}(A (R^\top R))$ with the $2^k C_{n,k}$ normalization prefactor, matching the derivation in `main.tex:634-643` and verified by `integral_boltzmannWeight_gramSchmidtR`, `partitionFunction_eq_integral_strictUpperDensity`, `integral_boltzmannMeasure_gramSchmidtR`, and `boltzmannMeasure_map_gramSchmidtR` (`Papers/arxiv_2506_02220/UpperTriangularDensity.lean`).

### 3. Radial-Shell Dirac-Delta Normalization in the Partition Function

- **Source location**: Equation (1) (`main.tex:50`), Theorem 2 (`main.tex:97`), Proposition 2.2 (`main.tex:192`), and proofs of Theorems 4–5 (`main.tex:219, 627, 646`).
- **Discrepancy**: Equation (1) and Theorem 2 print $\prod_{i=1}^k \delta(1 - \|x_i\|^2)$, whereas Proposition 2.2 and the derivations of Theorems 4 and 5 use the unit-radial-shell limit $\lim_{t \to 0^+} t^{-1} \int_{\mathbb{R}^n} q(x)\,\mathbf{1}_{[1, 1+t]}(\|x\|)\,dx = \int_{\mathbb{R}^n} q(x)\,\delta(1 - \|x\|_2)\,dx$, which yields the $2^k C_{n,k}$ factor in Equation (7) (`main.tex:156`) and Equation (24) (`main.tex:589`); by contrast, $\delta(1 - \|x_i\|^2) = \frac{1}{2}\delta(1 - \|x_i\|)$ differs by a constant factor $2^{-k}$ per $k$ spins.
- **Convention**: `partitionFunction` (`Papers/arxiv_2506_02220/Model.lean`) adopts the radial-shell normalization $\delta(1 - \|x_i\|)$ (`(MvPolynomial.sphereSurfaceArea n) ^ k * ∫ ...`), matching Proposition 2.2 and the $2^k C_{n,k}$ prefactor in Theorems 4–5 (`partitionFunction_eq_integral_strictLowerDensity`, `partitionFunction_eq_integral_strictUpperDensity`). The constant factor cancels identically in both `normalizedFreeEnergy` and `boltzmannMeasure`.
