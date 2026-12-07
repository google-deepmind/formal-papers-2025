# Formalization of `arXiv:2506.11372`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `l12-l22.tex` of Long Li and Liang Ding, *$\ell_{1}^{2}-\eta\ell_{2}^{2}$ regularization for sparse recovery* (`arXiv:2506.11372`, submitted 2025-06-13). Each item below is accompanied by a compiling Lean counterexample on genuine Hilbert/Euclidean carriers in [`Errata.lean`](Papers/arxiv_2506_11372/Errata.lean) and a proved amended theorem in the corresponding section module.

---

### 1. Theorem 3.3 (`l12-l22.tex:448-457`) — Range condition and fidelity exponent

**Compiled statement.** Theorem 3.3 assumes that each noisy datum $y^{\delta_n}$ resides in the range of $A$ (rather than assuming that the exact datum $y$ admits a solution in $\ell_1$) and writes the parameter-choice condition as $\lim_{n \to \infty} \delta_n^p / \alpha_n = 0$ with an unbound exponent $p$ rather than the fidelity exponent $q \in [1, 2]$ of Eq. (1.4)/(2.1).

**Discrepancy.**
1. Having $y^{\delta_n} \in \mathrm{Range}(A)$ for every $n$ does not guarantee $y \in \mathrm{Range}(A)$, so no $\mathcal{R}_\eta$-minimum solution $x^\dagger$ to $Ax = y$ need exist.
2. When $p \neq q$ (for example $q = 1, p = 2$), $\delta_n^p / \alpha_n \to 0$ does not prevent $\delta_n^q / \alpha_n \to \infty$, under which Tikhonov minimizers need not converge to the unique $\mathcal{R}_\eta$-minimum solution even when $y = 0 \in \mathrm{Range}(A)$.

**Counterexamples (`Errata.lean`).**
- `counterexample_theorem_3_3_range`: diagonal operator $(Ax)_k = \frac{1}{k+1} x_k$ on $\ell_2$, $y_k = \frac{1}{k+1} \notin \mathrm{Range}(A)$, finite truncations $y^{\delta_n} \in \mathrm{Range}(A)$ with $\delta_n = \|y - y^{\delta_n}\|_{\ell_2} \to 0$, $q = 2$, $\alpha_n = 1/\sqrt{n+1}$, $\beta_n = \frac{1}{2}\alpha_n$; all stated noise and parameter conditions hold yet no `IsRegMinimumSolution A y (1/2) xDag` exists.
- `counterexample_theorem_3_3_exponent`: diagonal operator $(Ax)_k = \frac{1}{(k+1)^2} x_k$ on $\ell_2$, $y = 0$ (unique $\mathcal{R}_{1/2}$-minimum solution $x^\dagger = 0$), $q = 1$, $p = 2$, $\delta_n = (n+1)^{-2}$, $y^{\delta_n} = \delta_n e_n \in \mathrm{Range}(A)$, $\alpha_n = (n+1)^{-3}$, $\beta_n = \frac{1}{2}\alpha_n$; $\delta_n^2 / \alpha_n \to 0$ holds, yet every sequence of minimizers satisfies $\|x_n\|_{\ell_2} > 1/2$ for all $n \ge 1$ and admits no subsequence converging to $0$.

**Amended statement (`WellPosedness.lean`).** `convergence_tikhonovMinimizer` and `convergence_tikhonovMinimizer_unique` replace `$y^{\delta_n} \in \mathrm{Range}(A)$` with `∃ x₀, A x₀ = y ∧ l1Norm x₀ ≠ ⊤` and replace `$\delta_n^p/\alpha_n \to 0$` with `$\delta_n^q/\alpha_n \to 0$`.

---

### 2. Theorem 3.8, Case 2 (Eq. (3.11), `l12-l22.tex:612-616`) — Missing exponent $q$ and factor $2$ in the residual bound

**Compiled statement.** For $q > 1$, the second inequality of Eq. (3.11) states
$$\|A x_{\alpha,\beta}^\delta - y^\delta\|_Y \le q \left[\frac{\delta^q}{q} + (c_1 \alpha - c_2 \beta)\delta + \frac{(q-1)2^{\frac{1}{q-1}}(c_1 \alpha - c_2 \beta)^{\frac{q}{q-1}}}{q}\right].$$

**Discrepancy.** Combining Eq. (3.12) and Young's inequality Eq. (3.13) leaves $\left(\frac{1}{q} - \frac{1}{2q}\right)\|A x_{\alpha,\beta}^\delta - y^\delta\|_Y^q = \frac{1}{2q}\|A x_{\alpha,\beta}^\delta - y^\delta\|_Y^q$ on the left-hand side, which yields a bound on $\|A x_{\alpha,\beta}^\delta - y^\delta\|_Y^q$ with prefactor $2q$ rather than on $\|A x_{\alpha,\beta}^\delta - y^\delta\|_Y$ with prefactor $q$. For small $\delta$ and $\alpha$, the right-hand side scales as $\mathcal{O}(\delta^q)$ while the left-hand side scales as $\mathcal{O}(\delta)$.

**Counterexample (`Errata.lean`).** `counterexample_theorem_3_8_case2`: $A = \mathrm{id}_{\ell_2}$, $q = 2$, $x^\dagger = y = e_0$, $\delta = \alpha = 10^{-4}$, $\beta = 5 \times 10^{-5}$, $y^\delta = (1 - \delta)e_0$, and valid Lemma 3.7 constants $c_1 = 6$, $c_2 = 0$, $c_3 = 1$. The unique minimizer $x_{\alpha,\beta}^\delta = \frac{1-\delta}{1 + 2(\alpha-\beta)} e_0$ satisfies $\|A x_{\alpha,\beta}^\delta - y^\delta\|_{\ell_2} > 2 B$, strictly violating literal Eq. (3.11b).

**Amended statement (`ConvergenceRates.lean`).** `convergenceRate_q_gt_one` and `exists_constants_convergenceRate_q_gt_one` prove
$$\|A x_{\alpha,\beta}^\delta - y^\delta\|_Y^q \le 2q \left[\frac{\delta^q}{q} + (c_1 \alpha - c_2 \beta)\delta + \frac{(q-1)2^{\frac{1}{q-1}}(c_1 \alpha - c_2 \beta)^{\frac{q}{q-1}}}{q}\right].$$

---

### 3. Theorem 3.10 (`l12-l22.tex:648-657`) — Missing factor $c_3$ in the denominator

**Compiled statement.** Under the discrepancy principle $\delta \le \|A x_{\alpha,\beta}^\delta - y^\delta\|_Y \le \tau \delta$, Theorem 3.10 states
$$\|x_{\alpha,\beta}^\delta - x^\dagger\|_{\ell_2} \le \frac{(c_1 - c_2 \eta)(\tau + 1)\delta}{1 - \eta}.$$

**Discrepancy.** The proof at `l12-l22.tex:676` derives $\frac{(c_1 \alpha - c_2 \beta)(\tau + 1)\delta}{c_3(\alpha - \beta)} = \frac{(c_1 - c_2\eta)(\tau + 1)\delta}{c_3(1 - \eta)}$, where $c_3 > 0$ is the constant from Lemma 3.7 ($c_3 = \|x^\dagger\|_{\ell_1}$ in the paper's construction). Dropping $c_3$ from the denominator fails whenever $c_3 < 1$.

**Counterexample (`Errata.lean`).** `counterexample_theorem_3_10`: $A = \mathrm{id}_{\ell_2}$, $q = 2$, $\varepsilon = 1/100$, $\delta = 1/1000$, $x^\dagger = y = \varepsilon e_0$, $y^\delta = (\varepsilon - \delta) e_0$, $\alpha = 1/8$, $\beta = 1/16$ ($\eta = 1/2$), $\tau = 1$, and valid Lemma 3.7 constants $c_1 = 4\varepsilon$, $c_2 = 0$, $c_3 = \varepsilon$. The unique minimizer $x_{\alpha,\beta}^\delta = (\varepsilon - 2\delta) e_0$ satisfies $\|A x_{\alpha,\beta}^\delta - y^\delta\|_{\ell_2} = \delta \in [\delta, \tau\delta]$, while $\|x_{\alpha,\beta}^\delta - x^\dagger\|_{\ell_2} = 2\delta > 0.16\,\delta = \frac{(c_1 - c_2\eta)(\tau+1)\delta}{1 - \eta}$.

**Amended statement (`ConvergenceRates.lean`).** `discrepancy_principle_rate_of_constants` and `discrepancy_principle_rate` restore the factor $c_3$ in the denominator:
$$\|x_{\alpha,\beta}^\delta - x^\dagger\|_{\ell_2} \le \|x_{\alpha,\beta}^\delta - x^\dagger\|_{\ell_1} \le \frac{(c_1 - c_2 \eta)(\tau + 1)\delta}{c_3(1 - \eta)}.$$

---

### 4. Algorithm 2 and Theorem 4.9 (`l12-l22.tex:881-901`) — Unscaled parameter in $\mathbb{H}_\alpha$ and step-size constancy

**Compiled statement.** Algorithm 2 sets
$$x^{k+1} = \mathbb{H}_\alpha\left(x^k + \frac{2\beta}{L_k} x^k - \frac{1}{L_k} A^*(Ax^k - y^\delta)\right)$$
with $L_k \in (L/2, +\infty)$, and Theorem 4.9 asserts via Theorem 4.2 that all limit points of $\{x^k\}$ are stationary points of $\mathcal{J}_{\alpha,\beta}^\delta$.

**Discrepancy.** For $g(x) = \alpha \|x\|_{\ell_1}^2$ and step size $t_k = 1/L_k$, Eq. (4.3) gives $\mathrm{prox}_{t_k g} = \mathrm{prox}_{(\alpha / L_k) \|\cdot\|_{\ell_1}^2} = \mathbb{H}_{\alpha / L_k}$, not $\mathbb{H}_\alpha$. With constant $L_k = \overline{L} \neq 1$, fixed points of literal Algorithm 2 satisfy $-\nabla f(x^*) \in \partial(\overline{L} \alpha \|\cdot\|_{\ell_1}^2)(x^*)$ rather than $-\nabla f(x^*) \in \partial(\alpha \|\cdot\|_{\ell_1}^2)(x^*)$. (Theorem 4.2 also requires a constant step size $L_k = \overline{L} \in (L/2, \infty)$; the numerical experiments in Section 6.1 set $L_k = 1$, where $\mathbb{H}_{\alpha / L_k} = \mathbb{H}_\alpha$.)

**Counterexample (`Errata.lean`).** `counterexample_theorem_4_9_literal_alg2`: $A = \mathrm{id}_{\ell_2}$, $y^\delta = e_0$, $\alpha = 1$, $\beta = 1/4$ ($L = 3/2$), constant $\overline{L} = 2 \in (L/2, \infty)$, and $x^0 = 0$. The literal Algorithm 2 sequence (`hvIterLiteral`) converges strongly to $\frac{2}{9} e_0$, which is not a stationary point of $\mathcal{J}_{1, 1/4}^\delta$ (whose unique stationary point is $\frac{2}{5} e_0$).

**Amended statement (`ProximalHalfVariation.lean`).** `hvIter_limitPoint_stationary` establishes stationarity of all limit points for the rescaled proximal iteration $x^{k+1} = \mathbb{H}_{\alpha / \overline{L}}(x^k + \frac{2\beta}{\overline{L}} x^k - \frac{1}{\overline{L}} A^*(Ax^k - y^\delta))$ with constant $\overline{L} \in (L/2, \infty)$, and `hvIterLiteral_one_limitPoint_stationary` records agreement with literal Algorithm 2 when $\overline{L} = 1 > L/2$.

---

### 5. Theorem 5.9 (`l12-l22.tex:1164-1178`) — Data convergence $y^{\delta_n} \to y^\delta$ and compactness of $B_{\mathbf{R}}$

**Compiled statement.** Theorem 5.9 considers stationary points $x_{\delta_n}^*$ of problem (5.2) with data $y^{\delta_n}$ assuming $\delta_n \to \delta$, and concludes that a subsequence converges strongly to $x^*$ which (if $x^* \neq 0$) is a stationary point of (5.2) for $y^\delta$.

**Discrepancy.**
1. The hypothesis $\delta_n \to \delta$ alone does not imply $y^{\delta_n} \to y^\delta$; without $y^{\delta_n} \to y^\delta$, stationary points for $y^{\delta_n}$ need not converge to a stationary point for $y^\delta$.
2. While Eq. (5.2) (`l12-l22.tex:919`) and Algorithm 4 (`l12-l22.tex:1236`) specify the finite-dimensional $\ell_1$-ball $B_{\mathbf{R}} \subset \mathbb{R}^n$ (which is compact), Section 5.1 states the ambient space as $\ell_2$. In infinite-dimensional $\ell_2(\mathbb{N}, \mathbb{R})$, a sequence of stationary points in $B_{\mathbf{R}}$ need not admit a strongly convergent subsequence even for fixed data $y^{\delta_n} = y^\delta$, and its nonzero weak limit need not be stationary.

**Counterexamples (`Errata.lean`).**
- `counterexample_theorem_5_9_no_y_convergence`: on $\mathbb{R}^2$ with $A = \frac{1}{2}\mathrm{id}$, $R = 1$, $\beta = 1/8$, $y = 0$, $y^\delta = e_0$, $y^{\delta_n} = -e_0$, $\delta_n = \delta = 1$, the constant sequence $x_{\delta_n}^* = -e_0$ is stationary for $y^{\delta_n}$ and converges to $-e_0$, which is not stationary for $y^\delta$.
- `counterexample_theorem_5_9_infinite_dim`: on $\ell_2(\mathbb{N}, \mathbb{R})$ with $A x = \frac{1}{2} x_0 e_0$, $R = 1$, $\beta = 1/2$, and constant $y^{\delta_n} = y^\delta = \frac{1}{2} e_0$, the stationary points $x_n = \frac{3}{7} e_0 + \frac{4}{7} e_{n+1} \in B_1$ satisfy $\|x_m - x_n\|_{\ell_2} = \frac{4\sqrt{2}}{7}$ for $m \neq n$ (no strongly convergent subsequence) and converge weakly to $\frac{3}{7} e_0 \neq 0$, which is not stationary on $B_1$.

**Amended statement (`ProjectedGradient.lean`).** `stability_ballStationary_fin` and `stability_ballStationary_fin_unique` prove the full stability result on the compact ball $B_{\mathbf{R}} \subset \mathbb{R}^n$ of Eq. (5.2) under $y^{\delta_n} \to y^\delta$ (without requiring $x^* \neq 0$).

## Source & Attribution

- **Title**: *$\ell_{1}^{2}-\eta\ell_{2}^{2}$ regularization for sparse recovery*
- **Author(s)**: Long Li, Liang Ding
- **Copyright**: Copyright © 2025 Long Li, Liang Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.11372 (`arXiv:2506.11372v1`); arXiv math.OC (2025, submitted 2025-06-13, updated 2025-06-16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, algorithms, and remarks in **Sections 2–5** of `l12-l22.tex` (`arXiv:2506.11372`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. Section 6 (MATLAB numerical experiments on compressive sensing and image deblurring) is empirical and is not formalized.

The theorems are stated on canonical Hilbert and sequence spaces:
- Infinite-dimensional real sequence space $\ell_2 = \ell^2(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`) and arbitrary real Hilbert target spaces $Y$, with bounded linear operators $A : \ell_2 \to_L Y$ and their Hilbert adjoints $A^*$.
- Finite-dimensional Euclidean space $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) where the paper specifies the compact $\ell_1$-ball $B_{\mathbf{R}} \subset \mathbb{R}^n$ (Eq. (5.2), Algorithm 4, Theorems 5.8–5.9).
- Extended $\ell_1$-norm $\|x\|_{\ell_1} \in [0, \infty]$ (`ℝ≥0∞`) and extended-real squared $\ell_1$-norm (`EReal`), using Hilbert-space proximal maps (`TauCeti.proximalMap`, `TauCeti.proxGradStep`) and Chebyshev metric projections (`NormedSpace.chebyshevProj`).

Five statement discrepancies in the compiled preprint (`Theorem 3.3`, `Theorem 3.8` Case 2, `Theorem 3.10`, `Algorithm 2`/`Theorem 4.9`, and `Theorem 5.9`) were identified during formalization; each is documented with a compiling Lean counterexample and a sharp amended theorem in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2506_11372/Errata.lean).

## Module Organization

| Module | Paper Section | Main Contents |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2506_11372/Defs.lean) | §§1–5 | `stdBasis`, `l1Norm`, `regEta`, `regAlphaBeta`, `tikhonovObj`, `IsTikhonovMinimizer`, `IsRegMinimumSolution` (Def. 2.1), `supportSet`, `IsSparse`, `l0Norm`, `IsSSparse` (Defs. 2.2–2.3), `exists_min_abs_on_support` (Rem. 2.4), `SatisfiesSourceCondition` (Assump. 3.6), `erealL1Sq`, `erealAlphaL1Sq`, `smoothObj`, `smoothGrad`, `surrogateObj`, `l1BallL2`, `l1BallFin` |
| [`RegularizerProperties.lean`](Papers/arxiv_2506_11372/RegularizerProperties.lean) | §2 | Coercivity & $\eta = 1$ failure (Lem. 2.5), extended Fatou's lemma (Lem. 2.6), weak lower semi-continuity for $0 \le \eta \le 1$ (Lem. 2.7, Rem. 2.8), Radon–Riesz property for $0 \le \eta < 1$ & $\eta = 1$ sharpness (Lem. 2.9, Rem. 2.10) |
| [`WellPosedness.lean`](Papers/arxiv_2506_11372/WellPosedness.lean) | §3 | Existence (Thm. 3.1), stability (Thm. 3.2), repaired convergence to $\mathcal{R}_\eta$-minimum solutions (Thm. 3.3), sparsity of $q = 2$ minimizers (Prop. 3.5) |
| [`ConvergenceRates.lean`](Papers/arxiv_2506_11372/ConvergenceRates.lean) | §3 | Source-condition variational inequality (Lem. 3.7), $q = 1$ and repaired $q > 1$ error/residual bounds (Thm. 3.8), a priori $\mathcal{O}(\delta)$ rate (Rem. 3.9), repaired Morozov discrepancy principle $\mathcal{O}(\delta)$ rate (Thm. 3.10) |
| [`ProximalHalfVariation.lean`](Papers/arxiv_2506_11372/ProximalHalfVariation.lean) | §4 | Nonconvex proximal gradient descent & stationarity of limit points (Cond. 4.1, Alg. 1, Thm. 4.2), variational representation of $\|\cdot\|_{\ell_1}^2$ (Lem. 4.3), proximal operator & half-variation map $\mathbb{H}_\alpha$ in $\ell_2$ (Lem. 4.4, Def. 4.5), $L$-smoothness of $f$ (Def. 4.6, Lem. 4.7), subproblem minimizer (Lem. 4.8), repaired HV-$(\ell_1^2 - \eta\ell_2^2)$ algorithm convergence (Alg. 2, Thm. 4.9) |
| [`ProjectedGradient.lean`](Papers/arxiv_2506_11372/ProjectedGradient.lean) | §5 | Metric projection $\mathbb{P}_{\mathbf{R}}$ onto $\ell_1$-balls & non-expansiveness (Def. 5.1, Lem. 5.2), first-order optimality (Lem. 5.3), surrogate strict convexity & projection update (Lems. 5.4–5.5), PG-SF descent & vanishing step differences (Alg. 3, Assump. 5.6, Lem. 5.7), subsequence convergence & repaired stability on $B_{\mathbf{R}} \subset \mathbb{R}^n$ (Thms. 5.8–5.9, Alg. 4), continuity/monotonicity/limits of $\|\mathbb{H}_\alpha(a)\|_{\ell_1}$ & equivalence $\mathbb{P}_{\mathbf{R}} = \mathbb{H}_\alpha$ in $\ell_2$ (Lems. 5.10–5.11) |
| [`Errata.lean`](Papers/arxiv_2506_11372/Errata.lean) | §§3–5 | Compiling counterexamples for the five discrepancies in `## Formalization Notes` and joint non-vacuity witnesses |
| [`../arxiv_2506_11372.lean`](Papers/arxiv_2506_11372/) | All | Top-level module re-exporting all seven submodules |

All declarations live in `namespace Papers.arxiv_2506_11372`.
