# Formalization of `arXiv:2510.16468v5` — *Frank-Wolfe Algorithms for $(L_0, L_1)$-smooth functions*

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the $(L_0, L_1)$-smoothness foundations, Frank–Wolfe duality gap and geometric scaling conditions, fixed-stepsize and adaptive $(L_0, L_1)$-Frank–Wolfe algorithms, linear convergence rates under strongly convex sets or the Polyak–Łojasiewicz condition, and general convex $O(1/k)$ sublinear convergence guarantees.

## Formalization Notes

Source: `FW_L0,L1.tex` (*"Frank-Wolfe Algorithms for $(L_0, L_1)$-smooth functions"*, A. A. Vyguzov and F. S. Stonyakin, `arXiv:2510.16468v5`).

Every statement discrepancy listed below applies strictly to compiled text before `\end{document}` in `FW_L0,L1.tex` (`arXiv:2510.16468v5`), is accompanied by a compiling Lean 4 counterexample on genuine Hilbert-space carriers satisfying the paper's standing and local assumptions, and is paired with a proved amended statement in `namespace Papers.arxiv_2510_16468`. Non-breaking typographical and domain-convention notes are gathered in [Additional Notes](#additional-notes).

---

### 1. Converse of the Exponential Quadratic Upper Bound (Lemma 1)

1. **Source location**: `FW_L0,L1.tex`, Section 2 (Preliminaries), Lemma 1 (citing Lemma 2.5 / Proposition 1 of Chen et al., 2023—an external citation distinct from Proposition 1 of Section 3.1 in `FW_L0,L1.tex`):
   > Definition (2) holds if and only if for all $x, y \in \mathbb{R}^n$:
   > $$f(y) \le f(x) + \langle \nabla f(x), y - x \rangle + \frac{L_0 + L_1 \|\nabla f(x)\|}{2} \exp(L_1 \|x - y\|) \|x - y\|^2.$$
2. **Discrepancy & counterexample**:
   - The forward implication (`IsLocalL0L1Smooth L₀ L₁ f` implies the exponential quadratic upper bound for all $x, y$) holds in any real Hilbert space without convexity or finite-dimensionality assumptions.
   - The converse ("and only if") does not hold with the same constants $(L_0, L_1)$, even for convex $C^\infty$ functions. Specifically, on `EuclideanSpace ℝ (Fin 1)`, the convex $C^\infty$ function $f(x) = \cosh(x_0) - 1$ satisfies $\|\nabla^2 f(x)\| = \cosh(x_0) \le 1 + |\sinh(x_0)| = 1 + \|\nabla f(x)\|$ (`IsTwiceDiffL0L1Smooth 1 1 f` and `IsL0L1Smooth 1 1 f`), and hence obeys the exponential quadratic upper bound everywhere with $(L_0, L_1) = (1, 1)$. Yet at $y = 0$ and $x = e_0$ ($\|x - y\| = 1 \le 1 / L_1$), $\|\nabla f(x) - \nabla f(y)\| = \sinh 1 > 1 = (L_0 + L_1 \|\nabla f(y)\|) \|x - y\|$. (For nonconvex functions, $f(x) = -2 \|x\|^2$ trivially satisfies the upper bound for $(1, 1)$ while failing the local $(L_0, L_1)$-smoothness condition.)
3. **Compiled Lean counterexamples** (`Papers/arxiv_2510_16468/Smoothness.lean`):
   - `Papers.arxiv_2510_16468.exists_convex_smooth_upper_bnd_not_isLocalL0L1Smooth`
   - `Papers.arxiv_2510_16468.exists_nonconvex_upper_bnd_not_isLocalL0L1Smooth`
4. **Proved forward theorems** (`Papers/arxiv_2510_16468/Smoothness.lean`):
   - `Papers.arxiv_2510_16468.IsLocalL0L1Smooth.apply_le_add_inner_add_exp_mul_norm_sq`
   - `Papers.arxiv_2510_16468.isL0L1Smooth_apply_le_add_inner_add_exp_mul_norm_sq`

---

### 2. Inequality-Check Count Bound for Adaptive $(L_0, L_1)$-FW (Section 4, Lemma 3)

1. **Source location**: `FW_L0,L1.tex`, Section 4 (Adaptation Procedure), Lemma 3 (`FW_L0,L1.tex`, lines 579–589):
   $$\sum_{i=0}^{N} n_i \le N \left(1 + \frac{\log(\rho + 1)}{\log(\rho - 1)}\right) + \frac{1}{\log(\rho - 1)} \log\frac{2 \rho \max\{L_0, L_1\}}{L_0^{(0)} + L_1^{(0)}}.$$
2. **Discrepancies & counterexample**:
   - In Algorithm 2 (`FW_L0,L1.tex`, lines 537–574), failed inner checks update only one parameter at a time via the alternating `toggle` flag (uncapped), whereas the proof writes $L_0^{(k)} + L_1^{(k)} \ge \frac{(\rho - 1)^{n_k - 1}}{\rho + 1}(L_0^{(k-1)} + L_1^{(k-1)})$ as if both parameters were multiplied on every failed check.
   - Moreover, while waiting for the other parameter to reach its smoothness threshold, one parameter can grow up to $\rho L_j$ across alternating updates, and the outer loop in Algorithm 2 runs for $k = 0, \dots, N - 1$ ($N$ iterations) whereas the sum $\sum_{i=0}^N n_i$ includes $N + 1$ terms.
   - The Lean formalization (`IsAdaptL0L1FWTraj`) models Algorithm 2 faithfully without artificial parameter caps, proving unconditional inner-loop termination (`exists_adapt_inner_break_of_isLocalL0L1Smooth`) and trajectory existence (`exists_isAdaptL0L1FWTraj_of_isCompact`) for $\rho > 2$. On `EuclideanSpace ℝ (Fin 1)` ($Q = \overline{B}(0, 1)$, $f(x) = 5000 \|x\|^2$, $L_0 = 10^4, L_1 = 1$, $\rho = 10$, $L_0^{(0)} = L_1^{(0)} = 1$, $x_0 = 10^{-4} e_0$), $n_0 \ge 10$ checks at $k = 0$ alone strictly exceeds the claimed Lemma 3 bound for both $N = 0$ and $N = 1$ horizons.
3. **Compiled Lean counterexample** (`Papers/arxiv_2510_16468/AdaptiveComplexity.lean`):
   - `Papers.arxiv_2510_16468.exists_adapt_checks_gt_claimed_bound`
4. **Amended Lean theorems** (`Papers/arxiv_2510_16468/Adaptive.lean`, `Papers/arxiv_2510_16468/AdaptiveComplexity.lean`):
   - `Papers.arxiv_2510_16468.exists_adapt_inner_break_of_isLocalL0L1Smooth`, `Papers.arxiv_2510_16468.exists_isAdaptL0L1FWTraj_of_isCompact` (unconditional termination and trajectory existence under $\rho > 2$)
   - `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.sum_checks_le`, `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.sum_checks_le_succ`, `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.sum_checks_le_of_isL0L1Smooth` proving the repaired $O(N)$ bound via the toggle-balanced growth of $(L_0^{(i)}, L_1^{(i)})$ across outer iterations:
     $$\sum_{i=0}^{N-1} n_i \le N \left(1 + \frac{2\log(\rho + 1)}{\log(\rho - 1)}\right) + 1 + \frac{2}{\log(\rho - 1)} \log \max\left\{1, \frac{\rho L_0}{L_0^{(0)}}, \frac{\rho L_1}{L_1^{(0)}}\right\}.$$

---

### 3. Adaptive Linear Convergence Corollaries: Regime Classification (Section 4, Corollaries 1–2)

1. **Source location**: `FW_L0,L1.tex`, Section 4, Corollaries 1 and 2 (`FW_L0,L1.tex`, lines 640–660).
2. **Discrepancy & counterexample**:
   - In `FW_L0,L1.tex` (`arXiv:2510.16468v5`), Corollaries 1 and 2 state `max { 1/2, ... }` contraction bases, but define $T$ and $K$ via the true smoothness parameters $L_0, L_1$ ($L_0 \le L_1 \|\nabla f(x_k)\|$ vs $L_0 > L_1 \|\nabla f(x_k)\|$) while bounding the rate using the adaptive running maxima $L_0^{\max}, L_1^{\max}$. When $L_0 \le L_1 \|\nabla f(x_0)\|$ holds for the true constants while the adaptive parameter $L_0^{(0)} \gg L_1^{(0)} \|\nabla f(x_0)\|$, the step size is governed by $L_0^{(0)}$ rather than $L_1^{(0)}$, and the `max`-form bound fails under the true-constant $(T, K)$ counts.
   - Counting iterations via the active adaptive parameters `(L₀Out i, L₁Out i)` (`adaptLargeGradCount` / `adaptSmallGradCount`) restores both corollaries.
3. **Compiled Lean counterexamples**:
   - `Papers.arxiv_2510_16468.exists_adapt_max_true_regime_not_corollary1`, `Papers.arxiv_2510_16468.exists_adapt_max_true_regime_not_corollary2` (`Papers/arxiv_2510_16468/AdaptiveErrata.lean`, counterexamples to `max` bounds under true `(L₀, L₁)` regime classification)
   - `Papers.arxiv_2510_16468.exists_adapt_not_claimed_corollary1`, `Papers.arxiv_2510_16468.exists_adapt_not_claimed_corollary2` (`Papers/arxiv_2510_16468/AdaptiveWitnesses.lean`, confirming that replacing `max` with `min` fails)
4. **Amended Lean theorems** (`Papers/arxiv_2510_16468/AdaptiveConvergence.lean`):
   - `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.linear_rate_of_isStronglyConvexSet`
   - `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.linear_rate_of_isPolyakLojasiewicz`

---

### Additional Notes

The following minor notational or convention points in `FW_L0,L1.tex` (`arXiv:2510.16468v5`) require no changes to the main convergence framework:

- **Norm-power example (Section 2)**: $f(x) = \|x\|^n$ is stated to be $(2n, 2n-1)$-smooth for positive integers $n$; differentiability at $0$ holds for $2 \le n$ (`Papers.arxiv_2510_16468.isTwiceDiffL0L1Smooth_norm_pow`, `Papers.arxiv_2510_16468.isL0L1Smooth_norm_pow`).
- **Logistic regression example parameters (Section 6.1)**: For a single term ($n = 1$), $\log(1 + \exp(-a^\top x))$ is $(0, \|a\|)$-smooth (`Papers.arxiv_2510_16468.isTwiceDiffL0L1Smooth_logisticLoss`, `Papers.arxiv_2510_16468.isL0L1Smooth_logisticLoss`) and $L$-smooth with $L = \frac{1}{4}\|a\|^2 \le \|a\|^2$. For empirical sums with $n \ge 2$ samples, gradients of individual terms can cancel at a stationary point while the Hessian remains positive definite (`Papers.arxiv_2510_16468.exists_logisticRegression_not_l0l1Smooth_zero`), so $L_0 = 0$ does not hold globally across all datasets, whereas global $L$-smoothness holds with $L = \frac{1}{4}\max_i \|A_i\|^2 \le \max_i \|A_i\|^2$ (`Papers.arxiv_2510_16468.hasLipschitzGrad_logisticRegression_quarter`, `Papers.arxiv_2510_16468.hasLipschitzGrad_logisticRegression`).
- **Frank–Wolfe gap strict positivity (Section 2)**: $G(x) \ge \nabla f(x)^\top (x - x^*) \ge f(x) - f^* \ge 0$ holds unconditionally on $Q$, with strict positivity whenever $f(x) > f^*$ (`Papers.arxiv_2510_16468.frankWolfeGapGrad_chain_of_isMinOn`, `Papers.arxiv_2510_16468.frankWolfeGapGrad_strict_chain_of_lt`).
- **Initial iteration $k = 0$ (Section 3, Lemma 2; Section 4, Lemma 4)**: Both descent lemmas are stated for $k \ge 1$ and hold for all $k \ge 0$ as well.
- **Necessity of `max {1/2, ...}` in Theorems 1–2**: `FW_L0,L1.tex` (`arXiv:2510.16468v5`) states Theorems 1–2 and Table 1 using `max {1/2, ...}`, which is formalized in `LinearConvergence.lean`; `FixedStepsizeWitnesses.lean` (`exists_not_min_rate_of_isStronglyConvexSet`, `exists_not_min_rate_of_isPolyakLojasiewicz`) confirms that `min {1/2, ...}` would fail at $k = 0$.
- **Proposition 2 ball center (Section 3.2)**: In the statement of Proposition 2 (`FW_L0,L1.tex`, lines 432–439), the inclusion is written $B(x, r) \subseteq Q$ whereas the hypothesis and proof immediately prior (and Theorem 2) use a ball centered at an optimal solution $x^*$ with $f(x^*) \le f(x)$. The formalization (`Papers.arxiv_2510_16468.mul_norm_gradient_le_neg_inner_of_ball_subset` and `mul_norm_gradient_le_neg_inner_of_closedBall_subset`) assumes $B(x^*, r) \subseteq Q$ and $f(x^*) \le f(x)$, matching the intended hypothesis and downstream Theorem 2 / Corollary 2 proofs.
- **Section 5 proof typography (Theorem 3)**: The statement of Theorem 3 (`f(x_k) - f^* ≤ 2 e D^2 (L_0 + L_1 \sup \|\nabla f(x_k)\|) / (k + 3)` for $k \ge 1$) holds as stated (`Papers.arxiv_2510_16468.IsL0L1FWTraj.sublinear_rate_of_isLocalL0L1Smooth`), as does Lemma 5 (even for $h_k \ge 0$). In the informal proof of Theorem 3, the Case 2 descent display omits a minus sign on the negative inner product $\nabla f(x_k)^\top d_k$, and the final display writes $x_{k+1}$ instead of $x_k$.

## Source & Attribution

- **Title**: *Frank-Wolfe Algorithms for (L0, L1)-smooth functions*
- **Author(s)**: A. A. Vyguzov, F. S. Stonyakin *(journal publication with A. V. Gasnikov in J. Nonlinear Var. Anal.)*
- **Copyright**: Copyright © 2026 A. A. Vyguzov, F. S. Stonyakin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16468 (`arXiv:2510.16468v5`, staged source `FW_L0,L1.tex`); DOI: https://doi.org/10.23952/jnva.10.2026.3.05; *J. Nonlinear Var. Anal.* **10** (2026), no. 3, art. 05.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2510_16468/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. Statement discrepancies identified during formalization are documented with compiling counterexamples and repaired statements in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Lean modules**: `Papers/arxiv_2510_16468/*.lean` (library `Papers_arxiv_2510_16468`, namespace `Papers.arxiv_2510_16468`, verified `sorry`-free under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).
- **Coverage**: Formalizes all mathematical definitions, algorithms, propositions, lemmas, theorems, corollaries, and objective-smoothness examples in Sections 2–5 and Section 6.1 of `FW_L0,L1.tex` (`arXiv:2510.16468v5`) on general real Hilbert spaces `E` (reusing `Optimization.IsL0L1Smooth`, `TauCeti.frankWolfeGap`, and `TauCeti.IsPolyakLojasiewicz`). The empirical numerical simulation scripts and plots in Sections 6.2–6.4 are not formalized as formal theorems.

## Mathematical Overview

1. **$(L_0, L_1)$-Smoothness Foundations & Examples (`Smoothness.lean`, `SmoothnessExamples.lean`)**:
   - Formalizes both the twice-differentiable Hessian condition `IsTwiceDiffL0L1Smooth` (Section 2, Eq. (2)) and the local first-order condition `IsLocalL0L1Smooth` (Section 2, Eq. (3)), bridging convex $C^2$ functions to `Optimization.IsL0L1Smooth`.
   - Proves the forward exponential gradient bound and quadratic exponential upper bound of Lemma 1 on general real Hilbert spaces without convexity or finite-dimensionality assumptions, while giving a counterexample to the converse ("and only if") via `cosh (x 0) - 1` on `EuclideanSpace ℝ (Fin 1)` and `-2 * ‖x‖ ^ 2`.
   - Proves $(L_0, L_1)$-smoothness and global $L$-smoothness for `x ↦ ‖x‖ ^ n` (`2 ≤ n`), `exp ⟪a, x⟫_ℝ`, single logistic loss, and finite-sum logistic regression (Section 2 & Section 6.1).
2. **Duality Gap & Geometric Scaling Conditions (`Geometry.lean`, `StronglyConvexSet.lean`)**:
   - Defines `frankWolfeGapGrad` over `TauCeti.frankWolfeGap` and proves the gap–suboptimality chain (`0 ≤ f x - f x* ≤ ⟪∇ f x, x - x*⟫ ≤ G(x)`).
   - Formalizes $\lambda$-strongly convex sets (`IsStronglyConvexSet`), proves closed balls in any real inner product space are `(8 * R)⁻¹`-strongly convex while 2D boxes are not, and proves both Proposition 1 (Section 3.1) and Proposition 2 (Section 3.2).
3. **Fixed-Stepsize $(L_0, L_1)$-FW & Linear Convergence (`FixedStepsize.lean`, `LinearConvergence.lean`, `FixedStepsizeWitnesses.lean`)**:
   - Formalizes Algorithm 1 (`l0l1FWStepSize`, `l0l1FWStep`, `IsL0L1FWTraj`) with feasibility invariance and existence on compact convex sets.
   - Proves Lemma 2 for all $k \ge 0$ and the `max`-form linear convergence rates of Theorem 1 and Theorem 2 over `TauCeti.IsPolyakLojasiewicz`, alongside 2D counterexamples confirming `min` fails and joint non-degenerate 2D witnesses (`EuclideanSpace ℝ (Fin 2)` logistic loss on the unit ball and quadratic PL objective on the radius-2 ball).
4. **Adaptive $(L_0, L_1)$-FW, Check Complexity & Rates (`AdaptiveSteps.lean`, `Adaptive.lean`, `AdaptiveComplexity.lean`, `AdaptiveConvergence.lean`, `AdaptiveWitnesses.lean`, `AdaptiveErrata.lean`)**:
   - Formalizes uncapped Algorithm 2 (`adaptDivL₀`, `adaptDivL₁`, `adaptInnerStep`, `adaptInnerTrace`, `adaptCheckPasses`, `IsAdaptL0L1FWTraj`), proves unconditional inner-loop termination and trajectory existence under `ρ > 2`, proves the repaired $O(N)$ check-count bound via toggle-balanced growth of `(L₀Out, L₁Out)`, proves Lemma 4 and the repaired adaptive linear convergence corollaries, and constructs compiling counterexamples for the check-count discrepancy and the true-vs-adaptive regime discrepancies.
5. **General Convex $O(1 / k)$ Convergence (`Sublinear.lean`)**:
   - Proves Lemma 5 in finite-horizon, global, and mixed (`α_j = 1` vs `α_j < 1`) forms, compact trajectory gradient boundedness, and Theorem 3 in sharp finite-prefix, trajectory-supremum, and metric-diameter forms, verified by a 2D logistic-ball witness.

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2510_16468`.

| Paper Item (`FW_L0,L1.tex`, `arXiv:2510.16468v5`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Def. 1 / Eq. (2) | `Smoothness.lean` | `IsTwiceDiffL0L1Smooth`, `isTwiceDiffL0L1Smooth_iff_isL0L1Smooth` |
| Sec. 2, Eq. (3) | `Smoothness.lean` | `IsLocalL0L1Smooth`, `IsLocalL0L1Smooth.continuous_gradient` |
| Sec. 2, Smoothness examples & Sec. 6.1 | `SmoothnessExamples.lean` | `isTwiceDiffL0L1Smooth_norm_pow`, `isTwiceDiffL0L1Smooth_exp_inner`, `isTwiceDiffL0L1Smooth_logisticLoss`, `hasLipschitzGrad_logisticRegression`, `exists_logisticRegression_not_l0l1Smooth_zero` |
| Sec. 2, Lemma 1 | `Smoothness.lean` | `IsLocalL0L1Smooth.apply_le_add_inner_add_exp_mul_norm_sq`, `exists_convex_smooth_upper_bnd_not_isLocalL0L1Smooth` |
| Sec. 2, Def. 2 (FW gap) & Eq. (8) | `Geometry.lean` | `frankWolfeGapGrad`, `frankWolfeGapGrad_chain_of_isMinOn`, `frankWolfeGapGrad_ge_sub` |
| Sec. 3, Alg. 1 & Lemma 2 | `FixedStepsize.lean` | `l0l1FWStepSize`, `l0l1FWStep`, `IsL0L1FWTraj`, `exists_isL0L1FWTraj_of_isCompact`, `IsL0L1FWTraj.descent_le_of_isLocalL0L1Smooth` |
| Sec. 3.1, Def. 3 (SC sets) & Prop. 1 | `StronglyConvexSet.lean` | `IsStronglyConvexSet`, `isStronglyConvexSet_closedBall`, `IsStronglyConvexSet.two_mul_le_neg_inner`, `IsStronglyConvexSet.scaling_ineq` |
| Sec. 3.1, Thm. 1 | `LinearConvergence.lean`, `FixedStepsizeWitnesses.lean` | `IsL0L1FWTraj.linear_rate_of_isStronglyConvexSet_of_isLocalL0L1Smooth`, `exists_not_min_rate_of_isStronglyConvexSet`, `exists_theorem1_logistic_ball_witness` |
| Sec. 3.2, Def. 4 (PL cond.) & Prop. 2 | `Geometry.lean` | `TauCeti.IsPolyakLojasiewicz`, `mul_norm_gradient_le_neg_inner_of_ball_subset` |
| Sec. 3.2, Thm. 2 | `LinearConvergence.lean`, `FixedStepsizeWitnesses.lean` | `IsL0L1FWTraj.linear_rate_of_isPolyakLojasiewicz_of_isLocalL0L1Smooth`, `exists_not_min_rate_of_isPolyakLojasiewicz`, `exists_theorem2_pl_ball_witness` |
| Sec. 4, Alg. 2 | `AdaptiveSteps.lean`, `Adaptive.lean` | `adaptStepSize`, `adaptDivL₀`, `adaptDivL₁`, `adaptInnerStep`, `adaptInnerTrace`, `adaptCheckPasses`, `IsAdaptL0L1FWTraj`, `exists_isAdaptL0L1FWTraj_of_isCompact` |
| Sec. 4, Lemma 3 (Check count) | `AdaptiveComplexity.lean` | `IsAdaptL0L1FWTraj.sum_checks_le`, `exists_adapt_checks_gt_claimed_bound` |
| Sec. 4, Lemma 4 & Corollaries 1–2 | `AdaptiveConvergence.lean`, `AdaptiveWitnesses.lean`, `AdaptiveErrata.lean` | `IsAdaptL0L1FWTraj.descent_le`, `IsAdaptL0L1FWTraj.linear_rate_of_isStronglyConvexSet`, `IsAdaptL0L1FWTraj.linear_rate_of_isPolyakLojasiewicz`, `exists_adapt_not_claimed_corollary1`, `exists_adapt_not_claimed_corollary2`, `exists_adapt_max_true_regime_not_corollary1`, `exists_adapt_max_true_regime_not_corollary2` |
| Sec. 5, Lemma 5 & Thm. 3 | `Sublinear.lean` | `sublinear_recurrence_le`, `sublinear_mixed_recurrence_le`, `IsL0L1FWTraj.sublinear_rate_of_isLocalL0L1Smooth`, `IsL0L1FWTraj.sublinear_rate_diam_of_isLocalL0L1Smooth`, `exists_theorem3_logistic_ball_witness` |

## Module Breakdown

| Module | Purpose |
|:--- |:--- |
| `Papers/arxiv_2510_16468/Smoothness.lean` | $(L_0, L_1)$-smoothness definitions, Lemma 1 exponential bounds, converse counterexamples |
| `Papers/arxiv_2510_16468/SmoothnessExamples.lean` | Smoothness results for `‖x‖ ^ n`, `exp ⟪a, x⟫_ℝ`, logistic loss, logistic regression |
| `Papers/arxiv_2510_16468/Geometry.lean` | Diameter attainment, Frank–Wolfe duality gap `frankWolfeGapGrad`, Proposition 2 interior scaling |
| `Papers/arxiv_2510_16468/StronglyConvexSet.lean` | Strongly convex sets, closed-ball/box witnesses, Proposition 1 scaling |
| `Papers/arxiv_2510_16468/FixedStepsize.lean` | Algorithm 1 step rule & trajectory API, Lemma 2 descent inequality, regime step counters |
| `Papers/arxiv_2510_16468/LinearConvergence.lean` | Linear convergence rates (Theorem 1 & Theorem 2) |
| `Papers/arxiv_2510_16468/FixedStepsizeWitnesses.lean` | Theorem 1 & 2 `min`-rate counterexamples and joint 2D intended-domain witnesses |
| `Papers/arxiv_2510_16468/AdaptiveSteps.lean` | Algorithm 2 step size, division/alternating updates, trace bounds, check predicate |
| `Papers/arxiv_2510_16468/Adaptive.lean` | Adaptive trajectory specification, invariants, inner-loop termination, trajectory existence |
| `Papers/arxiv_2510_16468/AdaptiveComplexity.lean` | Repaired $O(N)$ inner-check complexity bound and counterexample to claimed bound |
| `Papers/arxiv_2510_16468/AdaptiveConvergence.lean` | Lemma 4 adaptive descent and repaired linear convergence rates (Corollaries 1–2) |
| `Papers/arxiv_2510_16468/AdaptiveWitnesses.lean` | Counterexamples to `min` adaptive rates and joint 2D intended-domain witness |
| `Papers/arxiv_2510_16468/AdaptiveErrata.lean` | Counterexamples to `max`-form Corollaries 1–2 under true `(L₀, L₁)` regime counts |
| `Papers/arxiv_2510_16468/Sublinear.lean` | Lemma 5 scalar sublinear recurrences, Theorem 3 $O(1/k)$ convergence, 2D witness |
