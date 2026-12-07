# Formalization of `arXiv:2512.04575`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results from Ting Li, Deren Han, Tanxing Wang, and Xingju Cai, *"Research on the descent direction of prediction correction algorithms for pseudo-convex/convex optimization problems"* (`arXiv:2512.04575v1`; *Journal of Nonlinear and Convex Analysis*, Vol. 27, No. 9, 2187–2202, 2026), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source reference: `cas-sc-sample.tex` (`arXiv:2512.04575v1`).

### 1. Adaptive Line-Search Stepsize Lower Bound (Lemma 5, lines 490–517)

#### Note

In Section 3.1 (`cas-sc-sample.tex:490-517`, Lemma 5), the paper states that for any $L$-Lipschitz continuous gradient $\nabla f$, the accepted adaptive line-search stepsize $h_k$ in Algorithm 2 satisfies

$$h_k \ge h_{\min}, \qquad h_{\min} = \min\left\{\underline{h},\ \frac{\nu \theta}{\overline{h} L^2}\right\}.$$

The proof (line 514) reduces $\min\left\{1, \frac{1}{\overline{h} L}\right\}$ to $\frac{1}{\overline{h} L}$ by arguing: *"We can always make $L \ge 1$. Combining with $\overline{h} \ge 1$, we have $\frac{1}{\overline{h} L} \le 1$."*

While any $L$-Lipschitz gradient with $L < 1$ is indeed $L'$-Lipschitz for $L' := \max\{L, 1\} \ge 1$, replacing $L$ by $L'$ changes (decreases) the target lower bound $\min\{\underline{h}, \nu\theta / (\overline{h} (L')^2)\}$ and therefore does not establish the inequality for the original $L$ appearing in the lemma statement whenever $\overline{h} L < 1$. In that regime, $\frac{\nu\theta}{L} < \frac{\nu\theta}{\overline{h} L^2}$, and the true backtracking floor $\frac{\nu\theta}{L}$ can sit strictly below the stated $h_{\min}$.

This discrepancy also propagates to the appearance of $h_{\min}$ in the ergodic convergence rate bounds of Algorithm 2 (Theorem 4, `cas-sc-sample.tex:553-558`) and Algorithm 3 (Theorem 6, `cas-sc-sample.tex:806-811`).

#### Compiling Counterexamples

Both counterexamples satisfy all standing optimization assumptions (`IsPseudoConvexOptProblem`, smooth convex quadratic objective with non-degenerate stationary point) and all parameter inequalities of Algorithm 2 (`Alg2Params`), with $0 < L = \frac{4}{5}$, $\overline{h} = 1$ ($\overline{h} L = \frac{4}{5} < 1$), $\mu = \frac{1}{2}$, $\nu = \frac{3}{4}$, $\underline{h} = \frac{3}{4}$, $\gamma_0^0 = 1$, $\theta = \frac{1}{2}$, $\tau = 2$, and $\beta = \frac{9}{10}$:

1. **One-dimensional witness** (`alg2H_lt_alg2Hmin_counterexample` in [`PseudoConvexIPC.lean`](Papers/arxiv_2512_04575/PseudoConvexIPC.lean)): with $f(x) = \frac{2}{5} x^2$, $\nabla f(x) = \frac{4}{5} x$, and non-stationary start $x^0 = 1$, the first line search checks $r_0(1) = \frac{4}{5} > \frac{3}{4} = \nu$ and backtracks to $\gamma_1^0 = \frac{1}{2}$ (which satisfies $r_0(\frac{1}{2}) = \frac{2}{5} \le \frac{3}{4}$), yielding

   $$h_0 \le \frac{1}{2} < \frac{75}{128} = \min\left\{\frac{3}{4},\ \frac{(3/4)(1/2)}{1 \cdot (4/5)^2}\right\} = h_{\min}.$$

2. **Two-dimensional witness** (`alg2H_lt_alg2Hmin_counterexample_euclidean2` in [`Witnesses.lean`](Papers/arxiv_2512_04575/Witnesses.lean)): on `EuclideanSpace ℝ (Fin 2)` with $f(x) = \frac{2}{5}\|x\|^2$, $\nabla f(x) = \frac{4}{5} x$, and $x^0 = (1, 0)$, the same bound fails (`alg2H g p !₂[1, 0] 0 < alg2Hmin (4 / 5) p`) while the amended bound below holds (`alg2HminRepaired (4 / 5) p ≤ alg2H g p !₂[1, 0] 0`).

#### Sharp Amended Statements

- **Unconditional lower bound for all $L > 0$** (`lineSearchStep_ge_min` in [`LineSearch.lean`](Papers/arxiv_2512_04575/LineSearch.lean), `alg2_h_ge_hmin_repaired` in [`PseudoConvexIPC.lean`](Papers/arxiv_2512_04575/PseudoConvexIPC.lean), and `alg3_h_ge_hmin` in [`ConvexIPC.lean`](Papers/arxiv_2512_04575/ConvexIPC.lean)):

  $$h_k \ge \min\left\{\underline{h},\ \frac{\nu \theta}{L},\ \frac{\nu \theta}{\overline{h} L^2}\right\}.$$

- **Exact recovery of the simplified bound under $1 \le \overline{h} L$**: `alg2HminRepaired_eq_alg2Hmin_of_one_le`, `alg2_h_ge_hmin_of_one_le`, and `alg2_ergodic_rate_of_one_le` in [`PseudoConvexIPC.lean`](Papers/arxiv_2512_04575/PseudoConvexIPC.lean) (along with `alg3HminPaper_eq_alg3Hmin` and `alg3_ergodic_rate_of_one_le` in [`ConvexIPC.lean`](Papers/arxiv_2512_04575/ConvexIPC.lean)) show that the simplified expression $\min\{\underline{h}, \nu\theta / (\overline{h} L^2)\}$ is valid and yields the stated ergodic convergence rate whenever $1 \le \overline{h} L$ (in particular, whenever $L \ge 1$).
- **Unconditional ergodic convergence rates**: `alg2_ergodic_rate` in [`PseudoConvexIPC.lean`](Papers/arxiv_2512_04575/PseudoConvexIPC.lean) and `alg3_ergodic_rate` in [`ConvexIPC.lean`](Papers/arxiv_2512_04575/ConvexIPC.lean) hold for all $L > 0$ with the sharp repaired lower stepsizes `alg2HminRepaired` and `alg3Hmin`.

## Source & Attribution

- **Title**: *Research on the descent direction of prediction correction algorithms for pseudo-convex/convex optimization problems*
- **Author(s)**: Ting Li, Deren Han, Tanxing Wang, Xingju Cai
- **Copyright**: Copyright © 2025 Ting Li, Deren Han, Tanxing Wang, Xingju Cai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.04575 (`arXiv:2512.04575v1`); Journal of Nonlinear and Convex Analysis, Volume 27, Number 9, 2187-2202, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Carrier generality**: All definitions and main theorems in Sections 2 and 3 are formalized on general real inner product spaces `[NormedAddCommGroup E] [InnerProductSpace ℝ E]` (adding `[ProperSpace E]` only for iterate convergence to a cluster point, while gradient vanishing, finite termination, Fejér monotonicity, and ergodic $O(1/K)$ rates hold without `[ProperSpace E]`). Concrete finite-dimensional instantiations are given on `EuclideanSpace ℝ (Fin 2)`.
- **Out-of-scope empirical/prose items**: Section 4 Matlab R2021b iteration counts and CPU timings (`Table 1`, `Table 2`) and the omitted binary figure files (`3.jpg`, `pseudo_convex_*.eps`, `convex_*.eps`, which are absent from the staged source bundle) are empirical/visual artifacts outside formal theorem scope. In Section 2.2, the geometric rotation behavior around Figure 3 and the sharp one-step local truncation error orders ($O(h^2)$ generally vs. $O(h^3)$ at $\beta = 1/2$) are formalized in full, whereas the textbook multi-step global ODE discretization rates are only cited informally in the source prose. In `Witnesses.lean`, Experiment 2's smooth convex `arctan`-logarithmic-quadratic objective structure is instantiated in 2D (`cvxObj2`, `cvxGrad2`) with `alg3Params_exp2` matching the Experiment 2 parameters at $L = 1$, and Experiment 1's parameter bundle `alg2Params_exp1` is instantiated on a non-convex smooth pseudo-convex 2D objective (`pcObj2`, `pcGrad2`).
- **Note**: The adaptive line-search stepsize lower bound in Lemma 5 (`min underlineH (nu * theta / (overlineH * L^2))`) requires an extra hypothesis `1 ≤ overlineH * L` and fails as stated when `overlineH * L < 1`. Unconditional results use the sharp amended bound `alg2HminRepaired` / `alg3Hmin`, and conditional variants recover the paper's simplified formula under `1 ≤ overlineH * L`. See `## Formalization Notes`.

## Module Overview & Source Mapping

| Module | Source Coverage | Key Contents |
|:--- |:--- |:--- |
| [`PaperLib/Optimization/PseudoConvex.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/PseudoConvex.lean) | Domain-agnostic pseudo-convex optimization | `Optimization.IsPseudoConvexOn`, `Optimization.IsPseudoConvex`, Karamardian equivalence, stationary optimality, anchored smooth pseudo-convex Baillon–Haddad bound, non-convex smooth pseudo-convex witnesses |
| [`Papers/arxiv-2512.04575/Preliminaries.lean`](Papers/arxiv_2512_04575/Preliminaries.lean) | Section 2.1 & 2.2 (`lem2-1`–`lem2-3`, `eqn1-1`, `eqn1-6`–`eqn1-11`, `fig3` geometry, ODE discretization error) | `intervalProj`, `stationarySet`, convexity/monotonicity/cocoercivity lemmas, `adjustedDir`, `ipcStep`, `scaledIpcStep`, directional rotation cosine monotonicity (`antitoneOn_cos_adjustedDir`, `strictAntiOn_cos_adjustedDir`), `IsGradientFlow`, midpoint/trapezoidal scheme equivalences, `O(h^2)` / `O(h^3)` local truncation bounds (`norm_sub_ipcStep_le`, `norm_sub_ipcStep_half_le`, `norm_sub_ipcStep_second_order_le`) |
| [`Papers/arxiv-2512.04575/LineSearch.lean`](Papers/arxiv_2512_04575/LineSearch.lean) | Shared inner line search (`lem3-1-1`, `lem3-1-2`) | `lineSearchZ`, `lineSearchRatio`, `lineSearchGamma`, `lineSearch_terminates`, `lineSearchStopIndex`, `lineSearchStep`, `lineSearchStep_ge_min` |
| [`Papers/arxiv-2512.04575/Algorithms.lean`](Papers/arxiv_2512_04575/Algorithms.lean) | Algorithms 1, 2, 3 (`eqn3-2-1`, `eqn3-2`, `eqn3-16`–`eqn3-17`) | `Alg1Params`, `Alg2Params`, `Alg3Params`, `alg1Iter`, `alg2Iter`/`alg2X`, `alg3Iter`/`alg3X`, stopping-time predicates |
| [`Papers/arxiv-2512.04575/PseudoConvexIPC.lean`](Papers/arxiv_2512_04575/PseudoConvexIPC.lean) | Section 3.1 (`as1`, `prop3-2-1`, `remark1`, `the3-1`, `the3-2`, `lem3-1-2`, `prop3-1`, `the3-3`, `the3-5`) | `IsPseudoConvexOptProblem`, `alg1_fejer_decrease`, `tendsto_alg1BetaLower_half`, `alg1_tendsto_stationary`, `alg1_ergodic_rate`, `alg2HminRepaired`, `alg2H_lt_alg2Hmin_counterexample`, `alg2_fejer_decrease`, `alg2_tendsto_stationary`, `alg2_ergodic_rate`, `alg2_ergodic_rate_of_one_le` |
| [`Papers/arxiv-2512.04575/ConvexIPC.lean`](Papers/arxiv_2512_04575/ConvexIPC.lean) | Sections 3.2 & 3.3 (`as2`, `lem3-4`, `lem3-5`, `prop3-2`, `the3-4`, `the3-6`, `eqn3-22`–`eqn3-223`) | `IsConvexOptProblem`, `alg3_inner_sub_dir_ge_kappa3`, `alg3_alphaAt_ge_alphaMin`, `alg3_fejer_decrease`, `alg3_tendsto_stationary`, `alg3_ergodic_rate`, `half_lt_alg3Alpha_fixed_step`, `alg3_fixed_step_eta_mem_Ioo_and_eq_ipcStep` |
| [`Papers/arxiv-2512.04575/Witnesses.lean`](Papers/arxiv_2512_04575/Witnesses.lean) | Non-vacuity & Section 4 prototypes (`EuclideanSpace ℝ (Fin 2)`) | Non-convex smooth pseudo-convex 2D witness (`pcObj2`, `not_convexOn_pcObj2`), anisotropic `arctan`-logarithmic-quadratic convex 2D witness (`cvxObj2`), non-collinear rotation witness (`rotGrad2`), 2D adaptive stepsize counterexample (`alg2H_lt_alg2Hmin_counterexample_euclidean2`) |
| [`Papers/arxiv-2512.04575.lean`](Papers/arxiv_2512_04575/) | Umbrella export | Publicly re-exports all six formalization modules |
