# Entropic Optimal Transport under Martingale-Type Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source of Xun Tang, Michael Shavlovsky, Holakou Rahmanian, Tesi Xiao, and Lexing Ying, *An efficient algorithm for entropic optimal transport under martingale-type constraints* (`arXiv:2508.17641`, `main.tex`), together with Lean 4 counterexamples and amended formulations proved under standard Lean axioms in `Papers/arxiv_2508_17641/`.

### 1. Slack-Block Entropic Radius Bound in Proof of Theorem 1

- **Source location**: `main.tex`, lines 310–317.
- **Note**: On the augmented slack polytope $\mathcal{Q}$, the proof argues from $\mathbf{1}^{\top}(S + T + E)\mathbf{1} + q \le 3\varepsilon$ that
  $$
  \max_{(P,S,T,E,q),\,(P',S',T',E',q') \in \mathcal{Q}} \bigl(H(S,T,E,q) - H(S',T',E',q')\bigr) \le 3\varepsilon \log(3nd + 1)
  $$
  and consequently $R_H \le \log(n^2) + 3\varepsilon \log(3nd + 1)$. Because $\mathbf{1}^{\top}(S + T + E)\mathbf{1} + q = 3\|E\|_1 + q = 3\varepsilon - 2q$ varies over $[\varepsilon, 3\varepsilon]$ rather than holding a fixed total mass, the negative-entropy oscillation of $(S, T, E, q)$ scales with $\varepsilon \log(1 / \varepsilon)$ rather than $3\varepsilon \log(3nd + 1)$.
- **Counterexample**: [`Papers.arxiv_2508_17641.entropy_radius_bound_counterexample`](Papers/arxiv_2508_17641/Benchmarks.lean#L728-L795) instantiates $n = 1$, $d = 1$, $\varepsilon = 1/100$, $r = c = [1]$, $V = W = [0]$, and $P = [1]$, with two feasible slack vectors $z_1 = (P, 0, 0, 0, \varepsilon)$ and $z_2 = (P, \varepsilon, \varepsilon, \varepsilon, 0)$ in $\mathcal{Q}$. Then
  $$
  H(S_1, T_1, E_1, q_1) - H(S_2, T_2, E_2, q_2)
  = \mathrm{lpNegEntropy}(z_1) - \mathrm{lpNegEntropy}(z_2)
  = 2\varepsilon \log 100
  > \log(1^2) + 3\varepsilon \log(3 \cdot 1 \cdot 1 + 1).
  $$
- **Formalization**: The exponential convergence conclusion of Theorem 1 holds as stated when $\Delta$ is defined intrinsically on $\mathcal{Q}$ as $\Delta := \Delta_{\mathcal{Q}} / (1 + R_H) > 0$, where $\Delta_{\mathcal{Q}}$ and $R_H$ are the vertex optimality gap and exact entropic oscillation of $\mathcal{Q}$ (formalized in [`thm_exp_convergence_OT_rect`](Papers/arxiv_2508_17641/StabilityAndConvergence.lean#L693-L824) and [`thm_exp_convergence_OT`](Papers/arxiv_2508_17641/StabilityAndConvergence.lean#L827-L839)).

### 2. Unreduced Full-Hessian Inversion in Sinkhorn-Newton-Sparse (SNS)

- **Source location**: `main.tex`, line 468 and line 570.
- **Note**: Both SNS algorithms write the Newton step $\Delta \mathbf{z} \gets -H^{-1}(\nabla f(\mathbf{z}))$ (resp. $-H^{-1}(\nabla g(\mathbf{z}))$) on the full unreduced dual vector $\mathbf{z} = (\mathbf{x}, \mathbf{y}, A, B, u)$ (resp. $\mathbf{z} = (\mathbf{x}, \mathbf{y}, A)$), where $H = \mathrm{Sparisfy}(\nabla^2 f, \rho)$ (resp. $\mathrm{Sparisfy}(\nabla^2 g, \rho)$). Whenever $\rho \ge 1$ (no entries truncated), $H = \nabla^2 f$ (resp. $\nabla^2 g$) is singular on every nonempty finite domain: shifting $(\mathbf{x}, \mathbf{y}) \mapsto (\mathbf{x} + c\mathbf{1}, \mathbf{y} - c\mathbf{1})$ preserves all Gibbs exponents, placing the nonzero shift vector $v_0 = (\mathbf{1}, -\mathbf{1}, 0, 0, 0)$ (resp. $v_0 = (\mathbf{1}, -\mathbf{1}, 0)$) in $\ker(H)$.
- **Counterexamples**: [`motDualHessian_mulVec_shiftNullVec`](Papers/arxiv_2508_17641/ApproxHessianSparsity.lean#L146-L164) and [`not_isUnit_motDualHessian`](Papers/arxiv_2508_17641/ApproxHessianSparsity.lean#L167-L178) prove $\nabla^2 f \, v_0 = 0$ and $\neg \mathrm{IsUnit}(\nabla^2 f)$ for all $\eta \in \mathbb{R}$ and nonempty $\iota$; [`smotDualHessian_mulVec_shiftNullVec`](Papers/arxiv_2508_17641/SMOTHessianSparsity.lean#L412-L428) and [`not_isUnit_smotDualHessian`](Papers/arxiv_2508_17641/SMOTHessianSparsity.lean#L431-L439) prove the corresponding singularity of $\nabla^2 g$.
- **Formalization**: Under balanced marginals $\sum_i r_i = \sum_j c_j$, the dual gradients satisfy $v_0 \cdot \nabla f = 0$ ([`dotProduct_shiftNullVec_motDualGrad`](Papers/arxiv_2508_17641/ApproxHessianSparsity.lean#L182-L194)) and $v_0 \cdot \nabla g = 0$ ([`dotProduct_shiftNullVec_smotDualGrad`](Papers/arxiv_2508_17641/SMOTHessianSparsity.lean#L442-L453)). Eliminating one column multiplier gauge coordinate $y_{j_0} = 0$ yields reduced matrices `sparsifyMotGaugeHessian` and `sparsifySmotGaugeHessian` whose negatives are unconditionally positive definite and invertible for every $\rho \in \mathbb{R}$ and $\eta > 0$, and whose zero-extension ($\Delta y_{j_0} = 0$) recovers an exact solution of the full unreduced Newton system $\nabla^2 f \, \Delta \mathbf{z} = -\nabla f$ (resp. $\nabla^2 g \, \Delta \mathbf{z} = -\nabla g$) at $\rho \ge 1$.

### 3. Last-Iterate Indexing in APDAGD

- **Source location**: `main.tex`, line 690.
- **Note**: Algorithm 5 initializes $k = 0$ and executes `While k < N`, computing $\mathbf{z}_{k+1}$ and incrementing $k \gets k + 1$ so that the loop produces $\mathbf{z}_1, \ldots, \mathbf{z}_N$. Line 690 outputs $\mathbf{z}_{N-1}$, which is undefined for $N = 0$ and discards the final iterate $\mathbf{z}_N$ for $N \ge 1$, failing the $O(1/N^2)$ suboptimality guarantee at $N = 1$.
- **Counterexample**: [`Papers.arxiv_2508_17641.apdagd_last_iter_erratum_counterexample`](Papers/arxiv_2508_17641/Benchmarks.lean#L672-L699) evaluates APDAGD at $N = 1$ on $f(z) = -\frac{1}{2}\|z\|^2$ over `EuclideanSpace ℝ (Fin 2)` with $\mathbf{z}_0 = (1, 0)$ and maximizer $\mathbf{z}^{\star} = (0, 0)$, showing that $\mathbf{z}_{1-1} = \mathbf{z}_0$ has suboptimality $f(\mathbf{z}^{\star}) - f(\mathbf{z}_0) = 1/2 > 0$, whereas `apdagdOutput f gradF z₀ 1 = z₁ = zStar` achieves exact optimality $0$.
- **Formalization**: Output $\mathbf{z}_N$ ([`apdagdOutput`](Papers/arxiv_2508_17641/APDAGD.lean#L220)), which satisfies $f(\mathbf{z}^{\star}) - f(\mathbf{z}_N) \le 2 \max(1, 2 L_{\mathrm{lip}}) \|\mathbf{z}_0 - \mathbf{z}^{\star}\|^2 / N^2$ for all $N \ge 1$ ([`sub_apdagdOutput_le`](Papers/arxiv_2508_17641/APDAGD.lean#L438-L443)).

## Source & Attribution

- **Title**: *An efficient algorithm for entropic optimal transport under martingale-type constraints*
- **Author(s)**: Xun Tang, Michael Shavlovsky, Holakou Rahmanian, Tesi Xiao, Lexing Ying
- **Copyright**: Copyright © 2026 Xun Tang, Michael Shavlovsky, Holakou Rahmanian, Tesi Xiao, Lexing Ying (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17641 (`arXiv:2508.17641v1`); DOI: https://doi.org/10.1007/s40687-026-00637-8; Research in the Mathematical Sciences (Rank #95)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes in Lean 4 the mathematical definitions, optimization problems, duality theory, polyhedral and exponential convergence guarantees, Hessian sparsity theorems, first- and second-order algorithms, and numerical benchmark constructions from `arXiv:2508.17641` (`main.tex`, `767` lines), strictly inside `namespace Papers.arxiv_2508_17641`.

Every theorem across all 14 modules in `Papers/arxiv_2508_17641/` and the supporting `PaperLib` modules is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external axiomatized theorems and zero open-conjecture assumptions. Verified source statement discrepancies (including counterexamples and amended formulations) are documented in `## Formalization Notes`.

**Numerical plots & informal runtime prose**: The three empirical convergence plots in Section 6 (`Figures/MOT_plots_L1.pdf`, `Figures/MOT_plots_random_linear_assignment.pdf`, `Figures/SMOT_plots_random_linear_assignment.pdf`) and informal asymptotic $O(n^2)$ wall-clock runtime remarks are experimental figures and prose complexity commentary rather than formal theorems; their mathematical problem setups (geometric continuation schedule, $\mathrm{Unif}([0,1])$ quantization error bound, balance-constrained feasibility, NDCG diversity threshold, and concrete `Fin 2` non-vacuity witnesses) are formalized in [`Benchmarks.lean`](Papers/arxiv_2508_17641/Benchmarks.lean).

## Module Map

### Supporting Reusable Infrastructure (`PaperLib`)

- `PaperLib.Optimization.LinearProgramming.EntropicConvergence` — polyhedral extreme points, finite-vertex Minkowski–Carathéodory theorem, basic-solution support/nonzero bounds, coordinate negative entropy, and Weed's exponential $\ell_1$ convergence for entropically regularized linear programs.
- `PaperLib.Optimization.LinearProgramming.EntropicDuality` — Fang's unconstrained Lagrangian dual for standard-form entropic LP, exact relative-entropy gap, Fréchet smoothness, Hessian negative-(semi)definiteness, unconditional Fenchel–Rockafellar strong duality, and strict-feasibility Gibbs attainment.

### Paper Modules (`Papers.arxiv_2508_17641`)

| Module | Source Coverage (`main.tex`) | Key Formalized Contents |
|:--- |:--- |:--- |
| [`ProblemFormulation.lean`](Papers/arxiv_2508_17641/ProblemFormulation.lean) | Sections 1–3.1 | Entrywise norms, $(\lambda,\delta)$-sparsity, top-$k$ truncation, exact MOT (`eqn: LP wrong`) & SMOT (`eqn: LP super-martingale`) feasibility, Birkhoff stochastic ranking, approximate MOT LP (`eqn: LP correct`, `eqn: LP correct equivalent form`), and entropic MOT (`eqn: entropic MOT`). |
| [`ContinuousBridge.lean`](Papers/arxiv_2508_17641/ContinuousBridge.lean) | Section 3 (line 228) | Continuous martingale couplings on $\ell_1$-normed $\mathbb{R}^\delta$, Guo–Obłój $\varepsilon \ge W_1(\mu,\hat{\mu}) + W_1(\nu,\hat{\nu})$ feasibility rule, and $\mathrm{Lip}(h)\varepsilon$ cost estimation bound. |
| [`StabilityAndConvergence.lean`](Papers/arxiv_2508_17641/StabilityAndConvergence.lean) | Section 3.2–3.3, Section 4.3 | Polyhedral vertex gap (`defn: notation for LP vertex`, `eqn: LP`), slack $\ell_1$ bound, unique entropic optimizer $P^\star_\eta$, exponential convergence (`thm: exp convergence OT`), and `2n - 1 + nd` basic-solution sparsity. |
| [`DualCalculus.lean`](Papers/arxiv_2508_17641/DualCalculus.lean) | Section 4.1–4.2, Appendix B.1 | Lagrangian & Fang dual (`eqn: dual form`), strong duality, strict-feasibility Gibbs attainment, Fréchet gradient, Sinkhorn column/row scaling (`line: column scaling`, Remark lines 399–401), and positive definiteness of $-\nabla^2_{\mathbf{g}} f$. |
| [`HessianSparsity.lean`](Papers/arxiv_2508_17641/HessianSparsity.lean) | Section 4.2–4.3 | Full MOT dual Hessian `∇² f`, exact formulas for all blocks (`∇_x ∇_a f`, `∇_x ∇_b f`, `∇_y ∇_x f = -η Pᵀ`, `∇_y ∇_{A,B} f`), and $O(n)$ nonzero / $O(1/n)$ sparsity bound on `∇²_g f`. |
| [`ApproxHessianSparsity.lean`](Papers/arxiv_2508_17641/ApproxHessianSparsity.lean) | Section 1.2, Section 4.3 | Shift kernel $v_0$, non-invertibility of `∇² f`, gauge-fixed invertibility of `motGaugeHessian`, `Sparisfy(∇² f, ρ)`, exact $\ell_1$ approximation reduction, and asymptotic $(\lambda_H, \delta_H)$-sparsity near $P^\star_\eta$. |
| [`APDAGD.lean`](Papers/arxiv_2508_17641/APDAGD.lean) | Appendix A (`alg: APDAGD`) | Adaptive primal-dual accelerated gradient descent iteration, line-search termination, Lyapunov descent, quadratic growth of $\beta_k$, and $O(1/N^2)$ dual suboptimality rate. |
| [`MOTAlgorithms.lean`](Papers/arxiv_2508_17641/MOTAlgorithms.lean) | Section 4.1–4.2 (`alg: Sinkhorn`) | Concave Armijo backtracking line search, Weyl `PosDef` perturbation bound, APDAGD specialization to `motDual`, Algorithm 1 (`alg: Sinkhorn`), and Remark 3 three-block alternating maximization. |
| [`MOTSparseNewton.lean`](Papers/arxiv_2508_17641/MOTSparseNewton.lean) | Section 4.3 (`alg: SNS augmented`) | Algorithm 2 (`alg: SNS augmented`), unconditional quadratic-form domination `(1/2) vᵀ(-∇² f)v ≤ vᵀ(-Sparisfy(∇² f, ρ))v`, $\ell_1$ perturbation stability, strict dual ascent, and exact full-Newton recovery for `ρ ≥ 1`. |
| [`SMOT.lean`](Papers/arxiv_2508_17641/SMOT.lean) | Sections 1, 2.2, 5, Appendix B.2 | SMOT conditional-expectation & Birkhoff position identities, decreasing-$W$ strict feasibility, Fang SMOT dual (`eqn: dual form smot`), strong duality, Gibbs attainment, scaling optimality, and `PosDef` of $-\nabla^2_{\mathbf{h}} g$. |
| [`SMOTConvergence.lean`](Papers/arxiv_2508_17641/SMOTConvergence.lean) | Section 5 (line 551) | Polyhedrality & compactness of `smotFeasible`, `2n - 1 + nd` extreme-point sparsity, slack $\ell_1$ bound, unique `smotEntropicOptPlan`, Weed exponential convergence, and asymptotic $(\lambda,\delta)$-sparsity. |
| [`SMOTHessianSparsity.lean`](Papers/arxiv_2508_17641/SMOTHessianSparsity.lean) | Section 5 (lines 501–557) | Exact SMOT Hessian block formulas, $O(n)$ nonzero & $1/n$ sparsity bound for `∇²_h g`, shift kernel & gauge-fixed invertibility, `Sparisfy(∇² g, ρ)`, and unconditional quadratic-form domination. |
| [`SMOTAlgorithms.lean`](Papers/arxiv_2508_17641/SMOTAlgorithms.lean) | Section 5 (`alg: Sinkhorn SMOT`, `alg: SNS augmented SMOT`) | Algorithm 3 (`alg: Sinkhorn SMOT`), asymptotic $(\lambda_H,\delta_H)$-sparsity of `∇² g` near $P^\star_\eta$, Algorithm 4 (`alg: SNS augmented SMOT`), strict ascent, full-Newton recovery, and `Fin 2` witness. |
| [`Benchmarks.lean`](Papers/arxiv_2508_17641/Benchmarks.lean) | Section 6, `## Formalization Notes` | Geometric $\eta$-continuation schedule, Option Pricing $\mathrm{Unif}([0,1])$ quantization & $W_1$ error bound, Balance-Constrained Random Assignment feasibility, NDCG Diversity SMOT thresholds, and compiling formalization notes counterexamples. |
| [`../arxiv-2508.17641.lean`](Papers/arxiv_2508_17641/) | — | Top-level umbrella module exporting all 14 `Papers.arxiv_2508_17641.*` modules. |
