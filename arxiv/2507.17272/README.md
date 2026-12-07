# Frank–Wolfe Algorithm for Star-Convex Functions (`arXiv:2507.17272v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of R. Díaz Millán, O. P. Ferreira, and J. Ugon, *"Frank–Wolfe algorithm for star-convex functions"* (`arXiv:2507.17272v1`).

## Source & Attribution

- **Title**: *Frank--Wolfe algorithm for star-convex functions*
- **Author(s)**: R. Díaz Millán, Orizon Pereira Ferreira, Julien Ugon
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2507.17272 (`arXiv:2507.17272v1`); arXiv math.OC (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All formalizable definitions, examples, propositions, lemmas, and theorems from the compiled source `0.1StarConvex10July2025.tex` (`arXiv:2507.17272v1`) are formalized in `namespace Papers.arxiv_2507_17272` on canonical `EuclideanSpace ℝ (Fin n)` carriers and upstream conditional-gradient and convex-gradient primitives (`TauCeti.frankWolfeStepSize`, `TauCeti.frankWolfeGap`, `TauCeti.IsFrankWolfeSeqOn`, `convexOn_iff_tangent_le_of_hasGradientAt`, and `strictConvexOn_iff_tangent_lt_of_hasGradientAt`), proved unconditionally under standard Lean axioms.

Nine minor statement discrepancies in the compiled preprint—concerning segment inclusion on non-convex domains, initial index `k = 0` in the quadratic-descent recurrence, local convexity and exponent/weight hypotheses in the Section 3 examples, unclamped warm-started Armijo trial stepsizes and the backtracking factor `\beta` in the Armijo stepsize lower bound, and the lower bounds `2^{j_k} L_k \ge 2 L_0` and `L_0 \le L_k` when `L_0 > L` in the adaptive Lipschitz sequence—are documented with compiling counterexamples on genuine carriers and sharp repaired theorems in [Formalization Notes](#formalization-notes).

## Section-to-Module Map

| Source section (`0.1StarConvex10July2025.tex`) | Lean module | Main results formalized |
| :--- | :--- | :--- |
| Section 2 (Preliminaries) | [`Papers/arxiv_2507_17272/Preliminaries.lean`](Papers/arxiv_2507_17272/Preliminaries.lean) | Lipschitz-gradient regularity (`HasLipschitzGradOn`), first-order gradient characterizations of convexity and strict convexity (`convexOn_univ_iff_gradient_le`, `strictConvexOn_univ_iff_gradient_lt`), quadratic descent lemma along segments and convex domains (`apply_add_smul_le_of_hasLipschitzGradOn`, `apply_add_smul_le_of_convex`) with disconnected-domain counterexample, and `O(1/k)` scalar recurrences (`seq_rate_quad_descent`, `seq_rate_diminishing`) with shifted-index counterexample. |
| Section 3 (Star-Convex Functions, core theory) | [`Papers/arxiv_2507_17272/StarConvex.lean`](Papers/arxiv_2507_17272/StarConvex.lean) | Global minimizer sets (`globalMinSet`), star-convex functions (`IsStarConvexFunOn`), convexity of minimizer sets and star-convexity of sublevel sets, bridges from `ConvexOn` and strict minima, first-order variational inequality (`inner_gradient_le_apply_sub_of_isStarConvexFunOn`, `inner_gradient_le_sub_of_isStarConvexFunOn`), and stationarity optimality (`mem_globalMinSet_of_forall_inner_gradient_nonneg`). |
| Section 3 (Star-Convex Functions, Examples 3.2–3.7) | [`Papers/arxiv_2507_17272/StarConvexExamples.lean`](Papers/arxiv_2507_17272/StarConvexExamples.lean) | Exponential-damped absolute value (`absMulOneSubExpNeg`), bivariate quartic (`quarticStarExample`), positively homogeneous functions of degree `r ≥ 1` (`apply_combo_zero_le_of_posHomog`, `isStarConvexFunOn_univ_of_posHomog`), `ℓ_p` power sums (`lpQuasiNorm`, including convexity for `p ≥ 1` via `convexOn_univ_lpQuasiNorm_of_one_le`) and geometric mean (`geomMeanAbs`), radial norm powers (`normRpow`), and weighted squared distance to star-shaped sets (`weightedSqInfDist`), with counterexamples and repaired statements. |
| Section 4 (The optimization problem) & Section 5 (Algorithm 1) | [`Papers/arxiv_2507_17272/ProblemAndOracle.lean`](Papers/arxiv_2507_17272/ProblemAndOracle.lean) | Constrained optimal value (`optimalValue`), first-order stationarity (`IsStationaryPointOn`), linear optimization oracles (`IsLinearOracleOn`, `canonicalLinearOracle`), scalar gap (`oracleGap`, sign-reversed bridge `oracleGap_eq_neg_frankWolfeGap` to `TauCeti.frankWolfeGap`), continuity and zero-gap stopping criterion (`continuousOn_oracleGap`, `oracleGap_eq_zero_iff_isStationaryPointOn`), Frank–Wolfe trajectories (`IsFWTrajectoryOn`), and star-convex suboptimality bound (`sub_optimalValue_le_abs_oracleGap`). |
| Section 5 (Armijo backtracking) & Subsection 5.1 | [`Papers/arxiv_2507_17272/ArmijoConvergence.lean`](Papers/arxiv_2507_17272/ArmijoConvergence.lean) | Armijo backtracking stepsize (`armijoStepIndex`, `armijoStepsize`), finite termination (`exists_armijoStepPred`), stepsize lower bound (`armijoStepsize_ge_mul_abs_oracleGap`), `O(1/k)` primal convergence rate (`armijo_suboptimality_rate`), counterexamples to unclamped warm-started trial stepsizes (`exists_counterexample_warmArmijo_infeasible`) and to the printed `\beta`-in-denominator constant (`exists_counterexample_printed_armijo_gamma`), and full-trajectory non-convex star-convex witness (`exists_nonconvex_armijo_fw_rate`). |
| Section 5 (Adaptive stepsize, Remark 1, Diminishing stepsize) & Subsection 5.2 | [`Papers/arxiv_2507_17272/AdaptiveConvergence.lean`](Papers/arxiv_2507_17272/AdaptiveConvergence.lean) | Lipschitz-based adaptive backtracking (`adaptiveTrialStepsize`, `adaptiveBacktrackIndex`, `adaptiveStepsize`, `IsAdaptiveFWTrajectoryOn`), quadratic-model descent and `L_k ≤ max L₀ L ≤ L + L₀` bounds (`adaptiveStepsize_le_quad_model`, `apply_fwStep_adaptive_le_half`, `IsAdaptiveFWTrajectoryOn.lipschitzSeq_le_max`, `adaptiveStepsize_ge_min`), known-Lipschitz and diminishing one-step bounds (`knownLipschitz_one_step_bound`, `diminishing_one_step_bound`), `O(1/k)` primal and minimum dual-gap rates (`adaptive_fw_complexity`, `diminishing_fw_complexity`, `knownLipschitz_fw_complexity`), and full-trajectory non-convex star-convex witnesses (`exists_nonconvex_adaptive_fw_rate`, `exists_nonconvex_diminishing_fw_rate`, `exists_nonconvex_knownLipschitz_fw_rate`). |
| Root re-export | [`Papers/arxiv_2507_17272.lean`](Papers/arxiv_2507_17272/) | Publicly exports all six modules under `Papers.arxiv_2507_17272`. |

## Formalization Notes

All notes below refer to the compiled LaTeX source `0.1StarConvex10July2025.tex` (`arXiv:2507.17272v1`) of R. Díaz Millán, O. P. Ferreira, and J. Ugon, *"Frank–Wolfe algorithm for star-convex functions"*.

### 1. Segment inclusion in Proposition 2.2 (lines 135–140)

- **Source statement**: Proposition 2.2 assumes `f : \mathbb{R}^n \to \mathbb{R}` is differentiable with `L`-Lipschitz gradient on an arbitrary subset `\mathcal{C} \subseteq \mathbb{R}^n`, `x \in \mathcal{C}`, `v \in \mathbb{R}^n`, `\lambda \in [0, 1]`, and `x + \lambda v \in \mathcal{C}`, and concludes `f(x + \lambda v) \le f(x) + \nabla f(x)^\top v \lambda + \frac{L}{2}\|v\|^2 \lambda^2`.
- **Discrepancy**: Convexity of `\mathcal{C}` is not assumed until Sections 3–4. When `\mathcal{C}` is disconnected, `f` can vary arbitrarily off `\mathcal{C}` while maintaining `\nabla f \equiv 0` on `\mathcal{C}`.
- **Counterexample & repair**: `Papers.arxiv_2507_17272.exists_counterexample_descentLemma_disconnected` constructs `\mathcal{C} = \{0, e_0\} \subset \mathbb{R}` and `f(z) = 3 z_0^2 - 2 z_0^3` (`\nabla f = 0` on `\mathcal{C}`, `f(0) = 0`, `f(e_0) = 1 > 0`). Requiring `segment ℝ x (x + lam • v) ⊆ C` (`Papers.arxiv_2507_17272.apply_add_smul_le_of_hasLipschitzGradOn`) or `Convex ℝ C` (`Papers.arxiv_2507_17272.apply_add_smul_le_of_convex`) restores the quadratic upper bound.

### 2. Initial index `k = 0` in Lemma 2.3 (lines 145–150)

- **Source statement**: Lemma 2.3 states that if `\{a_k\}_{k \in \mathbb{N}}` is nonnegative and `\Gamma a_k^2 \le a_k - a_{k+1}` for `k = 1, \dots, \ell` (`\Gamma > 0`), then `a_\ell \le a_0 / (1 + \ell \Gamma a_0) < 1 / (\Gamma \ell)`.
- **Discrepancy**: Omitting `k = 0` decouples `a_0` from `a_1` (unlike Polyak 1987, Ch. 2, Lemma 6, p. 48, and the paper's own application to `k = 0, 1, \dots` on lines 495–496).
- **Counterexample & repair**: `Papers.arxiv_2507_17272.exists_counterexample_printed_lemma_taxa2` takes `a_0 = 1/2`, `a_1 = 1`, `a_{k+2} = 0`, `\Gamma = 1`, and `\ell = 1`, for which `a_1 = 1 > 1/3 = a_0 / (1 + \Gamma a_0)` and `a_1 = 1 \not< 1 = 1 / (\Gamma \cdot 1)`. Assuming `\Gamma a_k^2 \le a_k - a_{k+1}` for all `k < \ell` with `1 \le \ell` establishes both inequalities (`Papers.arxiv_2507_17272.seq_rate_quad_descent`).

### 3. Local convexity near the origin in Example 3.2 (line 177)

- **Source statement**: For `f(t) = |t|(1 - e^{-|t|})`, Example 3.2 states that its second derivative changes sign, indicating that `f` is not convex on any interval containing the origin.
- **Discrepancy**: While `f` is not convex on `\mathbb{R}` (`Papers.arxiv_2507_17272.not_convexOn_univ_absMulOneSubExpNeg`), `f'(0) = 0` and `f''(t) = (2 - |t|) e^{-|t|} \ge 0` for `0 < |t| \le 2`, so `f` is convex on `[-2, 2]` and only changes convexity at `|t| = 2`.
- **Counterexample & repair**: `Papers.arxiv_2507_17272.convexOn_closedBall_two_absMulOneSubExpNeg` proves `ConvexOn ℝ {x | |x.ofLp 0| ≤ 2} absMulOneSubExpNeg`.

### 4. Non-zero global minimizers in Example 3.4 (lines 186–200)

- **Source statement**: Example 3.4 states that every continuous, nonnegative, positively homogeneous function `f : \mathbb{R}^n \to \mathbb{R}` of degree `r \ge 1` is star-convex, checking the secant inequality only at `x^* = 0`.
- **Discrepancy**: Definition 3.1 requires the secant inequality with respect to *every* global minimizer `x^* \in X^*`. If `f` vanishes away from `0`, `X^*` need not be convex.
- **Counterexample & repair**: `Papers.arxiv_2507_17272.exists_counterexample_posHomog_not_starConvex` exhibits `f(s, t) = s^2 t^2` on `\mathbb{R}^2` (continuous, nonnegative, positively homogeneous of degree `4 \ge 1`), whose global minimizer set is the union of the coordinate axes and which fails star-convexity between `(1, 0)` and `(0, 1)`. Requiring `f(x) > 0` for `x \ne 0` ensures `X^* = \{0\}` and full star-convexity (`Papers.arxiv_2507_17272.isStarConvexFunOn_univ_of_posHomog`).

### 5. Nonpositive exponents `p \le 0` in Example 3.5 (lines 204–218)

- **Source statement**: Example 3.5 states that `f_p(x) := (\sum_{i=1}^n |x_i|^p)^{1/p}` is star-convex for all `p \in \mathbb{R}`, with `f_0(x) = (\prod_{i=1}^n |x_i|)^{1/n}` at `p = 0`.
- **Discrepancy**: For `p < 0`, `|x_i|^p` is undefined on coordinate hyperplanes; for `p = 0` and `n \ge 2`, `f_0` vanishes on the entire union of coordinate hyperplanes rather than only at `0`, failing star-convexity.
- **Counterexample & repair**: `Papers.arxiv_2507_17272.not_isStarConvexFunOn_univ_geomMeanAbs_fin2` shows `f_0` on `\mathbb{R}^2` vanishes at `(1, 0)` and `(0, 1)` but equals `1/2 > 0` at `(1/2, 1/2)`. Restricting to `0 < p` yields `X^* = \{0\}` and full star-convexity (`Papers.arxiv_2507_17272.isStarConvexFunOn_univ_lpQuasiNorm`).

### 6. Exponent range `0 < r < 1` and concavity in Example 3.6 (lines 220–230)

- **Source statement**: For `0 < r < 1`, Example 3.6 applies Example 3.4 to `f_r(x) := \|x\|^r` to conclude star-convexity and also states that `f_r` is concave on `\mathbb{R}^n`.
- **Discrepancy**: Example 3.4 requires degree `r \ge 1`. For `n \ge 1` and `0 < r < 1`, `\|x\|^r` is strictly subadditive along rays from `0` (hence not star-convex), and for every `r > 0` it has a strict global minimum at `0` (hence is not concave on `\mathbb{R}^n`).
- **Counterexample & repair**: `Papers.arxiv_2507_17272.not_isStarConvexFunOn_univ_normRpow_of_lt_one` and `Papers.arxiv_2507_17272.not_concaveOn_univ_normRpow_of_pos` establish both negative results for `1 \le n`, while `Papers.arxiv_2507_17272.isStarConvexFunOn_univ_normRpow_of_one_le` proves star-convexity for `1 \le r`.

### 7. Zero weights `\omega_i = 0` in Example 3.7 (lines 236–270)

- **Source statement**: Example 3.7 takes nonnegative weights `\omega_i` with `\sum_{i=1}^m \omega_i = 1` and defines `f(x) := \sum_{i=1}^m \omega_i d_{\mathcal{C}_i}^2(x)`, concluding `f` is star-convex with respect to `X^* = \bigcap_{i=1}^m \mathcal{C}_i`.
- **Discrepancy**: When some `\omega_i = 0`, the global minimizer set of `f` is `\bigcap_{\omega_i > 0} \mathcal{C}_i` rather than `\bigcap_{i=1}^m \mathcal{C}_i`, which need not be star-shaped about all of its points.
- **Counterexample & repair**: `Papers.arxiv_2507_17272.exists_counterexample_zero_weight_weightedSqInfDist` uses the coordinate cross and `\{0\}` in `\mathbb{R}^2` with weights `(1, 0)`, yielding a non-star-convex objective. Requiring `0 < \omega_i` for all `i` ensures `globalMinSet Set.univ f = \bigcap_i \mathcal{C}_i` and full star-convexity (`Papers.arxiv_2507_17272.isStarConvexFunOn_univ_weightedSqInfDist`).

### 8. Unclamped trial stepsizes and backtracking factor `\beta` in Armijo backtracking (Section 5, Eq. (7), and Lemma 5.1, Eq. (12), lines 371–381, 432, 447–461)

- **Source statement**: The Armijo backtracking rule in Section 5 (Eq. (7)) sets `\bar\lambda_0 = 1`, `\lambda_k := \beta^{\ell_k} \bar\lambda_k`, and `\bar\lambda_{k+1} := \beta^{\ell_k - 1}\bar\lambda_k`. Lemma 5.1 (Eq. (12)) defines `\gamma = \min\{1 / (\rho \mathrm{diam}(\mathcal{C})), 2(1 - \zeta) / (\beta L \mathrm{diam}(\mathcal{C})^2)\}` and derives the `0 < \lambda_k < 1` case from `f(x^k + \beta \lambda_k d^k) > f(x^k) + \zeta \beta \lambda_k \omega(x^k)`.
- **Discrepancy**:
  1. When `\ell_0 = 0` and `\bar\lambda_0 = 1`, the unclamped update `\bar\lambda_1 = \beta^{-1} > 1` allows `\lambda_1 = \beta^{-1} > 1`, violating `\lambda_k \in (0, 1]` and pushing `x^2` outside `\mathcal{C}`.
  2. Under classic Armijo (`\bar\lambda_k = 1`, line 380), when `0 < \lambda_k = \beta^{\ell_k} < 1` (`\ell_k \ge 1`), the previous rejected step is `\beta^{\ell_k - 1} = \lambda_k / \beta` rather than `\beta \lambda_k`, placing `\beta` in the numerator of `\gamma` (`2\beta(1 - \zeta) / (L \mathrm{diam}(\mathcal{C})^2)`).
- **Counterexample & repair**: `Papers.arxiv_2507_17272.exists_counterexample_warmArmijo_infeasible` exhibits a quadratic polynomial on `[0, 1]^2` (`\beta = 1/2`, `\zeta = 1/10`, `x^0 = (0, 0)`) where `\ell_0 = 0`, `\bar\lambda_1 = 2`, `\lambda_1 = 2`, and `x^2 = (1, -1) \notin [0, 1]^2`. For classic Armijo (`\bar\lambda_k = 1`), `Papers.arxiv_2507_17272.exists_counterexample_printed_armijo_gamma` exhibits `f(x) = 2 x_0^2` on `[0, 1]` (`L = 4`, `\zeta = 4/5`, `\beta = 1/2`, `x = 1`) where the accepted stepsize is `\lambda = 1/4 < 4/5 = \gamma_{\mathrm{printed}} |\omega(1)|` under the printed formula `\gamma_{\mathrm{printed}} = \min\{1/(\rho\,\mathrm{diam}(\mathcal{C})), 2(1-\zeta)/(\beta L\,\mathrm{diam}(\mathcal{C})^2)\}`. Replacing `\gamma_{\mathrm{printed}}` by `Papers.arxiv_2507_17272.armijoRateConst` (`\gamma = \min\{1 / (\rho \mathrm{diam}(\mathcal{C})), 2\beta(1 - \zeta) / (L \mathrm{diam}(\mathcal{C})^2)\}`), `Papers.arxiv_2507_17272.armijoStepsize_ge_mul_abs_oracleGap` establishes `\lambda_k \ge \gamma |\omega(x^k)|` and preserves Theorem 5.2 (`Papers.arxiv_2507_17272.armijo_suboptimality_rate`).

### 9. Lower bound `L_0 \le L_k` when `L_0 > L` in Proposition 5.3 (lines 555–567)

- **Source statement**: Under `L_{k+1} := 2^{j_k - 1} L_k` (Eq. (10), line 403), Proposition 5.3 states `2^{j_k} L_k \ge 2 L_0` and `L_0 \le L_k \le L + L_0` for all `k \in \mathbb{N}`.
- **Discrepancy**: When `L_0 > L`, `j = 0` already satisfies Eq. (9) at `k = 0`, so `j_0 = 0`, `2^{j_0} L_0 = L_0 < 2 L_0`, and `L_1 = L_0 / 2 < L_0`.
- **Counterexample & repair**: `Papers.arxiv_2507_17272.exists_counterexample_adaptiveLipschitzSeq_lt_init` verifies both `2^{j_0} L_0 = 2 < 4 = 2 L_0` and `L_1 = 1 < 2 = L_0` for `f(x) = -x_0` on `[0, 1]` (`L = 1`, `L_0 = 2`). The upper bound `0 < L_k \le \max\{L_0, L\} \le L + L_0` holds unconditionally (`Papers.arxiv_2507_17272.IsAdaptiveFWTrajectoryOn.lipschitzSeq_le_max`, `IsAdaptiveFWTrajectoryOn.lipschitzSeq_le_add`) and suffices for Proposition 5.3's stepsize lower bound (`Papers.arxiv_2507_17272.adaptiveStepsize_ge_min`) and Theorem 5.5 (`Papers.arxiv_2507_17272.adaptive_fw_complexity`).
