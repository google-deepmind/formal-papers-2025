# Smooth Integer Encoding via Integral Balance (`arXiv:2505.02259v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Stanislav Semenov, *Smooth Integer Encoding via Integral Balance* (`arXiv:2505.02259v1`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All source line numbers below refer to `smooth_integer_encoding.tex` (`arXiv:2505.02259v1`). In addition to the three mathematical discrepancies detailed below, note that Section 4.1 (`lines 253–256`) and Section 10.2 (`lines 907–909`) present $I(N) = \delta\sqrt{2\pi}\sum_{n=1}^N a_n$ and its multidimensional analogue as small-$\delta$ approximations due to Gaussian bump overlap, whereas linearity of the Lebesgue integral makes both identities exact for every $\delta > 0$ (`Papers.arxiv_2505_02259.integralMap_eq_mul_partialSum`, `Papers.arxiv_2505_02259.multiIntegralMapWith_eq_mul_sum`, and `Papers.arxiv_2505_02259.multiIntegralMap_eq_mul_sum`).

### 1. Polynomial $\Theta(1/N)$ vs. Claimed Exponential Decay and Bounded-$\delta$ Uniformity

- **Source location**: Section 4.1 (`lines 243–266`), Section 4.3 (Proposition 4.1 and its proof, `lines 291–318`), and Section 5.3 (`lines 373–384`).
- **Note**: The source asserts $a_n \sim \mathcal{O}(2^{-n}/n)$, the existence of constants $C > 0$ and $\rho \in (0, 1)$ satisfying $|a_n| \le C\rho^n$ for all $n \ge 1$ and $|I(N)| \le \delta\sqrt{2\pi}\,\frac{C\rho^{N+1}}{1-\rho}$ for all $N \ge 1$, the heuristic threshold scaling $\varepsilon \sim C\rho^{N_{\max}}$ (Section 5.3, predicting $\varepsilon = 10^{-3}$ at $\rho = 0.5, N_{\max} = 10, C = 1$), and uniform convergence of $I(N) \to 0$ without restricting $\delta$ to a bounded set.
- **Mathematical reason**: Although the geometric term $(1/2)^n/n$ decays exponentially, the alternating harmonic term $(-1)^n/n$ decays only polynomially at rate $1/n$. Consequently $|a_n| \ge 1/(2n)$ for all $n \ge 1$ and $|S(N)| \ge 1/(4(N+1))$ for all $N \ge 1$ (e.g., $|S(10)| \ge 1/44 > 10^{-3}$). Moreover, since $I(\delta, N) = \delta\sqrt{2\pi}\,S(N)$ scales linearly in $\delta$ and $S(N) \neq 0$ for every $N \ge 1$, $\sup_{\delta > 0} |I(\delta, N)| = \infty$ for each fixed $N \ge 1$, preventing uniform convergence over the unbounded half-line $\delta \in (0, \infty)$.
- **Lean counterexamples** (`Papers/arxiv_2505_02259/SeriesConvergence.lean`):
  - `Papers.arxiv_2505_02259.coeff_abs_lower` and `Papers.arxiv_2505_02259.not_exp_decay_coeff`: for every $C > 0$ and $\rho \in (0, 1)$, there exists $n \ge 1$ with $C\rho^n < |a_n|$.
  - `Papers.arxiv_2505_02259.abs_partialSum_ge` and `Papers.arxiv_2505_02259.not_exp_decay_integralMap`: for every $\delta > 0$, $C > 0$, and $\rho \in (0, 1)$, there exists $N \ge 1$ with $\delta\sqrt{2\pi}\,\frac{C\rho^{N+1}}{1-\rho} < |I(\delta, N)|$.
  - `Papers.arxiv_2505_02259.not_tendstoUniformlyOn_integralMap_zero_Ioi`: `fun N δ ↦ integralMap δ N` fails to converge uniformly to $0$ on `Set.Ioi 0`.
- **Amended theorems** (`Papers/arxiv_2505_02259/SeriesConvergence.lean`):
  - Sharp $\Theta(1/N)$ rates: `abs_partialSum_le`, `abs_partialSum_ge`, and `abs_integralMap_le`.
  - Pointwise and bounded-$\delta$ uniform convergence: `tendsto_integralMap_zero` ($\delta > 0$) and `tendstoUniformlyOn_integralMap_zero` ($\delta \in (0, \delta_0]$ for any $\delta_0 > 0$).
  - Perturbation stability: `integralMap_delta_perturbation` and `threshold_crossings_stable_of_delta_perturbation`.

### 2. Empty Local-Minimum Recovery Set for Small $\varepsilon$ and Separation in Perturbation Stability

- **Source location**: Section 5.1 (`line 339`) and Section 5.2 (`lines 347–364`).
- **Note**:
  1. Section 5.1 defines the inverse mapping as $N := \min \{ k \in \mathbb{N} \mid |I(k)| < \varepsilon \text{ and } |I(k)| \text{ is a local minimum} \}$.
  2. Section 5.2 states that any perturbation satisfying $|\Delta I| < \varepsilon/2$ shifts the recovered $N$ by at most $1$ provided the local oscillation amplitude around $N$ exceeds $\varepsilon + |\Delta I|$, while the argument on `lines 354–364` verifies only the triangle inequality at the single point $N$.
- **Mathematical reason**:
  1. By `abs_partialSum_strictAnti_ge_three`, $|S(k)|$ is strictly decreasing for all $k \ge 3$, while $|S(1)| = 1/2 > 1/8 = |S(2)| < 1/6 = |S(3)|$ and $I(0) = 0$. Therefore $|I(k)|$ has no discrete local minima for $k \ge 3$ and attains its unique positive local minimum at $k = 2$ (even if restricted to $k \ge 1$ without comparing $k = 1$ to $k = 0$), where $|I(2)| = \delta\sqrt{2\pi}/8$. Hence for every tolerance $0 < \varepsilon \le \delta\sqrt{2\pi}/8$, no integer $k$ lies in the Section 5.1 recovery set. Notice that Section 7.4 (`line 526`) and Appendix E.2 (`line 1227`) replace this local-minimum filter with the minimal threshold match $\min \{ k \ge 1 \mid |I(k) - I^*| < \varepsilon \}$.
  2. For minimal threshold matching without an explicit separation margin at earlier iterates $1 \le k < N_0 - 1$ and closeness at $N_0$ or $N_0 + 1$, perturbations bounded everywhere by $|\Delta I_k| < \varepsilon/2$ can shift the minimal index by $2$ or more (e.g., for $\delta = 1/5$, $\varepsilon = 1/20$, $I^* = 0$, $N_0 = 4$ shifts to $N = 6$ when $\Delta I_4 = 1/100$, $\Delta I_5 = -1/100$, and $\Delta I_k = 0$ otherwise).
- **Lean counterexamples** (`Papers/arxiv_2505_02259/ThresholdRecovery.lean`):
  - `Papers.arxiv_2505_02259.no_local_min_abs_integralMap_ge_three`, `Papers.arxiv_2505_02259.local_min_abs_integralMap_eq_two`, and `Papers.arxiv_2505_02259.empty_local_min_near_zero_small_eps`: for every $\delta > 0$ and $\varepsilon \le \delta\sqrt{2\pi}/8$, there exists no $k \in \mathbb{N}$ satisfying `IsLocalMinNearZero (integralMap δ) ε k`.
  - `Papers.arxiv_2505_02259.recovery_shift_large_without_separation`: constructs $\delta = 1/5$, $\varepsilon = 1/20$, and $\Delta I$ with $|\Delta I_k| < \varepsilon/2$ for all $k$ where the minimal threshold match shifts from $N_0 = 4$ to $N = 6$.
- **Amended theorems** (`Papers/arxiv_2505_02259/ThresholdRecovery.lean`):
  - Minimal threshold match `IsMinThresholdMatch` (`isMinThresholdMatch_unique`, `exists_isMinThresholdMatch_integralMap`).
  - Triangle-inequality stability (`threshold_perturbation_triangle`, `threshold_target_perturbation_triangle`) and bounded-shift guarantees `recovery_shift_le_one_of_separation` and `integralMap_recovery_shift_le_one` assuming early-iterate separation $\varepsilon + |\Delta I_k| \le |I(k) - I^*|$ for $1 \le k < N_0 - 1$ and closeness $|I(k) - I^*| + |\Delta I_k| < \varepsilon$ at $k = N_0$ or $k = N_0 + 1$ (jointly inhabited on the Section 7.4 benchmark in `nonvacuity_threshold_recovery`).

### 3. Non-Existence of a Global Single-Valued Inverse for the Continuous Extension

- **Source location**: Section 8.4 (Corollary 8.2 and its proof, `lines 642–667`).
- **Note**: Corollary 8.2 claims that the affine local inverses on $(k, k+1)$ glue into a globally continuous, piecewise-differentiable single-valued inverse $\mathcal{I}^{-1}(I)$ on the range of $I$. (Additionally, `line 658` refers to rare isolated indices where $a_{k+1} = 0$, whereas `coeff_ne_zero` shows $a_n \neq 0$ for every $n \ge 1$.)
- **Mathematical reason**: Because $S(k) < 0$ for odd $k$ and $S(k) > 0$ for even $k \ge 2$, the continuous piecewise-linear map $I(N)$ vanishes at $N = 0$ and changes sign across every unit interval $[k, k+1]$ for $k \ge 1$, producing a zero inside every $(k, k+1)$ (with explicit zeros $I(0) = I(9/5) = I(17/7) = 0$). Thus $I$ fails global injectivity on $[0, \infty)$, admits no global left inverse on its range, and its affine local inverses disagree on overlapping range values.
- **Lean counterexamples** (`Papers/arxiv_2505_02259/ContinuousExtension.lean`):
  - `Papers.arxiv_2505_02259.contIntegralMap_zeros_explicit` and `Papers.arxiv_2505_02259.exists_zero_contIntegralMap_Ioo`: $I(0) = I(9/5) = I(17/7) = 0$ and $I$ has a zero in $(k, k+1)$ for every $k \ge 1$.
  - `Papers.arxiv_2505_02259.not_injectiveOn_contIntegralMap` and `Papers.arxiv_2505_02259.no_global_inverse_contIntegralMap`: $I$ is not injective on $[0, \infty)$ and admits no global left inverse.
  - `Papers.arxiv_2505_02259.localInverse_overlap_disagree`: $0$ lies in the images of $[0, 1]$, $[1, 2]$, and $[2, 3]$, where `localInverse δ 0`, `localInverse δ 1`, and `localInverse δ 2` evaluate to $0$, $9/5$, and $17/7$ respectively.
- **Amended theorems** (`Papers/arxiv_2505_02259/ContinuousExtension.lean`):
  - Intervalwise strict monotonicity and injectivity on each unit interval $[k, k+1]$: `strictAnti_contIntegralMap_Icc_even`, `strictMono_contIntegralMap_Icc_odd`, and `injOn_contIntegralMap_Icc`.
  - Smooth local affine inverses `localInverse δ k`: exact left-inverse (`localInverse_left_inv`), range containment (`localInverse_mem_Icc`), right-inverse (`localInverse_right_inv`), interval image (`image_contIntegralMap_Icc`), $C^\infty$ regularity (`contDiff_localInverse`), and derivative formula (`hasDerivAt_localInverse`).

## Source & Attribution

- **Title**: *Smooth Integer Encoding via Integral Balance*
- **Author(s)**: Stanislav Semenov
- **Copyright**: Copyright © 2025 Stanislav Semenov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02259 (`arXiv:2505.02259v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**:
  - Core definitions (`coeff`, `partialSum`, `gaussianBump`, `encodingFun`, `integralMap`, `contEncodingFun`, `contIntegralMap`, `genSmoothEncodingFun`, `genSmoothIntegralMap`, `sigmoid`, `smoothEncodingFun`, `smoothIntegralMap`, `multiEncodingFunWith`, `multiIntegralMapWith`, `multiEncodingFun`, `multiIntegralMap`), $C^\infty$ smoothness in $t$, Lebesgue integrability, and exact Gaussian integral evaluations (including the exact identity $I(N) = \delta\sqrt{2\pi}\,S(N)$ for all $\delta > 0$, the general and separable multivariate integral formulas on `EuclideanSpace ℝ (Fin d)`, and separable product factorization `multiIntegralMap_eq_prod_integralMap`).
  - Classical series identities $\sum_{n=1}^\infty (1/2)^n/n = \ln 2$, $\sum_{n=1}^N (-1)^n/n \to -\ln 2$, and $\sum_{n=1}^N a_n \to 0$; alternating signs; sharp $\Theta(1/N)$ bounds on $S(N)$ and $I(N)$; strict monotonicity of $|S(N)|$ for $N \ge 3$; uniqueness of the local minimum at $N = 2$; global injectivity of `partialSum` and `integralMap δ`; and coordinatewise convergence `tendsto_multiIntegralMap_zero`.
  - Repaired convergence and stability proposition (Proposition 4.1): pointwise convergence $I(N) \to 0$ for $\delta > 0$, uniform convergence over bounded intervals $\delta \in (0, \delta_0]$, and exact $\delta$-perturbation Lipschitz stability.
  - Threshold-based integer recovery (`IsMinThresholdMatch`), triangle-inequality perturbation bounds, $\pm 1$ stability under an explicit separation condition, exact rational evaluations of $S(1), \dots, S(8)$, the Section 7.4 / Table 1 recovery benchmark ($\delta = 0.2$, $I^* = 0.028$, $\varepsilon = 0.005 \mapsto N = 8$), and a joint intended-domain nonvacuity witness.
  - Continuous piecewise-linear extension theorem (Theorem 8.1): global continuity of `contIntegralMap δ` on $[0, \infty)$, $C^\infty$ smoothness on every open unit interval $(k, k + 1)$, exact left/right one-sided derivatives at integers, and non-differentiability (derivative jump discontinuities) at every integer $k \ge 1$.
  - Repaired inversion corollary (Corollary 8.2): strict intervalwise monotonicity/antitonicity on $[k, k + 1]$ and explicit $C^\infty$ affine local inverses `localInverse δ k` with exact left/right inverse and image characterizations.
  - Globally $C^\infty$ smooth transition encoding (Section 8.5 and Appendix D): general transition-weight regularity, integrability, term-by-term Lebesgue integration, $C^\infty$ smoothness in $t$ and $N$, and asymptotic vanishing $I_{\mathrm{smooth}}(N) \to 0$ (`genSmoothEncodingFun` / `genSmoothIntegralMap`), together with the Appendix D logistic-sigmoid specialization (`sigmoid`, `smoothEncodingFun`, `smoothIntegralMap`).
- **Formalization notes & non-theorem prose**: Three source claims that fail as written are refuted by compiling Lean counterexamples and replaced by sharp amended theorems in `## Formalization Notes`. Informal motivational discussion, heuristic spline/binary-search runtime notes, Python plotting scripts, and speculative parameter-family remarks (Sections 9 and 10.1) are descriptive prose outside theorem-proving scope.

## Module Map

| File | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2505_02259/Defs.lean) | Core definitions, smoothness in `t`, integrability, exact Gaussian integrals, and multivariate extensions |
| [`SeriesConvergence.lean`](Papers/arxiv_2505_02259/SeriesConvergence.lean) | Series cancellation, sharp $\Theta(1/N)$ decay, oscillation, amended Proposition 4.1, and Note 1 refutations |
| [`ThresholdRecovery.lean`](Papers/arxiv_2505_02259/ThresholdRecovery.lean) | Minimal threshold recovery, separation stability, Table 1 / Section 7.4 witness, and Note 2 refutations |
| [`ContinuousExtension.lean`](Papers/arxiv_2505_02259/ContinuousExtension.lean) | Piecewise-linear extension Theorem 8.1, local affine inverses, and Note 3 refutations |
| [`SmoothSigmoid.lean`](Papers/arxiv_2505_02259/SmoothSigmoid.lean) | Analytic properties, $C^\infty$ regularity in $N$ and $t$, and asymptotic vanishing for general smooth transitions and logistic sigmoid |
