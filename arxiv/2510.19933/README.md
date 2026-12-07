# Beyond the Ideal: Analyzing the Inexact Muon Update

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in:

> Egor Shulgin, Sultan AlRashed (Alrashed), Francesco Orabona, and Peter Richtárik,
> *"Beyond the Ideal: Analyzing the Inexact Muon Update"*,
> `arXiv:2510.19933v1` (`https://arxiv.org/abs/2510.19933`), 2025.

All declarations live in `namespace Papers.arxiv_2510_19933` and are proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or
unproved hypotheses.

## Mathematical Overview & Canonical Shared Carriers

The paper analyzes non-Euclidean steepest-descent and stochastic momentum methods driven by an
inexact Linear Minimization Oracle (LMO), modeling practical orthogonalization approximations (such
as finite-step Newton–Schulz / PolarExpress iterations) inside the Muon optimizer:

- **Norm duality & primal/dual geometry**: stated over arbitrary real inner-product spaces using
  `TauCeti.IsDualNormPair` (`PaperLib.Optimization.Convex.NormedConvexDuality`).
- **Matrix spectral & nuclear norms**: instantiated on `Matrix m n ℝ` with the Frobenius inner
  product (`TauCeti.Analysis.Matrix.Frobenius`), operator norm
  `TauCeti.UnitarilyInvariantSeminorm.opNorm`, nuclear norm `Matrix.nuclearNorm`
  (`PaperLib.Analysis.Matrix.NuclearNorm`), SVD (`TauCeti.Analysis.Matrix.SingularValues`), and
  polar decomposition (`TauCeti.Analysis.Matrix.Polar`).
- **Stochastic filtration & martingale-difference noise**: modeled on general probability spaces
  `(Ω, μ)` with discrete-time filtrations `MeasureTheory.Filtration ℕ mΩ` and connected to
  `MeasureTheory.IsMartingaleDifference` and `MeasureTheory.weightedNoiseSum`
  (`PaperLib.Probability.StochasticApproximation.MartingaleDifference`).

## Module Map & Source Correspondence (`arXiv:2510.19933v1`)

| Module | Main Lean Declarations | Compiled Source Items (`arxiv_submission.tex`) |
|:--- |:--- |:--- |
| `Defs.lean` | `IsExactLMO`, `IsInexactLMO`, `IsGradientLipschitz`, `IsGradientLipschitz.inexactMomentumStep_descent`, `IsStochasticGradientOracle`, `momentum_error_unroll` | Exact LMO (Section 2, eq. 2), Assumption 1 (Section 2), Assumption 2 (Section 3), Lemma 2 (Appendix B.3), Assumption 3 (Section 3.2) |
| `SpectralLMO.lean` | `matrixOpNorm`, `isDualNormPair_matrixOpNorm_nuclear`, `matrixNuclearNorm_le_sqrt_min_mul_frobenius`, `isExactLMO_matrixOpNorm_of_compactSVD`, `exists_isExactLMO_matrixOpNorm_rect`, `isExactLMO_matrixOpNorm_svd`, `isExactLMO_matrixOpNorm_polar`, `newtonSchulzStep`, `newtonSchulzIter`, `newtonSchulzStepRect`, `newtonSchulzIterRect`, `isInexactLMO_matrixOpNorm_newtonSchulzIter`, `isInexactLMO_matrixOpNorm_newtonSchulzIter_rect`, `inexactLMO_newtonSchulz_fin_two_witness`, `inexactLMO_newtonSchulz_rect_witness` | Spectral/nuclear steepest descent on rectangular and square matrices (Section 2, eq. 1), norm compatibility $\rho = \sqrt{\min(m,n)}$ (Section 3.2), Newton–Schulz error model $(1 - \ell^2)^{2^t}$ (Appendix A) |
| `Deterministic.lean` | `deterministic_min_grad_norm_le`, `deterministic_avg_grad_norm_const_le`, `optimalDeterministicStep`, `deterministic_avg_grad_norm_optimal_le`, `deterministic_const_iteration_complexity`, `adaptiveDeterministicStep`, `deterministic_adaptive_min_grad_norm_sq_le`, `deterministic_adaptive_min_grad_norm_bounded_le`, `deterministic_adaptive_iteration_complexity`, `exists_deterministic_quadratic_witness` | Theorem 1 (Section 3.1), Corollary 1 (Section 3.1), Corollary 2 (Section 3.1), Corollary 4 (Appendix B.1 constant-step complexity), Theorem 3 (Appendix B.2), Corollary 5 (Appendix B.2), Corollary 6 (Appendix B.2 adaptive-step complexity) |
| `StochasticConstant.lean` | `momentum_error_one_step_repaired_le`, `momentum_error_one_step_const_le`, `momentum_error_unrolled_const_le`, `stochastic_avg_grad_norm_const_le`, `stochastic_avg_grad_norm_const_appendix_le`, `stochastic_avg_grad_norm_optimal_appendix_le`, `stochastic_avg_grad_norm_optimal_main_le` | Algorithm 1 (Section 3.2), Lemma 1 (Section 3.2), Theorem 2 (Section 3.2), Corollary 3 (Section 3.2) |
| `StochasticTimeVarying.lean` | `momentum_error_time_varying_le`, `stochastic_general_convergence_bound` | Lemma 3 (Appendix B.4), Lemma 4 (Appendix B.4) |
| `PolynomialSchedule.lean` | `polyStepSchedule`, `polyMomentumSchedule`, `rpow_quarter_le_sum_inv_rpow_three_quarters`, `summable_inv_rpow_three_halves`, `sum_inv_rpow_three_halves_le_three`, `repaired_momentum_sum_poly_schedule_le` | Polynomial schedules $\gamma_k = \gamma / (k+1)^{3/4}$, $\alpha_k = \alpha / (k+1)^{1/2}$, $p$-series bounds, and repaired accumulated momentum-error bound (Appendix B.4) |
| `TimeVaryingRate.lean` | `stochastic_time_varying_min_grad_norm_le`, `stochastic_time_varying_asymptotic_le`, `exists_stochastic_matrix_muon_witness` | Theorem 4 (Section 3.2 / Appendix B.4) and joint stochastic $2 \times 2$ matrix Muon witness |
| `Extensions.lean` | `IsLocalL0L1SmoothStep`, `l0l1AdaptiveStep`, `l0l1Progress`, `l0l1_adaptive_iteration_complexity`, `IsLayerwiseSmoothStep`, `layerwise_general_convergence_bound`, `layerwiseAdaptiveStep`, `layerwise_adaptive_iteration_complexity`, `exists_heterogeneous_two_layer_witness` | Assumption 4 (Appendix C.1), Theorem 5 (Appendix C.1), Assumption 5 (Appendix C.2), Theorems 6 & 7 (Appendix C.2) |
| `Errata.lean` | `LiteralTimeVaryingMomentumBound`, `not_literalTimeVaryingMomentumBound`, `LiteralLine1108MomentumSumBound`, `not_literalLine1108MomentumSumBound` | Formal disproofs on canonical carriers for the two time-varying momentum display discrepancies documented in `## Formalization Notes` |

## Documented Formalization Notes & Empirical Experiments

- **Empirical experiments**: Section 4 (*Experiments*, nanoGPT on FineWeb and CNN on CIFAR-10) and
  Appendix D (*Additional Experiments and Details*) report empirical training curves and
  hyperparameter heatmaps and contain no mathematical theorems, propositions, lemmas, or
  corollaries.
- **Formalization notes**: Two minor notation/bookkeeping discrepancies in time-varying momentum displays
  (the literal time-varying reading of Lemma 1 and an omitted initial-error decay term in an
  intermediate display at line 1108 of the proof of Theorem 4; neither affects the constant-step
  bounds or the fixed-$\alpha$ asymptotic $\tilde{O}(K^{-1/4})$ rate as $K \to \infty$) are
  documented with formal counterexamples and adjusted formulations in `## Formalization Notes` and `Errata.lean`.

## Formalization Notes

The notes below record two minor statement/display discrepancies and explicit formalization
choices encountered when formalizing Egor Shulgin, Sultan AlRashed (Alrashed), Francesco Orabona,
and Peter Richtárik, *"Beyond the Ideal: Analyzing the Inexact Muon Update"* (`arXiv:2510.19933v1`,
`arxiv_submission.tex`) under standard Lean axioms.

Neither discrepancy affects the deterministic results (Theorems 1 and 3, Corollaries 1, 2, 4, 5,
and 6), the constant-parameter stochastic results (Lemma 1 for constant parameters, Theorem 2, and
Corollary 3), the $(L^0, L^1)$-smooth and layer-wise extensions (Theorems 5, 6, and 7), or the
fixed-$\alpha$ asymptotic $\tilde{O}(K^{-1/4})$ convergence rate in Theorem 4 as $K \to \infty$.

---

### 1. Drift-Term Step Index in Lemma 1 (Section 3.2)

- **Source location**: `arxiv_submission.tex`, Section 3.2, Lemma 1 (lines 266–273),
  cross-referenced to the proof in Appendix B.3 (lines 719–785).
- **Statement in `arXiv:2510.19933v1`**: Lemma 1 writes the one-step recursion for the expected
  dual momentum error $e^{k+1} = m^{k+1} - \nabla f(x^k)$ with time-indexed parameters
  $\alpha_k, \gamma_k, \delta_k$ as
  $$\mathbb{E}[\|m^{k+1} - \nabla f(x^k)\|_\star] \le (1 - \alpha_k)\mathbb{E}[\|m^k - \nabla f(x^{k-1})\|_\star] + \frac{\rho \sigma \sqrt{\alpha_k}}{\sqrt{2 - \alpha_k}} + L \gamma_k (1 + \delta_k).$$
- **Mathematical discrepancy under time-varying step sizes**: In the momentum recursion
  $m^{k+1} - \nabla f(x^k) = (1 - \alpha_k)(m^k - \nabla f(x^{k-1})) + \alpha_k \xi^k + (1 - \alpha_k)(\nabla f(x^{k-1}) - \nabla f(x^k))$,
  the gradient drift $\nabla f(x^{k-1}) - \nabla f(x^k)$ comes from the previous update
  $x^k - x^{k-1} = \gamma_{k-1} \hat{d}^{k-1}$ rather than step $k$, and carries the factor
  $(1 - \alpha_k)$. (In Appendix B.3, lines 726–785, Lemma 1 is proved for constant parameters
  $\alpha, \gamma, \delta$, where $\gamma_{k-1} = \gamma_k = \gamma$ and $\delta_{k-1} = \delta_k = \delta$;
  for time-varying sequences, Appendix B.4 proves the separate unrolled Lemma 3.) When
  $\gamma_{k-1} \gg \gamma_k$, the literal current-step drift term $L \gamma_k (1 + \delta_k)$ can
  be strictly smaller than the true drift.
- **Formal counterexample (`Papers/arxiv_2510_19933/Errata.lean`)**:
  `Papers.arxiv_2510_19933.not_literalTimeVaryingMomentumBound` refutes
  `Papers.arxiv_2510_19933.LiteralTimeVaryingMomentumBound` on `E = ℝ` with canonical dual norms
  `TauCeti.isDualNormPair_norm` ($\rho = 1$), $f(x) = \frac{1}{2} x^2$ ($L = 1 > 0$, $f^* = 0$),
  fair-coin Rademacher noise ($\sigma = 1 > 0$), $x^0 \equiv 2$, $\alpha_k = 1/2 \in (0, 1)$,
  $\delta_k = 1/4 \in (0, 1)$ ($\hat{d}^k = \frac{5}{4} d^k$), $\gamma_0 = 20$, and
  $\gamma_{k+1} = 1/100$: at $k = 1$, $\mathbb{E}|m^2 - f'(x^1)| = 25/2 = 12.5$, while the literal
  right-hand side is at most $121/80 = 1.5125$.
- **Formal repairs (`StochasticConstant.lean` & `StochasticTimeVarying.lean`)**:
  - `Papers.arxiv_2510_19933.momentum_error_one_step_repaired_le` proves the repaired time-varying
    one-step bound with previous-step drift `+ L * γ k * (1 + δ k)` for step `k + 1` (bounding the
    $(1 - \alpha_{k+1})$ factor by $1$ in the proof) and noise term
    $\rho \sigma \sqrt{\alpha_{k+1}} / \sqrt{2 - \alpha_{k+1}}$.
  - `Papers.arxiv_2510_19933.momentum_error_one_step_const_le` and
    `Papers.arxiv_2510_19933.momentum_error_unrolled_const_le` prove the exact constant-parameter
    one-step and unrolled bounds of Lemma 1 as stated.
  - `Papers.arxiv_2510_19933.momentum_error_time_varying_le` proves the unrolled time-varying
    bound of Lemma 3.

---

### 2. Omitted Initial-Error Term in Intermediate Momentum Sum (Theorem 4, line 1108)

- **Source location**: `arxiv_submission.tex`, Appendix B.4, proof of Theorem 4, intermediate
  display inequality at line 1108.
- **Statement in `arXiv:2510.19933v1`**: Summing Lemma 3 (Appendix B.4)
  under the polynomial schedules $\gamma_k = \gamma / (k + 1)^{3/4}$ and
  $\alpha_k = \alpha / (k + 1)^{1/2}$, line 1108 writes
  $$\sum_{k=0}^{K-1} \gamma_k \mathbb{E}[\|\nabla f(x^k) - m^{k+1}\|_\star] \le \mathcal{O}\bigl(\rho \sigma \gamma \sqrt{\alpha} \log(K + 1) + L(1 + \delta)\frac{\gamma^2}{\alpha}\log(K + 1)\bigr),$$
  retaining the stochastic-noise and gradient-drift sums from Lemma 3 while omitting the first term
  $\sum_{k=0}^{K-1} \gamma_k \bigl(\prod_{t=0}^k (1 - \alpha_t)\bigr) \rho \sigma$.
- **Mathematical discrepancy for non-asymptotic $(K, \alpha)$**: Using
  $\prod_{t=0}^k (1 - \alpha_t) \le \exp(-\alpha \sqrt{k + 1}) \le \frac{1}{\alpha \sqrt{k + 1}}$,
  the omitted initial-error sum is $O(\gamma \rho \sigma / \alpha)$ (uniformly bounded in $K$, so
  absorbed into $\tilde{O}(K^{-1/4})$ as $K \to \infty$ for fixed $\alpha \in (0, 1]$, as in the
  headline asymptotic rate of Theorem 4). However, as a non-asymptotic inequality with universal
  constants across all $K \ge 1$, $\alpha \in (0, 1)$, and problem parameters, omitting the
  $O(\gamma \rho \sigma / \alpha)$ term fails: at $K = 1$ with $x^0 = 0$ and $m^0 = g^0$, we have
  $m^1 = (1 - \alpha) g^0 + \alpha g^0 = g^0$ independently of $\alpha$, so the left-hand side is
  $\gamma \mathbb{E}[\|g^0\|_\star] = \gamma \sigma$ on $(\mathbb{R}, |\cdot|)$, whereas for small
  $\alpha$ and large $\sigma$ the right-hand side $(C_1 \sigma \gamma \sqrt{\alpha} + C_2 L (1 + \delta) \gamma^2 / \alpha) \log 2$
  is strictly smaller than $\gamma \sigma$.
- **Formal counterexample (`Papers/arxiv_2510_19933/Errata.lean`)**:
  `Papers.arxiv_2510_19933.not_literalLine1108MomentumSumBound` refutes
  `Papers.arxiv_2510_19933.LiteralLine1108MomentumSumBound` for arbitrary universal constants
  $C_1, C_2 \in \mathbb{R}$ on `E = ℝ` ($\rho = 1$) with $f(x) = \frac{1}{2} x^2$ ($L = 1 > 0$,
  $f^* = 0$), $\gamma = 1$, $\delta = 1/4 \in (0, 1)$ ($\hat{d}^k = \frac{5}{4} d^k$), $K = 1$,
  $\alpha = \min(1/2,\; 1 / (16 \max(C_1, 1)^2)) \in (0, 1)$, and fair-coin Rademacher noise of
  scale $\sigma = \max(1,\; 8 \max(|C_2|, 1) / \alpha) \ge 1$: the left-hand side equals $\sigma$
  while the literal right-hand side is at most $\sigma / 2 < \sigma$.
- **Formal repairs (`PolynomialSchedule.lean` & `TimeVaryingRate.lean`)**:
  - `Papers.arxiv_2510_19933.repaired_momentum_sum_poly_schedule_le` proves the non-asymptotic
    accumulated momentum-error bound for all $K \ge 1$ and $\alpha \in (0, 1]$ with explicit
    $5 \gamma \rho \sigma / \alpha$ initial-error term.
  - `Papers.arxiv_2510_19933.stochastic_time_varying_min_grad_norm_le` proves the resulting
    non-asymptotic Theorem 4 bound for all $K \ge 1$ and $\alpha \in (0, 1]$, and
    `Papers.arxiv_2510_19933.stochastic_time_varying_asymptotic_le` recovers the exact two-part
    $O(K^{-1/4}) + O((\log K) / K^{1/4})$ rate once $\log K \ge \alpha^{-3/2}$.

---

### 3. Explicit Initialization, Finite-Horizon Thresholds, and Matrix Geometry

- **Standard initialization $m^0 = g^0$**: Algorithm 1 (`arxiv_submission.tex:253`) lists $m^0$ as
  an input, while the proofs of Lemma 1 (`arxiv_submission.tex:740`) and Lemma 3
  (`arxiv_submission.tex:988`) use the standard initialization $m^0 = g^0$ to bound the initial
  momentum error by $\rho \sigma$. The stochastic momentum theorems make `hm0 : m 0 = gStoch 0`
  explicit.
- **Explicit finite-horizon thresholds for $\mathcal{O}(\cdot)$ rates**: Corollary 3
  (`stochastic_avg_grad_norm_optimal_appendix_le` and `stochastic_avg_grad_norm_optimal_main_le`,
  `arxiv_submission.tex:295–309`) and Theorem 4 (`stochastic_time_varying_asymptotic_le`,
  `arxiv_submission.tex:1077–1088`) formalize the paper's asymptotic $\mathcal{O}(\cdot)$ rates as
  explicit finite-$K$ inequalities by making the threshold conditions ($\alpha^* < 1$,
  $1/(\alpha^* K) \le \sqrt{\alpha^*}$, and $\alpha^{-3/2} \le \log K$) explicit.
- **Rectangular vs. square matrix geometry (`SpectralLMO.lean`)**: Spectral/nuclear trace duality
  (`isDualNormPair_matrixOpNorm_nuclear`), Frobenius norm compatibility
  $\rho = \sqrt{\min(m, n)}$ (`matrixNuclearNorm_le_sqrt_min_mul_frobenius`), compact-SVD exact LMO
  (`isExactLMO_matrixOpNorm_of_compactSVD`, `exists_isExactLMO_matrixOpNorm_rect`), and cubic
  Newton–Schulz inexact LMO bounds (`newtonSchulzStepRect`, `newtonSchulzIterRect`,
  `isInexactLMO_matrixOpNorm_newtonSchulzIter_rect`) hold for general rectangular matrices
  `Matrix m n ℝ`, while `isExactLMO_matrixOpNorm_polar` applies to square invertible matrices
  `Matrix.GeneralLinearGroup (Fin n) ℝ` via `Units.polarUnitary`.

## Source & Attribution

- **Title**: *Beyond the Ideal: Analyzing the Inexact Muon Update*
- **Author(s)**: Egor Shulgin, Sultan AlRashed (Alrashed), Francesco Orabona, Peter Richtárik
- **Copyright**: Copyright © 2025 Egor Shulgin, Sultan AlRashed, Francesco Orabona, Peter Richtárik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.19933 (`arXiv:2510.19933v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
