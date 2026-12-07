# Formalization of *Better LMO-based Momentum Methods with Second-Order Information*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below correspond to `arxiv2026.tex` (`arXiv:2512.13227v1`, preceding `\end{document}` at line 1723).

### 1. Theorem 3 (`thm:IGT_relaxed_smoothness`, `L1165` vs. proof `L1331`)

- **Note**: In `L1165`, the final term in the Theorem 3 bound is printed as
  $$2\left(M_0 + \frac{2M_1}{3} L_0 \exp(L_1 \hat\eta)\right)\frac{\hat\eta^2}{(K+1)^{2/7}},$$
  omitting a factor of $\hat\eta$ inside the second summand. In the proof at `L1324` and `L1331`
  (following Lemma 2 `L610`), the term appears with $\hat\eta$ included:
  $$2\left(M_0 + \frac{2M_1}{3} L_0 \hat\eta \exp(L_1 \hat\eta)\right)\frac{\hat\eta^2}{(K+1)^{2/7}}.$$
- **Counterexample (`Extrapolated.lean`, `extrapolated_literal_counterexample`)**: Taking
  $E = F = \mathbb{R}$ (`ContinuousLinearEquiv.refl ℝ ℝ`), $\mu_D = \delta_{()}$ ($\sigma_g = \sigma_H = 0$),
  $L_0 = 2$, $L_1 = \frac{1}{3 \cdot 10^8}$, $M_0 = \frac{1}{10^{16}}$, $M_1 = \frac{1}{9 \cdot 10^{16}}$
  (so $\hat\eta = 10^8$), $K = 100^7 - 1$ (so $\alpha = 10^{-8}$, $\eta = 10^{-2}$), and an
  explicit $C^3$ objective `ceObj` satisfying all standing assumptions, the iterates enter an exact
  2-cycle $\{-\eta/2, +\eta/2\}$ with
  $$\min_{0 \le k \le K} \mathbb{E}\bigl[\|\nabla f(x_k)\|_*\bigr] > 0.197,$$
  whereas the literal expression `L1165` evaluates to strictly less than $0.032 < 0.197$.
- **Formalization resolution**: `extrapolated_convergence` proves the corrected statement (`L1331`,
  with the factor $\hat\eta$ included) under standard Lean axioms, and
  `extrapolated_logisticWelsch_witness` instantiates it on the concrete `ℓ₂` and `ℓ_∞`
  Welsch-regularized logistic witness.
- **Proof notes (`L1193`, `L1307`)**: In Step 2 (`L1193`), the last summand writes
  $\alpha_k(\nabla f_{\xi_{k+1}}(x_{k+1}) - \nabla f(x_{k+1}))$ instead of the gradient at the
  extrapolated point $y_{k+1}$ from Eq. (4) (`L308`); `L1307` also omits the factor $2\eta$ in front
  of $\bar\rho \sqrt{\alpha}\sigma_g (K+1)$ (which reappears at `L1316`). Both points are handled
  directly in `Extrapolated.lean`.

### 2. Theorem 1 (`lemma:V1_relaxed_smoothness`, proof Step 5 `L902–904`)

- **Proof note**: At `L748–753`, Jensen's inequality for $\sqrt{\cdot}$ moves expectations inside
  the square root of the weighted gradient-dependent variance sum. In Step 5 (`L902–904`), the
  proof passes from
  $$\mathbb{E}\!\left[\sqrt{\sum_{t=0}^k (1-\alpha)^{2(k-t+1)} c\eta^2 \|\nabla f(x_t)\|_*^2}\right]$$
  to a linear sum $\bar\rho\hat{c}\eta \sum_{t=0}^k (1-\alpha)^{k-t+1} \mathbb{E}[\|\nabla f(x_t)\|_*]$
  after having written deterministic norms on `L899–904` ($\sqrt{\mathbb{E}[X^2]} \le \mathbb{E}[X]$
  for random $\|\nabla f(x_t)\|_*$).
- **Counterexample (`Variant1.lean`, `step5_reversed_jensen_counterexample`)**: On `fairBoolMeasure`,
  the nonnegative random variable $X(b) = 2 \cdot \mathbf{1}_{b = \mathrm{true}}$ has
  $\mathbb{E}[X] = 1 < \sqrt{2} = \sqrt{\mathbb{E}[X^2]}$, and for any unequal nonnegative weights
  $w_0 \neq w_1$, $w_0 \mathbb{E}[X] + w_1 \mathbb{E}[X] < \sqrt{w_0^2 \mathbb{E}[X^2] + w_1^2 \mathbb{E}[X^2]}$.
- **Formalization resolution**: The literal Theorem 1 statement (`L381–393`) holds as written.
  `variant1_convergence` proves the exact literal bound under standard Lean axioms by replacing Step 5
  with an inductive conditional variance peel-back lemma (`expected_norm_peelback_mds_le` in
  `Core.lean`) using concavity of $\sqrt{\cdot}$ under $\mathbb{E}[\cdot \mid \mathcal{F}_k]$.
- **Minor notation notes**: `L732–733` print $\xi_k$ instead of $\xi_{k+1}$, `L756–772` shift
  time indices by one in $V_k, V_t, W_k$, `L761` omits the square on $\circledTwo$, and `L834`
  prints $b_k$ instead of $b_{k+1}$.

### 3. MVR / MARS Update Discrepancy (`L325` vs. `L1408`) and Lemma 3 (`L1361`)

- **Update formulation discrepancy**: Main-text Eq. (6) (`eq:MARS`, `L325`) and the STORM
  equation (`L318`) write the trailing stochastic gradient at the current iterate $x_k$:
  $$m_{k+1} = (1 - \alpha_k)\!\left(m_k + \frac{\beta_k}{1 - \alpha_k}\bigl[\nabla f_{\xi_{k+1}}(x_{k+1}) - \nabla f_{\xi_{k+1}}(x_k)\bigr]\right) + \alpha_k \nabla f_{\xi_{k+1}}(x_k),$$
  whereas Appendix F (`L1408`) uses $\alpha_k \nabla f_{\xi_{k+1}}(x_{k+1})$ at $x_{k+1}$.
- **Formalization resolution (`MVR.lean`)**: Both variants are formalized (`mvrLiteralState` for
  `L325` and `mvrUpdateState` for `L1408`), and Theorem 4 (`thm:MVR_relaxed_smoothness`,
  `L1381–1384`) is proved verbatim for **both** (`mvr_literal_convergence` and
  `mvr_update_convergence`), together with concrete witnesses for both.
- **Lemma 3 (`lemma:Relaxed_Mean_Squared_Lipschitz_Grad`, `L1361`) and proof notes**:
  - `L1361` prints $\mathbb{E}_\xi[\|\nabla f(x) - \nabla f(y)\|_*^2]$ on the LHS (missing the
    sample subscript $\xi$ on $f$); `PaperLib.Optimization.FirstOrder.MeanSquaredSmoothness`
    formalizes the intended stochastic-gradient bound (`IsMeanSquaredRelaxedGradLipschitz.integral_norm_sq_le_exp`).
  - `L1453` prints $\nabla f_{\xi_{t+1}}(x_t) - \nabla f_{\xi_{t+1}}(x_t)$ instead of
    $\nabla f_{\xi_{t+1}}(x_t) - \nabla f(x_t)$; `L1517` (and `L1524–1525`) omit $\mathbb{E}[\cdot]$
    around $\|\nabla f(x_{t+1})\|_*$ while writing $(1-\alpha)^{k-t+1}$ and $x_{t+1}$ in place of
    $(1-\alpha)^{k-t}$ and $x_t$ (from summing `L1508` over $k$); and `L1532` omits the factor
    $\eta$ in $+ 2 \bar\rho \sqrt{\alpha}\sigma_g(K+1)$ (present on `L1518` and `L1540`).

### 4. Theorem 2 Proof Constant Typo (`L1137`)

- **Proof note**: Line `L1137` prints $\hat\eta = \min\bigl\{\frac{1}{5L_1}, \frac{1}{3\sqrt{M_1}}\bigr\}$
  instead of $\hat\eta = \frac{1}{3}\min\bigl\{\frac{1}{L_1}, \frac{1}{\sqrt{M_1}}\bigr\}$ stated in
  Theorem 2 (`L402`) and used on `L1122`. `variant2_convergence` (`Variant2.lean`) verifies that
  the stated Theorem 2 bound (`L402–407`) holds verbatim with $\frac{1}{3}\min\{L_1^{-1}, M_1^{-1/2}\}$
  (using $\exp(1/3) < 1.4$).

## Source & Attribution

- **Title**: *Better LMO-based Momentum Methods with Second-Order Information*
- **Author(s)**: Sarit Khirirat, Abdurakhmon Sadiev, Yury Demidovich, Peter Richtárik
- **Copyright**: Copyright © 2025 Sarit Khirirat, Abdurakhmon Sadiev, Yury Demidovich, Peter Richtárik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.13227 (`arXiv:2512.13227v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Assumptions

This formalization covers all definitions, smoothness and variance assumptions, intermediate
analytic bounds (Lemmas 1–3 and the Step-1 LMO descent inequality), and all four main convergence
theorems of `arXiv:2512.13227v1` in arbitrary normed spaces paired with a real Hilbert space `E` via
a continuous linear equivalence `e : E ≃L[ℝ] F` and dual norm `NonsmoothOptimization.dualOfInner e`:

- **Theorem 3 repair & MVR dual coverage**: As detailed in `## Formalization Notes`,
  `extrapolated_convergence` proves the corrected statement (including the factor $\hat\eta$ inside
  $M_0 + \frac{2}{3} M_1 L_0 \hat\eta \exp(L_1 \hat\eta)$ matching the paper's proof) while
  `extrapolated_literal_counterexample` gives an explicit $C^3$ 2-cycle counterexample to the
  unmodified literal expression; `variant1_convergence` proves the literal Theorem 1 statement via
  conditional variance peel-back while `step5_reversed_jensen_counterexample` documents the proof's
  Step 5 reversed-Jensen step; and `MVR.lean` proves Theorem 4 for **both** the main-text Eq. (6)
  update (`mvrLiteralState`) and the Appendix F update (`mvrUpdateState`).
- **Hypothesis generalizations and positivity guards**:
  - All four convergence theorems (`variant1_convergence`, `variant2_convergence`,
    `extrapolated_convergence`, `mvr_update_convergence`, `mvr_literal_convergence`) take a
    deterministic initial iterate `x₀ : E` and an `ℱ 0`-measurable, integrable random initial
    momentum `m₀ : Ω → E` (`Measurable[ℱ 0] m₀`,
    `Integrable (fun ω ↦ ‖dualOfInner e (m₀ ω - gradient f x₀)‖) P`), matching the initial
    error term $\mathbb{E}[\|e_0\|_*] = \int_\Omega \|m_0(\omega) - \nabla f(x_0)\|_* \, dP$ in
    Theorems 1–4 (the concrete witnesses specialize to constant `fun _ ↦ m₀`).
  - None of the four convergence proofs use the scalar population expectation identity
    $f(x) = \mathbb{E}[f_\xi(x)]$ directly (only gradient and Hessian unbiasedness
    `IsUnbiasedBoundedVarGrad.unbiased` / `IsUnbiasedBoundedVarHessian.unbiased` enter), so the
    main convergence theorems omit that redundant hypothesis while `exists_logisticWelsch_witness`
    verifies `(∀ x, f x = ∫ b, f_ξ b x ∂μD)` explicitly on the concrete witness.
  - `extrapolated_convergence`, `mvr_update_convergence`, and `mvr_literal_convergence` omit the
    unused stochastic Hessian assumption (`IsUnbiasedBoundedVarHessian`), since neither
    extrapolated momentum nor MVR evaluates stochastic Hessians.
  - Strict positivity hypotheses (`0 < L₁`, `0 < M₁`, `0 < ℒ₁`) are included wherever step-size
    parameters invert those constants (`1 / L₁`, `1 / √M₁`, `1 / (11 ℒ₁)`).
- **Empirical experiments vs. analytical witnesses**: Section 5 and Appendix G report PyTorch MLP and
  LSTM training experiments that lie outside pure theorem proving; the nonconvex Welsch-regularized
  binary logistic regression structure from Appendix G is instantiated analytically on
  `EuclideanSpace ℝ (Fin 2)` over `fairBoolMeasure` in `exists_logisticWelsch_witness` and checked
  simultaneously in both the `ℓ₂` and `ℓ_∞` norms for every algorithm (`variant1_logisticWelsch_witness`,
  `variant2_logisticWelsch_witness`, `extrapolated_logisticWelsch_witness`,
  `mvr_update_logisticWelsch_witness`, `mvr_literal_logisticWelsch_witness`).

## Repository Layout

### Upstream Reusable Modules (`PaperLib/`)

- `PaperLib/Optimization/FirstOrder/NormedRelaxedSmoothness.lean`: dual-norm continuous linear
  operators (`dualOfInnerCLM`, `dualOpCLM`), norm-ball LMO characterizations
  (`lmo_closedBall_preimage_inner_eq`, `exists_isLinearMinOracle_closedBall_preimage`), symmetric
  `(L₀, L₁)` gradient smoothness (`IsRelaxedGradLipschitz`), Lemma 1 (`norm_dualOfInner_gradient_sub_le_exp`,
  `bregmanDivergence_le_exp`, `dualOpNorm_hessian_le`), symmetric `(M₀, M₁)` Hessian smoothness
  (`IsRelaxedHessianLipschitz`), and Lemma 2 (`norm_dualOfInner_secondOrderTaylorErr_le`).
- `PaperLib/Optimization/FirstOrder/MeanSquaredSmoothness.lean`: mean-squared symmetric
  `(ℒ₀, ℒ₁)` gradient smoothness (`IsMeanSquaredRelaxedGradLipschitz`) and Lemma 3
  (`integral_norm_sq_le_exp`).
- `PaperLib/Probability/StochasticApproximation/MartingaleDifference.lean`: `IsMartingaleDifference`
  and `weightedNoiseSum` orthogonality in $L^2$.

### Paper Formalization (`Papers/arxiv_2512_13227/`)

- [`Core.lean`](Papers/arxiv_2512_13227/Core.lean): Assumptions 1–2, norm comparison Eq. (2), adapted i.i.d. sampling &
  Carathéodory `L²` freezing, Step-1 LMO descent (`lmo_one_step_descent`, `lmo_sum_descent_le`,
  `lmo_expected_sum_descent_le`), martingale `L²` & conditional peel-back bounds
  (`expected_norm_weighted_mds_le`, `expected_norm_peelback_mds_le`), and
  `exists_logisticWelsch_witness`.
- [`Variant1.lean`](Papers/arxiv_2512_13227/Variant1.lean): uniform `[0, 1]` midpoint measure, Algorithm 1 Variant 1,
  FTC for differentiable gradients (`integral_hessianOperator_segment_eq_sub`), literal Theorem 1
  (`variant1_convergence`), `step5_reversed_jensen_counterexample`, and
  `variant1_logisticWelsch_witness`.
- [`Variant2.lean`](Papers/arxiv_2512_13227/Variant2.lean): Algorithm 1 Variant 2, literal Theorem 2
  (`variant2_convergence`), and `variant2_logisticWelsch_witness`.
- [`Extrapolated.lean`](Papers/arxiv_2512_13227/Extrapolated.lean): extrapolated momentum Eq. (4), amended Theorem 3
  (`extrapolated_convergence`), `C³` 2-cycle counterexample (`extrapolated_literal_counterexample`),
  and `extrapolated_logisticWelsch_witness`.
- [`MVR.lean`](Papers/arxiv_2512_13227/MVR.lean): MVR/STORM/MARS updates (`mvrBetaState`, `mvrUpdateState`,
  `mvrLiteralState`), Theorem 4 for both updates (`mvr_update_convergence`,
  `mvr_literal_convergence`), and `mvr_update_logisticWelsch_witness` /
  `mvr_literal_logisticWelsch_witness`.
- `## Formalization Notes`: detailed statement discrepancies, proof notes, and counterexamples.

## Theorem Correspondence (`arXiv:2512.13227v1`)

| Paper item (`arxiv2026.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Eq. (1) (`eqn:problem`) | `logisticWelschObj`, `exists_logisticWelsch_witness` | `Core.lean` |
| Assumption 1 (`assum:Hessian_boundedvariance_v2`) | `IsUnbiasedBoundedVarGrad`, `IsUnbiasedBoundedVarHessian` | `Core.lean` |
| Assumption 2 (`assum:lower_bound`) | `IsBoundedBelowBy` | `Core.lean` |
| Assumption 3 (`assum:Relaxed_Lipschitz_Grad`) | `Optimization.IsRelaxedGradLipschitz` | `NormedRelaxedSmoothness.lean` |
| Assumption 4 (`assum:Relaxed_Lipschitz_Hessian`) | `Optimization.IsRelaxedHessianLipschitz` | `NormedRelaxedSmoothness.lean` |
| Eq. (2) (`eqn:norm_diff`) | `IsNormComparison` | `Core.lean` |
| Eq. (3) (`eqn:LMO_momentum`) | `IsLmoStep`, `IsMeasurableLmo` | `Core.lean` |
| Eq. (4) (`eqn:extrapolated_m`) | `extrapolatedPoint`, `extrapolatedState` | `Extrapolated.lean` |
| Eq. (6) (`eq:MARS`) & Appendix F (`L1408`) | `mvrBetaState`, `mvrLiteralState`, `mvrUpdateState` | `MVR.lean` |
| Eq. (7) & Algorithm 1 (`alg:2_order_momentum`) | `variant1BetaState`, `variant1State`, `variant2BetaState`, `variant2State` | `Variant1.lean`, `Variant2.lean` |
| Lemma 1 (`lemma:Relaxed_Lipschitz_Grad`) | `IsRelaxedGradLipschitz.norm_dualOfInner_gradient_sub_le_exp`, `.bregmanDivergence_le_exp`, `.dualOpNorm_hessian_le` | `NormedRelaxedSmoothness.lean` |
| Lemma 2 (`lemma:Relaxed_Grad_and_Hessian`) | `Optimization.norm_dualOfInner_secondOrderTaylorErr_le` | `NormedRelaxedSmoothness.lean` |
| Eq. (8) (`eq:descent_inequality`) | `lmo_sum_descent_le`, `lmo_expected_sum_descent_le` | `Core.lean` |
| Theorem 1 (`lemma:V1_relaxed_smoothness`) | `variant1_convergence`, `variant1_logisticWelsch_witness` | `Variant1.lean` |
| Theorem 2 (`thm:V2_relaxed_smoothness`) | `variant2_convergence`, `variant2_logisticWelsch_witness` | `Variant2.lean` |
| Theorem 3 (`thm:IGT_relaxed_smoothness`, repaired) | `extrapolated_convergence`, `extrapolated_literal_counterexample`, `extrapolated_logisticWelsch_witness` | `Extrapolated.lean` |
| Assumption 5 (`assum:Relaxed_Mean_Squared_Lipschitz_Grad`) | `Optimization.IsMeanSquaredRelaxedGradLipschitz` | `MeanSquaredSmoothness.lean` |
| Lemma 3 (`lemma:Relaxed_Mean_Squared_Lipschitz_Grad`) | `IsMeanSquaredRelaxedGradLipschitz.integral_norm_sq_le_exp` | `MeanSquaredSmoothness.lean` |
| Theorem 4 (`thm:MVR_relaxed_smoothness`) | `mvr_update_convergence`, `mvr_literal_convergence`, `mvr_update_logisticWelsch_witness`, `mvr_literal_logisticWelsch_witness` | `MVR.lean` |
