# Lean 4 Formalization of `arXiv:2512.14015v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Frozen Gaussian sampling algorithms for simulating Markovian open quantum systems in the semiclassical regime*
- **Author(s)**: Limin Xu, Zhen Huang, Zhennan Zhou
- **Copyright**: Copyright © 2025 Limin Xu, Zhen Huang, Zhennan Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.14015 (`arXiv:2512.14015v1`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory formalizes the mathematical theory of Xu, Huang, and Zhou (`arXiv:2512.14015v1`) in
Lean 4 inside `namespace Papers.arxiv_2512_14015`. All theorems and counterexamples are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three repairable source discrepancies in `FGS_lindblad.tex` (`arXiv:2512.14015v1`) were identified
during formalization and are documented with formal counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes):
1. A sign error in the momentum drift term of `eq:dissipative_operator` (`FGS_lindblad.tex:159`,
   repeated at `:234`, `:1201`), contradicting Appendix A (`:1189-1190`) and Appendix B (`:1216`).
2. Printing the $n \times n$ symbol $\mathcal{M}$ instead of the $2n \times 2n$ block matrix
   $\widetilde{\mathcal{M}} = \mathrm{diag}(-\mathcal{M}, \mathcal{M})$ in
   `eq:Sigma_dynamics_open` (Theorem 3.1, `FGS_lindblad.tex:283, 293, 302-303`).
3. Missing local Lipschitzness of $V''$ in Theorem 4.1(i)–(ii) (`FGS_lindblad.tex:460-478`), where
   the trajectory-dependent evolved covariance $\bm{\Sigma}(z, t)$ prevents the
   $O(\sqrt{(1 - \varepsilon)/M})$ RMSE bound from holding uniformly in $\varepsilon \in (0, 1)$
   under $\sup |V''| \le C_V$ alone for nonlinear Lipschitz and quadratic observables. Linear and
   affine observables and Corollary 4.1 hold verbatim under $\sup |V''| \le C_V$ alone, while adding
   `LocallyLipschitz V''` sharply repairs both Theorem 4.1(i) and Theorem 4.1(ii).

Section 5 (`sec:experiments`, `FGS_lindblad.tex:597-1095`) consists of numerical RK4/TSSP benchmark
simulations and plots, and Section 6 (`sec:conclusions`) is prose commentary; the Example 1
harmonic-potential parameters from Section 5.1 are used to construct non-vacuity witnesses for
Theorem 3.1 and Theorem 4.1.

---

## Module Map

- **`Papers/arxiv_2512_14015.lean`**: Umbrella module importing all six paper modules below.
- **`Papers/arxiv_2512_14015/Defs.lean`**: Dissipative coefficients (`eq:dissipative_coeffs`),
  Cauchy–Schwarz bounds, $2n \times 2n$ phase-space block matrices
  (`eq:Gamma_matrices`–`eq:C_matrix_def`), positive semidefiniteness of $\bm{B} - \Gamma_1$,
  Gaussian wavepackets, initial and sampling Gaussian distributions, single-packet observables, and
  Monte Carlo RMSE (`eq:rmse_error_definition`).
- **`Papers/arxiv_2512_14015/WavepacketDynamics.lean`**: Proposition 2.1
  (`prop:positive_definiteness_of_X`, backed by the reusable theory in
  `PaperLib.Optimization.Control.DifferentialLyapunov`), open-system covariance, Riccati, and
  amplitude ODEs (`eq:Sigma_dynamics_open`, `eq:G_dynamics_open`, `eq:A_dynamics_open`),
  Theorem 3.1 (`thm:G_positive_definite`), density preservation of the evolved wavepacket,
  Appendix B $O(\varepsilon^{-1})$ and $O(1)$ identities, and Example 1 non-vacuity witness.
- **`Papers/arxiv_2512_14015/SamplingDecomposition.lean`**: Exact Gaussian convolution
  decomposition of the initial Wigner density (`eq: Gaussian initial value`,
  `eq:epsilon_scaled_kernel`, `eq:initial_Gaussian_distribution`), Fubini expectation identity
  (`eq:fgs_integral_expectation`), exact Monte Carlo RMSE formula and minimum second-moment
  variance bound, Gaussian second and fourth moment estimates, and single-packet observable
  formulas (affine, quadratic with trace shift, and Lipschitz coupling via matrix square-root
  perturbation).
- **`Papers/arxiv_2512_14015/TrajectorySensitivity.lean`**: 1D open-system center vector field and
  global flow (`eq:q_dynamics_open`, `eq:p_dynamics_open`), global initial-condition sensitivity,
  variational linear ODE Grönwall estimate, and trajectory-dependent 1D covariance flow
  $\bm{\Sigma}(z, t)$ (positive definiteness, uniform upper envelope, uniform lower coercivity,
  drift-perturbation comparison, continuity, and Lipschitz sensitivity under `LocallyLipschitz V''`).
- **`Papers/arxiv_2512_14015/ErrorAnalysis.lean`**: Algorithm 1 (`alg:sampling`) single-packet and
  $M$-sample reconstruction, Theorem 4.1 (`thm:error_estimate`) for affine/linear observables
  (verbatim), center-evaluated Lipschitz observables (verbatim), and full single-packet Lipschitz
  and quadratic observables (repaired with `LocallyLipschitz V''`), Corollary 4.1
  (`cor:wigner_error`) for the closed-system Wigner equation, and Example 1 non-vacuity witness.
- **`Papers/arxiv_2512_14015/ErrataCounterexamples.lean`**: Formal counterexamples on canonical
  carriers for all three verified source discrepancies documented in [Formalization Notes](#formalization-notes).

### Reusable Library Dependency

- **`PaperLib/Optimization/Control/DifferentialLyapunov.lean`**: Paper-independent theory of
  continuous-time differential Lyapunov equations on `Matrix ι ι ℝ` via Dyson series propagators
  (variation-of-constants solution, global ODE satisfaction, uniqueness, symmetry and positive
  definiteness preservation, and dual inverse-Riccati dynamics).

---

## Correspondence with Paper Statements

| Paper Statement (`FGS_lindblad.tex`) | Lean Declaration(s) in `Papers.arxiv_2512_14015` | Status |
| --- | --- | --- |
| Dissipative coefficients & $\bm{B} - \Gamma_1 \succeq 0$ (`eq:dissipative_coeffs`, `eq:Gamma_matrices`) | `dissipativeAlpha`, `dissipativeBeta`, `dissipativeGamma`, `posSemidef_diffusionDiffMatrix_of_jumpOperators` | Exact |
| Proposition 2.1 (`prop:positive_definiteness_of_X`, L212–219) | `diffLyapunov_exists_isSymm`, `diffLyapunov_exists_posDef` (and `Matrix.diffLyapunovSol` API in `PaperLib.Optimization.Control.DifferentialLyapunov`) | Exact |
| Open-system wavepacket ODEs & Appendix B (`eq:G_dynamics_open`–`eq:p_dynamics_open`, L267–271, L1207–1279) | `hasDerivAt_invCovEvolution`, `hasDerivAt_amplitudeEvolution`, `hasDerivAt_centerFlow1D_q`, `hasDerivAt_centerFlow1D_p`, `appendixB_leading_order_identity`, `appendixB_trace_identity` | Exact (using Appendix A/B drift sign; see [Formalization Notes](#formalization-notes) §1) |
| Theorem 3.1 (`thm:G_positive_definite`, `eq:Sigma_dynamics_open`, L279–309) | `riccati_unique_and_posDef`, `hasDerivAt_covEvolution`, `wavepacketDynamics_example1_nonvacuous` | Repaired ($\widetilde{\mathcal{M}}$ for $\mathcal{M}$; see [Formalization Notes](#formalization-notes) §2) |
| Initial Gaussian decomposition & Fubini swap (`eq: Gaussian initial value`–`eq:fgs_integral_expectation`, L323–450) | `initialWignerPDF_eq_integral_convolution`, `initialWignerPDF_eq_expectation`, `fgs_observable_expectation_eq` | Exact |
| Algorithm 1 (`alg:sampling`, L404–425) | `fgsSinglePacket1D`, `fgsReconstruct1D`, `fgsSinglePacket1D_eq_pdf`, `integral_mul_fgsReconstruct1D_eq_sampleMeanEstimator` | Exact |
| Monte Carlo RMSE identity (`eq:rmse_error_definition`, L453–456) | `monteCarloRMSE_eq_sqrt_variance_div`, `variance_le_integral_sq_sub`, `monteCarloRMSE_le_of_sq_sub_bound` | Exact |
| Theorem 4.1 Case 1 — linear/affine observables (`thm:error_estimate`, L482–540) | `error_estimate_affine`, `error_estimate_position`, `error_estimate_momentum` | Exact |
| Theorem 4.1(i) — Lipschitz observables (`thm:error_estimate`, L460–478, L541–543) | `error_estimate_lipschitz`, `error_estimate_center_lipschitz` | Repaired (`LocallyLipschitz V''`; counterexample in `erratum_thm41_lipschitz_counterexample`, see [Formalization Notes](#formalization-notes) §3) |
| Theorem 4.1(ii) — quadratic observables (`thm:error_estimate`, L460–478, L544–586) | `error_estimate_quadratic`, `errorAnalysis_example1_nonvacuous` | Repaired (`LocallyLipschitz V''`; counterexample in `erratum_thm41_quadratic_counterexample`, see [Formalization Notes](#formalization-notes) §3) |
| Corollary 4.1 — closed-system Wigner equation (`cor:wigner_error`, L589–592) | `error_estimate_wigner_closed_affine`, `error_estimate_wigner_closed_lipschitz`, `error_estimate_wigner_closed_quadratic` | Exact for linear/affine; repaired with `LocallyLipschitz V''` for Lipschitz/quadratic |

## Formalization Notes

This document records verified mathematical discrepancies found in the compiled LaTeX source
`FGS_lindblad.tex` (`arXiv:2512.14015v1`, Limin Xu, Zhen Huang, and
Zhennan Zhou, *Frozen Gaussian sampling algorithms for simulating Markovian open quantum systems in
the semiclassical regime*), together with the formal counterexamples and sharp repairs proved under
standard Lean axioms in `Papers/arxiv_2512_14015/`.

---

### 1. Sign Discrepancy in the Dissipative Drift Operator (`eq:dissipative_operator`)

- **Location**: `FGS_lindblad.tex:159`, repeated in
  `FGS_lindblad.tex:234` and `FGS_lindblad.tex:1201` (Appendix A
  summary), in `arXiv:2512.14015v1`.
- **Printed statement**:
  $$-\sum_{k=1}^n \left[ (\operatorname{Im}(\gamma_k) + \mu_k)\partial_{x_k}(x_k W) + (-\operatorname{Im}(\gamma_k) + \mu_k)\partial_{\xi_k}(\xi_k W) \right].$$
- **Discrepancy**: In Appendix A Terms (5) and (6) (`FGS_lindblad.tex:1189-1190`), the first- and
  zeroth-order terms evaluate to
  $$-\sum_{k=1}^n \operatorname{Im}(\gamma_k)(2 W + x_k\partial_{x_k} W + \xi_k\partial_{\xi_k} W) + \sum_{k=1}^n \mu_k(-x_k\partial_{x_k} W + \xi_k\partial_{\xi_k} W),$$
  which equals
  $$-\sum_{k=1}^n \left[ (\operatorname{Im}(\gamma_k) + \mu_k)\partial_{x_k}(x_k W) + (\operatorname{Im}(\gamma_k) - \mu_k)\partial_{\xi_k}(\xi_k W) \right]$$
  and agrees identically with the matrix form
  $\bm{y}^\top (\Gamma_2 + \widetilde{\mathcal{M}})\nabla_{\bm{y}} W + \operatorname{Tr}(\Gamma_2) W$
  used throughout Appendix B (`FGS_lindblad.tex:1216`) to derive the wavepacket ODEs
  `eq:G_dynamics_open`–`eq:p_dynamics_open`. The printed momentum coefficient
  $(-\operatorname{Im}(\gamma_k) + \mu_k)$ inside the leading minus sign has the opposite sign.
- **Formal counterexample and repair**:
  - `Papers.arxiv_2512_14015.erratum_dissipative_operator_sign_counterexample` evaluates both
    expressions with genuine calculus derivatives on the Gaussian Wigner function
    $W(x, \xi) = \exp(-(x^2 + \xi^2)/2)$ at $(x, \xi) = (0, 0)$ with the Example 1 parameters
    $\gamma = \mathrm{i}$, $\mu = -1$, obtaining $+2$ for the printed formula versus $-2$ for the
    Appendix A/B expression.
  - `Papers.arxiv_2512_14015.corrected_dissipative_drift_eq_appendixA_appendixB` proves that the
    repaired coefficient $(\operatorname{Im}(\gamma_k) - \mu_k)$ matches Appendix A Terms (5)+(6)
    and Appendix B identically for all differentiable functions $W$.

---

### 2. Matrix Block-Sign Mismatch in `eq:Sigma_dynamics_open` (Theorem 3.1)

- **Location**: `FGS_lindblad.tex:283` and its proof at `FGS_lindblad.tex:293, 302-303`, in
  `arXiv:2512.14015v1`.
- **Printed statement**:
  $$\frac{\mathrm{d}\bm{\Sigma}}{\mathrm{d}t} = -\bm{\Sigma}(\Gamma_2 + \mathcal{M} - \bm{C}^\top) - (\Gamma_2 + \mathcal{M} - \bm{C})\bm{\Sigma} - (\Gamma_1 - \bm{B}).$$
- **Discrepancy**: Here $\mathcal{M} = \mathrm{diag}(\mu_k)$ is the $n \times n$ matrix defined at
  `FGS_lindblad.tex:240`, whereas $\Gamma_2$, $\bm{C}$, and $\bm{\Sigma}$ are $2n \times 2n$ block
  matrices and `eq:G_dynamics_open` (`FGS_lindblad.tex:267`) uses the $2n \times 2n$ block matrix
  $\widetilde{\mathcal{M}} = \mathrm{diag}(-\mathcal{M}, \mathcal{M})$ (`FGS_lindblad.tex:254-257`).
  Even when $\mathcal{M}$ is interpreted as the $2n \times 2n$ block-diagonal matrix
  $\mathrm{diag}(\mathcal{M}, \mathcal{M})$, the resulting differential Lyapunov equation disagrees
  with $\mathrm{d}(\bm{G}^{-1})/\mathrm{d}t$ for solutions of `eq:G_dynamics_open` whenever
  $\mu \neq 0$.
- **Formal counterexample and repair**:
  - `Papers.arxiv_2512_14015.erratum_sigma_dynamics_lamb_shift_counterexample` shows on the
    Example 1 parameters ($n = 1$, $\alpha = 0.4$, $\beta = 0.1$, $\gamma = \mathrm{i}$, $\mu = -1$,
    $H = 1$, $\bm{\Sigma}_0 = \mathrm{diag}(5, 5)$) at $t = 0$ that replacing
    $\widetilde{\mathcal{M}}$ by $\mathrm{diag}(\mathcal{M}, \mathcal{M})$ produces a discrepancy of
    $20$ in the $(x, x)$-entry of $\mathrm{d}\bm{\Sigma}/\mathrm{d}t$.
  - `Papers.arxiv_2512_14015.hasDerivAt_covEvolution` and
    `Papers.arxiv_2512_14015.riccati_unique_and_posDef` prove Theorem 3.1 in full with the
    repaired matrix $\widetilde{\mathcal{M}} = \mathrm{diag}(-\mathcal{M}, \mathcal{M})$.

---

### 3. Missing Local Lipschitzness of $V''$ in Theorem 4.1(i)–(ii) (`thm:error_estimate`)

- **Location**: `FGS_lindblad.tex:460-478` and its proof at
  `FGS_lindblad.tex:541-586`, in `arXiv:2512.14015v1`.
- **Printed statement**: Assuming only the subquadratic bound $\sup_{q \in \mathbb{R}} |V''(q)| \le C_V < \infty$, the Monte Carlo RMSE $\mathcal{E}_a(\varepsilon, M, t)$ of the FGS observable
  estimator for (i) globally Lipschitz observables $a(x, \xi)$ and (ii) quadratic observables
  $a(x, \xi)$ satisfies $\mathcal{E}_a(\varepsilon, M, t) \le C(t)\sqrt{(1 - \varepsilon)/M}$ with
  $C(t)$ independent of $\varepsilon$ and $M$.
- **Discrepancy**: By `eq:fgs_integral_expectation` (`FGS_lindblad.tex:444-450`), the single-packet
  observable $a(z, t) = \iint a(x, \xi) W_{\mathrm{FGS}}(x, \xi; z, t)\,\mathrm{d}x\,\mathrm{d}\xi$
  depends on both the evolved center $z(t)$ and the trajectory-dependent evolved covariance
  $\bm{\Sigma}(z, t)$ (for example, for $a(x, \xi) = \xi^2$ one has
  $a(z, t) = p(z, t)^2 + \varepsilon\,\Sigma_{22}(z, t)$, rather than $p(z, t)^2$ alone as assumed
  in the proof at `FGS_lindblad.tex:545-583`). Under $\sup |V''| \le C_V$ alone without local
  Lipschitzness of $V''$, the map $z \mapsto \bm{\Sigma}(z, t)$ need not be Lipschitz near $z_0$:
  for the $C^2$ subquadratic potential $V$ with $V''(q) = \min(\sqrt{|q|}, 1)$ (satisfying
  $|V''(q)| \le 1$ globally), initial data $z_0 = (0, 0)$, $\bm{\Sigma}_0 = I_2$, closed-system
  parameters $\alpha = \beta = \mu = 0$, $\gamma = 0$, $t = 1/2$, and $M = 1$, the covariance
  variation scales like $(1 - \varepsilon)^{1/4}$ as $\varepsilon \to 1^-$, so
  $\mathcal{E}_a(\varepsilon, 1, 1/2) / \sqrt{1 - \varepsilon} \to \infty$ for both the
  $1$-Lipschitz observable $a(x, \xi) = |\xi|$ and the quadratic kinetic-energy observable
  $a(x, \xi) = \xi^2$.
- **Formal counterexamples and sharp repairs**:
  - `Papers.arxiv_2512_14015.erratum_thm41_lipschitz_counterexample` and
    `Papers.arxiv_2512_14015.erratum_thm41_quadratic_counterexample` formally disprove the
    unrepaired literal statements of Theorem 4.1(i) (for $a(x, \xi) = |\xi|$) and Theorem 4.1(ii)
    (for $a(x, \xi) = \xi^2$) on the $C^2$ potential `counterexampleV` with
    `counterexampleV'' q = min (Real.sqrt |q|) 1`.
  - Linear and affine observables (Theorem 4.1 Case 1) and Corollary 4.1 hold verbatim under
    $\sup |V''| \le C_V$ alone (`Papers.arxiv_2512_14015.error_estimate_affine`,
    `error_estimate_position`, `error_estimate_momentum`, `error_estimate_wigner_closed_affine`),
    as does the center-evaluated Lipschitz estimate (`error_estimate_center_lipschitz`).
  - Adding local Lipschitzness of $V''$ (`LocallyLipschitz V''`, satisfied in particular whenever
    $V \in C^3(\mathbb{R})$) sharply repairs both parts of Theorem 4.1 for the full single-packet
    observable $a(z, t)$ (`Papers.arxiv_2512_14015.error_estimate_lipschitz`,
    `error_estimate_quadratic`, and the corresponding closed-system corollaries
    `error_estimate_wigner_closed_lipschitz` and `error_estimate_wigner_closed_quadratic`).
