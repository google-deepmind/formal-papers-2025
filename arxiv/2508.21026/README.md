# A First-Order Condition for Discrete-Time Distribution Steering

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *"A first-order condition for
discrete-time distribution steering"* by Alberto Domínguez Corella and David González-Sánchez,
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero external axiom pillars.

## Formalization Notes

Formalization notes and statement discrepancies identified against
`pafa.tex` (*"A first-order condition for discrete-time
distribution steering"*, Alberto Domínguez Corella and David González-Sánchez, `arXiv:2508.21026v1`,
dated `2025-08-28`).

---

### 1. Adjoint Integrability in Theorem 2.2(a) (Equation (2.4))

- **Source reference**: `pafa.tex`, Section 2.2 lines 194–214 (Theorem 2.2, Equation (2.4))
  and Section 3.2 Step 4 lines 520–526.
- **Note**: Theorem 2.2 assumes that for each $t < T$, $f_t$ and
  $\hat\varphi_t$ are differentiable with uniformly continuous partial derivatives and that
  $|f_t(x, u)| \le m_t(1 + |x| + |u|)$. These hypotheses permit unbounded growth of the first
  derivatives $\frac{\partial f_t}{\partial x}$ and $\frac{\partial \hat\varphi_t}{\partial x}$ as
  $|x| \to \infty$, so the adjoint variable $p_t$ in Equation (2.3) need not belong to
  $L^1(P)$. Without $L^1$ integrability of $p_t$, the conditional expectation
  $\mathbb{E}[p_t \mid x_t^{\hat\varphi}]$ in Equation (2.4) is undefined in the Bochner/Lebesgue
  sense (in Lean's totalized conditional expectation, non-integrable variables default to $0$, which
  likewise violates Equation (2.4)).
- **Formalized counterexample**: `Counterexamples.lean` constructs a concrete `T = 4, n = 2, m = 1`
  unconstrained distribution-steering problem (`erratumOneProb`, `erratumOneDyn`, `erratumOneTgt`)
  with non-Dirac probability distribution `erratumOneProb`, globally smooth dynamics having linear
  growth and $3$-Lipschitz (hence uniformly continuous) first derivatives, finite second moments, and
  optimal zero policy $\hat\varphi \equiv 0$. Theorem
  `not_adjointVar_integrable_of_pontryagin_hyps` verifies every stated hypothesis of Theorem 2.2
  while proving both `¬ Integrable (adjointVar P 4 f x₀ tgt φ 1) P` and
  `∫⁻ ω, ‖adjointVar P 4 f x₀ tgt φ 1 ω‖ₑ ∂P = ⊤`.
- **Amended formalization (`Pontryagin.lean`)**:
  - `pontryagin_adjoint_recurrence_of_integrable` establishes Equation (2.4) under the explicit
    integrability hypothesis `Integrable (adjointVar P T f x₀ tgt φ t) P`.
  - `integrable_adjointVar_of_bdd` and `pontryagin_of_bdd` recover full unconditional validity when
    the partial derivatives $\partial_x f_t$, $\partial_u f_t$, and $D\hat\varphi_t$ are uniformly
    bounded.
- **Related proof-step note (Equation (3.2), Section 3.2 Step 2, lines 482–485)**: The global uniform
  remainder estimate
  $|x_T^{\hat\varphi + \varepsilon\varphi^{\tau,\psi}} - x_T^{\hat\varphi} - \varepsilon z_T^\psi| \le \varepsilon\omega(\varepsilon)|\hat\varphi_\tau - \psi|$
  used in Step 2 likewise requires bounded derivatives along the whole trajectory. In Lean,
  `pontryagin_control_normalCone` bypasses that global bound via compactly localized control
  perturbations on closed balls, establishing part (b) (Equation (2.5)) without linear growth or
  uniform continuity of partials.

---

### 2. Conditioning Index in the Conditional Adjoint Identity (Section 2.3)

- **Source reference**: `pafa.tex`, Section 2.3, lines 238–245.
- **Note**: Equation (line 244) asserts
  $p_t^\varphi = \lambda_t^\varphi(x_t^\varphi)$ for all $t \in \{1, \dots, T\}$. However,
  $\lambda_t^\varphi(x)$ (lines 239–240) is defined by conditioning on $x_{t-1}^\varphi = x$, and the
  backward closed-loop Jacobian product $\prod_{s=t}^{T-1} q_s(x_s^\varphi)^\top$ is a measurable
  function of $x_{t-1}^\varphi$. Consequently, $p_t^\varphi$ is a.s. equal to
  $\lambda_t^\varphi(x_{t-1}^\varphi)$, not $\lambda_t^\varphi(x_t^\varphi)$.
- **Amended identity**: `adjointVar_ae_eq_condAdjointFun_prev` (`SyntheticGradient.lean`) proves
  `adjointVar P T f x₀ tgt φ t =ᵐ[P] fun ω ↦ condAdjointFun P T f x₀ tgt φ t (closedLoopState f φ (x₀ ω) (t - 1))`
  for all $1 \le t \le T$ under integrability of the backward-weighted terminal residual
  (`integrable_weightedResidual_of_bdd`). Together with
  `syntheticGradient_def` (which evaluates $\lambda_{t+1}^\varphi$ at $x$), this matches
  $[\nabla\mathcal{J}(\varphi)]_t(x_t^\varphi) = (\partial_u f_t(x_t^\varphi, \varphi_t(x_t^\varphi)))^* p_{t+1}^\varphi$
  (`syntheticGradient_ae_eq_adjoint`).
- **Formalized counterexample**: `not_adjointVar_ae_eq_condAdjointFun_curr_exists`
  (`SyntheticGradient.lean`) and `erratum_two_condAdjointFun_prev_vs_curr`
  (`Counterexamples.lean`) exhibit a concrete $T = 1, n = m = 1$ linear system with closed convex
  control set $U = [-1, 1]$, non-Dirac two-point initial law, bounded derivatives, and constant
  optimal policy satisfying the repaired previous-state identity while disagreeing with
  $\lambda_1^\varphi(x_1^\varphi)$ on a set of measure $1/2$.

---

### 3. Formalization Notes on Example 2.4.1 and Minor Textual Typos

- **Unbounded $\partial_x f_0$ in Example 2.4.1 (`pafa.tex` lines 300–306)**:
  For `gaussianTransportDyn`, $\partial_x f_0(x, u)$ contains the bilinear term $-(u_0) \sin(x_0)$
  and is therefore unbounded over $(x, u) \in \mathbb{R}^2 \times \mathbb{R}$
  (`gaussianTransport_not_partialX_bdd` in `GaussianTransportVerification.lean`). Stationarity of the
  limiting policy `gaussianTransportOptPolicy` under `syntheticGradientStep` is established via
  direct residual integrability (`gaussianTransport_syntheticGradientStep_fixed_ae`) rather than
  the uniform-derivative-bound corollary.
- **Minor notation and domain typos**:
  - `pafa.tex` lines 183 and 432 write $\mathbb{R}^d$ in place of $\mathbb{R}^n$ (likewise lines 121
    and 140 write $\mathbb{R}^d$ and line 507/515 write $\mathbb{R}^d$ alongside $\mathbb{R}^n$).
  - `pafa.tex` line 307 writes $m \in \mathbb{R}^d$ in place of $m \in \mathbb{R}^2$, and line 340
    writes $\mu$ in place of $m$ inside $\hat\varphi(x)$.
  - `pafa.tex` line 337 states $\alpha < 2/5$ for contraction of the gradient-descent iteration,
    tacitly assuming $0 < \alpha$.
  - `pafa.tex` line 373 contains a duplicated policy signature notation
    $\varphi_0, \varphi_1, \varphi_2 : \mathbb{R}^2 \to \mathbb{R}^2\ \varphi : \mathbb{R}^2 \to (\mathbb{R}^2)^T$.

## Source & Attribution

- **Title**: *A first-order condition for discrete-time distribution steering*
- **Author(s)**: Alberto Domínguez Corella, David González-Sánchez
- **Copyright**: Copyright © 2025 Alberto Domínguez Corella, David González-Sánchez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.21026v1 (`arXiv:2508.21026v1`, dated `2025-08-28`; `pafa.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All compiled mathematical definitions, propositions, theorems, corollaries,
  projected gradient descent definitions, analytical examples (§2.4.1 and §2.4.2), and
  discrepancy counterexamples in `pafa.tex` are formalized inside
  `namespace Papers.arxiv_2508_21026`. Empirical simulation plots, numerical tables, and
  uncompiled `\iffalse`-guarded code listings in `pafa.tex` are outside the mathematical theorem
  stream and are not modeled as formal theorems.
- **Formalization notes**: Two mathematical statement discrepancies identified during formalization (the adjoint
  integrability gap in Theorem 2.2(a) and the conditioning index typo
  $p_t^\varphi = \lambda_t^\varphi(x_t^\varphi)$ vs. $x_{t-1}^\varphi$ in Section 2.3),
  together with concrete formalized counterexamples and amended statements, are documented in
  `## Formalization Notes`.

## Module Layout

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2508_21026`](Papers/arxiv_2508_21026/) | Root export importing all seven submodules |
| [`Model`](Papers/arxiv_2508_21026/Model.lean) | Problem setup (§2.1), Proposition 2.1, partial derivatives, Jacobian matrices |
| [`Pontryagin`](Papers/arxiv_2508_21026/Pontryagin.lean) | Adjoint variables, Theorem 2.2, Corollary 2.3, policy orthogonality, witness |
| [`SyntheticGradient`](Papers/arxiv_2508_21026/SyntheticGradient.lean) | Conditional adjoint, synthetic gradient (Equation (2.6)), projected gradient descent (Alg. 1), witness |
| [`GaussianTransport`](Papers/arxiv_2508_21026/GaussianTransport.lean) | Example 2.4.1 dynamics, closed-form iterates, pointwise and a.e. convergence |
| [`GaussianTransportVerification`](Papers/arxiv_2508_21026/GaussianTransportVerification.lean) | Example 2.4.1 global optimality, Pontryagin/stationarity verification, unbounded `partialX`, paper parameters |
| [`GaussianCollapse`](Papers/arxiv_2508_21026/GaussianCollapse.lean) | Example 2.4.2 dynamics, Jacobian, gradient-descent admissibility, deadbeat optimality |
| [`Counterexamples`](Papers/arxiv_2508_21026/Counterexamples.lean) | Formal counterexamples for Theorem 2.2(a) integrability and §2.3 conditioning index |

## Main Source Correspondence

| Source Reference | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| §2.1 (Equations (2.1)–(2.2)) | `IsMarkovPolicy`, `closedLoopState`, `steeringCost`, `IsOptimalPolicy` | Exact carrier formalization |
| §2.1 & §3.1 Proposition 2.1 | `exists_finite_steeringCost_policy` | Proved via measurable selection |
| §2.2 (Equation (2.3)) | `closedLoopDeriv`, `forwardTransition`, `adjointTransition`, `adjointVar` | Exact formalization |
| §2.2 Theorem 2.2(a) (Equation (2.4)) | `adjoint_terminal_ae`, `pontryagin_adjoint_recurrence_of_integrable`, `pontryagin_of_bdd` | Repaired under integrability / bounded partials (`## Formalization Notes`) |
| §2.2 & §3.2 Theorem 2.2(b) (Equation (2.5)) | `pontryagin_control_normalCone` | Proved via localized perturbations (strictly weaker hypotheses) |
| §2.2 Corollary 2.3 ($U = \mathbb{R}^m$) | `pontryagin_unconstrained_corollary` | Proved from normal-cone optimality |
| §3.2 Step 4 (Equation (3.4)) | `adjoint_orthogonal_policy` | Proved |
| §2.3 $\lambda_t^\varphi$ | `condAdjointFun`, `adjointVar_ae_eq_condAdjointFun_prev`, `integrable_weightedResidual_of_bdd` | Repaired at $x_{t-1}^\varphi$ (`## Formalization Notes`) |
| §2.3 (Equation (2.6)) & Algorithm 1 | `syntheticGradient`, `projectPolicy`, `syntheticGradientStep`, `projectedGradientDescent`, `syntheticGradientStep_fixed_iff_normalCone` | Exact formalization + fixed-point equivalence |
| §2.4.1 Transporting a Gaussian | `gaussianTransportDyn`, `gaussianTransportIterate_closedForm`, `gaussianTransport_gd_tendsto_ae`, `isOptimalPolicy_gaussianTransportOptPolicy`, `gaussianTransport_pontryagin_unconstrained`, `gaussianTransport_paperParams` | Analytic solution, convergence, and optimality proved |
| §2.4.2 Collapsing a Gaussian | `gaussianCollapseDyn`, `gaussianCollapse_closedLoopJacobian_init`, `gaussianCollapse_pontryagin_hyps_init`, `gaussianCollapse_gd_isMarkovPolicy`, `gaussianCollapse_zeroCost_optimal` | Dynamics, Jacobian, admissibility, and deadbeat optimality proved |

## Verification

Built and checked on Lean `v4.36.0`:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2508_21026
lake exe axioms --module Papers.arxiv_2508_21026
```
