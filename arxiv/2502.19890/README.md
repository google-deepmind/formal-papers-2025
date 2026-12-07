# Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, optimal control analysis, neural tangent kernel
scaling bounds, and numerical methodology of **`arXiv:2502.19890v1`** (published in *Mathematical
Biosciences and Engineering* 22(7): 1598–1633, 2025).

All definitions and theorems are formalized and verified in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or imported megatheorems.

## Formalization Notes

This document records three mathematical statement discrepancies identified while formalizing
Minseok Kim, Yeongjong Kim, and Yeoneung Kim, *Physics-Informed Neural Networks for Optimal
Vaccination Plan in SIR Epidemic Models* (`arXiv:2502.19890v1`, DOI `10.3934/mbe.2025059`),
together with their machine-checked counterexamples and amended formulations in
`namespace Papers.arxiv_2502_19890`.

---

### 1. Time-Shift Omission in the Trajectory Dynamic Programming Identity `(2.2)`

- **Source location**: Section 2.1, Equation (2.2) (`main.tex:172-174`).
- **Source statement**: For a time-dependent vaccination plan $r : [0, \infty) \to [0, 1]$ and
  $t \in [0, u^r(x, y)]$, Equation (2.2) writes
  $$u^r(x, y) = t + u^r(S^r(t), I^r(t))$$
  with the unshifted control $r$ on the right-hand side.
- **Note**: Because the controlled SIR system is non-autonomous whenever $r$ varies with
  time (including the bang-bang controls $r_{\tau}(t) = \mathbf{1}_{[\tau, \infty)}(t)$ central to
  Section 2.2), restarting the trajectory at $(S^r(t), I^r(t))$ at clock time $0$ requires
  the time-shifted control $r_\sharp(s) := r(s + t)$ rather than $r(s)$. For the bang-bang control
  $r_1 = \mathbf{1}_{[1, \infty)}$ at $(\beta, \gamma, \mu) = (1/100, 1, 1)$, $(x, y) = (1, e^2)$,
  and $t = 1 \le u^{r_1}(1, e^2)$, using the unshifted control $r_1$ after time $t = 1$ delays
  vaccination by an extra time unit instead of continuing with $r_1(\cdot + 1) = r_0 \equiv 1$,
  yielding $u^{r_1}(1, e^2) \ne 1 + u^{r_1}(S^{r_1}(1), I^{r_1}(1))$.
- **Machine-checked counterexample and standing-hypothesis witness** (`EradicationTime.lean`):
  - `Papers.arxiv_2502_19890.not_eradicationTime_unshifted_dpp` (evaluated at $\beta = 1/100$,
    $\gamma = 1$, $\mu = 1$, $(x, y) = (1, e^2)$, bang-bang control $r_1 = \mathbf{1}_{[1, \infty)}$,
    and $t = 1 \le u^{r_1}(1, e^2)$).
  - `Papers.arxiv_2502_19890.unshifted_dpp_standing_nonvacuous`.
- **Amended formulation** (`EradicationTime.lean`):
  - `Papers.arxiv_2502_19890.eradicationTime_eq_add_shift`: proves the exact identity
    $u^r(x, y) = t + u^{r(\cdot + t)}(S^r(t), I^r(t))$ for all measurable
    $[0, 1]$-valued controls $r$ and $0 \le t \le u^r(x, y)$.
  - `Papers.arxiv_2502_19890.eradicationTime_immediateControl_dpp` and
    `Papers.arxiv_2502_19890.minEradicationTime_dpp`: verify that the unshifted form holds both
    for the immediate-vaccination control $r_0 \equiv 1$ (Equation (2.8)) and after
    taking the infimum over all admissible controls in the value function $u(x, y)$.

---

### 2. Unscaled Boundary Coordinates in the Scaled HJB Boundary Formula `(3.5)`

- **Source location**: Section 3.2, Equation (3.5) (`main.tex:361-366`) and the
  scaled PDE display at `main.tex:375-380`.
- **Source statement**: Under the affine coordinate transformation $\hat{x} = N_x x + b_x$,
  $\hat{y} = N_y y + b_y$ with $\hat{u}(\hat{x}, \hat{y}):= u((\hat{x} - b_x)/N_x,
  (\hat{y} - b_y)/N_y)$, Equation (3.5) defines the scaled boundary condition at $\hat{x} = 0$
  and $\hat{y} = \mu$:
  $$\hat{g}(0, \hat{y}) = \frac{1}{\gamma}\ln\!\left(\frac{\hat{y} - b_y}{N_y \mu}\right), \qquad
    \hat{g}(\hat{x}, \mu) = 0.$$
- **Note**: The unscaled boundary lines $x = 0$ and $y = \mu$ map to $\hat{x} = b_x$ and
  $\hat{y} = N_y \mu + b_y$, not $\hat{x} = 0$ and $\hat{y} = \mu$ (note that Section 3.3 later
  uses the transformed line $\hat{y} = N_y \mu$ when $b_x = b_y = 0$ in (3.8), `main.tex:447`).
  Even when $b_x = b_y = 0$, whenever $N_y \ne 1$, the two clauses of (3.5) conflict at the
  point $(\hat{x}, \hat{y}) = (0, \mu)$ because $\gamma^{-1} \ln(\mu / (N_y \mu)) = -\gamma^{-1}
  \ln N_y \ne 0$.
- **Machine-checked counterexample and standing-hypothesis witness** (`VariableScaling.lean`):
  - `Papers.arxiv_2502_19890.not_exists_literalScaledBoundary` (instantiated with $\beta = \gamma
    = \mu = N_x = 1$, $N_y = 1/2$, $b_x = b_y = 0$).
  - `Papers.arxiv_2502_19890.literalScaledBoundary_standing_nonvacuous`.
- **Amended formulation** (`VariableScaling.lean`):
  - `Papers.arxiv_2502_19890.scaledDirichletBoundary` and
    `Papers.arxiv_2502_19890.scaledMinEradicationTime_isUniqueScaledViscositySol`: placing the
    Dirichlet data on the transformed boundary $\hat{x} = b_x$ and $\hat{y} = N_y \mu + b_y$ makes
    $\hat{u}$ the unique non-negative continuous viscosity solution of the scaled HJB boundary-value
    problem.

---

### 3. Non-Convergence in Probability of the Nonlinear HJB Residual NTK Trace in Theorem 3

- **Source location**: Section 3.3, Theorem 3 (`main.tex:456-463`) and its
  proof (`main.tex:554-585`).
- **Source statement**: Theorem 3 states that under i.i.d. $\mathcal{N}(0, 1)$ parameter
  initialization of the width-$d_1$ cubic-ReLU PINN (3.6), the empirical residual NTK trace
  $\mathrm{Tr}(K_{rr}(0)) / N_r$ for the nonlinear HJB operator $\mathcal{D}$ converges in
  probability as $d_1 \to \infty$ to a deterministic limit bounded by $O(P(N_x, N_y))$ for a
  homogeneous degree-3 polynomial $P$ in $(N_x^2, N_y^2)$.
- **Note**: In the proof (`main.tex:570-573`), differentiating the positive-part nonlinearity
  $x (\partial_x u(x_r, y_r; \theta))^+$ introduces the collective network-level indicator
  $$\delta_{d_1}(x_r, y_r; \omega) =
    \mathbf{1}\!\left\{\sum_{k=1}^{d_1} W_2^k W_1^{1k} \sigma'(S_k) \ge 0\right\} \in \{0, 1\},$$
  which depends on the normalized empirical sum across all $d_1$ hidden neurons simultaneously.
  Under the measure-preserving reflection $W_2 \mapsto -W_2$ of `pinnInitLaw`, the pre-activations
  $S_k$ are invariant while the gating sum flips sign almost surely; by symmetry,
  $\delta_{d_1}$ continues to take each value $0$ and $1$ with probability $1/2$ at every width
  $d_1$, while the neuron-averaged quadratic factors converge almost surely to strictly
  positive Gaussian expectations. Consequently, for interior collocation points with $x_r > 0$,
  $\mathrm{Tr}(K_{rr}(0)) / N_r$ converges in distribution to a non-degenerate two-point Bernoulli
  mixture rather than converging in probability to any deterministic constant $c \in \mathbb{R}$.
  (Note that `main.tex:584` bounds $\delta_{d_1}^2 \le 1$ via a power-mean inequality before
  applying the Law of Large Numbers, which proves convergence of a deterministic upper envelope
  rather than convergence of $\mathrm{Tr}(K_{rr}(0)) / N_r$ itself. In addition, the intermediate
  proof displays in `main.tex:566, 581` contain a differentiation typo writing $W_1^{1k}$ instead of
  $W_1^{2k}$ in the $W_1^{1k}$-derivative of $(\gamma - \beta x / N_x) y \partial_y u$; our
  formalized formulas use the exact derivative with $W_1^{2k}$ and are kernel-verified against the
  abstract parameter-gradient NTK blocks via `ntkBlockUU_oneLayerPINN_eq_ntkBoundaryDiag`,
  `ntkBlockRR_scaledLinearOperator_eq`, and `ntkBlockRR_scaledHJBOperator_eq_ntkResidualDiag`.)
- **Machine-checked counterexample and standing-hypothesis witness** (`NTKResidualConvergence.lean`):
  - `Papers.arxiv_2502_19890.not_tendstoInMeasure_const_ntkResidualTrace`: proves that at the
    paper's Section 5 experimental parameters $(\beta, \gamma, \mu, \ell_x, \ell_y, N_x, N_y) =
    (2, 10, 1/100, 20, 99/100, 1, 1)$ and interior point $z_* = (5, 1/2)$, there is no $c \in
    \mathbb{R}$ for which `ntkResidualTraceAvg` converges in probability (`TendstoInMeasure
    pinnInitLaw`) to $c$ as $d_1 \to \infty$.
  - `Papers.arxiv_2502_19890.ntkResidualTrace_standing_nonvacuous`.
- **Amended formulations** (`NTKResidualConvergence.lean`):
  - **Linear immediate-vaccination operator $\mathcal{D}^0$**:
    `Papers.arxiv_2502_19890.tendstoInMeasure_ntkLinearResidualTraceAvg` (linked to the exact
    parameter-gradient block via `Papers.arxiv_2502_19890.ntkBlockRR_scaledLinearOperator_eq`)
    proves that for the linear transport PDE in Section 2.2 (`main.tex:249-251`, Equations (3.2)–(3.3)), where
    no $(\partial_x u)^+$ kink is present, the exact residual NTK trace
    $\mathrm{Tr}(K_{rr}^0(0)) / N_r$ converges both almost surely and in probability to a
    deterministic limit bounded by the homogeneous polynomial envelope.
  - **Stochastic upper-envelope convergence and polynomial scaling for nonlinear $\mathcal{D}$**:
    `Papers.arxiv_2502_19890.ntkBlockRR_scaledHJBOperator_eq_ntkResidualDiag`,
    `Papers.arxiv_2502_19890.ntkResidualTraceAvg_le_upperEnvelope`,
    `Papers.arxiv_2502_19890.tendstoInMeasure_ntkResidualUpperEnvelope`,
    `Papers.arxiv_2502_19890.ntkResidualUpperDeterministic_le_homogPoly`,
    `Papers.arxiv_2502_19890.tendsto_prob_ntkResidualTraceAvg_gt_zero`, and
    `Papers.arxiv_2502_19890.ntkTotalUpperDeterministic_isBigO_pow_six` prove that the corrected
    power-mean upper envelope bounds the exact nonlinear $\mathrm{Tr}(K_{rr}(0)) / N_r$ pointwise
    for all widths $d_1$, converges in probability to a deterministic limit bounded by
    $C_r (N_x^6 + N_x^4 N_y^2 + N_x^2 N_y^4 + N_y^6)$, provides asymptotic high-probability tail
    bounds for the nonlinear residual NTK trace, and scales as $O(N^6)$ under isotropic scaling
    $N_x = N_y = N$.

## Source & Attribution

- **Title**: *Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models*
- **Author(s)**: Minseok Kim, Yeongjong Kim, Yeoneung Kim
- **Copyright**: Copyright © 2025 Minseok Kim, Yeongjong Kim, Yeoneung Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.19890 (`arXiv:2502.19890v1`); DOI: https://doi.org/10.3934/mbe.2025059; Mathematical Biosciences and Engineering 2025, Volume 22, Issue 7: 1598-1633
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers Sections 2, 3, 4, 5, and 6 of `arXiv:2502.19890v1`:

1. **Controlled SIR Epidemic Dynamics (`Defs.lean`)**:
   - Continuous-time Carathéodory ODE formulation of the controlled SIR system `(2.1)`
     $\dot{S}(t) = -\beta S(t) I(t) - r(t) S(t)$, $\dot{I}(t) = \beta S(t) I(t) - \gamma I(t)$
     over measurable vaccination controls $r : \mathbb{R} \to [0, 1]$, including immediate
     vaccination $r_0 \equiv 1$, zero vaccination $r_\infty \equiv 0$, and bang-bang switching
     controls $r_\tau = \mathbf{1}_{[\tau, \infty)}$ `(2.5)`.
   - Global existence, uniqueness on $[0, T]$, strict positivity, monotonicity of $S^r$, population
     conservation bounds, $C^1$ regularity of $I^r$, exponential representation formulas, control
     congruence, and time-shift semigroup identities.

2. **Eradication Time and Dynamic Programming (`EradicationTime.lean`)**:
   - Eradication time $u^r(x, y) = \inf \{t \ge 0 \mid I^r(t) \le \mu\}$ and minimum eradication
     time $u(x, y) = \inf_{r(\cdot) \in [0, 1]} u^r(x, y)$ `(2.3)` for threshold $\mu > 0$.
   - Uniform finite upper bounds, attainment $I^r(u^r(x, y)) = \mu$ for $y \ge \mu$, strict
     transversality $S^r(u^r(x, y)) < \gamma / \beta$ for $y > \mu$, exact boundary values
     $u(x, \mu) = 0$ and $u(0, y) = \gamma^{-1} \ln(y / \mu)$, the shifted-control Dynamic
     Programming Principle $u^r(x, y) = t + u^{r(\cdot + t)}(S^r(t), I^r(t))$, and the
     statement discrepancy note for unshifted time-inhomogeneous controls `(2.2)` (see
     `## Formalization Notes`).

3. **Hamilton–Jacobi–Bellman Viscosity Solutions and Uniqueness (`ViscosityHJB.lean`, `ComparisonPrinciple.lean`)**:
   - First-order nonlinear HJB operator $\mathcal{D}[v](x, y) = \beta x y\,\partial_x v +
     x (\partial_x v)^+ - (\beta x - \gamma) y\,\partial_y v$ `(2.4)`, `(3.2)` and linear
     immediate-vaccination transport operator $\mathcal{D}^0[v](x, y) = (\beta y + 1) x\,\partial_x
     v - (\beta x - \gamma) y\,\partial_y v$.
   - Crandall–Lions viscosity subsolutions, supersolutions, and solutions on $\Omega = (0, \infty)
     \times (\mu, \infty)$ via smooth test functions touching from above and below, equivalence with
     classical $C^1$ solutions, $L^1$-Grönwall trajectory stability, continuity of $u^{r_0}$ and $u$
     on $[0, \infty) \times [\mu, \infty)$, and Crandall–Lions variable-doubling comparison on the
     unbounded state space establishing Theorem 1 (`minEradicationTimeVec_isUniqueViscositySol`).

4. **Immediate Vaccination Smoothness, Bang-Bang Reduction, and Switching Region (`ImmediateVaccination.lean`, `BangBangControl.lean`, `SwitchingRegion.lean`)**:
   - $C^\infty$ regularity of $u^{r_0}$ on $\Omega$ via the Banach-space implicit function theorem,
     classical PDE $\mathcal{D}^0[u^{r_0}] = 1$, and variational first-integral sign analysis
     showing $\partial_x u^{r_0} > 0$ on $(0, \gamma / \beta] \times (\mu, \infty)$.
   - Viscosity subsolution verification for the bang-bang infimum $\inf_{\tau \ge 0} (\tau +
     u^{r_0}(S^0(\tau), I^0(\tau)))$ and proof of Theorem 2 (`minEradicationTime_eq_inf_bangBang`),
     establishing attainment by an optimal bang-bang switching control $r_{\tau^*}$ and proving that
     every minimizer $\tau \ge 0$ of `(2.6)` defines an optimal switching control $r_\tau$.
   - Complete proof of the Section 2.2 switching-region characterizations `(2.10)`–`(2.11)`
     (Corollaries 6.2 & 6.4 of Hynd–Ikpe–Pendleton, `SwitchingRegion.lean`): interior tangency
     $\partial_x u^{r_0}(S^0(\tau^*), I^0(\tau^*)) = 0$ and super-threshold stop location
     $S^0(\tau^*) > \gamma / \beta$ outside $\mathcal{S}$, monotonicity $\partial_x u^{r_0} \ge 0$
     on $\mathcal{S} \cap \Omega$, $C^\infty$ regularity and $\partial_x u \ge 0$ on
     $\mathrm{int}(\mathcal{S}) \cap \Omega$ (and $\partial_x u \ge 0$ at every point of
     differentiability in $\mathcal{S} \cap \Omega$, $\partial_x u < 0$ outside $\mathcal{S}$), and
     explicit parameter/state witnesses showing both $\mathcal{S} \cap \Omega$ and
     $\Omega \setminus \mathcal{S}$ are nonempty.

5. **PINN Formulation, Affine Variable Scaling, and Neural Tangent Kernel Theory (`VariableScaling.lean`, `NeuralTangentKernel.lean`, `NTKResidualConvergence.lean`)**:
   - Empirical collocation and continuous Lebesgue $L^2$ PINN losses, affine state scaling
     $\hat{z} = (N_x x + b_x, N_y y + b_y)$, gradient norm attenuation, viscosity conjugacy, and
     boundary-transformation formalization notes (see `## Formalization Notes`).
   - Parameter gradient flow $\dot{\theta} = -\nabla_\theta \mathcal{L}$, block NTK matrix
     $K(\theta)$, symmetry, positive semidefiniteness, residual evolution ODE, trace decomposition,
     Gaussian raw moment identities (Lemma 1), $C^2$ regularity of $\sigma(z) = \max(0, z^3)$,
     exact parameter-gradient linkage to `ntkBlockUU` and `ntkBlockRR`
     (`ntkBlockUU_oneLayerPINN_eq_ntkBoundaryDiag`, `ntkBlockRR_scaledLinearOperator_eq`,
     `ntkBlockRR_scaledHJBOperator_eq_ntkResidualDiag`), and infinite-width i.i.d. standard normal
     product measure `pinnInitLaw`.
   - Convergence in probability (`TendstoInMeasure`) of $\mathrm{Tr}(K_{uu}(0)) / N_b$ with
     $(N_x^2 + N_y^2 + 1)^3$ scaling, counterexample to deterministic constant convergence in
     probability for nonlinear $\mathrm{Tr}(K_{rr}(0)) / N_r$ due to the collective $(\partial_x
     u)^+$ switching indicator, exact convergence in probability for the linear $\mathcal{D}^0$
     residual trace, and stochastic power-mean upper-envelope convergence with degree-3 homogeneous
     polynomial $P(N_x, N_y) = N_x^6 + N_x^4 N_y^2 + N_x^2 N_y^4 + N_y^6$ and isotropic $O(N^6)$
     scaling (Theorem 3; see `## Formalization Notes`).

6. **Numerical Methodology and Experimental Configurations (`Methodology.lean`)**:
   - Computational domain $D = [0, \ell_x] \times [\mu, \mu + \ell_y]$, 3-part boundary $\Gamma =
     D_1 \cup D_2 \cup D_3$, classical 4-stage Runge–Kutta Butcher tableau (`rk4Tableau`,
     `rk4ExplicitStep`) with stage consistency, Lipschitz increment stability, and Algorithm 1
     discrete hitting-time functional.
   - Uncontrolled SIR flow PINN losses with a continuous-time $L^2([0, T])$ Grönwall trajectory
     error bound (`norm_uncontrolledPINN_sub_traj_le`), exact zero-loss optimality and quantitative
     regret bounds for the switching-time dynamic programming loss (`switchingDPPLoss`), $C^\infty$
     smoothness of `tanh` residual blocks and `softplus` activations, and a joint Section 5
     parameter witness (`section5_experimental_suite_nonvacuous`).
   - Empirical training curves, numerical root-finding tables, and visual plots in Section 5 are
     computational experiments rather than deductive theorems; their underlying loss functionals,
     architectures, discretization schemes, and parameter regimes are formalized in
     `Methodology.lean`.

## Module Overview

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2502_19890.lean` | Umbrella module re-exporting all 11 leaf modules |
| `Papers/arxiv_2502_19890/Defs.lean` | Controlled SIR Carathéodory ODEs, admissible and bang-bang controls, invariance, semigroup |
| `Papers/arxiv_2502_19890/EradicationTime.lean` | Eradication time $u^r$, value function $u$, transversality, boundary values, DPPs |
| `Papers/arxiv_2502_19890/ViscosityHJB.lean` | HJB operators, Crandall–Lions viscosity solutions, stability, continuity, existence |
| `Papers/arxiv_2502_19890/ComparisonPrinciple.lean` | Variable-doubling comparison principle on unbounded $\Omega$ and Theorem 1 uniqueness |
| `Papers/arxiv_2502_19890/ImmediateVaccination.lean` | $C^\infty$ regularity of $u^{r_0}$, classical PDE, variational sensitivity |
| `Papers/arxiv_2502_19890/BangBangControl.lean` | Bang-bang viscosity subsolution property and Theorem 2 optimal bang-bang reduction |
| `Papers/arxiv_2502_19890/SwitchingRegion.lean` | Switching-region characterizations `(2.10)`–`(2.11)` and interior/complement witnesses |
| `Papers/arxiv_2502_19890/VariableScaling.lean` | PINN losses, affine variable scaling, viscosity conjugacy, scaled boundary repair |
| `Papers/arxiv_2502_19890/NeuralTangentKernel.lean` | PINN gradient flow, block NTK, Lemma 1 Gaussian moments, boundary NTK convergence |
| `Papers/arxiv_2502_19890/NTKResidualConvergence.lean` | Residual NTK linkage, non-convergence counterexample, and linear / upper-envelope repairs |
| `Papers/arxiv_2502_19890/Methodology.lean` | Domain $\Gamma$, RK4 tableau, Algorithm 1, $L^2$ flow error bound, switching DPP loss |

## Correspondence with Source Paper (`arXiv:2502.19890v1`)

| Source Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2502_19890`) |
|:--- |:--- |
| Controlled SIR ODE `(2.1)` (`eq:controlled_raw`) | `IsControlledSIRSol`, `controlledSIRTraj`, `isControlledSIRSol_controlledSIRTraj` |
| Eradication times $u^r, u$ (`main.tex:158-180`, `(2.3)`) | `eradicationTime`, `minEradicationTime`, `isLeast_eradicationTime`, `controlledSIRI_gt_and_eq_at_eradicationTime` |
| Dynamic Programming `(2.2)` (`eq:babyDPP`) | `eradicationTime_eq_add_shift`, `eradicationTime_immediateControl_dpp`, `minEradicationTime_dpp`, `not_eradicationTime_unshifted_dpp` |
| HJB equation `(2.4)` (`eq:hj`) & Theorem 1 | `hjbOperator`, `IsHJBViscositySol`, `minEradicationTimeVec_isUniqueViscositySol` |
| Bang-bang controls `(2.5)` (`eq:bangbang`) & $r_0$ `(2.8)` (`eq:r0`) | `bangBangControl`, `immediateControl`, `zeroControl` |
| Theorem 2 (`thm:dpp`, `(2.6)` `eq:switch`, `(2.7)` `eq:ode_uncontrolled`) | `minEradicationTime_eq_inf_bangBang` |
| Immediate-vaccination PDE (`eq:u0`, `main.tex:249-251`) | `contDiffOn_eradicationTimeVec_immediate`, `linearTransportOperator_eradicationTimeVec_immediate` |
| Switching-region Corollaries `(2.10)` (`eq:u0_prop`) & `(2.11)` (`eq:u_prop`) | `eradicationTimeVec_immediate_grad_on_switchingRegion`, `exists_optimal_switch_off_switchingRegion`, `minEradicationTimeVec_grad_on_switchingRegion`, `minEradicationTime_strict_decrease_off_switchingRegion`, `switchingRegion_nonvacuous_witness`, `complement_switchingRegion_nonvacuous_witness` |
| PINN losses `(3.1)`–`(3.4)` (`eq:loss`, `problem`, `g`) | `hjbPINNCollocationLoss`, `hjbContinuousResidualLoss`, `sirBoundaryData`, `hjbPINNCollocationLoss_eq_zero_iff` |
| Variable scaling & `(3.5)` (`g-bar`) | `scaleState`, `scaledFun`, `scaledDirichletBoundary`, `norm_gradient_scaledFun_eq_div`, `scaledMinEradicationTime_isUniqueScaledViscositySol`, `not_exists_literalScaledBoundary` |
| PINN NTK evolution & trace (`main.tex:390-428`) | `ntkMatrix`, `ntkMatrix_symm_and_posSemidef`, `ntkMatrix_trace_avg_eq`, `pinn_ntk_evolution_ode` |
| Cubic-ReLU PINN `(3.6)`–`(3.8)` (`eq:onelayer`) | `cubicReLU`, `contDiff_two_cubicReLU`, `oneLayerPINN`, `pinnInitLaw`, `ntkBlockUU_oneLayerPINN_eq_ntkBoundaryDiag`, `ntkBlockRR_scaledLinearOperator_eq`, `ntkBlockRR_scaledHJBOperator_eq_ntkResidualDiag` |
| Lemma 1 (`lem:gaussian`, `main.tex:466-473`) | `gaussian_even_and_odd_moments` |
| Theorem 3 (`thm:ntk`, `main.tex:456-463`) | `tendstoInMeasure_ntkBoundaryTraceAvg`, `ntkBoundaryDeterministicLimit_le_scaled`, `not_tendstoInMeasure_const_ntkResidualTrace`, `tendstoInMeasure_ntkLinearResidualTraceAvg`, `tendstoInMeasure_ntkResidualUpperEnvelope`, `ntkResidualUpperDeterministic_le_homogPoly`, `ntkTotalUpperDeterministic_isBigO_pow_six` |
| Three-part boundary `(4.1)`–`(4.2)` (`def:bdry`, `eq:bdry_loss`) | `augmentedBoundaryGamma`, `hjbThreePartBoundaryLoss_nonneg_and_eq_zero_iff` |
| RK4 & Algorithm 1 (`alg:approx_era`) | `rk4Tableau_consistency_and_order`, `rk4ExplicitStep_stageSol_and_lipschitzIncrement`, `approxMinEradicationTimeAlg1_nonneg_and_le` |
| Uncontrolled SIR PINN `(4.3)` (`eq:loss_dy`) | `uncontrolledDynamicsPINNLoss`, `norm_uncontrolledPINN_sub_traj_le` |
| Switching DPP loss `(4.4)` (`eq:tau_dp_loss`) | `switchingDPPLoss_exact_optimality`, `bangBangObjective_sub_min_le_of_approx` |
| Section 5 architectures & parameters | `smooth_section5_architectures`, `section5_experimental_suite_nonvacuous` |
