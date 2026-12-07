# Constrained Dikin–Langevin Diffusion for Polyhedra

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, stochastic differential equations, sampling and
optimization algorithms, and analytical benchmark calculations from:

> James Chok and Domenic Petzinna, *Constrained Dikin–Langevin diffusion for polyhedra*,
> `arXiv:2510.04582v3` (2026).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), without custom axioms or external megatheorems.

## Formalization Notes

The notes below record two minor analytical statement discrepancies identified while formalizing
Section 4 of James Chok and Domenic Petzinna, *Constrained Dikin–Langevin diffusion for polyhedra*
(`arXiv:2510.04582v3`). Both items concern auxiliary closed-form expressions in the numerical
benchmark section and do not affect the main theoretical results of Section 3 or Appendix A.

---

### 1. Unit-Ball Inverse Barrier Hessian Denominator (Section 4.1, `main.tex` line 480)

#### Source statement (`arXiv:2510.04582v3`)

In Section 4.1 (`main.tex`, lines 477–481), for the unit-ball logarithmic barrier
$J(x) = -\log(1 - \|x\|^2)$ on the open unit ball $B_1(0) \subset \mathbb{R}^d$, the paper states:

$$C(x) = \frac{1 - \|x\|^2}{2}\left(I - \frac{2}{1 + \|x\|} x x^\top\right), \quad \text{and} \quad \nabla \cdot C(x) = -\frac{(1 - \|x\|^2)\bigl(d(1 + \|x\|^2) + 2\bigr)}{(1 + \|x\|^2)^2} x.$$

#### Note

In the first formula, the denominator inside the rank-one correction term is printed as
$1 + \|x\|$ rather than $1 + \|x\|^2$. Differentiating $J(x) = -\log(1 - \|x\|^2)$ twice yields the
Hessian

$$\nabla^2 J(x) = \frac{2}{1 - \|x\|^2} I_d + \frac{4}{(1 - \|x\|^2)^2} x x^\top = \frac{2}{1 - \|x\|^2}\left(I_d + \frac{2}{1 - \|x\|^2} x x^\top\right).$$

By the Sherman–Morrison formula, since $(x x^\top)^2 = \|x\|^2 (x x^\top)$, the inverse of
$I_d + \frac{2}{1 - \|x\|^2} x x^\top$ is

$$I_d - \frac{\frac{2}{1 - \|x\|^2}}{1 + \frac{2\|x\|^2}{1 - \|x\|^2}} x x^\top = I_d - \frac{2}{1 + \|x\|^2} x x^\top.$$

Multiplying the printed expression (with $1 + \|x\|$) by $\nabla^2 J(x)$ leaves a nonzero diagonal
residual $\frac{2\|x\|(1 - \|x\|)x_i^2}{(1 + \|x\|)(1 - \|x\|^2)} > 0$ whenever $0 < \|x\| < 1$ and
$x_i \neq 0$. Moreover, differentiating the repaired inverse Hessian with denominator $1 + \|x\|^2$
recovers the paper's second displayed formula for $\nabla \cdot C(x)$ on line 480.

#### Lean counterexample and amended statement (`Papers/arxiv_2510_04582/Applications.lean`)

- **Counterexample**: `Papers.arxiv_2510_04582.unitBallPrintedCovariance_mul_hessian_ne_one`
  proves that for every $x \in \mathbb{R}^d$ satisfying $0 < \|x\| < 1$,
  `unitBallPrintedCovariance x * unitBallBarrierHessian x ≠ 1`.
- **Amended inverse and divergence theorems**:
  `Papers.arxiv_2510_04582.unitBallBarrierHessian_mul_unitBallCovariance`,
  `Papers.arxiv_2510_04582.unitBallCovariance_mul_unitBallBarrierHessian`, and
  `Papers.arxiv_2510_04582.sum_fderiv_unitBallCovariance_eq_unitBallDivergence` prove that
  `unitBallCovariance x` (with denominator $1 + \|x\|^2$) is the exact two-sided inverse of
  `unitBallBarrierHessian x` for $\|x\| < 1$, and that its coordinate divergence
  $\sum_{j=1}^d \partial_{x_j} C_{ij}(x)$ equals `unitBallDivergence x i`.

---

### 2. Stationary Points of the 1D Multimodal Coordinate Function (Section 4.3, `main.tex` lines 558–569)

#### Source statement (`arXiv:2510.04582v3`)

In Section 4.3 (`main.tex`, lines 554–569), for the one-dimensional function
$g(t) = t^2 - \cos(6\pi t^2)$ on $[-1, 1]$, the paper states that in addition to the unique global
minimum at $t = 0$, $g$ has non-global local minima at

$$t = \pm \frac{1}{\sqrt{3}}, \quad t = \pm \sqrt{\frac{2}{3}}, \quad t = \pm 1,$$

and local maxima at

$$t = \pm \frac{1}{\sqrt{6}}, \quad t = \pm \frac{1}{\sqrt{2}}, \quad t = \pm \sqrt{\frac{5}{6}}.$$

#### Note

The twelve listed points satisfy $6\pi t^2 \in \{2\pi, 4\pi, 6\pi\}$ (for the first list) and
$6\pi t^2 \in \{\pi, 3\pi, 5\pi\}$ (for the second list), which are the exact local minima and
local maxima of the purely oscillatory component $g_{\mathrm{osc}}(t) = -\cos(6\pi t^2)$. For the
full function $g(t) = t^2 - \cos(6\pi t^2)$, however, the derivative is

$$g'(t) = 2t\bigl(1 + 6\pi \sin(6\pi t^2)\bigr).$$

At every listed point, $\sin(6\pi t^2) = 0$ and therefore $g'(t) = 2t \neq 0$. Consequently, none
of the ten interior points is a stationary point or local extremum of $g$, and at the boundary
endpoints $t = \pm 1$ the inward derivative along $[-1, 1]$ is strictly negative
($g'(1) = 2 > 0$ and $g'(-1) = -2 < 0$), so $t = \pm 1$ are not constrained local minima of $g$ on
$[-1, 1]$. Instead, the quadratic term $t^2$ shifts the non-origin stationary points of $g$ slightly
inward to the solutions of $\sin(6\pi t^2) = -\frac{1}{6\pi}$.

#### Lean counterexample and amended statement (`Papers/arxiv_2510_04582/Applications.lean`)

- **Oscillatory extrema and counterexample for $g$**:
  `Papers.arxiv_2510_04582.isLocalMin_multimodalOsc1D_listed` and
  `Papers.arxiv_2510_04582.isLocalMax_multimodalOsc1D_listed` verify that the listed points are
  local minima and local maxima of `multimodalOsc1D`, while
  `Papers.arxiv_2510_04582.not_isLocalExtr_multimodalCoord1D_of_sin_eq_zero`,
  `Papers.arxiv_2510_04582.not_isLocalExtr_multimodalCoord1D_listed_interior`,
  `Papers.arxiv_2510_04582.not_isLocalMinOn_multimodalCoord1D_Icc_one`, and
  `Papers.arxiv_2510_04582.not_isLocalMinOn_multimodalCoord1D_Icc_neg_one` prove that at those
  points $g'(t) = 2t \neq 0$, none of the interior points is a local minimum or local maximum of
  `multimodalCoord1D`, and neither $t = 1$ nor $t = -1$ is a constrained local minimum on
  $[-1, 1]$.
- **Amended stationary-point and local-extremum theorems**:
  `Papers.arxiv_2510_04582.deriv_multimodalCoord1D_eq_zero_iff`,
  `Papers.arxiv_2510_04582.shiftedLocalMin_properties`, and
  `Papers.arxiv_2510_04582.shiftedLocalMax_properties` prove that $g'(t) = 0$ if and only if
  $t = 0$ or $\sin(6\pi t^2) = -\frac{1}{6\pi}$, and that for $k \in \{1, 2, 3\}$ the six shifted
  points $t = \pm \sqrt{\frac{2k\pi - \arcsin(1/(6\pi))}{6\pi}}$ and the six shifted points
  $t = \pm \sqrt{\frac{(2k-1)\pi + \arcsin(1/(6\pi))}{6\pi}}$ lie strictly inside $(-1, 1)$ and
  satisfy $g'(t) = 0$ with $g''(t) > 0$ and $g''(t) < 0$, respectively.

## Source & Attribution

- **Title**: *Constrained Dikin-Langevin diffusion for polyhedra*
- **Author(s)**: James Chok, Domenic Petzinna
- **Copyright**: Copyright © 2026 James Chok, Domenic Petzinna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.04582 (`arXiv:2510.04582v3`); arXiv stat.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, propositions, theorems, algorithms, and
analytical benchmark derivations of `arXiv:2510.04582v3`:

1. **Polyhedral Barrier Geometry & Appendix A Matrix Bounds (`PolyhedronBarrier.lean`)**:
   - Polyhedral domains $U = \{x \in \mathbb{R}^d : a_i \cdot x \le b_i,\; i = 1, \dots, K\}$ and
     strict interiors $U^\circ = \{x \in \mathbb{R}^d : a_i \cdot x < b_i\}$, with topological
     identities $\mathrm{int}(U) = U^\circ$ and $U^\circ = U \setminus \partial U$.
   - Constrained Boltzmann partition function $Z_\beta = \int_U e^{-\beta f(x)}\,dx$ and normalized
     density $\rho_\beta(x) = Z_\beta^{-1} \mathbf{1}_U(x) e^{-\beta f(x)}$ with
     $\int_{\mathbb{R}^d} \rho_\beta(x)\,dx = 1$.
   - Logarithmic barrier $J(x) = -\sum_{i=1}^K \log s_i(x)$, gradient $\nabla J(x)$, Hessian
     $H(x) = \nabla^2 J(x) = \sum_{i=1}^K s_i(x)^{-2} a_i a_i^\top$, and the Dikin ellipsoid
     containment $E_x = \{y : (y - x)^\top H(x)(y - x) \le 1\} \subseteq U$ for $x \in U^\circ$.
   - Dikin covariance $C(x) = H(x)^{-1}$, symmetric positive semidefinite square root $C(x)^{1/2}$,
     closed-form matrix divergence
     $\nabla \cdot C(x) = -2 C(x) \sum_{i=1}^K \frac{a_i^\top C(x) a_i}{s_i(x)^3} a_i$, the exact
     partial-derivative identity $(\nabla \cdot C(x))_i = \sum_{j=1}^d \partial_j C_{i,j}(x)$, and
     the stationary Fokker–Planck flux identity
     $\sum_{j=1}^d \partial_j \bigl(C_{i,j}(x) e^{-f(x)}\bigr) = \bigl(-C(x)\nabla f(x) + \nabla \cdot C(x)\bigr)_i e^{-f(x)}$.
   - Appendix A Parts 1 and 2 uniform Loewner bounds $H(x) \succcurlyeq H_* \succ 0$ and
     $C(x) \preccurlyeq H_*^{-1} \preccurlyeq M I_d$, face quadratic bound
     $a_i^\top C(x) a_i \le s_i(x)^2$, Cauchy–Schwarz bound
     $|a_i^\top C(x) a_j| \le s_i(x) s_j(x)$, normal volatility bound
     $\|C(x)^{1/2} a_i\| \le s_i(x)$, gradient drift bound
     $|a_i^\top C(x) \nabla f(x)| \le s_i(x)\sqrt{M} G$, and normal divergence bound
     $|a_i^\top (\nabla \cdot C)(x)| \le 2 K s_i(x)$.

2. **Dikin–Langevin Diffusion SDE & Theorem 1 Boundary Inaccessibility (`DikinLangevinSDE.lean`)**:
   - Overdamped Dikin–Langevin SDE coefficients, tempered variants,
     first boundary hitting time $T = \inf\{t \ge 0 : X_t \in \partial U\}$, and inner slack
     exhaustion stopping times $T_\varepsilon = \inf\{t \ge 0 : \exists i,\; s_i(X_t) \le \varepsilon\}$.
   - Face slack SDE, normalized geometric Brownian motion coefficients
     $\mu_i(x)$ and $\zeta_i(x)$ with uniform bounds $|\mu_i(x)| \le \sqrt{M}G + 2K$ and
     $\|\zeta_i(x)\|^2 \le 2$, localized multi-Brownian Itô formula for $\log s_i(X_t)$, and the
     stopped stochastic exponential representation
     $$s_i(X_{t \wedge T}) = s_i(x_0)\exp\!\left(\int_0^{t \wedge T}\!\left(\mu_i(X_r) - \frac{1}{2}\|\zeta_i(X_r)\|^2\right)dr + \int_0^{t \wedge T} \zeta_i(X_r)^\top dW_r\right).$$
   - Theorem 1: for any initial state $x_0 \in U^\circ$,
     $T = \infty$ almost surely and $\mathbb{P}(\forall t \ge 0,\; X_t \in U^\circ) = 1$.

3. **Explicit Strong Solutions on Box Polyhedra (`BoxSolution.lean`)**:
   - Closed-form diagonal barrier Hessian, Dikin covariance, square root, and divergence on the
     $d$-dimensional axis-aligned box $U = \prod_{i=1}^d [-b_i, b_i]$.
   - One-dimensional Lamperti diffeomorphism $\Phi_b : (-b, b) \to \mathbb{R}$ and its $C^2$ inverse
     $\psi_b : \mathbb{R} \to (-b, b)$ satisfying $\psi_b' = \sigma_b \circ \psi_b$ and
     $\psi_b'' = C_b' \circ \psi_b$.
   - Construction of a continuous strong Dikin–Langevin solution `boxDikinLangevinProcess` on the
     canonical $d$-dimensional Wiener space for any separable $C^2$ potential, instantiating
     Theorem 1 on general $d$-dimensional boxes and on the paper's 10-dimensional anisotropic
     Gaussian and nonconvex multimodal problems.

4. **Metropolis-Adjusted Sampler & Interacting Nonconvex Optimizer (`MetropolisSampler.lean`)**:
   - Regularized Dikin covariance $C_\varepsilon(x) = (\nabla^2 J(x) + \varepsilon I_d)^{-1}$, exact
     matrix divergence $\nabla \cdot C_\varepsilon(x)$, Euler–Maruyama proposal mean $\mu_h(x)$,
     proof that the proposal does not reduce to the Dikin random walk when $f$ is constant
     (Remark 2), Gaussian proposal density $q_h(y \mid x) > 0$, detailed balance, stationary
     invariance of $\rho$, $\rho$-irreducibility, positive out-of-domain rejection probability,
     randomized step-size mixture invariance, and Cholesky covariance and log-determinant
     identities (Algorithm 1 and Remark 3).
   - Annealed Dikin–Langevin proposal, zero-temperature deterministic barrier-descent limit,
     Boltzmann ensemble weights $w_k^{(n)}$, and elitist resampling preserving feasibility and the
     ensemble minimum objective value (Section 3.3 and Algorithm 2).

5. **Section 4 Analytical Benchmarks & Repaired Landscape Analysis (`Applications.lean`)**:
   - Unit-ball truncated Gaussian normalizing constant $Z_1$ and expected Euclidean norm
     $\mathbb{E}[\|x\|]$ in terms of the upper incomplete Gamma function $\Gamma(s, x)$, together
     with the unit-ball barrier gradient, Hessian, exact inverse Hessian $C(x)$, and matrix
     divergence $\nabla \cdot C(x)$ (Section 4.1).
   - Logarithmically spaced 10D box half-widths $b_i = 10^{-2i/9}$ from $b_1 = 1$ to
     $b_{10} = 0.01$ and the running second-moment estimator $\bar{m}_t$ (Section 4.2).
   - Analysis of the 10D nonconvex multimodal objective
     $f(x) = \sum_{i=1}^{10} (x_i^2 - \cos(6\pi x_i^2))$ on $[-1, 1]^{10}$, its unique global
     minimizer at $x = 0$ with $f(0) = -10$, its stationary points and shifted local extrema, the
     monotone three-phase annealing schedule $1/\beta_k$, and the nested inner and outer escape
     basins (Section 4.3).
   - Note on empirical figures and tables: the numerical simulation plots and empirical diagnostic
     summary tables in Section 4 (Figures 1–3 and Tables 1–2) report finite-sample Monte Carlo runs;
     all analytical formulas, barrier derivatives, estimator definitions, objective landscapes, and
     cooling schedules underlying those experiments are formalized in `Applications.lean` and
     `BoxSolution.lean`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 | `Papers/arxiv_2510_04582/PolyhedronBarrier.lean` | `Polyhedron`, `Polyhedron.carrier`, `Polyhedron.exists_isMinOn_carrier`, `Polyhedron.boltzmannPartition`, `Polyhedron.boltzmannDensity`, `Polyhedron.integral_boltzmannDensity_eq_one` |
| Section 2.1 | `Papers/arxiv_2510_04582/PolyhedronBarrier.lean`, `Papers/arxiv_2510_04582/MetropolisSampler.lean` | `metropolisAcceptance`, `metropolis_detailed_balance`, `Polyhedron.logBarrier`, `Polyhedron.barrierHessian`, `Polyhedron.dikinCovariance`, `Polyhedron.dikinEllipsoid_subset_carrier` |
| Section 2.2 | `Papers/arxiv_2510_04582/PolyhedronBarrier.lean` | `Polyhedron.relaxationPotential`, `Polyhedron.sum_fderiv_dikinCovariance_eq_dikinDivergence`, `Polyhedron.sum_fderiv_dikinCovariance_mul_exp_eq` |
| Section 3.1 | `Papers/arxiv_2510_04582/DikinLangevinSDE.lean`, `Papers/arxiv_2510_04582/BoxSolution.lean` | `Polyhedron.IsDikinLangevinSolution`, `Polyhedron.IsDikinLangevinSolution.boundaryHittingTime_eq_top_ae`, `Polyhedron.IsDikinLangevinSolution.measure_forall_mem_strictInterior_eq_one`, `isDikinLangevinSolution_boxDikinLangevinProcess`, `exists_isDikinLangevinSolution_boxPolyhedron` |
| Section 3.2 | `Papers/arxiv_2510_04582/MetropolisSampler.lean` | `Polyhedron.regDikinCovariance`, `Polyhedron.regDikinDivergence`, `Polyhedron.mdlMean`, `exists_mdlMean_const_ne_self`, `Polyhedron.mdlAcceptance_detailed_balance`, `Polyhedron.mdl_stationary_invariance`, `Polyhedron.mdl_irreducible`, `Polyhedron.randomizedMdl_detailed_balance`, `Polyhedron.log_det_regDikinCovariance_of_cholesky` |
| Section 3.3 | `Papers/arxiv_2510_04582/MetropolisSampler.lean` | `Polyhedron.annealedProposal`, `Polyhedron.annealedStep_mem_carrier`, `Polyhedron.tendsto_annealedProposal_zero_temp`, `ensembleWeight`, `isMaxOn_ensembleWeight_iff_isMinOn_obj`, `elitistResample`, `ciInf_obj_elitistResample_eq` |
| Section 4.1 (Unit Ball Constraint) | `Papers/arxiv_2510_04582/Applications.lean` | `unitBallRadialZ1_eq_incompleteGamma`, `unitBallExpectedNorm_eq_incompleteGamma`, `hasFDerivAt_unitBallBarrierGrad`, `unitBallCovariance_mul_unitBallBarrierHessian`, `unitBallPrintedCovariance_mul_hessian_ne_one`, `sum_fderiv_unitBallCovariance_eq_unitBallDivergence` |
| Section 4.2 (Metropolis-Adjusted Samplers) | `Papers/arxiv_2510_04582/Applications.lean`, `Papers/arxiv_2510_04582/BoxSolution.lean` | `anisotropicBoxWidth`, `strictAnti_anisotropicBoxWidth`, `anisotropicGaussianPotential10D`, `exists_isDikinLangevinSolution_anisotropicBox10D`, `runningSqNormEstimator` |
| Section 4.3 | `Papers/arxiv_2510_04582/Applications.lean`, `Papers/arxiv_2510_04582/BoxSolution.lean` | `multimodalCoord1D`, `multimodalPotential10D`, `exists_isDikinLangevinSolution_multimodal10D`, `multimodalPotential10D_gt_neg_ten_of_ne_zero`, `deriv_multimodalCoord1D_eq_zero_iff`, `shiftedLocalMin_properties`, `shiftedLocalMax_properties`, `antitone_annealingInvBeta`, `innerEscapeBasin_subset_outerEscapeBasin` |
| Appendix A | `Papers/arxiv_2510_04582/PolyhedronBarrier.lean`, `Papers/arxiv_2510_04582/DikinLangevinSDE.lean` | `Polyhedron.posDef_barrierHessianLowerBound`, `Polyhedron.quadForm_dikinCovariance_le_slack_sq`, `Polyhedron.abs_bilinear_dikinCovariance_le_slack_mul_slack`, `Polyhedron.norm_dikinSqrt_mulVec_le_slack`, `Polyhedron.abs_inner_dikinCovariance_grad_le`, `Polyhedron.abs_inner_dikinDivergence_le`, `Polyhedron.IsDikinLangevinSolution.stoppedProcess_log_slack_isMultiLocalItoProcess`, `Polyhedron.IsDikinLangevinSolution.stoppedProcess_slack_ae_eq_exp` |
