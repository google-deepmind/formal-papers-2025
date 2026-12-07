# A Nonlinear Instability Result to the Navier-Stokes Equations with Navier Slip Boundary Conditions (`arXiv:2512.23946v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tien-Tai Nguyen, *A nonlinear instability result to the Navier-Stokes equations with Navier slip boundary conditions* (`arXiv:2512.23946v2`).

## Source & Attribution

- **Title**: A nonlinear instability result to the Navier-Stokes equations with Navier slip boundary conditions
- **Author / Creator**: Tien-Tai Nguyen
- **Preprint**: `arXiv:2512.23946v2` (<https://arxiv.org/abs/2512.23946>, `math.AP`, 2026)
- **Source License**: CC0 1.0 Universal (Public Domain Dedication), <https://creativecommons.org/publicdomain/zero/1.0/> (legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>), provided without warranties (see Section 4(b) of the legal code).
- **Adaptation & Non-Endorsement Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying mathematical documentation adapted from `arXiv:2512.23946v2`. No endorsement by the original author is implied.

## Formalization Scope

- Covers every compiled definition, proposition, theorem, and proof in `Navier-revision.tex` (`arXiv:2512.23946v2`), building on 2D periodic Navier-slip global well-posedness `PaperLib.NavierSlip.clopeauMikelicRobert_periodic_navierSlip_globalWellPosedness` in [`PaperLib/Analysis/PDE/NavierSlip/WellPosedness.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/NavierSlip/WellPosedness.lean) (Clopeau–Mikelić–Robert 1998; Kelliher 2006) and the small-data $H^2$ a priori estimate `PaperLib.NavierSlip.dingLiXin_navierSlip_h2_apriori_estimate` (Ding–Li–Xin, *J. Math. Fluid Mech.* **20** (2018), no. 2, 603–629, Proposition 4.1) proved in [`PaperLib/Analysis/PDE/NavierSlip/H2AprioriEstimate.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/NavierSlip/H2AprioriEstimate.lean).
- Targeted clarifications and sharp repairs required by local statements in `Navier-revision.tex` (`arXiv:2512.23946v2`)—including the viscous signs in Eq. (2.5) and Section 4.1 (line 518), the fixed-period gap $\mu_c(1/L, \Xi) < \mu_c(\Xi)$ in Eq. (1.3), the horizontal zero-mean hypothesis in Proposition 4.1 (Eq. (4.8)), and the constant/indexing corrections in Section 4.3—are documented collegially with explicit Lean counterexamples and sharp theorems in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2512_23946/SobolevSpaces.lean`](Papers/arxiv_2512_23946/SobolevSpaces.lean): Canonical 1D Sobolev spaces $\tilde{H}^1((-1, 1))$, $\tilde{H}^2((-1, 1))$, and $H^4((-1, 1))$ built directly on `TauCeti.W1p` and `TauCeti.Wkp`, with continuous representatives, Poincaré inequality, `H2ZeroSlab ≃L[ℝ] L2Slab1D`, and `H4Slab.exists_of_deriv2_eq_wkp2`.
- [`Papers/arxiv_2512_23946/Defs.lean`](Papers/arxiv_2512_23946/Defs.lean): Horizontal-periodic 2D channel $\Omega = 2\pi L \mathbb{T} \times (-1, 1)$, nonlinear and linearized incompressible Navier–Stokes systems with Navier-slip boundary conditions (Eqs. (2.1)–(2.2), Eq. (2.3)), normal-mode ansatz and equivalence between the coupled ODE system (Eqs. (2.5)–(2.6)) and the fourth-order eigenvalue problem (Eqs. (2.7)–(2.8)), and printed-sign counterexamples.
- [`Papers/arxiv_2512_23946/CriticalViscosity.lean`](Papers/arxiv_2512_23946/CriticalViscosity.lean): Proposition 2.1(1) & (3), including the explicit hyperbolic formula and variational maximization for the $k$-dependent critical viscosity $\mu_c(k, \Xi)$ (Eq. (2.9)), and the $k = 0$ variational characterization and quadratic/cubic extremal attainment for $\mu_c(\Xi)$ (Eq. (2.11)) on the sharp domain $\xi_- \ge 0 \lor \xi_+ \ge 0$.
- [`Papers/arxiv_2512_23946/CriticalViscosityLimits.lean`](Papers/arxiv_2512_23946/CriticalViscosityLimits.lean): Proposition 2.1(2) (Eq. (2.10)), proving strict antitonicity of $k \mapsto \mu_c(k, \Xi)$ on $(0, \infty)$ for $\xi_- > 0 \lor \xi_+ > 0$, high-wavenumber decay $\lim_{k \to +\infty} \mu_c(k, \Xi) = 0$, long-wave limit $\lim_{k \to 0^+} \mu_c(k, \Xi) = \mu_c(\Xi)$, $\sup_{k > 0} \mu_c(k, \Xi) = \mu_c(\Xi)$, and the strict fixed-period gap $\mu_c(k, \Xi) < \mu_c(\Xi)$ (`muCritK_lt_muCrit`).
- [`Papers/arxiv_2512_23946/BilinearOperator.lean`](Papers/arxiv_2512_23946/BilinearOperator.lean): Proposition 3.1(i)–(ii) and Proposition 3.2(1), formalizing $\mathcal{B}_k$ and the shifted coercive bilinear form $\mathcal{B}_\nu = -\mathcal{B}_k + \nu Q_k$ (Eq. (3.3)), coercivity and boundedness on $\tilde{H}^2((-1, 1))$ for $\nu \ge \mathrm{shiftedBilinearShift}\,\mu\,\Xi$, symmetry and positivity of $Q_k\phi = -\phi'' + k^2\phi$, and weak-strong integration by parts for $Y_\nu\phi = \nu(k^2\phi - \phi'') + \mu(\phi^{(4)} - 2k^2\phi'' + k^4\phi)$.
- [`Papers/arxiv_2512_23946/HilbertSlabs.lean`](Papers/arxiv_2512_23946/HilbertSlabs.lean): Hilbert-space wrappers `H2ZeroHilbert` and `H1ZeroHilbert`, compact dense-range embedding `embeddingH2ToH1`, and infinite-dimensionality `not_finiteDimensional_H1ZeroHilbert`.
- [`Papers/arxiv_2512_23946/ShiftedOperator.lean`](Papers/arxiv_2512_23946/ShiftedOperator.lean): Proposition 3.1(ii) Riesz representation (`opYnuOp`, `existsUnique_opYnu_riesz`), weak Lax–Milgram solvability (`exists_shiftedBilinearForm_sol`), and Proposition 3.2(2) compact self-adjoint shifted resolvent operator (`shiftedResolventOp`, `isCompactOperator_shiftedResolventOp`, `isSymmetric_shiftedResolventOp`).
- [`Papers/arxiv_2512_23946/ShiftedOperatorPrimitives.lean`](Papers/arxiv_2512_23946/ShiftedOperatorPrimitives.lean): Double primitives in $W^{2,2}((-1, 1))$, orthogonal-complement projection onto $\mathrm{span}\{1, x\}$, boundary recovery, and uniqueness (`opYnu_h4_sol_uniq`).
- [`Papers/arxiv_2512_23946/ShiftedOperatorRegularity.lean`](Papers/arxiv_2512_23946/ShiftedOperatorRegularity.lean): Proposition 3.1(iii) unique $L^2((-1, 1)) \to H^4((-1, 1))$ solvability of $Y_\nu \phi = f$ under Eq. (2.8) (`existsUnique_opYnu_h4_sol`, `exists_nu_threshold_opYnu_h4_sol`).
- [`Papers/arxiv_2512_23946/LinearInstability.lean`](Papers/arxiv_2512_23946/LinearInstability.lean): Theorem 2.1 and Proposition 3.3, constructing the descending orthonormal $H^4((-1, 1))$ eigenmode sequence with $\lambda_n(k) \to -\infty$ (`exists_spectral_eigenmodes`), proving subcritical positivity $\lambda_0(k) > 0$, establishing the Rayleigh–Ritz maximum characterization of $\lambda_0(k)$ (`isMaxOn_fourthOrderRayleighQuotient`), proving the sharp multiplicity bound $1 \le M \le 2$ (`not_exists_three_pos_eigenmodes`, `not_pos_lamSeq_two`), and concluding finite positive normal-mode spectrum (`thmSpectral_finite_pos_eigenmodes`).
- [`Papers/arxiv_2512_23946/SharpGrowthRate.lean`](Papers/arxiv_2512_23946/SharpGrowthRate.lean): Proposition 4.1 (Eq. (4.8)), proving attainment of $\Lambda = \max_{k \in L^{-1}\mathbb{Z} \setminus \{0\}} \lambda_1(k)$ (Eq. (4.1)) and the modewise Parseval energy inequality (`modewise_slab_energy_le`, `complex_modewise_slab_energy_le`, `propSharpGrowthRate`, `propSharpGrowthRate_periodicCell`) under `NavierSlip.HasZeroHorizMean`, together with the constant-shear counterexample (`counterexample_constant_shear_growth_rate`).
- [`Papers/arxiv_2512_23946/NonlinearBootstrap.lean`](Papers/arxiv_2512_23946/NonlinearBootstrap.lean): Section 4.1–4.3 nonlinear bootstrap and escape-time analysis, formalizing the mode envelope $F_N(t) = \sum_{j=0}^{N-1} |c_j| e^{\lambda_j t}$, existence, divergence $\lim_{\delta \to 0^+} T^\delta = +\infty$, and logarithmic upper bound $T^\delta = O(|\log \delta|)$ of the escape time $\delta F_N(T^\delta) = \varepsilon_0$ (`tendsto_escapeTime_nhdsGT`, `escapeTime_le_const_mul_abs_log`), Grönwall difference bounds (`gronwall_difference_bound_Ioo`), and exit-time comparison and $L^2$ separation (`bootstrap_exit_time_and_separation`).
- [`Papers/arxiv_2512_23946/ChannelModeEstimates.lean`](Papers/arxiv_2512_23946/ChannelModeEstimates.lean): Domain bridges between `Defs.lean` and `NavierSlip`, dominant normal-mode extraction (`exists_dominant_eigenmode`), joint space-time $C^2$/$C^1$ regularity of normal modes, running-supremum continuity, and $H^2$-to-$L^2$ trajectory continuity.
- [`Papers/arxiv_2512_23946/DifferenceEnergy.lean`](Papers/arxiv_2512_23946/DifferenceEnergy.lean): Convective self-orthogonality on the periodic cell and the instantaneous $L^2$ difference-energy differential inequality (`difference_energy_deriv_le`, Section 4.2, lines 602–630).
- [`Papers/arxiv_2512_23946/NonlinearInstability.lean`](Papers/arxiv_2512_23946/NonlinearInstability.lean): End-to-end two-solution PDE proof of Theorem 2.2 (`nonlinear_instability_of_lt_muCritK`, `nonlinear_instability_of_lt_muCrit`) with $T^\delta = O(|\log \delta|)$, combining the global periodic Navier–slip solution, the Ding–Li–Xin $H^2$ a priori bound, odd-even zero-horizontal-mean invariance, the sharp growth-rate inequality, and the difference-energy Grönwall bootstrap.
- [Formalization Notes](#formalization-notes): Mathematical clarifications and sharp repairs in `arXiv:2512.23946v2`.

## Formalization Notes

This section records specific mathematical discrepancies and subtle points identified in the compiled LaTeX source `Navier-revision.tex` (`arXiv:2512.23946v2`, Tien-Tai Nguyen, *A nonlinear instability result to the Navier-Stokes equations with Navier slip boundary conditions*), together with the sharp repaired statements formalized in `Papers/arxiv_2512_23946/`.

---

### 1. Viscosity Sign in the Normal-Mode Momentum Equations (Eq. (2.5), lines 202–208, and Section 4.1, line 518)

- **Compiled statement (`arXiv:2512.23946v2`, Section 2, Eq. (2.5), lines 204–205; Section 4.1, line 518)**:
  $$\lambda\psi - k\pi - \mu(k^2\psi - \psi'') = 0, \qquad \lambda\phi + \pi' - \mu(k^2\phi - \phi'') = 0,$$
  and $\pi_n = \frac{1}{k}(\lambda_n \psi_n - \mu(k_0^2 \psi_n - \psi_n''))$ on line 518.
- **Discrepancy**: Substituting the normal-mode ansatz $u_1(t, x_1, x_2) = e^{\lambda t}\sin(k x_1)\psi(x_2)$, $u_2(t, x_1, x_2) = e^{\lambda t}\cos(k x_1)\phi(x_2)$ (Eq. (2.4)) into the linearized momentum equation $\partial_t u + \nabla q - \mu \Delta u = 0$ (Eq. (2.3), line 186) yields $-\Delta u_1 = (k^2 \psi - \psi'') e^{\lambda t} \sin(k x_1)$ and $-\Delta u_2 = (k^2 \phi - \phi'') e^{\lambda t} \cos(k x_1)$, which enter with a **plus** sign $+\mu(k^2\psi - \psi'')$ and $+\mu(k^2\phi - \phi'')$. With the printed minus sign, eliminating $\pi$ and $\psi$ produces $-\mu(\phi^{(4)} - 2k^2\phi'' + k^4\phi)$ rather than $+\mu(\phi^{(4)} - 2k^2\phi'' + k^4\phi)$ in Eq. (2.7) (line 216). (Formalized refutations `not_isPrintedNormalModeSystemSol_of_fourthOrder_ne_zero` and `counterexample_printedNormalModeSystem` in `Papers/arxiv_2512_23946/Defs.lean`.)
- **Sharp repair**: Replace $-\mu(k^2\psi - \psi'')$ and $-\mu(k^2\phi - \phi'')$ by $+\mu(k^2\psi - \psi'')$ and $+\mu(k^2\phi - \phi'')$ in `IsNormalModeSystemSol` and `pressureProfileOfVertical`, under which `isNormalModeSystemSol_of_isFourthOrderEigenSol` in `Papers/arxiv_2512_23946/Defs.lean` establishes exact equivalence with Eqs. (2.7)–(2.8) for every $k \ne 0$ (and `isLinearizedNavierSlipSlab_normalMode` verifies the 2D linearized PDE).

---

### 2. Fixed-Period Supremum Eq. (1.3) vs. Long-Wave Limit Eq. (2.10) (Section 1.2, line 149, and Section 4.1, lines 502–505)

- **Compiled statement (`arXiv:2512.23946v2`, Eq. (1.3), line 149, and Section 4.1, lines 502–505)**:
  $$\mu < \mu_c(\Xi) = \sup_{k \in L^{-1}\mathbb{Z} \setminus \{0\}} \mu_c(k, \Xi),$$
  and for any $\mu \in (0, \mu_c(\Xi))$ it is claimed at fixed period $L$ that there exists $k_c \in L^{-1}\mathbb{Z}\setminus\{0\}$ with $\mu < \mu_c(k, \Xi)$ for $|k| < |k_c|$.
- **Discrepancy**: Because $k \mapsto \mu_c(k, \Xi)$ is strictly decreasing on $(0, \infty)$ when $\xi_- > 0 \lor \xi_+ > 0$ (`strictAntiOn_muCritK`) with $\lim_{k \to 0^+} \mu_c(k, \Xi) = \sup_{k > 0} \mu_c(k, \Xi) = \mu_c(\Xi)$ (`tendsto_muCritK_nhdsGT`, `sSup_muCritK_eq_muCrit`), at every fixed $L > 0$ the discrete lattice supremum is strictly smaller than $\mu_c(\Xi)$:
  $$\sup_{k \in L^{-1}\mathbb{Z} \setminus \{0\}} \mu_c(k, \Xi) = \mu_c(1/L, \Xi) < \mu_c(\Xi)$$
  (`muCritK_lt_muCrit` in `Papers/arxiv_2512_23946/CriticalViscosityLimits.lean`). Consequently, for any fixed $L > 0$ and any $\mu \in (\mu_c(1/L, \Xi), \mu_c(\Xi))$, no wavenumber $k \in L^{-1}\mathbb{Z}\setminus\{0\}$ satisfies $\mu < \mu_c(k, \Xi)$.
- **Sharp repair**: Either treat $L > 0$ as a fixed slab period and assume the sharper condition $0 < \mu < \mu_c(1/L, \Xi)$ (`nonlinear_instability_of_lt_muCritK`), or assume $0 < \mu < \mu_c(\Xi)$ and choose $L > 0$ sufficiently large via `tendsto_muCritK_nhdsGT` so that $\mu < \mu_c(1/L, \Xi)$ (`nonlinear_instability_of_lt_muCrit` in `Papers/arxiv_2512_23946/NonlinearInstability.lean`).

---

### 3. Zero-Horizontal-Mean Condition in the Sharp Growth-Rate Inequality (Proposition 4.1, Eq. (4.8), lines 593–600)

- **Compiled statement (`arXiv:2512.23946v2`, Section 4.2, Proposition 4.1, Eq. (4.8), lines 593–600)**:
  For every $\mathbf{w} = (w_1, w_2) \in H_\sigma^1(\Omega) \cap H^2(\Omega)$,
  $$-\mu \int_\Omega |\nabla \mathbf{w}|^2\,dx + \xi_+ \int_{2\pi L\mathbb{T}} |w_1(x_1, 1)|^2\,dx_1 + \xi_- \int_{2\pi L\mathbb{T}} |w_1(x_1, -1)|^2\,dx_1 \le \Lambda \int_\Omega |\mathbf{w}|^2\,dx,$$
  where $\Lambda = \max_{k \in L^{-1}\mathbb{Z} \setminus \{0\}} \lambda_1(k)$ (Eq. (4.1), line 508).
- **Discrepancy & Counterexample**: The horizontal Fourier mode $k = 0$ is excluded from $\Lambda$, so the $x_1$-independent shear flow $\mathbf{w}(x_1, x_2) = (1, 0)$ satisfies $\mathrm{div}\,\mathbf{w} = 0$, $w_2(\cdot, \pm 1) = 0$, $\nabla\mathbf{w} = 0$, $\int_\Omega |\mathbf{w}|^2\,dx = 4\pi L$, and boundary integral $2\pi L(\xi_+ + \xi_-)$, making the inequality read $\xi_+ + \xi_- \le 2\Lambda$, which fails whenever $2\Lambda < \xi_+ + \xi_-$ (for instance, for large $L$ or $\mu$ close to $\mu_c(\Xi)$). This counterexample is formalized in `counterexample_constant_shear_growth_rate` (`Papers/arxiv_2512_23946/SharpGrowthRate.lean`).
- **Sharp repair**: Restricting to divergence-free vector fields with zero horizontal mean $\int_0^{2\pi L} w_1(x_1, x_2)\,dx_1 = 0$ (which is preserved along the odd-even symmetric perturbations of Section 4 via `NavierSlip.hasZeroHorizMean_of_isGlobalPeriodicNavierSlipSolution`), Plancherel decomposition across $k \in L^{-1}\mathbb{Z} \setminus \{0\}$ yields the sharp inequality `modewise_slab_energy_le`, `complex_modewise_slab_energy_le`, `propSharpGrowthRate`, and `propSharpGrowthRate_periodicCell` (`Papers/arxiv_2512_23946/SharpGrowthRate.lean`). (Note also that `propSharpGrowthRate` uses $C^2$ regularity on an open neighborhood of $\overline{\Omega}$, which suffices for the downstream nonlinear instability proof on classical solutions.)

---

### 4. Constant Label and Mode Indexing in the Bootstrap Estimate (Section 4.3, lines 637 and 645)

- **Compiled statement (`arXiv:2512.23946v2`, Section 4.3, lines 637 and 645)**:
  Line 637 writes $\varepsilon_0 = \delta \sum_{j=1}^N |\mathsf{c}_j| e^{\lambda_j T^\delta} \le C_4 \delta |\mathsf{c}_N| e^{\lambda_N T^\delta}$ while Eq. (4.2) (line 533) orders $\lambda_1 > \lambda_2 > \dots > \lambda_N$, and line 645 displays $\|u^\delta, \widetilde{u}^\delta(T^\delta)\|_{H^2} \le 2C_3 \delta F_N(T^\delta) = 2C_2 \varepsilon_0$ when applying Eq. (4.6) (line 570).
- **Clarification & Sharp formalization**: On line 645, Eq. (4.6) (line 570) provides the leading constant $2C_2$ (not $2C_3$), matching $2C_2 \varepsilon_0 < C_1 \delta_0$; on line 637, bounding $F_N(t) \le C_4 |\mathsf{c}_{N-1}| e^{\lambda_{N-1} t}$ requires $\lambda_j \le \lambda_{N-1}$ for all $j < N$ (or keeping the dominant mode $N = 1$, as in `NonlinearInstability.lean`). Both `modeEnvelope_le_top_mode` and `bootstrap_exit_time_and_separation` (`Papers/arxiv_2512_23946/NonlinearBootstrap.lean`) formalize the exact bounds.
