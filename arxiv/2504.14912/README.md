# Formalization of *Dynamics of pulsating swarmalators on a ring* (`arXiv:2504.14912v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to `main_v2-arxiv.tex` (`arXiv:2504.14912v1`).

1. **Section III.B.1, line 236 (Eigenvalues of $\mathbf{A}_1$)**:
   - *Source statement*: States that $\mathbf{A}_1$ has eigenvalues $0$ and $1$ with multiplicities $1$ and $N - 1$.
   - *Discrepancy & repair*: Since $\mathbf{A}_1 = \frac{1}{N}\mathbf{1}\mathbf{1}^T + I$, its characteristic polynomial is $\chi_{\mathbf{A}_1}(X) = (X - 2)(X - 1)^{N - 1}$, so its eigenvalues are $2$ (multiplicity $1$) and $1$ (multiplicity $N - 1$), with $\det(\mathbf{A}_1) = 2 \ne 0$. (The subsequent identity $\mathbf{A}_0 - \mathbf{A}_1 = -2I$ on line 243 and the eigenvalues of $M_{s\pi}$ are unaffected.)
   - *Formalization*: `Papers.arxiv_2504_14912.charpoly_matA1`, `Papers.arxiv_2504_14912.det_matA1`, and `Papers.arxiv_2504_14912.eval_zero_charpoly_matA1_ne_zero` in `Papers/arxiv_2504_14912/StaticPiStability.lean`.

2. **Section III.B.2, Table I, row $N = 4$, line 331 (Multiplicities of $M_{spw}$ at $N = 4$)**:
   - *Source statement*: Lists the eigenvalues and multiplicities of $M_{spw}$ at $K = 0$ for $N = 4$ as $(0, 6), (-J/2, 2)$.
   - *Discrepancy & repair*: For $N = 4$, the characteristic polynomial is $\chi_{M_{spw}}(X) = X^5 (X + J/2)(X + J/4)^2$, so the eigenvalues and multiplicities are $(0, 5), (-J/2, 1), (-J/4, 2)$, matching the general $N \ge 3$ formula $X^{N+1}(X + J/2)^{N-3}(X + J/4)^2$. The stability condition $J > 0$ is unaffected.
   - *Formalization*: `Papers.arxiv_2504_14912.charpoly_staticPhaseWaveJacobian_four` and `Papers.arxiv_2504_14912.charpoly_staticPhaseWaveJacobian_four_ne_table1` in `Papers/arxiv_2504_14912/StaticPhaseWave.lean`.

3. **Section III.B.6, Table II, row $N = 3$, line 513 (Sign of nonzero eigenvalue at $N = 3$)**:
   - *Source statement*: Lists the eigenvalues and multiplicities of the $\theta$-antiphase Jacobian at $J = 0$ for $N = 3$ as $(0, 3), (-2K/3, 1), (+K/3, 2)$.
   - *Discrepancy & repair*: For $N = 3$, the characteristic polynomial is $X^3 (X + 2K/3)(X + K/3)^2$, so the nonzero eigenvalues are $-2K/3$ (multiplicity $1$) and $-K/3$ (multiplicity $2$), matching the stability condition $K > 0$ stated in the accompanying prose (line 496).
   - *Formalization*: `Papers.arxiv_2504_14912.charpoly_thetaAntiphaseJacobian_three` and `Papers.arxiv_2504_14912.not_isRoot_charpoly_thetaAntiphaseJacobian_three` in `Papers/arxiv_2504_14912/ThetaAntiphaseSpectrum.lean`.

4. **Section III.B.3, lines 393–415 (Continuum static async Fourier normalization)**:
   - *Source statement*: Expands $\gamma(x, \theta, t)$ with 2D Fourier prefactor $\frac{1}{2\pi}$ (line 393) and identifies $W_+^1 = \alpha_{1,1}(t)$ (line 397), yielding the matrix $M_{\mathrm{async}}$ (lines 404–410) with eigenvalues $0, \frac{J}{8\pi}, \frac{J+K}{8\pi}$ (line 411).
   - *Discrepancy & repair*: Projecting Eq. (39) (line 385) onto the unnormalized order-parameter functionals $W_\pm^1 = \iint e^{i(x' \pm \theta')}\gamma\,dx'\,d\theta'$ and $R_x^1 = \iint e^{i x'}\gamma\,dx'\,d\theta'$ yields coefficients $\frac{J}{4} + \frac{K}{8}, \frac{K}{8}, \frac{K}{4}$ and eigenvalues $0, \frac{J}{4}, \frac{J+K}{4}$. Thus the true Fourier-projected PDE Jacobian equals $2\pi M_{\mathrm{async}}$; since $2\pi > 0$, both matrices share the exact linear stability region $J < 0 \land K < -J$. (Additionally, Eq. (30) on line 348 omits the minus sign from $R(\theta) = -\sin\theta$, and Eq. (38) on line 381 prints $\partial_x v_1^\theta$ for $\partial_\theta v_1^\theta$; both are restored consistently with Eq. (34) and Eq. (39).)
   - *Formalization*: `Papers.arxiv_2504_14912.asyncContinuityJacobian`, `Papers.arxiv_2504_14912.perturbedOrder_linearizedContinuityRhs_eq_mulVec`, `Papers.arxiv_2504_14912.asyncContinuityJacobian_eq_two_pi_smul`, `Papers.arxiv_2504_14912.not_isRoot_charpoly_asyncJacobian_quarter`, `Papers.arxiv_2504_14912.asyncContinuityJacobian_stable_iff`, and `Papers.arxiv_2504_14912.asyncJacobian_stable_iff` in `Papers/arxiv_2504_14912/ContinuumStates.lean`.

5. **Section III.B.4, Eq. (47), lines 439–448 ($x$-antiphase dipole moments $I_{p,q}$)**:
   - *Source statement*: Line 446 restates $I_{p,q} = \int P_{p,q}(\theta)\,d\theta$ in prose after expanding $\int (1 + \cos\theta') P_{p,q}(\theta')\,d\theta'$ into $1 + I_{p,q}$ in lines 439–444.
   - *Discrepancy & repair*: For normalized probability densities $P_{p,q}$, $\int P_{p,q}(\theta)\,d\theta = 1$, which would reduce Eq. (47) to $2p - 2q = 0$ ($p = q$) and rule out asymmetric states ($p \ne q$, line 431). Defining $I_p = \int_\pi^{2\pi} \cos\theta'\,P_p(\theta')\,d\theta'$ and $I_q = \int_0^\pi \cos\theta'\,P_q(\theta')\,d\theta'$ matches lines 439–444 and admits both symmetric ($p = q = 1/2$) and asymmetric ($p = 3/5 \ne 2/5 = q$) equilibria.
   - *Formalization*: `Papers.arxiv_2504_14912.xAntiphaseMomentP`, `Papers.arxiv_2504_14912.xAntiphaseMomentQ`, `Papers.arxiv_2504_14912.asymmetricAntiphase_equilibrium`, and `Papers.arxiv_2504_14912.xAntiphase_prose_moment_ne_asymmetric` in `Papers/arxiv_2504_14912/XAntiphase.lean`.

## Source & Attribution

- **Title**: *Dynamics of pulsating swarmalators on a ring*
- **Author(s)**: Samali Ghosh, Kevin O'Keeffe, Gourab Kumar Sar, Dibakar Ghosh
- **Copyright**: Copyright © 2025 Samali Ghosh, Kevin O'Keeffe, Gourab Kumar Sar, Dibakar Ghosh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.14912 (`arXiv:2504.14912v1`); arXiv nlin.AO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the analytical results in Samali Ghosh, Kevin O'Keeffe, Gourab Kumar Sar, and Dibakar Ghosh, *Dynamics of pulsating swarmalators on a ring* (`arXiv:2504.14912v1`). All declarations live inside `namespace Papers.arxiv_2504_14912` and compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Covered Mathematical Content

- **Model & Order Parameters (Section II, Eqs. (1)–(15))**: Winfree pulse $P(\theta) = 1 + \cos \theta$ and response $R(\theta) = -\sin \theta$, finite-$N$ equations of motion, complex order parameters $R_x, R_\theta, W_\pm, R_{2x}, R_{2\theta}$ and their moduli, polar order-parameter reformulation, and sum/difference coordinates $(\xi_i, \eta_i) = (x_i + \theta_i, x_i - \theta_i)$.
- **Static $\pi$ State (Sections III.A & III.B.1, Eqs. (16)–(24))**: Two-cluster $\pi$-separated configuration, exact order parameters ($r_x = r_\theta = 0$, $S_\pm = 1$, $r_{2x} = r_{2\theta} = 1$), equilibrium condition, $2N \times 2N$ Jacobian $M_{s\pi}$ via Fréchet differentiation, characteristic polynomial $\chi_{M_{s\pi}}(X) = X(X+J)^{N-1}(X+K)^N$, and linear stability criterion $J > 0 \land K > 0$.
- **Static Phase Wave State (Sections III.A & III.B.2, Eqs. (25)–(28), Table I)**: Clockwise and counterclockwise phase waves $x_i = 2\pi i / N$, $\theta_i = \mp x_i + C$, exact order parameters ($r_x = r_\theta = 0$ for $N \ge 2$, $(S_+, S_-) = (1, 0)$ or $(0, 1)$ and $r_{2x} = r_{2\theta} = 0$ for $N \ge 3$), equilibrium condition $K = 0$, $2N \times 2N$ Jacobian $M_{spw}$, discrete Fourier diagonalization, exact characteristic polynomials for $N = 2, 3, 4$ and all $N \ge 5$, and linear stability criterion $J > 0$.
- **Continuum Static Async State (Sections III.A & III.B.3, Eqs. (29)–(43))**: Continuum velocity functionals on $[0, 2\pi]^2$, uniform async density $\rho_0 = 1/(4\pi^2)$, vanishing order parameters, linearized continuity equation $\dot{\gamma} + \rho_0 (\nabla \cdot v_1) = 0$, Fourier projection onto $(W_+^1, W_-^1, R_x^1)$ yielding `asyncContinuityJacobian` $= 2\pi M_{\mathrm{async}}$ with eigenvalues $0, \frac{J}{4}, \frac{J+K}{4}$, $2\pi$-rescaled $M_{\mathrm{async}}$ with eigenvalues $0, \frac{J}{8\pi}, \frac{J+K}{8\pi}$, and linear stability criterion $J < 0 \land K < -J$.
- **Continuum $x$-Antiphase Sync State (Sections III.A & III.B.4, Eqs. (44)–(48))**: Measure-theoretic velocity functionals for $\rho(x, \theta) = p\,\delta_0(x)P_p(\theta) + q\,\delta_\pi(x)P_q(\theta)$, order parameters $R_{2x} = 1$ and $R_x = p - q$, stationarity of the two spatial clusters $x \in \{0, \pi\}$, equilibrium characterization $p(1 + I_p) - q(1 + I_q) = 0$ (Eq. (47)), and explicit symmetric ($p = q = 1/2$) and asymmetric ($p = 3/5 \ne 2/5 = q$) equilibrium densities.
- **Finite-$N$ $\theta$-Antiphase Sync State (Sections III.A & III.B.6, Table II)**: Configuration $x_i = 2\pi(i+1)/N$ and $\theta_i \in \{0, \pi\}$ at $J = 0$, exact order parameters, $2N \times 2N$ Jacobians in $(x, \theta)$ and $(\xi, \eta)$ coordinates, characteristic polynomial $X^N \prod_i (X + C_i(N) K)$, closed-form $C_i(2m)$ for even $N = 2m$, strict positivity $C_i(N) > 0$ for all $N \ge 2$, linear stability criterion $K > 0$, and exact Table II spectra for $N \in \{2, 3, 4, 6, 8\}$.

Numerical Heun-method simulations, parameter-sweep plots (Figs. 1–7), and the analytically open stability problems noted by the authors for the $x$-antiphase and intermediate mixed states (Sections III.B.4–III.B.5 and IV) are outside the scope of deductive proof.

## Module Map

- `Papers/arxiv_2504_14912/Model.lean`: Winfree coupling functions, equations of motion, order parameters, and $(\xi, \eta)$ coordinates.
- `Papers/arxiv_2504_14912/StaticPi.lean`: Static $\pi$ configuration, order parameters, equilibrium criterion, and Jacobian $M_{s\pi}$.
- `Papers/arxiv_2504_14912/StaticPiStability.lean`: Spectra of $\mathbf{A}_0, \mathbf{A}_1$, block determinant identity, characteristic polynomial of $M_{s\pi}$, and stability threshold.
- `Papers/arxiv_2504_14912/StaticPhaseWave.lean`: Static phase wave configuration, order parameters, equilibrium at $K = 0$, Jacobian $M_{spw}$, Fourier diagonalization, and Table I spectra.
- `Papers/arxiv_2504_14912/ThetaAntiphase.lean`: Finite-$N$ $\theta$-antiphase configuration at $J = 0$, order parameters, $(x, \theta)$ and $(\xi, \eta)$ Jacobians, and characteristic polynomial.
- `Papers/arxiv_2504_14912/ThetaAntiphaseSpectrum.lean`: Even-$N$ closed-form coefficients $C_i(2m)$, positivity $C_i(N) > 0$, linear stability threshold $K > 0$, and Table II evaluations.
- `Papers/arxiv_2504_14912/ContinuumStates.lean`: Continuum velocity functionals, uniform static async state, linearized continuity equation, exact Fourier projection (`asyncContinuityJacobian`), $2\pi$ link to $M_{\mathrm{async}}$, and stability.
- `Papers/arxiv_2504_14912/XAntiphase.lean`: Measure-theoretic continuum $x$-antiphase state, order parameters, equilibrium condition (Eq. (47)), symmetric/asymmetric equilibria, and dipole moment counterexample.
- `## Formalization Notes`: Formalization notes and counterexamples for discrepancies in `arXiv:2504.14912v1`.
