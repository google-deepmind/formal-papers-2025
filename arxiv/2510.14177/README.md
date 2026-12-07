# Reconstruction of the Non-Linear Wave at a Buoy from Shoreline Data (`arXiv:2510.14177`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory in Bobrovnikov, Jones, Prasanna, Smith, Rybkin, and Pelinovsky, *Reconstruction of the non-linear wave at a buoy from shoreline data and applications to the tsunami inverse problem for piece-wise sloping bathymetry* (`arXiv:2510.14177v2`).

## Source & Attribution

- **Title**: *Reconstruction of the non-linear wave at a buoy from shoreline data and applications to the tsunami inverse problem for piece-wise sloping bathymetry*
- **Author(s)**: Oleksandr Bobrovnikov, Madison Jones, Shriya Prasanna, Josiah Smith, Alexei Rybkin, Efim Pelinovsky
- **Copyright**: Copyright © 2026 Oleksandr Bobrovnikov, Madison Jones, Shriya Prasanna, Josiah Smith, Alexei Rybkin, Efim Pelinovsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.14177 (`arXiv:2510.14177v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2510_14177` and are exported by `Papers/arxiv_2510_14177.lean`.

- **Formalized analytical content**: all analytical PDE formulations, coordinate scalings, Carrier–Greenspan hodograph linearizations, wave-breaking Jacobian characterizations, Fourier–Bessel modal decompositions, classical solution verification for both the first-order linearized hodograph system and the second-order forward hodograph wave IBVP, Appendix A asymptotic bounds and series-integral interchange justifications, exact Bessel reciprocal transfer-function non-vanishing on $\{\mathrm{Re}(s) > 0\}$, Lerch uniqueness, Bromwich and imaginary-axis (Fourier/iFFT) Laplace inversion, the complete 4-step virtual-buoy reconstruction algorithm, Hirota two-soliton Boussinesq theory and crest-trajectory event-time inversion, flat-bottom linear shallow water traveling-wave / Synolakis offshore inversion, and explicit non-degenerate intended-domain joint non-vacuity witnesses for every headline theorem.
- **Outside formal scope**: numerical discretizations, plots, least-squares soliton fitting experiments, and empirical runtime scaling measurements reported in Sections 2.1, 2.2, 3.2, and 4 (while the underlying analytical initial/boundary wave profiles, non-breaking bounds, and imaginary-axis contour shift justifying iFFT inversion are formally proved).

## Formalization Notes

### Nonlinear Derivative Order in Section 3.1, Eq. (29) (`arXiv:2510.14177v2`)

- **Compiled statement**: In Section 3.1, Eq. (29), the dimensionless classical Boussinesq equation is typeset as
  $$\partial_t^2 \eta = \partial_x^2 \eta + 6\,\partial_x(\eta^2) + \partial_x^4 \eta,$$
  with a first spatial derivative $\partial_x(\eta^2)$ rather than the second spatial derivative $\partial_x^2(\eta^2)$.
- **Mathematical reconciliation**: Under the paper's standing assumptions in Section 3, both the dimensional scaling transformation in Eq. (30) and Hirota's two-soliton solution in Eqs. (31)–(34) (with the two-soliton profile in Eq. (31) and phase parameters in Eq. (32), citing Hirota 1973) correspond to the classical Boussinesq equation
  $$\partial_t^2 \eta = \partial_x^2 \eta + 6\,\partial_x^2(\eta^2) + \partial_x^4 \eta.$$
  Because any Hirota two-soliton profile satisfies the equation with $6\,\partial_x^2(\eta^2)$ and decays to $0$ as $x \to \pm\infty$, satisfying the literal first-derivative print would force $\partial_x^2(\eta^2) = \partial_x(\eta^2)$ everywhere, implying $\eta(\cdot, 0) \equiv 0$, which contradicts strict positivity of $\partial_x \log \tau$ at $(0, 0)$.
- **Formal disproof and repair** (`Papers/arxiv_2510_14177/PiecewiseBathymetry.lean`, proved under standard Lean axioms):
  - `Papers.arxiv_2510_14177.not_solvesLiteralPrintedBoussinesq_boussinesqTwoSoliton`: proves that for every choice of admissible two-soliton parameters $q_1, q_2 > 0$, $\varepsilon_1^2 = \varepsilon_2^2 = 1$, $(q_1, \varepsilon_1) \neq (q_2, \varepsilon_2)$, and $t_1, t_2 \in \mathbb{R}$, Hirota's two-soliton field `boussinesqTwoSoliton` does not satisfy `SolvesLiteralPrintedBoussinesq`.
  - `Papers.arxiv_2510_14177.not_solvesLiteralPrintedBoussinesq_paperBenchmark`: concrete disproof at the paper's Figure 10 benchmark parameters $q_1 = 0.1$, $q_2 = \sqrt{0.1}$, $\varepsilon_1 = \varepsilon_2 = -1$, $t_1 = 60$, $t_2 = 65$.
  - `Papers.arxiv_2510_14177.solvesClassicalBoussinesq_boussinesqTwoSoliton`, `Papers.arxiv_2510_14177.solvesDimensionalBoussinesq_iff`, and `Papers.arxiv_2510_14177.solvesDimensionalBoussinesq_boussinesqTwoSoliton`: verify that the classical Boussinesq equation `SolvesClassicalBoussinesq` is equivalent to the dimensional Boussinesq equation under Eq. (30) and is solved identically by Hirota's two-soliton formula Eqs. (31)–(34).

### Corner Compatibility Condition in the Forward Hodograph IBVP, Section 2, Eq. (9) (`arXiv:2510.14177v2`)

- **Compiled statement**: In Section 2, Eq. (9), the forward Carrier–Greenspan hodograph wave IBVP $\partial_\tau^2 \psi = \sigma \partial_\sigma^2 \psi + \partial_\sigma \psi$ on $[0, \sigma_L] \times [0, +\infty)$ with homogeneous initial conditions $\psi(\sigma, 0) = \partial_\tau \psi(\sigma, 0) = 0$ and boundary trace $\psi(\sigma_L, \tau) = \psi_{\mathrm{b}}(\tau)$ explicitly states only $\psi_{\mathrm{b}}(0) = \psi_{\mathrm{b}}'(0) = 0$.
- **Mathematical reconciliation**: Any classical $C^2$ solution $\psi$ defined on an open neighborhood of the space-time corner $(\sigma_L, 0)$ satisfies $\partial_\sigma \psi(\sigma_L, 0) = \partial_\sigma^2 \psi(\sigma_L, 0) = 0$ along $\tau = 0$ and $\partial_\tau^2 \psi(\sigma_L, 0) = \psi_{\mathrm{b}}''(0)$ along $\sigma = \sigma_L$, so the PDE forces the second-order corner compatibility condition $\psi_{\mathrm{b}}''(0) = 0$.
- **Formal necessity, counterexample, and sharp classical verification** (`Papers/arxiv_2510_14177/HodographIBVPWitness.lean`, `Papers/arxiv_2510_14177/HodographIBVP.lean`, proved under standard Lean axioms):
  - `Papers.arxiv_2510_14177.ibvp_corner_compatibility_second_deriv_zero`: proves that any classical $C^2$ solution of Eq. (9) near $(\sigma_L, 0)$ forces $\psi_{\mathrm{b}}''(0) = 0$.
  - `Papers.arxiv_2510_14177.not_exists_classical_ibvp_solution_sq`: proves that the smooth profile $\psi_{\mathrm{b}}(\tau) = \tau^2$ satisfies all conditions stated in Section 2 (immediately following Eq. (9)) and Appendix A, namely $\psi_{\mathrm{b}} \in C^\infty$, $\psi_{\mathrm{b}}(0) = \psi_{\mathrm{b}}'(0) = 0$, and $|\psi_{\mathrm{b}}''(\tau)| \le 2$, yet admits no classical $C^2$ solution of Eq. (9) near $(\sigma_L, 0)$.
  - `Papers.arxiv_2510_14177.hodographPsi_solves_forward_IBVP` and `Papers.arxiv_2510_14177.witnessBuoyPsiC4_solves_forward_IBVP`: verify the classical $C^2$ forward IBVP solution under $\psi_{\mathrm{b}} \in C^4(\mathbb{R})$ with $\psi_{\mathrm{b}}(0) = \psi_{\mathrm{b}}'(0) = \psi_{\mathrm{b}}''(0) = 0$ (no higher vanishing derivatives needed, witnessed by `witnessBuoyPsiC4 τ = τ ^ 3 * exp (-τ ^ 2)` with $\psi_{\mathrm{b}}'''(0) = 6 \neq 0$), while `Papers.arxiv_2510_14177.hasDerivAt_hodographPsi_snd_zero` and `Papers.arxiv_2510_14177.deriv_hodographPsi_snd_zero` establish $\partial_\tau \psi(\sigma, 0) = 0$ without requiring $\psi_{\mathrm{b}}''(0) = 0$.

## Module Map

| Module | Mathematical Content & Source Correspondence |
| :--- | :--- |
| `Papers/arxiv_2510_14177.lean` | Top-level umbrella exporting all ten leaf modules. |
| `Papers/arxiv_2510_14177/CarrierGreenspan.lean` | Section 2 & Section 5 (Eqs. (1)–(2), (5)–(7), (10), (22), (25), (27)–(28), (35)): sloping and piecewise bathymetry, dimensional NSWE scaling, Carrier–Greenspan linearization and Jacobian identities, Bessel radial PDE reduction, non-breaking local diffeomorphism theorem, shoreline run-up conversion, virtual-buoy curve $\Gamma$ recovery, and manufactured test profiles. |
| `Papers/arxiv_2510_14177/FourierBesselShoreline.lean` | Section 2 & Appendix A (Eqs. (12)–(21), (36)–(37)): $J_0$ zeros, radial Bessel ODE, small-argument asymptotic, Lommel orthogonality, sharp two-sided bounds $j_n \asymp n$, $a_n \asymp n^2$, $|b_n| \asymp n^{-1/2}$, $|b_n / \sqrt{a_n}| \asymp n^{-3/2}$, forced modal ODEs and uniqueness, forward hodograph series $(\psi, \varphi)$, uniform convergence, shoreline limit, truncated Laplace interchange, and $\partial_\tau \varphi + \partial_\sigma \psi = 0$. |
| `Papers/arxiv_2510_14177/LaplaceInversion.lean` | Section 2 & Appendix A (Eq. (23), Appendix A): unilateral Laplace calculus on $(0, \infty)$, modal Duhamel Laplace transforms, holomorphy and Schwarz reflection symmetry of the transfer multiplier $T_{\sigma_L}(s) = s^2 \sum_{k=0}^\infty \frac{b_{k+1}}{a_{k+1} + s^2} + 1$, and improper Laplace series-integral interchange $\mathcal{L}\{\psi_{\mathrm{sh}}\}(s) = \mathcal{L}\{\psi_b\}(s)\, T_{\sigma_L}(s)$. |
| `Papers/arxiv_2510_14177/TransferIdentity.lean` | Section 2 (Eqs. (23)–(24)): radial Volterra operator analysis, exact reciprocal Bessel representation $T_{\sigma_L}(s) = (F_0(-4 \sigma_L s^2))^{-1}$ and non-vanishing on $\{\mathrm{Re}(s) > 0\}$, frequency-domain division identity $\mathcal{L}\{\psi_b\}(s) = \mathcal{L}\{\psi_{\mathrm{sh}}\}(s)\,(T_{\sigma_L}(s))^{-1}$, and Fourier–Bessel Green's-function identities. |
| `Papers/arxiv_2510_14177/HodographSystem.lean` | Section 2 (Eqs. (6), (15)–(16)): classical verification that the Fourier–Bessel series $(\varphi, \psi)$ satisfies the first-order linearized Carrier–Greenspan hodograph system on $(0, \sigma_L) \times \mathbb{R}$. |
| `Papers/arxiv_2510_14177/HodographIBVP.lean` | Section 2 (Eqs. (7), (9)): joint $C^2$ two-variable regularity of $(\varphi, \psi)$ and complete forward hodograph wave IBVP solution verification on $(0, \sigma_L) \times \mathbb{R}$ under $\psi_{\mathrm{b}} \in C^4(\mathbb{R})$ with $\psi_{\mathrm{b}}(0) = \psi_{\mathrm{b}}'(0) = \psi_{\mathrm{b}}''(0) = 0$. |
| `Papers/arxiv_2510_14177/HodographIBVPWitness.lean` | Section 2 (Eqs. (6), (9)): corner-compatibility necessity (`ibvp_corner_compatibility_second_deriv_zero`), $\psi_{\mathrm{b}}(\tau) = \tau^2$ counterexample (`not_exists_classical_ibvp_solution_sq`), and explicit non-constant boundary witnesses (`witnessBuoyPsiC4` with $\psi_{\mathrm{b}}'''(0) = 6 \neq 0$, plus causal `witnessBuoyPsiC5`) certifying joint non-vacuity of the forward hodograph wave IBVP and first-order hodograph system. |
| `Papers/arxiv_2510_14177/PiecewiseBathymetry.lean` | Sections 3–4 (Eqs. (29)–(34), Section 4): classical and dimensional Boussinesq PDE equivalence, Hirota two-soliton smoothness, strict positivity, and exact PDE verification via bilinear tau functions, standing-assumption disproof of literal Eq. (29), crest trajectories, and linear SWE traveling-wave / Synolakis soliton and N-wave recovery. |
| `Papers/arxiv_2510_14177/BuoyReconstruction.lean` | Sections 2–5 (Eq. (24), Algorithm Steps 1–4, Sections 3–4): Lerch uniqueness, Bromwich and imaginary-axis ($\sigma = 0$) inversion, end-to-end 4-step virtual-buoy reconstruction (`fourStep_buoy_reconstruction`), stitched Boussinesq and linear SWE offshore inversion theorems, and joint intended-domain non-vacuity witness (`witnessBuoyPsi_joint_nonvacuity`). |
| `Papers/arxiv_2510_14177/NonVacuityWitnesses.lean` | Sections 2–4: compactly supported $C^2$ quintic Hermite window cutoff (`smoothWindow12`) and explicit non-degenerate intended-domain joint non-vacuity witnesses for `fourStep_buoy_reconstruction`, `stitched_boussinesq_twoSoliton_recovery`, `stitched_synolakisSoliton_recovery`, and `stitched_synolakisNWave_recovery`. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2510_14177
```
