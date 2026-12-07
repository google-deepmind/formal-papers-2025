# The dynamics of the spin-spin problem in Celestial Mechanics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Adrián P. Bustamante, Alessandra Celletti, and Christoph Lhotka,
*The dynamics of the spin-spin problem in Celestial Mechanics*, Communications in Nonlinear Science
and Numerical Simulation **142** (2025), 108548 (`arXiv:2510.21953v1`, TeX source
`CNSNS_2024.tex`).

All theorems in this formalization are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement and proof-step discrepancies and parameter-boundary clarifications
identified during the Lean 4 formalization of Adrián P. Bustamante, Alessandra Celletti, and
Christoph Lhotka, *The dynamics of the spin-spin problem in Celestial Mechanics*, Communications in
Nonlinear Science and Numerical Simulation **142** (2025), 108548 (`arXiv:2510.21953v1`, compiled
source `CNSNS_2024.tex`).

### 1. Secondary Variable Slip in the Averaged Dissipative Equation (Eq. (4.2), line 388)

- **Source location**: `CNSNS_2024.tex`, Section 4, Eq. (4.2), line 388 (`arXiv:2510.21953v1`).
- **Note**: The second equation of Eq. (4.2) prints
  $$C_2 \ddot\theta_2 + \left(\frac{\partial V_2}{\partial \theta_2} +
    \frac{\partial V_4}{\partial \theta_2}\right) = -\bar\gamma_2 (\dot\theta_1 - \bar\mu_2),$$
  referencing the primary angular velocity $\dot\theta_1$ instead of $\dot\theta_2$. In the
  unaveraged equation Eq. (4.1) (line 374), the secondary tidal torque is
  $-\delta_2 C_2 (a / r(t))^6 (\dot\theta_2 - \dot f(t))$, whose orbital period average is
  $-\bar\gamma_2 (\dot\theta_2 - \bar\mu_2)$ (as written later in Section 5, lines 405 and 424).
- **Lean witness**: `Papers.arxiv_2510_21953.dissave_body2_rhs_ne_averaged_torque` and
  `Papers.arxiv_2510_21953.dissave_body2_erratum_witness` in
  `Papers/arxiv_2510_21953/KeplerAveraging.lean` construct an explicit state on the normalized
  binary `patroclusMenoetius` (`a = 18.2`, `e = 0.1`, `δ₂ = 0.001`, `θ̇₁ = 1`, `θ̇₂ = 3/2`) where the
  printed right-hand side strictly differs from the averaged secondary torque.
- **Amended formalization**: `Papers.arxiv_2510_21953.averagedTidalTorque_eq_kepler_average`
  and `Papers.arxiv_2510_21953.IsAveragedDissipativeSpinSpin` in
  `Papers/arxiv_2510_21953/KeplerAveraging.lean` use $-\bar\gamma_2 (\dot\theta_2 - \bar\mu_2)$.

### 2. Angle Index Slip in the `(3:2, 3:2)` Equations (Eqs. (6.1) and (6.3), lines 678, 695)

- **Source location**: `CNSNS_2024.tex`, Section 6, Eq. (6.1) (line 678) and Eq. (6.3) (line 695),
  together with Proposition 8 (line 701, `arXiv:2510.21953v1`).
- **Note**: In the second equation of both Eqs. (6.1) and (6.3), the `L_2` term inside the
  spin-spin bracket is printed as $L_2 \sin(\varphi_1)$ instead of $L_2 \sin(\varphi_2)$. Period
  averaging of $\partial_{\theta_2} V^{(\chi)}$ along $\theta_j = \varphi_j / 2 + \frac{3}{2} t$
  over $[0, 4\pi]$ yields $L_2 \sin(\varphi_2)$
  (`Papers.arxiv_2510_21953.avg_deriv_theta₂_coupling32` in
  `Papers/arxiv_2510_21953/ResonantCoupling.lean`), matching the structure of Eq. (5.6) referenced
  in line 699. If the conservative system Eq. (6.3) is instead taken literally as printed with
  $L_2 \sin(\varphi_1)$, its linearization at $(0, 0, 0, 0)$ acquires
  $a_2 = -(L_2 + L_4 - L_5) \ne b_1$, breaking Hamiltonian symmetry and allowing Krein collisions
  with $\alpha^2 - 4\beta < 0$ and eigenvalues of positive real part; hence Proposition 8 fails for
  Eq. (6.3) as printed.
- **Lean witness**: `Papers.arxiv_2510_21953.res32_printed_erratum_counterexample` in
  `Papers/arxiv_2510_21953/Resonance32And1132.lean` instantiates the strictly triaxial normalized
  binary `asymmetricErratumBinary` ($M_1 = 17/32$, $M_2 = 15/32$, primary semiaxes $(1, 1/2, 1/4)$,
  secondary semiaxes $(3, 1/2, 1/4)$, $a = 2$, $e = 1/50$, $\chi = 1$), proves that the Fréchet
  linearization of the printed field `res32PrintedConsField` at $(0, 0, 0, 0)$ satisfies
  $\alpha^2 - 4\beta < 0$, and exhibits a complex eigenvalue $\mu$ with $\mathrm{Re}(\mu) > 0$.
- **Amended formalization**: `Papers.arxiv_2510_21953.res32ConsField`,
  `Papers.arxiv_2510_21953.res32_eigenvalues_re_zero`, and
  `Papers.arxiv_2510_21953.res32_eigenvalues_purelyImag` in
  `Papers/arxiv_2510_21953/Resonance32And1132.lean` formalize the corrected averaged `(3:2, 3:2)`
  equations with $L_2 \sin(\varphi_2)$ and prove Proposition 8 unconditionally.

### 3. Strict Discriminant Inequality in Proposition 5 Proof (Eq. (5.12), lines 562–564)

- **Source location**: `CNSNS_2024.tex`, Section 5.1.1, proof of Proposition 5 (line 538),
  Eq. (5.12), lines 562–564 (`arXiv:2510.21953v1`).
- **Note**: The proof asserts $\alpha^2 - 4\beta > 0$ on the grounds that
  $(a_1/C_1 - b_2/C_2)^2 > 0$ and $a_2 b_1 > 0$. Both inequalities can vanish simultaneously:
  for an identical binary pair ($M_1 = M_2 = 1/2$, $C_1 = C_2 = 1/2$, $d_1 = d_2$, $q_1 = q_2$),
  one has $a_1 / C_1 = b_2 / C_2$, and at $e = \sqrt{2} / 5 < 1 / \sqrt{11}$ one has
  $K_4 = K_5$ so $a_2 b_1 = 0$, giving $\alpha^2 - 4\beta = 0$. The statement of Proposition 5
  itself remains unaffected because $\alpha^2 - 4\beta \ge 0$ suffices for $x^2 = -\alpha / 2 < 0$.
- **Lean witness**: `Papers.arxiv_2510_21953.res11_symmetric_disc_zero_witness` in
  `Papers/arxiv_2510_21953/Resonance11.lean` constructs this exact equality on `symmetricBinary` at
  $e = \sqrt{2} / 5$ while verifying that all eigenvalues remain purely imaginary and nonzero.
- **Amended formalization**: `Papers.arxiv_2510_21953.res11_spinSpin_eigenvalues_re_zero` and
  `Papers.arxiv_2510_21953.res11_spinSpin_eigenvalues_purelyImag` in
  `Papers/arxiv_2510_21953/Resonance11.lean` prove Proposition 5 via $\alpha^2 - 4\beta \ge 0$.

### 4. Strict Positivity of Dissipative Constants in Proposition 6 (Section 5.2, Eq. (5.15))

- **Source location**: `CNSNS_2024.tex`, Section 5.2, line 596 and Proposition 6 (line 609),
  Eq. (5.15) (`arXiv:2510.21953v1`).
- **Note**: Section 5.2 states the standing hypothesis $\bar\gamma_1 \neq 0$, $\bar\gamma_2 \neq 0$
  for the double-dissipative system, while Eq. (5.15) in Proposition 6 writes the non-strict bounds
  $0 \le \bar\gamma_1 < (8 K_1 C_1 \cos\varphi_1^0)^{1/2}$ and
  $0 \le \bar\gamma_2 < (8 L_1 C_2 \cos\varphi_2^0)^{1/2}$. At the boundary $\bar\gamma_j = 0$, the
  corresponding eigenvalues have zero real part rather than strictly negative real part.
- **Lean witness & formalization**: `Papers.arxiv_2510_21953.res11_singleDissipative_boundary`
  witnesses the $\bar\gamma_2 = 0$ boundary with purely imaginary eigenvalues, while
  `Papers.arxiv_2510_21953.res11_dissipative_spinOrbit_stable`,
  `Papers.arxiv_2510_21953.res11_dissipative_spinOrbit_stable_at`, and
  `Papers.arxiv_2510_21953.isHurwitzStable_dissipativeSpinSpinMatrix_uncoupled_iff` in
  `Papers/arxiv_2510_21953/Resonance11.lean` and `Papers/arxiv_2510_21953/SpectralCriteria.lean`
  combine the standing non-vanishing condition with Eq. (5.15) to assume $0 < \bar\gamma_1$ and
  $0 < \bar\gamma_2$.

### 5. Strict Eccentricity and Triaxiality Conditions for Nonzero Imaginary Parts in Propositions 4, 5, and 8–10

- **Source location**: `CNSNS_2024.tex`, Section 5.1.1 (Propositions 4 and 5) and Section 6
  (Propositions 8, 9, and 10) (`arXiv:2510.21953v1`).
- **Note**: In the `(3:2, 3:2)` and `(1:1, 3:2)` resonances (Propositions 8, 9, and 10), resonant
  coefficients proportional to $e$ or $e^2$ vanish at $e = 0$ (producing a zero eigenvalue at
  $e = 0$), and similarly axisymmetric bodies ($d_j = 0$) yield zero eigenvalues in Propositions 4,
  5, and 8–10. The formalization therefore separates the two conclusions cleanly: for all $0 \le e$
  within the respective eccentricity bound (and general ellipsoids), every eigenvalue satisfies
  $\mathrm{Re}(\mu) = 0$; when in addition $0 < e$ (for Propositions 8–10) and both ellipsoids are
  strictly triaxial ($b_j < a_j$, equivalently $d_j > 0$), every eigenvalue satisfies both
  $\mathrm{Re}(\mu) = 0$ and $\mathrm{Im}(\mu) \neq 0$.
- **Lean declarations**: `Papers.arxiv_2510_21953.res11_spinOrbit_eigenvalues_re_zero` /
  `res11_spinOrbit_eigenvalues_purelyImag` (Proposition 4) and
  `res11_spinSpin_eigenvalues_re_zero` / `res11_spinSpin_eigenvalues_purelyImag` (Proposition 5) in
  `Papers/arxiv_2510_21953/Resonance11.lean`; `res32_eigenvalues_re_zero` /
  `res32_eigenvalues_purelyImag` (Proposition 8), `res1132_spinOrbit_eigenvalues_re_zero` /
  `res1132_spinOrbit_eigenvalues_purelyImag` (Proposition 9), and
  `res1132_spinSpin_eigenvalues_re_zero` / `res1132_spinSpin_eigenvalues_purelyImag`
  (Proposition 10) in `Papers/arxiv_2510_21953/Resonance32And1132.lean`.

## Source & Attribution

- **Title**: *The dynamics of the spin-spin problem in Celestial Mechanics*
- **Author(s)**: Adrián P. Bustamante, Alessandra Celletti, Christoph Lhotka
- **Copyright**: Copyright © 2025 Adrián P. Bustamante, Alessandra Celletti, Christoph Lhotka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.21953 (`arXiv:2510.21953v1`); DOI: https://doi.org/10.1016/j.cnsns.2024.108548; Communications in Nonlinear Science and Numerical Simulation, Volume 142, March 2025, 108548
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

This formalization covers all analytical definitions, mathematical models, derivations, equations of
motion, equilibria, linear stability propositions, remarks, and concrete asteroid-pair examples in
the compiled manuscript:

- **Formalized in full**: Sections 2–6, Appendices A–B, and the analytical equations of Section 7.2
  (instantaneous orbital semi-major axis formula Eq. (7.1), full dissipative spin-spin equations,
  and pericenter Poincaré section characterization).
- **Outside formalization scope**: the numerical Runge–Kutta integrations, eigenvalue heatmaps, and
  Poincaré section plots reported in Figures 1–4 of Sections 5–7.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2510_21953`.

| Paper Section | Content | Lean Module (`Papers.arxiv_2510_21953.*`) |
|:--- |:--- |:--- |
| Sec. 2, Sec. 3 preamble | Assumptions A–C, Definitions 1–2, ellipsoids, inertial constraints, $(\lambda_j, \sigma_j, \hat q_j)$, Patroclus–Menoetius | `EllipsoidPair` |
| Sec. 3.1, Sec. 7.2 (Eq. (7.1), full diss.) | Barycentric kinematics, $V_0 + V_2 + \chi V_4$, 8D Hamiltonian equations, $P_f = p_f + p_1 + p_2$ conservation, Eq. (7.1) | `FullHamiltonian` |
| Sec. 3.2, Sec. 4, App. A, Sec. 7.2 pericenter | Keplerian Runge–Lenz bridge, $H_K$, pericenter section condition, exact `(1 + e cos f)^{4,6}` averages, Eq. (4.3), MacDonald torque averaging | `KeplerAveraging` |
| Sec. 3.1 (Eq. (3.4)), App. B | Exact potentials $V_2, V_4, V^{(\chi)}$ and order-$e^2$ Taylor verification along the Keplerian orbit | `PotentialExpansion` |
| Sec. 5–6 averaging (Eqs. (5.2), (6.2), and `(1:1, 3:2)`) | `ResonantCoupling`, `intervalIntegral` period-averaging derivations for `(1:1,1:1)`, `(3:2,3:2)`, `(1:1,3:2)`, sign bounds | `ResonantCoupling` |
| Sec. 5–6 spectral algebra | Block-Hamiltonian biquadratic reduction, purely imaginary / instability criteria, $4 \times 4$ dissipative Hurwitz stability | `SpectralCriteria` |
| Sec. 5 (Sections 5.1–5.2) | `(1:1, 1:1)` conservative/dissipative ODEs, equilibria, `fderiv` linearizations, Remark 3, Propositions 4–6, Remark 7, Patroclus–Menoetius stability | `Resonance11` |
| Sec. 6 | `(3:2, 3:2)` and `(1:1, 3:2)` ODEs, `fderiv` linearizations, Propositions 8–10, Eq. (6.3) counterexample | `Resonance32And1132` |

## Building and Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2510_21953
```
