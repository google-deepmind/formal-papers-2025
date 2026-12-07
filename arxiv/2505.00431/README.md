# Global Multiplicity Results in a Moore–Nehari Type Problem with a Spectral Parameter (`arxiv-2505.00431`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Julián López-Gómez, Eduardo Muñoz-Hernández, and Fabio Zanolin, *Global multiplicity results in a Moore–Nehari type problem with a spectral parameter*, proving existence, uniqueness, blow-up, metasolution perturbation, and global asymmetric multiplicity for positive solutions of the indefinite superlinear boundary value problem

$$
-u'' = \lambda u + a_h(x)\, u^p \quad \text{in } (0, 1), \qquad u(0) = u(1) = 0,
$$

where $p > 1$, $\lambda \in \mathbb{R}$, $h \in (0, 1)$, and $a_h(x) = \mathbf{1}_{[0, (1-h)/2] \cup [(1+h)/2, 1]}(x)$ vanishes on the central interval $((1 - h)/2, (1 + h)/2)$.

## Formalization Notes

The notes below record minor formula, sign, and hypothesis discrepancies observed in the compiled source manuscript `LGMHZ_25.tex` (`arXiv:2505.00431v1`) during formalization, together with the corresponding Lean 4 counterexamples and sharp statements proved in `Papers/arxiv_2505_00431/`.

1. **Missing factor $1/2$ in the linear energy level (`LGMHZ_25.tex`, lines 992–994 and 1013, around Eq. (3.7))**:
   - *Source text*: For $v_- < 0$, the manuscript writes the linear energy level through $(0, v_-)$ as $\mathscr{E}_{\mathscr{L}}(u, v) = v_-^2$ (lines 993 and 1013), whereas the autonomous energy is $\mathscr{E}_{\mathscr{L}}(u, v) = \frac{1}{2} v^2 + \frac{\lambda}{2} u^2$ and the transit-time integral in (3.7) (line 999) uses $v^2 - \lambda u^2 = v_-^2$, i.e. $\mathscr{E}_{\mathscr{L}}(u, v) = \frac{1}{2} v_-^2$.
   - *Counterexample & sharp form*: `linearEnergy_ne_sq_of_axis_level` and `linearEnergy_orbit_to_axis_ne_sq` (`BlowUp.lean`) prove that for every $\lambda < 0$, $v_- < 0$, and $u_r > 0$, the fourth-quadrant orbit reaching $(0, v_-)$ satisfies `linearEnergy lam uR vR = vMinus ^ 2 / 2` and `linearEnergy lam uR vR ≠ vMinus ^ 2`.

2. **Reflection sign in the backward shooting curve $\Gamma_{1, (1+h)/2}^-$ (`LGMHZ_25.tex`, line 1321)**:
   - *Source text*: Line 1321 states $\Gamma_{1, (1+h)/2}^- = \{(u, v) \in \mathbb{R}^2 : (-u, v) \in \Gamma_{0, (1-h)/2}^+\}$. Because the time-reversed autonomous flow reverses velocity $v \mapsto -v$ while preserving position $u$ at $x = (1 + h)/2 = 1 - (1 - h)/2$, the curve is reflected across the horizontal axis $(u, v) \mapsto (u, -v)$, not the vertical axis $(u, v) \mapsto (-u, v)$.
   - *Counterexample & sharp form*: `exists_mem_backwardShootingCurve_neg_fst_notMem` (`NegativeShootingCurve.lean`) shows that for all $p > 1$, $\lambda < 0$, and $h \in (0, 1)$, `(halfTurnPeak p lam h, 0) ∈ backwardShootingCurve p lam h` while `(-halfTurnPeak p lam h, 0) ∉ forwardShootingCurve p lam h`. The exact symmetry identity `(u, w) ∈ backwardShootingCurve p lam h ↔ (u, -w) ∈ forwardShootingCurve p lam h` is proved in `mem_backwardShootingCurve_iff`.

3. **Omitted equilibrium $(0, 0)$ in $\Gamma_{1, (1+h)/2}^- \cap \Gamma_{0, (1-h)/2}^+$ (`LGMHZ_25.tex`, line 1334)**:
   - *Source text*: Line 1334 writes $\Gamma_{1, (1+h)/2}^- \cap \Gamma_{0, (1-h)/2}^+ = \{(u_1, 0)\}$. Since $(0, 0)$ is an equilibrium of the nonlinear system and lies in both shooting curves at initial velocity $v = 0$, the full intersection always contains $(0, 0)$ (and any symmetric off-axis crossings $(u, 0)$ if $a$ exceeds a full half-period); $(u_1, 0)$ is the unique intersection along the open positive horizontal ray $\{u > 0,\, v = 0\}$.
   - *Counterexample & sharp form*: `zero_mem_backward_inter_forward_ne_halfTurnPeak` (`NegativeShootingCurve.lean`) proves `(0, 0) ∈ backwardShootingCurve p lam h ∩ forwardShootingCurve p lam h` with `(0, 0) ≠ (halfTurnPeak p lam h, 0)`, and `backwardShootingCurve_inter_forwardShootingCurve_posAxis` establishes uniqueness on `{q | 0 < q.1 ∧ q.2 = 0}`.

4. **Omitted Jacobian factor $\frac{1}{p+1}$ in the beta-function evaluation of (5.10) (`LGMHZ_25.tex`, line 1606)**:
   - *Source text*: Equation (5.10) evaluates $\int_0^1 \frac{ds}{\sqrt{1 - s^{p+1}}}$ as $B(\frac{1}{p+1}, \frac{1}{2})$, omitting the substitution Jacobian $\frac{1}{p+1}$ from $t = s^{p+1}$ ($\int_0^1 (1 - s^{p+1})^{-1/2}\,ds = \frac{1}{p+1} B(\frac{1}{p+1}, \frac{1}{2})$).
   - *Counterexample & sharp form*: `integral_one_sub_rpow_inv_sqrt` (`RescaledTimeAsymptotics.lean`) establishes the exact identity $\int_0^1 (1 - s^{p+1})^{-1/2}\,ds = \frac{1}{p+1} B(\frac{1}{p+1}, \frac{1}{2})$, and `rescaledTimeLimit_ne_source` proves that the unscaled formula in (5.10) differs from the true limit `rescaledTimeLimit p lam θ` for all $p > 1$, $\lambda > 0$, and $\theta \in [0, \pi/2)$.

5. **Extraneous factor $2$ in the numerator of $\frac{\partial \phi}{\partial \theta}(R, \theta)$ in (5.11) (`LGMHZ_25.tex`, line 1615)**:
   - *Source text*: Equation (5.11) prints $\frac{2(p-1)\cos^{p+1}\theta}{\lambda(p+1)}(1 - s^{p+1}) - \frac{1}{R^{p-1}}$ in the integrand's numerator. Differentiating $\left(\frac{1 - s^2\cos^2\theta}{R^{p-1}} + \frac{2\cos^{p+1}\theta}{\lambda(p+1)}(1 - s^{p+1})\right)^{-1/2}$ with respect to $\theta$ and multiplying by the prefactor $2 R^{-(p-1)/2}$ yields $(p - 1)\cos^{p+1}\theta$ rather than $2(p - 1)\cos^{p+1}\theta$ (so the sign change occurs at $R^{p-1} = \frac{\lambda(p+1)}{(p-1)\cos^{p+1}\theta}$, matching the limit $\partial_\theta\phi(R, \pi/2) = -2$ as $\theta \uparrow \pi/2$).
   - *Counterexample & sharp form*: `rescaledTimeMap_deriv_lt_source_eq_511` (`RescaledTimeRegularity.lean`) proves that for every $p > 1$, $\lambda > 0$, $R > 0$, and $\theta \in (0, \pi/2)$, `deriv (rescaledTimeMap p lam R) θ` is strictly less than (and therefore unequal to) the printed integral formula in (5.11); `rescaledTimeMapDerivTheta_def` and `hasDerivAt_rescaledTimeMap_theta` establish the exact derivative formula, matching `hasDerivAt_rescaledTimeMap_pi_div_two` ($\partial_\theta \phi(R, \pi/2) = -2$).

6. **Non-monotonicity of $R \mapsto \frac{\partial \phi}{\partial \theta}(R, \theta)$ and omitted factors $\frac{1}{2(p+1)}$ in (5.12) (`LGMHZ_25.tex`, lines 1660–1665)**:
   - *Source text*: In the proof of Lemma 5.2, line 1660 states that for fixed $\theta \in [a, b]$, $R \mapsto \frac{\partial\phi}{\partial\theta}(R, \theta)$ is decreasing on $(0, \infty)$, and (5.12) writes the large-$R$ asymptotic without the factors $\frac{1}{2}$ and $\frac{1}{p+1}$. In fact, $\frac{\partial\phi}{\partial\theta}(R, \theta)$ is strictly negative for small $R > 0$ (as noted on line 1621), becomes strictly positive for large $R$, and decays to $0$ as $R \to +\infty$, so it cannot be decreasing on all of $(0, \infty)$ (only eventually decreasing for sufficiently large $R$, and bounded below by an explicit positive asymptotic profile for $R > R^*$).
   - *Counterexamples & sharp form*: `not_antitoneOn_deriv_rescaledTimeMap_radius` (`RescaledTimeAsymptotics.lean`) disproves global antitonicity of $R \mapsto \partial_\theta\phi(R, \theta)$ on $(0, \infty)$ for every $p > 1$, $\lambda > 0$, and $\theta \in (0, \pi/2)$; `rescaledTimeDerivLimit_ne_source` shows that (5.12) differs from the exact asymptotic coefficient `rescaledTimeDerivLimit p lam θ`; and `tendstoUniformlyOn_rpow_mul_deriv_rescaledTimeMap` establishes uniform convergence with the exact coefficient $\frac{p-1}{2(p+1)} \sin\theta \sqrt{2\lambda(p+1)}\cos^{-(p+1)/2}\theta\, B(\frac{1}{p+1}, \frac{1}{2})$.

7. **Non-strict inequality $\gamma_1(s) \in (\theta_m, \theta_M]$ in Lemma 5.3(a) without uniqueness of $\theta_M$ (`LGMHZ_25.tex`, lines 1739–1742)**:
   - *Source text*: Lemma 5.3(a) states $\gamma_1(s) \in (\theta_m, \theta_M)$ and $\gamma_2(s) \in (\theta_M, \bar{\theta})$ for all $s \in (0, 1)$, where $\theta_M = \min\{\theta \in [\pi/2 - \varepsilon, \pi/2) : \phi(R, \theta) = \phi_M\}$. As noted on lines 1705–1709, uniqueness of the global maximizer on $[\pi/2 - \varepsilon, \bar{\theta})$ is not proved in the paper. If a second global maximizer $\theta_M' \in (\theta_M, \bar{\theta})$ exists, then as the right climber $\gamma_2$ traverses $\theta_M'$ from $\bar{\theta}$ to $\theta_M$, its altitude reaches $\phi_M$, forcing the left climber $\gamma_1$ to hit $\theta_M$ at some $s_0 \in (0, 1)$.
   - *Counterexample & sharp form*: `not_exists_strict_left_climber_quarticTwoPeakProfile` (`RescaledTimeProfile.lean`) constructs an explicit real-analytic two-peak profile $f(x) = 10 - (x^2 - 1)^2$ on $[-2, 2]$ (with global maximum $10$ attained at both $x = -1$ and $x = 1$, so $\theta_m = -2$, $\theta_M = -1$, $\bar{\theta} = 2$) and proves that no continuous equal-altitude path pair from $(-2, 2)$ to $(-1, -1)$ satisfies $\gamma_1(s) \in (-2, -1)$ for all $s \in (0, 1)$. Unconditionally, `exists_mountain_climbing_rescaledTimeMap` proves $\gamma_1(s) \in (\theta_m, \theta_M]$ and $\gamma_2(s) \in (\theta_M, \bar{\theta})$ for all $s \in (0, 1)$, and `exists_mountain_climbing_rescaledTimeMap_strict` recovers $\gamma_1(s) \in (\theta_m, \theta_M)$ whenever $\theta_M$ is the unique global maximizer on $[\theta_m, \bar{\theta}]$.

## Source & Attribution

- **Title**: *Global multiplicity results in a Moore–Nehari type problem with a spectral parameter*
- **Author(s)**: Julián López-Gómez, Eduardo Muñoz-Hernández, Fabio Zanolin
- **Copyright**: Copyright © 2025 Julián López-Gómez, Eduardo Muñoz-Hernández, Fabio Zanolin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00431v1 (`arXiv:2505.00431v1`, submitted 2025-05-01, updated 2025-05-02); DOI: https://doi.org/10.1016/j.jde.2025.113628 (Journal of Differential Equations)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All compiled mathematical definitions, constructions, lemmas, propositions, theorems, and corollaries in `LGMHZ_25.tex` (`arXiv:2505.00431v1`, Sections 1–5) are formalized inside `namespace Papers.arxiv_2505_00431`. Numerical figures (`Fig1A.png`–`Fig8B.png`) in the source preprint are illustrative plots and are not part of the formal mathematical claims.
- **Shared Prerequisites**: Paper-independent real-analytic and piecewise-monotone mountain-climbing theorems are formalized in `PaperLib.Topology.Path.MountainClimbing.{Basic,GridWalk,PiecewiseMono,Sharpness}` (`namespace MountainClimbing`), alongside `PaperLib.Analysis.ODE.PiecewiseGluing` and `PaperLib.Analysis.PlanarHamiltonian.Quadrature`.

## Module Architecture

| Module | Mathematical Content |
|:--- |:--- |
| `Papers.arxiv_2505_00431.Basic` | $\mathcal{C}^1([0, 1]; \mathbb{R})$ Banach space `C1UnitInterval`, weight `mooreNehariWeight` ($a_h$), Dirichlet Green integral operator `dirichletGreen01` ($\mathcal{K}$), and Arzelà–Ascoli compactness |
| `Papers.arxiv_2505_00431.Solutions` | `superlinearPow`, weak/strong solutions `IsMooreNehariSol`, positivity `IsPosMooreNehariSol`, spectral bound $\lambda < \pi^2$, reflection symmetry `IsSymmetricIcc01`, symmetric/asymmetric solution predicates, and `C([0, 1], ℝ)` counterparts |
| `Papers.arxiv_2505_00431.Components` | Principal eigenfunction characterization at $\lambda = \pi^2$, solution closures `posSolClosure` / `symmPosSolClosure`, and connected components `posSolComponent` ($\mathscr{C}_h^+$) / `symmPosSolComponent` ($\mathscr{C}_{h,s}^+$) |
| `Papers.arxiv_2505_00431.PhasePlane` | Autonomous energies `nonlinearEnergy` / `linearEnergy`, equilibria, homoclinic peak, linear hyperbolic/trigonometric flows, and nonlinear time maps `nonlinearHalfTime`, `nonlinearArcTime`, `nonlinearVelTime`, `nonlinearAngleTime` |
| `Papers.arxiv_2505_00431.PhasePlaneShooting` | Planar potential, quadrature bridge to `ODE.asymmPeriodicSol`, global shooting orbits `nonlinearOrbitByPeak`, and symmetric existence at $\lambda = 0$ |
| `Papers.arxiv_2505_00431.PhasePlaneShootingSymm` | Symmetric shooting existence for $\lambda \in (0, \pi^2)$ and $\lambda < 0$ via matched linear/nonlinear time maps |
| `Papers.arxiv_2505_00431.SymmetricUnique` | Sturm comparison uniqueness, Theorem 2.1, spectral characterization $\lambda < \pi^2$, canonical symmetric branch `symmPosSol`, and uniform convergence to $0$ as $\lambda \to -\infty$ |
| `Papers.arxiv_2505_00431.BlowUp` | Theorem 3.1 pointwise and uniform-norm blow-up as $h \uparrow 1$ for every $\lambda < \pi^2$, plus linear energy counterexamples |
| `Papers.arxiv_2505_00431.SymmetricCurve` | Half-interval boundary value problem, even reflection `evenReflect01`, $\mathcal{C}^1$ branch `symmPosSolC1`, and global a priori bounds |
| `Papers.arxiv_2505_00431.SymmetricComponent` | Continuity of $\lambda \mapsto u_\lambda$ in $\mathcal{C}^1([0, 1]; \mathbb{R})$ and $\mathcal{C}([0, 1]; \mathbb{R})$, Theorem 2.2, and Finding `(F1)` |
| `Papers.arxiv_2505_00431.MetasolutionPerturbation` | Metasolution limit $\mathscr{C}_1^+ = \{(\pi^2, \alpha \sin(\pi x)) : \alpha \ge 0\}$, Theorem 3.2, and Finding `(F5)` |
| `Papers.arxiv_2505_00431.NegativeMultiplicity` | Saddle manifolds `unstableRay` / `stableRay`, energy-peak inversion `peakOfEnergy`, turn peaks/velocities, and rescaled peak bound as $\lambda \to -\infty$ |
| `Papers.arxiv_2505_00431.NegativeShootingCurve` | Forward/backward shooting maps and curves $\Gamma_{0,(1-h)/2}^+$, $\Gamma_{1,(1+h)/2}^-$, reflection symmetry, and axis intersection analysis |
| `Papers.arxiv_2505_00431.NegativeLinearFlow` | Two-dimensional Poincaré–Miranda rectangle theorem, hyperbolic flow `linearNegFlow`, light-cone identities, and asymptotic connection-time bounds |
| `Papers.arxiv_2505_00431.NegativeShooting` | First-quadrant connecting pairs, asymmetric solution constructor `negAsymmShootingSol`, Theorem 4.1, and Finding `(F2)` |
| `Papers.arxiv_2505_00431.RescaledTimeMap` | Rescaled shooting time map $\phi(R, \theta)$, positivity, radius monotonicity, and boundary values |
| `Papers.arxiv_2505_00431.RescaledTimeRegularity` | Partial derivative $\partial_\theta \phi(R, \theta)$, $\mathcal{C}^\infty$ joint regularity, and real-analyticity in $\theta \in (0, \pi/2)$ |
| `Papers.arxiv_2505_00431.RescaledTimeAsymptotics` | Euler beta-function asymptotic profiles for $R^{p-1} \phi(R, \theta)$ and $R^{p-1} \partial_\theta \phi(R, \theta)$ as $R \to +\infty$, and Lemma 5.2 |
| `Papers.arxiv_2505_00431.RescaledTimeProfile` | Valley/peak profile geometry (Proposition 5.1), mountain-climbing parameterization (Lemma 5.3), and two-peak sharpness counterexample |
| `Papers.arxiv_2505_00431.PositiveMultiplicity` | Rescaled shooting equivalence, asymmetric shooting angle selection, Theorem 5.1, and Finding `(F3)` |

## Main Source Results & Lean Declarations

| Source Result (`LGMHZ_25.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Finding `(F1)` (lines 217–222) | `finding_F1_symmetric_curve` (`SymmetricComponent.lean`) |
| Finding `(F2)` (lines 223–224) | `finding_F2_neg_multiplicity` (`NegativeShooting.lean`) |
| Finding `(F3)` (lines 225–230) | `exists_pos_multiplicity_of_mem_Ioo_quarter_pi_sq` (`PositiveMultiplicity.lean`) |
| Finding `(F4)` (lines 231–237) | `tendsto_eval_atTop_of_forall_Ico_isPosMooreNehariSolC0` (`BlowUp.lean`) |
| Finding `(F5)` (lines 238–243) | `exists_metasolution_perturbation_sequences` (`MetasolutionPerturbation.lean`) |
| Theorem 2.1 (lines 610–614) & (2.9) | `eqOn_of_isSymmPosMooreNehariSol`, `existsUnique_isSymmPosMooreNehariSolC0`, `exists_isPosMooreNehariSol_iff_lt_pi_sq`, `tendstoUniformlyOn_symmPosSol_zero_atBot` (`SymmetricUnique.lean`) |
| Theorem 2.2 (lines 789–820) | `continuous_symmPosSolC1`, `continuous_symmPosSol`, `symmPosSolComponent_eq_image_Iic`, `symmPosSolComponent_subset_posSolComponent`, `fst_image_posSolComponent` (`SymmetricComponent.lean`) |
| Theorem 3.1 (lines 878–892) | `tendsto_norm_atTop_of_isPosMooreNehariSolC0`, `tendsto_eval_atTop_of_forall_Ico_isPosMooreNehariSolC0`, `exists_symmPosSol_family_blowUp` (`BlowUp.lean`) |
| Theorem 3.2 (lines 1162–1179) | `posSolComponent_one_eq`, `exists_metasolution_perturbation_sequences` (`MetasolutionPerturbation.lean`) |
| Theorem 4.1 (lines 1339–1343) | `exists_firstQuadrant_connecting_pair`, `exists_asymm_pos_multiplicity_fn_of_neg_lam`, `exists_asymm_pos_multiplicity_of_neg_lam` (`NegativeShooting.lean`) |
| Lemma 5.1 (lines 1569–1585) | `rescaledTimeMap_pos`, `strictAntiOn_rescaledTimeMap_radius`, `tendsto_rescaledTimeMap_atTop`, `tendsto_rescaledTimeMap_zero_right` (`RescaledTimeMap.lean`), `hasDerivAt_rescaledTimeMap_theta`, `hasDerivAt_rescaledTimeMap_pi_div_two` (`RescaledTimeRegularity.lean`) |
| Lemma 5.2 (lines 1646–1657) | `exists_threshold_rescaledTimeMap` (`RescaledTimeAsymptotics.lean`) |
| Proposition 5.1 (lines 1692–1703) | `exists_threshold_rescaledTimeProfile` (`RescaledTimeProfile.lean`) |
| Lemma 5.3 (lines 1738–1746) | `exists_mountain_climbing_rescaledTimeMap`, `exists_mountain_climbing_rescaledTimeMap_strict` (`RescaledTimeProfile.lean`) |
| Theorem 5.1 (lines 1785–1788) | `exists_asymm_shooting_angles_of_mem_Ioo_quarter_pi_sq`, `exists_pos_multiplicity_of_mem_Ioo_quarter_pi_sq` (`PositiveMultiplicity.lean`) |
