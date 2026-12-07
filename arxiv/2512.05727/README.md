# Modified Global Finite-Time Quasi-Continuous Second-Order Robust Feedback Control

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: Modified global finite-time quasi-continuous second-order robust feedback control
- **Authors**: Michael Ruderman, Denis Efimov
- **Preprint**: `arXiv:2512.05727v1` (`math.OC`, 2025-12-05), <https://arxiv.org/abs/2512.05727>
- **Compiled source file**: `IFACWC26_paperA_v1.tex`

All declarations are isolated inside `namespace Papers.arxiv_2512_05727`, stated on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`ODE.scalarSgn`, `ODE.setValuedSgn`,
`ODE.IsNonautDiffInclusionSolFrom`, `ODE.IsClassKInf`, `ODE.IsUniformGlobalAsympStableFrom`,
`ODE.IsUniformGlobalFiniteTimeAttractiveFrom`), and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Scope & Summary of Formalized Results

Every formalizable mathematical definition, lemma, proposition, remark, theorem, and numerical
gain verification in the compiled LaTeX source (`IFACWC26_paperA_v1.tex`, lines 1–507) is
formalized:

1. **`Papers/arxiv-2512.05727/System.lean`** (Sections 2–3):
   - Planar regions `quadrantU` ($x_1 x_2 \ge 0$), `quadrantC` ($x_1 x_2 < 0$),
     `regionCa` ($x_1 x_2 < 0 \land x_2^2 < 2\gamma |x_1|$), and `switchingAxes` ($x_1 = 0 \vee x_2 = 0$).
   - Modified quasi-continuous feedback control `controlLaw`
     ($u = -\gamma\,\mathrm{sign}(x_1) - \mathrm{dampingTerm}(x)$) and Filippov differential inclusion
     `modifiedQCInclusion`, compared with Levant's quasi-continuous second-order sliding-mode
     controller (`previousControlLaw`, `previousQCInclusion`).
   - Exact coincidence on `quadrantC` (`controlLaw_eq_previous_on_C`,
     `modifiedQCInclusion_eq_previous_on_C`, `isModifiedQCSol_iff_previous_of_mem_C`), strict
     difference on `quadrantU \ {0}` (`controlLaw_ne_previous_on_U`), boundedness on `quadrantU`
     (`abs_controlLaw_le_on_U`), and the parabolic finite-time reaching lower bound in `quadrantU`
     (`reaching_time_lower_bound_in_U`, `reaching_time_lower_bound_of_sol_in_U`).

2. **`Papers/arxiv-2512.05727/UnperturbedEnergy.lean`** (Section 3, Remark 3, Remark 4):
   - Unperturbed energy function `unperturbedEnergy` ($E(x) = \gamma |x_1| + \tfrac{1}{2} x_2^2$),
     nonincrease along unperturbed Filippov trajectories
     (`antitoneOn_unperturbedEnergy_of_isModifiedQCSol`), uniqueness of the zero equilibrium
     (`eq_zero_of_isModifiedQCSol_zero_origin`), and instantaneous exit from the $x_1$-axis
     (`instantaneous_exit_from_x1_axis`, Remark 4).
   - Closed-form parabolic trajectories `quadrantISol` and `quadrantIIISol` in `quadrantU` and
     finite transient time `transientTimeU` into `quadrantC`
     (`eqOn_quadrantISol_of_mem_quadrantI`, `sol_quadrantU_reaches_x1_axis`).

3. **`Papers/arxiv-2512.05727/Unperturbed.lean`** (Section 3, Proposition 1, Remark 3.2, Section 3.3):
   - Closed-form harmonic trajectories `harmonicSolIV` and `harmonicSolII` in `regionCa`
     (`prop1_harmonicSolIV_mem_regionCa`, `prop1_harmonicSolIV_isModifiedQCSol`,
     `prop1_harmonicSolIV_reaches_zero_at_repairedConvergenceTimeCa`, and symmetric results for
     `harmonicSolII`).
   - Global finite-time convergence theorem `unperturbed_finite_time_convergence` for the
     unperturbed closed-loop system (`d = 0`, `γ > 0`), including invariance of `regionCa` after
     `transientTimeU` (`unperturbedSol_mem_regionCa_after_transientTime`) and numerical gain
     admissibility `section3_numerical_gain_admissible` ($\gamma = 100$ in Section 3.3).

4. **`Papers/arxiv-2512.05727/SwitchedLyapunov.lean`** (Section 4):
   - Strict homogeneous switched Lyapunov function `switchedLyapunovV a η ε`
     ($V(x) = \tfrac{1}{2}\xi(x)^\top P(x) \xi(x)$ with
     $\xi(x) = (\sqrt{|x_1|}\,\mathrm{sign}(x_1), x_2)^\top$,
     $P = \begin{pmatrix} 2a & \varepsilon \\ \varepsilon & 1 \end{pmatrix}$ on `quadrantC` and
     $P = \begin{pmatrix} 2a & 0 \\ 0 & 1 \end{pmatrix}$ on `quadrantU`).
   - Quadratic form identity (`switchedLyapunovV_eq_quadForm`), global continuity across the
     switching axes (`continuous_switchedLyapunovV`), class-$\mathcal{K}_\infty$ sandwich bounds
     (`switchedLyapunovV_sandwich_bounds`), sector derivative bounds in `quadrantC`
     (`hasDerivAt_switchedLyapunovV_le_on_C`) and the interior of `quadrantU`
     (`hasDerivAt_switchedLyapunovV_le_on_interior_U`), and global monotonicity across switching
     axes (`antitoneOn_switchedLyapunovV_of_ae_deriv_nonpos`).

5. **`Papers/arxiv-2512.05727/PerturbedSolutions.lean`** & **`Papers/arxiv-2512.05727/PerturbedConvergence.lean`** (Section 4.1):
   - Analysis of the unperturbed Lyapunov candidate `lyapunovVOld`
     ($\gamma > D^{1.5} + D + \tfrac{1}{2}$, `gammaOldThreshold`), showing that `lyapunovVOld`
     fails to decrease monotonically in `quadrantU` (`lyapunovVOld_not_antitone_on_U`) and
     `unperturbedEnergy` fails to decrease monotonically under perturbations
     (`perturbed_energy_not_nonincreasing_witness`), while trajectories still exit `quadrantU` in
     finite time (`perturbed_exits_quadrantU_finite_time`) and `lyapunovVOld` yields uniform
     global finite-time attractiveness of the origin
     (`perturbed_quadrantC_invariant_and_finite_time`,
     `perturbed_uniform_global_finite_time_attractive`).

6. **`Papers/arxiv-2512.05727/LyapunovStability.lean`** (Section 4.2, Main Theorem, Section 4.3):
   - Switched strict homogeneous Lyapunov function `lyapunovVNew` ($a = \gamma - D - \eta$) and
     gain threshold `gammaNewThreshold` ($\gamma > 2\sqrt{2}D^{1.5} + D + \tfrac{1}{2}$).
   - Existence of admissible parameters $(\eta, \varepsilon)$ (`exists_lyapunovVNew_params`),
     global nonincrease along all perturbed Filippov trajectories
     (`antitoneOn_lyapunovVNew_of_isModifiedQCSol`), the main theorem establishing both uniform
     global asymptotic stability and uniform global finite-time attractiveness
     (`main_theorem_uniform_global_asymp_stable`), and numerical gain admissibility for
     Section 4.3 (`section4_numerical_gains_admissible`, $D = 100$,
     $\gamma = 2929 > \gamma_{\mathrm{new}}$, $\gamma = 150 < \gamma_{\mathrm{old}}$).

7. **`Papers/arxiv-2512.05727/Errata.lean`** & **`## Formalization Notes`**:
   - Formal counterexamples and amended statements for three minor algebraic/boundary
     discrepancies in `arXiv:2512.05727v1`.

## Formalization Notes

During the Lean 4 formalization of Michael Ruderman and Denis Efimov, *"Modified global finite-time
quasi-continuous second-order robust feedback control"* (`arXiv:2512.05727v1`, compiled source
`IFACWC26_paperA_v1.tex`), three minor algebraic and boundary
statement discrepancies were identified and resolved. Each item below has a formal counterexample
and amended statement in `Papers/arxiv-2512.05727/Errata.lean`.

---

### 1. Finite-Time Convergence Formula $T_{C_a}$ in Remark 3.2 (`arXiv:2512.05727v1`, lines 249–255)

- **Location**: Section 3.2, Remark 3.2 (`IFACWC26_paperA_v1.tex`, lines 249–255, Eq. (17)).
- **Source statement**: For a trajectory in the IV. quadrant starting in
  $C_a = \{(x_1, x_2) \in C : x_2^2 < 2\gamma |x_1|\}$ governed by Proposition 1
  ($x_1(t) = -\frac{\gamma}{\omega^2}\cos(\omega t + \phi) + B$,
  $x_2(t) = \frac{\gamma}{\omega}\sin(\omega t + \phi)$ with
  $B = \frac{\gamma x_1^2(0)}{2\gamma x_1(0) - x_2^2(0)}$,
  $\phi = \pi + \arccos(1 - \frac{x_2^2(0)}{\gamma x_1(0)})$, and $\omega = \sqrt{\gamma / B}$),
  Remark 3.2 solves the terminal condition $\cos(\omega T_{C_a} + \phi) = 1$ in Eq. (16) and
  prints the convergence time as
  $$T_{C_a} = x_1(0)\,\frac{\pi - \arccos\!\left(1 - \dfrac{x_2^2(0)}{\gamma x_1(0)}\right)}{\sqrt{\gamma x_1(0) - x_2^2(0)}}.$$
- **Note**: Substituting $B = \frac{\gamma x_1^2(0)}{2\gamma x_1(0) - x_2^2(0)}$ into
  $\omega = \sqrt{\gamma / B}$ gives
  $$\omega = \frac{\sqrt{2\gamma x_1(0) - x_2^2(0)}}{x_1(0)},$$
  so solving $\omega T_{C_a} + \phi = 2\pi$ yields
  $$T_{C_a} = \frac{2\pi - \phi}{\omega} = x_1(0)\,\frac{\pi - \arccos\!\left(1 - \dfrac{x_2^2(0)}{\gamma x_1(0)}\right)}{\sqrt{2\gamma x_1(0) - x_2^2(0)}}.$$
  The printed denominator $\sqrt{\gamma x_1(0) - x_2^2(0)}$ omits the factor of $2$ in
  $2\gamma x_1(0) - x_2^2(0)$: it becomes non-real on the outer half
  $\gamma |x_1(0)| \le x_2^2(0) < 2\gamma |x_1(0)|$ of $C_a$, and even where
  $\gamma x_1(0) - x_2^2(0) > 0$, evaluating `harmonicSolIV` at `printedConvergenceTimeCa` misses
  the origin.
- **Formal verification**:
  - Positive-radicand counterexample at $\gamma = 2$, $x(0) = (1, -1) \in C_a$:
    `erratum_rem5_positive_radicand_counterexample` (`Papers/arxiv-2512.05727/Errata.lean`).
  - Negative-radicand boundary check at $\gamma = 1$, $x(0) = (1, -5/4) \in C_a$:
    `erratum_rem5_nonpos_radicand_counterexample` (`Papers/arxiv-2512.05727/Errata.lean`).
  - Amended formula `repairedConvergenceTimeCa` and exact terminal arrival proofs:
    `repairedConvergenceTimeCa_eq_phase_div_freq`,
    `prop1_harmonicSolIV_reaches_zero_at_repairedConvergenceTimeCa`, and
    `prop1_harmonicSolII_reaches_zero_at_repairedConvergenceTimeCa`
    (`Papers/arxiv-2512.05727/Unperturbed.lean`).

---

### 2. Switching-Axis Exit Direction on the Punctured $x_1$-Axis (`arXiv:2512.05727v1`, lines 348–351)

- **Location**: Section 4.1 (`IFACWC26_paperA_v1.tex`, lines 348–351).
- **Source statement**: For $\gamma > D$, the text states that the system can stay on the axes
  $x_1 = 0$ or $x_2 = 0$ outside the origin during an isolated instant of time only, saying that
  in both cases $\dot{x}_1$ and $\dot{x}_2$ are separated from zero, respectively, which forces the
  system to enter the interior of $U = \{x \in \mathbb{R}^2 : x_1 x_2 \ge 0\}$.
- **Note**: On the punctured $x_2$-axis ($x_1 = 0$, $x_2 \ne 0$), $\dot{x}_1 = x_2 \ne 0$
  does drive trajectories immediately into $\operatorname{int}(U) = \{x_1 x_2 > 0\}$. However, on
  the punctured $x_1$-axis ($x_2 = 0$, $x_1 \ne 0$), $\dot{x}_2 = -\gamma\,\mathrm{sign}(x_1) + d(t)$
  has the opposite sign to $x_1$, so $x_1(t) x_2(t)$ becomes strictly negative for small $t > 0$
  and trajectories immediately enter the open convergence set $C = \{x_1 x_2 < 0\}$ (outside
  $\operatorname{int}(U)$).
- **Formal verification**:
  - Concrete and general counterexamples on the punctured $x_1$-axis:
    `erratum_sec4_axis_entry_counterexample` and
    `erratum_sec4_x1_axis_exit_not_mem_interior_quadrantU` (`Papers/arxiv-2512.05727/Errata.lean`).
  - Repaired axis-crossing lemmas for both coordinate axes:
    `instantaneous_exit_from_x1_axis` (`Papers/arxiv-2512.05727/UnperturbedEnergy.lean`),
    `perturbed_instantaneous_exit_from_x1_axis` and
    `perturbed_instantaneous_entry_from_x2_axis` (`Papers/arxiv-2512.05727/PerturbedSolutions.lean`),
    and `antitoneOn_switchedLyapunovV_of_ae_deriv_nonpos`
    (`Papers/arxiv-2512.05727/SwitchedLyapunov.lean`).

---

### 3. Auxiliary Parameter Interval for $\eta$ in Section 4.2 (`arXiv:2512.05727v1`, line 437)

- **Location**: Section 4.2 (`IFACWC26_paperA_v1.tex`, line 437).
- **Source statement**: Under $\gamma > 2\sqrt{2}D^{1.5} + D + \frac{1}{2}$ (Theorem 4.1),
  line 437 writes $\min\{\frac{2}{3}, \sqrt{2(\gamma - D - \eta)}\} = \frac{2}{3}$ for
  $\eta \in (0, \frac{1}{3})$.
- **Note**: For small $D > 0$ and $\gamma$ close to $2\sqrt{2}D^{1.5} + D + \frac{1}{2}$,
  choosing $\eta \in [\frac{5}{18}, \frac{1}{3})$ makes $2(\gamma - D - \eta) < \frac{4}{9}$, so
  $\sqrt{2(\gamma - D - \eta)} < \frac{2}{3}$. Restricting $\eta$ to $(0, \frac{5}{18})$
  guarantees $2(\gamma - D - \eta) > 1 - \frac{5}{9} = \frac{4}{9}$ and therefore
  $\min\{\frac{2}{3}, \sqrt{2(\gamma - D - \eta)}\} = \frac{2}{3}$ uniformly for all $D \ge 0$.
- **Formal verification**:
  - Counterexample at $D = 1/1000$, $\gamma = 13/25$, $\eta = 3/10 \in (0, 1/3)$:
    `erratum_sec4_eta_min_counterexample` (`Papers/arxiv-2512.05727/Errata.lean`).
  - Repaired minimum identity on $\eta \in (0, 5/18)$ and parameter existence proof:
    `repaired_eta_min_eq` (`Papers/arxiv-2512.05727/Errata.lean`) and
    `exists_lyapunovVNew_params` (`Papers/arxiv-2512.05727/LyapunovStability.lean`).

## Source & Attribution

- **Title**: *Modified global finite-time quasi-continuous second-order robust feedback control*
- **Author(s)**: Michael Ruderman, Denis Efimov
- **Copyright**: Copyright © 2025 Michael Ruderman, Denis Efimov (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2512.05727> (`arXiv:2512.05727v1`; arXiv math.OC (2025))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (with three minor source discrepancies documented in `## Formalization Notes` and proved in `Papers/arxiv-2512.05727/Errata.lean`). No endorsement by or affiliation with the original authors or copyright holders is implied.
