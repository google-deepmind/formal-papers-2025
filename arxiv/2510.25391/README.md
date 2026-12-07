# Formalization of `arXiv:2510.25391v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladimir Dorodnitsyn, Roman Kozlov, and Sergey Meleshko, *Symmetry
Approach to Integration of Ordinary Differential Equations with Retarded Argument*
(`arXiv:2510.25391v3`), formalized inside `namespace Papers.arxiv_2510_25391`.

## Formalization Notes

The notes below record two minor mathematical statement discrepancies encountered in the compiled
source (`OCNMP_template_SI_Bluman_Meleshko_16819.tex`,
`arXiv:2510.25391v3`, DOI `10.46298/ocnmp.16819`) under the paper's standing assumptions, together
with their compiling Lean 4 counterexamples and amended statements inside
`namespace Papers.arxiv_2510_25391`. Both discrepancies admit exact mathematical repairs and do not
affect any downstream results.

### 1. Subsection 3.2: Difference First Integral Example (`J_-` vs `J_+`)

- **Source location**: `OCNMP_template_SI_Bluman_Meleshko_16819.tex:968–981` (Example following the
  definition of a difference first integral in Subsection 3.2, `arXiv:2510.25391v3`).
- **Source statement**: For the two-delay second-order equation $\ddot{u}^+ = \ddot{u}^-$, the
  example states that $J = \ddot{u} - \ddot{u}^-$ is a difference first integral, i.e. satisfies
  $(S_+ - 1) J = 0$ on all solutions.
- **Discrepancy and repair**: On solutions of $\ddot{u}^+ = \ddot{u}^-$, the alternating quantity
  $J_- = \ddot{u} - \ddot{u}^-$ satisfies
  $$(S_+ + 1)(\ddot{u} - \ddot{u}^-) = (\ddot{u}^+ - \ddot{u}) + (\ddot{u} - \ddot{u}^-) = \ddot{u}^+ - \ddot{u}^- = 0,$$
  so $J_-$ is anti-periodic under $S_+$ and therefore $2\tau$-periodic
  (`shiftSumOp_examplePaperDifferenceIntegralJet_eq_zero`,
  `periodic_two_mul_examplePaperDifferenceIntegralJet`), rather than $\tau$-periodic unless a
  solution satisfies $2(\ddot{u} - \ddot{u}^-) = 0$. The symmetric sum
  $J_+ = \ddot{u} + \ddot{u}^-$ satisfies
  $$(S_+ - 1)(\ddot{u} + \ddot{u}^-) = (\ddot{u}^+ + \ddot{u}) - (\ddot{u} + \ddot{u}^-) = \ddot{u}^+ - \ddot{u}^- = 0$$
  on all solutions, making $J_+$ a genuine difference first integral
  (`isDifferenceFirstIntegral_exampleSumDifferenceIntegralJet`).
- **Formalized counterexample** (`Papers/arxiv_2510_25391/TwoDelayFirstIntegrals.lean`):
  - `exampleCounterexampleSol` defines $u(t) = -\cos t$, which is $C^\infty$
    (`contDiff_exampleCounterexampleSol`) and solves $\ddot{u}^+ = \ddot{u}^-$ globally on
    $\mathbb{R}$ for $\tau = \pi > 0$ (`isTwoDelaySecondOrderSolution_exampleCounterexampleSol`).
  - `shiftDiffOp_examplePaperDifferenceIntegralJet_counterexample` proves
    $(S_+ - 1) J_-(0) = -4 \neq 0$.
  - `not_isDifferenceFirstIntegral_examplePaperDifferenceIntegralJet` proves
    `¬ IsDifferenceFirstIntegral Real.pi exampleSymmetricTwoDelayRHS Set.univ examplePaperDifferenceIntegralJet`.

### 2. Subsection 5.5: Initial-Data Constants $(A, B)$ in the Lagrangian Oscillator Recursion

- **Source location**: `OCNMP_template_SI_Bluman_Meleshko_16819.tex:1823–1840`
  (equation (5.35) and the following display equations for $A$ and $B$, `arXiv:2510.25391v3`).
- **Source statement**: For the Lagrangian delay oscillator $L = \dot{u}\dot{u}^- - u u^-$
  (equation (5.28)), with first integrals
  $I_1 = \cos t(\dot{u}^+ + \dot{u}^-) + \sin t(u^+ + u^-)$ and
  $I_2 = \sin t(\dot{u}^+ + \dot{u}^-) - \cos t(u^+ + u^-)$ and initial data $u(t) = \varphi(t)$ on
  $[-2\tau, 0]$, the text states
  $$A = \dot{\varphi}(0) + \dot{\varphi}(-2\tau), \qquad B = -\varphi(0) - \varphi(-2\tau)$$
  for the constants $I_1 = A$ and $I_2 = B$ appearing in the shifted recursion (5.35):
  $$u(t) + u(t - 2\tau) = A \sin(t - \tau) - B \cos(t - \tau).$$
- **Discrepancy and repair**: Evaluating the conserved quantities $I_1(t)$ and $I_2(t)$ at $t = -\tau$
  (where $t + \tau = 0$ and $t - \tau = -2\tau$ both lie in the initial interval $[-2\tau, 0]$)
  yields the $\tau$-rotated formulas
  $$A = I_1(-\tau) = \cos\tau\bigl(\dot{\varphi}(0) + \dot{\varphi}(-2\tau)\bigr) - \sin\tau\bigl(\varphi(0) + \varphi(-2\tau)\bigr),$$
  $$B = I_2(-\tau) = -\sin\tau\bigl(\dot{\varphi}(0) + \dot{\varphi}(-2\tau)\bigr) - \cos\tau\bigl(\varphi(0) + \varphi(-2\tau)\bigr)$$
  (`lagOsc_constants_from_initial_data`, giving the full end-to-end recursive Cauchy solution
  `lagOsc_cauchy_n_step_of_elsgolts`). The unrotated formulas agree with $(I_1(-\tau), I_2(-\tau))$
  at $\tau = 2k\pi$ for $k \in \mathbb{Z}$ (`lagOsc_constants_from_initial_data_two_pi_int`), while
  for general $\tau > 0$ the rotation $(\cos\tau, \sin\tau)$ is required. (For comparison, the
  analogous Subsection 6.7 Hamiltonian oscillator formulas at
  `OCNMP_template_SI_Bluman_Meleshko_16819.tex:3092–3099` include the $\tau$-rotation, formalized
  directly in `hamOsc_constants_from_initial_data`.)
- **Formalized counterexample** (`Papers/arxiv_2510_25391/LagrangianOscillator.lean`):
  - `lagOsc_unrotated_initial_constants_counterexample` takes $\tau = \pi > 0$ and the smooth
    global Elsgolts solution $u(t) = \varphi(t) = \sin t$ (`isLagOscElsgoltsSolution_sin Real.pi`),
    showing $I_1(-\pi) = -2 \neq 2 = \dot{\varphi}(0) + \dot{\varphi}(-2\pi)$ and showing that
    substituting the unrotated constants $A' = 2$, $B' = 0$ into the step-one formula at
    $t = \pi/2 \in [0, 2\pi]$ yields $3 \neq 1 = \sin(\pi/2)$.

## Source & Attribution

- **Title**: *Symmetry Approach to Integration of Ordinary Differential Equations with Retarded Argument*
- **Author(s)**: Vladimir Dorodnitsyn, Roman Kozlov, Sergey Meleshko
- **Copyright**: Copyright © 2025 The authors. Distributed under a Creative Commons Attribution 4.0 International License
- **Source**: https://arxiv.org/abs/2510.25391 (`arXiv:2510.25391v3`); DOI: https://doi.org/10.46298/ocnmp.16819; Open Communications in Nonlinear Mathematical Physics, Special Issue in honour of George W Bluman (November 7, 2025) ocnmp:16819
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Coverage**: All formalizable mathematical definitions, lemmas, propositions, theorems,
  corollaries, remarks, and worked examples across Sections 2–6 of `arXiv:2510.25391v3`
  (`OCNMP_template_SI_Bluman_Meleshko_16819.tex`) are formalized
  on real trajectories `ℝ → ℝ` using `deriv`, `iteratedDeriv`, `HasDerivAt`, `ContDiff`,
  `intervalIntegral`, and variational Euler–Lagrange infrastructure, verified under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`). Sections 1 (Introduction) and 7
  (Concluding remarks, open research problems, and dedication) contain historical background and
  open problem proposals rather than theorems.
- **Formalization notes**: Two minor statement discrepancies in Subsections 3.2 and 5.5 are refuted with
  compiling smooth counterexamples and replaced by amended statements (see
  `## Formalization Notes`).

## Module Map

- [`Papers/arxiv_2510_25391.lean`](Papers/arxiv_2510_25391/): Root umbrella exporting all thirteen
  submodules.
- [`Papers/arxiv_2510_25391/TwoDelayFirstIntegrals.lean`](Papers/arxiv_2510_25391/TwoDelayFirstIntegrals.lean) — **Section 3 (Subsections 3.1–3.2)**:
  multivariable chain-rule uncurrying helpers (`uncurry2`, `uncurry3`, `uncurry6`, `uncurry9`,
  `uncurry10`), forward/backward shift operators, two-delay second-order DODEs, differential and
  difference first integrals, the $\ddot{u}^+ = \ddot{u}^-$ integral $I = \dot{u}^+ - \dot{u}^-$,
  the repaired difference first integral $J_+ = \ddot{u} + \ddot{u}^-$, and the smooth
  counterexample refuting $J_- = \ddot{u} - \ddot{u}^-$ (`not_isDifferenceFirstIntegral_examplePaperDifferenceIntegralJet`).
- [`Papers/arxiv_2510_25391/OneDelaySystems.lean`](Papers/arxiv_2510_25391/OneDelaySystems.lean) — **Section 2 (Subsections 2.1–2.3)**:
  first-, second-, and $N$-th-order one-delay differential systems, consistency equivalences for
  $N = 1$ and $N = 2$, linear superposition submodules (`linearHomogeneousSecondOrderSubmodule`,
  `linearHomogeneousNthOrderSubmodule`), and the illustrating constant-delay Lie symmetry reduction.
- [`Papers/arxiv_2510_25391/LiePointSymmetries.lean`](Papers/arxiv_2510_25391/LiePointSymmetries.lean) — **Section 4 (Subsections 4.1–4.2)**:
  total derivative operators, first and second prolongations, the two-delay infinitesimal invariance
  criterion, delay-grid uniformity (`xi_second_diff_eq_zero_iff_periodic_affine`), and four-point
  time-scale homogeneity (`xi_preserves_time_ratio_iff_affine`).
- [`Papers/arxiv_2510_25391/LagrangianVariational.lean`](Papers/arxiv_2510_25391/LagrangianVariational.lean) — **Subsections 5.1–5.3**:
  ODE Euler–Lagrange and Du Bois-Reymond equations (`odeEulerLagrange`, `odeDuBoisReymond`),
  delay action functional, Elsgolts variational equation and horizontal time variation, and
  elementary/integral invariance of delay Lagrangians (`lagrangian_invariance_iff`,
  `lagrangian_integral_invariance_iff`).
- [`Papers/arxiv_2510_25391/LagrangianNoether.lean`](Papers/arxiv_2510_25391/LagrangianNoether.lean) — **Subsection 5.4 & Subsection 5.2 stationarity**:
  Lagrangian Noether currents $C$ and $P$ at trajectory and jet levels, Noether's operator identity
  (`lagrangian_noether_identity_shiftDiffOp`), Noether-type conservation theorems
  (`lagrangian_noether_theorem`, `lagrangian_noether_divergence`), first-integral corollaries, and
  integral first-variation characterizations of local extrema.
- [`Papers/arxiv_2510_25391/LagrangianOscillator.lean`](Papers/arxiv_2510_25391/LagrangianOscillator.lean) — **Subsection 5.5**:
  delay oscillator $L = \dot{u}\dot{u}^- - u u^-$, Elsgolts equation (5.30), symmetries
  $X_1..X_4$, first integrals $I_1..I_3$, counterexample showing vertical variation does not imply
  horizontal variation (`lagOsc_vertical_not_implies_horizontalVar`), proof that $2L$ is not a total
  plus shift-difference divergence (`lagOsc_two_mul_not_divergence`), $n$-step algebraic Cauchy
  recursion (`lagOsc_cauchy_n_step_of_elsgolts`), and the Subsection 5.5 initial-data formalization note
  counterexample (`lagOsc_unrotated_initial_constants_counterexample`).
- [`Papers/arxiv_2510_25391/HamiltonianLegendre.lean`](Papers/arxiv_2510_25391/HamiltonianLegendre.lean) — **Subsections 6.1–6.3**:
  ODE canonical Hamiltonian equations and Legendre transform, delay Hamiltonian functional and
  variational equations (6.10)–(6.15), delay Legendre transforms (6.16)–(6.20), and
  compatibility/equivalence between quadratic delay Lagrangians and Hamiltonians.
- [`Papers/arxiv_2510_25391/HamiltonianSymmetries.lean`](Papers/arxiv_2510_25391/HamiltonianSymmetries.lean) — **Subsection 6.4**:
  phase-space generators $(\xi, \eta, \nu)$, prolongations $\zeta_\eta, \zeta_\nu$, and
  elementary/integral invariance criteria for delay Hamiltonian actions
  (`hamiltonian_invariance_iff`, `hamiltonian_integral_invariance_iff`).
- [`Papers/arxiv_2510_25391/HamiltonianFirstIntegrals.lean`](Papers/arxiv_2510_25391/HamiltonianFirstIntegrals.lean) — **Subsection 6.5**:
  nine-argument phase-space differential first integrals and ten-argument difference first integrals.
- [`Papers/arxiv_2510_25391/HamiltonianNoether.lean`](Papers/arxiv_2510_25391/HamiltonianNoether.lean) — **Subsection 6.6**:
  Hamiltonian Noether currents, Hamiltonian operator identity (`hamiltonian_noether_identity`),
  Noether theorem (`hamiltonian_noether_theorem`), divergence invariance generalizations, and
  constant-delay canonical specializations (`hamiltonian_noether_theorem_canonical_zero_xi`).
- [`Papers/arxiv_2510_25391/HamiltonianStationarity.lean`](Papers/arxiv_2510_25391/HamiltonianStationarity.lean) — **Subsection 6.2 stationarity**:
  integral first-variation identity and fundamental-lemma characterizations of the delay Hamiltonian
  variational operators (`delay_canonical_eq_zero_on_iff_variations`,
  `hamLocalExtremal_eq_zero_on_iff_orbit_variation`).
- [`Papers/arxiv_2510_25391/HamiltonianOscillator.lean`](Papers/arxiv_2510_25391/HamiltonianOscillator.lean) — **Subsection 6.7 (Part 1)**:
  Hamiltonian $H = p p^- + q q^-$, equivalence between (6.43) and Elsgolts (6.39), Lie
  symmetries $X_1..X_5$, proof that $X_5$ has no Lagrangian point counterpart
  (`hamOsc_X5_not_lagrangian_point_symmetry`), and first integrals $I_1, I_2$.
- [`Papers/arxiv_2510_25391/HamiltonianOscillatorIntegration.lean`](Papers/arxiv_2510_25391/HamiltonianOscillatorIntegration.lean) — **Subsection 6.7 (Part 2)**:
  non-conservation witnesses for $X_3, X_4, X_5$, proof that $2\tilde{H}$ is not a divergence
  (`hamOsc_two_mul_tilde_not_divergence`), off-shell impossibility theorems for converting the $X_5$
  differential-difference terms (`hamOsc_X5_shiftDiffOp_P5_not_exact_deriv`,
  `hamOsc_X5_deriv_C5_not_exact_shiftDiff`), algebraic elimination (6.49)–(6.50), and
  end-to-end $n$-step Cauchy integration (`hamOsc_cauchy_n_step_of_canonical`).
- `## Formalization Notes` — Statement discrepancies and compiling counterexamples for
  Subsections 3.2 and 5.5.
