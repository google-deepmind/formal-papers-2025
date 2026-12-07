# Large-Order Perturbation Theory of Linear Eigenvalue Problems (`arXiv:2509.14763`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stephen Jonathan Chapman, *"Large-order perturbation theory of linear eigenvalue problems"* (`arXiv:2509.14763v2`, `math.CA`, 2025; revised 2026), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Large-order perturbation theory of linear eigenvalue problems*
- **Author(s)**: Stephen Jonathan Chapman
- **Copyright**: Copyright © 2025–2026 Stephen Jonathan Chapman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.14763 (`arXiv:2509.14763v2`); arXiv math.CA (2025; revised 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All declarations are verified under standard Lean axioms inside `namespace Papers.arxiv_2509_14763` (supported by reusable Gamma-Pochhammer asymptotics in `PaperLib.Analysis.SpecialFunctions.PochhammerAsymptotics`), with zero `sorry`s and zero unproved asymptotic assumptions:

1. **Special Functions & Real/Complex Boundary-Layer Integrals (`SpecialFunctions.lean`, `ComplexSpecialFunctions.lean`)**:
   - Real and complex exponential integrals `expIntegral` and `complexExpIntegral` ($\mathrm{Ei}$), exact derivatives, logarithmic-singularity limits as $\xi \to 0$, regularity selection $\alpha_2 = -1$ (`bhBoundaryLayer_regularity_iff`), and large-argument asymptotics (`tendsto_expIntegral_div_exp_div_self`, `tendsto_complexExpIntegral_div`).
   - Real and complex Gaussian and Dawson-type iterated boundary-layer integrals (`aoComplementary`, `aoParticular`, `aoBoundaryLayer`, `rwComplementary`, `rwParticular`, `rwBoundaryLayer`), exact ODE verification, complex quadrant-1/quadrant-3 Stokes asymptotics (`tendsto_aoBoundaryLayerComplex_div_q1`, `tendsto_aoBoundaryLayerComplex_div_q3`), and real-axis $\xi \to \pm\infty$ asymptotics (`tendsto_rwBoundaryLayer_div_atBot`, `tendsto_rwBoundaryLayer_div_atTop`).

2. **Example 1 — Simplified Black Holes (`BlackHoleExample.lean` and `BlackHole*.lean`, Section 2)**:
   - Unconditionally proves the inner polynomial perturbation recurrence (`bhCoeff`, `bhEigenvalue`, `bhPoly`, `bhPoly_ode`), outer leading-order, singulant, amplitude, and logarithmic particular ODEs, inner Pochhammer closed form near $X = 1$ (`bhInnerCoeff_eq_ascPochhammer`), Stokes multiplier limit $\Lambda = -\frac{1}{4\sqrt{2}\pi}$ (`tendsto_bhInnerCoeff_div_gamma`), and boundary-layer regularity and Van Dyke matching $\Omega = -2\Lambda = \frac{1}{2\sqrt{2}\pi}$ (`bhBoundaryLayer_matching`).
   - Unconditionally proves the large-order eigenvalue asymptotic theorem `blackHoleEigenvalueAsymptotic` ($\omega_n \sim \frac{(-1)^n \Gamma(n)}{2\sqrt{2}\pi}$ as $n \to \infty$, Eq. `(17)`, label `ex2omegan`) directly from the nonlinear finite-difference recurrence via an exact finite rational certificate ($1 \le n \le 44$) and a Padé-rationalized decaying Lyapunov barrier ($n \ge 45$).

3. **Example 2 — Anharmonic Oscillator (`AnharmonicOscillator.lean` and `Anharmonic*.lean`, Section 3)**:
   - Unconditionally proves the Bender–Wu inner recurrence and polynomial ODEs (`aoCoeff_rec`, `aoEigenvalue_succ`, `aoPoly_ode`), outer WKB eikonal and transport equations (`aoWkbPhase_eikonal`, `aoWkbAmp_transport`), inner turning-point Pochhammer closed form near $X = \mathrm{i}$ (`aoInnerCoeff_eq_pochhammer`), Stokes multiplier limit $\Lambda = \frac{1}{\pi\sqrt{2}}$ (`tendsto_aoStokesMultiplier`), and complex Q1/Q3 boundary-layer Stokes matching $\alpha_2 = 0$, $\Omega = -\frac{\sqrt{6}}{\pi^{3/2}}$ (`aoStokesMatching_system`).
   - Unconditionally proves the Bender–Wu large-order eigenvalue asymptotic theorem `anharmonicOscillatorBenderWuAsymptotic` ($\lambda_n \sim \frac{(-1)^{n+1}\sqrt{6}}{\pi^{3/2}} 3^n \Gamma(n + 1/2)$ as $n \to \infty$, Eq. `(41)`, label `ex3lambdan`) directly from the nonlinear Bender–Wu recurrence via a finite interval certificate ($1 \le n \le 35$) and two-sided Lyapunov barrier contraction ($n \ge 36$).

4. **Example 3 — Simplified Rossby Waves (`RossbyWaves.lean` and `RossbyRecurrenceBounds.lean`, Section 4)**:
   - Unconditionally proves the coupled odd/even inner perturbation recurrences and polynomial ODEs (`rwOddCoeff_recurrence`, `rwEvenCoeff_recurrence`, `rwPoly_odd_ode`, `rwPoly_even_ode`), outer singulant, amplitude, and first-order ODEs, inner logarithmic-exponential integral solution near $X = -1$ (`rwInnerZero_ode`) yielding $\Lambda = -\frac{1}{2}$ (`rwStokesMultiplier_matching`), and real-axis $\xi \to \pm\infty$ boundary-layer Stokes matching $\alpha_2 = -\frac{\sqrt{\pi}}{2}$, $\Omega = \frac{1}{\sqrt{\pi}}$ (`rwStokesMatching_from_limits`).
   - Unconditionally proves the large-order eigenvalue asymptotic theorem `rossbyWaveEigenvalueAsymptotic` ($\lambda_n \sim \frac{\Gamma(n - 1/2)}{\sqrt{\pi}}$ as $n \to \infty$, Eq. `(54)`, label `ex4omegan`) directly from the coupled nonlinear recurrences.

5. **Example 4 — Divergence Driven by Two Singularities (`TwoSingularities.lean` and `TwoSingularities*.lean`, Section 5)**:
   - Unconditionally proves the inner recurrence and polynomial ODEs (`tsCoeff_recurrence`, `tsPoly_ode`), outer square-root, complex singulant, amplitude transport, and logarithmic particular ODEs (`tsOuterLeading_ode`, `hasDerivAt_tsSingulant₁`, `tsOuterAmplitude_ode`, `tsOuterParticularZero_ode`, `tsOuterParticularOne_ode`), inner Pochhammer expansion near $X = -c + \mathrm{i} b$ (`tsInnerCoeff_eq_ascPochhammer`) yielding conjugate complex Stokes multipliers $\Lambda_1, \Lambda_2$, and complex boundary-layer homogeneous/particular ODEs and Stokes matching (`tsBoundaryLayerHomogeneous_ode`, `tendsto_tsBoundaryLayerHomogeneous_asymptotic`, `tsStokesMatching_alpha₂`).
   - Unconditionally proves the oscillatory large-order eigenvalue asymptotic theorem `twoSingularityEigenvalueAsymptotic` ($\omega_n = \text{oscillatory matched term} + o(\Gamma(n)/|\chi_0|^n)$ as $n \to \infty$ for all $b \neq 0$ and $c > 0$, Eq. `(65)`, label `ex5:ans`) via inverse-singulant conformal continuation on a symmetric Pac-Man domain, two-branch Darboux transfer, regularized `z`-Taylor transport-convolution reduction, polynomial-to-uniform Pass 1 bootstrap, and decoupled Pass 2 barrier contraction.

## Formalization Notes

Documented statement discrepancies and domain clarifications relative to Stephen Jonathan Chapman, *"Large-order perturbation theory of linear eigenvalue problems"* (`arXiv:2509.14763v2`, source `DivergentEigenvaluesRevision.tex`):

1. **Section 2.2, lines 326–327 (Sign in the logarithmic particular-solution ODEs)**:
   - **Compiled source statement**: After writing $X(Q + 2(1 - X)Q') = 2(1 - X)^{3/2}$ on line 321, lines 326–327 display a minus sign in both component equations:
     $$X(Q_0 - 2(1 - X)Q_0') = 0, \qquad X(Q_1 - 2(1 - X)Q_1') = 2(1 - X)^{3/2},$$
     followed on line 330 by $Q_0 \log n + Q_1 = (1 - X)^{1/2}(C_0 \log n + C_1 + \log X)$.
   - **Discrepancy**: For $Q_0(X) = C_0(1 - X)^{1/2}$ with $C_0 \neq 0$ and $X \in (0, 1)$, one has $Q_0'(X) = -\frac{1}{2}C_0(1 - X)^{-1/2}$, so $X(Q_0(X) - 2(1 - X)Q_0'(X)) = 2 C_0 X (1 - X)^{1/2} \neq 0$.
   - **Counterexample & sharp repair**: `Papers.arxiv_2509_14763.bhOuterParticularZero_sign_counterexample` (`Papers/arxiv_2509_14763/BlackHoleExample.lean`) verifies at $X = 1/2$, $C_0 = 1$ that $X(Q_0(X) - 2(1 - X)Q_0'(X)) = 1 / \sqrt{2} \neq 0$. Restoring the plus sign from line 321 yields $X(Q_0(X) + 2(1 - X)Q_0'(X)) = 0$ and $X(Q_1(X) + 2(1 - X)Q_1'(X)) = 2(1 - X)^{3/2}$ for $0 < X < 1$, proved in `bhOuterParticularZero_ode` and `bhOuterParticularOne_ode`.

2. **Section 5.1, line 1162 (Sign of the first-order inner polynomial $g_1(x)$)**:
   - **Compiled source statement**: For the first-order inner differential equation (line 1159)
     $$-\frac{c x}{b^2 + c^2} + (-\omega_1 + x g_1') + (x g_1')' = 0,$$
     line 1162 states $g_1 = -\frac{c x}{b^2 + c^2}$ and $\omega_1 = \frac{c}{b^2 + c^2}$.
   - **Discrepancy**: Substituting $g_1(x) = -\frac{c x}{b^2 + c^2}$ and $\omega_1 = \frac{c}{b^2 + c^2}$ gives $x g_1' = -\frac{c x}{b^2 + c^2}$ and $(x g_1')' = -\frac{c}{b^2 + c^2}$, so the left-hand side of line 1159 evaluates to $-\frac{2 c (x + 1)}{b^2 + c^2} \neq 0$ whenever $c \neq 0$ and $x \neq -1$.
   - **Counterexample & sharp repair**: `Papers.arxiv_2509_14763.tsPoly_one_sign_counterexample` (`Papers/arxiv_2509_14763/TwoSingularitiesRecurrence.lean`) verifies at $b = 1$, $c = 1$ that $g_1(x) = -\frac{c}{b^2 + c^2} x$ fails the first-order inner differential equation. With the repaired sign $g_1(x) = +\frac{c}{b^2 + c^2} x$ and $\omega_1 = \frac{c}{b^2 + c^2}$, the equation holds identically (`tsEigenvalue_one` and `tsPoly_one`).

3. **Section 5.2, Eq. `(60)` (Missing square root in the denominator of $Q_0 \log n + Q_1$)**:
   - **Compiled source statement**: Solving the particular-solution ODEs
     $$\frac{b^2 + (c + X)^2}{b^2 + c(c + X)}(-Q_0 + X Q_0') + Q_0 = 0, \qquad \frac{b^2 + (c + X)^2}{b^2 + c(c + X)}(-Q_1 + X Q_1') + Q_1 = \frac{b^2 + (c + X)^2}{b^2 + c(c + X)} g_0$$
     with $g_0(X) = \frac{\sqrt{b^2 + (c + X)^2}}{\sqrt{b^2 + c^2}}$ (Eq. `(58)`, label `ex5:g0outer`), the text displays
     $$Q_0 \log n + Q_1 = \frac{\sqrt{b^2 + (c + X)^2}}{b^2 + c^2}\left(\log X + C_0 \log n + C_1\right),$$
     and repeats the denominator $b^2 + c^2$ in Eq. `(60)`.
   - **Discrepancy**: Substituting $Q_1(X) = \frac{\sqrt{b^2 + (c + X)^2}}{b^2 + c^2}(\log X + C_1)$ into the $Q_1$ ODE yields $\frac{b^2 + (c + X)^2}{b^2 + c(c + X)} \frac{\sqrt{b^2 + (c + X)^2}}{b^2 + c^2}$, which differs from $\frac{b^2 + (c + X)^2}{b^2 + c(c + X)} g_0(X)$ by a factor of $\frac{1}{\sqrt{b^2 + c^2}}$ whenever $b^2 + c^2 \neq 1$.
   - **Counterexample & sharp repair**: `Papers.arxiv_2509_14763.tsOuterParticularOne_denom_counterexample` certifies that the unrooted denominator $b^2 + c^2$ fails the $Q_1$ ODE. Replacing $b^2 + c^2$ by $\sqrt{b^2 + c^2}$ in $Q_0 \log n + Q_1$ restores consistency with both Eq. `(58)` (`ex5:g0outer`) and the inner limit Eq. `(64)` (`outin4`), as proved in `tsOuterParticularOne_ode`.

4. **Section 5.4, Eq. `(65)` (`ex5:ans`) (Parameter domain $b \neq 0$, $c > 0$ in `twoSingularityEigenvalueAsymptotic`)**:
   - In Section 5, the conjugate turning points $X = -c \pm \mathrm{i} b$ lie strictly in the open left half-plane (avoiding the real semi-axis $(-\infty, 0]$ only when $b \neq 0$ and placing the real turning-point projection at $-c < 0$ when $c > 0$; at $b = 0$ the oscillatory pair coalesces on the integration ray and `tsOscillatoryAsymptoticTerm` vanishes identically). Accordingly, `twoSingularityEigenvalueAsymptotic` states these standing geometric hypotheses `(hb : b ≠ 0) (hc : 0 < c)` explicitly.

## Module Map

- `Papers/arxiv_2509_14763.lean` — root umbrella module importing all paper modules.
- `Papers/arxiv_2509_14763/SpecialFunctions.lean`, `ComplexSpecialFunctions.lean`, & `ErfcBounds.lean` — real and complex exponential integrals `Ei`, complementary error function bounds, and Gaussian/Dawson boundary-layer integrals with Stokes asymptotics.
- `Papers/arxiv_2509_14763/FactorialBounds.lean` — shared factorial, binomial, harmonic, and half-integer Gamma majorant bounds.
- `Papers/arxiv_2509_14763/BlackHoleExample.lean` (`BlackHoleTemplate.lean`, `BlackHoleAsymptotics.lean`, `BlackHoleFiniteCheck.lean`, `BlackHoleConvergence.lean`) — Section 2 simplified black-hole model and unconditional proof of `blackHoleEigenvalueAsymptotic`.
- `Papers/arxiv_2509_14763/AnharmonicOscillator.lean` (`AnharmonicTemplate.lean`, `AnharmonicAsymptotics.lean`, `AnharmonicFiniteCheck.lean`, `AnharmonicConvergence.lean`) — Section 3 quartic anharmonic oscillator and unconditional proof of `anharmonicOscillatorBenderWuAsymptotic`.
- `Papers/arxiv_2509_14763/RossbyWaves.lean` (`RossbyRecurrenceBounds.lean`) — Section 4 simplified equatorially-trapped Rossby wave model and unconditional proof of `rossbyWaveEigenvalueAsymptotic`.
- `Papers/arxiv_2509_14763/TwoSingularities.lean` (`TwoSingularitiesRecurrence.lean`, `TwoSingularitiesMatched.lean`, `TwoSingularitiesOuterODE.lean`, `TwoSingularitiesPacMan.lean`, `TwoSingularitiesTrajectory.lean`, `TwoSingularitiesConformal.lean`, `TwoSingularitiesBranchLoc.lean`, `TwoSingularitiesKernels.lean`, `TwoSingularitiesA0Bound.lean`, `TwoSingularitiesDarboux.lean`, `TwoSingularitiesZKernel.lean`, `TwoSingularitiesWKB.lean`, `TwoSingularitiesWKBStep.lean`, `TwoSingularitiesDefectCore.lean`, `TwoSingularitiesWHalfHelpers.lean`, `TwoSingularitiesK2WHalf.lean`, `TwoSingularitiesDefect.lean`, `TwoSingularitiesBarrier.lean`, `TwoSingularitiesPoly.lean`, `TwoSingularitiesPass1.lean`, `TwoSingularitiesConvergence.lean`) — Section 5 two-singularity model and unconditional proof of `twoSingularityEigenvalueAsymptotic`.
