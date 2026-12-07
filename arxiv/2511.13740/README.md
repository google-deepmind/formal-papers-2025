# Tube Integrability in a Time-Dependent Nonlinear Oscillator (`arXiv:2511.13740v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Johannes Hagel, *Tube Integrability in a Time-Dependent Nonlinear Oscillator* (`arXiv:2511.13740v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry`s.

## Formalization Notes

Notes on source-statement discrepancies and transcription typos observed while formalizing `paper.tex` (`arXiv:2511.13740v1`). Every item below includes a compiling Lean 4 counterexample on the source expression under the paper's standing assumptions together with the repaired Lean 4 formulation.

1. **Definition 3.1 (`paper.tex:190`) — Omitted `z`-dependence in polynomial invariant notation.**
   - *Source text*: Defines tube integrability via a polynomial invariant written shorthand as `I(z, p, t) = \sum_{k=0}^N a_k(t)\,p^k`, omitting dependence of the coefficients on `z`.
   - *Discrepancy*: If a polynomial invariant of `z'' + ω² z + g(t) z² = 0` depends only on `(p, t)` (`C¹` in `t`, no `z`-dependence), differentiating along local solutions forces `a₀(t)` to be globally constant and `a_k(t₀) = 0` for all `1 ≤ k ≤ N` whenever `ω ≠ 0` or `g(t₀) ≠ 0`, excluding even the Section 2 quadratic invariant `(S4)` and the Lewis–Ermakov invariant `(3.3)`.
   - *Counterexample & repair*: Proved in `Papers.arxiv_2511_13740.z_independent_poly_invariant_trivial` and `Papers.arxiv_2511_13740.not_exists_nontrivial_z_indep_invariant` (`Papers/arxiv_2511_13740/QuadraticInvariant.lean`). Amended in `evalTimeBivarPoly`, `IsOscillatorTubeIntegrable`, and `IsTubeIntegrable` (`Papers/arxiv_2511_13740/Defs.lean`) by allowing bivariate polynomials in `(z, p)` with `C¹` time-dependent coefficients.

2. **Subsection 3.1 (`paper.tex:288`) — Periodicity of `f(t)` alone does not guarantee `T`-periodic Ermakov–Pinney solutions or `(3.3)` coefficients.**
   - *Source text*: States *"If `f(t)` is `T`-periodic, the coefficients in (3.3) are `T`-periodic"*, without assuming periodicity of the chosen positive Ermakov–Pinney solution `w(t)`.
   - *Discrepancy*: A `T`-periodic frequency `f` need not yield `T`-periodic `(3.3)` coefficients for an arbitrary positive Ermakov–Pinney solution—for example, `f ≡ 1` is `(π/2)`-periodic, yet `w(t) = √(4 cos² t + (1/4) sin² t)` solves `w'' + w = w⁻³` with `w(0)² = 4 ≠ 1/4 = w(π/2)²`. Worse, a `T`-periodic `f` need not admit *any* `T`-periodic positive Ermakov–Pinney solution at all: `f ≡ -1` is `T`-periodic for every `T > 0`, whereas `w'' = w + w⁻³ > 0` makes `w'` strictly increasing on `ℝ`, excluding any `T`-periodic solution `w` or `w²` (`T > 0`).
   - *Counterexample & repair*: Proved in `Papers.arxiv_2511_13740.periodic_freq_not_implies_periodic_ep_counterexample` (`Papers/arxiv_2511_13740/QuadraticInvariant.lean`). Amended in `isOscillatorTorusIntegrable_linear_of_periodic_ep` (`Papers/arxiv_2511_13740/QuadraticInvariant.lean`) by assuming `Function.Periodic w T` (which preserves `Function.Periodic f T` via `ODE.periodic_of_periodic_sq_isErmakovPinneySol`).

3. **Remark 4.1 (`paper.tex:399–401`) — Vanishing condition `C₁ = 0` vs. `C₁ = C₂ = 0` and unproved global extrapolation.**
   - *Source text*: Bullet 3 states *"For `C₁ = 0` the constant solution remains valid. For `C₁ ≠ 0`, `α₂(t)` is never exactly `2π`-periodic: it is at best almost periodic, but in fact genuinely aperiodic."*
   - *Discrepancy*: Under `(S3)` (`paper.tex:168`) and `(4.3)` (`paper.tex:314`), both `C₁` and `C₂` enter through `C₁ cos(ωt) + C₂ sin(ωt)`, so setting only `C₁ = 0` with `C₂ ≠ 0` breaks every constant positive solution `y ≡ m > 0` (`-(C₂ sin(ωt)) m^(-5/2) ≠ 0`). Furthermore, the remark's global assertion that for `C₁ ≠ 0`, `α₂(t)` is never `2π`-periodic and is genuinely aperiodic for arbitrary amplitudes is an unproved heuristic extrapolation beyond Proposition 4.1's local small-amplitude obstruction.
   - *Counterexample & repair*: `Papers.arxiv_2511_13740.const_one_not_sol_of_c1_zero_c2_nonzero` proves `¬ IsRescaledYSol 1 0 1 (fun _ ↦ 1) ∧ ¬ IsAlpha2Sol 1 0 1 (fun _ ↦ 1)` (`Papers/arxiv_2511_13740/PeriodicityObstruction.lean`). Repaired by requiring `C₁ = 0` and `C₂ = 0` in `const_isRescaledYSol_of_zero` and `C₁ ≠ 0 ∨ C₂ ≠ 0` in `no_periodic_rescaledYSol_near_const` (local small-amplitude obstruction only; arbitrary-amplitude non-periodicity/aperiodicity is unproved and disclosed in `README.md`).

4. **Subsection 4.5.2 (`paper.tex:432–439`) — Source of second-order `\sin(2τ)` resonance and sign of its coefficient.**
   - *Source text*: After expanding `(c₀ + s₁ sin τ)^(-5/2)`, Subsection 4.5.2 states that the `\sin^2 τ` term generates a second harmonic `\propto \sin(2τ)` with coefficient `-\frac{5}{96}\varepsilon^2 c₀^{-6}`.
   - *Discrepancy*: The term `\varepsilon c₀^(-5/2) · \frac{35}{8}(s₁/c₀)^2 \sin^2 τ \cos τ` is `O(\varepsilon^3)` rather than `O(\varepsilon^2)`, and because `\sin^2 τ \cos τ = \frac{1}{4}(\cos τ - \cos 3τ)` is odd-symmetric under `τ ↦ τ + π` when multiplied by `\sin(2τ)`, its `\sin(2τ)` Fourier integral vanishes identically. The actual `O(\varepsilon^2)` resonant forcing comes from `\varepsilon c₀^(-5/2) · (-\frac{5}{2}(s₁/c₀)\sin τ \cos τ) = +\frac{5}{12}\varepsilon^2 c₀^{-6}\sin(2τ)`, which is cancelled by `(D^3 + 4 D)(B τ \sin(2τ)) = -8 B \sin(2τ)` with `B = +\frac{5}{96}\varepsilon^2 c₀^{-6}` (matching Eq. `(5.11)`), not `-\frac{5}{96}\varepsilon^2 c₀^{-6}`.
   - *Counterexample & repair*: Verified in `Papers.arxiv_2511_13740.fourier_second_order_prose_discrepancy` and `Papers.arxiv_2511_13740.secular_sin2_response_identity` (`Papers/arxiv_2511_13740/PeriodicityObstruction.lean`), consistent with `pertRho2_ivp` (`Papers/arxiv_2511_13740/Perturbation.lean`).

5. **Section 5.1, Eqs. `(5.14)–(5.16)` (`paper.tex:566–593`) — Simplified Volterra equation and truncated `F₃(τ)` expression.**
   - *Source text*: Introduces `ρ''(τ) + 4 ρ(τ) = -(5/2) ε e^{-(5/2) ρ(τ)} \int_0^τ e^{-(5/2) ρ(s)} \cos s\,ds` (`(5.14)`) and defines the `O(ε³)` source `F₃(τ)` (`(5.16)`, modeled as `printedF3`) by expanding only that right-hand side.
   - *Discrepancy*: Under `y = e^ρ`, the exact Volterra equation `(5.3)` yields `(5.5)`, `ρ'' + (ρ')² + 4 = 4 y₀ e^{-ρ} + ε e^{-ρ} ∫₀^τ e^{-(5/2) ρ(s)} \cos s\,ds` (where `ρ(0) = \ln y₀`), rather than `(5.14)`. Evaluating `(5.17)` (`pertRho3`) shows it satisfies the true `O(ε³)` expansion of `(5.5)` (`pertRho3_ivp`, giving an `O(ε⁴)` ODE residual in `pertYOrder3_ode_residual_bound`), whereas `(5.14)–(5.16)` omits the `(ρ')²`, `4 y₀ e^{-ρ}`, and `e^{-ρ}` derivative/cross-coupling terms.
   - *Counterexample & repair*: `Papers.arxiv_2511_13740.printed_volterra_514_515_counterexample` proves `deriv (deriv (pertRho3 1)) (Real.pi / 2) + 4 * pertRho3 1 (Real.pi / 2) ≠ printedF3 1 (Real.pi / 2)` (`Papers/arxiv_2511_13740/Perturbation.lean`), while `pertRho3_ivp` and `pertYOrder3_ode_residual_bound` establish the true `O(ε³)` master-equation identity and `O(ε⁴)` ODE residual.

6. **Section 6.1, Eq. `(6.8)` (`paper.tex:689`) — Sign typo in `A₁(t) = -α₁'(t)`.**
   - *Source text*: Prints `A₁(t) = -α₁'(t) = -\frac{1}{2} ε \sin t` for `ω = 1, C₁ = ε, C₂ = 0`.
   - *Discrepancy*: Since `α₁(t) = \frac{1}{2} ε \cos t`, differentiating gives `α₁'(t) = -\frac{1}{2} ε \sin t` and hence `-α₁'(t) = +\frac{1}{2} ε \sin t`.
   - *Counterexample & repair*: `Papers.arxiv_2511_13740.approxA1_printed_68_counterexample` exhibits the inequality at `ε = 1, t = π / 2`; repaired in `approxA1` and `approxA1_eq_neg_deriv_harmonicAlpha1` (`Papers/arxiv_2511_13740/ApproximateInvariant.lean`).

7. **Section 6.1, Eq. `(6.11)` (`paper.tex:706`) — Missing secular `-15 t \sin(2t)` term in `A₃₁(t)`.**
   - *Source text*: Prints the `O(ε²)` contribution to `A₃₁(t)` as `\frac{ε²}{144 y₀^6}(-9 \cos 3t + 4 \cos 2t + 5 \cos t)`.
   - *Discrepancy*: Differentiating `y₀ exp(ε ρ₁ + ε² ρ₂ + ε³ ρ₃)` (or expanding the Volterra integral `(6.6)`) yields an additional `-15 t \sin(2t)` inside the `\frac{ε²}{144 y₀^6}` bracket (i.e., `-(5/48) ε² y₀^{-6} t \sin(2t)`). Without this term, the printed `A₃₁` fails to approximate `\frac{1}{2} α₂''(t)` even to `O(ε³)`.
   - *Counterexample & repair*: `Papers.arxiv_2511_13740.approxA31_printed_611_counterexample` proves that at `y₀ = 1, t = π / 4`, the deviation of `approxA31Printed` from `(1/2) (pertYOrder3 1 ε)''` exceeds `C |ε|³` for every `C` and suitably small `ε > 0`; repaired in `approxA31` and `approxA31_error_bound` (`O(ε⁴)` uniform agreement).

8. **Section 6.1, Eq. `(6.13)` (`paper.tex:731`) — Sign typo in the `O(ε)` term of `A₄(t) = -α₂'(t)`.**
   - *Source text*: Prints `+\frac{ε}{3 y₀^{5/2}}(\cos t - \cos 2t)` for the `O(ε)` term of `A₄(t)`.
   - *Discrepancy*: Since `ρ₁'(t) = y₀^{-7/2}(\frac{1}{3}\cos t - \frac{1}{3}\cos 2t)`, `-α₂'(t) = -y₀ ε ρ₁'(t) + O(ε²) = -\frac{ε}{3 y₀^{5/2}}(\cos t - \cos 2t) + O(ε²)`.
   - *Counterexample & repair*: `Papers.arxiv_2511_13740.approxA4_printed_613_counterexample` proves that at `y₀ = 1, t = π / 2`, the deviation of `approxA4_printed` from `-(pertYOrder3 1 ε)'` exceeds `C |ε|²` for every `C` and suitably small `ε > 0`; repaired in `approxA4` and `approxA4_error_bound` (`O(ε⁴)` uniform agreement).

9. **Section 6.1, Eq. `(6.15)` (`paper.tex:741`) — Missing exponent `-3/2` on `y₀` in `A₆(t)`.**
   - *Source text*: Prints `A₆(t) = \frac{2}{3} α₂(t)^{-3/2} = \frac{2}{3} y₀ e^{-(3/2) ρ(t)}`.
   - *Discrepancy*: Substituting `α₂(t) = y₀ e^{ρ(t)}` gives `\frac{2}{3} α₂(t)^{-3/2} = \frac{2}{3} y₀^{-3/2} e^{-(3/2) ρ(t)}`.
   - *Counterexample & repair*: `Papers.arxiv_2511_13740.approxA6_printed_615_counterexample` proves the inequality at `y₀ = 2, ε = 0, t = 0`; repaired in `approxA6` and `approxA6_eq_pertYOrder3` (`Papers/arxiv_2511_13740/ApproximateInvariant.lean`).

## Source & Attribution

- **Title**: *Tube Integrability in a Time-Dependent Nonlinear Oscillator*
- **Author(s)**: Johannes Hagel
- **Copyright**: Copyright © 2025 Johannes Hagel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.13740 (`arXiv:2511.13740v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

The mathematical definitions, constructions, lemmas, propositions, theorems, and asymptotic analyses across Sections 1–6 of `paper.tex` (`arXiv:2511.13740v1`) are proved under standard Lean axioms, subject to the formalization notes and disclosed non-theorem material below:

1. **Quadratic invariant & determining system (Section 2)**:
   Equivalence between conservation of the quadratic-in-momentum ansatz `I(z, p, t) = a₀(z, t) + a₁(z, t) p + a₂(t) p²` along trajectories of `z'' + ω² z + g(t) z² = 0` and the coupled determining equations `(2.1)–(2.3)`, integration of `(2.1)` and `(2.3)` to `α₁(t) = (1/2)(C₁ cos ωt + C₂ sin ωt)` and `g(t) = c α₂(t)^(-5/2)`, local Cauchy existence via `ODE.nonautFlow`, and exact conservation of `(S4)` on extended phase-space surfaces.
2. **Tube vs. torus integrability & Ermakov–Pinney example (Section 3)**:
   Bivariate polynomial invariant predicates (`IsOscillatorTubeIntegrable`, `IsOscillatorTorusIntegrable`, `IsTubeIntegrable`, `IsTorusIntegrable`), constant-`α₂` torus integrability, global tube integrability for aperiodic `α₂`, the Ermakov–Pinney / Lewis–Ermakov construction (reusing `PaperLib.Analysis.ODE.ErmakovPinney`) for periodic `w` (`isOscillatorTorusIntegrable_linear_of_periodic_ep`) and aperiodic linear oscillators (`isOscillatorTubeIntegrable_linear_of_aperiodic_ep`), and a smooth strictly positive chaotic logistic-map driver interpolated via `ContDiffBump` (`Dynamics.fullLogisticMap` / `Dynamics.ulamVonNeumannMap`).
3. **Rescaling, positivity, and resonance obstruction (Section 4)**:
   Time rescaling `τ = ω t`, complexified fractional-power positivity for `(C₁, C₂) ≠ (0, 0)`, phase-amplitude reduction to `y''' + 4 y' = ε cos τ · y^(-5/2)`, kernel characterization `ker (D³ + 4 D) = span {1, cos 2τ, sin 2τ}`, Fredholm orthogonality, Parseval and `L^∞` coercivity bounds on `(ker L)⊥`, Proposition 4.1 (`no_small_periodic_isPeriodicSectionYSol` and `no_periodic_rescaledYSol_near_const`), the `(C₁, C₂) = (0, 0)` constant equilibrium (`const_isRescaledYSol_of_zero`), and first/second/third-order Fourier resonance calculations.
4. **Volterra perturbation expansion (Section 5)**:
   Equivalence with the Volterra formulation and exponential master equation under `y = exp ρ`, exact solutions `ρ₀`, `ρ₁`, `ρ₂`, `ρ₃`, scaling invariance via `ε_eff = ε y₀^(-7/2)`, uniform `O(ε⁴)` / `O(ε³)` ODE residual bounds for `pertYOrder3` and `compositeYOrder2`, and amplitude control inside the validity horizon `τ < 96 y₀⁶ / (5 ε²)`.
5. **Analytical third-order invariant approximation (Section 6)**:
   Volterra elimination of `α₂''(t)`, repaired explicit coefficients `A₁`–`A₆`, uniform `O(ε⁴)` agreement with `systemInvariant 1 ε 0 (pertYOrder3 y₀ ε)` and `O(ε⁴)` variation bounds along trajectories of `z'' + z + α₂(t)^(-5/2) z² = 0`, plus local Cauchy trajectory existence.

Numerical Runge–Kutta plots and visual comparisons (`fig2.pdf`–`fig13.pdf` in Sections 3, 5.2, and 6.1) are illustrative numerical figures rather than mathematical theorems; the analytical expressions, positivity guarantees, scaling behavior, validity window, and `O(ε⁴)` conservation behind them are proved. In Remark 4.1 (`paper.tex:399–401`), the source further asserts globally that for `C₁ ≠ 0`, `α₂(t)` is never `2π`-periodic and is genuinely aperiodic for arbitrary amplitudes; neither `arXiv:2511.13740v1` nor this formalization proves arbitrary-amplitude non-periodicity or global almost-periodicity/aperiodicity (only the local small-amplitude obstruction `no_small_periodic_isPeriodicSectionYSol` / `no_periodic_rescaledYSol_near_const` and the `(C₁, C₂) = (0, 0)` constant solution are proved). Source discrepancies and transcription typos across `arXiv:2511.13740v1` (including `paper.tex:288` and `paper.tex:399`) are documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2511_13740/Defs.lean`: core ODE predicates, quadratic ansatz `(S1)–(S4)`, bivariate polynomial invariants, tube/torus integrability, and linearized operator `linearizedOpL`.
- `Papers/arxiv_2511_13740/QuadraticInvariant.lean`: Section 2 determining-system equivalences, local oscillator Cauchy existence, and Section 3 tube/torus integrability, Ermakov–Pinney, Subsection 3.1 periodicity counterexample, and logistic-driver theorems.
- `Papers/arxiv_2511_13740/PeriodicityObstruction.lean`: Section 4 time rescaling, complexified positivity, phase shift, Parseval/`L^∞` coercivity, Proposition 4.1 non-existence of small `2π`-periodic solutions, Remark 4.1 `C₁ = 0, C₂ ≠ 0` counterexample, and Subsection 4.5 Fourier analysis.
- `Papers/arxiv_2511_13740/Perturbation.lean`: Section 5 Volterra/exponential master reductions, exact `ρ₀–ρ₃`, scaling invariance, and `O(ε³)`/`O(ε⁴)` ODE residual bounds.
- `Papers/arxiv_2511_13740/ApproximateInvariant.lean`: Section 6 Volterra `α₂''` elimination, repaired coefficients `A₁–A₆`, `O(ε⁴)` invariant conservation along trajectories, and Section 6 counterexamples.
- Shared textbook prerequisites used from `PaperLib/`: `PaperLib/Analysis/ODE/ErmakovPinney.lean`, `PaperLib/Analysis/ODE/HarmonicOscillator.lean`, `PaperLib/Analysis/ODE/NonautonomousFlow.lean`, and `PaperLib/Dynamics/IntervalMap/TentLogistic.lean`.
