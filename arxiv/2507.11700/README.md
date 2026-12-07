# Norm-Stabilized Imaginary-Time Evolution via Feedback Control (`arXiv:2507.11700`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four mathematical discrepancies identified while formalizing Stylianos Savva's preprint *"Norm-Stabilized Imaginary-Time Evolution via Feedback Control"* (LaTeX source title: *"Stabilized Imaginary-Time Evolution with Feedback-Based Norm Regulation"*, `arXiv:2507.11700v1`, `main.tex`), together with the corresponding compiling Lean 4 counterexamples and amended statements in `Papers.arxiv_2507_11700`.

---

### 1. Continuous Imaginary Phase Feedback Does Not Regulate the $L^2$ Norm

- **Source location**: `main.tex` (`arXiv:2507.11700v1`), Section 2 (lines 48–54) and Section 3 (lines 69–122).
- **Compiled source statement**: Proposes the feedback-modified imaginary-time evolution equation
  $$\frac{\partial \psi(x, \tau)}{\partial \tau} = -H[\psi](x, \tau) + i \mu(\tau) \psi(x, \tau), \qquad \mu(\tau) = \alpha \frac{d}{d\tau} \|\psi(\tau)\|^2,$$
  with real-valued $\mu(\tau)$ and feedback strength $\alpha \in \mathbb{R}$, to counteract norm decay and stabilize $\|\psi(\tau)\|^2$.
- **Note**:
  1. As Section 3 itself derives ($\mathrm{Re}(i \int |\psi|^2 \, dx) = 0$), multiplying $\psi$ by $i\mu(\tau)$ with real $\mu(\tau)$ contributes a purely imaginary inner product with $\psi^*$. Consequently,
     $$\frac{d}{d\tau} \|\psi(\tau)\|^2 = -2\,\mathrm{Re} \int_{-L/2}^{L/2} \psi^*(x, \tau) H[\psi](x, \tau)\,dx$$
     is identically independent of $\mu(\tau)$ (`hasDerivAt_l2NormSq_of_isFeedbackITE` in `Papers/arxiv_2507_11700/ContinuousITE.lean`), and for any repulsive or linear coupling $g \ge 0$ periodic integration by parts yields $\frac{d}{d\tau}\|\psi(\tau)\|^2 \le 0$ regardless of $\mu(\tau)$ (`re_integral_conj_mul_nlseHamiltonian`, `deriv_l2NormSq_nonpos_of_isFeedbackITE`).
  2. For any differentiable $\mu : \mathbb{R} \to \mathbb{R}$ and antiderivative $\theta$ with $\theta'(\tau) = \mu(\tau)$, the time-dependent $U(1)$ gauge transformation $\varphi(x, \tau) = e^{-i\theta(\tau)} \psi(x, \tau)$ maps any solution of the phase-feedback flow (`IsFeedbackITE`) to a solution of the baseline flow $\partial_\tau \varphi = -H[\varphi]$ (`IsBaselineITE`) with identical pointwise modulus and squared $L^2$ norm (`norm_gaugeTransform`, `l2NormSq_gaugeTransform`, `isBaselineITE_gaugeTransform_of_isFeedbackITE`).
- **Compiling Lean counterexamples**:
  - Linear case ($g = 0$): `Papers.arxiv_2507_11700.feedbackITE_norm_drift_example` (`Papers/arxiv_2507_11700/ContinuousITE.lean`) exhibits an explicit smooth $2\pi$-periodic wavefunction $\psi(\tau, x) = \exp(i \theta(\tau) - \tau / 2 + i x)$ solving both `IsFeedbackITE (2 * π) 0 μ ψ` and `IsProportionalPhaseFeedback (2 * π) α μ ψ` for every feedback gain $\alpha \in \mathbb{R}$, whose squared $L^2$ norm strictly decays: `l2NormSq (2 * π) (ψ 1) < l2NormSq (2 * π) (ψ 0)`.
  - Nonlinear focusing case ($g = -2$): `Papers.arxiv_2507_11700.nonlinear_feedbackITE_norm_drift_example` (`Papers/arxiv_2507_11700/CounterexamplesAndWitnesses.lean`) exhibits a smooth $\pi$-periodic solution with nonzero cubic coupling $g = -2$ solving both `IsFeedbackITE π (-2) μ ψ` and `IsProportionalPhaseFeedback π α μ ψ` for all $\alpha \in \mathbb{R}$, whose squared $L^2$ norm strictly decays.
- **Formalized statement**: Replacing the imaginary phase term $+i\mu(\tau)\psi$ by real chemical-potential feedback $+\mu(\tau)\psi$ (`IsRealFeedbackITE`) adds $+2\mu(\tau)\|\psi(\tau)\|^2$ to the norm derivative (`hasDerivAt_l2NormSq_of_isRealFeedbackITE`), yielding exact norm conservation (`l2NormSq_eq_const_of_isRealFeedbackITE`) and non-increasing NLSE energy (`deriv_nlseEnergy_nonpos_of_lagrangeMultiplier`) when $\mu(\tau)$ is chosen as the Lagrange multiplier, and exponential decay of $(\|\psi(\tau)\|^2 - M_0)^2$ under proportional real feedback (`normError_sq_decay_of_proportionalRealFeedback`), witnessed on non-stationary periodic states in `proportionalRealFeedback_nonstationary_witness` and `lagrangeMultiplier_energy_decay_witness`.

---

### 2. Nonlinearity Sign for the Bright Soliton $\mathrm{sech}(x)$

- **Source location**: `main.tex` (`arXiv:2507.11700v1`), Section 2 (lines 36–40 and 59–64).
- **Compiled source statement**: Defines the Hamiltonian operator as $H[\psi] = -\frac{1}{2} \frac{\partial^2 \psi}{\partial x^2} + g |\psi|^2 \psi$ and states that the initial condition $\psi(x, 0) = \frac{1}{\cosh(x)}$ corresponds to the known soliton solution in the case $g > 0$.
- **Note**: Using $\frac{d^2}{dx^2} \mathrm{sech}(x) = \mathrm{sech}(x) - 2\,\mathrm{sech}^3(x)$ (`iteratedDeriv_two_solitonProfile` in `Papers/arxiv_2507_11700/SolitonProfile.lean`), the action of $H[\psi] = -\frac{1}{2}\psi'' + g|\psi|^2\psi$ on $\mathrm{sech}(x)$ is
  $$H[\mathrm{sech}](x) = -\frac{1}{2}\mathrm{sech}(x) + (1 + g)\,\mathrm{sech}^3(x)$$
  (`nlseOperator_solitonProfile`). Thus $\mathrm{sech}(x)$ is an eigenstate of $H$ if and only if $g = -1$ (`nlseOperator_solitonProfile_eq_neg_half_iff`), and for every coupling $g \neq -1$ (including every defocusing coupling $g > 0$) there exists no eigenvalue $E \in \mathbb{C}$ such that $H[\mathrm{sech}](x) = E\,\mathrm{sech}(x)$ for all $x \in \mathbb{R}$ (`not_isEigenstate_nlseOperator_solitonProfile_of_ne_neg_one`, `not_isEigenstate_nlseOperator_solitonProfile_of_pos`).
- **Compiling Lean counterexample**: `Papers.arxiv_2507_11700.solitonProfile_defocusing_counterexample` (`Papers/arxiv_2507_11700/CounterexamplesAndWitnesses.lean`) proves `nlseHamiltonian 1 solitonProfile 0 = 3 / 2 ≠ -(1 / 2) * solitonProfile 0` and that for all $g > 0$, `solitonProfile` is not an eigenstate of `nlseHamiltonian g` for any $E \in \mathbb{C}$.
- **Formalized statement**: Either retain $H[\psi] = -\frac{1}{2}\psi'' + g|\psi|^2\psi$ in the attractive/focusing regime $g < 0$, where `scaledSolitonProfile (Real.sqrt (-1 / g))` is an eigenstate with eigenvalue $-1/2$ (`nlseOperator_scaledSolitonProfile_eq_neg_half`), or adopt the focusing sign convention `focusingHamiltonianAction` $H_{\mathrm{foc}}[\psi] = -\frac{1}{2}\psi'' - g|\psi|^2\psi$ with $g > 0$, where `scaledSolitonProfile (Real.sqrt (1 / g))` (and `solitonProfile` when $g = 1$) is an eigenstate with eigenvalue $-1/2$ (`focusingHamiltonianAction_scaledSolitonProfile`, `focusingHamiltonianAction_one_solitonProfile`).

---

### 3. $L^2$ Normalization of $\mathrm{sech}(x)$

- **Source location**: `main.tex` (`arXiv:2507.11700v1`), Section 4 (lines 173–180) and Section 5 (line 195).
- **Compiled source statement**: Describes $\psi(x, 0) = \frac{1}{\cosh(x)}$ as normalized over the domain $[-L/2, L/2]$ and reports that the norm stabilizes around $1$.
- **Note**: On $\mathbb{R}$, $\int_{-\infty}^{\infty} |\mathrm{sech}(x)|^2\,dx = 2$ (`integral_norm_solitonProfile_sq` in `Papers/arxiv_2507_11700/SolitonProfile.lean`), and on any symmetric interval $[-L/2, L/2]$ with $L > 0$,
  $$\int_{-L/2}^{L/2} |\mathrm{sech}(x)|^2\,dx = 2 \tanh(L / 2) \in (0, 2)$$
  (`intervalIntegral_norm_solitonProfile_sq`, `intervalIntegral_norm_solitonProfile_sq_mem_Ioo`). Consequently, `l2NormSq L solitonProfile = 1` holds if and only if $\tanh(L/2) = 1/2$ (`l2NormSq_solitonProfile_eq_one_iff`, i.e. $L = \ln 3 \approx 1.0986$), and for every $L \ge 2$ (such as $L = 2\pi$ or $L = 10$) the squared $L^2$ norm is strictly greater than $1$ (`one_lt_l2NormSq_solitonProfile_of_two_le`).
- **Compiling Lean counterexample**: `Papers.arxiv_2507_11700.solitonProfile_norm_not_one_counterexample` (`Papers/arxiv_2507_11700/CounterexamplesAndWitnesses.lean`) proves `(∫ x : ℝ, ‖solitonProfile x‖ ^ 2) ≠ 1`, `l2NormSq (2 * Real.pi) solitonProfile ≠ 1`, and `l2NormSq 10 solitonProfile ≠ 1`.
- **Formalized statement**: Rescaling `solitonProfile` by $(2\tanh(L/2))^{-1/2}$ (`scaledSolitonProfile (1 / Real.sqrt (2 * Real.tanh (L / 2)))`) yields exact unit $L^2$ norm `l2NormSq L ... = 1` for every $L > 0$ (`l2NormSq_normalizedSolitonProfile`), and is an eigenstate of the focusing Hamiltonian at coupling $g = 2\tanh(L/2)$ (`focusingHamiltonianAction_scaledSolitonProfile`).

---

### 4. Adaptive RK4 with Outer-Level Imaginary Feedback

- **Source location**: `main.tex` (`arXiv:2507.11700v1`), Section 4 (lines 145–172) and Appendix A.3 (lines 286–289).
- **Compiled source statement**: Discretizes $f(\psi) = -H[\psi] + i\mu(\tau)\psi$ on $N$ uniform periodic grid points with spacing $\Delta x = L/N$, updates $\mu_n = \alpha (\|\psi_n\|^2 - \|\psi_{n-1}\|^2) / \Delta\tau$ at the outer level of each timestep, and integrates in time via classical four-stage RK4 with $\mu(\tau)$ held piecewise constant across each step.
- **Note**:
  1. At the semi-discrete level, $+i\mu(\tau)\psi$ drops out of the discrete norm derivative $\frac{d}{d\tau}\sum_j |\psi_j|^2 \Delta x$ (`hasDerivAt_discreteL2NormSq_of_semiDiscreteFeedback` in `Papers/arxiv_2507_11700/DiscreteRK4.lean`) and is $U(1)$-gauge equivalent to the baseline semi-discrete ITE (`semiDiscrete_gaugeTransform_solves_baseline`).
  2. At the fully discrete RK4 level, for any real-valued grid state $\psi$ ($\mathrm{Im}(\psi_j) = 0$ for all $j$, including the discretized initial profile $\mathrm{sech}(x_j)$), conjugating the four RK4 stages gives `star (discreteRK4Step L N g μ dt ψ j) = discreteRK4Step L N g (-μ) dt ψ j` (`star_discreteRK4Step`), so the post-step discrete $L^2$ norm is invariant under $\mu \mapsto -\mu$: `discreteL2NormSq L N (discreteRK4Step L N g (-μ) dt ψ) = discreteL2NormSq L N (discreteRK4Step L N g μ dt ψ)` (`discreteL2NormSq_discreteRK4Step_neg_mu_of_real`).
  3. On spatially constant linear modes ($g = 0$), one RK4 step scales the mode by $R_4(i\,\Delta\tau\,\mu)$ where $R_4(z) = 1 + z + z^2/2 + z^3/6 + z^4/24$ (`discreteRK4Step_const_linear`), whose squared modulus is
     $$|R_4(i y)|^2 = 1 - \frac{y^6 (8 - y^2)}{576}$$
     (`norm_sq_rk4StabilityPolyComplex_I_mul`). Whenever $0 < |\Delta\tau\,\mu| < \sqrt{8}$, $|R_4(i\,\Delta\tau\,\mu)|^2 < 1$, so the $+i\mu\psi$ feedback strictly dissipates the discrete $L^2$ norm rather than stabilizing it (`discreteL2NormSq_discreteRK4Step_const_linear_lt`).
- **Compiling Lean counterexample**: `Papers.arxiv_2507_11700.discreteRK4_adaptive_norm_dissipation_counterexample` (`Papers/arxiv_2507_11700/CounterexamplesAndWitnesses.lean`) exhibits a 4-point periodic grid (`N = 4`, `L = 1`, `g = 1`, `α = 2 / 3`, `dt = 1 / 10`) starting from `ψCurr ≡ 1` and `ψPrev ≡ 2` (giving `μ = -20`) where one adaptive RK4 step strictly decreases `discreteL2NormSq` below both the initial norm (`1`) and a baseline (`μ = 0`) RK4 step.
- **Formalized statement**: Replacing `discreteFeedbackRHS` by real chemical-potential feedback `discreteRealFeedbackRHS` ($-H[\psi] + \mu\psi$) yields exact semi-discrete $L^2$ norm conservation (`discreteL2NormSq_eq_const_of_semiDiscreteLagrange`) and non-increasing discrete NLSE energy (`deriv_discreteNLSEEnergy_nonpos_of_semiDiscreteLagrange`) for the discrete Lagrange multiplier, and scales constant linear modes by the real RK4 stability polynomial $R_4(\Delta\tau\,\mu)$ (`discreteRealRK4Step_const_linear`).

## Source & Attribution

- **Title**: *Norm-Stabilized Imaginary-Time Evolution via Feedback Control* (LaTeX source title: *Stabilized Imaginary-Time Evolution with Feedback-Based Norm Regulation*)
- **Author(s)**: Stylianos Savva
- **Copyright**: Copyright © 2025 Stylianos Savva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11700 (`arXiv:2507.11700v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview and Scope

This directory formalizes Stylianos Savva's preprint *"Norm-Stabilized Imaginary-Time Evolution via Feedback Control"* (LaTeX source title: *"Stabilized Imaginary-Time Evolution with Feedback-Based Norm Regulation"*, `arXiv:2507.11700v1`, `main.tex`) in Lean 4 (`v4.36.0`, `module` system), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

- **Covered source material**: All mathematical definitions, differential and discrete operators, continuous and semi-discrete norm/energy evolution identities, $U(1)$-gauge transformations, hyperbolic secant bright soliton calculations, second-order periodic finite-difference consistency bounds, classical fourth-order Runge–Kutta (RK4) stage expansions and stability polynomial identities, and adaptive feedback updates across Sections 1–4 and Appendix A of `main.tex` are formalized in `Papers.arxiv_2507_11700`.
- **Formalization notes and amended statements**: Four mathematical statement discrepancies in `main.tex`—concerning imaginary phase-feedback norm dynamics, the focusing vs. defocusing cubic nonlinearity sign for $\mathrm{sech}(x)$, the domain $L^2$ normalization of $\mathrm{sech}(x)$, and numerical norm dissipation of outer-level adaptive RK4—are proved via explicit compiling Lean counterexamples on genuine carriers alongside sharp amended formulations; see `## Formalization Notes`.
- **Unbundled empirical plots**: The four raster figure files referenced in Section 5 (`figures/diagnostics_alpha_sweep.png`, `figures/final_vs_sech.png`, `figures/baseline_vs_mu.png`, and `figures/final_profile_comparison.png`) are not included in the source archive and are not reproduced as plots.

## Module Structure

| Module | Source Sections | Key Formalized Contents |
|:--- |:--- |:--- |
| [ContinuousITE.lean](Papers/arxiv_2507_11700/ContinuousITE.lean) | Sections 2–3 | 1D cubic NLSE Hamiltonian `nlseHamiltonian`, periodic `L²` norm `l2NormSq`, energy `nlseEnergy`, baseline ITE `IsBaselineITE`, imaginary phase-feedback ITE `IsFeedbackITE`, proportional phase feedback `IsProportionalPhaseFeedback`, norm-evolution identity `hasDerivAt_l2NormSq_of_isFeedbackITE` (`d/dτ ‖ψ‖²` independent of `μ`), `U(1)` gauge equivalence `isBaselineITE_gaugeTransform_of_isFeedbackITE`, repaired real chemical-potential feedback `IsRealFeedbackITE`, norm conservation `l2NormSq_eq_const_of_isRealFeedbackITE`, energy dissipation `deriv_nlseEnergy_nonpos_of_lagrangeMultiplier`, and exponential norm-error decay `normError_sq_decay_of_proportionalRealFeedback`. |
| [SolitonProfile.lean](Papers/arxiv_2507_11700/SolitonProfile.lean) | Sections 2, 4 | Hyperbolic secant profile `solitonProfile` and scaled family `scaledSolitonProfile`, smoothness `contDiff_solitonProfile`, exact first and second derivatives (`deriv_solitonProfile`, `iteratedDeriv_two_solitonProfile`), exact NLSE operator action `nlseOperator_solitonProfile`, characterization of the focusing coupling `g = -1` (`nlseOperator_solitonProfile_eq_neg_half_iff`), non-eigenstate proof for `g ≠ -1` (`not_isEigenstate_nlseOperator_solitonProfile_of_ne_neg_one`), focusing repairs (`focusingHamiltonianAction_scaledSolitonProfile`), and whole-line (`2`) and finite-interval (`2 tanh(L / 2)`) squared `L²` norms. |
| [DiscreteRK4.lean](Papers/arxiv_2507_11700/DiscreteRK4.lean) | Section 4, Appendix A.2–A.3 | Uniform periodic grid on `ZMod N` (`gridSpacing`, `gridPoint`), central finite-difference Laplacian `discreteLaplacian`, matrix bridge `discreteLaplacian_eq_neg_periodicLaplacian` to `Matrix.periodicLaplacian`, discrete summation by parts `sum_conj_mul_discreteLaplacian`, semi-discrete norm/energy dynamics and Lagrange-multiplier repairs, classical RK4 step `discreteRK4Step`, adaptive controller `discreteAdaptiveMu` and `discreteAdaptiveStepPair`, `U(1)` equivariance `discreteRK4Step_smul_cexp`, conjugation symmetry `star_discreteRK4Step` and evenness in `μ` from real states `discreteL2NormSq_discreteRK4Step_neg_mu_of_real`, complex RK4 stability identity `norm_sq_rk4StabilityPolyComplex_I_mul`, linear-mode norm dissipation `discreteL2NormSq_discreteRK4Step_const_linear_lt`, and `O(Δx²)` spatial consistency `norm_discreteLaplacian_sub_iteratedDeriv_two_le`. |
| [CounterexamplesAndWitnesses.lean](Papers/arxiv_2507_11700/CounterexamplesAndWitnesses.lean) | Sections 2–5, Appendix A | Operator agreement `nlseOperator_eq_nlseHamiltonian`, exact domain normalization `l2NormSq_normalizedSolitonProfile`, joint intended-domain non-vacuity witnesses (`proportionalRealFeedback_nonstationary_witness`, `lagrangeMultiplier_energy_decay_witness`, `discreteRK4_fourPointGrid_witness`), and compiling counterexamples (`nonlinear_feedbackITE_norm_drift_example`, `solitonProfile_defocusing_counterexample`, `solitonProfile_norm_not_one_counterexample`, `discreteRK4_adaptive_norm_dissipation_counterexample`). |
| [../arxiv_2507_11700.lean](Papers/arxiv_2507_11700/) | Sections 1–4, Appendix A | Umbrella module re-exporting all four formalization modules. |
