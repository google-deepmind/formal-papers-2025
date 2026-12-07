# A Weakly Nonlinear Theory for Pattern Formation in Structured Models with Localized Solutions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wesley J. M. Ridgway, Mohit P. Dalwadi, Philip Pearce, and S. Jonathan
Chapman, *"A Weakly Nonlinear Theory for Pattern Formation in Structured Models with Localized
Solutions"* (`arXiv:2510.20781v1`, October 23, 2025).

All definitions, lemmas, and theorems live in `namespace Papers.arxiv_2510_20781` and are
verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), without custom axioms or imported axiomatic pillars.

## Formalization Notes

All notes below refer to `main.tex` in `arXiv:2510.20781v1` (`2025-10-23`). Each records a minor
notation alignment or local typographical/algebraic slip in Sections 3.2, 4.1, 4.2, or Appendix A
that is cleanly resolved by following the surrounding derivation in the paper, preserving all
downstream results in Sections 4.3 and 5 under standard Lean axioms.

### 1. Notation Alignment in the Linear Stability Dispersion Relation

- **Source location**: Section 3.2, Eq. (3.4), `main.tex` line 159 (`arXiv:2510.20781v1`).
- **Note**: Eq. (3.4) prints $\mathcal{D}_{0*}$ in the dispersion relation before $\mathcal{D}_0$
  is introduced at Eqs. (3.7)–(3.8), while the text immediately below Eq. (3.4) defines
  $\mathcal{D}_* := \mathcal{D}(u^*)$ and the subsequent instability condition Eq. (3.6) uses
  $\mathcal{D}_*$ consistently.
- **Formalization**: `Papers.arxiv_2510_20781.dispersionRationalLHS` and
  `Papers.arxiv_2510_20781.dispersion_wkbj_isBigO` ([LinearStability.lean](Papers/arxiv_2510_20781/LinearStability.lean))
  use `DStar` ($\mathcal{D}_* := \mathcal{D}(u^*)$) consistently across Section 3.2, matching the
  definition following Eq. (3.4) and the threshold in Eq. (3.6).

### 2. Typographical Slips in the First-Order WKBJ Power-Series Recurrence

- **Source location**: Section 4.1, Eqs. (4.15c)–(4.15d), `main.tex` lines 317–318
  (`arXiv:2510.20781v1`).
- **Note**: Collecting Taylor coefficients of Eq. (4.12b) at $u = u^*$ yields two minor
  typographical slips in the displayed recurrence:
  1. Eq. (4.15c) (`main.tex` line 317) prints
     $q_j^{(0)} = 2 q_{j-1}^{(\ell+2)} / (\mathcal{D}_{0*} k^2)$ with an unbound index $\ell$
     instead of $q_{j-1}^{(2)}$ (from $q_{j-1}''(u^*) = 2 q_{j-1}^{(2)}$).
  2. Eq. (4.15d) (`main.tex` line 318) prints $\mathcal{D}_*^{(m)}$ instead of
     $\mathcal{D}_{0*}^{(m)}$ inside the sum
     $\sum_{m=1}^\ell q_j^{(\ell - m)} \frac{\mathcal{D}_{0*}^{(m)}}{m!}$, whereas Eqs. (4.14)
     and (4.15b) use $\mathcal{D}_{0*}^{(m)} := \mathcal{D}_0^{(m)}(u^*)$.
- **Formalization**: `Papers.arxiv_2510_20781.qCoeff` ([FirstOrderWKBJ.lean](Papers/arxiv_2510_20781/FirstOrderWKBJ.lean))
  uses $q_{j-1}^{(2)}$ for $q_j^{(0)}$ and `D0Jet m` ($\mathcal{D}_{0*}^{(m)}$) in the convolution
  sum. `Papers.arxiv_2510_20781.iteratedDeriv_eq_qCoeff` formally verifies that this recurrence
  recovers the exact Taylor coefficients of any smooth solution to Eq. (4.12).

### 3. Missing $(u - u^*)$ Factor in the Second-Harmonic WKBJ Amplitude ODE

- **Source location**: Section 4.2, Eq. (4.35), `main.tex` line 509 (`arXiv:2510.20781v1`).
- **Note**: Substituting the second-harmonic WKBJ ansatz Eq. (4.34)
  ($\eta_{22}(u) = \varepsilon^{-5/2} s(u) \exp(-\lambda (u - u^*)^2 / (2\varepsilon))$) into the
  PDE Eq. (4.31a) produces the steady-state derivative
  $\mathrm{d}n^*/\mathrm{d}u = -\varepsilon^{-3/2} \rho^* \sqrt{\lambda^3 / (2\pi)} (u - u^*)
  \exp(-\lambda (u - u^*)^2 / (2\varepsilon))$. The displayed equation Eq. (4.35) at line 509 omits
  the factor $(u - u^*)$ on the final forcing term
  $-\varepsilon \rho^* \sqrt{\lambda^3 / (2\pi)} (g_*' c_{22} + g_*'' / 4)$, whereas the authors
  restore $(u - u^*)$ in the subsequent hierarchy Eq. (4.37) at line 522.
- **Disproof witnesses**:
  - `Papers.arxiv_2510_20781.wkbjEta22_ode_unrepaired_ne`
    ([SecondOrderHarmonic.lean](Papers/arxiv_2510_20781/SecondOrderHarmonic.lean)) proves for arbitrary
    $\mathcal{D}_0 : \mathbb{R} \to \mathbb{R}$ (including bifurcation-consistent profiles satisfying
    Eq. (3.8)) that whenever $\rho^* \neq 0$ and $g_*' c_{22} + g_*'' / 4 \neq 0$, no exact solution
    of Eq. (4.31a) can satisfy literal Eq. (4.35) at any $u \neq u^* + 1$.
  - `Papers.arxiv_2510_20781.exists_unrepaired_s_ode_counterexample`
    ([ErrataCounterexamples.lean](Papers/arxiv_2510_20781/ErrataCounterexamples.lean)) specializes to
    constant motility $\mathcal{D}_0 \equiv D_{0*}$ ($\mathcal{D}_0'(u^*) = 0$, outside Eq. (3.8))
    and constructs an explicit parameter tuple satisfying all positivity and uniform-stability
    hypotheses ($0 < g_*' < \lambda\beta/(\alpha_0 \rho^*)$) together with smooth, polynomially
    bounded polynomial WKBJ profiles satisfying the state-space no-flux boundary conditions and
    solving both the first-order ODE and Eq. (4.31a) for every $\varepsilon > 0$ and
    $u \in \mathbb{R}$, while failing literal Eq. (4.35) at all $u \neq u^* + 1$.
- **Formalization**: `Papers.arxiv_2510_20781.wkbjEta22_ode_iff` restores the factor $(u - u^*)$ in
  the forcing term, matching Eq. (4.37) (`main.tex:522`).

### 4. Omissions and Index Misprints in the Second-Harmonic Power-Series Recurrence

- **Source location**: Section 4.2, Eq. (4.39) (including Eq. (4.39d)), `main.tex` lines 535–538
  (`arXiv:2510.20781v1`).
- **Note**: Collecting Taylor coefficients of Eq. (4.37) at $u = u^*$ yields three slips in the
  displayed formulas Eq. (4.39):
  1. Eq. (4.39b) (line 535, $s_0^{(\ell)}$ for $\ell \ge 2$) omits the factor $\lambda$ multiplying
     $\frac{1}{2} g_*' q_0^{(\ell - 1)}$.
  2. Eq. (4.39c) (line 536, $s_j^{(0)}$ for $j \ge 1$) omits $-\frac{1}{2} g_*' q_{j - 1}^{(1)}$
     from the numerator.
  3. Eq. (4.39d) (line 537, $s_j^{(\ell)}$ for $j, \ell \ge 1$) writes $s_{j - 1}^{(\ell)}$ in
     place of $s_{j - 1}^{(\ell + 2)}$ in the second-derivative term and writes $\mathcal{D}_{0*}$
     without its derivative superscript $(m)$ inside
     $\sum_{m=1}^\ell \frac{\mathcal{D}_{0*}^{(m)}}{m!} s_j^{(\ell - m)}$.
- **Disproof witnesses**:
  - `Papers.arxiv_2510_20781.sCoeffUnrepaired` and
    `Papers.arxiv_2510_20781.exists_unrepaired_sCoeff_counterexample`
    ([ErrataCounterexamples.lean](Papers/arxiv_2510_20781/ErrataCounterexamples.lean)) formalize the literal published
    recurrence and exhibit discrepancies on a single uniform-stability and bifurcation-consistent
    diffusivity jet ($\mathcal{D}_{0*}' = \text{critDiffusivitySlope} < 0$,
    $0 < g_*' < \lambda\beta/(\alpha_0 \rho^*)$) at $(0, 2)$, $(1, 0)$ (where the unmodified
    formula also breaks the leading-order cancellation $s_0^{(2)} / \lambda + s_1^{(0)} = 0$
    required for $I_5 = \mathcal{O}(1)$), and $(1, 1)$.
- **Formalization**: `Papers.arxiv_2510_20781.sCoeff` implements the exact Taylor recurrence
  derived from Eq. (4.37) in `Papers.arxiv_2510_20781.iteratedDeriv_eq_sCoeff`, restoring
  `sCoeff_zero_two_div_lam_add_one_zero` and the downstream `ampInt5_isBigO` expansion.

### 5. Omitted State-Space Derivative $\mathrm{d}/\mathrm{d}u$ on $\tilde{W}$ in the Second-Harmonic Adjoint Integral

- **Source location**: Section 4.2, Eq. (4.40), `main.tex` line 547 (`arXiv:2510.20781v1`).
- **Note**: Eliminating $\eta_{22}$ from Eq. (4.31b) via the wavenumber-$2k$ adjoint equation for
  $\tilde{W}$ pairs $\tilde{W}$ against the inhomogeneous right-hand side
  $[(c_{22} g_*' + g_*'' / 4)\,\mathrm{d}n^*/\mathrm{d}u + (g_*' / 2)\,\mathrm{d}\eta/\mathrm{d}u]$.
  Integrating the $u$-derivatives on $n^*$ and $\eta$ by parts transfers $\mathrm{d}/\mathrm{d}u$
  onto $\tilde{W}$ (negating the sign from the adjoint pairing) and leaves an exponentially small
  boundary remainder at $u = 0$. Line 547 displays $\tilde{W}$ rather than
  $\mathrm{d}\tilde{W}/\mathrm{d}u$, even though the subsequent evaluation Eq. (4.41) (line 552)
  uses $\tilde{W}_0^{(1)}$ and $\tilde{W}_0^{(2)}$ rather than $\tilde{W}_0^{(0)}$.
- **Disproof witnesses**:
  - `Papers.arxiv_2510_20781.secondHarmonic_unprimed_integral_ne` and
    `Papers.arxiv_2510_20781.exists_secondHarmonic_unprimed_counterexample`
    ([SecondHarmonicSignal.lean](Papers/arxiv_2510_20781/SecondHarmonicSignal.lean)) solve the exact
    $\varepsilon$-dependent ODEs on $\mathbb{R}$ in the constant-motility specialization
    $\mathcal{D}_0 \equiv D_{0*}$ ($\mathcal{D}_0'(u^*) = 0$, outside Eq. (3.8)) using smooth,
    polynomially bounded WKBJ profiles satisfying the state-space no-flux boundary conditions and
    integrability on $(0, \infty)$, and prove that the unprimed right-hand side converges to a
    distinct finite $\varepsilon \to 0^+$ limit from $\alpha_0 \int_0^\infty u \eta_{22}\,\mathrm{d}u$.
  - `Papers.arxiv_2510_20781.exists_concrete_secondHarmonic_unprimed_counterexample`
    ([ErrataCounterexamples.lean](Papers/arxiv_2510_20781/ErrataCounterexamples.lean)) instantiates
    the same smooth, integrable, distinct-limit refutation on a concrete positive Michaelis–Menten
    steady state (`mmKinetics 1 1 1`) and constant-motility limit (`concreteDiffusivity 1 1 0 (3 / 2)`).
- **Formalization**: `Papers.arxiv_2510_20781.secondHarmonic_adjoint_integral_eq` and
  `Papers.arxiv_2510_20781.isExpSmall_secondHarmonic_adjoint_integral` retain
  $\mathrm{d}\tilde{W}/\mathrm{d}u$, recovering Eq. (4.41) in `c22_laplace_isBigO`.

### 6. Inner Derivative Variable, Phase Factor, and Outer $\mathrm{erf}$ Sign in Appendix A

- **Source location**: Appendix A, Eqs. (A.25) and (A.27), `main.tex` lines 882 and 894
  (`arXiv:2510.20781v1`).
- **Note**:
  1. Substituting $\theta = \pi/2 + \sqrt{\varepsilon}\,\tilde{\theta}$ and
     $S = \tilde{S}/\varepsilon^{h_0 - 1/2}$ from Eq. (A.24) into the Stokes switching ODE Eq. (A.23)
     ($\mathrm{d}S/\mathrm{d}u = -i e^{-i\theta} r^{-1}\,\mathrm{d}S/\mathrm{d}\theta$) differentiates
     with respect to the inner coordinate $\tilde{\theta}$ (whose $\varepsilon^{-1/2}$ chain-rule
     factor cancels the $\varepsilon^{1/2}$ exponent shift) and multiplies by the Jacobian factor
     $i r e^{i\pi/2} = -r$, yielding $\mathrm{d}\tilde{S}/\mathrm{d}\tilde{\theta} \sim
     -Q_{\mathrm{eff}} r e^{-i\pi h_0} e^{-\lambda r^2 \tilde{\theta}^2}$. Line 882 prints
     $\mathrm{d}\tilde{S}/\mathrm{d}\theta$ in place of $\mathrm{d}\tilde{S}/\mathrm{d}\tilde{\theta}$
     and writes $e^{i\pi(h_0 - 1/2)}$ in the denominator rather than $e^{i\pi h_0}$ (an omitted
     factor of $i$ in the phase before constant prefactors are absorbed into $Q$ on line 885).
  2. Line 894 displays $\mathrm{erf}(\sqrt{\lambda/\varepsilon}\,r(\pi/2 - \theta))$ with reversed
     argument sign relative to $\tilde{\theta} = (\theta - \pi/2)/\sqrt{\varepsilon}$ in Eq. (A.26);
     this only flips the sign of the arbitrary integration constant $\mathcal{S}$.
- **Formalization**: `Papers.arxiv_2510_20781.stokesInnerSwitch_matched_asymptotic`
  ([StokesRegularity.lean](Papers/arxiv_2510_20781/StokesRegularity.lean)) certifies the exact
  $\varepsilon \to 0^+$ limit of $i r e^{i\theta} \varepsilon^{h_0} \cdot \text{Eq.\ (A.23)}$ with the
  exact phase $-e^{-i\pi h_0}$, while `stokesInnerSwitch` and `stokesRealSwitchedRemainder` keep
  the Eq. (A.26) sign orientation throughout `stokesObstruction_matched_asymptotics`.


## Source & Attribution

- **Title**: *A Weakly Nonlinear Theory for Pattern Formation in Structured Models with Localized Solutions*
- **Author(s)**: Wesley J. M. Ridgway, Mohit P. Dalwadi, Philip Pearce, S. Jonathan Chapman
- **Copyright**: Copyright © 2025 Wesley J. M. Ridgway, Mohit P. Dalwadi, Philip Pearce, S. Jonathan Chapman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.20781 (`arXiv:2510.20781v1`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

The formalization covers all analytical sections and results of `main.tex`
(`arXiv:2510.20781v1`, Sections 2–6 and Appendix A) across 17 standalone modules under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Sections 2 & 3.1 (`LaplaceAsymptotics`, `LaplaceFamilies`, `ModelSteadyState`)**:
  Exponentially small remainders (`IsExpSmall`), polynomial growth bounds (`IsPolyBoundedOnIoi`),
  uniform-in-$u$ $\mathcal{O}(\varepsilon^p)$ family remainders (`IsPolyBoundedOrderOnIoi`),
  real-shifted Stirling asymptotics (`tendsto_Gamma_add_stirling`), and rigorous Jet-Laplace
  asymptotic expansion theorems on $(0, \infty)$ at scales $\varepsilon^{-1/2}$, $\varepsilon^{-3/2}$,
  and $\varepsilon^{-5/2}$ for both explicit truncated ansätze (`LaplaceAsymptotics`) and arbitrary
  $\varepsilon$-dependent WKBJ families (`LaplaceFamilies`); governing chemically structured
  cell-density and autoinducer PDE operators, spatial and state-space no-flux boundary conditions,
  global cell-density conservation, spatial reflection symmetry $x \mapsto L - x$, spatially
  homogeneous Gaussian steady state $n^*(u)$, Dirac-delta concentration as $\varepsilon \to 0^+$,
  and positive steady-state existence (`exists_pos_steadyState`, `exists_pos_steadyState_on_Ici`).
- **Section 3.2 & Section 6 (`LinearStability`)**:
  Allowed Neumann wavenumbers $k_n = n \pi / L$ and exact Fourier moment integrals, WKBJ/Laplace
  derivation of the dispersion relation for arbitrary $\varepsilon$-dependent WKBJ families and
  truncated ansätze (`dispersion_wkbj_family_isBigO`, `dispersion_wkbj_isBigO`), uniform ($k = 0$)
  stability equivalence (`uniformStability_iff`), critical diffusivity slope `critDiffusivitySlope`
  with monotonicity showing $n = 1$ ($k = \pi / L$) is critical (`critDiffusivitySlope_lt_fundamental`),
  and the logistic-growth steady-state and dispersion extension solving for an unspecified leading
  density perturbation $\hat{\rho}_0$ from the self-consistent integral constraint
  (`logisticDensityPerturbation_wkbj_family_isBigO`, `logisticDispersion_wkbj_family_isBigO`,
  `logisticDispersion_wkbj_isBigO`).
- **Appendix A (`StokesDivergence`, `StokesRegularity`)**:
  Outer WKBJ singularity structure at $u = u^*$, late-term factorial-over-power divergence for both
  constant diffusivity (`stokesPoleTerm_recurrence_and_divergence`) and general non-constant
  diffusivity $\mathcal{D}(u)$ (`stokesLateTerm_nonconst_ode_isBigO`, `stokesLateTerm_divergence`,
  `stokesNonconstODE_leadingSingularity_recurrence`), optimal-truncation remainder ODE
  (`stokesRemainder_ode`), Stirling matched-asymptotic transition from the truncated outer sum to
  the complex switching forcing and inner Gaussian layer (`stokesInnerSwitch_matched_asymptotic`),
  inner error-function Stokes smoothing built on `TauCeti.Analysis.SpecialFunctions.Erf`, and
  end-to-end Stokes obstruction theorems forcing $Q = 0$ under algebraic/polynomial boundedness
  (`stokesObstruction_matched_asymptotics`, `stokesObstruction_eps_tendsto_zero`,
  `stokesObstruction_farField_atTop`).
- **Section 4 & 4.1 (`FirstOrderWKBJ`)**:
  Slow-time $\delta$-jet expansion on $\tau = \delta^2 t$, linearized operator $\mathcal{L}$,
  separable cosine reduction, first-order WKBJ ansatz $\eta(u) = \varepsilon^{-3/2} q(u)
  K_\varepsilon(u)$, recursive inner power-series hierarchy `qCoeff`, golden cancellation identity
  (`qCoeff_golden_identity`), smooth Taylor jet uniqueness (`iteratedDeriv_eq_qCoeff`), and
  family-level plus truncated Laplace recovery of the bifurcation condition
  (`integral_wkbjEta_golden_family_isBigO`, `integral_mul_wkbjEta_family_isBigO`,
  `integral_mul_wkbjEta_isBigO`).
- **Section 4.2 (`AdjointOperator`, `SecondOrderMeanMode`, `SecondOrderHarmonic`, `SecondHarmonicSignal`, `ErrataCounterexamples`)**:
  Coupled $L^2$ inner product, formal adjoint $\mathcal{L}^*$, Green–Lagrange duality, `(1, 0)` and
  `(W cos kx, cos kx)` adjoint nullmodes, `wCoeff` recurrence and jet uniqueness, Fredholm
  solvability conditions and their $\mathcal{O}(\delta^2)$ satisfaction, second-order harmonic
  decomposition with homogeneous-mode superposition, exact Gaussian mean mode $\eta_{20}$ with
  zero-mass constant `exactRBar` and Laplace derivation of $c_{20}$ (`c20_laplace_family_isBigO`,
  `c20_laplace_isBigO`), second-harmonic WKBJ hierarchy `sCoeff`, adjoint integral elimination with
  strict bifurcation denominator positivity (`c22Lead_denom_pos_at_bifurcation`), and Laplace
  derivation of $c_{22}$ (`c22_laplace_family_isBigO`, `c22_laplace_at_bifurcation_family_isBigO`,
  `c22_laplace_at_bifurcation_isBigO`). Three local algebraic/typographical discrepancies in
  Equations (4.35), (4.39), and (4.40) are formally shown not to hold as stated via counterexample
  and repaired so all downstream derivations hold; see `## Formalization Notes`.
- **Sections 4.3 & 5 (`AmplitudeIntegrals`, `PitchforkBifurcation`, `RationalCubicCoeff`, `ConcreteModel`, `RegimeRealizations`)**:
  State-space overlap integrals $I_0, \dots, I_5$ and their $\mathcal{O}(\varepsilon)$ Laplace
  expansions for both arbitrary $\varepsilon$-dependent WKBJ families and truncated ansätze
  (`ampInt0_family_isBigO`–`ampInt5_family_isBigO`, `ampInt0_isBigO`–`ampInt5_isBigO`),
  third-order solvability (including homogeneous-mode invariance), Stuart–Landau cubic ODE
  reduction, positivity (`eventually_ampInt0_family_pos`, `eventually_ampInt0_pos`), pitchfork
  bifurcation unfolding via `PaperLib.Analysis.Bifurcation.{Basic,ScalarNormalForm}`
  (`exists_supercritical_pitchfork_amplitude`, `exists_subcritical_pitchfork_amplitude`), linear
  stability dichotomy (`pitchfork_nontrivial_stability_dichotomy`), nontrivial density profiles
  `bifurcatingDensityLead` (`bifurcatingDensity_wkbj_family_isBigO`, `bifurcatingDensity_wkbj_isBigO`),
  normalized order-parameter square-root scaling $\Delta\rho / \rho^* = b \sqrt{|\mathcal{D}_*' -
  \mathcal{D}_{0*}'|}$ (`densityOrderParam_wkbj_family_isBigO`, `densityOrderParam_wkbj_isBigO`),
  rational reduction `pitchforkCubicCoeffRat`, the concrete hyperbolic-tangent motility and
  Michaelis–Menten model via `TauCeti.Analysis.SpecialFunctions.Hyperbolic` (`ConcreteModel`), and
  joint-satisfiability witnesses on $\Omega = (0, \pi)$ across supercritical, subcritical, and
  tricritical ($\mu = 0$) regimes (`RegimeRealizations`).

*Note on numerical plots (Figures 1–3 of Section 5)*: the paper's finite-element and
pseudo-arclength continuation curves (`oomph-lib` calculations in `fig12_combined.eps`,
`wna_phase_diagram.eps`, and `nontrivial_epsilon_small.eps`) illustrate the analytical theory
numerically; those external solver plots are empirical illustrations, while all analytical
formulas, $\mathcal{O}(\varepsilon)$ asymptotic convergence laws, order-parameter scalings, and
joint parameter-regime realizations (including $\mu > 0$, $\mu < 0$, and $\mu = 0$ via IVT) are
formally proved.

## Module Map

- [LaplaceAsymptotics.lean](Papers/arxiv_2510_20781/LaplaceAsymptotics.lean) — Exponentially small remainders, polynomial bounds, Gaussian moments, and Jet-Laplace asymptotics on $(0, \infty)$.
- [LaplaceFamilies.lean](Papers/arxiv_2510_20781/LaplaceFamilies.lean) — Uniform-polynomial $\mathcal{O}(\varepsilon^p)$ remainder calculus, $\varepsilon$-dependent Jet-Laplace family expansions, and real-shifted Stirling asymptotics.
- [ModelSteadyState.lean](Papers/arxiv_2510_20781/ModelSteadyState.lean) — Chemically structured PDEs, boundary conditions, global conservation, reflection symmetry, and Gaussian steady states.
- [StokesDivergence.lean](Papers/arxiv_2510_20781/StokesDivergence.lean) — Outer WKBJ singularities and factorial-over-power divergence for constant and non-constant diffusivity (Appendix A).
- [StokesRegularity.lean](Papers/arxiv_2510_20781/StokesRegularity.lean) — Optimal truncation, Stirling matched-asymptotic Stokes switching, error-function inner layer, and Stokes regularity obstruction (Appendix A).
- [LinearStability.lean](Papers/arxiv_2510_20781/LinearStability.lean) — Neumann wavenumbers, WKBJ dispersion relation, uniform stability, Turing threshold, and self-consistent logistic growth.
- [FirstOrderWKBJ.lean](Papers/arxiv_2510_20781/FirstOrderWKBJ.lean) — Slow-time $\delta$-jet expansion, first-order WKBJ amplitude ODE, `qCoeff`, and jet uniqueness.
- [AdjointOperator.lean](Papers/arxiv_2510_20781/AdjointOperator.lean) — Inner product, formal adjoint $\mathcal{L}^*$, Green–Lagrange duality, `wCoeff`, and Fredholm solvability.
- [SecondOrderMeanMode.lean](Papers/arxiv_2510_20781/SecondOrderMeanMode.lean) — Second-order harmonic decomposition, mean mode $\eta_{20}$, `exactRBar`, and $c_{20}$ asymptotics.
- [SecondOrderHarmonic.lean](Papers/arxiv_2510_20781/SecondOrderHarmonic.lean) — Second-harmonic WKBJ ansatz $\eta_{22}$, repaired $s$-ODE, `sCoeff`, and jet uniqueness.
- [SecondHarmonicSignal.lean](Papers/arxiv_2510_20781/SecondHarmonicSignal.lean) — Repaired $\mathrm{d}\tilde{W}/\mathrm{d}u$ adjoint elimination, nonresonance at bifurcation, and $c_{22}$ asymptotics.
- [AmplitudeIntegrals.lean](Papers/arxiv_2510_20781/AmplitudeIntegrals.lean) — State-space overlap integrals $I_0, \dots, I_5$ and their $\mathcal{O}(\varepsilon)$ Laplace asymptotics.
- [PitchforkBifurcation.lean](Papers/arxiv_2510_20781/PitchforkBifurcation.lean) — $\mathcal{O}(\delta^3)$ solvability, Stuart–Landau ODE, pitchfork normal form, stability dichotomy, and order parameter $b$.
- [RationalCubicCoeff.lean](Papers/arxiv_2510_20781/RationalCubicCoeff.lean) — Purely rational closed form `pitchforkCubicCoeffRat` and `ContinuousOn` regularity.
- [ConcreteModel.lean](Papers/arxiv_2510_20781/ConcreteModel.lean) — Concrete $\tanh$ motility and Michaelis–Menten kinetics with unconditional uniform stability.
- [RegimeRealizations.lean](Papers/arxiv_2510_20781/RegimeRealizations.lean) — Joint intended-domain $\Omega = (0, \pi)$ realizations for $\mu > 0$, $\mu < 0$, and $\mu = 0$.
- [ErrataCounterexamples.lean](Papers/arxiv_2510_20781/ErrataCounterexamples.lean) — Compiling standing-assumption counterexamples for the three discrepancies in Section 4.2.
