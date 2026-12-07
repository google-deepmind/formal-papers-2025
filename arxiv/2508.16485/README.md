# Underdamped Langevin MCMC with Third Order Convergence (`arXiv:2508.16485v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Maximilian Scott, Dáire O'Kane, Andraž Jelinčič, and James Foster, *"Underdamped Langevin MCMC with third order convergence"* (`arXiv:2508.16485v1`).

## Source & Attribution

- **Title**: *Underdamped Langevin MCMC with third order convergence*
- **Author(s)**: Maximilian Scott, Dáire O'Kane, Andraž Jelinčič, James Foster
- **Copyright**: Copyright © 2025 Maximilian Scott, Dáire O'Kane, Andraž Jelinčič, James Foster (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.16485 (`arXiv:2508.16485v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Namespace

- **Namespace**: All declarations live inside `namespace Papers.arxiv_2508_16485`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `MeasureTheory.lpNorm`, `ProbabilityTheory.IsPreBrownianReal`, `ProbabilityTheory.pathwiseFlow`, `ProbabilityTheory.kolmogorovExpectationSolution`, `TauCeti.wassersteinEDist`).
- **Scope**: All mathematical definitions, lemmas, propositions, theorems, corollaries, and proofs compiled in `arXiv:2508.16485v1` (Sections 1–4 and Appendices A–D) are formalized, including repaired statements for all source discrepancies documented under [`## Formalization Notes`](#formalization-notes) together with compiling genuine-carrier counterexamples and non-vacuous multi-dimensional witnesses (`quadraticPotential` on `ℝ²` and Bayesian `logisticPotential` on `ℝ³`). Empirical benchmark timings, figures, dataset experiments (`titanic`, `banana`, `flare_solar`, `image`, `splice`, `isolet_ab`), Diffrax/NumPyro implementation remarks, and the informal Section 5 future-work sketch (Figure 7) lie outside formal theorem scope (though the Monte Carlo strong error estimator in Definition 12, Eq. (26) and the Bayesian logistic regression potential in Section 4, Eqs. (21)–(24) are formalized).

## Module Map

Concrete modules under [`Papers/arxiv_2508_16485/`](Papers/arxiv_2508_16485/) (no umbrella module):

### 1. Standing Assumptions, `L_p` Tools, Kernels, and Potentials
- [`Assumptions.lean`](Papers/arxiv_2508_16485/Assumptions.lean) — Gauss–Legendre nodes `lambdaPlus`/`lambdaMinus`, potential assumptions `(A.1)–(A.4)` (`HasPotentialA1`–`HasPotentialA4`), rank-1 symmetric Baillon–Haddad `secantHessian`, and `quadraticPotential` witness.
- [`LpBounds.lean`](Papers/arxiv_2508_16485/LpBounds.lean) — `cauchy_schwarz_young` (Theorem 24, Eq. (43)), interval Minkowski bound `lpNorm_intervalIntegral_le`, bilinear/trilinear `lpNorm` Hölder inequalities, and the six derivative `L_p` estimates (Theorem 23, Eqs. (37)–(42)).
- [`PhiFunctions.lean`](Papers/arxiv_2508_16485/PhiFunctions.lean) — Exponential kernels `phiFn γ h k x` (Definition 21, Eq. (35)), polynomial combination bound (Theorem 22, Eq. (36)), semigroup identities, and Taylor bounds up to order 5.
- [`Potentials.lean`](Papers/arxiv_2508_16485/Potentials.lean) — Bayesian logistic regression likelihood (Eq. (21)), Bayes posterior identity (Eq. (22)), `logisticPotential` and `logisticPotentialLiteral` (Eqs. (23)–(24)), `(A.1)–(A.4)` proofs, and `d + 1 = 3` non-vacuity witness.

### 2. Brownian Integrals, Shifted ODE, ULD Flow, and Gibbs Stationarity
- [`WienerIntegrals.lean`](Papers/arxiv_2508_16485/WienerIntegrals.lean) — Centered multivariate Gaussian moment bound (Theorem 16, Eq. (29)), space-time functionals `pathW/H/K/M` (Definition 3, Eq. (6); Theorem 19, Eq. (32)), deterministic Fubini identities (Theorem 4, Eq. (7); Theorem 19, Eq. (33)), and Riemann-sum measurability.
- [`BrownianFunctionals.lean`](Papers/arxiv_2508_16485/BrownianFunctionals.lean) — `IsFilteredStandardBrownianVec`, Paley–Wiener–Zygmund bridge for `bmW/H/K/M`, mutual independence, exact Gaussian laws (Theorem 4; Theorem 19; Corollary 20, Eq. (34)), and conditional expectation zeroing.
- [`ShiftedODE.lean`](Papers/arxiv_2508_16485/ShiftedODE.lean) — Piecewise linear Brownian path (Definition 5), shifted Langevin ODE (Definition 6, Eq. (8)), global existence/uniqueness, and variation of constants.
- [`LangevinFlow.lean`](Papers/arxiv_2508_16485/LangevinFlow.lean) — Measure-preserving phase-space isomorphism (`phasePack`/`phaseUnpack`), ULD pathwise flow (`uldFlow`/`uldPos`/`uldVel`, `SolvesULD`), adaptedness, `MemLp`, cocycle property, and Kolmogorov expectation bridge.
- [`GibbsMeasure.lean`](Papers/arxiv_2508_16485/GibbsMeasure.lean) — Target/phase Gibbs densities (`targetGibbsMeasure`, `gaussianVec`, `gibbsMeasure`), partition function positivity, and stationary `MemLp` bounds.
- [`LangevinKolmogorov.lean`](Papers/arxiv_2508_16485/LangevinKolmogorov.lean) — Radial potential mollification preserving `(A.1)–(A.2)` and compact-support Kolmogorov backward integration by parts against the Gibbs weight.
- [`LangevinStationary.lean`](Papers/arxiv_2508_16485/LangevinStationary.lean) — Invariance of `gibbsMeasure` along `uldFlow` and arbitrary `SolvesULD` trajectories.
- [`LangevinGlobalBounds.lean`](Papers/arxiv_2508_16485/LangevinGlobalBounds.lean) — 1D Steklov IBP induction and `d`-dimensional lifting proving Theorem 14 (Eq. (27)), Corollary 17 (Eq. (30)), and Theorem 9 (Eqs. (16)–(17)).

### 3. QUICSORT Scheme and Exponential Contractivity
- [`QuicsortScheme.lean`](Papers/arxiv_2508_16485/QuicsortScheme.lean) — `quicsortNext` and `quicsortProcess` (Definition 1, Eq. (3)), repaired two-stage contraction splitting (Appendix B, Eq. (44)), and Theorem 38 (Eq. (86)).
- [`QuicsortContractionSteps.lean`](Papers/arxiv_2508_16485/QuicsortContractionSteps.lean) — Coordinate transform `(coordW, coordZ)`, symmetric secant matrix bounds, and Theorems 25–26 (Eqs. (45)–(51)).
- [`QuicsortContractivity.lean`](Papers/arxiv_2508_16485/QuicsortContractivity.lean) — Theorem 27 (Eqs. (52)–(53)), Theorem 28 (Eqs. (54)–(56)), repaired `ℓ²` and `√2`-factor `ℓ¹` versions of Theorem 8 (Eqs. (13)–(15)), and Remark 29.

### 4. Stochastic Taylor Expansions and Remainder Bounds
- [`UldTaylorIdentities.lean`](Papers/arxiv_2508_16485/UldTaylorIdentities.lean) — Symmetry of `thirdDeriv`, tangent FTC identities, shifted `SolvesULD` equations, and ULD remainder definitions `uldRemX1`–`3`, `uldRemV1`–`3`.
- [`UldTaylorExpansion.lean`](Papers/arxiv_2508_16485/UldTaylorExpansion.lean) — All six ULD stochastic Taylor expansions (Theorem 31, Eqs. (57a)–(60c)) and remainder measurability.
- [`UldRemainderBounds.lean`](Papers/arxiv_2508_16485/UldRemainderBounds.lean) — Iterated integral `L_p` bounds, repaired ULD remainder constants (`uldRemCX1`–`3`, `uldRemCV1`–`3`), and order-1 remainder bounds.
- [`UldHigherRemainderBounds.lean`](Papers/arxiv_2508_16485/UldHigherRemainderBounds.lean) — Order 2–3 ULD remainder bounds and `SolvesULD` specializations completing Theorem 32 (Eqs. (61)–(66)).
- [`QuicsortTaylorExpansion.lean`](Papers/arxiv_2508_16485/QuicsortTaylorExpansion.lean) — QUICSORT stage shifts, integral remainders `quicsortI1`–`3` / `quicsortITilde1`–`3` (Eq. (70)), and order 1–3 expansions (Theorem 33, Eqs. (67a)–(69f)).
- [`QuicsortIntegralBounds.lean`](Papers/arxiv_2508_16485/QuicsortIntegralBounds.lean) — Repaired QUICSORT remainder constants (`quicsortRemCX1`–`3`, `quicsortRemCV1`–`3`) and `L_{2p}` stage/integral bounds.
- [`QuicsortRemainderBounds.lean`](Papers/arxiv_2508_16485/QuicsortRemainderBounds.lean) — Order 1–2 QUICSORT remainder bounds (Theorem 34, Eqs. (71)–(74)).
- [`QuicsortOrder3Phi.lean`](Papers/arxiv_2508_16485/QuicsortOrder3Phi.lean) — Order-3 scalar `phiFn` coefficient remainder bounds.
- [`QuicsortOrder3PosBounds.lean`](Papers/arxiv_2508_16485/QuicsortOrder3PosBounds.lean) — `L_4` stage estimates and order-3 QUICSORT position remainder bound `lpNorm_quicsortRemX3_le`.
- [`QuicsortHigherRemainderBounds.lean`](Papers/arxiv_2508_16485/QuicsortHigherRemainderBounds.lean) — Order-3 QUICSORT momentum remainder bound and `SolvesULD` specializations completing Theorem 34 (Eqs. (75)–(76)).

### 5. Local Error, Global Convergence, `W_2` Mixing, and Counterexample Witnesses
- [`LocalError.lean`](Papers/arxiv_2508_16485/LocalError.lean) — `strongErrorEstimator` (Definition 12, Eq. (26)), explicit local constants, conditional expectation tools, and order 1–2 local strong/weak/conditional bounds.
- [`LocalOrder3Components.lean`](Papers/arxiv_2508_16485/LocalOrder3Components.lean) — Conditional zeroing for `h^{3.5}` stochastic terms, order-3 local position error, and the velocity centering decomposition `v_{r₂} = v_{t₀} + (v_{r₂} - v_{t₀})`.
- [`LocalHigherError.lean`](Papers/arxiv_2508_16485/LocalHigherError.lean) — Order-3 local strong, weak, and conditional weak bounds completing Theorem 10 (Eqs. (18)–(20)), Theorem 35 (Eqs. (77)–(82)), and Corollary 36 (Eqs. (83)–(85)).
- [`CoordTransform.lean`](Papers/arxiv_2508_16485/CoordTransform.lean) — Block matrix `coordMatrix`, exact singular values/condition number `coordCondNum`, `L_2` equivalence, `quicsortProcess` adaptedness, and conditional inner-product inequality.
- [`GlobalErrorCore.lean`](Papers/arxiv_2508_16485/GlobalErrorCore.lean) — Step-size threshold `quicsortMaxStep`, explicit `d`-/`h`-independent constants (`globalErrBeta`, `globalErrC1`–`3`), and filtered linear global `L_2` error bound.
- [`GlobalErrorQuadratic.lean`](Papers/arxiv_2508_16485/GlobalErrorQuadratic.lean) — Filtered quadratic order-3 (`O(h³)`) global bound and augmented natural filtration upgrade `unfiltered_to_filtered_version`.
- [`GlobalError.lean`](Papers/arxiv_2508_16485/GlobalError.lean) — Unfiltered `global_error_bound` (Theorem 7, Eqs. (9)–(12)), `global_error_bound_app` (Theorem 39), and `SolvesULD.global_error_bound`.
- [`WassersteinConvergence.lean`](Papers/arxiv_2508_16485/WassersteinConvergence.lean) — `wassersteinEDist_le_lpNorm_two` (Eq. (5)), Markov distributional invariance, `quicsort_W2_convergence` (Theorem 2, Eq. (4)), and joint multi-dimensional non-vacuity witnesses (`quadraticPotential_global_and_W2_witness`, `logisticPotential_global_and_W2_witness`).
- [`ErrataGlobalDivergence.lean`](Papers/arxiv_2508_16485/ErrataGlobalDivergence.lean) — Geometric `2^n` divergence counterexamples at `h = 1` for Theorem 2, Theorem 7, and Theorem 39 without `h ≤ quicsortMaxStep`.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2508_16485/ErrataCounterexamples.lean) — Compiling genuine-carrier counterexamples for all remaining source discrepancies (Theorem 8, Theorem 23, Theorem 31, Theorem 32, Appendix B Eq. (44), Theorem 34, Theorem 35, Corollary 36, and Section 4 Eqs. (23)–(24)).

## Formalization Notes

Every item below notes a mathematical discrepancy identified while formalizing compiled equations, statements, or proof steps in `Underdamped_Langevin_MCMC_with_third_order_convergence.tex` (`arXiv:2508.16485v1`). Each is paired with a compiling genuine-carrier counterexample under standard Lean axioms in [`ErrataGlobalDivergence.lean`](Papers/arxiv_2508_16485/ErrataGlobalDivergence.lean) or [`ErrataCounterexamples.lean`](Papers/arxiv_2508_16485/ErrataCounterexamples.lean), together with a sharp repaired statement proved in full across the formalization.

### 1. Small-step threshold in Theorem 2, Theorem 7, and Theorem 39

- **Compiled source (`arXiv:2508.16485v1`)**: `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:140–146` (Theorem 2, Eq. (4)), `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:356–375` (Theorem 7, Eqs. (9)–(12)), and `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:1992–2012` (Theorem 39).
- **Note**: All three global theorem statements assume fixed step size `0 < h ≤ 1`, whereas the contraction proofs invoke a sufficiently small step-size condition (`α > 0` and `α h ≤ 1 / 2`, lines 365, 2072–2073, 2131). Additionally, Theorem 2 (Eq. (4), line 144) omits the Theorem 7 / Theorem 39 friction hypothesis `γ ≥ 2 √(u M₁)`, prints `c e^{-n β h}` without binding `c > 0` in its prose quantifier, and relies on `X₀ ∈ L_2(μ₀)` and `V₀ ~ N(0, u I_d)` independent of `(X₀, W)` to define the synchronous coupling with the stationary diffusion; likewise, Theorem 7 and Theorem 39 make `X₀ ∈ L_2(P)` (`MemLp X₀ 2 P`, avoiding Mathlib's `lpNorm` totalization of infinite moments to `0`) and independence of `(X₀, x₀, v₀)` from `W` explicit.
- **Counterexamples (`ErrataGlobalDivergence.lean`)**: `Papers.arxiv_2508_16485.erratum_global_error_bound_omits_small_step` and `Papers.arxiv_2508_16485.erratum_W2_convergence_omits_small_step` construct `d = 2`, `f(x) = (144 / 2) ‖x‖²` (`m = M₁ = 144`, `M₂ = M₃ = 0`), `u = 1`, `γ = 24 = 2 √(u M₁)`, and `h = 1` satisfying every stated hypothesis while `‖X_n - x_{t_n}‖_{L_2}` and `W_2(Law(X_n), π)` diverge geometrically (`≥ 2^n - ‖x₀‖_{L_2}`), falsifying the global and `W_2` bounds for any `α, β, c, C` without a small-step restriction.
- **Repaired formalization**: [`GlobalError.lean`](Papers/arxiv_2508_16485/GlobalError.lean) (`global_error_bound`, `global_error_bound_app`) and [`WassersteinConvergence.lean`](Papers/arxiv_2508_16485/WassersteinConvergence.lean) (`quicsort_W2_convergence`) include the explicit threshold `0 < h ≤ quicsortMaxStep γ u m M₁` (`GlobalErrorCore.lean`), bind `c > 0`, and state `γ ≥ 2 √(u M₁)` and the required independence and second-moment hypotheses explicitly.

### 2. Cauchy–Schwarz `√2` factor in the `ℓ¹` contraction bound of Theorem 8

- **Compiled source (`arXiv:2508.16485v1`)**: `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:412–429` (Theorem 8, Eq. (14)) and `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:1350–1352` (Remark 30).
- **Note**: Appendix B proves the `ℓ²` contraction `‖W_{n+1}‖_{L_2}^2 + ‖Z_{n+1}‖_{L_2}^2 ≤ e^{-2 α h_n} (‖W_n‖_{L_2}^2 + ‖Z_n‖_{L_2}^2)` (Theorem 28, Eq. (55)), whereas Theorem 8 (Eq. (14)) states the `ℓ¹` inequality `‖W_{n+1}‖_{L_2} + ‖Z_{n+1}‖_{L_2} ≤ e^{-α h_n} (‖W_n‖_{L_2} + ‖Z_n‖_{L_2})` without the Cauchy–Schwarz `√2` factor (`a + b ≤ √2 √(a² + b²)`).
- **Counterexample (`ErrataCounterexamples.lean`, `QuicsortContractivity.lean`)**: `Papers.arxiv_2508_16485.erratum_contractivity_omits_sqrt_two` exhibits vectors on `EuclideanSpace ℝ (Fin 2)` satisfying the `ℓ²` contraction with equality while `‖w₁‖ + ‖z₁‖ = √2 e^{-α h} (‖w₀‖ + ‖z₀‖)`, and `Papers.arxiv_2508_16485.erratum_quicsortNext_contractivity_omits_sqrt_two` confirms that an actual `quicsortNext` step on `quadraticPotential 1` in `ℝ²` (`γ = 2, u = 1, w = 0`) violates the `√2`-free `ℓ¹` bound for all sufficiently small `h > 0`.
- **Repaired formalization**: [`QuicsortContractivity.lean`](Papers/arxiv_2508_16485/QuicsortContractivity.lean) proves both the exact `ℓ²` contraction `lpNorm_quicsortNext_coord_euclid_le` (used by `GlobalErrorCore.lean` without losing `√2`) and the `√2`-factor `ℓ¹` inequality `lpNorm_quicsortNext_coord_l1_le`.

### 3. Sign of the `h²` drift term in Theorem 31, Eq. (57b)

- **Compiled source (`arXiv:2508.16485v1`)**: `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:1366` (Theorem 31, Eq. (57b)).
- **Note**: Line 1366 prints `- (1 / 2) h_n² (-γ v_{t_n} - u ∇f(x_{t_n}))` instead of `+ (1 / 2) h_n² (-γ v_{t_n} - u ∇f(x_{t_n}))` (correctly written on line 1368 of Eq. (57c)).
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2508_16485.erratum_uld_pos_expansion_2_sign` proves that on stationary `d = 2` ULD with `f(x) = (1 / 2) ‖x‖²`, `γ = 2`, `u = 1`, replacing `+` by `-` produces an `Ω(h²)` residual exceeding `C h³` for small `h ∈ (0, 1]`.
- **Repaired formalization**: [`UldTaylorExpansion.lean`](Papers/arxiv_2508_16485/UldTaylorExpansion.lean) (`uld_pos_expansion_2`, `uldPos_expansion_2`) proves the exact expansion with `+ (1 / 2) (t₁ - t₀)² • (-(γ • v_{t₀}) - u • ∇f(x_{t₀}))`.

### 4. Sign and Hessian factor of the `u²` gradient term in Theorem 31, Eq. (58c) and Theorem 33, Eq. (68c)

- **Compiled source (`arXiv:2508.16485v1`)**: `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:1383` (Theorem 31, Eq. (58c)) and `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:1543` (Theorem 33, Eq. (68c)).
- **Note**: Both lines print `- u² ∇f(x_{t_n}) ∇f(x_{t_n})` in place of `+ u² ∇²f(x_{t_n}) ∇f(x_{t_n})` (missing the Hessian `∇²f` and flipping the sign; line 1584 of Eq. (69f) writes the correct `+ u² ∇²f(X_n) ∇f(X_n)` term).
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2508_16485.erratum_momentum_expansion_3_grad_term` evaluates `f(x) = (1 / 2) ‖x‖²` at `X = e₀`, showing `∇²f(X) ∇f(X) = e₀ ≠ -∇f(X)` and that using the printed `- u² ∇f(X)` coefficient in `quicsortVNext` creates an `Ω(h³)` error exceeding `C h⁴`.
- **Repaired formalization**: [`UldTaylorExpansion.lean`](Papers/arxiv_2508_16485/UldTaylorExpansion.lean) (`uld_vel_expansion_3`) and [`QuicsortTaylorExpansion.lean`](Papers/arxiv_2508_16485/QuicsortTaylorExpansion.lean) (`quicsortVNext_taylor_three`) prove the expansion with `+ u² • hessian f x (gradient f x)`.

### 5. Iterated triple-integral upper limit in Theorem 31, Eq. (59b) and constant in Theorem 32

- **Compiled source (`arXiv:2508.16485v1`)**: `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:1393` (Theorem 31, Eq. (59b)) and `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:1506–1511` (Theorem 32).
- **Note**: Line 1393 sets the innermost upper limit of the second triple integral in `R_x^{(2)}` to `t_{n+1}` rather than `r₂` (which integrates a constant to `h³ / 2` instead of `h³ / 6`). Separately, lines 1506–1511 evaluate `∫_{t_n}^{t_{n+1}} ∫_{t_n}^{r₁} ∫_{t_n}^{r₂} (r₂ - t_n) dr₃ dr₂ dr₁` as `h⁴ / 24` instead of `h⁴ / 12`, halving the true `γ u² M₂` and `u^{2.5} √M₁ M₂` contributions (`4 √3 / 24` and `3 √3 / 24` rather than `3 √3 / 24` and `2 √3 / 24`).
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2508_16485.erratum_uld_remainder_triple_integrals` proves `(∫_{0}^h ∫_{0}^{r₁} ∫_{0}^h 1) = h³ / 2 ≠ h³ / 6` and `(∫_{0}^h ∫_{0}^{r₁} ∫_{0}^{r₂} r₂) = h⁴ / 12 ≠ h⁴ / 24` for all `h > 0`.
- **Repaired formalization**: [`UldTaylorIdentities.lean`](Papers/arxiv_2508_16485/UldTaylorIdentities.lean) (`uldRemX2`) uses upper limit `r₂`, and [`UldRemainderBounds.lean`](Papers/arxiv_2508_16485/UldRemainderBounds.lean) (`uldRemCV3`) carries the exact `h⁴ / 12` coefficients.

### 6. Unstated `γ² ≥ 2 u M₁` assumption and `u` factors in Theorem 32 and Theorem 35

- **Compiled source (`arXiv:2508.16485v1`)**: `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:1461,1479,1497,1510` (Theorem 32) and `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:1879–1892` (Theorem 35).
- **Note**: Line 1461 assumes `γ² ≥ 2 u M₁` to replace `‖(γ² I - c u ∇²f(x)) v‖_{L_2}` by `(γ² - u m) ‖v‖_{L_2}`, although neither Theorem 32 nor Theorem 35 imposes any lower bound on `γ`. In addition, lines 1479, 1497, and 1510 drop an outer factor of `u` in the last `- u • (...)` term of `R_x^{(3)}`, `R_v^{(2)}`, and `R_v^{(3)}` (printing `u` instead of `u²` on lines 1479 and 1497, and `u^{1.5}` instead of `u^{2.5}` on line 1510).
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2508_16485.erratum_uld_remainder_gamma_sq_and_u_factor` exhibits `(A.1)–(A.2)` with `γ = 1`, `u = 1`, `m = M₁ = 2` where `γ² - u m < 0` and `γ² - 2 u M₁ < 0`, and on `logisticPotential` proves `‖u • ∇³f(z₀)(v, v)‖_{L_2}` grows as `u²` and exceeds `C u` for large `u`.
- **Repaired formalization**: [`UldRemainderBounds.lean`](Papers/arxiv_2508_16485/UldRemainderBounds.lean) and [`LocalError.lean`](Papers/arxiv_2508_16485/LocalError.lean) replace `γ² - u m` with `γ² + u M₁` / `γ² + 2 u M₁` (valid for all `γ, u > 0` without requiring `γ² ≥ 2 u M₁`) and include the full `u²` and `u^{2.5}` powers.

### 7. Splitting formulas in Appendix B, Eq. (44) and remainder coefficients in Theorem 34

- **Compiled source (`arXiv:2508.16485v1`)**: `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:1060–1065` (Appendix B, displays following Eq. (44)) and `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:1740–1796` (Theorem 34).
- **Note**:
  - Lines 1060–1064 omit `1 / h_n` in the `C_n` terms and line 1065 prints `+ σ (H_n - 6 K_n)` instead of `- σ (H_n - 6 K_n)` (contrary to Definition 1, Eq. (3), lines 127–133).
  - Line 1740 / 1744 omits the factor `σ` in `γ σ u M₁` of `C_X^{(3)}`; line 1762 prints `/ 60` instead of `/ 120` in the `σ u^{1.5} M₂` term of `C_V^{(2)}` (note the `/ 60` fraction exceeds `1`, whereas the true `/ 120` term is `< 8 / 9 < 1` as used on line 1765); lines 1781 / 1784 / 1793 drop one `M₁` factor in `‖∇²f(X_n) I_1^{(-)}‖₂`; and lines 1789 / 1790 / 1796 drop `u²` from the `M₁² M₂` terms of `C_V^{(3)}`.
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2508_16485.erratum_quicsort_split_and_remainder_coeffs` constructs an explicit phase-space input where the printed Appendix B splitting sum (lines 1060–1065, following Eq. (44)) differs from `quicsortNext`, and verifies the arithmetic inequalities for lines 1740, 1762, 1781, and 1789.
- **Repaired formalization**: [`QuicsortScheme.lean`](Papers/arxiv_2508_16485/QuicsortScheme.lean) (`quicsortNext_eq_split_add_correction`), [`QuicsortIntegralBounds.lean`](Papers/arxiv_2508_16485/QuicsortIntegralBounds.lean) (`quicsortRemCX3`, `quicsortRemCV2`, `quicsortRemCV3`), [`QuicsortRemainderBounds.lean`](Papers/arxiv_2508_16485/QuicsortRemainderBounds.lean), and [`QuicsortHigherRemainderBounds.lean`](Papers/arxiv_2508_16485/QuicsortHigherRemainderBounds.lean) prove the exact decomposition and remainder bounds.

### 8. Uncentered triple stochastic integral and `L₃` stage term in Theorem 35 and Corollary 36

- **Compiled source (`arXiv:2508.16485v1`)**: `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:1860,1886` (Theorem 35) and `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:1923` (Corollary 36).
- **Note**: Lines 1860 and 1923 state that `∫_{t_n}^{t_{n+1}} ∫_{t_n}^{r₁} ∫_{t_n}^{r₂} ∇³f(x_{t_n})(v_{r₂}, W_{t_n, r₃}) dr₃ dr₂ dr₁` is centered (zero unconditional and `ℱ_n`-conditional mean), whereas `v_{r₂}` depends on the Brownian path on `[t_n, r₂]`. Separately, line 1886 omits the `O(h_n^{3.5})` QUICSORT stage third-derivative term `- σ u ∇³f(x_{t_n})(v_{t_n}, L_n^{(3)})`.
- **Counterexamples (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2508_16485.erratum_local_error_triple_integral_uncentered` proves on stationary `quadraticPotential 1` ULD (`γ = u = 1`) that `∫ ω, (∫₀^h ∫₀^{r₁} ∫₀^{r₂} ⟪v_{r₂}, W_{r₃} - W₀⟫)` is strictly positive for small `h ∈ (0, 1]` (witnessing the non-centeredness of `(v_{r₂}, W_{r₃} - W₀)` via the inner-product proxy `⟪v, W⟫`, since `∇³f ≡ 0` on quadratic potentials); `Papers.arxiv_2508_16485.erratum_local_error_omits_L3` exhibits a `logisticPotential` evaluation point where `-(uldSigma 2 1 * 1) • thirdDeriv f z₀ v L₃ ≠ 0`.
- **Repaired formalization**: [`LocalOrder3Components.lean`](Papers/arxiv_2508_16485/LocalOrder3Components.lean) and [`LocalHigherError.lean`](Papers/arxiv_2508_16485/LocalHigherError.lean) split `v_{r₂} = v_{t_n} + (v_{r₂} - v_{t_n})` so the `v_{t_n}` part is `ℱ_n`-conditionally centered and the displacement residual contributes `O(d h_n⁴)`, while [`LocalError.lean`](Papers/arxiv_2508_16485/LocalError.lean) (`localStrongCV3`) bounds the `L₃` stage term, preserving all stated strong and weak local error orders.

### 9. Gaussian prior scaling and parenthesis placement in Section 4, Eqs. (23)–(24)

- **Compiled source (`arXiv:2508.16485v1`)**: `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:506` (Eq. (23)) and `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:511` (Eq. (24)).
- **Note**: Eq. (23) writes `θ ~ N(0, (1 / (2 Var({x_i}))) I_d)` (whose negative log-prior density is `Var({x_i}) ‖θ‖²`), while Eq. (24) prints `(1 / (4 Var({x_i}))) ‖θ‖²` (corresponding to variance `2 Var({x_i}) I_d`). Moreover, Eq. (24) closes the outer parenthesis before `+ b` (`-y_i (⟨θ, x_i⟩) + b`), unlike Eq. (21) (`-y_i (⟨θ, x_i⟩ + b)`).
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2508_16485.erratum_logistic_potential_prior_factor` checks `1 / (4 * 1) ≠ 1 / (2 * 1)` and proves `logisticPotential ≠ logisticPotentialLiteral`.
- **Repaired formalization**: [`Potentials.lean`](Papers/arxiv_2508_16485/Potentials.lean) formalizes both `logisticPotential` (matching Eq. (21)) and `logisticPotentialLiteral` (literal Eq. (24)), proving that both satisfy all standing assumptions `(A.1)–(A.4)`.

### 10. Twice differentiability hypothesis in Theorem 23, Eq. (37)

- **Compiled source (`arXiv:2508.16485v1`)**: `Underdamped_Langevin_MCMC_with_third_order_convergence.tex:217–218, 989–993` (Theorem 23, Eq. (37)).
- **Note**: Lines 989–993 state the two-sided Hessian `L_p` bound `m ‖v‖_{L_p} ≤ ‖∇²f(x) v‖_{L_p} ≤ M₁ ‖v‖_{L_p}` (Theorem 23, Eq. (37)) under only `(A.1)` (`m`-strong convexity) and `(A.2)` (`M₁`-Lipschitz gradient), without assuming twice differentiability of `f` (`Differentiable ℝ (gradient f)`). By Rademacher's theorem a `C^{1,1}` potential satisfying `(A.1)` and `(A.2)` is twice differentiable almost everywhere, not necessarily at every point, so a pointwise `∇²f(x)` assertion across arbitrary measurable evaluation maps `x : Ω → ℝ^d` (including deterministic point evaluations) requires twice differentiability explicitly.
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2508_16485.erratum_hessian_bounds_requires_twice_diff` constructs the explicit `C^{1,1}` potential `c11KinkPot(x) = (1/2) ‖x‖² + (1/2) max(x₀, 0)²` on `EuclideanSpace ℝ (Fin 2)`, proving `(A.1)` (`m = 1`) and `(A.2)` (`M₁ = 2`) globally while `gradient f` fails to be differentiable at `0` (and Lean's totalized `hessian f 0 = 0` violates the lower bound at `x ≡ 0`).
- **Repaired formalization**: [`Assumptions.lean`](Papers/arxiv_2508_16485/Assumptions.lean) (`HasPotentialA1.mul_norm_sq_le_inner_hessian`, `norm_hessian_apply_bounds`) and [`LpBounds.lean`](Papers/arxiv_2508_16485/LpBounds.lean) (`lpNorm_hessian_bounds`) pair `(A.1)`–`(A.2)` with the minimal sharp hypothesis `Differentiable ℝ (gradient f)` rather than the stronger Hessian-Lipschitz condition `(A.3)` (and [`UldRemainderBounds.lean`](Papers/arxiv_2508_16485/UldRemainderBounds.lean) supplies `ha3.differentiable_gradient`).

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2508_16485'
lake exe axioms --root Papers
```
