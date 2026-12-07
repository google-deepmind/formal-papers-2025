# Scattering of Transient Waves by an Interface with Time-Modulated Jump Conditions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory in `arXiv:2503.23129v2`.

## Formalization Notes

Discrepancies identified in the compiled LaTeX source (`crmeca-V2_clean.tex`, `arXiv:2503.23129v2`)
during Lean 4 formalization, together with compiling counterexamples and amended statements in
`namespace Papers.arxiv_2503_23129`.

### 1. Block Hessenberg Structure of the ESIM Matrices `𝐂_k^±(t)`

- **Source location**: Section 3.2 (`crmeca-V2_clean.tex`, line 654, following Eqs. (3.6)–(3.7)),
  `arXiv:2503.23129v2`.
- **Note**: The prose following Eqs. (3.6)–(3.7) describes the `(2(k+1)) × (2(k+1))` matrices
  `𝐂_k^±(t)` as having a "block lower diagonal" (block lower triangular) structure. However, already
  at row `m = 0` (the zeroth-order ESIM jump relation), `𝐂_k^±(t) 𝐔_k^±` multiplies `∂_x 𝐔^±` (block
  column `j = 1`) by `±(1/2) 𝐁(t) 𝐀^±`, and after `m` time differentiations row `m` (`0 ≤ m < k`)
  has first superdiagonal `2 × 2` block `(m, m + 1)` equal to `∓((-1)^(m+1) / 2) 𝐁(t) (𝐀^±)^(m+1)`.
  When `𝐁(t) ≠ 0`, `𝐂_k^±(t)` is therefore block lower Hessenberg (with zeros strictly above the
  first superdiagonal, `j > m + 1`) rather than block lower triangular.
- **Lean counterexample & amended statements**:
  `Papers.arxiv_2503_23129.esimOpPlus_superdiag_plexiglass_ne_zero` exhibits a nonzero `(0, 1)`
  superdiagonal block entry on `plexiglassMedium` with sinusoidal compliance modulation;
  `esimBlockPlus_superdiag`, `esimBlockMinus_superdiag`, `esimBlockPlus_eq_zero_of_gt_succ`, and
  `esimBlockMinus_eq_zero_of_gt_succ` in `FirstOrderESIM.lean` establish the exact block lower
  Hessenberg structure.

### 2. Right-Going Cauchy Initial Vector in Eq. (3.10)

- **Source location**: Section 3.3 (`crmeca-V2_clean.tex`, lines 706–719, Eq. (3.10)),
  `arXiv:2503.23129v2`.
- **Note**: Eq. (3.10) writes the initial state for a right-going wave in
  `𝐔 = (v, σ)ᵀ` as `𝐔(x, 0) = (ρ, -1 / c)ᵀ S(t₀ - x / c)`. For the homogeneous bulk system
  `∂_t 𝐔 + 𝐀 ∂_x 𝐔 = 0` with `𝐀 = [[0, -1/ρ], [-ρ c², 0]]`, a right-going wave moving at speed
  `+c` lies in the `+c`-eigenspace spanned by `(1, -ρ c)ᵀ` (equivalently `((ρ c)⁻¹, -1)ᵀ`, matching
  the velocity peak `≈ 2.98 × 10⁻⁷` m/s plotted in Figure 3(a) for Plexiglass `ρ = 1200`,
  `c = 2800`). Whenever `ρ c ≠ 1`, `(ρ, -1 / c)ᵀ` has nonzero left-going Riemann invariant
  `J^L = (v + σ / (ρ c)) / 2`.
- **Lean counterexample & amended statements**:
  `Papers.arxiv_2503_23129.printedCauchyData_not_rightGoing_plexiglass` proves on
  `plexiglassMedium` and `truncatedSinusoidPulse 45` that `printedCauchyData` is not a `+c`
  eigenvector of `bulkFluxMatrix` and has nonzero left-going component;
  `rightGoingCauchyData` and `bulkFluxMatrix_mulVec_rightGoingCauchyData` in `FirstOrderESIM.lean`
  formalize the pure right-going initial data.

### 3. Static Reflection and Transmission Coefficients in Appendix A (Eqs. (A.1)–(A.2))

- **Source location**: Appendix A (`crmeca-V2_clean.tex`, lines 1074–1088, Eqs. (A.1)–(A.2)),
  `arXiv:2503.23129v2`.
- **Note**: Three discrepancies appear in Eqs. (A.1)–(A.2):
  1. Eq. (A.1) defines `ω_♯² = 𝒞₀ ℳ₀ / 4` instead of `4 / (𝒞₀ ℳ₀)`, so substituting
     `(ω / ω_♯)²` into Eq. (A.2) yields `4 ω² / (𝒞₀ ℳ₀)` rather than `𝒞₀ ℳ₀ ω² / 4` (coming from
     `1 - (𝒬_{C₀} + i ω 𝒞₀)(𝒬_{M₀} + i ω ℳ₀) / 4`
     `= 1 + 𝒞₀ ℳ₀ ω² / 4 - 𝒬_{C₀} 𝒬_{M₀} / 4 - (i ω / 4)(𝒬_{C₀} ℳ₀ + 𝒬_{M₀} 𝒞₀)`).
  2. Once `(ω / ω_♯)²` is replaced by `𝒞₀ ℳ₀ ω² / 4`, the parenthesized factor in `T(ω)` has the
     right signs, whereas the prefactor in Eq. (A.2) writes `2 Z₂ = 2 ρ₀ c₁` instead of
     `2 Z₀ = 2 ρ₀ c₀` for velocity transmission `T_v(ω)` (or `2 Z₁ = 2 ρ₁ c₁` for stress
     transmission `T_σ(ω)`).
  3. In `R(ω)` (Eq. (A.2), `crmeca-V2_clean.tex`, line 1084), the numerator has the opposite sign
     from velocity reflection `R_v(ω)` on the non-cross terms (giving `(Z₁ - Z₀) / (Z₁ + Z₀) =
     -R_v(ω)` at perfect bonding), while also differing from stress reflection `R_σ(ω) = -R_v(ω)` on
     the sign of the cross-dissipation imaginary term
     `- i ω (1 / 4)(𝒬_{C₀} ℳ₀ + 𝒬_{M₀} 𝒞₀)(Z₁ - Z₀)`.
- **Lean counterexample & amended statements**:
  `Papers.arxiv_2503_23129.printedStaticRT_discrepancy` proves on `(ρ₀, c₀, ρ₁, c₁) = (1, 1, 1, 3)`
  with `(𝒞₀, ℳ₀, 𝒬_{C₀}, 𝒬_{M₀}, ω) = (1, 4, 0, 2, 1)` that Eq. (A.2) differs from both velocity
  and stress scattering coefficients and violates `HasComplexModulatedJumpAt` (and `T` also differs
  from `T_σ` when `ρ₀ = 2 ≠ 1 = ρ₁`);
  `hasComplexModulatedJumpAt_staticScattering_iff`, `homogeneous_static_harmonic_agreement`, and
  `static_impedance_matching_no_reflection` in `Harmonics.lean` establish the exact static
  scattering formulas.

### 4. Zero-Mean Boundary Case `ᾱ = 0` in Duhamel Boundedness (Lemma 1)

- **Source location**: Appendix C, Lemma 1 (`crmeca-V2_clean.tex`, lines 1283–1300),
  `arXiv:2503.23129v2`.
- **Note**: Lemma 1 states that every solution of `y'(t) = α(t) y(t) + β(t)` with
  `T`-periodic `α` and bounded `β` is bounded on `[0, +∞)` whenever `ᾱ ≤ 0`. At the boundary value
  `ᾱ = 0`, `e^{A(t)}` is bounded and bounded away from zero (`A(t + T) = A(t)`), so for a positive
  bounded forcing such as `β(t) = 1` the Duhamel integral `∫₀^t e^{-A(s)} β(s) ds` grows unboundedly
  as `t → +∞`. Proposition 2 itself is unaffected because the Appendix C evaluation of the mean ODE
  rate proves the strict inequality `ā < 0`.
- **Lean counterexample & amended statements**:
  `Papers.arxiv_2503_23129.lemmaDuhamel_zero_mean_counterexample` proves for every `T > 0` that
  with smooth nonconstant `T`-periodic `α(t) = cos(2π t / T)` (`ᾱ = 0`) and bounded `β(t) = 1`, the
  solution `duhamelSolution α β 0` is unbounded on `[0, +∞)`;
  `lemmaDuhamel_bounded_of_neg_mean` proves boundedness for arbitrary bounded `β` under `ᾱ < 0`, and
  `lemmaDuhamel_homogeneous_bounded_of_nonpos_mean` proves boundedness under `ᾱ ≤ 0` when `β = 0`
  (`BoundedAmplification.lean`).

### 5. Swapped Arguments of `𝔤` in the Appendix C Mean-Rate Evaluation (`f̄` and `ā`)

- **Source location**: Appendix C, proof of Proposition 2 (`crmeca-V2_clean.tex`, lines 1384–1391,
  the displayed expressions for `f̄` and `ā`), `arXiv:2503.23129v2`.
- **Note**: Combining the three periodic integrals evaluated in Appendix C gives
  `(2 + Z 𝒬_{C₀}) / √(1 - ε_C²) + Z 𝒬_{C₀} (ε_{Q_C} / ε_C)(1 - 1 / √(1 - ε_C²))`
  `= (2 + Z 𝒬_{C₀} 𝔤(ε_{Q_C}, ε_C)) / √(1 - ε_C²)`, whereas the displayed expressions for `f̄` and
  `ā` in Appendix C (`crmeca-V2_clean.tex`, lines 1384–1391) write `𝔤(ε_C, ε_{Q_C})`. Note that
  `ε_C` comes from the denominator `1 + ε_C sin(Ω t)` while `ε_{Q_C}` may equal `0` (in which case
  `(ε_C, 0) ∉ 𝒟`, whereas `(0, ε_C) ∈ 𝒟` whenever `0 < |ε_C| < 1`). Because `(ε_{Q_C}, ε_C) ∈ 𝒟`
  for all `|ε_{Q_C}| < 1` and `0 < |ε_C| < 1`, Lemma 2 still yields `𝔤(ε_{Q_C}, ε_C) > 0` and
  `ā < 0`.
- **Lean counterexample & amended statements**:
  `Papers.arxiv_2503_23129.modulationAuxF_swapped_args_discrepancy` proves on `(ε_C, ε_{Q_C}) =
  (3/5, 1/2)` that the true periodic mean differs from the formula with `𝔤(ε_C, ε_{Q_C})`;
  `periodicMean_modulationAuxF_zero`, `periodicMean_modulationAuxF`, and
  `periodicMean_complianceOdeCoeffA_neg` in `BoundedAmplification.lean` establish the exact mean
  formulas and strict negativity `ā < 0` across all `|ε_C| < 1` (including `ε_C = 0`).

## Source & Attribution

- **Title**: *Scattering of transient waves by an interface with time-modulated jump conditions*
- **Author(s)**: Michaël Darche, Raphaël Assier, Sébastien Guenneau, Bruno Lombard, Marie Touboul
- **Copyright**: Copyright © 2025 Michaël Darche, Raphaël Assier, Sébastien Guenneau, Bruno Lombard, Marie Touboul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23129 (`arXiv:2503.23129v2`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2503_23129` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or
unproved hypotheses.

- **Formalized analytical content**:
  - **Section 2.1**: One-dimensional displacement-Hooke and velocity-stress wave equations (Eq. (2.1))
    away from an interface `x₀`, one-sided limits, jump and mean operators (Eqs. (2.2)–(2.3)),
    jump-mean product identity (Eq. (2.4)), time-modulated compliance, inertia, and viscoelastic
    dissipation jump conditions (Eq. (2.5)), perfect-bonding recovery, and zero-dissipation
    displacement-jump equivalence `⟦u(·, t)⟧ = 𝒞(t) ⟪σ(·, t)⟫`.
  - **Section 2.2**: Half-line integration-by-parts identities (Eqs. (2.6)–(2.8)), interface
    jump-power decomposition (Eq. (2.9)), Proposition 1 (energy balance, Eqs. (2.10)–(2.13)),
    compact-support transient wave-packet specialization, and all five physical remarks (positivity
    of energies, static spring-mass energy equivalence, monotone energy decay for unmodulated
    dissipative interfaces, energy conservation for unmodulated undamped interfaces, and concrete
    sinusoidal wave-packet witnesses solving the bulk PDE globally and the modulated jump
    condition for all `t ∈ ℝ` with strictly positive and strictly negative total energy rates).
  - **Section 2.3 (Propositions 2 and 3), Appendix B, and Appendix C**: Weak distributional
    point-source equivalence (`F(x, t) = δ(x - x_s) S(t)`) and three-strip characteristic transport
    (`PointSource.lean`), method-of-characteristics semi-analytical solutions via Riemann invariants
    for piecewise-constant media with modulated compliance and modulated inertia (Appendix B),
    Proposition 3 static extreme-value envelope bounds for pure modulated dissipation, Duhamel's
    formula and linear ODE boundedness (Lemma 1), positivity of `𝔤` (Lemma 2), Poisson periodic
    integrals and strict negativity of the mean ODE rate `ā < 0` (Appendix C), both constructive
    and universal distributional Proposition 2 theorems for causal three-strip solutions under
    compliance and inertia modulations, and joint non-degeneracy witnesses on Plexiglass parameters.
  - **Section 2.4, Section 4.4, and Appendix A**: Sinusoidal modulation profiles (Eq. (2.14)),
    Floquet harmonic scattering ansatz (Eqs. (2.15)–(2.16)), infinite and `(2N+1) × (2N+1)` truncated
    tridiagonal harmonic-balance systems (Eq. (2.18) and the coupled `R_k`, `T_k` system),
    Proposition 4 and Remark 2 reflectionless impedance matching for sinusoidal and general periodic
    modulations (without requiring continuity of `𝒞`), periodic arrival-time phase invariance
    (`ℓ_s - ℓ_r = p c / f_m`) from Section 4.4, and exact static scattering coefficients across
    piecewise-constant media from Appendix A (Eqs. (A.1)–(A.2)).
  - **Sections 3.1–3.3**: First-order `2 × 2` velocity-stress boundary-value problem, Explicit
    Simplified Interface Method (ESIM) higher-order jump hierarchy (including Eqs. (3.6)–(3.7)) and
    perfect-bonding identity recovery, optimal derivation-order formula (`k = 5` for ADER-4), global
    `C^6` smoothness of the four-harmonic truncated-sinusoid pulse, and right-going Cauchy initial
    data (Eq. (3.10)).
- **Out of scope (numerical experiments)**: Finite-difference ADER-4 time-stepping curves (CFL
  condition `Eq. (3.3)` in Section 3.1), empirical grid-convergence plots (Section 3.4), and
  discrete FFT signal comparisons in Sections 4.1–4.4.

See `## Formalization Notes` for source discrepancies identified during formalization, together
with their Lean counterexamples and amended statements.

## Module Overview

| Module | Paper sections | Key declarations |
|:--- |:--- |:--- |
| `JumpOperators.lean` | Section 2.1 (Eqs. (2.2)–(2.4)) | `HasSideLimitsAt`, `rightLimit`, `leftLimit`, `jumpAt`, `meanAt`, `jumpAt_mul` |
| `Defs.lean` | Sections 2.1–2.2, 2.4, 3.3 (Eqs. (2.1), (2.5), (2.10)–(2.11), (2.14)) | `ElasticMedium`, `InterfaceModulation`, `IsWaveFieldOffOn`, `IsDisplacementWaveOffOn`, `HasModulatedJumpAt`, `HasComplexModulatedJumpAt`, `bulkEnergy`, `interfaceEnergy`, `totalEnergy` |
| `EnergyBalance.lean` | Sections 2.1–2.2 (Proposition 1; Eqs. (2.6)–(2.13)) | `left_halfLine_power_identity`, `right_halfLine_power_identity`, `hasDerivAt_totalEnergy`, `deriv_totalEnergy_eq`, `totalEnergy_antitone_of_unmodulated`, `totalEnergy_eq_of_unmodulated_undamped`, `exists_modulation_totalEnergy_deriv_pos_and_neg`, `displacement_jump_eq_compliance_mul_meanStress_of_zero_dissip` |
| `FirstOrderESIM.lean` | Sections 3.1–3.3 (first-order BVP, ESIM hierarchy incl. Eqs. (3.6)–(3.7), Eq. (3.10)) | `IsFirstOrderWaveBVPOn`, `isFirstOrderWaveBVPOn_waveFieldVec_iff`, `esim_higher_order_jump`, `esim_truncated_transfer`, `esimTransferOp_perfectBonding`, `optimalEsimOrder`, `contDiff_six_truncatedSinusoidPulse`, `rightGoingCauchyData` |
| `Characteristics.lean` | Section 2.3 (Proposition 3) & Appendix B (Riemann invariants & characteristics) | `riemannRight_const_along_segment`, `riemannLeft_const_along_segment`, `compliance_characteristic_derivation`, `analyticCompliance_isWaveField_and_jump`, `inertia_characteristic_derivation`, `analyticInertia_isWaveField_and_jump`, `pureComplianceDissip_mem_uIcc_static_extremes`, `pureInertiaDissip_mem_uIcc_static_extremes` |
| `PointSource.lean` | Sections 2.1, 2.3 & Appendix C (distributional `δ(x - x_s) S(t)` PDE & 3-strip transport) | `HasPointSourceJumpAt`, `pointSource_distributional_eq_iff`, `three_strip_char_transport`, `two_outWave_pointSource_hypotheses`, `three_strip_pointSource_recon_and_bounds` |
| `BoundedAmplification.lean` | Section 2.3 (Proposition 2) & Appendix C (Lemmas 1–2; periodic mean bounds) | `lemmaDuhamel_bounded_of_neg_mean`, `auxFuncG_pos`, `periodicMean_complianceOdeCoeffA_neg`, `sinusoidal_compliance_scattered_fields_bounded`, `sinusoidal_inertia_scattered_fields_bounded`, `sinusoidal_compliance_pointSource_uniqueness_and_bounded`, `sinusoidal_inertia_pointSource_uniqueness_and_bounded`, `plexiglass_modulated_scattering_nondegenerate`, `plexiglass_pointSource_uniqueness_nondegenerate` |
| `Harmonics.lean` | Sections 2.4, 4.4 & Appendix A (Proposition 4, Remark 2; Eqs. (2.15)–(2.18), (A.1)–(A.2)) | `hasComplexModulatedJumpAt_sinusoidal_iff`, `truncatedHarmonicMatrix_mulVec_eq`, `general_periodic_impedance_matching_no_reflection`, `sinusoidal_impedance_matching_no_reflection`, `periodic_interface_arrival_shift_invariant`, `hasComplexModulatedJumpAt_staticScattering_iff` |
