# Formalization of `arXiv:2511.05727v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This formalization covers Kirone Mallick, Gabriel Téllez, and Frédéric van Wijland, *"Weakly
universal dynamical correlations between eigenvalues of large random matrices"* (`arXiv:2511.05727v1`,
compiled from `mainNPB.tex`, 784 lines, 90 numbered equations) in
Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), formalizing
all sound equilibrium identities, Burgers hydrodynamics, Appendix A contour derivations, the exact
harmonic theory (Section 5.1), characteristic ODE kinematics (Sections 5.2–5.3), Section 6
Burgers flows, and Appendix B identities while formally refuting the Section 4.2–4.3 counterterm
vanishing claim (`Eq. (52)` and `mainNPB.tex:495`), the central higher-degree (`n ≥ 4`) dynamical
resolvent correlation formula (`Eqs. (3), (55)`), and the downstream Section 5.2 quartic
asymptotic correlations and `a^2 √3` decay-rate claims (`Eqs. (67)–(73)`) under all standing and
local hypotheses and omitting strictly dependent broken downstream claims rather than proving them
conditionally (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Weakly universal dynamical correlations between eigenvalues of large random matrices*
- **Author(s)**: Kirone Mallick, Gabriel Téllez, Frédéric van Wijland
- **Copyright**: Copyright © 2025 Kirone Mallick, Gabriel Téllez, Frédéric van Wijland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.05727 (`arXiv:2511.05727v1`); arXiv cond-mat.stat-mech (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formally verified positive scope**:
  - One-cut equilibrium densities, resolvents, polynomial counterterms, and discrete/continuum
    Dyson Brownian motion & Burgers hydrodynamics (Sections 2.1, 2.2, 3, and 6), including exact
    equilibrium factorizations for degrees `n = 2, 4, 6, 8` and free-potential Burgers spreading.
  - Full Appendix A double contour-residue derivation of `Γ_eq(z, z')` from `C_eq(λ, λ')` (`Eqs.
    (1)–(2), (54), (78)–(86)`) and Stieltjes–Perron discontinuity recovery (`Eq. (19)`).
  - Complete Section 5.1 harmonic (`V(λ) = λ^2 / 2`) dynamical resolvent and density correlations
    (`harmonicGamma`, `harmonicDensityCorr`, `harmonicDensityCorrTrig`, `Eqs. (56)–(62)`),
    linearized PDE satisfaction, two-point exchange symmetry, large-`t` exponential asymptotics
    `e^{-t}`, repaired `Eq. (61)` normalization `(8 π^2 β N^2)⁻¹`, and the equal-time repulsion
    to large-time attraction sign switch.
  - Section 5.2 short-time Taylor expansion and exact angular characteristic integration (`Eqs.
    (63)–(66)`), Section 5.3 partial-fraction integration and sextic/octic root and relaxation
    scales (`Eqs. (74)–(77)`), and Appendix B backward-characteristic differential identities (`Eqs.
    (87)–(90)`, including global `IntegrableOn` exponential decay along imaginary-axis quartic
    characteristics).
- **Standing-hypothesis non-vacuity**: `Papers.arxiv_2511_05727.quartic_standing_hypotheses_inhabited`
  establishes that all Section 1–2 standing and local hypotheses are jointly inhabited by the even
  quartic potential `V(λ) = λ^4 / 4` (`β = 2`, `N = 2`, `t = 1`, `z = 2a`, `z' = 3a`).
- **Numerical / figure cross-checks**: Figures `fig:flotquartic` (`mainNPB.tex:564–575`, quartic flow
  to `-i a / √2` starting below `[-a, a]`) and `fig:flotoctic` (`mainNPB.tex:670–684`, octic roots
  and relaxation rates) are verified mathematically via exact symbolic Taylor directions, explicit
  closed-form imaginary-axis quartic flows, and polynomial factorizations / relaxation-scale bounds
  in `CharacteristicsAndAppendixB.lean` and `LocalErrataRepairs.lean`.

## Module Map

- [Papers/arxiv-2511.05727.lean](Papers/arxiv_2511_05727/) — root umbrella module importing all
  nine submodules.
- [Defs.lean](Papers/arxiv_2511_05727/Defs.lean) — Stieltjes/resolvent transforms bridging `Mathlib`/`TauCeti`, Joukowsky
  physical-sheet square root `cutSqrt`, one-cut equilibrium structures, Brézin–Zee kernel,
  linearized PDE residual, and `n = 2, 4, 6, 8` parameters.
- [StaticsAndBurgers.lean](Papers/arxiv_2511_05727/StaticsAndBurgers.lean) — Sections 2.1, 2.2, 3, and 6: log-gas
  Boltzmann weights, stationary Fokker–Planck amplitude, discrete/continuum Burgers Hilbert
  identities, noise covariance, polynomial counterterms, `n = 2, 4, 6, 8` equilibrium
  factorizations, and free-potential Burgers flows.
- [EquilibriumContour.lean](Papers/arxiv_2511_05727/EquilibriumContour.lean) — Appendix A contour-residue derivation of
  `Γ_eq(z, z')` from `C_eq(λ, λ')` and Stieltjes–Perron jump recovery.
- [HarmonicCase.lean](Papers/arxiv_2511_05727/HarmonicCase.lean) — Section 4.1 Laurent moment counterterms and complete
  Section 5.1 harmonic theory (`ξ = t + χ`, `harmonicGamma`, `harmonicDensityCorr`,
  `harmonicDensityCorrTrig`, PDE satisfaction, symmetry, asymptotics, sign switch).
- [CharacteristicsAndAppendixB.lean](Papers/arxiv_2511_05727/CharacteristicsAndAppendixB.lean) — Section 5.2 ODE
  kinematics, Section 5.3 partial-fraction integration and sextic/octic relaxation scales, and
  Appendix B characteristic differential identities.
- [RefutationAndErrata.lean](Papers/arxiv_2511_05727/RefutationAndErrata.lean) — `quartic_standing_hypotheses_inhabited`,
  refutations of counterterm vanishing (`Eq. (44)`, `Eq. (52)`, `mainNPB.tex:495`), general `t = 0`
  and `t > 0` refutations of `Eqs. (3)/(55)` (PDE residuals, blowup, `z ↔ z'` asymmetry).
- [QuarticFlowRefutation.lean](Papers/arxiv_2511_05727/QuarticFlowRefutation.lean) — explicit finite-time blowup on
  `(a, ∞)`, local complex analytic quartic characteristic flow `quarticLocalFlow`, and concrete
  `t > 0` refutations of `Eqs. (3)/(55)` at the `quartic_standing_hypotheses_inhabited`
  parameters `(β = 2, N = 2, a = quarticEdge, z = 2a, z' = 3a)`.
- [QuarticRayleighRefutation.lean](Papers/arxiv_2511_05727/QuarticRayleighRefutation.lean) — exact Chebyshev-mode action
  of the `Eq. (44)` quartic PDE operator, spectral Rayleigh refutation (`μ < (3/4) a^2 < a^2 √3`)
  of the Section 5.2 quartic decay rate, and Section 5.2 `Eqs. (68), (72)` asymmetry.
- [LocalErrataRepairs.lean](Papers/arxiv_2511_05727/LocalErrataRepairs.lean) — local statement discrepancies (`Eqs. (9),
  (50), (61), (72), (73), (89)–(90)`, and `L669`/`fig:flotoctic`) with counterexamples and sharp
  repairs.

## Formalization Notes

This document records the formal verification findings for Kirone Mallick, Gabriel Téllez, and
Frédéric van Wijland, *"Weakly universal dynamical correlations between eigenvalues of large random
matrices"* (`mainNPB.tex`, `arXiv:2511.05727v1`). All disproofs,
counterexamples, and repairs are verified in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). (Note: `mainNPB.tex` numbers displayed results sequentially as
`Eq. (1)`–`Eq. (90)` without `\begin{theorem|proposition|corollary}` environments.)

---

### Part I. Counterterm, Dynamical Correlation, and Decay-Rate Findings

For even confining polynomial potentials `V` of degree `n ≥ 4`, the counterterm-neglect reduction
in Sections 4.2–4.3 does not hold, and the resulting closed-form dynamical resolvent correlation
in `Eqs. (3), (55)` and its downstream Section 5.2 quartic asymptotic predictions
(`Eqs. (67)–(73)`) cannot hold as stated. All standing and local assumptions of Sections 1–2 are
jointly inhabited on the even quartic potential `V(λ) = λ^4 / 4` by
`Papers.arxiv_2511_05727.quartic_standing_hypotheses_inhabited`.

1. **Proposition 52 (`mainNPB.tex:447`, `arXiv:2511.05727v1`) — Counterterm vanishing for `n ≥ 4` (`Eq. (52)` and its invocation for `P_Γ` at `mainNPB.tex:446–450, 495`)**
   - **Claimed**: At fixed `t > 0`, `lim_{Z→∞} Z^k R(Z, z'; t) = 0` for `k = 0, ..., n - 2`, and
     analogously `∂_z P_Γ(z; z', t) = 0` so the counterterm `P_Γ` in `Eq. (42)` / `Eq. (44)`
     contributes nothing to `Γ(z, z'; t)` (`mainNPB.tex:446–450, 495`).
   - **Formal finding**: The literal statement as formalized is negated: for `Γ_eq(z, z')`,
     `Z^2 Γ_eq(Z, z')` tends as `Z → ∞` to the strictly nonzero limit
     `(β N^2)⁻¹ (z' / √(z'^2 - a^2) - 1) ≠ 0` for all `0 < β`, `0 < N`, `0 < a`, and
     `z' ∈ ℂ \ [-a, a]` (`Papers.arxiv_2511_05727.tendsto_sq_mul_eqResolventCorr_cobounded`,
     `Papers.arxiv_2511_05727.eqResolventCorr_firstMoment_ne_zero`, concrete quartic evaluation
     `Papers.arxiv_2511_05727.eqResolventCorr_firstMoment_quartic_concrete`). Any quartic
     `Eq. (44)` solution with regular `Z⁻²` asymptotics satisfies the non-trivial moment
     conservation law `deriv δm₁ t₀ = -δm₃ t₀`
     (`Papers.arxiv_2511_05727.quartic_moment_conservation_eq44`), and no continuous-in-time
     solution matching `Γ_eq` at `t = 0` can have vanishing counterterm `δm₁(t) = 0` on `(0, ε)`
     (`Papers.arxiv_2511_05727.eq44_moment_conservation_and_nonvanishing_pos`,
     `Papers.arxiv_2511_05727.eq44_no_vanishing_counterterm_solution`).

2. **Theorem 3 (`mainNPB.tex:184`, `arXiv:2511.05727v1`) — Central dynamical resolvent correlation formula for `n ≥ 4` (`Eq. (3)`, repeated as `Eq. (55)` at `mainNPB.tex:485`)**
   - **Claimed**: `Γ(z, z'; t) = -(β N^2)⁻¹ (Q(ζ)/Q(z)) (a^2 - ζ z' + √(ζ^2-a^2) √(z'^2-a^2)) / (√(z^2-a^2) √(z'^2-a^2) (ζ - z')^2)` where `dζ/dt = Q(ζ) √(ζ^2 - a^2)`, `ζ(0) = z`.
   - **Formal finding for `V(λ) = λ^4 / 4`** (general results at both `t = 0` and `t > 0` in
     `RefutationAndErrata.lean`, and concrete `t > 0` witnesses
     `(β = 2, N = 2, a = quarticEdge, z = 2a, z' = 3a)` via `quarticLocalFlow` in
     `QuarticFlowRefutation.lean`):
     - `Papers.arxiv_2511_05727.claimedDynResolventCorr_eq44_pdeResidual_ne_zero`,
       `Papers.arxiv_2511_05727.claimedDynResolventCorr_eq44_pdeResidual_ne_eventually_pos`, and
       `Papers.arxiv_2511_05727.claimedDynResolventCorr_quartic_eq44_pde_ne_eventually_pos`:
       `Γ_claimed` solves only the counterterm-free PDE (`P_Γ = 0`) at `t = 0`
       (`Papers.arxiv_2511_05727.claimedDynResolventCorr_pdeResidual_zero_counterterm_eq`), and
       therefore has strictly nonzero `Eq. (44)` PDE residual equal to `δm₁(t) ≠ 0` at `t = 0` and
       for small `t > 0`.
     - `Papers.arxiv_2511_05727.claimedDynResolventCorr_pdeResidual_dual_ne_zero`,
       `Papers.arxiv_2511_05727.claimedDynResolventCorr_pdeResidual_dual_ne_eventually_pos`, and
       `Papers.arxiv_2511_05727.claimedDynResolventCorr_quartic_dual_pde_ne_eventually_pos`:
       `Γ_claimed` also fails the dual `z'`-variable transport PDE even with `P_Γ = 0` at `t = 0`
       and for small `t > 0` whenever `z ≠ ±z'`.
     - `Papers.arxiv_2511_05727.quarticRealChar_blowup_before_time` and
       `Papers.arxiv_2511_05727.norm_claimedDynResolventCorr_tendsto_atTop_of_blowup`: for every
       `t > 0`, there exist `z₀ ∈ (a, ∞)` and `τ ∈ (0, t)` such that the real quartic characteristic
       reaches `+∞` at time `τ < t`, creating poles on `(a, ∞)` with `‖Γ_claimed(ζ, z, z')‖ → ∞`
       and preventing global analyticity on `ℂ \ [-a, a]`.
     - `Papers.arxiv_2511_05727.claimedDynResolventCorr_symm_deriv_ne_zero`,
       `Papers.arxiv_2511_05727.claimedDynResolventCorr_symm_ne_eventually_pos`, and
       `Papers.arxiv_2511_05727.claimedDynResolventCorr_quartic_symm_ne_eventually_pos`: at
       `t = 0⁺`, `∂_t|_{t=0} (Γ_claimed(z, z'; t) - Γ_claimed(z', z; t)) ≠ 0` whenever `z ≠ ±z'`,
       so `Γ_claimed(ζ(t, z), z, z') ≠ Γ_claimed(ζ(t, z'), z', z)` for small `t > 0` (and
       concretely for `t > 0` on `quarticLocalFlow`), breaking stationary two-point exchange
       symmetry `Γ(z, z'; t) = Γ(z', z; t)`.

3. **Corollary 68 (`mainNPB.tex:595`, `arXiv:2511.05727v1`) — Section 5.2 quartic asymptotic correlations and `a^2 √3` decay rate (`Eqs. (67)–(73)`, `mainNPB.tex:589–642`)**
   - **Claimed**: At large `t`, quartic resolvent and density correlations take the forms in
     `Eqs. (68), (72), (73)` with slowest exponential decay rate `a^2 √3`.
   - **Formal finding**:
     - `Papers.arxiv_2511_05727.sec52_asymp_eq68_asymm` and
       `Papers.arxiv_2511_05727.sec52_asymp_eq72_asymm`: `Eq. (68)` (at `χ = log 2, χ' = log 3`)
       and `Eq. (72)` (at `θ = π/6, θ' = π/3`) are not symmetric under `(χ, χ') ↦ (χ', χ)` or
       `(θ, θ') ↦ (θ', θ)`, violating two-point exchange symmetry.
     - `Papers.arxiv_2511_05727.hasDerivAt_quarticPde_chebyshevMode_one`,
       `Papers.arxiv_2511_05727.hasDerivAt_quarticPde_chebyshevMode_ge_three`,
       `Papers.arxiv_2511_05727.quarticOddModeOp_posDef`,
       `Papers.arxiv_2511_05727.quarticOddModeOp_rayleigh_e0`,
       `Papers.arxiv_2511_05727.quarticOddModeOp_exists_eigenvalue_lt_decay`, and
       `Papers.arxiv_2511_05727.quarticOddModeOp_linearizedPde_eigenmode_lt_decay`: acting with
       the exact counterterm-corrected `Eq. (44)` linearized quartic PDE operator (including
       `δP₁ = (a / 2) z`) on the Chebyshev resolvent basis yields a real symmetric positive-definite
       odd-mode Jacobi Galerkin operator bounded below by `(a^2 / 2) I` whose finite
       `(M + 1) × (M + 1)` truncation admits a genuine `Eq. (44)` eigenmode with eigenvalue in
       `[a^2 / 2, (3 / 4) a^2]` (strictly `< (3 / 4) a^2` for `M ≥ 1`), strictly smaller than
       `a^2 √3`.

- **Downstream results not formalized (depend on Proposition 52, Theorem 3, and Corollary 68 above)**:
  Section 4.3 `Eq. (55)` (`eq:kgf`) as a valid dynamical resolvent correlation for `n ≥ 4`, and
  Section 5.2 `Eqs. (67)–(73)` as valid large-`t` quartic dynamical correlations or slowest decay
  rate of the quartic Dyson Brownian motion (sound characteristic-ODE / trigonometric / algebraic
  statements `Eqs. (63)–(66)` and the algebraic equivalence between repaired `Eq. (73)` and
  `Eq. (72)` are formalized).

---

### Part II. Local Statement Discrepancies and Sharp Repairs

1. **Missing `1 / π` normalization in equilibrium density (`Eq. (9)`, `mainNPB.tex:172, 217`, `arXiv:2511.05727v1`)**
   - `mainNPB.tex:172` and `Eq. (9)` (`mainNPB.tex:217`) omit the `1 / π` factor in
     `μ_W(λ) = Q(λ) √(a^2 - λ^2)`.
   - Counterexample: `Papers.arxiv_2511_05727.integral_paperUnnormDensity_eq_pi` and
     `Papers.arxiv_2511_05727.integral_paperUnnormDensity_harmonic_quartic_ne_one` show the
     unnormalized integral over `[-a, a]` equals `π ≠ 1` for every one-cut equilibrium.
   - Repair: `oneCutEquilibriumDensity Q a λ = π⁻¹ Q(λ) √(a^2 - λ^2)` (`Defs.lean`).

2. **Sign of logarithmic interaction in `E[μ]` (`Eq. (7)`, `mainNPB.tex:209`, `arXiv:2511.05727v1`)**
   - `Eq. (7)` writes `+ (1/2) ∬ μ(λ) ln |λ - λ'| μ(λ')` instead of `- (1/2) ∬ ...` (compare
     the Boltzmann weight `exp[-β N ∑ V(λ_i) + (β/2) ∑_{i≠j} ln |λ_i - λ_j|]` in `Eq. (5)`).
   - Counterexample & repair: `Papers.arxiv_2511_05727.discreteLogGasEnergy_sign_vs_plus_counterexample`
     and `Papers.arxiv_2511_05727.dysonLogGasEnergy_two_eq_sq_mul_discreteLogGasEnergy`
     (`StaticsAndBurgers.lean`).

3. **White-noise amplitude in Langevin eigenvalue SDE (`Eq. (12)`, `mainNPB.tex:242`, `arXiv:2511.05727v1`)**
   - `Eq. (12)` prints `√(1 / (β N))` rather than `√(2 / (β N))` required for stationary
     distribution `p_eq ∝ exp(-β N^2 E_disc)` under `∂_t ρ = -∂_λ [ρ F - (σ^2 / 2) ∂_λ ρ]` (note
     `Eq. (15)` uses `√(2 μ / (β N^2))`).
   - Counterexample & repair: `Papers.arxiv_2511_05727.fpStationaryFlux_boltzmann_eq_zero` vs
     `Papers.arxiv_2511_05727.fpStationaryFlux_boltzmann_sqrt_one_div_ne_zero`
     (`StaticsAndBurgers.lean`).

4. **Mixed derivatives on noise covariance (`Eqs. (23), (32)`, `mainNPB.tex:295, 340`, `arXiv:2511.05727v1`)**
   - `Eqs. (23), (32)` print `-∂_z ∂_{z'} ((G(z) - G(z')) / (z - z'))` for `∫ dμ / ((z-λ)(z'-λ))`
     before multiplying by `(z - λ)⁻¹ (z' - λ)⁻¹` derivatives from integration by parts (compare
     `Eq. (36)`, where `∂_z \bar{G} ∂_{z'} \bar{G}` already carries the derivatives and the kernel
     is `(G(z) - G(z')) / (z - z')` without `∂_z ∂_{z'}`).
   - Counterexample & repair: `Papers.arxiv_2511_05727.integral_inv_sub_mul_inv_sub` vs
     `Papers.arxiv_2511_05727.dirac_zero_noise_covariance_deriv_ne` (`StaticsAndBurgers.lean`).

5. **Typographical prime in angular response prefactor (`Eq. (50)`, `mainNPB.tex:437`, `arXiv:2511.05727v1`)**
   - `Eq. (50)` prints `q(ξ(t)) / (a sinh χ' q(χ)) δ(ξ(t) - χ')` instead of `a sinh χ` in the
     denominator (since the Jacobian `|a sinh χ'|⁻¹` cancels `a sinh ξ(t)` in `Eq. (46)` at
     `ξ(t) = χ'`, leaving `a sinh χ`).
   - Counterexample & repair: `Papers.arxiv_2511_05727.eq50_repaired_vs_paper_ne` and
     `Papers.arxiv_2511_05727.eq50_repaired_vs_paper_concrete` (`LocalErrataRepairs.lean`).

6. **Normalization factor in harmonic trigonometric correlation (`Eq. (61)`, `mainNPB.tex:535–545`, `arXiv:2511.05727v1`)**
   - `Eq. (61)` prints `(4 π β N^2)⁻¹` instead of `(8 π^2 β N^2)⁻¹` (compare `Eq. (62)`, which
     has the correct `2 π^2` denominator and matches `(8 π^2 β N^2)⁻¹`).
   - Counterexample & repair: `Papers.arxiv_2511_05727.repaired_eq61_factor_ne_paper`,
     `Papers.arxiv_2511_05727.sec51PaperCorrTrig_ne_harmonicDensityCorr`, and
     `Papers.arxiv_2511_05727.harmonicDensityCorrTrig_eq_harmonicDensityCorr`
     (`HarmonicCase.lean`, `LocalErrataRepairs.lean`).

7. **Arithmetic operator `+` vs `×` (`Eq. (72)`, `mainNPB.tex:627`, `arXiv:2511.05727v1`)**
   - The first line of `Eq. (72)` (`mainNPB.tex:627`) prints `+` rather than `×` before the 4-term
     hyperbolic bracket (as a step toward the trigonometric line of `Eq. (72)`, independently of
     its invalidity as a correlation).
   - Counterexample: `Papers.arxiv_2511_05727.sec52_eq72_plus_vs_mul_ne`
     (`LocalErrataRepairs.lean`).

8. **Wrong radical in algebraic conversion of `Eq. (72)` (`Eq. (73)`, `mainNPB.tex:639–641`, `arXiv:2511.05727v1`)**
   - In the second numerator term, `Eq. (73)` prints `√(a^2 - λ'^2)` instead of `√(a^2 - λ^2)`.
   - Counterexample & equivalence repair: `Papers.arxiv_2511_05727.sec52Eq73Paper_ne_repaired`
     and `Papers.arxiv_2511_05727.sec52Eq73Repaired_eq_eq72` (`LocalErrataRepairs.lean`).

9. **Octic potential cut endpoint and relaxation-scale values (`mainNPB.tex:669, 683`, `fig:flotoctic`, `arXiv:2511.05727v1`)**
   - Caption of Fig. 2 (`mainNPB.tex:683`) writes `a^8 = 64/35` instead of `a^8 = 128/35` for
     `V(λ) = λ^8 / 8` (along with the derived caption numbers `a ≈ 1.1`, `z₁ ≈ -0.9 i`,
     `z₂ = 0.7 - 0.6 i`), and the prose at `mainNPB.tex:669` prints numerical relaxation scales
     `≃ -3.7` and `≃ -1.4 + 4.2 i` matching `a^8 = 64/35` rather than the `a^8 = 128/35` values
     (`a ≈ 1.177`, `r₁ < -5.2`, `r₁ ≈ -5.554`, `r₂ ≈ -2.584 + 5.957 i`).
   - Counterexample & repair: `Papers.arxiv_2511_05727.isOneCutEquilibrium_octic` vs
     `Papers.arxiv_2511_05727.not_isOneCutEquilibrium_octic_typo` (`StaticsAndBurgers.lean`) and
     `Papers.arxiv_2511_05727.octicEdge_relaxation_rate_lt` (`LocalErrataRepairs.lean`).

10. **Factor of `2` inside Appendix A contour integral (`Eq. (85)`, `mainNPB.tex:749`, `arXiv:2511.05727v1`)**
    - Combining the first two lines of `Eq. (85)` gives
      `-u (1 + coth χ') / ((e^{χ'} - u)^2 (u - e^χ)(u - e^{-χ}))`, twice the integrand printed at
      `mainNPB.tex:749` (whereas `Eq. (86)` divides by `8` rather than `4` and recovers the correct
      `Γ_eq`).
    - Counterexample & repair: `Papers.arxiv_2511_05727.appendixAInnerResidueSum_eq_two_mul_typo`
      and `Papers.arxiv_2511_05727.circleIntegral_appendixAInnerResidueSum`
      (`EquilibriumContour.lean`).

11. **Sign `+ f` vs `- f` and divergence remark in Appendix B (`Eqs. (89)–(90)`, `mainNPB.tex:769–777`, `arXiv:2511.05727v1`)**
    - Under `dζ/ds = -Q(ζ) √(ζ^2 - a^2)`, the exact differential identity has `-f(ζ, ζ')`
      rather than `+f(ζ, ζ')` in `Eq. (89)`. Moreover, `mainNPB.tex:776` remarks that
      `∫_{-∞}^{min{t,t'}} ds f(ζ, ζ')` diverges, whereas along off-real quartic characteristics
      `s ↦ f(ζ(s), ζ'(s))` decays as `O(e^{2 a^2 √3 s})` and is globally `IntegrableOn`
      `(-∞, min{t, t'}]`.
    - Counterexample & repair: `Papers.arxiv_2511_05727.appendixB_quartic_sign_repair`,
      `Papers.arxiv_2511_05727.appendixB_quartic_identity`, and
      `Papers.arxiv_2511_05727.appendixB_quartic_integrableOn_Iic`
      (`CharacteristicsAndAppendixB.lean`, `LocalErrataRepairs.lean`).
