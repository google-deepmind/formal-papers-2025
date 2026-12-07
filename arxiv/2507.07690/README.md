# Trapped String States in AdS$_5$ Black Hole Geometry (`arXiv:2507.07690v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical derivations, differential-equation reductions,
existence proofs, and special-function solutions in Harpreet Singh and Malay K. Nandy,
*Trapped string states in AdS$_5$ black hole geometry: A path toward Hawking radiation*
(`arXiv:2507.07690v1`, `Singh-Nandy-10july2025.tex`).

## Source & Attribution

- **Title**: *Trapped string states in AdS$_5$ black hole geometry: A path toward Hawking radiation*
- **Author(s)**: Harpreet Singh, Malay K. Nandy
- **Copyright**: Copyright © 2025 Harpreet Singh, Malay K. Nandy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.07690 (`arXiv:2507.07690v1`); arXiv gr-qc (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

This formalization covers all mathematical statements and derivations in Sections 2–7 of
`arXiv:2507.07690v1` (compiled lines 115–759) **strictly under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized
theorems.

Four local discrepancies in `Singh-Nandy-10july2025.tex` (lines 385, 546–563, 603–632, and 711)
are resolved by formal counterexample theorems and sharp repaired formulations; see
[Formalization Notes](#formalization-notes) below. In addition, following the paper's physical
approximations in Section 5, the radial harmonic-oscillator reduction is proved explicitly with
respect to the near-trapping approximation $r^4 \sin^2\theta \mapsto r_0^4 \sin^2\theta$
(`nearTrappingOp`) and the exact $\mathcal{O}(x^3)$ second-order Taylor expansion
(`radialEffPot_taylor_isBigO`) around $r_0$, and numerical plots in Figures 1–10 are represented
by exact algebraic, asymptotic, root-bracketing, and $L^2$-normalization theorems rather than
raster graphics. Section 8 contains prose discussion with no new mathematical claims.

## Formalization Notes

All four items below address local discrepancies in `Singh-Nandy-10july2025.tex` (`arXiv:2507.07690v1`).
Each literal formulation is refuted under the paper's standing hypotheses by a standard-Lean-axioms
counterexample theorem and paired with a sharp repaired statement used in all downstream proofs.

1. **Quadratic radial potential coefficient $\alpha_3$ (`Singh-Nandy-10july2025.tex:385`, Section 5, Eq. (37), `arXiv:2507.07690v1`)**:
   - The second term of Eq. (37) writes $(11 - \mu / r_0^2 + \lambda r_0^2)^4$ in the denominator
     in place of $(1 - \mu / r_0^2 + \lambda r_0^2)^4 = f(r_0)^4$.
   - At the exterior parameters $\mu = 1$, $\lambda = 0$, $r_0 = 2 > \sqrt{\mu}$, $\kappa = 0$,
     $\varepsilon = 1$, the literal expression `Papers.arxiv_2507_07690.alpha3Literal` differs
     strictly from $\frac{1}{2} V_{\mathrm{eff}}''(2)$
     (`Papers.arxiv_2507_07690.alpha3Literal_ne_half_second_deriv`, plus
     `Papers.arxiv_2507_07690.alpha3Literal_sub_alpha3`).
   - **Sharp repair**: `Papers.arxiv_2507_07690.alpha3` uses $(1 - \mu / r_0^2 + \lambda r_0^2)^4$,
     matching $\frac{1}{2} V_{\mathrm{eff}}''(r_0)$ identically
     (`half_deriv_deriv_radialEffPot_eq_alpha3`) and yielding the $\mathcal{O}(x^3)$ Taylor
     remainder (`radialEffPot_taylor_isBigO`).

2. **Case II ($\alpha_1 < 0$) sufficiency threshold (`Singh-Nandy-10july2025.tex:546–563`, Section 6.2, Eqs. (51) and (52), `arXiv:2507.07690v1`)**:
   - Under $\varepsilon^2 r_0^4 = p \kappa (r_0^2 - \mu)$ ($p > 1$), $p\kappa = 4 q \varepsilon^2 \mu$
     ($q > 1$), and $r_0^2 = 2 q \mu + 2\sqrt{q \mu^2 (q - 1)}$, the source observes that
     $\alpha_3 > 0$ implies $3 r_0^4 - 5 \mu r_0^2 - 6 \mu^2 > 0$ (i.e., $q > (91 + 11\sqrt{97})/192$)
     and treats this condition as sufficient for $\alpha_3 > 0$ and harmonic confinement.
   - Exact substitution gives
     $\alpha_3 = \frac{\varepsilon^2 r_0^2}{p(r_0^2 - \mu)^4}(3 r_0^4 - (6p - 1)\mu r_0^2 - 6p \mu^2)$,
     so $q > (91 + 11\sqrt{97})/192$ is necessary when $p > 1$ (`caseII_upper_root_necessary`)
     but not sufficient for arbitrary $p > 1$. At $\mu = 1$, $\varepsilon = 1$, $q = 2$, $p = 10$,
     $\kappa = 4/5$, all Case II standing hypotheses hold ($\alpha_1 < 0$ and
     $3 r_0^4 - 5 \mu r_0^2 - 6 \mu^2 > 0$), yet $\alpha_3 < 0$
     (`Papers.arxiv_2507_07690.caseII_sufficiency_counterexample`).
   - **Sharp repair**: Positivity $\alpha_3 > 0$ holds if and only if
     $q > (91 + 11\sqrt{97})/192$ and $p < r_0^2(3 r_0^2 + \mu)/(6\mu(r_0^2 + \mu))$
     (`Papers.arxiv_2507_07690.caseII_alpha3_pos_iff`). Because this upper bound strictly exceeds
     $1$ iff $q > (91 + 11\sqrt{97})/192$ (`one_lt_caseII_pUpper_iff`), a valid $p > 1$ exists for
     every such $q$ (`caseII_stretched_horizon_exists`, `caseII_trapped_string_full_existence`).

3. **Case III ($\alpha_1 > 0$) necessity vs. sufficiency (`Singh-Nandy-10july2025.tex:603–632`, Section 6.3, Eqs. (58), (59), and (60), `arXiv:2507.07690v1`)**:
   - Under $\varepsilon^2 r_0^4 = \rho \kappa (r_0^2 - \mu)$ ($0 < \rho < 1$),
     $\rho\kappa = 4\sigma \varepsilon^2 \mu$ ($\sigma > 1$), and
     $r_0^2 = 2\sigma\mu + 2\sqrt{\sigma\mu^2(\sigma - 1)}$, the source refers to
     $3 r_0^4 - 5\mu r_0^2 - 6\mu^2 > 0$ ($\sigma > (91 + 11\sqrt{97})/192$) as a necessary
     condition for $\omega^2 = \alpha_3 > 0$.
   - Because $0 < \rho < 1$, exact substitution shows
     $\alpha_3 > \frac{\varepsilon^2 r_0^2}{\rho(r_0^2 - \mu)^4}(3 r_0^4 - 5\mu r_0^2 - 6\mu^2)$,
     so $\sigma > (91 + 11\sqrt{97})/192$ is sufficient (`caseIII_sufficient`) rather than necessary.
     At $\mu = 1$, $\varepsilon = 1$, $\rho = 4/5$, $\sigma = 101/100 < (91 + 11\sqrt{97})/192$,
     $\kappa = 101/20$, one has $3 r_0^4 - 5\mu r_0^2 - 6\mu^2 < 0$ while $\alpha_1 > 0$,
     $\alpha_3 > 0$, and $\alpha_2^2 > 4\alpha_1\alpha_3$ all hold
     (`Papers.arxiv_2507_07690.caseIII_necessity_counterexample`).
   - **Sharp repair**: The exact characterization of $\alpha_3 > 0$ in Case III is
     $3 r_0^4 - (6\rho - 1)\mu r_0^2 - 6\rho\mu^2 > 0$
     (`Papers.arxiv_2507_07690.caseIII_alpha3_pos_iff`), and sufficiency (`caseIII_sufficient`)
     preserves the Case III existence construction (`caseIII_stretched_horizon_exists`,
     `caseIII_trapped_string_full_existence`).

4. **Partial-fraction coefficient $B$ in the angular ODE (`Singh-Nandy-10july2025.tex:711`, Section 7, Eqs. (67) and (68), `arXiv:2507.07690v1`)**:
   - In converting Eq. (67) to Eq. (68), the source writes $4B = k_1 - k_2 - k_3$ instead
     of $4B = k_1 + k_2 - k_3$.
   - Using `angBLiteral` shifts the potential term by $-k_2 / (2(\eta - 1))$ whenever $k_2 \neq 0$,
     and $\Theta(\eta) = 1 - \eta$ with $(k_1, k_2, k_3) = (0, 2, 4)$ solves Eq. (67) and the
     repaired Eq. (68) while failing Eq. (68) with `angBLiteral`
     (`Papers.arxiv_2507_07690.partialFraction_literal_discrepancy`,
     `Papers.arxiv_2507_07690.partialFraction_literal_ode_counterexample`).
   - **Sharp repair**: `Papers.arxiv_2507_07690.angB` sets $B = (k_1 + k_2 - k_3)/4$, making
     Eq. (67) and Eq. (68) equivalent on $S \setminus \{0, 1\}$
     (`isEtaODESolOn_iff_isPartialFractionAngularODESolOn`) and preserving the confluent Heun
     reduction (`isPartialFractionAngularODESolOn_angThetaSol`,
     `isAngularComplexODESolOn_angThetaSol_params`).

## Module Structure

- **`Papers/arxiv_2507_07690/Geometry.lean`** (Section 2):
  - `ads5MetricFn`, `ads5MetricMatrix`, `ads5ExteriorDomain`, smooth Lorentzian bundle metric
    `ads5LorentzianMetric` of signature $(4, 1)$ (`isLorentzianMetric_ads5LorentzianMetric`) and
    future time orientation `ads5TimeOrientation`, instantiated on `ads5SchwarzschildDomain`.
  - Conformal-gauge `worldsheetGaugeMatrix` with Weyl invariance, `polyakovAction`, closed string
    embedding `stringEmbedding`, reduction of `polyakovAction` to `2 * π * TauCeti.lagrangianAction`
    for `stringLagrangian` (`polyakovAction_stringEmbedding`), and Virasoro constraints
    `virasoroDiag_stringEmbedding` and `virasoroCross_stringEmbedding` ($= 0$).
- **`Papers/arxiv_2507_07690/Hamiltonian.lean`** (Section 3):
  - Canonical momenta via `TauCeti.linearLegendreMap`, inverse Legendre velocity map `stringVelMap`,
    `stringHamiltonian` matched to `TauCeti.legendreHamiltonian`
    (`legendreHamiltonian_stringLagrangian_eq`), full phase-space Fréchet derivative, and all eight
    Hamilton equations (`hamiltonEquations_of_hasDerivAt`).
  - Cyclic conservation of $p_t, p_\phi$ and energy conservation
    (`cyclic_momenta_and_energy_const_of_hamiltonianTrajectory`), Euler–Lagrange correspondence via
    `TauCeti.eulerLagrange_of_hasDerivAt_hamiltonianVectorField`, and equivalence between the
    diagonal Virasoro constraint and $\mathcal{H} = 0$
    (`virasoroDiag_stringEmbedding_eq_zero_iff_stringHamiltonian`).
- **`Papers/arxiv_2507_07690/QuantumDynamics.lean`** (Sections 4 and 5):
  - Canonical quantization bridge (`waveEqSymbol_eq_neg_stringHamiltonian`, `waveEqOp_planeWave`),
    separation of $t$ and $\phi$ (`tSepOp`, `timeODE`, `phiSepOp`, `phiODE`), and uniqueness/completeness
    of the general sinusoidal solutions `timeSol` (`eq_timeSol_of_timeODE`) and `phiSol`
    (`eq_phiSol_of_phiODE`).
  - Near-$r_0$ separation (`nearTrappingOp`, `radialODE`, `angularODE`), exact Taylor coefficients
    `alpha1`, `alpha2`, repaired `alpha3` with $\mathcal{O}(x^3)$ remainder
    (`radialEffPot_taylor_isBigO`), literal Eq. (37) discrepancy counterexample
    (`alpha3Literal_ne_half_second_deriv`), reduction Eq. (34) $\leftrightarrow$ Eq. (38) $\leftrightarrow$ Eq. (39), and
    normalized Hermite eigenmodes `radialEigenfn` bridged to `TauCeti.hermiteFunction` and
    `Polynomial.physHermite` (`radialEigenfn_eq_physHermite`, `radialEigenfn_solves_sho`,
    `radialEigenfn_orthonormal`).
- **`Papers/arxiv_2507_07690/StretchedHorizon.lean`** (Section 6):
  - Energy positivity criteria (`shoEnergy_pos_iff`, `shoEnergy_physical_pos_of_alpha1_nonpos`)
    and exact radical threshold equivalence (`radicalThreshold_iff` for
    `thresholdRatio = (91 + 11 √97) / 192`).
  - Case I ($\alpha_1 = 0$, Section 6.1): exteriority of both roots (Eq. (43)), upper-branch positivity iff
    $s > \text{thresholdRatio}$, lower-branch negativity (`caseI_lower_root_neg`), and existence
    of stretched-horizon eigenmodes (`caseI_stretched_horizon_exists`).
  - Case II ($\alpha_1 < 0$, Section 6.2): necessity (`caseII_necessary`), sufficiency counterexample
    (`caseII_sufficiency_counterexample`), sharp equivalence (`caseII_alpha3_pos_iff`), and
    existence (`caseII_stretched_horizon_exists`).
  - Case III ($\alpha_1 > 0, \alpha_2^2 > 4\alpha_1\alpha_3$, Section 6.3): sufficiency (`caseIII_sufficient`),
    necessity counterexample (`caseIII_necessity_counterexample`), exact reduction of Eq. (62)
    to `caseIIIF` (Eq. (63)), complete sign analysis on $\rho \in (0, 2/3]$ and $\rho \in (2/3, 1)$
    including numerical verification for $\rho \in \{0.4, 0.5, 0.6, 0.7, 0.8, 0.9\}$, and existence
    (`caseIII_stretched_horizon_exists`).
- **`Papers/arxiv_2507_07690/AngularSector.lean`** (Section 7):
  - Normalization of Eq. (33) to Eq. (65), chain-rule equivalence under
    $\eta = \sin^2\theta$ (`isAngularODESolOn_comp_sin_sq_iff`), partial-fraction form Eq. (68)
    with repaired `angB` and literal-coefficient counterexample
    (`partialFraction_literal_ode_counterexample`), power gauge to Heun normal form Eq. (69),
    Frobenius solutions (`angBranch1`, `angBranch2`, `angYSol`, `angThetaSol`) backed by
    `PaperLib.Analysis.SpecialFunctions.ConfluentHeun`, linear independence on $(0, 1)$ and
    $(0, \pi/2)$, and the $\alpha=1,\beta=1,\gamma=3/16,\delta=1$ witness.
- **`Papers/arxiv_2507_07690/Main.lean`** & **`Papers/arxiv_2507_07690.lean`**:
  - Cross-module bridge `angularODE_eq_zero_iff_isAngularComplexODESolOn`, full 4D separated
    wavefunction `trappedWavefunction`, unconditional quantized mode existence in Cases I–III
    (`caseI_trapped_string_full_existence`, `caseII_trapped_string_full_existence`,
    `caseIII_trapped_string_full_existence`), combined density properties for Figures 5–10, and
    umbrella exports.

Also contributed to the shared library:
- `PaperLib.Analysis.SpecialFunctions.ConfluentHeun`: convergent Frobenius power series
  `SpecialFunctions.confluentHeunC`, confluent Heun ODE solutions, and complex power-gauge
  equivalences (`isHeunNormalFormSolOn_cpow_gauge_iff`, `confluentHeunC_normalForm_one_sub_sol`).
