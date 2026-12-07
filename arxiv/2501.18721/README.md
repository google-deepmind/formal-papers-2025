# Formalization of `arXiv:2501.18721v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of:

Ekaterina A. Ladykova and Olga S. Rozanova, *"On non-uniqueness in the option valuation problem"*,
`arXiv:2501.18721v1` (2025).

## Source & Attribution

- **Title**: *On non-uniqueness in the option valuation problem*
- **Author(s)**: Ekaterina A. Ladykova, Olga S. Rozanova
- **Copyright**: Copyright © 2025 Ekaterina A. Ladykova, Olga S. Rozanova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.18721 (`arXiv:2501.18721`, exact version `arXiv:2501.18721v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers Sections 1–7 of `arXiv:2501.18721v1` (`main.tex`)
under standard Lean axioms, with zero `sorry` placeholders and no additional external axioms or
unproved hypothesis binders:

- **Section 1**: Terminal CEV option pricing PDE (`cevTerminalOp`, `IsCEVTerminalSol`), European call
  payoff (`callPayoff`), traditional boundary conditions (4) (`HasOptionBoundaryLimits`,
  `HasOptionBoundaryLimitsIoi`), zero-rate time-reversal reduction to the forward CEV Cauchy problem
  (`isCEVTerminalSol_zero_iff_isCEVCauchySol_timeReverse`), projective Kelvin inversion
  (`kelvinInvert`), Bessel $B$-equation reduction (`solvesCEVPDEOn_iff_solvesBesselBEqOn`), and the
  second-moment finite-variance threshold $\alpha > 3/2$
  (`integrableOn_sq_mul_cevFundSol_iff_three_halves_lt`).
- **Section 2**: Reduction to Feller's divergence equation (`fellerCoord`, `fellerDivOp`,
  `isCEVCauchySol_comp_fellerCoord_iff`), Kepinski--Feller fundamental solution (8)
  (`fellerFundSol`) with PDE verification and asymptotics, half-line spatial mass integrals and
  absorbing-boundary probability measure (`fellerFullMeasure`), boundary flux limits (`fellerFlux`),
  transformed CEV kernel `cevFundSol`, exact zeroth and first moments via $2 - \alpha$ duality,
  and CEV fundamental-solution convolution (9) (`cevConvolutionSol`,
  `cevConvolutionCauchy_isCEVCauchySol`).
- **Section 3**: Stationary Feller/CEV solutions (`fellerStationarySol`, `cevStationarySol`), absence
  of non-constant bounded stationary solutions (`eq_zero_of_bddAbove_fellerStationarySol`), separable
  Bessel solutions (10) (`fellerSeparableSol`, `cevSeparableSol`) with subcritical
  sign-changing oscillation for arbitrary $(C_1, C_2) \ne (0, 0)$
  (`frequently_cevSeparableSol_gt_and_lt_atTop_of_lt_one`) and unconditional supercritical linear
  and affine asymptotics (`tendsto_cevSeparableSol_div_self_atTop`,
  `tendsto_cevSeparableSol_sub_affine_atTop_of_three_halves_lt`), and Feller's singular zero-data
  solution (11) (`fellerSingularSol`).
- **Section 4**: Itô generator bridges (`itoGenerator_cev_eq_cevOp`,
  `itoGenerator_fellerFP_eq_diffusionGenerator`), $C^2$ Itô reduction of the CEV diffusion
  $\mathrm{d}F_t = \sigma F_t^\alpha\,\mathrm{d}W_t$ to Feller's process (stopped up to an
  `ℱ`-stopping time $\tau$ with positive lifetime via `isItoProcess_fellerCoord_cev` for
  $\alpha < 1$, and global via `isItoProcess_fellerCoord_cev_of_one_lt` for $\alpha > 1$), Feller
  left-boundary classification at $y = 0$ and $x = 0$ across $\alpha < 1/2$, $1/2 \le \alpha < 1$,
  and $\alpha > 1$, Kelvin duality at $x = +\infty$, and complete Fichera boundary rules
  (`ficheraBoundaryRule`).
- **Sections 5.1–5.4 & Section 6**: Kamynin--Khimchenko weight integral (15)
  (`cevTacklindG`), CEV Täcklind uniqueness for $\alpha < 1$ on $[1, \infty)$
  (`HasCEVTacklindGrowthAtTopOn`) and general weight uniqueness (`cev_eq_of_kamynin_weight`), Kelvin
  Täcklind uniqueness for $\alpha > 1$ on $(0, 1]$ (Section 5.2, `HasCEVTacklindGrowthAtZeroOn`),
  Ekström--Tysk $o(x^\lambda)$ growth (`tendsto_cevConvolutionSol_div_rpow_atTop_of_one_lt`) and
  sublinear uniqueness (`cev_eq_of_sublinear_of_one_le`) for $\alpha \ge 1$, the closed-form identity-data
  solution `cevIdSol`, the $\alpha = 2$ Cox--Hobson solution `cevCoxHobsonSol` ($U_b$), singular
  solution (16) (`cevSingularSol`), bounded zero-data counterexamples refuting the Section 5.4
  growth condition (`cevSubcriticalNullSol`, `cevThreeQuarterNullSol`), repaired Section 5.4
  uniqueness (`cev_eq_of_tendsto_zero_of_linearGrowth_of_le_one`), and the Black--Scholes
  $\alpha = 1$ log-drift heat reduction, Täcklind uniqueness, and call formula (`bsCallFormula`).
- **Section 7**: One-parameter call-option bubble continuum `cevCallFamily`, non-uniqueness
  synthesis (`cev_call_nonuniqueness_of_one_lt`) for all $\alpha > 1$, put-call parity selection
  (`cevCallFamily_one_eq_putCallParity`, `cev_call_eq_of_putCallParity_of_one_le`), and selection
  by (9) (`cev_eq_cevConvolutionClosedCall_of_sublinear_diff`).

Source discrepancies where literal formulas or claims in `arXiv:2501.18721v1` fail under the
paper's standing assumptions are documented with Lean counterexamples and repaired theorems in
[Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers.arxiv_2501_18721`)

- [`Basic.lean`](Papers/arxiv_2501_18721/Basic.lean): payoffs, option boundary limits, CEV/heat PDE predicates, time reversal.
- [`KelvinAndBessel.lean`](Papers/arxiv_2501_18721/KelvinAndBessel.lean): Kelvin inversion `kelvinInvert` and Bessel $B$-equation reduction.
- [`FellerReduction.lean`](Papers/arxiv_2501_18721/FellerReduction.lean): Feller coordinates, parameters, divergence operator, and CEV equivalence.
- [`FundamentalSolution.lean`](Papers/arxiv_2501_18721/FundamentalSolution.lean): Kepinski--Feller fundamental solution (8), PDE verification, and asymptotics.
- [`FellerMassAndFlux.lean`](Papers/arxiv_2501_18721/FellerMassAndFlux.lean): spatial mass conservation, `fellerFullMeasure`, and boundary flux limits.
- [`CEVConvolution.lean`](Papers/arxiv_2501_18721/CEVConvolution.lean): transformed kernel `cevFundSol`, asymptotics, moments, and (9).
- [`CEVConvolutionPDE.lean`](Papers/arxiv_2501_18721/CEVConvolutionPDE.lean): classical CEV PDE verification for `cevConvolutionSol`.
- [`CEVConvolutionCauchy.lean`](Papers/arxiv_2501_18721/CEVConvolutionCauchy.lean): joint $t = 0^+$ continuity, `cevConvolutionClosedCall`, and Ekström--Tysk Theorem 4.1.
- [`StationaryAndSeparable.lean`](Papers/arxiv_2501_18721/StationaryAndSeparable.lean): stationary solutions and separable Bessel solutions (10).
- [`SeparableAsymptotics.lean`](Papers/arxiv_2501_18721/SeparableAsymptotics.lean): large-$x$ oscillation ($\alpha < 1$) and linear growth ($\alpha > 1$) of (10).
- [`FellerSingularSolutions.lean`](Papers/arxiv_2501_18721/FellerSingularSolutions.lean): Feller's singular solution (11) and $t \to 0^+$ mass dichotomy.
- [`StochasticBoundary.lean`](Papers/arxiv_2501_18721/StochasticBoundary.lean): Itô reduction (13) → (12), Feller boundary classification, and Fichera rules.
- [`BlackScholesTacklind.lean`](Papers/arxiv_2501_18721/BlackScholesTacklind.lean): 1D parabolic comparison, Täcklind iteration, and $\alpha = 1$ Black--Scholes theory.
- [`TacklindUniqueness.lean`](Papers/arxiv_2501_18721/TacklindUniqueness.lean): (15) ($\alpha < 1$ at $+\infty$) and Section 5.2 ($\alpha > 1$ at $0^+$) uniqueness classes.
- [`SublinearUniqueness.lean`](Papers/arxiv_2501_18721/SublinearUniqueness.lean): Ekström--Tysk sublinear uniqueness ($\alpha \ge 1$), put-call parity, and `cevIdSol`.
- [`SubcriticalUniqueness.lean`](Papers/arxiv_2501_18721/SubcriticalUniqueness.lean): Section 5.4 growth-condition counterexamples and repaired $\alpha \le 1$ uniqueness.
- [`CoxHobsonAndSingular.lean`](Papers/arxiv_2501_18721/CoxHobsonAndSingular.lean): explicit $\alpha = 2$ solution $U_b$ and (16) ($U_\nu$) across regimes.
- [`NonUniqueness.lean`](Papers/arxiv_2501_18721/NonUniqueness.lean): $\alpha > 3/2$ variance threshold and Section 7 call-option non-uniqueness synthesis.

### Reusable Mathematical Foundations Added in `PaperLib`

- `PaperLib.Analysis.ParabolicCauchyRegularity.TychonoffUniqueness.TacklindUniqueness`:
  `ParabolicPDE.IsTacklindFunction`, `ParabolicPDE.HasTacklindGrowthOn`,
  `ParabolicPDE.eq_of_hasTacklindGrowthOn`, and `ParabolicPDE.eq_of_hasTacklindGrowthOnReal`.
- `PaperLib.Probability.Diffusion.BoundaryClassification`:
  Feller left-boundary integrability tests (`IsScaleIntegrableAtLeft`, `IsSpeedIntegrableAtLeft`,
  `IsSigmaFiniteAtLeft`, `IsNuFiniteAtLeft`), exhaustive four-way classification
  (`IsFellerRegularLeft`, `IsFellerExitLeft`, `IsFellerEntranceLeft`, `IsFellerNaturalLeft`,
  `IsFellerAccessibleLeft`), and exact CIR/Bessel boundary classification theorems.

## Formalization Notes

This note records claims and printed formulas in `main.tex`
(`arXiv:2501.18721v1`, Ekaterina A. Ladykova and Olga S. Rozanova, *On non-uniqueness in the option
valuation problem*) that are mathematically false under the paper's standing assumptions, together
with Lean 4 counterexamples and sharp repaired formulations in `namespace Papers.arxiv_2501_18721`.

1. **Section 1, lines 168–173 (`arXiv:2501.18721v1`): Bessel $B$-equation coordinate reduction.**
   - *Printed claim*: Substituting $x = (y / (1 - \beta))^{1 - \beta}$ with
     $\alpha = \beta / (1 - \beta)$ reduces $U_t = \frac{1}{2}\sigma^2 x^{2\alpha} U_{xx}$ to
     $U_t = U_{yy} + (\beta / y) U_y$.
   - *Counterexample*: Under the standing assumptions $\sigma > 0$ and $\alpha > 0$, taking
     $\beta = 1/2$ ($\alpha = 1$) and the smooth global CEV solution $U(t, x) = x^2 e^{\sigma^2 t}$
     yields $W(t, y) = 2 y e^{\sigma^2 t}$, which fails the $B$-equation
     (`not_solvesBesselBEqOn_printed_transform` in [`KelvinAndBessel.lean`](Papers/arxiv_2501_18721/KelvinAndBessel.lean)).
   - *Repair*: With $\alpha = -\beta / (1 - \beta)$ and the scaled transformation
     $x = (\sigma y / (\sqrt{2}\,|1 - \beta|))^{1 - \beta}$ (`besselBCoord`),
     `solvesCEVPDEOn_iff_solvesBesselBEqOn` establishes the exact equivalence for all $\sigma > 0$
     and $\beta \ne 1$.

2. **Section 2, lines 187 and 199–204 (`arXiv:2501.18721v1`): Forward vs. backward drift for (8).**
   - *Printed claim*: System (7) specifies $a = 2, b = 0, c = (3 - 2\alpha)/(1 - \alpha)$
     (the backward drift `fellerBackwardC`), and (8) is stated as its fundamental solution.
   - *Counterexample*: For every $\alpha \ne 1$ and $\xi > 0$, $(t, y) \mapsto \mathcal{E}_\alpha(t, y; \xi)$
     does not satisfy Feller's equation with $c_{\mathrm{back}} = (3 - 2\alpha)/(1 - \alpha)$
     (`not_solvesFellerEqOn_fellerFundSol_backward` in [`FundamentalSolution.lean`](Papers/arxiv_2501_18721/FundamentalSolution.lean)).
   - *Repair*: `fellerFundSol_solvesFellerEqOn` proves that $(t, y) \mapsto \mathcal{E}_\alpha(t, y; \xi)$
     solves the forward Fokker--Planck equation with $c_{\mathrm{fwd}} = (1 - 2\alpha)/(1 - \alpha)$,
     while the transposed kernel $(t, \xi) \mapsto \mathcal{E}_\alpha(t, y; \xi)$ solves the
     backward equation with $c_{\mathrm{back}}$ (`fellerFundSol_swap_solvesFellerEqOn`). Correspondingly,
     the forward boundary flux at $y = 0^+$ for $\alpha < 1$ with drift $c_{\mathrm{fwd}}$ is strictly
     positive (`tendsto_fellerFlux_forward_nhdsGT_zero_of_lt_one` in
     [`FellerMassAndFlux.lean`](Papers/arxiv_2501_18721/FellerMassAndFlux.lean)).

3. **Section 2, lines 222–224 (`arXiv:2501.18721v1`): Cosine oscillation in the large-$y$ asymptotic of (8).**
   - *Printed claim*: For $y \to \infty$, $\mathcal{E}_\alpha(t, y; \xi) \sim
     c_1 e^{-c_2 y} y^{(2\nu - 1)/4} \cos(c_3 \sqrt{y} - (|\nu| + 1/2)\pi/2)$ (arising from the
     oscillatory Bessel function $J_{|\nu|}$ rather than the modified Bessel function $I_{|\nu|}$).
   - *Disproof*: On $(0, \infty)^3$, `fellerFundSol` is strictly positive without sign changes
     (`fellerFundSol_pos`) and satisfies the non-oscillatory monotone exponential bound
     `fellerFundSol_le_exp` and decay `tendsto_fellerFundSol_atTop_y`
     ([`FundamentalSolution.lean`](Papers/arxiv_2501_18721/FundamentalSolution.lean)).

4. **Section 2, line 233 (`arXiv:2501.18721v1`): Absorbing-boundary Dirac atom written at $\xi$ instead of $0$.**
   - *Printed claim*: For $0 < \alpha < 1$, the mass-preserving fundamental measure in $y$ is written
     $\mathcal{E}(t, y; \xi) = \mathcal{E}_\alpha(t, y; \xi) + (1 - \Gamma(-\nu, \xi/(2t)))\,\delta(\xi)$.
   - *Disproof*: For $\xi > 0$, `Measure.dirac ξ` assigns zero measure to the absorbing boundary $\{0\}$
     (`dirac_singleton_zero_of_pos`), whereas the $(0, \infty)$ integral of $\mathcal{E}_\alpha(t, \cdot; \xi)$
     is strictly less than $1$ (`integral_fellerFundSol_Ioi_lt_one_of_lt_one`).
   - *Repair*: Placing the singular atom at $y = 0$ (`Measure.dirac 0`) defines a genuine probability
     measure `fellerFullMeasure` on $\mathbb{R}$ (`fellerFullMeasure_univ_eq_one` in
     [`FellerMassAndFlux.lean`](Papers/arxiv_2501_18721/FellerMassAndFlux.lean)).

5. **Section 2, line 252 (`arXiv:2501.18721v1`): Subcritical $\eta \to 0^+$ asymptotic of $\bar{\mathcal{E}}_\alpha$.**
   - *Printed claim*: Lines 242–245 substitute $y(x)$ and $y(\eta)$ directly into (8) without
     transposing $(y, \xi)$ or multiplying by the Jacobian $|dy/d\eta|$, yielding
     $\bar{\mathcal{E}}_\alpha(t, x; \eta) = O(\eta)$ as $\eta \to 0$ for $0 < \alpha < 1$.
   - *Counterexample*: For the true CEV transition density
     $\bar{\mathcal{E}}_\alpha(t, x; \eta) = \mathcal{E}_\alpha(t, y(\eta); y(x))\,|dy/d\eta|$
     and all $\sigma > 0$, $0 < \alpha < 1$, $t > 0$, and $x > 0$,
     `not_isBigO_cevFundSol_eta_nhdsGT_zero` proves $\bar{\mathcal{E}}_\alpha(t, x; \eta)$ is not
     $O(\eta)$ as $\eta \to 0^+$ (and at $\alpha = 1/2$ it converges to a strictly positive limit
     `tendsto_cevFundSol_nhdsGT_zero_eta_half`, [`CEVConvolution.lean`](Papers/arxiv_2501_18721/CEVConvolution.lean)).
   - *Repair*: `tendsto_cevFundSol_div_rpow_nhdsGT_zero_eta_of_lt_one` proves the exact scaling
     $\bar{\mathcal{E}}_\alpha(t, x; \eta) \asymp \eta^{1 - 2\alpha}$ as $\eta \to 0^+$.

6. **Section 2, lines 255–260 and Section 5.3, lines 384–386 (`arXiv:2501.18721v1`): Supercritical $\alpha > 1$ asymptotics, sign, integrability, and boundedness.**
   - *Printed claims*:
     (a) For $\alpha > 1$, $\bar{\mathcal{E}}_\alpha(t, x; \eta) = O(1/x)$ as $x \to \infty$ with sign
         changes and conditional convergence;
     (b) $\bar{\mathcal{E}}_\alpha(t, x; \eta) = O(1)$ as $\eta \to \infty$, preventing (9)
         from integrating payoffs $\Phi$ unless $\Phi(x) = o(x)$ (repeated on line 384 as non-absolute
         convergence of (9) for linearly growing data).
   - *Disproofs*:
     - $\bar{\mathcal{E}}_\alpha > 0$ strictly everywhere on $(0, \infty)^3$ (`cevFundSol_pos`), and
       as $x \to +\infty$ it converges to a strictly positive constant (`tendsto_cevFundSol_atTop_x_of_one_lt`),
       refuting $O(1/x)$ (`not_isBigO_cevFundSol_inv_atTop_of_one_lt`).
     - As $\eta \to +\infty$, $\bar{\mathcal{E}}_\alpha(t, x; \eta) = \Theta(\eta^{-2\alpha})$ with
       $2\alpha > 2$ (`tendsto_cevFundSol_mul_rpow_atTop_eta_of_one_lt`), so $\eta \mapsto \Phi(\eta)
       \bar{\mathcal{E}}_\alpha(t, x; \eta)$ is Lebesgue integrable on $(0, \infty)$ for all linearly
       growing measurable data $\Phi$, including $\Phi(\eta) = \eta$ and European call payoffs
       (`integrableOn_mul_cevFundSol_eta`, `integrableOn_mul_cevFundSol_of_linearGrowth` in
       [`CEVConvolution.lean`](Papers/arxiv_2501_18721/CEVConvolution.lean)). Furthermore, for fixed $t > 0$, `cevConvolutionSol`
       and `cevConvolutionClosedCall` are uniformly bounded in $x > 0$ for all $\alpha > 1$
       (`cevConvolutionSol_bdd_of_one_lt`, `cevConvolutionClosedCall_bdd_of_pos_time`), not only for
       $\alpha > 3/2$ as phrased on line 386.

7. **Section 3, eq. (10), line 281 (`arXiv:2501.18721v1`): Drift coefficient vs. separation constant in Bessel argument.**
   - *Printed claim*: $u_2(y) = C_1 y^{-\nu/2} J_{-\nu}(\sqrt{2cy}) + C_2 y^{-\nu/2} Y_{-\nu}(\sqrt{2cy})$,
     evaluating $J_{-\nu}, Y_{-\nu}$ at $\sqrt{2cy}$ instead of $\sqrt{2ky}$.
   - *Counterexample*: For $\alpha = 2$ ($c_{\mathrm{back}}(2) = 1$, $\nu = 1/2$) and $K = 1, k = 2,
     C_1 = 1, C_2 = 0$, the printed formula fails Feller's PDE on $(0, 1)$
     (`not_solvesFellerEqOn_printed_separable` in [`StationaryAndSeparable.lean`](Papers/arxiv_2501_18721/StationaryAndSeparable.lean)).
   - *Repair*: Replacing $\sqrt{2cy}$ with $\sqrt{2ky}$ solves Feller's divergence equation
     (`fellerSeparableSol_solvesFellerEqOn`) and pulls back to a CEV solution (`cevSeparableSol_solvesCEVPDEOn`)
     for all $\alpha \ne 1$ and $k > 0$.

8. **Section 3, lines 291–292 (`arXiv:2501.18721v1`): Regime $c < a$ ($\alpha < 1$) for $t \to 0^+$ mass divergence of (11).**
   - *Printed claim*: For $u(t, y) = t^{c/a - 2} \exp(-y / (a t)) = t^{-\nu - 1} \exp(-y / (2 t))$,
     if $c < a$ ($\alpha < 1$), then $\int_0^y u(t, z)\,dz$ diverges as $t \to 0$.
   - *Disproof & repair*: Here (11) solves Feller's equation with $a = 2$ and backward drift
     $c_{\mathrm{back}}(\alpha) = (3 - 2\alpha)/(1 - \alpha)$, for which $c_{\mathrm{back}}(\alpha) < 2$
     iff $\alpha > 1$ (whereas $c_{\mathrm{fwd}}(\alpha) < 2$ iff $\alpha < 1$). For all $\alpha < 1$
     and $y > 0$, $\int_0^y u(t, z)\,dz \to 0$ as $t \to 0^+$
     (`tendsto_integral_fellerSingularSol_nhdsGT_zero_of_lt_one`), while divergence to $+\infty$ holds
     for $\alpha > 1$ (`tendsto_integral_fellerSingularSol_nhdsGT_zero_of_one_lt` in
     [`FellerSingularSolutions.lean`](Papers/arxiv_2501_18721/FellerSingularSolutions.lean)).

9. **Section 5.3, eq. (16), line 415 (`arXiv:2501.18721v1`): Placement of $\nu^2$ in the exponent.**
   - *Printed claim*: $U_\nu(t, x) = t^{-\nu - 1} \exp(-2 x^{-1/\nu} / (\sigma^2 \nu^2 t))$.
   - *Counterexample*: At $\sigma = 1, \alpha = 2$ ($\nu = 1/2$), `printedCEVSingularSol 1 2` does not
     solve the CEV PDE on $(0, \infty) \times (0, \infty)$
     (`not_solvesCEVPDEOn_printedCEVSingularSol` in [`CoxHobsonAndSingular.lean`](Papers/arxiv_2501_18721/CoxHobsonAndSingular.lean)).
   - *Repair*: Moving $\nu^2$ to the numerator, $U_\nu(t, x) = t^{-\nu - 1}
     \exp(-2\nu^2 x^{-1/\nu} / (\sigma^2 t))$ (`cevSingularSol`), solves the forward CEV PDE for all
     $\sigma > 0$ and $\alpha \ne 1$ (`cevSingularSol_solvesCEVPDEOn`).

10. **Sections 5.3–5.4, lines 417–419 and 433–434 (`arXiv:2501.18721v1`): Behavior of (16) for $\alpha < 1$.**
    - *Printed claims*: For every $\nu \ne 0$ ($\alpha \ne 1$), $U_\nu(t, x) \to 0$ as $t \to 0$ for
      $x \ge 0$, $\sup_{x} U_\nu(t, x) \to \infty$ as $t \to 0$, and for $\alpha < 1$ the solution
      (16) has a non-integrable singularity at $x = 0$.
    - *Disproofs* (all in [`CoxHobsonAndSingular.lean`](Papers/arxiv_2501_18721/CoxHobsonAndSingular.lean)):
      - For every $\alpha < 1$ and $t > 0$, $\lim_{x \to 0^+} U_\nu(t, x) = t^{-\nu - 1} > 0$, not $0$
        (`tendsto_cevSingularSol_nhdsGT_zero_space_of_lt_one`, and at $\alpha = 1/2$ the $x = 0^+$
        value is $1$, which does not tend to $0$ as $t \to 0^+$).
      - For $1/2 \le \alpha < 1$ ($-\nu - 1 \ge 0$), $0 < U_\nu(t, x) \le T^{-\nu - 1}$ uniformly on
        $(0, T] \times (0, \infty)$, so $\sup_{x > 0} U_\nu(t, x)$ does not blow up as $t \to 0^+$
        (`cevSingularSol_uniform_bdd_of_half_le_lt_one`).
      - For every $\alpha < 1$ and $t > 0$, $x \mapsto U_\nu(t, x)$ is continuous on $\mathbb{R}$ and
        integrable on $[0, 1]$, with no non-integrable singularity at $x = 0$
        (`intervalIntegrable_cevSingularSol_of_lt_one`).

11. **Section 5.4, lines 424–433 (`arXiv:2501.18721v1`): Uniqueness class for $\alpha < 1$ near $x = 0$.**
    - *Printed claim*: For $\alpha < 1$ ($x \to 0$), uniqueness of the Cauchy problem is ensured by
      $|U(t, x)| \le f(x)$ ($t \ge 0$) with $\lim_{x \to 0} x f(1/x) = 0$ (allowing $x^{\varepsilon - 1}$
      singularities without prescribing boundary values at $x = 0$ for $1/2 \le \alpha < 1$).
    - *Counterexample*: For $\alpha = 3/4 \in [1/2, 1)$ and $f(x) = \mathbf{1}_{x \le 1} x^{-1/2} +
      \mathbf{1}_{x > 1}$, `cevThreeQuarterNullSol σ` is a strictly positive classical CEV Cauchy
      solution with zero initial data satisfying $|U(t, x)| \le 1$, $|U(t, x)| \le f(x)$,
      $\lim_{x \to 0^+} x f(1/x) = 0$, $\lim_{x \to 0^+} x f(x) = 0$, and $U(t, x) \to 0$ as
      $x \to \infty$ (`refutes_superlin_of_three_quarter` in
      [`SubcriticalUniqueness.lean`](Papers/arxiv_2501_18721/SubcriticalUniqueness.lean)).
    - *Repair*: Prescribing $f(x) \to 0$ as $x \to 0^+$ together with linear or Täcklind growth at
      $+\infty$ restores uniqueness for all $\alpha \le 1$
      (`cev_eq_of_tendsto_zero_of_linearGrowth_of_le_one`,
      `cev_eq_of_tendsto_zero_of_tacklind_of_lt_one` in
      [`SubcriticalUniqueness.lean`](Papers/arxiv_2501_18721/SubcriticalUniqueness.lean)).

12. **Section 4, lines 309–319 and Section 6, lines 441–450 (`arXiv:2501.18721v1`): Domain clarifications.**
    - *Subcritical Itô reduction*: Because $x = 0$ is attainable in finite time for $\alpha < 1$,
      `isItoProcess_fellerCoord_cev` in [`StochasticBoundary.lean`](Papers/arxiv_2501_18721/StochasticBoundary.lean) applies the
      open-set $C^2$ Itô formula up to any `ℱ`-stopping time $\tau$ on which $F > 0$ on
      $\llbracket 0, \tau \rrbracket$ almost surely (non-vacuously witnessed on Wiener space by
      `exists_stopped_cev_fellerCoord_witness`), while `isItoProcess_fellerCoord_cev_of_one_lt`
      provides the unstopped global reduction for $\alpha > 1$ (where $x = 0$ is unattainable).
    - *Black--Scholes call strike*: In [`BlackScholesTacklind.lean`](Papers/arxiv_2501_18721/BlackScholesTacklind.lean),
      `bsCallFormula_isCEVCauchySol` assumes `0 < K`, matching the standing call-payoff assumption
      $K > 0$ of (3) (`main.tex` line 99), while `callPayoff_mem_bsTacklind`,
      `cevConvolutionClosedCall_isCEVClosedCauchySol`, and `cevCallFamily_isCEVClosedCauchySol`
      hold for all $K \ge 0$.
