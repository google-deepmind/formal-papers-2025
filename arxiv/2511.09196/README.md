# Genuine and Spurious Bistability in a Simple Epidemic Model with Waning Immunity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory, ODE approximations, and pseudospectral discretization from Francesca Scarabel, Harry Coldwell, and Tyler Cassidy, *Genuine and spurious bistability in a simple epidemic model with waning immunity* (`arXiv:2511.09196`).

## Formalization Notes

The notes below record five mathematical discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2511.09196`) during formalization in Lean 4, together with their compiling Lean counterexamples and amended formulations in `Papers/arxiv_2511_09196/Hypoexponential.lean` and `Papers/arxiv_2511_09196/DistributedDDE.lean`.

---

### 1. Gamma density normalization constant (Section 3, line 328)

1. **Source location**: `main.tex`, Section 3, line 328.
2. **Note**: The displayed probability density function of the Gamma distribution with shape `j > 0` and rate `b > 0` is written as
   $$g_b^j(s) = \frac{b^j s^{j-1} e^{-bs}}{\Gamma(j-1)}, \quad s \ge 0,$$
   with `\Gamma(j-1)` in the denominator rather than `\Gamma(j)`. Since $\int_0^\infty b^j s^{j-1} e^{-bs}\,ds = \Gamma(j) = (j-1)\Gamma(j-1)$ for `j > 1`, dividing by `\Gamma(j-1)` integrates to `j - 1` rather than `1` whenever `j > 1` and `j ≠ 2` (and is undefined at `j = 1`, where `\Gamma(0)` has a pole).
3. **Compiling Lean counterexample** (`Papers/arxiv_2511_09196/Hypoexponential.lean`):
   - `Papers.arxiv_2511_09196.integral_unrepaired_gammaFormula_ne_one` (evaluates the integral at `j = 3`, `b = 1` to `2 ≠ 1`).
4. **Repaired formalization** (`Papers/arxiv_2511_09196/StructuredModel.lean`, `Papers/arxiv_2511_09196/Hypoexponential.lean`):
   - Uses Mathlib's `ProbabilityTheory.gammaPDFReal j b` with the standard `\Gamma(j)` normalization (`isDurationPDF_gammaPDFReal`, `integral_id_gammaMeasure_of_moments`, `variance_id_gammaMeasure_of_moments`, `integral_survival_gammaPDFReal`).

---

### 2. Variance of the rounded Erlang approximation (Section 3.1, line 340)

1. **Source location**: `main.tex`, Section 3.1, line 340.
2. **Note**: For a Gamma distribution with mean `\tau > 0`, variance `\sigma^2 > 0`, and shape `j = \tau^2 / \sigma^2`, rounding the shape to `[j] \ge 1` and setting `b = [j] / \tau` preserves the mean `[j] / b = \tau`, and yields variance
   $$\frac{[j]}{b^2} = \frac{\tau^2}{[j]} = \frac{j}{[j]} \sigma^2,$$
   with a single factor `j / [j]` rather than the squared ratio `(j^2 / [j]^2) \sigma^2` printed on line 340.
3. **Compiling Lean counterexample** (`Papers/arxiv_2511_09196/Hypoexponential.lean`):
   - `Papers.arxiv_2511_09196.variance_id_erlangApproxMeasure_ne_sq_ratio` (at `\tau = 3`, `\sigma^2 = 6`, `j = 3/2`, `[j] = 2`, the true Erlang variance is `9/2`, whereas `(j^2 / [j]^2) \sigma^2 = 27/8`).
4. **Repaired formalization** (`Papers/arxiv_2511_09196/Hypoexponential.lean`):
   - `Papers.arxiv_2511_09196.variance_id_erlangApproxMeasure` and `Papers.arxiv_2511_09196.variance_id_erlangApproxMeasure_eq_mul`.

---

### 3. Shape parameter threshold `j > 1` in Theorem 3.1 (Section 3.2, lines 382–397)

1. **Source location**: `main.tex`, Section 3.2, Theorem 3.1, lines 382–397.
2. **Note**: Theorem 3.1 states the two-rate hypoexponential moment-matching construction for a random variable `\mathcal{X}` with mean `\tau`, variance `\sigma^2`, and shape `j = \tau^2 / \sigma^2` without explicitly restricting `j > 1` (which is assumed in Cassidy et al. 2022, Theorem 3.1). When `0 < j ≤ 1`, `n = \max(\lceil j \rceil, 2) = 2` gives offset
   $$\sqrt{\frac{n}{2j}(n - j)} = \sqrt{\frac{2 - j}{j}} \ge 1,$$
   so `\mu = \bigl(\frac{\tau}{2}\bigl(1 - \sqrt{\frac{2-j}{j}}\bigr)\bigr)^{-1} \le 0` is nonpositive (or undefined at `j = 1`) and cannot serve as the rate of an exponential random variable. More generally, any sum of `n \ge 2` independent positive-rate exponential random variables satisfies `\mathrm{Var}(\mathcal{Y}) < (\mathbb{E}[\mathcal{Y}])^2`, so no `n \ge 2` hypoexponential distribution can match `j = \tau^2 / \sigma^2 \le 1`.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2511_09196/Hypoexponential.lean`):
   - `Papers.arxiv_2511_09196.twoRateMu_nonpos_of_le_one`
   - `Papers.arxiv_2511_09196.variance_lt_sq_mean_hypoexponentialMeasure`
4. **Repaired formalization** (`Papers/arxiv_2511_09196/Hypoexponential.lean`):
   - `Papers.arxiv_2511_09196.twoRateMu_pos`, `Papers.arxiv_2511_09196.twoRateFamily_pos`, `Papers.arxiv_2511_09196.integral_id_twoRateHypoMeasure`, `Papers.arxiv_2511_09196.variance_id_twoRateHypoMeasure`, and `Papers.arxiv_2511_09196.twoRateApprox_first_two_moments` under the explicit hypothesis `1 < j` (and `0 < \tau`).

---

### 4. Stage-compartment rate normalization in linear-chain ODEs (Sections 3.1–3.2, lines 347–375 and 403–427)

1. **Source location**: `main.tex`, Sections 3.1–3.2, Eqs. (12)–(16) and (18)–(20), lines 347–375 and 403–427.
2. **Note**: Defining the stage variables directly as exit-flux integrals
   $$I_{n,E}(t) = \int_0^\infty \Lambda(t-a) S(t-a) g_b^n(a)\,da, \qquad L_{n,E}(t) = \int_0^\infty \Lambda(t-a) S(t-a) \beta(a) g_b^n(a)\,da$$
   (and analogously `I_{m,H}`, `L_{m,H}` for the hypoexponential stages) yields a first-stage inflow `b\,\Lambda(t)S(t)` (respectively `r_0\,\Lambda(t)S(t)` and `r_0 \beta_0 \Lambda(t)S(t)`) rather than `\Lambda(t)S(t)` (respectively `\beta_0 \Lambda(t)S(t)`). The unit-inflow compartmental ODEs printed in Eqs. (12)–(16) and (18)–(20) hold for the rate-scaled compartment occupancies `b^{-1} I_{n,E}(t)`, `b^{-1} L_{n,E}(t)`, `r_{m-1}^{-1} I_{m,H}(t)`, and `r_{m-1}^{-1} L_{m,H}(t)`.
3. **Formalized results** (`Papers/arxiv_2511_09196/DistributedDDE.lean`):
   - Exit-flux linear-chain ODEs: `Papers.arxiv_2511_09196.hasDerivAt_erlangInfectedStage_one`, `Papers.arxiv_2511_09196.hasDerivAt_erlangForceStage_one`, `Papers.arxiv_2511_09196.hasDerivAt_hypoInfectedStage_one`, `Papers.arxiv_2511_09196.hasDerivAt_hypoForceStage_one`.
   - Rate-normalized unit-inflow compartment ODEs: `Papers.arxiv_2511_09196.hasDerivAt_erlangInfectedCompartment_one`, `Papers.arxiv_2511_09196.hasDerivAt_hypoInfectedCompartment_succ`.

---

### 5. First-stage rate symbol and `n = 2` boundary case in hypoexponential ODEs (Section 3.2, line 406)

1. **Source location**: `main.tex`, Section 3.2, Eq. (18), line 406.
2. **Note**: Line 406 prints `- b I_{1,H}(t)` instead of `- \lambda I_{1,H}(t)` when `n > 2`. Moreover, when `n = \max(\lceil j \rceil, 2) = 2` (i.e., `1 < j \le 2`), there are no `\lambda`-rate stages (`n - 2 = 0`), so the first stage has rate `\nu` (`twoRateNu j τ`) rather than `\lambda`.
3. **Formalized results** (`Papers/arxiv_2511_09196/DistributedDDE.lean`):
   - Case `2 < twoRateCount j`: `Papers.arxiv_2511_09196.hasDerivAt_twoRateHypoInfectedStage_one_of_two_lt`, `Papers.arxiv_2511_09196.hasDerivAt_twoRateHypoForceStage_one_of_two_lt`.
   - Boundary case `twoRateCount j = 2`: `Papers.arxiv_2511_09196.hasDerivAt_twoRateHypoInfectedStage_one_of_eq_two`, `Papers.arxiv_2511_09196.hasDerivAt_twoRateHypoForceStage_one_of_eq_two`.

## Source & Attribution

- **Title**: *Genuine and spurious bistability in a simple epidemic model with waning immunity*
- **Author(s)**: Francesca Scarabel, Harry Coldwell, Tyler Cassidy
- **Copyright**: Copyright © 2025 Francesca Scarabel, Harry Coldwell, Tyler Cassidy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.09196 (`arXiv:2511.09196v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, and counterexamples compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

- **Formalized analytical results (Sections 2.1–3.3 and Section 4 parameter/rounding analysis)**:
  - Unstructured SIS ODE model (`Eq:SISModelODE`), population conservation, equilibrium classification, and non-existence of non-constant periodic orbits (`IsClassicalSISOde.eq_const_of_periodic`).
  - Infection-age structured cohort PDE (`Eq:InfectedStructuredPDEandBC`), survival probability, hazard rate (`Eq:HazardRate`), generational nonlinear renewal equation (`Eq:InfectedRenewalEquation`), bidirectional PDE-to-renewal equivalence along characteristics, and initial age-distribution vs. incidence-history correspondence.
  - Basic reproduction number (`Eq:R0`), closed-form evaluation for Gamma sojourn distributions with exponentially waning infectivity, disease-free equilibrium (`DFE`), positive endemic equilibrium (`EE`), linearisation (`Eq:LinearisedGeneral`), Euler--Lotka characteristic equation (`Eq:EulerLotka`), uniqueness and dominant-root property of the Malthusian parameter `r`, sign equivalence `sign(R₀ - 1) = sign(r)`, and the endemic equilibrium characteristic equation.
  - Distributed delay differential equations (`Eq:InfectedDistributeDDE`, `Eq:LambdaGenericDE-GenericBeta`, `Eq:LambdaGenericDE`), past-history integrals (`Eq:IHistory`, `Eq:LambdaHistory`), Gamma moment parametrization, Erlang rounding (`[0.5] = 1`) and linear-chain ODEs (`Eq:InfectedErlangDE`, `Eq:LambdaErlangDE`), Theorem 3.1 (`Thm:TwoRateApprox`) two-rate hypoexponential moment matching and linear-chain ODEs (`Eq:InfectedHypoODE`, `Eq:LambdaHypoODE`).
  - Exponentially weighted `L¹_ρ((-∞, 0], ℝ)` state space, integrated state decay as `θ → -∞`, semilinear abstract differential equation equivalence (`Eq:ADE`), weighted Lagrange collocation differentiation matrix `A_d` and nonlinear operator `F_d`, exact equilibrium reproduction, and the Section 4.3 rounding contrast at `j = 8.32`.
- **Numerical bifurcation curves (Section 4)**: Section 4 presents numerical continuation diagrams and time-integration trajectories computed in MatCont (`d = 30`, Figures 2–5) rather than formal theorem statements; this formalization covers the analytical parameter formulas (`ρ = 2j/τ`, `β₀` calibration from `R₀`, and the `j = 8.32` rounding threshold) underlying those numerical experiments.

## Module Map

All declarations live in `namespace Papers.arxiv_2511_09196` and are exported via `Papers/arxiv_2511_09196.lean`:

- `Papers/arxiv_2511_09196/StructuredModel.lean` — Classical SIS ODE model, duration densities, survival/hazard functions, cohort PDE, generational renewal equation, and characteristic equivalence (Sections 2.1–2.3).
- `Papers/arxiv_2511_09196/EquilibriaStability.lean` — Basic reproduction number `R₀`, DFE and EE classification, linearised renewal operator, Euler--Lotka equation, Malthusian parameter `r`, and EE characteristic function (Section 2.4 & Section 4 calibration).
- `Papers/arxiv_2511_09196/Hypoexponential.lean` — Gamma moment parametrization, Erlang approximation, Theorem 3.1 two-rate hypoexponential moment matching, stage density recurrences, and counterexamples for source formula discrepancies (Sections 3, 3.1, 3.2).
- `Papers/arxiv_2511_09196/DistributedDDE.lean` — History formulas, distributed DDEs for `I(t)` and `Λ(t)`, and Erlang/hypoexponential linear-chain ODE systems (Sections 3, 3.1, 3.2).
- `Papers/arxiv_2511_09196/Pseudospectral.lean` — Weighted `L¹_ρ` history space, semilinear abstract ODE equivalence, weighted Lagrange collocation discretization, exact equilibrium preservation, and Section 4.3 rounding identities (Sections 3.3 & 4).
- `## Formalization Notes` — Detailed formalization notes and compiling counterexamples for five formula discrepancies in `main.tex`.
