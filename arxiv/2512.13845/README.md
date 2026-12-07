# Co-simulation errors due to step size changes (`arXiv:2512.13845v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, ODE step-integration recurrences, Taylor series
expansions, Abel summation-by-parts identities, and asymptotic error bounds from Lars T.
Kyllingstad, *"Co-simulation errors due to step size changes"* (`arXiv:2512.13845v1`).

## Formalization Notes

Two typographical discrepancies in `paper.tex` (`arXiv:2512.13845v1`)
were identified during formalization and repaired to match the paper's surrounding prose and
subsequent equations:

1. **Taylor series expansion centering (Equation (32), `paper.tex:516`)**:
   - *Source text*: For $t[n] \le t \le t[n+1]$, Equation (32) writes
     $$q(t) = \sum_{k=0}^\infty \frac{1}{k!} q^{(k)}[n-1] (t - t[n])^k,$$
     which mixes the derivative evaluation point $t[n-1]$ with the expansion center $t[n]$ and
     interval $[t[n], t[n+1]]$. For a non-constant analytic function such as $q(t) = t$ on
     $t[k] = k$ at $n = 1$ and $t = t[1] = 1$, the right-hand side evaluates to $q(0) = 0 \ne 1 = q(t[1])$.
   - *Counterexample & repair*: Witnessed by `erratum_taylor_centering_counterexample` in
     [`Papers/arxiv_2512_13845/Basic.lean`](Papers/arxiv_2512_13845/Basic.lean). Immediately following Equation (32),
     Equation (33) (`paper.tex:526`) uses the consistent expansion centered at the left endpoint
     of the integration interval; `analytic_taylor_eq_tsum` and `analytic_intervalIntegral_eq_tsum`
     in [`Papers/arxiv_2512_13845/GeneralCase.lean`](Papers/arxiv_2512_13845/GeneralCase.lean) formalize the expansion
     centered at $t[i]$ on $[t[i], t[i+1]]$.

2. **Bang-bang step-size controller second branch (Equation (48), `paper.tex:691–694`)**:
   - *Source text*: The piecewise definition writes
     $$\Delta t[n] = \begin{cases} \Delta t_{\mathrm{small}}, & y_2[n] > Q_{\mathrm{t}} \\ \Delta t_{\mathrm{small}}, & y_2[n] \le Q_{\mathrm{t}}, \end{cases}$$
     repeating $\Delta t_{\mathrm{small}}$ in the second branch instead of $\Delta t_{\mathrm{large}}$
     as stated in the preceding sentence (`paper.tex:686–688`: *"otherwise we use a large step size
     ($\Delta t_{\mathrm{large}} = 0.01$)"*).
   - *Counterexample & repair*: Witnessed by `erratum_bang_bang_controller_counterexample` in
     [`Papers/arxiv_2512_13845/Basic.lean`](Papers/arxiv_2512_13845/Basic.lean) and repaired in `bangBangStepSize` and
     `reservoir_benchmark_step_change` in
     [`Papers/arxiv_2512_13845/ConnectedReservoirs.lean`](Papers/arxiv_2512_13845/ConnectedReservoirs.lean).

## Source & Attribution

- **Title**: *Co-simulation errors due to step size changes*
- **Author(s)**: Lars T. Kyllingstad
- **Copyright**: Copyright © 2025 Lars T. Kyllingstad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.13845 (`arXiv:2512.13845v1`); arXiv cs.CE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Formalizes all analytical equations, step recurrences, closed-form sums, Taylor and
  summation-by-parts discrepancy formulas, and benchmark parameter regimes across Sections 2–4
  of `arXiv:2512.13845v1`. Numerical simulation plots produced by external Julia scripts
  (`Reproducibility`, Section 5) are not part of the formal proof development, though the
  underlying analytical recurrence formulas and parameter values are formalized in Lean.

## Module Map

- [`Papers/arxiv_2512_13845.lean`](Papers/arxiv_2512_13845/): root umbrella module re-exporting all
  formalized sections.
- [`Papers/arxiv_2512_13845/Basic.lean`](Papers/arxiv_2512_13845/Basic.lean): communication grids (`constGrid`,
  `twoStepGrid`), macro time step sizes (`stepSize`), zero-order hold extrapolation (`zoh`) and
  Fundamental Theorem of Calculus step integration (`zoh_ode_step`), discrete Abel summation by
  parts (`abel_sum_discrepancy`), and counterexamples to two typographical formula slips in the
  preprint.
- [`Papers/arxiv_2512_13845/HarmonicOscillator.lean`](Papers/arxiv_2512_13845/HarmonicOscillator.lean): Section 2 damped
  harmonic oscillator ODE (`IsDampedHarmonicOscillator`), ZOH subsystem step recurrences
  (`oscillator_step_x1`, `oscillator_step_v2`, `oscillator_step_x2`), unrolled closed-form sums
  (`oscillator_x1_sum`, `oscillator_x2_sum`, `oscillator_v2_sum`), state discrepancy decomposition
  (`oscillator_discrepancy_sum`, `oscillator_discrepancy_abel`), and steady-state limits for
  fixed-step (`oscillator_fixed_step_tendsto`) and single-step-change (`oscillator_twoStep_tendsto`)
  grids.
- [`Papers/arxiv_2512_13845/GeneralCase.lean`](Papers/arxiv_2512_13845/GeneralCase.lean): Section 3 general ZOH-coupled
  flow recurrences (`zoh_flow_step`, `continuous_flow_step`), real-analytic Taylor series expansion
  and termwise integration (`analytic_taylor_eq_tsum`, `analytic_intervalIntegral_eq_tsum`,
  `general_discrepancy_full`), and quantitative $O(\Delta t^3)$ step-size-change discrepancy bounds
  (`general_discrepancy_simplified_bound`, `general_discrepancy_isBigO`).
- [`Papers/arxiv_2512_13845/ConnectedReservoirs.lean`](Papers/arxiv_2512_13845/ConnectedReservoirs.lean): Section 4
  connected fluid reservoirs physical parameter reduction (`reservoir_physical_reduction`),
  continuous-time volume conservation and exponential relaxation (`reservoir_continuous_conservation`,
  `reservoir_continuous_exact_diff`), exact ZOH step recurrences (`reservoir_step_v1`,
  `reservoir_step_v2`), volume discrepancy expansion and injection invariance
  (`reservoir_step_discrepancy`, `reservoir_injection_invariance`,
  `reservoir_step_discrepancy_taylor`), and bang-bang step-size controller regime verification
  (`reservoir_benchmark_step_change`).
