# Modeling Maximum Drawdown Records with Piecewise Deterministic Markov Processes (`arXiv:2503.23221v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to compiled text before `\end{document}` in `template.tex` (`arXiv:2503.23221v1`). Every item is paired with a compiling counterexample on genuine Beta–Exponential PDMP carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2503_23221/ErrataCounterexamples.lean) and a verified amended statement in the main development.

### 1. Missing Jump Rate Factor `\lambda_{\nu_0}` in One-State First Moment (§3.1.1)

- **Source location**: Section 3.1.1 (*Case of one-state*), Eq. (16), the unnumbered regrouped ODE, and Eq. (17) (lines 475–494).
- **Note**: Specialization of the componentwise ODE in the proof of Proposition 1 (preceding Eq. (14)) to a single state `\nu_0 \in K` (`q_{\nu_0,\nu_0} = 1`) yields
  $$\frac{\partial m}{\partial t}(t, r, \nu_0) = \lambda_{\nu_0} \mu_{\nu_0} (1 - m(t, r, \nu_0)), \qquad m(t, r, \nu_0) = 1 - (1 - r) e^{-\lambda_{\nu_0} \mu_{\nu_0} t}.$$
  The source omits the holding-time rate `\lambda_{\nu_0}` in both Eq. (16) and Eq. (17), writing `1 - (1 - r) / e^{\mu_{\nu_0} t}` (which matches only when `\lambda_{\nu_0} = 1`). In addition, Eq. (18) (`\lim_{t \to \infty} m(t, r, \nu_0) = 1`) requires `\mu_{\nu_0} > 0`.
- **Counterexample and formalization**: [`erratum_oneState_mean_missing_lambda`](Papers/arxiv_2503_23221/ErrataCounterexamples.lean) exhibits a one-state PDMP with `\lambda_0 = 2` and `G_0 = \mathrm{Beta}(2, 20)` (`\mu_0 = 1/11`) at `(t, r) = (1, 0)`, where `m(1, 0, 0) = 1 - e^{-2/11} \neq 1 - e^{-1/11}`. Amended statements: [`hasDerivWithinAt_condMean_oneState`](Papers/arxiv_2503_23221/FirstMomentCases.lean), [`condMean_oneState_eq`](Papers/arxiv_2503_23221/FirstMomentCases.lean), and [`tendsto_condMean_oneState_atTop`](Papers/arxiv_2503_23221/FirstMomentCases.lean).

### 2. Parenthesization of `H` and Duhamel Exponent Sign in Proposition 2 (§3.2)

- **Source location**: Proposition 2 (Eq. (22)), Eq. (25), Eq. (26), and Eq. (27) (lines 601–670).
- **Note**:
  1. Rearranging `\partial_t \overline{m}_2(t, r) = \Lambda Q \mu_2 + 2\Lambda Q (M - M_2)\overline{m}(t, r) + \Lambda Q (I - 2M + M_2)\overline{m}_2(t, r) - \Lambda \overline{m}_2(t, r)` gives `H = \Lambda Q (I - 2M + M_2) - \Lambda`. The source writes `H = [\lambda Q (I - 2M + M_2 - \Lambda)]`, placing `-\Lambda` inside the product with `\Lambda Q`.
  2. Solving `\partial_t \overline{m}_2(t, r) - H \overline{m}_2(t, r) = \Lambda Q \mu_2 + K \overline{m}(t, r)` by variation of parameters yields
     $$\overline{m}_2(t, r) = e^{H t} r^2 + \int_0^t e^{+H(t-s)} \Lambda Q \mu_2 \, ds + \int_0^t e^{H(t-s)} K \overline{m}(s, r) \, ds.$$
     Eqs. (22) and (27) write `e^{-H(t-s)}` instead of `e^{+H(t-s)}` in the first integral (and Eq. (26) omits the `+` sign between `\Lambda Q \mu_2` and `K \overline{m}(t, r)` on line 657).
- **Counterexample and formalization**: [`erratum_proposition2_matrixH_and_duhamel_sign`](Papers/arxiv_2503_23221/ErrataCounterexamples.lean) verifies on a one-state `Beta(2, 20)` PDMP (`\lambda_0 = 2`) that `H = -86/253 \neq -592/253 = H_{\mathrm{err}}` and that `\int_0^{40} e^{-H(40-s)} \lambda_0 \mu_{2,0} \, ds > 1` for a `[0, 1]`-valued process. Amended statements: [`secondMomentCoeffMatrix`](Papers/arxiv_2503_23221/SecondMoment.lean), [`condSecondMomentVec_eq`](Papers/arxiv_2503_23221/SecondMoment.lean), and [`proposition2_variance`](Papers/arxiv_2503_23221/Variance.lean).

### 3. One-State Second Moment and Variance Formulae (§3.2.1)

- **Source location**: Section 3.2.1 (*Case of one-state*), Eqs. (30), (31), and (33) (lines 687–712).
- **Note**: Integrating `\partial_t m_2 + c m_2 = a + b m` with `a = \lambda \mu_2`, `b = 2\lambda(\mu - \mu_2)`, `c = \lambda(2\mu - \mu_2)`, and `m(t, r, \nu_0) = 1 - (1 - r) e^{-\lambda \mu t}` gives (since `(a + b)/c = 1` and `b / (c - \lambda\mu) = 2`):
  $$m_2(t, r, \nu_0) = 1 - 2(1 - r) e^{-\lambda \mu t} + (1 - r)^2 e^{-\lambda(2\mu - \mu_2) t},$$
  $$\mathrm{Var}(R_t) = (1 - r)^2 \left(e^{-\lambda(2\mu - \mu_2) t} - e^{-2\lambda \mu t}\right) \le 2(1 - r) e^{-\lambda \mu t}.$$
  Eq. (30) (and Eq. (31) inheriting it) drops `b` in the numerator of the middle term, omits `\lambda` in `(c - \lambda \mu)`, and writes `e^{c t}` instead of `e^{\lambda \mu t}` in the middle term (causing the `(r - 1)/(c - \mu)` terms to cancel to `1 + (r^2 - 1)e^{-c t}`), and Eq. (31) / Eq. (33) omit `\lambda_{\nu_0}` in `e^{-\mu_{\nu_0} t}`. Similarly, in Remark 2 (Eq. (35), line 763), `= 0` denotes the `t \to \infty` limit (`\to 0`).
- **Counterexample and formalization**: [`erratum_secondMoment_initial_and_oneState`](Papers/arxiv_2503_23221/ErrataCounterexamples.lean) verifies both the `t = 0` initial-condition discrepancy (`m_2(0, 1/2, 0) = 1/4 \neq 1/2`) and the `t = 1` Eq. (30) discrepancy (`m_2(1, 0, 0) = 1 - 2e^{-2/11} + e^{-86/253}` vs. the printed Eq. (30) value `1 - e^{-86/253}`); amended statements are [`condSecondMoment_oneState_eq`](Papers/arxiv_2503_23221/Variance.lean), [`condVariance_oneState_eq`](Papers/arxiv_2503_23221/Variance.lean), [`condVariance_oneState_le`](Papers/arxiv_2503_23221/Variance.lean), and [`chebyshev_recordProcess_oneState_rate`](Papers/arxiv_2503_23221/Variance.lean) (which proves both the `m(t, r, \nu_0)`-centered and `1`-centered finite-`t` polynomial-exponential tail bounds).

### 4. Sign and Index Typos in the Two-State Second-Moment ODE (§3.2.2)

- **Source location**: Section 3.2.2 (*Case of two-state*), lines 718–737.
- **Note**: In expanding `\partial_t \overline{m}_2 = \Lambda Q \mu_2 + K \overline{m} + \Lambda Q (I - 2M + M_2)\overline{m}_2 - \Lambda \overline{m}_2`, the diagonal exit terms with `c = \lambda_j` and `k = \lambda_i` enter with minus signs (`-c \, m_2(t, r, j)` and `-k \, m_2(t, r, i)` rather than `+c` and `+k`), coefficient `f` on line 730 is `2\lambda_j q_{1,2}(\mu_i - \mu_{2,i})` (printed with `\lambda_1`), and the initial condition on line 721 is `m_2(0, r, \nu_0) = r^2` (printed as `r`).
- **Counterexample and formalization**: [`erratum_secondMoment_initial_and_oneState`](Papers/arxiv_2503_23221/ErrataCounterexamples.lean) shows `m_2(0, 1/2, 0) = 1/4 \neq 1/2`. Amended statements: [`TwoStateSecondMomentCoeffs`](Papers/arxiv_2503_23221/Variance.lean), [`twoStateSecondMomentCoeffs`](Papers/arxiv_2503_23221/Variance.lean), and [`hasDerivWithinAt_condSecondMoment_twoState`](Papers/arxiv_2503_23221/Variance.lean).

### 5. Printed Jump Means in Table 1 (§3.1.2)

- **Source location**: Section 3.1.2, Table 1 (lines 548–549).
- **Note**: Table 1 specifies jump distributions `\rho \sim \mathrm{Beta}(2, 20)` for `\nu_t = i` and `\rho \sim \mathrm{Beta}(2, 30)` for `\nu_t = j`, whose true expected values are `2/22 = 1/11 \approx 0.0909` and `2/32 = 1/16 = 0.0625`, whereas the bottom row prints `0.012` and `0.015` (the empirical means from the S&P 500 fit in Section 5, where `\mathrm{Beta}(1.83, 145.90)` has mean `183/14773 \approx 0.0124` and `\mathrm{Beta}(0.77, 47.86)` has mean `77/4863 \approx 0.0158`).
- **Counterexample and formalization**: Proved in [`table1_jumpMean_zero`](Papers/arxiv_2503_23221/SimulationEstimation.lean), [`table1_jumpMean_one`](Papers/arxiv_2503_23221/SimulationEstimation.lean), [`sp500_jumpMean_zero`](Papers/arxiv_2503_23221/SimulationEstimation.lean), [`sp500_jumpMean_one`](Papers/arxiv_2503_23221/SimulationEstimation.lean), and [`erratum_table1_beta_means`](Papers/arxiv_2503_23221/ErrataCounterexamples.lean).

### 6. Invertibility Hypothesis for Matrix Formulas in Propositions 1 and 2 (§3.1, §3.2)

- **Source location**: Proposition 1 (Eqs. (11) & (15)) and Proposition 2 (Eqs. (22) & (27)).
- **Note**: The formulas containing `B^{-1}` and `H^{-1}` require invertibility of `B = \Lambda Q (I - M) - \Lambda` and `H = \Lambda Q (I - 2M + M_2) - \Lambda` (which fails, for instance, when all jump distributions are point masses at `0`, making `B` a non-zero singular generator matrix when `Q \neq I`).
- **Formalization**: We prove both general invertibility-free integral/exponential identities ([`condMeanVec_eq_one_sub_exp`](Papers/arxiv_2503_23221/FirstMoment.lean), [`condSecondMomentVec_eq_integral`](Papers/arxiv_2503_23221/SecondMoment.lean)) and exact `B^{-1}`/`H^{-1}` formulas under `IsUnit B` and `IsUnit H` ([`proposition1_firstMoment`](Papers/arxiv_2503_23221/FirstMoment.lean), [`proposition2_variance`](Papers/arxiv_2503_23221/Variance.lean)), together with sufficient conditions when every jump mean is positive or `Q` is irreducible with at least one positive jump mean ([`isUnit_meanCoeffMatrix_of_irreducible`](Papers/arxiv_2503_23221/FirstMoment.lean), [`isUnit_secondMomentCoeffMatrix_of_irreducible`](Papers/arxiv_2503_23221/SecondMoment.lean)).

## Source & Attribution

- **Title**: *Modeling Maximum drawdown Records with Piecewise Deterministic Markov Processe in Capital Markets*
- **Author(s)**: Rolando Rubilar-Torrealba, Lisandro Fermin, Soledad Torres
- **Copyright**: Copyright © 2025 Rolando Rubilar-Torrealba, Lisandro Fermin, Soledad Torres (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23221 (`arXiv:2503.23221v1`); arXiv q-fin.RM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, assumptions, lemmas, propositions, remarks, algorithms, and empirical parameter models of `arXiv:2503.23221v1` (`template.tex`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

- All declarations in `Papers/arxiv_2503_23221/` live strictly inside `namespace Papers.arxiv_2503_23221`.
- Upstream carriers are reused directly: `TauCeti.Probability.IsPreBrownianReal` (drifted Brownian motion and maximum drawdown), `TauCeti.Probability.markovChainLaw` (canonical Markov chain law on path space), `ProbabilityTheory.expMeasure` and `ProbabilityTheory.betaMeasure` (exponential holding times and Beta jump distributions), `ProbabilityTheory.variance` and `MeasureTheory.TendstoInMeasure` (variance, Chebyshev inequality, and convergence in probability), and `PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour` (4-stage Runge–Kutta numerical integration).
- Minor typographical slips in `arXiv:2503.23221v1` are repaired and documented with explicit Lean 4 counterexamples on genuine Beta–Exponential PDMP carriers in `## Formalization Notes` and [`ErrataCounterexamples.lean`](Papers/arxiv_2503_23221/ErrataCounterexamples.lean).

## Section-to-Module Mapping

| Paper Section / Result | Labels / References | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §2 & §2.1 Preliminaries | Eqs. (1)–(4), Remark 1 (Eq. (3)) | [`Preliminaries.lean`](Papers/arxiv_2503_23221/Preliminaries.lean) | `driftedBrownian`, `maxDrawdown`, `drawdownRecordTime`, `IsConservativeGenerator`, `regimeGenerator`, `IsProbabilityDist` |
| §2.2 Record Process Pathwise Construction | Assumption 1, Eq. (5), Lemma 1 (Eqs. (6)–(7)) | [`RecordProcess.lean`](Papers/arxiv_2503_23221/RecordProcess.lean) | `recordState`, `recordProcess`, `lemma1_recordProcess_decomposition` (Lemma 1), `recordProcess_mem_Icc`, `recordProcess_mono_time` |
| §2.2 Infinitesimal Generator & Semigroup (`\mathcal{M}_0`) | Eq. (8) | [`PDMPGenerator.lean`](Papers/arxiv_2503_23221/PDMPGenerator.lean) | `pdmpGenerator`, `BoundedMeasurableIcc`, `PDMPObs`, `pdmpGeneratorCLM`, `pdmpSemigroupCLM`, `hasDerivAt_pdmpSemigroupCLM` |
| §2.2 Canonical Markov Skeleton & Sample Paths | Figure 1 | [`PDMPProcess.lean`](Papers/arxiv_2503_23221/PDMPProcess.lean) | `pdmpStepKernel`, `pdmpPathLaw`, `pdmpRecordProcess`, `pdmpRegimeProcess`, `pdmpPathLaw_interJump_const_ae` |
| §2.2 Strong Markov Property & Non-Explosion | Lemma 1 (measure-theoretic) | [`PDMPMarkov.lean`](Papers/arxiv_2503_23221/PDMPMarkov.lean) | `pdmpPathLaw_map_affineState`, `integral_pdmpPathLaw_firstJump`, `pdmpJumpTime_tendsto_atTop_ae` |
| §2.2 Transition Kernel & Renewal Equation | Eq. (9) | [`Kolmogorov.lean`](Papers/arxiv_2503_23221/Kolmogorov.lean) | `pdmpTransitionProb`, `pdmpUncondProb_eq_sum`, `pdmpExpectation`, `pdmpExpectation_record_affine`, `pdmpExpectation_renewal_eq` |
| §2.2 Kolmogorov Backward PDE & Semigroup ID | Eq. (10) | [`KolmogorovPDE.lean`](Papers/arxiv_2503_23221/KolmogorovPDE.lean) | `hasDerivWithinAt_pdmpExpectation_nonneg`, `pdmpExpectation_eq_pdmpSemigroupCLM`, `pdmpExpectation_add` |
| §3 Matrix Exponential ODE Solvers | — | [`MatrixODE.lean`](Papers/arxiv_2503_23221/MatrixODE.lean) | `linear_ode_duhamel_sol`, `linear_ode_const_sol`, `linear_ode_affine_duhamel_sol`, `pdmpLinearMatrix`, `isUnit_pdmpLinearMatrix_of_rowSum_pos`, `isUnit_pdmpLinearMatrix_of_irreducible` |
| §3.1 First Moment & Proposition 1 | Proposition 1, Eqs. (11)–(15) | [`FirstMoment.lean`](Papers/arxiv_2503_23221/FirstMoment.lean) | `condMean`, `uncondMean`, `condMean_record_affine`, `hasDerivWithinAt_condMean_linear`, `proposition1_condMeanVec`, `proposition1_firstMoment` |
| §§3.1.1–3.1.2 One- & Two-State Mean & RK4 | Eqs. (17)–(19) | [`FirstMomentCases.lean`](Papers/arxiv_2503_23221/FirstMomentCases.lean) | `hasDerivWithinAt_condMean_oneState`, `condMean_oneState_eq`, `tendsto_condMean_oneState_atTop`, `hasDerivWithinAt_condMean_twoState`, `twoStateMeanRK4Step` |
| §3.2 Second Moment Matrix ODE & Duhamel Solution | Eqs. (23)–(25), Eq. (27) | [`SecondMoment.lean`](Papers/arxiv_2503_23221/SecondMoment.lean) | `condSecondMoment`, `uncondSecondMoment`, `condSecondMoment_record_affine`, `hasDerivWithinAt_condSecondMoment_linear`, `condSecondMomentVec_eq` |
| §3.2 Proposition 2, Variance Cases & Chebyshev | Proposition 2 (Eq. (22)), Eqs. (30), (31), (33), Remark 2 (Eqs. (34)–(35)) | [`Variance.lean`](Papers/arxiv_2503_23221/Variance.lean) | `condVariance`, `uncondVariance`, `proposition2_variance`, `condVariance_oneState_eq`, `condVariance_oneState_le`, `hasDerivWithinAt_condSecondMoment_twoState`, `chebyshev_recordProcess`, `chebyshev_recordProcess_oneState_rate`, `tendstoInMeasure_recordProcess_oneState` |
| §§4–5 Simulation, MLE, Classification & Benchmarks | Algorithms 1–3, Table 1, Table 2 | [`SimulationEstimation.lean`](Papers/arxiv_2503_23221/SimulationEstimation.lean) | `simTrajectory`, `simHorizonIndex`, `expRateMLE`, `expLogLikelihood_le_expRateMLE`, `alg2Converged`, `empiricalTransitionMatrix`, `table1_firstMoment`, `table1_variance`, `sp500_firstMoment`, `sp500_variance` |
| Source Discrepancy Counterexamples | — | [`ErrataCounterexamples.lean`](Papers/arxiv_2503_23221/ErrataCounterexamples.lean) | `erratum_oneState_mean_missing_lambda`, `erratum_proposition2_matrixH_and_duhamel_sign`, `erratum_secondMoment_initial_and_oneState`, `erratum_table1_beta_means` |
