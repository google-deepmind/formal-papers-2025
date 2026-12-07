# Energy Efficiency Optimization for Movable Antenna-Aided Communication Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the analytical system model, upper-bound analysis, Dinkelbach–SCA optimization algorithm, and benchmark comparisons from `arXiv:2508.05033v1`.

## Formalization Notes

The notes below record the statement discrepancy identified while formalizing `arXiv:2508.05033v1` (*Energy Efficiency Optimization for Movable Antenna-Aided Communication Systems* by Jingze Ding, Zijian Zhou, Yuping Zhao, and Bingli Jiao) in Lean 4, together with the compiling counterexample and amended formulation.

### 1. Omitted $1/v$ Factor in the SCA Quadratic Surrogate (`\eqref{obj}` and Constraint C10)

- **Source location**: `MA_EE.tex` (`arXiv:2508.05033v1`), Section III-B, Eq. `\eqref{obj}` (lines 163–165) and constraint C10 (lines 167–169).
- **Description of discrepancy**:
  In the Dinkelbach slack reformulation `\eqref{max_single2}` and constraint C5 of `arXiv:2508.05033v1`, the bilinear product $\delta \gamma$ is divided by the movable antenna speed $v$:
  $$T \log_2\!\left(1 + \frac{\beta}{\sigma^2}\right) - \frac{\delta \gamma}{v} - \frac{\delta}{v}\left(\alpha P - \alpha P_{\mathrm{t}}\right), \qquad \mathrm{C5}: T \log_2\!\left(1 + \frac{\beta}{\sigma^2}\right) - \frac{\delta \gamma}{v} \ge R_{\mathrm{TH}}.$$
  When substituting the convex arithmetic–geometric upper bound
  $$\delta \gamma \le \frac{1}{2}\!\left(\frac{\gamma^i}{\delta^i}\delta^2 + \frac{\delta^i}{\gamma^i}\gamma^2\right)$$
  to form the SCA subproblem objective `\eqref{obj}` and constraint C10, the $1/v$ factor on the quadratic term is omitted:
  $$T \log_2\!\left(1 + \frac{\beta}{\sigma^2}\right) - \frac{1}{2}\!\left(\frac{\gamma^i}{\delta^i}\delta^2 + \frac{\delta^i}{\gamma^i}\gamma^2\right) - \frac{\delta}{v}\left(\alpha P - \alpha P_{\mathrm{t}}\right),$$
  $$\mathrm{C10}: T \log_2\!\left(1 + \frac{\beta}{\sigma^2}\right) - \frac{1}{2}\!\left(\frac{\gamma^i}{\delta^i}\delta^2 + \frac{\delta^i}{\gamma^i}\gamma^2\right) \ge R_{\mathrm{TH}}.$$
  Whenever $v \ne 1$ (for example $v = 0.2\,\mathrm{m/s}$ in Table I of `arXiv:2508.05033v1`), omitting the $1/v$ factor prevents the surrogate objective `\eqref{obj}` from being tangent to or minorizing the Dinkelbach objective `\eqref{max_single2}` at $(\delta, \gamma) = (\delta^i, \gamma^i)$, and prevents constraint C10 from implying constraint C5.
- **Compiling Lean counterexample**:
  Formalized in [`SCAWitnesses.lean`](Papers/arxiv_2508_05033/SCAWitnesses.lean) via `DownlinkConfig.unrepairedSCASubproblemObj`, `DownlinkConfig.IsUnrepairedSCASubproblemFeasible`, and `unrepaired_sca_erratum_counterexample` on the paper's Table I parameter configuration `table1SimConfig` ($N = 16$, $L = 10$, $\lambda = 0.01\,\mathrm{m}$, $A = 0.02\,\mathrm{m}$, $P_{\mathrm{t}} = 0.01\,\mathrm{W}$, $P = 0.5\,\mathrm{W}$, $v = 0.2\,\mathrm{m/s}$, $T = 5\,\mathrm{s}$, $R_{\mathrm{TH}} = 5\,\mathrm{bits/Hz}$, $\sigma^2 = 10^{-10}\,\mathrm{W}$, $x^0 = 0.01\,\mathrm{m}$):
  1. At the expansion point $(x, \beta, \gamma, \delta) = (0, h(0), \log_2 21, 1/100)$ with local point $(\delta^i, \gamma^i) = (1/100, \log_2 21)$, for every $\alpha \in \mathbb{R}$,
     $$\mathrm{dinkelbachSlackObj}(\alpha, h(0), \log_2 21, 1/100) < \mathrm{unrepairedSCASubproblemObj}(\alpha, 1/100, \log_2 21, h(0), \log_2 21, 1/100),$$
     violating both tangency and minorization.
  2. At $(x, \beta, \gamma, \delta) = (0, h(0), 9 \log_2 21, 1/10)$ with expansion point $(x^i, \delta^i, \gamma^i) = (0, 1/100, \log_2 21)$, `IsUnrepairedSCASubproblemFeasible` holds (constraints C3, C8, C9, unmodified C10, C11, and C12 are all satisfied), while `IsDinkelbachSlackFeasible` fails because constraint C5 is violated.
- **Formalized statement**:
  Restoring the $1/v$ prefactor on the quadratic surrogate yields
  $$T \log_2\!\left(1 + \frac{\beta}{\sigma^2}\right) - \frac{1}{2v}\!\left(\frac{\gamma^i}{\delta^i}\delta^2 + \frac{\delta^i}{\gamma^i}\gamma^2\right) - \frac{\delta}{v}\left(\alpha P - \alpha P_{\mathrm{t}}\right)$$
  and
  $$\mathrm{C10}_{\mathrm{rep}}: T \log_2\!\left(1 + \frac{\beta}{\sigma^2}\right) - \frac{1}{2v}\!\left(\frac{\gamma^i}{\delta^i}\delta^2 + \frac{\delta^i}{\gamma^i}\gamma^2\right) \ge R_{\mathrm{TH}},$$
  formalized as `DownlinkConfig.scaSubproblemObj` and `DownlinkConfig.IsSCASubproblemFeasible` in [`SCASubproblem.lean`](Papers/arxiv_2508_05033/SCASubproblem.lean). With this $1/v$ factor restored, exact tangency (`scaSubproblemObj_self`), global minorization (`scaSubproblemObj_le_dinkelbachSlackObj`), inner feasibility (`isDinkelbachSlackFeasible_of_isSCASubproblemFeasible`), joint concavity (`concaveOn_scaSubproblemObj`, `convex_scaSubproblemFeasible`), and Algorithm 1 monotonicity and convergence (`alg_monotone_alpha`, `alg_strict_alpha_of_lt`, `alg_tendsto_alpha_and_finite_termination`, `alg_tendsto_alpha_le_eeUpperBound`, `alg_subproblemObj_gain_tendsto`) all hold under standard Lean axioms.

## Source & Attribution

- **Title**: *Energy Efficiency Optimization for Movable Antenna-Aided Communication Systems*
- **Author(s)**: Jingze Ding, Zijian Zhou, Yuping Zhao, Bingli Jiao
- **Copyright**: Copyright © 2025 Jingze Ding, Zijian Zhou, Yuping Zhao, Bingli Jiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.05033 (`arXiv:2508.05033v1`); DOI: https://doi.org/10.1109/iWRFAT65352.2025.11103250; arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: All analytical definitions, derivations, theorems, and algorithm convergence properties in Sections II–IV and Appendices A–B of `MA_EE.tex` (`arXiv:2508.05033v1`):
  - Field-response channel model $\mathbf{h}(x) = \mathbf{G}^H \mathbf{f}(x)$, movement energy $E_{\mathrm{MA}}(x) = E_0 |x - x^0|$, communication phase duration $T - |x - x^0|/v$, joint beamformer-and-position energy efficiency maximization, and closed-form trigonometric expansion of $\|\mathbf{h}(x)\|_2^2$.
  - Maximum Ratio Combining (MRC) reduction, fixed-power MRC optimality, existence of a channel-gain maximizer $\bar{x} \in [0, A]$, global energy-efficiency upper bound $\mathrm{EE}_{\mathrm{ub}}$, and exact attainment when $x^0 = \bar{x}$ (Theorem 1 and Appendix A).
  - Exact first and second derivatives of $h(x) = P_{\mathrm{t}}\|\mathbf{h}(x)\|_2^2$, uniform curvature bound $\varepsilon$ (Appendix B), and concave/convex quadratic Taylor surrogates $h_{\mathrm{lb}}^i(x)$ and $h_{\mathrm{ub}}^i(x)$.
  - Dinkelbach parametric slack reformulation, global maximizer equivalence, repaired convex SCA subproblem, joint concavity/convexity of the subproblem objective and feasible set, and Algorithm 1 monotonicity, strict ascent under strict subproblem improvement, convergence, and finite $\epsilon$-termination.
  - Benchmark schemes (FPA, Max-Throughput, Max-SNR), ordering $\mathrm{EE}_{\mathrm{FPA}} \le \mathrm{EE}_{\mathrm{MA}}^\star \le \mathrm{EE}_{\mathrm{ub}}$, monotonicity in moving-region length $A$, antitonicity in driver power $P = E_0 v$, asymptotic convergence $\mathrm{EE}_{\mathrm{MA}}^\star(P) \to \mathrm{EE}_{\mathrm{FPA}}$ as $P \to \infty$, decay to $0$ at displaced positions $x \ne x^0$, and explicit deterministic witnesses illustrating both strict MA gain over FPA and high-movement-overhead suboptimality of Max-SNR / Max-Throughput.
- **Out of scope / source discrepancy note**:
  - Monte Carlo simulation averages over random Gaussian channels $\mathbf{G}$ and uniform elevation/azimuth angles in Section IV (Figs. 2–3, computed numerically via CVX) are outside the deterministic analytical scope; all deterministic analytical trends corresponding to those figures and the Table I parameter regime are formally proved.
  - A missing $1/v$ prefactor on the quadratic surrogate in `\eqref{obj}` and constraint C10 of `arXiv:2508.05033v1` is documented with a compiling counterexample and amended formulation in `## Formalization Notes`.

## Module Architecture

| Module | Mathematical Content |
|:--- |:--- |
| [`ChannelModel.lean`](Papers/arxiv_2508_05033/ChannelModel.lean) | Field-response vectors, channel vector $\mathbf{h}(x)$, energy/throughput model, joint optimization problem, closed-form channel gain expansion, and Table I parameters (`table1SimConfig`). |
| [`UpperBound.lean`](Papers/arxiv_2508_05033/UpperBound.lean) | MRC beamformer, fixed-power MRC optimality, channel-gain maximizer existence on $[0, A]$, upper bound $\mathrm{EE}_{\mathrm{ub}}$, and exact attainment at $x^0 = \bar{x}$ (Theorem 1, Appendix A). |
| [`GainSurrogates.lean`](Papers/arxiv_2508_05033/GainSurrogates.lean) | Closed-form received power $h(x)$, first/second derivatives $h'(x), h''(x)$, uniform curvature bound $\varepsilon$ (Appendix B), and concave/convex quadratic surrogates $h_{\mathrm{lb}}^i, h_{\mathrm{ub}}^i$. |
| [`SCASubproblem.lean`](Papers/arxiv_2508_05033/SCASubproblem.lean) | Dinkelbach slack reformulation, maximizer equivalence, repaired convex SCA subproblem, joint concavity/convexity, and Algorithm 1 monotonicity, strict ascent, convergence, and $\epsilon$-termination. |
| [`BenchmarkSchemes.lean`](Papers/arxiv_2508_05033/BenchmarkSchemes.lean) | FPA, Max-Throughput, and Max-SNR benchmarks, $\mathrm{EE}_{\mathrm{FPA}} \le \mathrm{EE}_{\mathrm{MA}}^\star \le \mathrm{EE}_{\mathrm{ub}}$, monotonicity in $A$, antitonicity and $P \to \infty$ convergence to FPA, and strict-gain / mobility-penalty witnesses. |
| [`SCAWitnesses.lean`](Papers/arxiv_2508_05033/SCAWitnesses.lean) | Compiling counterexample `unrepaired_sca_erratum_counterexample` for `\eqref{obj}` / C10 on `table1SimConfig`, plus SCA feasibility and strict-ascent witnesses (`scaBenchmark_witness`, `strict_alg_step_witness`). |

General reusable Dinkelbach fractional programming and surrogate majorization–minimization lemmas are provided in `PaperLib.Optimization.DinkelbachFractional`.

## Source Correspondence (`arXiv:2508.05033v1`)

| Source Reference (`MA_EE.tex`) | Lean Declaration(s) in `Papers.arxiv_2508_05033` |
|:--- |:--- |
| Section II-A: Virtual AoA $\vartheta_l = \sin\theta_l \cos\phi_l$ | `virtualAoA`, `abs_virtualAoA_le_one`, `abs_virtualAoA_sub_le_two` |
| Section II-A, Eqs. (1)–(3): $\mathbf{f}(x)$, $\mathbf{h}(x) = \mathbf{G}^H\mathbf{f}(x)$, SNR $\Gamma$ | `fieldResponseVec`, `channelVec`, `DownlinkConfig.snr`, `snr_le_mul_normSq_channelVec` |
| Section II-B, Eqs. (4)–(7): $E_{\mathrm{MA}}, E, R, \mathrm{EE}$ and Problem (7) | `DownlinkConfig.movementEnergy`, `commDuration`, `totalEnergy`, `throughput`, `energyEfficiency`, `IsJointFeasible` |
| Section III, Eqs. (8)–(9): MRC reduction & Problem (9) | `DownlinkConfig.mrcBeamformer`, `snr_mrcBeamformer_eq`, `mrcTotalEnergy`, `mrcThroughput`, `mrcEnergyEfficiency`, `IsMRCFeasible`, `energyEfficiency_le_mrcEnergyEfficiency_of_normSq_eq` |
| Section III, Theorem 1 & Appendix A, Eq. (10): $\mathrm{EE}_{\mathrm{ub}}$ and $x^0 = \bar{x}$ | `DownlinkConfig.exists_maxChannelGainPos`, `DownlinkConfig.eeUpperBound`, `mrcEnergyEfficiency_le_eeUpperBound_of_isMRCFeasible`, `isMaxOn_mrcEnergyEfficiency_of_x0_eq` |
| Section III, Eq. (11): Closed-form $\|\mathbf{h}(x)\|_2^2$ | `totalChannelEnergy`, `pathCrossCorr`, `channelGainClosedForm`, `normSq_channelVec_eq_closedForm` |
| Section III-B, Eqs. (12)–(14): Dinkelbach slack reformulation & $h(x)$ | `DownlinkConfig.dinkelbachSlackObj`, `IsDinkelbachSlackFeasible`, `algAlpha`, `isMaxOn_mrcEnergyEfficiency_iff_isMaxOn_dinkelbachSlackObj`, `gainPower_eq_closedForm` |
| Section III-B & Appendix B, Eqs. (15)–(22): Quadratic surrogates & repaired SCA subproblem | `DownlinkConfig.gainPowerDeriv`, `gainPowerSecondDeriv`, `gainPowerCurvatureBound`, `abs_gainPowerSecondDeriv_le`, `gainPowerLowerSurrogate`, `gainPowerUpperSurrogate`, `expLogTwoTangent`, `scaSubproblemObj`, `IsSCASubproblemFeasible`, `concaveOn_scaSubproblemObj`, `convex_scaSubproblemFeasible` |
| Section III-B, Algorithm 1: Monotonicity, convergence, $\epsilon$-termination | `DownlinkConfig.alg_monotone_alpha`, `alg_strict_alpha_of_lt`, `alg_tendsto_alpha_and_finite_termination`, `alg_tendsto_alpha_le_eeUpperBound`, `alg_subproblemObj_gain_tendsto` |
| Section IV, Table I: Simulation link parameters | `table1SimConfig`, `table1SimConfig_params_pos`, `table1SimConfig_isJointFeasible` |
| Section IV: Benchmark schemes, region monotonicity, driver-power antitonicity & $P \to \infty$ limit | `DownlinkConfig.fpaEnergyEfficiency`, `maxThroughputObjective`, `maxSNRObjective`, `optimalMAEnergyEfficiency`, `fpaEnergyEfficiency_le_optimalMAEnergyEfficiency`, `optimalMAEnergyEfficiency_le_eeUpperBound`, `eeUpperBound_mono_region`, `optimalMAEnergyEfficiency_mono_region`, `mrcEnergyEfficiency_antitone_driverPower`, `optimalMAEnergyEfficiency_antitone_driverPower`, `tendsto_optimalMAEnergyEfficiency_atTop_driverPower`, `tendsto_mrcEnergyEfficiency_atTop_driverPower_of_ne`, `mrcEnergyEfficiency_lt_fpaEnergyEfficiency_of_large_driverPower` |
| Section IV: Strict MA gain & high-mobility-penalty benchmark witnesses | `strictGainLinkConfig_fpa_lt_mrc`, `strictGainLinkConfig_fpa_lt_optimalMA`, `maxSNR_maxThroughput_suboptimal_witness` |
