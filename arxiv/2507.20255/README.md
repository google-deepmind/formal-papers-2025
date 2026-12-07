# Stochastic Channel Models for Satellite Mega-Constellations (`arXiv:2507.20255v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Brendon McBain, Yi Hong, and Emanuele Viterbo,
*Stochastic Channel Models for Satellite Mega-Constellations* (`arXiv:2507.20255v1`). All
formalized definitions, lemmas, propositions, theorems, and corollaries are placed in namespace
`Papers.arxiv_2507_20255` and proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

All citations refer to the compiled source `main.tex`
(`arXiv:2507.20255v1`, *Stochastic Channel Models for Satellite Mega-Constellations* by Brendon
McBain, Yi Hong, and Emanuele Viterbo).

1. **Cap-probability cutoff and integration limits in Theorem 2 (`main.tex:335-336`), Lemma 1 (`main.tex:391-392`), and Appendix B (`main.tex:703-704`)**
   - **Printed text**: In Theorem 2 (`main.tex:335-336`), the formula for $p_{\mathrm{cap}}(\sigma)$ writes $\sigma_1$ in place of $\sigma$ in the CDF term and integration limits:
     $$F_{\Phi}(\max\{0, \sigma_1 - \phi_{\mathrm{u}}\}) + \frac{1}{2\pi}\int_{\max\{0, \sigma_1 - \phi_{\mathrm{u}}\}}^{\sigma_1 + \phi_{\mathrm{u}}} f_{\Phi}(\phi) L_1(\phi; \sigma)\, d\phi,$$
     and likewise in Lemma 1 (`main.tex:391-392`) for $p'_{\mathrm{cap}}(\sigma)$ and Appendix B (`main.tex:703-704`) for $L(\phi; \sigma)$.
   - **Note**: On any cap $\mathsf{Cap}(\sigma)$ of central angle $\sigma \in [0, \sigma_1]$, the polar-angle integration interval is determined by the evaluated angle $\sigma$ rather than the outer cap radius $\sigma_1$, and its lower endpoint is $|\phi_{\mathrm{u}} - \sigma|$ rather than $\max\{0, \sigma_1 - \phi_{\mathrm{u}}\}$. In particular, evaluating Theorem 2 at $\sigma = 0$ with $0 < \sigma_1 - \phi_{\mathrm{u}}$ yields $F_{\Phi}(\max\{0, \sigma_1 - \phi_{\mathrm{u}}\}) > 0$ whereas $p_{\mathrm{cap}}(0) = 0$.
   - **Counterexample and formalization**: Formalized in `Papers/arxiv-2507.20255/CapProbability.lean`: `capProb_ne_unedited_paper_formula` (at $b = 85^\circ$, $\phi_{\mathrm{u}} = 10^\circ$, $\sigma_1 = 20^\circ$, $\sigma = 0$) and `capProbCosDeriv_ne_unedited_paper_formula` (at $\sigma = 18^\circ$). Repaired using the $2\pi$-band cutoff $\max\{0, \sigma - \phi_{\mathrm{u}}\}$ and $L_1$/$L'$ integration interval $[|\phi_{\mathrm{u}} - \sigma|, \phi_{\mathrm{u}} + \sigma]$ in `capArcLength`, `capProb_eq_integral_capArcLength`, `capProb_eq`, `capProbCosDeriv`, `capProb_sub_eq_integral_capProbCosDeriv`, and `hasDerivAt_capProb_cos`.

2. **Missing $p_{\mathrm{a}} g_{\min}$ term in Proposition 3 (`main.tex:638`)**
   - **Printed text**:
     $$\rho^2 = \frac{p_{\mathrm{a}}}{p_{\mathrm{sat}}} \int_{g_{\min}}^{g_{\max}} p_{\mathrm{cap}}(\mathsf{G}^{-1}(g))\, dg.$$
   - **Note**: Integrating the survival function $1 - F_{\overline{G}}(g)$ over $[0, \infty)$ (as noted in the proof at `main.tex:642`) splits as $\int_0^{g_{\min}} 1\, dg + \int_{g_{\min}}^{g_{\max}} p_{\mathrm{cap}}(\mathsf{G}^{-1}(g))/p_{\mathrm{sat}}\, dg$. Because $g_{\min} = \mathsf{G}(\sigma_1) > 0$, the interval $[0, g_{\min}]$ contributes an additive term $p_{\mathrm{a}} g_{\min} > 0$ after scaling by $p_{\mathrm{a}}$.
   - **Counterexample and formalization**: `avgChannelGainSq_ne_unedited_paper_formula` (`Papers/arxiv-2507.20255/ChannelSpread.lean`) proves that the unedited right-hand side is strictly smaller than $\rho^2 = p_{\mathrm{a}} \mathbb{E}[\overline{G}]$ for every valid constellation. Amended in `expect_visibleGain_eq_gmin_add_integral`, `avgChannelGainSq_eq_integral_capProb`, and `pathLossDB_eq_integral_capProb`:
     $$\rho^2 = p_{\mathrm{a}} g_{\min} + \frac{p_{\mathrm{a}}}{p_{\mathrm{sat}}} \int_{g_{\min}}^{g_{\max}} p_{\mathrm{cap}}(\mathsf{G}^{-1}(g))\, dg.$$

3. **Missing leading $1 -$ in Appendix E Rayleigh-faded channel gain CDF (`main.tex:800-801`)**
   - **Printed text**:
     $$F_Y(y) = e^{-y/g_{\min}} - \frac{1}{p_{\mathrm{sat}}} \int_{y/g_{\max}}^{y/g_{\min}} e^{-z} p_{\mathrm{cap}}(\mathsf{G}^{-1}(y/z))\, dz.$$
   - **Note**: In `main.tex:799-800`, the survival term $F_{\overline{G}}(y/z)$ equals $1$ on $(0, y/g_{\max}]$ (since $y/z \ge g_{\max}$), equals $1 - p_{\mathrm{cap}}(\mathsf{G}^{-1}(y/z))/p_{\mathrm{sat}}$ on $[y/g_{\max}, y/g_{\min}]$, and vanishes on $(y/g_{\min}, \infty)$. Integrating against $e^{-z}$ gives $\int_0^{y/g_{\max}} e^{-z}\, dz + \int_{y/g_{\max}}^{y/g_{\min}} e^{-z}\bigl[1 - p_{\mathrm{cap}}(\mathsf{G}^{-1}(y/z))/p_{\mathrm{sat}}\bigr]\, dz = 1 - e^{-y/g_{\min}} - \frac{1}{p_{\mathrm{sat}}}\int_{y/g_{\max}}^{y/g_{\min}} e^{-z} p_{\mathrm{cap}}(\mathsf{G}^{-1}(y/z))\, dz$. Omitting the contribution $(0, y/g_{\max}]$ drops the leading $1 -$, causing the printed expression to tend to $0$ rather than $1$ as $y \to \infty$ (contrary to Figure 6).
   - **Counterexample and formalization**: `cdf_rayleighFadedGainLaw_ne_unedited_paper_formula` (`Papers/arxiv-2507.20255/ChannelSpread.lean`) proves that at $y = 2 g_{\max} > 0$, $F_Y(y) \ge 1 - e^{-2} > \frac{1}{2} > e^{-2} \ge e^{-y/g_{\min}} - \frac{1}{p_{\mathrm{sat}}}\int_{y/g_{\max}}^{y/g_{\min}} e^{-z} p_{\mathrm{cap}}(\mathsf{G}^{-1}(y/z))\, dz$ for every valid constellation. Amended in `cdf_rayleighFadedGainLaw_eq`:
     $$F_Y(y) = 1 - e^{-y/g_{\min}} - \frac{1}{p_{\mathrm{sat}}} \int_{y/g_{\max}}^{y/g_{\min}} e^{-z} p_{\mathrm{cap}}(\mathsf{G}^{-1}(y/z))\, dz.$$

## Source & Attribution

- **Title**: *Stochastic Channel Models for Satellite Mega-Constellations*
- **Author(s)**: Brendon McBain, Yi Hong, Emanuele Viterbo
- **Copyright**: Copyright © 2025 Brendon McBain, Yi Hong, Emanuele Viterbo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.20255 (`arXiv:2507.20255v1`); DOI: https://doi.org/10.1109/TCOMM.2025.3591171; arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Fidelity Notes

- **Complete coverage of theoretical results under standard Lean axioms**: Every mathematical
  definition, theorem, proposition, lemma, corollary, and Appendix A–E derivation compiled in
  `main.tex` (`arXiv:2507.20255v1`) is formalized on canonical
  `Mathlib`, `TauCeti`, and `PaperLib` (`ProbabilityTheory.rayleighMeasure`) measure-theoretic,
  probabilistic, and Euclidean-space carriers.
- **Display formula repairs (`## Formalization Notes`)**: Three minor display-formula discrepancies in
  `arXiv:2507.20255v1` (Theorem 2 / Lemma 1 / Appendix B integration bounds and cutoff parameter,
  Proposition 3 additive `p_a g_min` term, and Appendix E leading `1 -` in the Rayleigh-faded
  gain CDF) are amended in the formalization and accompanied by compiling counterexamples in
  `## Formalization Notes`.
- **Empirical / numerical plots and SGP4 comparisons**: Finite-difference approximations (`Δν`,
  `Δτ`), SGP4/TLE orbital simulations, and numerical plot evaluations in Figures 2–7 and
  Tables II–III (model classification in Table I) are empirical simulations outside the
  mathematical theorem scope; the Starlink system parameters from Table II are formalized and
  jointly verified to satisfy all standing hypotheses in `starlink_joint_nonvacuity`.

## Module Map

Root barrel: `Papers/arxiv-2507.20255.lean` (re-exports all nine modules below).

| Module | Source Coverage (`main.tex`, `arXiv:2507.20255v1`) | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2507.20255/Defs.lean` | Sections I–IV (`135–399, 662–706`) | Spherical basis (`localSphericalMatrix`), LEO orbit/cap geometry (`visibleCap`, `elevationDistance`, `maxCentralAngle`), propagation functions (`channelGain`, `propDelay`, `directionAngle`, `dopplerShift`), arc-length kernels (`capArcLength`, `capArcLengthCosDeriv`). |
| `Papers/arxiv-2507.20255/PointProcess.lean` | Sections IV–V (`313–647`) | NBPP measures (`polarAngleMeasure`, `azimuthMeasure`, `directionMarkMeasure`, `nbppMeasure`), cap probability (`capProb`, `satSuccessProb`, `availabilityProb`), conditional laws/PDFs (`visibleSatMeasure`, `visibleGainLaw`, `visibleDelayLaw`, `visibleDopplerLaw`), global spread (`avgChannelGainSq`, `rmsDelaySpread`, `rmsDopplerSpread`, `channelSpreadFactor`). |
| `Papers/arxiv-2507.20255/ConstellationGeometry.lean` | Sections I–III, Appendix A (`135–307, 662–694`) | Local spherical frame orthonormality, orbit velocity tangency, central-angle and elevation-distance equivalence, visible-cap support, `Proposition 1`, `Proposition 2`, `Theorem 1`. |
| `Papers/arxiv-2507.20255/CapProbability.lean` | Section IV-A, IV-B, Appendix B (`313–403, 697–719`) | NBPP probability measures, orbital argument-of-latitude pushforward, repaired `Theorem 2`, binomial visible counts, repaired `Lemma 1` (`hasDerivAt_capProb_cos`), Discrepancy 1 counterexamples (`capProb_ne_unedited_paper_formula`, `capProbCosDeriv_ne_unedited_paper_formula`). |
| `Papers/arxiv-2507.20255/SignalDistributions.lean` | Section IV-B, Appendix C (`366–473, 720–725`) | `Theorem 3`, `Theorem 4`, `Theorem 5`, ascending/descending Doppler symmetries, `Corollary 1`. |
| `Papers/arxiv-2507.20255/ChannelModel.lean` | Section V (`475–501`) | Uniform CCU priority permutations (`ccuPermMeasure`, `channelModelMeasure`), `ccuIndicator`, `chosenSatellite`, CCU exchangeability (`map_cond_channelModelMeasure_chosenSatellite`), `Definition 2`: `spreadingFunctional` and `ltvChannelOp`. |
| `Papers/arxiv-2507.20255/ChannelJointDensity.lean` | Appendix D (`518, 779`) | Unconditional 2D Lebesgue `HasPDF` (`hasPDF_visibleDelayDopplerCond`) via smooth Jacobian critical-locus slice finiteness and Besicovitch covering, `jointDelayDopplerCondPDF`, compact box support (`jointDelayDopplerCondPDF_ae_zero_of_notMem`). |
| `Papers/arxiv-2507.20255/ChannelScattering.lean` | Section V-B, Appendix D, Appendix E Part 2 (`515–633, 761–811`) | `scatteringFunction`, `Theorem 6`: `IsCorrelationWSSUS`, `isCorrelationWSSUS_satelliteChannel`, `IsCorrelationWSSUS.schwartz`, `IsCorrelationWSSUS.ltvWaveformCorr`; `normalizedScatteringMeasure`, `isProbabilityMeasure_normalizedScatteringMeasure`, normalized scattering moment identities; Rayleigh-faded scattering invariance (`rayleigh_isCorrelationWSSUS`). |
| `Papers/arxiv-2507.20255/ChannelSpread.lean` | Section V-C, Appendix E Part 1 (`584–647, 784–825`) | Global channel spread identities (`meanDoppler_eq_zero`), repaired `Proposition 3` (`avgChannelGainSq_eq_integral_capProb`, `pathLossDB_eq_integral_capProb`), `map_sq_rayleighMeasure_half`, repaired `Appendix E` Rayleigh-faded gain CDF (`cdf_rayleighFadedGainLaw_eq`), Remark 1 shadowing reductions, Discrepancies 2 & 3 counterexamples, Starlink non-vacuity (`starlink_joint_nonvacuity`). |
