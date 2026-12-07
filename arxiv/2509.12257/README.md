# Behavioral-Feedback SIR Epidemic Model: Analysis and Control

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Behavioral-feedback SIR epidemic model: analysis and control* (`arXiv:2509.12257v1`) by Martina Alutto, Leonardo Cianfanelli, Giacomo Como, Fabio Fagnani, and Francesca Parise.

## Source & Attribution

- **Title**: *Behavioral-feedback SIR epidemic model: analysis and control*
- **Author(s)**: Martina Alutto, Leonardo Cianfanelli, Giacomo Como, Fabio Fagnani, Francesca Parise
- **Copyright**: Copyright © 2025 Martina Alutto, Leonardo Cianfanelli, Giacomo Como, Fabio Fagnani, Francesca Parise (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.12257 (`arXiv:2509.12257v1`); arXiv q-bio.PE, cs.SY, eess.SY, math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, remarks, sensitivity/Hamilton–Jacobi–Bellman arguments, and appendix proofs in `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`) are formalized in `namespace Papers.arxiv_2509_12257`. Figure 1 (`phase.eps`) is a numerical phase-portrait illustration on the simplex; its geometric state-space partition into $\mathcal{D}_{\bar{y}}^-$, $\mathcal{D}_{\bar{y}}^+$, and the critical curve $\Gamma$ is formalized in full generality in `ThresholdGeometry.lean` and `Threshold.lean`, and jointly inhabited on a concrete parameter regime in `SensitivityHJB.lean`.

## Formalization Notes

None.

## Module Map

| Module | Paper Section(s) | Main Formalized Content |
| :--- | :--- | :--- |
| `Papers/arxiv_2509_12257/Model.lean` | Sections 2.1–2.2 | Simplex `simplexΔ`, reduced state sets `stateSetS` and `stateSetSPos`, bijection `stateEquivSimplex`, 3D/2D BF-SIR vector fields (`\eqref{eq:bf-sir-model}`–`\eqref{eq:bf-sir-model-r}`), effective reproduction number `reproNum` and partial derivatives (`\eqref{partialR_x}`–`\eqref{partialR_y}`), and feedback gain `rho` (`\eqref{rho}`). |
| `Papers/arxiv_2509_12257/WellPosedness.lean` | Section 2.1 | Global forward existence, uniqueness, monotonicity, positivity, and asymptotic extinction in 2D and 3D (Lemma 1). |
| `Papers/arxiv_2509_12257/Unimodality.lean` | Section 2.2 | Subcritical reproduction-number barrier and infection-curve unimodality (Proposition 1). |
| `Papers/arxiv_2509_12257/Invariant.lean` | Section 2.3 | Integrating exponent `gFn` (`\eqref{eq:g}`), invariant `psiFn` (`\eqref{psi}`), PDE characterizations on $\mathcal{S}_+$ (`\eqref{Psi_partial}`), and constancy along solutions (Proposition 2). |
| `Papers/arxiv_2509_12257/PeakCurve.lean` | Section 2.4 | Force-of-infection map `forceRate`/`forceInv`, critical curves `xTildeGamma` and `xTilde` (Lemma 2, `\eqref{x_2}`), peak threshold `peakUpperY` (`\eqref{ya}`), and forward peak curve `peakPhi` (`\eqref{phi}`). |
| `Papers/arxiv_2509_12257/PeakInfection.lean` | Section 2.4 | Inverse peak curve `peakPhiInv`, closed-form infection peak (Proposition 3, and Remark 1, `\eqref{y-max}`), and range of `psiFn` on supercritical states. |
| `Papers/arxiv_2509_12257/ThresholdGeometry.lean` | Section 3 | Sub-threshold set `belowThresholdD` (`\eqref{D}`), subcritical positive invariance when $R(1 - \bar{y}, \bar{y}) \le 1$, critical curve `gammaCurve` ($\Gamma$), disjoint partition `regionMinus` ($\mathcal{D}_{\bar{y}}^-$) and `regionPlus` ($\mathcal{D}_{\bar{y}}^+$), positive invariance of $\mathcal{D}_{\bar{y}}^-$ (Lemma 4), and threshold crossing from $\mathcal{D}_{\bar{y}}^+$ (Lemma 5). |
| `Papers/arxiv_2509_12257/ThresholdSlice.lean` | Section 3 | Threshold slice `thetaFn` (`\eqref{eq:theta}`), $C^1$ inverse `thetaInv`, open domain `omegaPlus`, and smooth extension `hitExt` with exact partial derivatives. |
| `Papers/arxiv_2509_12257/Threshold.lean` | Section 3 | First hitting time `firstHitTime` and $C^1$ hitting susceptible map `hitSusceptible` with exact sensitivity derivatives (Lemma 6, `\eqref{hyp-h-1}`–`\eqref{eq:hy}`). |
| `Papers/arxiv_2509_12257/ControlledODE.lean` | Section 4 & Appendix | Admissible piecewise continuous controls `IsPiecewiseContinuousControl`, controlled BF-SIR vector field `controlledBFSIRField` (`\eqref{control-system}`), and piecewise-$C^1$ controlled trajectory predicates and constructors. |
| `Papers/arxiv_2509_12257/ControlledWellPosedness.lean` | Section 4 & Appendix | Global existence and partition-independent uniqueness of piecewise-$C^1$ controlled trajectories on `stateSetS` (Lemma 7, and Appendix), plus infinite-horizon $L^1$ control cost `controlCost`. |
| `Papers/arxiv_2509_12257/FeedbackPolicy.lean` | Section 4 | Admissible control set `admissibleControls`, value function `optimalValue` (`\eqref{control-problem}`), filling-the-box feedback law `feedbackMu` (`\eqref{eq:mu}`), closed-loop trajectory `feedbackTraj` and control `feedbackControl` (`\eqref{feedback}`), and admissibility. |
| `Papers/arxiv_2509_12257/FeedbackUniqueness.lean` | Section 4 | Closed-loop uniqueness of `feedbackTraj` and `feedbackControl` on `belowThresholdD`. |
| `Papers/arxiv_2509_12257/FeedbackCost.lean` | Section 4 | Exact integral cost representation `jStar` on $\mathcal{D}_{\bar{y}}^-$ and $\mathcal{D}_{\bar{y}}^+$ (Proposition 4, `\eqref{Ju*}`). |
| `Papers/arxiv_2509_12257/Sensitivity.lean` | Section 4 | Smooth extension `jExt`, directional and partial derivatives of `jStar` on $\mathcal{D}_{\bar{y}}^+$ (Proposition 5), and sensitivity bounds (`\eqref{eq:jy-1}`–`\eqref{eq:jy-2}`). |
| `Papers/arxiv_2509_12257/HJBEquation.lean` | Section 4 | Differentiability of `jStar` and Hamilton–Jacobi–Bellman optimality equation on $\mathcal{D}_{\bar{y}} \setminus (\Gamma \cup \{y = 0\})$. |
| `Papers/arxiv_2509_12257/SensitivityHJB.lean` | Section 4 | Non-differentiability of `jStar` at every point of $\Gamma$, and concrete intended-domain parameter witness `intended_domain_witness`. |
