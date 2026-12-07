# Formalization of `arXiv:2501.09199`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Andrei Martínez-Finkelshtein and Evgenii A. Rakhmanov,
*"Weighted equilibrium and the flow of derivatives of polynomials"*, `arXiv:2501.09199` (2025).

## Scope

Every compiled definition, characterization, lemma, equation, and theorem of
`main.tex` is formalized in `namespace Papers.arxiv_2501_09199`
(entry point: `Papers/arxiv_2501_09199.lean`) and proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

All compiled statements in `main.tex` hold verbatim (`## Formalization Notes`: `None.`). Minor index and
algebraic display typos confined to the informal proof text of `Lemma \ref{lem_lowerestimateArcsin}`
(`main.tex:393, 415, 420, 423, 436–439`) do not affect any theorem or lemma statement and are
resolved directly in `ContourEstimate.lean`.

## Formalization Notes

All compiled theorem, lemma, characterization, and display equation statements in
`main.tex` (`arXiv:2501.09199`, *Weighted equilibrium and the
flow of derivatives of polynomials*, Andrei Martínez-Finkelshtein and Evgenii A. Rakhmanov, 2025)
hold as stated and are formalized under standard Lean axioms in `Papers/arxiv_2501_09199/`.

## Source & Attribution

- **Title**: *Weighted equilibrium and the flow of derivatives of polynomials*
- **Author(s)**: Andrei Martinez-Finkelshtein, Evgenii A. Rakhmanov
- **Copyright**: Copyright © 2025 Andrei Martinez-Finkelshtein, Evgenii A. Rakhmanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.09199 (`arXiv:2501.09199v2`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2501_09199.lean`: public root module exporting all 13 paper submodules.
- `Papers/arxiv_2501_09199/Defs.lean`: core notation (`deltaSet`, `IsMassSupported`,
  `IsZeroCapacity`, `cConst`, `valueMExpr`, `phiField`, `muTDensity`, `muTMeasure`,
  `IsAdmissibleField`, `IsContinuousField`, `shiftedLogKernel`, `HasFiniteLogEnergyOnIcc`,
  `realIteratedDerivMeasure`).
- `Papers/arxiv_2501_09199/PotentialEnergy.lean`: shifted logarithmic energy on `[-1, 1]`,
  Frullani–Gaussian strict positive definiteness for finite-energy measures, energy-to-capacity
  positivity, and monotone Lipschitz infimal convolution for lower semicontinuous fields.
- `Papers/arxiv_2501_09199/CapacityBridge.lean`: Fekete points capacity-to-energy theorem,
  Egorov compact sub-measure exhaustion, Maria continuity theorem, and upper-semicontinuous
  regularization helpers.
- `Papers/arxiv_2501_09199/PotentialBarriers.lean`: continuity of potentials restricted to the
  support, Evans barriers for countable unions of compact zero-capacity sets, and subharmonic
  disk-average maximum principles on slit disks `ball 0 R \ S`.
- `Papers/arxiv_2501_09199/WeightedEnergy.lean`: weighted energy functional
  `I_φ(μ) = E(μ) + 2 ∫ φ dμ`, lower semicontinuity under weak-* convergence on `[-1, 1]`,
  uniform mass-supported tightness, and finite-energy admissibility.
- `Papers/arxiv_2501_09199/WeightedEquilibrium.lean`: existence and uniqueness of the weighted
  equilibrium measure `weightedEquilibriumMeasure`, equilibrium constant `eqConstant`, and
  quasi-everywhere lower variational bound `qe_eqConstant_le_extLogPotential_add_field`.
- `Papers/arxiv_2501_09199/FrostmanEverywhere.lean`: Joukowsky slit barrier regularity extending
  the Frostman inequality everywhere on `[-1, 1]` (`\eqref{eqCondition}`) and continuity of
  `logPotential (weightedEquilibriumMeasure τ φ)` for continuous fields.
- `Papers/arxiv_2501_09199/DominationUniqueness.lean`: Maria–de la Vallée Poussin domination
  principle (`eq_of_logPotential_le_of_compl_deltaSet`) via upper half-plane Cauchy/Herglotz
  transforms and Fatou–Lebesgue arguments.
- `Papers/arxiv_2501_09199/EquilibriumUniqueness.lean`: quasi-everywhere characterization
  `eq_weightedEquilibriumMeasure_of_qe_le` (`\eqref{charact1a}`) and max-min formula
  `eqConstant_eq_sSup_sInf` (`\eqref{eqConstant}`).
- `Papers/arxiv_2501_09199/ArcsinePotential.lean`: explicit contour/Poisson evaluation of
  `logPotential (muTMeasure t)`, variational equality on `[-√(1 - t²), √(1 - t²)]` and strict
  inequality off it, and the exterior Dirichlet problem `intervalDirichletSol` on `ℂ \ [a, b]`.
- `Papers/arxiv_2501_09199/ArcsineEquilibrium.lean`: identification `identifyEquilibrium_muT`
  (`Lemma \ref{lemma:identifyequil}`), harmonic constancy proof of
  `eqConstant_eq_intervalDirichletSol_infty_add_log_cap` (`\eqref{identityM}`), and closed-form
  value `eqConstant_phiField_eq` (`\eqref{valueM}`).
- `Papers/arxiv_2501_09199/ContourEstimate.lean`: Cauchy integral representation for iterated
  polynomial derivatives, binomial entropy asymptotics, contour lower estimate
  `lowerEstimate_qe_deltaSet` (`Lemma \ref{lem_lowerestimate}`), and Bernstein ellipse
  optimization `lowerEstimate_arcsine` (`Lemma \ref{lem_lowerestimateArcsin}`).
- `Papers/arxiv_2501_09199/MainTheorem.lean`: weak-* convergence `mainthm0`
  (`Theorem \ref{mainthm0}`, `\eqref{eqArcsine}`) and joint non-vacuity witness
  `exists_mainthm0_witness` on Chebyshev polynomials.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2501_09199`) | Module |
|:--- |:--- |:--- |
| `\eqref{def:QN}`, `\eqref{eq:defSigmaNK}` | `Polynomial.normalizedIteratedDeriv`, `realIteratedDerivMeasure` | `PaperLib` / `Defs` |
| `\eqref{arcsined}` | `ProbabilityTheory.equilibriumArcsineMeasure`, `muTMeasure_zero` | `PaperLib` / `Defs` |
| `\eqref{eqArcsine}` | `muTDensity`, `muTMeasure` | `Defs` |
| `\eqref{def:Potential}` | `logPotential`, `extLogPotential` | `PaperLib` |
| `\eqref{phi}` | `phiField`, `isContinuousField_phiField` | `Defs` |
| `\eqref{defc}` | `cConst`, `cConst_eq_neg_binEntropy` | `Defs` |
| `\eqref{eqCondition}` | `eqConstant_le_extLogPotential_add_field_on_deltaSet`, `extLogPotential_weightedEquilibrium_add_field_eq_on_support` | `FrostmanEverywhere` |
| `\eqref{eqConstant}` | `eqConstant_eq_sSup_sInf` | `EquilibriumUniqueness` |
| `\eqref{charact1a}` | `eq_weightedEquilibriumMeasure_of_qe_le` | `EquilibriumUniqueness` |
| `Lemma \ref{lemma:identifyequil}` | `identifyEquilibrium_muT` | `ArcsineEquilibrium` |
| `Lemma` (`\eqref{identityM}`, `\eqref{valueM}`) | `eqConstant_eq_intervalDirichletSol_infty_add_log_cap`, `eqConstant_phiField_eq` | `ArcsineEquilibrium` |
| `\eqref{inverseZhuk}`, `\eqref{equilPot}` | `Complex.invJoukowsky`, `logPotential_equilibriumArcsineMeasure_of_notMem_Icc` | `PaperLib` |
| `Lemma \ref{lem_lowerestimate}` (`\eqref{eq:estimate}`) | `lowerEstimate_of_interior`, `lowerEstimate_on_deltaSet`, `lowerEstimate_qe_deltaSet` | `ContourEstimate` |
| `Lemma \ref{lem_lowerestimateArcsin}` (`\eqref{eq:newbound}`) | `lowerEstimate_arcsine_on_deltaSet`, `lowerEstimate_arcsine` | `ContourEstimate` |
| `Theorem \ref{mainthm0}` | `mainthm0`, `exists_mainthm0_witness` | `MainTheorem` |
