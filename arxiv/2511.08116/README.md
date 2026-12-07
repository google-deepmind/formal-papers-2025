# A diffusion model of surface soil pollution based on planar finite-velocity stochastic motion with random lifetime (`arXiv:2511.08116v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies found when formalizing Alexander D. Kolesnik, *"A diffusion model of surface soil pollution based on planar finite-velocity stochastic motion with random lifetime"* (`arXiv:2511.08116v1`, `RandomLifetime.tex`).

### 1. Prefactor, Lower Parameters, and Non-Integer Condition in Theorem 2 (`RandomLifetime.tex`, Section 5, lines 398–459)

- **Source location**: Section 5, Theorem 2 (`\label{eq3.0}`, lines 407–416) and the cited Laplace transform formula (`\cite[item 2.3.7, formula 3]{pbm2}`, lines 429–435) in `arXiv:2511.08116v1`.
- **Note**:
  1. In the third term inside the bracket of `(\ref{eq3.0})` (line 413), the prefactor is printed as $2^{2-\alpha-k}$ instead of $2$ (arising from $2^{2-\alpha-k} \cdot 2^{\alpha+k-1} = 2$ when combining the binomial/power factor in the Laplace integral).
  2. In the third generalized hypergeometric function ${}_1F_2$ of `(\ref{eq3.0})` (line 414), the two lower parameters are printed as $-\frac{\alpha+k-3}{2}$ and $-\frac{2\alpha+k+1}{4}$ instead of $-\frac{\alpha+k-2}{2}$ and $-\frac{\alpha+k-3}{2}$.
  3. The series expansion `(\ref{eq3.0})` splits the Laplace integral into two Gamma/Beta terms whose arguments $-\frac{\alpha+k-1}{2}$ and $-\frac{\alpha+k}{2}$ (and the lower parameters of the three ${}_1F_2$ series) hit nonpositive-integer poles whenever $\alpha \in \mathbb{N}$ (including at $\alpha = 5$, which is evaluated numerically in Table 2 via the integral `(\ref{PollutionDensity2})`). The series representation therefore requires $\alpha \notin \mathbb{N}$ in addition to $\alpha > 2$.
- **Lean counterexample**: `Papers.arxiv_2511_08116.asPrintedLightParticleFormula_ne_integral_at_five_halves` in [`LightParticle.lean`](Papers/arxiv_2511_08116/LightParticle.lean) proves that at the admissible parameter point $\lambda = 1/10000$, $\mu = 1$, $c = 1$, $\alpha = 5/2 > 2$ ($\alpha \notin \mathbb{N}$), and any $x \in \mathbb{R}^2$ with $\lVert x \rVert = 1/10$, the as-printed series `asPrintedLightParticleSeries` is strictly unequal to the defining integral `lightParticleDensity`.
- **Amended formalization**:
  - `Papers.arxiv_2511_08116.integral_rpow_mul_exp_neg_mul_rpow_sub_sq` in [`PBMLaplaceIntegral.lean`](Papers/arxiv_2511_08116/PBMLaplaceIntegral.lean) proves the corrected Laplace integral identity for all $\alpha \notin \mathbb{Z}$, $p > 0$, $a > 0$.
  - `Papers.arxiv_2511_08116.lightParticleDensity_eq_hypergeometric1F2Series` in [`LightParticle.lean`](Papers/arxiv_2511_08116/LightParticle.lean) proves Theorem 2 with the corrected prefactor $2$, lower parameters $-\frac{\alpha+k-2}{2}$ and $-\frac{\alpha+k-3}{2}$, and hypothesis $\alpha \notin \mathbb{Z}$ (equivalently $\alpha \notin \mathbb{N}$ for $\alpha > 2$).

### 2. Column-Header Typo in Table 1 (`RandomLifetime.tex`, Section 4, line 308)

- **Source location**: Section 4, Table 1 (`RandomLifetime.tex`, line 308) in `arXiv:2511.08116v1`.
- **Note**: Table 1 tabulates the heavy-particle stationary density (`\ref{eq2.0}`), whose notation in Section 4 is $p_h(\mathbf{x})$, but the header of the right-hand column prints $p_l(\mathbf{x})$ (the notation introduced later in Section 5 for the light-particle density).

## Source & Attribution

- **Title**: *A diffusion model of surface soil pollution based on planar finite-velocity stochastic motion with random lifetime*
- **Author(s)**: Alexander D. Kolesnik
- **Copyright**: Copyright © 2025 Alexander D. Kolesnik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.08116 (`arXiv:2511.08116v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the main analytical definitions, integral representations, and series theorems of Sections 2–6 of `arXiv:2511.08116v1` (`RandomLifetime.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**: The planar Markov random flight disk geometry, absolutely continuous transition density, and open-disk total mass (`Section 2`); the general stationary pollution density integral (`Section 3`); the heavy-particle exponential-lifetime model and MacDonald-function series (`Theorem 1`, `Section 4`); a complete self-contained proof of the cited Prudnikov–Brychkov–Marichev Laplace integral involving `${}_1F_2` and the light-particle gamma-lifetime model and `${}_1F_2` series (`Theorem 2`, `Section 5`); and the circular von Mises directional density of `Section 6`.
- **Outside scope**:
  - The generalized-function singular Dirac-delta distribution component $p^{(s)}(\mathbf{x}, t)$ concentrated on the boundary circle $S_{ct}$ in `(\ref{3.1.9})` (`Section 2`).
  - The formal $(n+1)$-fold space-time convolution series `(\ref{ADFgauss6})` and `(\ref{PollutionDensityAsym})` of singular distributions in `Section 6` (which the paper notes are analytically impracticable).
  - Numerical table evaluations and plots (`Table 1`, `Table 2`, and `Figure 1`), which illustrate numerical values rather than stating symbolic theorems.
- **Discrepancies**: Minor formula discrepancies in Section 5 (`Theorem 2` and the cited Laplace integral formula) and a column-header typo in `Table 1` are documented with a Lean counterexample and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

All public declarations live in `namespace Papers.arxiv_2511_08116` and use canonical `Mathlib`, `TauCeti`, and `PaperLib` types (`EuclideanSpace ℝ (Fin 2)`, `ProbabilityTheory.exponentialPDFReal`, `ProbabilityTheory.gammaPDFReal`, `ProbabilityTheory.beta`, `TauCeti.Probability.vonMisesPDFReal`, `Real.besselI`, `Real.besselK`).

| Source Section (`RandomLifetime.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Planar Markov random flight | [`RandomFlight.lean`](Papers/arxiv_2511_08116/RandomFlight.lean) | `closedFlightDisk`, `openFlightDisk`, `flightBoundaryCircle`, `symmetricFlightACDensity`, `integral_symmetricFlightACDensity_eq_one_sub_exp` |
| Section 3: General pollution model | [`RandomFlight.lean`](Papers/arxiv_2511_08116/RandomFlight.lean) | `generalPollutionDensity`, `generalPollutionDensity_radial`, `generalPollutionDensity_eq_integral_Ioi_zero` |
| Section 4: Heavy-particle model (`\label{LifetimeDensity1}`, `Theorem 1` / `\label{eq2.0}`) | [`HeavyParticle.lean`](Papers/arxiv_2511_08116/HeavyParticle.lean) | `heavyLifetimeDensity`, `heavyLifetimeDensity_eq_exponentialPDFReal`, `heavyParticleDensity`, `heavyParticleSeries`, `heavyParticleDensity_eq_besselKSeries`, `heavyParticleDensity_pos`, `heavyParticleDensity_anti_norm` |
| Section 5: Generalized hypergeometric `${}_1F_2` & Prudnikov–Brychkov–Marichev Laplace integral (`\cite[item 2.3.7, formula 3]{pbm2}`) | [`PBMHypergeometric.lean`](Papers/arxiv_2511_08116/PBMHypergeometric.lean), [`PBMUnitIntegral.lean`](Papers/arxiv_2511_08116/PBMUnitIntegral.lean), [`PBMUnitBaseCases.lean`](Papers/arxiv_2511_08116/PBMUnitBaseCases.lean), [`PBMLaplaceIntegral.lean`](Papers/arxiv_2511_08116/PBMLaplaceIntegral.lean) | `generalizedHypergeometric1F2`, `summable_generalizedHypergeometric1F2`, `hasDerivAt_1F2_quad`, `integral_Ioi_one_rpow_mul_exp_neg_of_unit`, `integral_rpow_mul_exp_neg_mul_rpow_sub_sq` |
| Section 5: Light-particle model (`\label{LifetimeDensity2}`, `Theorem 2` / `\label{eq3.0}`) | [`LightParticle.lean`](Papers/arxiv_2511_08116/LightParticle.lean) | `lightLifetimeDensity`, `lightLifetimeDensity_eq_gammaPDFReal`, `lightLifetimeDensity_le_at_mode`, `lightParticleDensity`, `lightParticleSeries`, `lightParticleDensity_eq_hypergeometric1F2Series`, `lightParticleDensity_pos`, `asPrintedLightParticleFormula_ne_integral_at_five_halves` |
| Section 6: Asymmetric motion model | [`AsymmetricFlight.lean`](Papers/arxiv_2511_08116/AsymmetricFlight.lean) | `vonMisesAngularDensity`, `vonMisesAngularDensity_eq_vonMisesPDFReal`, `vonMisesAngularDensity_pos`, `vonMisesAngularDensity_add_two_pi`, `integral_vonMisesAngularDensity` |
