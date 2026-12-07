# Ensemble-Based Estimation of Alzheimer's Disease Incidence from Dynamic Population Reconstructions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical models, algorithms, and theorems from Giulia Bertaglia, Elisa Iacomini, and Alex Viguerie, *Ensemble-Based Estimation of Alzheimer's Disease Incidence from Dynamic Population Reconstructions* (`arXiv:2507.20179v1`).

## Source & Attribution

- **Title**: *Ensemble-Based Estimation of Alzheimer's Disease Incidence from Dynamic Population Reconstructions*
- **Author(s)**: Giulia Bertaglia, Elisa Iacomini, Alex Viguerie
- **Copyright**: Copyright © 2025 Giulia Bertaglia, Elisa Iacomini, Alex Viguerie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.20179 (`arXiv:2507.20179v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. The formalization covers the continuous age-structured McKendrick–von Foerster demographic PDE with immigration, census age-bin ensemble initialization and forward mortality operator, the perturbed-observation Ensemble Kalman Inversion (EKI) recursion and its filter/subspace properties, the Weibull onset-to-death hazard and convolutional back-calculation operator with its causal Volterra block-lower-triangular structure, the spatial-Laplacian Tikhonov regularization and unique global minimizer theorem (including augmented least-squares equivalence), and the coupled two-stage ensemble incidence pipeline with the 2020 COVID-19 mortality adjustment. Empirical numerical tables and figures computed from CDC WONDER and U.S. Census datasets in Section 4 and Appendix A are out of scope, while the underlying mathematical definitions (such as `incidenceDensity` and `covidAdjustedDeaths`) are formalized and verified on concrete non-degenerate witnesses.

## Module Overview

- `Papers/arxiv_2507_20179.lean`: Top-level umbrella importing all modules below.
- `Papers/arxiv_2507_20179/DemographicModel.lean` (Section 2, Eq. `(1)`): Characteristic cumulative hazard, survival factor, Duhamel propagator, and closed-form two-cohort solution `demographicSol` with continuity and strict positivity.
- `Papers/arxiv_2507_20179/DemographicPDE.lean` (Section 2, Eq. `(1)`): Classical PDE solution predicate `IsDemographicPDESol`, global uniqueness, $C^1$ existence under corner compatibility at $(0, t_0)$, and concrete smooth positive benchmark instantiation.
- `Papers/arxiv_2507_20179/DemographicEnsemble.lean` (Section 2): Census age-bin mesh consistency `IsEnsembleBinConsistent`, zero-mean intra-bin ensemble perturbations, and the PDE forward mortality count operator `predictedBinDeaths`.
- `Papers/arxiv_2507_20179/EnsembleKalman.lean` (Section 2.1, Algorithm 1): Empirical cross-covariance, regularized innovation covariance invertibility, Kalman gain, sequential trajectory `ekiTrajectory`, posterior `ekiPosterior`, and multivariate Gaussian perturbation realization `IsEkiGaussianPerturbation`.
- `Papers/arxiv_2507_20179/EnsembleKalmanProperties.lean` (Section 2.1, Algorithm 1): Empirical ensemble mean update, exact affine Kalman filter equivalence, Iglesias–Law–Stuart prior affine/linear subspace invariance, and coupled two-step nonlinear witness.
- `Papers/arxiv_2507_20179/BackCalculation.lean` (Section 3, Eqs. `(2)`–`(7)`): Weibull onset-to-death density and increasing post-onset hazard for $k > 1$, continuous incidence density $u(a,t)\,\lambda(a,t)$, cohort convolutional death density $d(a,t)$, piecewise-constant basis expansion, and rectangular forward matrix equivalence $A\boldsymbol{\lambda} = \mathbf{d}$.
- `Papers/arxiv_2507_20179/VolterraBlockSystem.lean` (Section 3, Eq. `(8)`): Year-major chronological reindexing and causal block-lower-triangular Volterra decomposition $\boldsymbol{\Gamma}_{j-s}\boldsymbol{U}_s$ on a uniform annual cohort mesh.
- `Papers/arxiv_2507_20179/TikhonovRegularization.lean` (Section 3, Eqs. `(9)`–`(16)`, Theorem 3.1): Tikhonov-regularized inverse problem, closed-form unique global minimizer $\boldsymbol{\lambda}^* = (A^\top A + \beta R^\top R)^{-1} A^\top \mathbf{d}$, augmented least-squares equivalence, and Cholesky/Kronecker discrete Dirichlet Laplacian penalty $R = I \otimes C$.
- `Papers/arxiv_2507_20179/IncidencePipeline.lean` (Section 3 line 177; Section 4 line 308, line 413): 2020 COVID-19 15% mortality reduction factor, coupled two-stage ensemble incidence reconstruction, and concrete discrete-Laplacian Tikhonov witness.
