# Formalization of `arXiv:2512.24367v2`: *Limit theorems for the distance between two random points in $l_p^n$-balls*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the central limit theorems, Schechtman–Zinn representations, large
deviation principles, and asymptotic moment expansions from David Alonso-Gutiérrez, Javier Martín
Goñi, and Joscha Prochno, *Limit theorems for the distance between two random points in $l_p^n$-balls*
(`arXiv:2512.24367v2`, compiled source `20261026_distance.tex`).

## Source & Attribution

- **Title**: *Limit theorems for the distance between two random points in $l_p^n$-balls*
- **Author(s)**: David Alonso-Gutiérrez, Javier Martín Goñi, Joscha Prochno
- **Copyright**: Copyright © 2026 David Alonso-Gutiérrez, Javier Martín Goñi, Joscha Prochno
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.24367 (`arXiv:2512.24367v2`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Formalization Scope

Every compiled definition, lemma, proposition, and theorem in `arXiv:2512.24367v2`
(`20261026_distance.tex`) is formalized faithfully with zero `sorry`s under standard Lean axioms,
and all standing hypotheses across $2 \le p < \infty$, $1 \le p < 2$, and $p = \infty$ are jointly
inhabited by `standing_hypotheses_nonvacuous_lp`, `standing_hypotheses_nonvacuous_lp_less_two`, and
`standing_hypotheses_nonvacuous_cube` in [`NonVacuity.lean`](Papers/arxiv_2512_24367/NonVacuity.lean):

- **Section 1 & 2 (`Defs.lean`, `GeneralizedGaussian.lean`, `SchechtmanZinn.lean`,
  `Preliminaries.lean`, `StretchedExpLDP.lean`)**: $l_p^n$ and $l_\infty^n$ norms, balls, spheres,
  cone probability measures $\mu_p^n$, uniform ball and cube/cube-boundary measures, unit-scale
  ($e^{-|x|^p}$) and scaled ($e^{-|x|^p / p}$) $p$-generalized Gaussian laws with scaling bridge,
  Schechtman–Zinn independence and sphere/ball representations (`Lem:SchAndZinn`), multivariate
  delta method (`DeltaMethod`), Cramér LDPs, stretched-exponential Cramér LDP (`LemGRR`),
  exponential equivalence (`LemExponentialEquivalence`), contraction principle
  (`LemContractionPrinciple`), and independent product LDP.
- **Section 3 (`HypersphereCDF.lean`, `HypersphereMoments.lean`, `HypersphereCLT.lean`)**:
  rotational invariance and exact Beta/trigonometric distance CDF (`lem:DistribDistSphere`), exact
  expectation and second-order $+ O(1/n^2)$ Stirling expansion (`Lem:ExpectedValueHypersphere`),
  exact variance and $2n\,\mathrm{Var} \to 1$ (`Lem:VarianceHypersphere`), Scheffé uniform
  convergence (`UniformIntegrabTheorem`), and Hammersley's uncentered and standardized sphere CLTs
  (`Thm:CLThypersphere`).
- **Section 4 (`LpBallCLT.lean`, `LpBallCLTRepair5D.lean`, `LpBallCLTRepair.lean`,
  `LpBallCLTRepairBall.lean`, `CubeCLT.lean`)**: five-dimensional multivariate CLT and delta method
  for Theorem `Thm:CLTforlpballs` ($1 \le p < \infty$, exact limiting variance $\sigma_p^2$ on both
  $\partial B_p^{n+1}$ and $B_p^{n+1}$), cube-to-boundary coupling with sharp $8/(n+1)$ bound
  (`LemCubeCoupling`), and solid/boundary cube CLTs (`Thm:CLTforCube`).
- **Section 5 (`LpBallExpEquiv.lean`, `LpBallLDP.lean`, `CubeLDP.lean`)**: 5D empirical-mean Cramér
  LDP and subspace restriction to $\mathcal{E}$, boundary and solid-ball contraction LDPs with
  good rate functions $I_p$ and $I_p^B$ for $2 \le p < \infty$ (`ThmLDPpgeq2`), and both solid-cube
  and boundary-cube LDPs for $p = \infty$ (`ThmLDPBoundaryCube`).
- **Section 6 (`LpLessTwoLDP.lean`)**: stretched-exponential tail asymptotics (`LemStretchedTail`)
  and boundary/solid-ball LDPs at speed $n^{p/2}$ with good rate function $I_p$ for $1 \le p < 2$
  (`ThmLDPpless2`).

## Module Map

All formalizations reside in `namespace Papers.arxiv_2512_24367` and are re-exported by
[`Papers/arxiv_2512_24367.lean`](Papers/arxiv_2512_24367/):

- [`Defs.lean`](Papers/arxiv_2512_24367/Defs.lean) — Core definitions and API: norms, balls, spheres, cone and uniform
  measures, $p$-generalized Gaussian laws, Gamma moment ratios (`momentRatio`), CLT mean/variance
  (`cltMean`, `cltVariance`), normalized distances (`normDist`, `linfNormDist`), asymptotic
  equivalence in distribution (`AsympEquivInDist`), and LDP rate functions (`lpBoundaryRate5`,
  `radialPowerRate`, `lpBallRate5`, `lpLessTwoRate`, `cubeRate`).
- [`GeneralizedGaussian.lean`](Papers/arxiv_2512_24367/GeneralizedGaussian.lean) — Normalization, probability measure
  instances, scaling bridge (`genGaussianV2Measure_map_mul`), absolute and odd moments, Gamma-ratio
  identities, `cltVariance` positivity and evaluation at $p = 2$, exponential integrability, and
  5D joint CGF representation (`lpJointCgf5_eq_integral`).
- [`SchechtmanZinn.lean`](Papers/arxiv_2512_24367/SchechtmanZinn.lean) — Lebesgue volume positivity/finiteness of $B_p^n$,
  cone-measure sector identity (`coneMeasure_eq_volume_coneSector_div`), polar/cone disintegration
  (`lintegral_polar_lp`), and Schechtman–Zinn Lemma `Lem:SchAndZinn` (`schechtman_zinn_indep`,
  `schechtman_zinn_sphere`, `schechtman_zinn_ball`).
- [`Preliminaries.lean`](Papers/arxiv_2512_24367/Preliminaries.lean) — Section 2 delta method (`scalar_delta_method`,
  `multivariate_delta_method`), Slutsky bridges, Cramér LDPs (`cramer_ldp_1d`,
  `cramer_ldp_euclidean`), exponential equivalence, contraction principle, subspace restriction, and
  independent product LDPs (`hasLDP_prod_of_indepFun_proper`, `hasLDP_prod_of_indepFun`).
- [`StretchedExpLDP.lean`](Papers/arxiv_2512_24367/StretchedExpLDP.lean) — Cramér's theorem for stretched-exponential
  random variables (`cramer_ldp_stretched_exp`, Lemma `LemGRR`).
- [`HypersphereCDF.lean`](Papers/arxiv_2512_24367/HypersphereCDF.lean) — Rotational invariance of `coneMeasure 2 n` and
  exact Beta/trigonometric distance CDF formulas on $S^{n+1}$ (`lem:DistribDistSphere`).
- [`HypersphereMoments.lean`](Papers/arxiv_2512_24367/HypersphereMoments.lean) — Exact expectation, $+ O(1/n^2)$ Stirling
  asymptotic expansion (`sphere_dist_expectation_isBigO`), exact second moment, and exact/asymptotic
  variance on $S^{n+1}$ (`Lem:ExpectedValueHypersphere`, `Lem:VarianceHypersphere`).
- [`HypersphereCLT.lean`](Papers/arxiv_2512_24367/HypersphereCLT.lean) — Scheffé uniform convergence over Borel sets
  (`UniformIntegrabTheorem`) and Hammersley's uncentered and standardized sphere CLTs
  (`Thm:CLThypersphere`).
- [`LpBallCLT.lean`](Papers/arxiv_2512_24367/LpBallCLT.lean) — Section 4.1 Schechtman–Zinn pair-sequence couplings, SLLN
  norm ratios, and unscaled asymptotic equivalences on $\partial B_p^{n+1}$ and $B_p^{n+1}$.
- [`LpBallCLTRepair5D.lean`](Papers/arxiv_2512_24367/LpBallCLTRepair5D.lean) — Five-dimensional Gaussian CLT and delta
  method (`clt_lpDeltaFn5_aux`) for `Thm:CLTforlpballs`.
- [`LpBallCLTRepair.lean`](Papers/arxiv_2512_24367/LpBallCLTRepair.lean) — Boundary $l_p^{n+1}$ central limit theorem
  (`clt_lpSphere_corrected`, Theorem `Thm:CLTforlpballs`).
- [`LpBallCLTRepairBall.lean`](Papers/arxiv_2512_24367/LpBallCLTRepairBall.lean) — Solid-ball $l_p^{n+1}$ central limit
  theorem (`clt_lpBall_corrected`, Theorem `Thm:CLTforlpballs`).
- [`CubeCLT.lean`](Papers/arxiv_2512_24367/CubeCLT.lean) — Section 4.2 moments, variance $28/45$, solid-cube CLT
  (`clt_linfBall`), cube-to-boundary coupling with $8/(n+1)$ bound (`lem_cube_coupling`,
  `LemCubeCoupling`), and boundary-cube CLT (`clt_linfSphere`, Theorem `Thm:CLTforCube`).
- [`LpBallExpEquiv.lean`](Papers/arxiv_2512_24367/LpBallExpEquiv.lean) — Ambient 5D probability space (`lpLDPMeasure5`),
  5D Cramér LDP (`hasLDP_lpJoint5_sampleMean`), infinite rate outside $\mathcal{E}$
  (`mvCramerRate_lpJointLaw5_eq_top_of_notMem`), and subspace LDP (`hasLDP_lpJoint5_subspace`).
- [`LpBallLDP.lean`](Papers/arxiv_2512_24367/LpBallLDP.lean) — Goodness of `lpBoundaryRate5 p`, `radialPowerRate`, and
  `lpBallRate5 p`, and boundary and solid-ball LDPs at speed $n + 1$ for $2 \le p < \infty$
  (`hasLDP_lpSphere_dist`, `hasLDP_lpBall_dist`, Theorem `ThmLDPpgeq2`).
- [`CubeLDP.lean`](Papers/arxiv_2512_24367/CubeLDP.lean) — Exact CGF (`cubeSqDistCgf_eq`), exponential integrability,
  sample-mean Cramér LDP, and solid-cube and boundary-cube LDPs at speed $n + 1$
  (`hasLDP_cube_dist`, `hasLDP_cubeSphere_dist`, Theorem `ThmLDPBoundaryCube`).
- [`LpLessTwoLDP.lean`](Papers/arxiv_2512_24367/LpLessTwoLDP.lean) — Stretched-exponential tail estimates
  (`LemStretchedTail`), rate goodness (`isGoodRateFunction_lpLessTwoRate`), and boundary and
  solid-ball LDPs at speed $n^{p/2}$ for $1 \le p < 2$ (`hasLDP_lpSphere_dist_less_two`,
  `hasLDP_lpBall_dist_less_two`, Theorem `ThmLDPpless2`).
- [`NonVacuity.lean`](Papers/arxiv_2512_24367/NonVacuity.lean) — Simultaneous non-vacuity witnesses for all standing
  hypotheses across $2 \le p < \infty$, $1 \le p < 2$, and $p = \infty$.
