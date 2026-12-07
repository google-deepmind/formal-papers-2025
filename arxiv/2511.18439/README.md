# Overlap Distribution of Spherical Spin Glass Models with General Eigenvalue Distribution of the Interaction Matrix (`arXiv:2511.18439`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Debapratim Banerjee and Debabrata Jana, *Overlap distribution of spherical spin glass models with general eigenvalue distribution of the interaction matrix* (`arXiv:2511.18439v1`, submitted `2025-11-23`, updated `2025-11-25`; September 2025 manuscript).

## Formalization Notes

Source: Debapratim Banerjee and Debabrata Jana, *Overlap distribution of spherical spin glass models with general eigenvalue distribution of the interaction matrix*, `arXiv:2511.18439v1` (submitted `2025-11-23`, updated `2025-11-25`; `maintex.tex`).

None.

## Source & Attribution

- **Title**: *Overlap distribution of spherical spin glass models with general eigenvalue distribution of the interaction matrix*
- **Author(s)**: Debapratim Banerjee, Debabrata Jana (Department of Mathematics, Ashoka University, India)
- **Copyright**: Copyright © 2025 Debapratim Banerjee, Debabrata Jana (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2511.18439](https://arxiv.org/abs/2511.18439) (`arXiv:2511.18439v1`, submitted `2025-11-23`, updated `2025-11-25`; arXiv `math.PR`, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2511_18439.lean`, `Papers/arxiv_2511_18439/*.lean`) and companion `README.md` constitute an AI-generated mathematical formalization adapted from `maintex.tex`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or unproven hypotheses.
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2511_18439`.
- **Coverage**: Formalizes every compiled definition, lemma, theorem, and proof argument in `maintex.tex` (Sections 2–5 and Appendix A):
  - Spherical 2-spin Hamiltonian, partition function, free energy, Gibbs measure, two-replica overlap law, replica symmetry / $k$-RSB / full-RSB definitions, semicircular law, GOE and spiked matrix definitions, two-spike semicircular rigidity hypothesis (`HasTwoSpikeSemicircleRigidity`), explicit non-vacuity witness (`twoSpikeQuantileMatrix`), and orthogonal spectral diagonalization.
  - Dirichlet chart density integration (Eq. (4)), Gamma and $\chi^2$ normalization to Dirichlet (Lemma 1), uniform sphere squared-coordinate block aggregation, and two-spike Lukacs–Beta–Rademacher sphere factorization.
  - Semicircular Stieltjes transform and logarithmic potential identities, $K$-quantile Riemann–Stieltjes approximations, simplex variational optimization, quantitative quadratic drop outside an $\ell^\infty$ optimizer neighborhood (Lemma 2), Stirling/Gamma ratio asymptotics, Laplace integration, and Theorem 1 (limiting normalized free energy, Eq. (2)).
  - Gibbs concentration on the optimizer neighborhood, conditional tilted `Beta(1/2, 1/2)` density (Eq. (21)), two-replica conditional factorization (Eq. (23)), bulk overlap variance bound, Theorem 2 (weak convergence of the two-replica overlap law, Eq. (3)), atomlessness (`NullSingletonClass`) of the limiting law, and full replica symmetry breaking (`IsFullRSB`).
- **Formalization notes**: None (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source Section | `maintex.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Entire paper | `Papers.arxiv_2511_18439` | Re-exports all 11 modules |
| Section 2 & Section 5 `(i)` | Definitions 1–10 | `Papers.arxiv_2511_18439.Model` | `hamiltonian`, `partitionFun`, `freeEnergy`, `gibbsMeasure`, `overlap`, `overlapLaw`, `IsReplicaSymmetric`, `IsKRSB`, `IsFullRSB`, `semicircleLaw`, `IsGOEMatrix`, `IsSpikedMatrix`, `HasTwoSpikeSemicircleRigidity`, `hasTwoSpikeSemicircleRigidity_twoSpikeQuantileMatrix`, `freeEnergy_eq_diagFreeEnergy_sortedEigenvalues`, `overlapLaw_eq_diagOverlapLaw_sortedEigenvalues` |
| Section 4 & Section 5 `(ii)` | Definition 11, Eq. (4), Lemma 1, Eq. (9) | `Papers.arxiv_2511_18439.Dirichlet` | `integral_dirichletChart_eq`, `hasLaw_dirichletNormalize_of_indepFun_gammaMeasure`, `hasLaw_dirichletNormalize_of_indepFun_chiSquaredMeasure`, `map_fiberSum_sq_uniformSphereMeasure`, `integral_comp_fiberSum_sq_uniformSphereMeasure`, `spikeBlockMap` |
| Section 5 (Proof of Theorem 2) | Eq. (21) | `Papers.arxiv_2511_18439.SphereFactorization` | `sphereRadFactor`, `recombineSpikeDirichlet`, `sphereOfRadBetaDir`, `map_sphereOfRadBetaDir_eq_uniformSphereMeasure`, `betaHalf_tilt_rescale_eq_withDensity` |
| Section 5 `(iii)` & Appendix A | Stieltjes transform & quadrature bounds | `Papers.arxiv_2511_18439.SemicircleApprox` | `integral_inv_sub_semicircleLaw`, `integral_log_semicircleLaw`, `semicircleQuantileGrid_sandwich_of_monotone`, `simplexSliceObj_le_highTemp_bound` |
| Section 5 `(iii)` & Appendix A | Eqs. (13)–(18), Lemma 2 | `Papers.arxiv_2511_18439.SimplexOptimization` | `simplexObj`, `simplexOptimizer`, `simplexObj_le_simplexOptimizer`, `simplexObj_sub_max_le` |
| Section 5 `(ii)`–`(iii)` | Eqs. (6)–(12) | `Papers.arxiv_2511_18439.GammaAsymptotics` | `abs_diagFreeEnergy_sub_blockLevel_le`, `tendsto_log_dirichletNormConst_div_n` |
| Section 3 & Section 5 `(iv)` | Theorem 1, Eq. (2) | `Papers.arxiv_2511_18439.FreeEnergy` | `freeEnergyLimit`, `tendsto_freeEnergy_div_of_hasTwoSpikeSemicircleRigidity`, `ae_tendsto_freeEnergy_div` |
| Section 5 (Proof of Theorem 2) | Lemma 2, Eqs. (19)–(21) | `Papers.arxiv_2511_18439.OverlapFactorization` | `rHatZero`, `tiltedBetaLaw`, `limitingOverlapLaw`, `optimizerBlockNbhd`, `eventually_diagGibbsMeasure_compl_optimizerBlockNbhd_le` |
| Section 5 (Proof of Theorem 2) | Eqs. (21)–(23) | `Papers.arxiv_2511_18439.TwoReplicaFactorization` | `spikeDirichletGibbs`, `integral_diagGibbs_eq_spikeDirichletGibbs`, `twoReplica_integral_diagGibbs_eq` |
| Section 3 & Section 5 (Proof of Theorem 2) | Eq. (3) | `Papers.arxiv_2511_18439.OverlapContinuity` | `nullSingletonClass_tiltedBetaLaw`, `nullSingletonClass_limitingOverlapLaw`, `pair_d_good_integral_close` |
| Section 2, Section 3 & Section 5 | Definition 6, Theorem 2, Eq. (3) | `Papers.arxiv_2511_18439.OverlapLimit` | `tendsto_overlapLaw_of_hasTwoSpikeSemicircleRigidity`, `ae_tendsto_overlapLaw`, `isFullRSB_of_hasTwoSpikeSemicircleRigidity`, `ae_isFullRSB` |
