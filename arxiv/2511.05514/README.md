# Operator Formulation of the First-Order Chapman--Enskog Transport Map (`arXiv:2511.05514`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every mathematical definition, lemma, proposition, theorem, corollary, and worked example in Tristan Barkman, *From Kinetic Nonequilibrium to Deviatoric Stress: An Operator Formulation of the First-Order Chapman--Enskog Transport Map*.

## Formalization Notes

**Paper**: Tristan Barkman, *From Kinetic Nonequilibrium to Deviatoric Stress: An Operator Formulation of the First-Order Chapman--Enskog Transport Map*, `arXiv:2511.05514` (`DOI: 10.1515/tp-2026-0121`, source file `Molecular_Seeds_of_Shear_final.tex`).

None.

## Source & Attribution

- **Title**: *From Kinetic Nonequilibrium to Deviatoric Stress: An Operator Formulation of the First-Order Chapman--Enskog Transport Map*
- **Author(s)**: Tristan Barkman
- **Copyright**: Copyright © 2026 Tristan Barkman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.05514 (`arXiv:2511.05514v4`); DOI: https://doi.org/10.1515/tp-2026-0121; Transport Phenomena, 1(4): (2026) (Rank #140)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Conditional structure of the source results**: Matching the paper's stated functional-analytic setup, the general main closure theorem (`thm:main`) and conditional remainder estimate (`thm:remainder`) take the model-dependent spectral gap / Fredholm pseudoinverse assumptions (A5–A6) and energy/commutator remainder assumptions as explicit hypotheses; these hypotheses are discharged constructively for the BGK relaxation model in `BGKExample.lean` and illustrated on explicit 3D periodic Euler–BGK witnesses and remainder trajectories.
- **Namespace isolation**: All project declarations are enclosed in `namespace Papers.arxiv_2511_05514`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2511_05514`](Papers/arxiv_2511_05514/) | Root export | Imports and exports all 9 modules |
| [`MaxwellianMoments`](Papers/arxiv_2511_05514/MaxwellianMoments.lean) | Sec. 3, 7 (`eq:maxwell`, `eq:gauss-moments-2`, `eq:gauss-moments-4`) | `maxwellianRT`, `velWeightMeasure`, `WeightedVelL2`, `velWeightedToL2Vol`, `maxwellianMulLp`, 0th–6th centered Gaussian moments |
| [`CollisionInvariants`](Papers/arxiv_2511_05514/CollisionInvariants.lean) | Sec. 3, 5 (`eq:nullspace-structure`, `eq:nullspace`) | `collisionInvariantSubspace`, `collProj`, `finrank_collisionInvariantSubspace_eq`, `collProj_eq_zero_iff_centered_moments`, `collProj_apply_eq` |
| [`MomentOperators`](Papers/arxiv_2511_05514/MomentOperators.lean) | Sec. 3, 9 (`eq:macrostats`, `eq:pressure-tensor`, `eq:tau`, `eq:M2dev`, `M3heat`) | `velMassMoment`, `velMomentumMoment`, `velKineticEnergyMoment`, `pressureMomentCLM`, `deviatoricMomentCLM`, `heatFluxMomentCLM`, `norm_deviatoricMomentCLM_le`, `exists_nonzero_mem_orthog_ker_deviatoricMomentCLM` |
| [`SonineBurnettModes`](Papers/arxiv_2511_05514/SonineBurnettModes.lean) | Sec. 3, 7, 9 | `shearBurnettLp`, `thermalSonineLp`, `deviatoricMomentCLM_shearBurnettLp`, `heatFluxMomentCLM_thermalSonineLp` |
| [`CollisionPseudoinverse`](Papers/arxiv_2511_05514/CollisionPseudoinverse.lean) | Sec. 5, App. A (`lem:null-coercive`, `lem:fredholm`, `prop:appendix-pseudoinverse`, `eq:kinetic-response`) | `IsCollisionInvariantNullOn`, `IsSpectralGapCoercive`, `ker_eq_collisionInvariantSubspace_of_spectralGap`, `spectralGapPseudoinverse`, `IsFredholmPseudoinverse`, `fredholm_solvable_iff_integral_eq_zero`, `kineticResponseCLM`, `continuousAt_commonDomain_inverse` |
| [`StreamingProjection`](Papers/arxiv_2511_05514/StreamingProjection.lean) | Sec. 3, 4, 5 (`eq:boltzmann-nondim`, A2–A3, A7, `eq:Soperator`, `lem:projection`, `eq:projection`) | `knudsenNumber`, `boltzmann_nondim_scaling_iff`, `IsRealPeriodicSobolev`, `IsUniformlyBoundedMacroscopic`, `deviatoricStrain`, `hasDerivAt_maxwellianRT_along_streaming_of_hasFDerivAt`, `streamingMaxwellianLp_eq_hydro_add_burnett_add_sonine`, `collProj_streamingMaxwellianLp_eq_zero_iff_euler`, `norm_collProj_streamingMaxwellianLp_le` |
| [`TransportMap`](Papers/arxiv_2511_05514/TransportMap.lean) | Sec. 3, 6, 9 (`eq:K-definition`, `thm:main` (i)–(v), `cor:necessity`, `cor:constitutive`, `K_q`) | `transportMapCLM`, `heatFluxTransportMapCLM`, `kinetic_to_macroscopic_transport_map`, `main_spatial_bounded_transport_map`, `main_spatial_pressure_decomposition`, `necessity_of_first_order_correction`, `constitutive_closure_of_spectral_action`, `exists_joint_main_theorem_witness` |
| [`RemainderEstimate`](Papers/arxiv_2511_05514/RemainderEstimate.lean) | Sec. 8, App. B (`thm:remainder`, `eq:remainder-pde`, `eq:remainder-bound`, `app:conditional-remainder`) | `remainderParallel`, `remainderOrthog`, `orthog_energy_ineq_of_remainder_pde`, `conditional_remainder_energy_closure`, `conditional_remainder_energy_closure_dissipation`, `conditional_chapman_enskog_remainder_estimate`, `exists_remainder_trajectory_witness` |
| [`BGKExample`](Papers/arxiv_2511_05514/BGKExample.lean) | Sec. 7 (`eq:bgk`, `eq:Lbgk`, `eq:Lbgk-inv`, `eq:tau1-evaluated`, `eq:bgk-viscosity`, `eq:remainder-bgk`) | `bgkLinearPMap`, `bgkPseudoinverse`, `isFredholmPseudoinverse_bgk`, `bgkViscosity`, `bgkPhysicalStress_eq`, `bgkPhysicalHeatFlux_eq`, `bgk_conditional_remainder_estimate`, `exists_bgk_shear_euler_witness`, `exists_bgk_isobaric_thermal_witness` |

## Verification

Built and checked cleanly against Lean `v4.36.0` (`Papers.arxiv_2511_05514`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2511_05514'
lake exe axioms --module 'Papers.arxiv_2511_05514'
```
