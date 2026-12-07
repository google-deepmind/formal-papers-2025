# Conservative, Pressure-Equilibrium-Preserving Discontinuous Galerkin Method for Compressible, Multicomponent Flows (`arXiv:2501.12532v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eric J. Ching, Ryan F. Johnson, and Andrew D. Kercher,
*Conservative, pressure-equilibrium-preserving discontinuous Galerkin method for compressible, multicomponent flows* (`arXiv:2501.12532v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

## Scope & Verification Summary

All mathematical definitions, derivations, lemmas, propositions, theorems, and analytical remarks in Sections 2, 3, and Appendix B of `PEP_journal_paper.tex` are formalized inside `namespace Papers.arxiv_2501_12532` on canonical `Mathlib` and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `Lp ℝ 2`, `openPolyhedron`, `FacetGaussGreen`, `Matrix.PosDef`, `HasFDerivAt`, `ButcherTableau` / `shuOsherStages`). Section 4 and Appendix A report numerical simulations (grid convergence, thermal-bubble advection, and vortex transport) with no additional analytical theorems; the two-species thermodynamic mixture from Section 4.1 is formalized as `gaussianWaveMixture` and used for concrete counterexamples and joint non-vacuity witnesses.

One minor discrepancy in Proposition 6 (`PEP_journal_paper.tex`, lines 523–550, `arXiv:2501.12532v1`) is documented below under `## Formalization Notes`, accompanied by a concrete multicomponent counterexample (`Papers.arxiv_2501_12532.prop2_erratum_counterexample`) and sharp pointwise and constant-coefficient characterizations (`Papers.arxiv_2501_12532.prop2_pressureEquilibrium_pointwise`, `Papers.arxiv_2501_12532.prop2_pressureEquilibrium_constCoeff`). All remaining results—including the main pressure-based DG theorems (Lemma 9, Propositions 10 and 14, and Theorem 17)—hold verbatim and are proved in full.

## Formalization Notes

### Proposition 6 (Eq. (2.15))

- **Source location**: `PEP_journal_paper.tex:523-550` (`arXiv:2501.12532v1`).
- **Mathematical note**: In the proof of Proposition 6 (`PEP_journal_paper.tex:538-550`), the spatially varying thermodynamic partial derivatives $(\partial(\rho u)/\partial \rho_i)_{P,\rho_{j \neq i}}$ are factored outside the spatial operator $\bm{\Phi}(x)^T \bm{\mathcal{M}}^{-1}$ so as to rewrite the pointwise pressure-evolution equation
  $$
  \left(\frac{\partial (\rho u)}{\partial P}\right)_{\rho_i} \partial_t P(x)
  = \bm{\Phi}(x)^T \bm{\mathcal{M}}^{-1} \bm{r}_E
    - \sum_{i=1}^{n_s} \left(\frac{\partial (\rho u)}{\partial \rho_i}\right)_{P,\rho_{j \neq i}}(x)
      \bm{\Phi}(x)^T \bm{\mathcal{M}}^{-1} \bm{r}_{\rho_i}
  $$
  as a single vector equation inside $\bm{\mathcal{M}}^{-1}$ (Eq. (2.15)). While this factorization is exact when $(\partial(\rho u)/\partial \rho_i)_{P,\rho_{j \neq i}}$ is spatially constant across the element $\kappa$ (for instance, for a monocomponent calorically perfect gas, where it vanishes), it does not hold in general for multicomponent or thermally perfect mixtures with spatially varying composition across $\kappa$.
- **Counterexample**: `Papers.arxiv_2501_12532.prop2_erratum_counterexample` (proved under standard Lean axioms in `Papers/arxiv_2501_12532/ConservativeDGProp2.lean`) exhibits a physically admissible equilibrium $P_1$ state on the unit interval $(0, 1)$ (`unitIntervalP1Element`) for the Section 4.1 two-species mixture (`gaussianWaveMixture`, $P_0 = 2$, $v_0 = 1$, $C_1(x) = 2 - x$, $C_2(x) = 1 + x$) together with a boundary numerical flux that satisfies the factored basis-vector condition evaluated at $x_0 = 0$ for every basis function, yet produces $\partial_t P(x) \neq 0$ at $x = 1/2 \in (0, 1)$ and at $x = 1$.
- **Sharp characterizations**:
  - `Papers.arxiv_2501_12532.prop2_pressureEquilibrium_pointwise` establishes the exact pointwise necessary and sufficient condition for $\partial_t P(x) = 0$ on $\kappa$ without factoring spatially varying coefficients outside $\bm{\Phi}(x)^T \bm{\mathcal{M}}^{-1}$.
  - `Papers.arxiv_2501_12532.prop2_pressureEquilibrium_constCoeff` establishes the literal factored condition (Eq. (2.15)) under the explicit hypothesis that $(\partial(\rho u)/\partial \rho_i)_{P,\rho_{j \neq i}}$ is constant on $\kappa$, which in particular recovers the monocomponent calorically perfect gas remark (Remark 8; `cpg_pressureEquilibriumCondition_iff`, `cpg_laxFriedrichs_preserves_pressureEquilibrium`).
- **Downstream impact**: None. The paper's pressure-based DG results (Lemma 9, Proposition 10, Proposition 14, and Theorem 17) do not rely on Proposition 6 and are formalized verbatim.

## Module Structure

- **`Papers/arxiv_2501_12532.lean`**: Umbrella re-exporting all seven modules below.
- **`Papers/arxiv_2501_12532/Thermodynamics.lean`**: Thermally perfect multicomponent gas mixtures (`ThermallyPerfectMixture`), conservative and pressure-based state spaces (`Fin (d + 1 + ns) → ℝ`), convective fluxes, nonconservative tensor `B_P` and jump `D_P`, total-energy gradient `w = ∂(ρ e_t)/∂y` (`hasFDerivAt_totalEnergyOfPress`, Eq. (3.9) and Appendix B), modified correction vector `z` (`modifiedCorrZ`), pressure-evolution chain rule (`hasDerivAt_pressure_of_consDeriv`), calorically perfect gas reduction (`cpgMixture`), and the Section 4.1 two-species mixture (`gaussianWaveMixture`).
- **`Papers/arxiv_2501_12532/DGDiscretization.lean`**: Polyhedral DG elements (`PolyhedralDGElement`) on `openPolyhedron`, symmetric positive definite mass matrix (`posDef_massMatrix`), Gauss–Green divergence identities (`elem_divergence_const`, `elem_const_surface_normal_zero`), quadrature-based $L^2$ projection `Π_h = M⁻¹ V_qᵀ W` (`l2Proj`), constant reproduction (`l2Proj_const`), quadrature chain rule (`dot_massMatrix_l2Proj_hasDerivAt`), and concrete 1D unit-interval $P_1$ element witness (`unitIntervalP1Element`).
- **`Papers/arxiv_2501_12532/ConservativeDG.lean`**: Total-energy-based conservative DG semi-discretization, local Lax–Friedrichs numerical flux (`laxFriedrichsFlux`), Lemma 1 in arbitrary dimension and 1D (`lemma1_velocityEquilibrium_conservativeDG`, `lemma1_velocityEquilibrium_conservativeDG_1d`), Lax–Friedrichs velocity-equilibrium remark (Remark 2; `conservativeDG_laxFriedrichs_preserves_velocityEquilibrium`), and Forward Euler / 3-stage Shu–Osher SSPRK velocity-equilibrium preservation (Remark 3; `forwardEuler_preserves_velocityEquilibrium`, `shuOsherRK3_preserves_velocityEquilibrium`).
- **`Papers/arxiv_2501_12532/ConservativeDGProp2.lean`**: Proposition 6 pressure-equilibrium analysis, exact pointwise characterization (`prop2_pressureEquilibrium_pointwise`), constant-coefficient specialization (`prop2_pressureEquilibrium_constCoeff`), spatially varying multicomponent counterexample (`prop2_erratum_counterexample`), and monocomponent calorically perfect gas PEP remarks (Remark 8; `cpg_pressureEquilibriumCondition_iff`, `cpg_laxFriedrichs_preserves_pressureEquilibrium`).
- **`Papers/arxiv_2501_12532/PressureBasedUncorrected.lean`**: Pressure-based Euler formulation, thermally perfect gas reduction (`nonconsTensorP_fderiv_contract_thermallyPerfect`), uncorrected pressure-based DG semi-discretization (`pressDGUncorrectedResidual`), VEP inheritance from Lemma 1 (`pressDGUncorrected_preserves_velocityEquilibrium_iff`, `pressDGUncorrected_laxFriedrichs_preserves_velocityEquilibrium`), Lemma 9 (`lemma3_dg_uncorrected_PEP`), Forward Euler and SSPRK3 PEP/VEP preservation (`forwardEuler_pressDGUncorrected_preserves_PEP_VEP`, `shuOsherRK3_pressDGUncorrected_preserves_PEP_VEP`), and shared correction algebra and quadrature total-energy chain rule (`hasDerivAt_quadTotalEnergy`, `quadTotalEnergy_conservation_of_residual_constraint`).
- **`Papers/arxiv_2501_12532/OriginalCorrection.lean`**: Lax–Friedrichs total-energy flux (`laxFriedrichsTotalEnergyFlux`), original Abgrall correction `r_k = α (ŵ_k - w̄)` (`origCorrTerm`), denominator nonnegativity and zero-vanishing criteria (`origCorrDenom_nonneg`, `origCorrDenom_eq_zero_iff`), colocated lumped-mass interpolation remark (`PolyhedralDGElement.l2Proj_eq_self_of_colocated_lumped`), Proposition 10 (`prop4_totalEnergy_conservation_original`, `prop4_totalEnergy_conservation_original_laxFriedrichs`), element-local average conservation (`integral_pressDGTimeDerivAt_origCorrTerm_eq_zero`), and Proposition 14 concrete counterexamples (`prop5_originalCorrection_fails_PEP_VEP_zeroSpecies`).
- **`Papers/arxiv_2501_12532/ModifiedCorrection.lean`**: Modified elementwise correction `r_k = α (ẑ_k - z̄)` (`modCorrTerm`), equilibrium denominator nonnegativity and comparison `Δwᵀ Δw - Δwᵀ Δz = |Δw_P|²` (Remark 16; `modCorrDenom_eq_sum_specFluct_sq`, `origDenom_sub_modDenom_eq_pressFluct_sq`), face-based correction `F† = F̃† + β ⟦z⟧` (`faceCorrectedNumFlux`), compatibility identity (`faceCorrectedNumFlux_compatibility`), modified numerical total-energy flux (`modifiedTotalEnergyNumFlux`), Theorem 17 in both non-uniform and uniform regimes (`thm6_modifiedCorrection_nonuniform`, `thm6_modifiedCorrection_uniform`) plus inter-element conservation (`modifiedTotalEnergyNumFlux_interElement_conservation`), zero-species masking remark (Remark 19; `zeroSpeciesMask_preserves_PEP_VEP_conservation_and_zeroSpecies`, `zeroSpeciesMask_face_preserves_PEP_VEP_conservation_and_zeroSpecies`), and joint non-vacuity witnesses (`thm6_nonuniform_joint_witness`, `thm6_uniform_joint_witness`).

## Main Statement Correspondence

| Paper Result (`PEP_journal_paper.tex`) | Lean Declaration (`Papers.arxiv_2501_12532.*`) |
|---|---|
| Section 3.2 & Appendix B, Eq. (3.9), L1820–1866 | `hasFDerivAt_totalEnergyOfPress` |
| Section 2.1, Lemma 1, Eq. (2.13), L409–445 | `lemma1_velocityEquilibrium_conservativeDG`, `lemma1_velocityEquilibrium_conservativeDG_1d` |
| Section 2.1, Remarks 2–3 (Lax–Friedrichs & SSPRK VEP), L446–486 | `conservativeDG_laxFriedrichs_preserves_velocityEquilibrium`, `forwardEuler_preserves_velocityEquilibrium`, `shuOsherRK3_preserves_velocityEquilibrium` |
| Section 2.1, Proposition 6, Eq. (2.15), L523–550 | `prop2_pressureEquilibrium_pointwise`, `prop2_pressureEquilibrium_constCoeff`, `prop2_erratum_counterexample` (see `## Formalization Notes`) |
| Section 2.1, Remark 8, Eq. (2.16) (Monocomponent CPG PEP), L567–588 | `cpg_pressureEquilibriumCondition_iff`, `cpg_laxFriedrichs_preserves_pressureEquilibrium` |
| Section 3.1, Lemma 9, L677–707 | `lemma3_dg_uncorrected_PEP`, `forwardEuler_pressDGUncorrected_preserves_PEP_VEP`, `shuOsherRK3_pressDGUncorrected_preserves_PEP_VEP` |
| Section 3.2, Proposition 10, Eq. (3.15), L836–865 | `prop4_totalEnergy_conservation_original`, `prop4_totalEnergy_conservation_original_laxFriedrichs` |
| Section 3.2, Proposition 14, L921–949 | `prop5_originalCorrection_fails_PEP_VEP_zeroSpecies` |
| Section 3.3, Remark 16 (Denominator & accuracy remarks), L997–1023, L1166–1178 | `modCorrDenom_eq_sum_specFluct_sq`, `origDenom_sub_modDenom_eq_pressFluct_sq`, `modCorrDenom_le_origDenom_of_const_press_vel` |
| Section 3.3, Face flux & compatibility, Eqs. (3.19)–(3.21), L1038–1062 | `faceCorrectedNumFlux_conservative`, `faceCorrectedNumFlux_consistent`, `faceCorrectedNumFlux_compatibility`, `modifiedTotalEnergyNumFlux_conservative`, `modifiedTotalEnergyNumFlux_consistent` |
| Section 3.3, Theorem 17, L1080–1164 | `thm6_modifiedCorrection_nonuniform`, `thm6_modifiedCorrection_uniform`, `modifiedTotalEnergyNumFlux_interElement_conservation`, `thm6_nonuniform_joint_witness`, `thm6_uniform_joint_witness` |
| Section 3.3, Remark 19 (Zero-species masking), L1180–1191 | `zeroSpeciesMask_preserves_PEP_VEP_conservation_and_zeroSpecies`, `zeroSpeciesMask_face_preserves_PEP_VEP_conservation_and_zeroSpecies` |

## Source & Attribution

- **Title**: *Conservative, pressure-equilibrium-preserving discontinuous Galerkin method for compressible, multicomponent flows*
- **Author(s)**: Eric J. Ching, Ryan F. Johnson, Andrew D. Kercher
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2501.12532 (`arXiv:2501.12532v1`); arXiv math.NA (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
