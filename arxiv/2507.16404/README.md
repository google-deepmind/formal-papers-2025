# Analysis of Travelling-Wave Equations in Sorption Processes (`arXiv:2507.16404v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical model, travelling-wave reduction, leading-order equilibrium classification, slow-fast decomposition, and heteroclinic travelling-wave existence results from J. Anglada Lloveras, M. Aguareles, and E. Barrabés, *Analysis of travelling-wave equations in sorption processes* (`arXiv:2507.16404v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Desorption factor in Eq. (3) (`main.tex`, line 235)**:
   - **Compiled source statement**: In the intermediate adsorbed-fraction rate equation Eq. (3), the desorption term is printed with an extra factor $C^m$:
     $$\frac{\partial q}{\partial t} = k_{\mathrm{ad}} C^m (q_{\mathrm{max}} - q)^n - k_{\mathrm{de}} C^m q^n.$$
   - **Note**: At constant concentration $C = c_{\mathrm{in}} > 0$, the common factor $c_{\mathrm{in}}^m$ cancels between the two terms, yielding $(q_e / (q_{\mathrm{max}} - q_e))^n = k_{\mathrm{ad}} / k_{\mathrm{de}} = k_L$ independent of $c_{\mathrm{in}}$, rather than the Sips isotherm Eq. (2) ($q_e = q_{\mathrm{max}} (k_L c_{\mathrm{in}}^m)^{1/n} / (1 + (k_L c_{\mathrm{in}}^m)^{1/n})$) stated on line 230 and used throughout Eq. (4b) (line 246) and Eq. (5b) (line 268).
   - **Lean verification and resolution**: `Papers.arxiv_2507_16404.eq_q0_literal_discrepancy` (`Papers/arxiv-2507.16404/Model.lean`) verifies on the paper's laboratory toluene parameters (Eqs. (6), (7)) that the Sips equilibrium value does not satisfy the literal Eq. (3) steady-state equation, while `Papers.arxiv_2507_16404.sorptionRateQ` and `Papers.arxiv_2507_16404.sorptionRateQ_eq_zero_iff_sips` formalize the intended PDE kinetics Eq. (4b) and prove exact equivalence with Eq. (2).

## Source & Attribution

- **Title**: *Analysis of travelling wave equations in sorption processes*
- **Author(s)**: J. Anglada Lloveras, M. Aguareles, E. Barrabés
- **Copyright**: Copyright © 2026 J. Anglada Lloveras, M. Aguareles, E. Barrabés (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16404 (`arXiv:2507.16404v3`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical results in Sections 2–5 of `main.tex` (`arXiv:2507.16404v3`) are formalized under standard Lean axioms:

- **Sorption kinetics, Sips isotherm, and non-dimensionalization (Section 2)**: dimensional mass-action kinetics (Eqs. (1), (4b)), steady-state equivalence with the Sips isotherm (Eq. (2)), dimensionless groups (`Da`, `Pe⁻¹`, `α`), exact equivalence between the dimensional and non-dimensional PDE and Danckwerts boundary-value systems (Systems (4), (5)), and parameter bounds for the laboratory toluene experiment (Eqs. (6), (7)).
- **Travelling-wave reduction and Rankine–Hugoniot velocity (Section 3)**: travelling-wave similarity reduction (System (9)), upstream/downstream equilibrium relations (Eqs. (10), (12)) including downstream clean-fluid/fresh-adsorbent equivalence, front speed `v = 1 / (q_e + Da)` (Eq. (13)) and dimensional bound `v_dim < u_in`, conservation invariant eliminating `G` (Eq. (14)), and equivalence with the second-order ODE (Eq. (15a)).
- **Leading-order approximation (`Pe⁻¹ = 0`, Subsection 3.1)**: equilibrium polynomial classification (Eq. (17)) for `m ≤ n` vs. `m > n` (including the threshold `1 / q_e ≥ m / (m - n)` vs. `1 < 1 / q_e < m / (m - n)`), global IVP well-posedness, **Proposition 1**, and supercritical (`1 ≤ n < m`) ODE orbit behavior (strictly increasing orbits above threshold and heteroclinic connections to the interior equilibrium `c* ∈ (0, 1)` below threshold, with intended-domain witnesses).
- **Slow-fast decomposition, heteroclinic persistence, uniqueness, and singular-perturbation limit (`Pe⁻¹ > 0`, Subsection 3.2)**: slow-time and fast-time singular-perturbation systems (Eqs. (18), (20)), critical slow manifold (Eq. (19)), vertical layer foliation (Eq. (21)), normal hyperbolicity, existence and uniqueness (exact with `F(0) = 1 / 2` and up to translation) of strictly decreasing heteroclinic travelling-wave solutions `(F, G)` connecting `(1, q_e)` to `(0, 0)` for every `Pe⁻¹ > 0` and `1 ≤ m ≤ n` (Eqs. (15), (15b)), uniform derivative bounds, explicit `O(Pe⁻¹)` Gronwall convergence to the leading-order profile `F₀` on compact intervals, global uniform convergence on `ℝ`, and an `O(Pe⁻¹)` bound on the `L²` profile discrepancy (Eq. (22)).
- **Sensitivity observables (Sections 4–5)**: formal definitions, non-negativity, and small-`Pe⁻¹` linear error scaling of the truncated `L²` profile discrepancy `e(Pe⁻¹)` (Eq. (22)), together with definitions of the breakthrough-time relative error `e_BT(Pe⁻¹)` (Eq. (23)) and front-velocity percentage error `v*_err` (Eq. (24)).

MATLAB numerical PDE/ODE simulations and empirical log-log curve-fitting figures in Sections 4–5 and Appendix A are computational experiments rather than formal theorem statements and are out of scope beyond the definitions and analytical small-`Pe⁻¹` scaling of their error observables.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2507.16404/Model.lean` | Section 2, Sections 4–5 | `sorptionRateCads`, `sorptionRateQ`, `sipsIsotherm`, `sorptionRateQ_eq_zero_iff_sips`, `damkohler`, `invPeclet`, `adsorptionRatio`, `nonDimSipsRelation`, `IsDimensionalPDESol`, `IsNonDimPDESol`, `isDimensionalPDESol_iff_isNonDimPDESol`, `isDimensionalDanckwertsBC_iff_isNonDimDanckwertsBC`, `toluene_benchmark_nonDim_bounds`, `profileL2Error`, `breakthroughRelError`, `velocityPctError` |
| `Papers/arxiv-2507.16404/TravellingWaveReduction.lean` | Section 3, Section 5 | `similarityVar`, `IsTravellingWaveSystemSol`, `isNonDimPDESol_of_isTravellingWaveSol`, `HasTravellingWaveAsymptotics`, `asymptotic_equilibrium_relations`, `downstream_clean_iff_fresh`, `travellingWaveSpeed`, `physical_bc_isotherm_and_speed`, `dimensionalWaveSpeed_lt_u_in`, `coupledProfileG`, `IsSecondOrderTravellingWaveSol`, `isTravellingWaveSystemSol_iff_isSecondOrderTravellingWaveSol` |
| `Papers/arxiv-2507.16404/LeadingOrder.lean` | Subsection 3.1 (Proposition 1) | `leadingOrderPoly`, `leadingOrderRHS`, `IsLeadingOrderSol`, `isSecondOrderTravellingWaveSol_zero_iff_isLeadingOrderSol`, `leadingOrderPoly_neg_of_mem_Ioo`, `leadingOrderPoly_pos_of_mem_Ioo_of_ge_threshold`, `existsUnique_root_leadingOrderPoly_of_lt_threshold`, `existsUnique_leadingOrderIVP`, `prop1_iff`, `leadingOrder_coupledProfileG_asymptotics` |
| `Papers/arxiv-2507.16404/LeadingOrderSupercritical.lean` | Subsection 3.1 (lines 467–469) | `leadingOrderPoly_sign_of_lt_threshold`, `leadingOrder_strictMono_of_ge_threshold`, `leadingOrder_heteroclinic_to_interior_root_of_lt_threshold`, `leadingOrder_strictMono_below_interior_root_of_lt_threshold`, `supercritical_ge_threshold_witness`, `supercritical_lt_threshold_witness` |
| `Papers/arxiv-2507.16404/SlowFastSystem.lean` | Subsection 3.2 | `slowFastNonlinearP`, `IsSlowTimeSystemSol`, `isSecondOrderTravellingWaveSol_iff_isSlowTimeSystemSol`, `criticalSlowManifoldZ`, `criticalSlowManifoldZ_eq_leadingOrderRHS`, `criticalSlowManifoldZ_neg_of_mem_Ioo`, `IsFastTimeSystemSol`, `isSlowTimeSystemSol_iff_isFastTimeSystemSol`, `IsLayerSystemSol`, `layerSystem_y_const`, `layerSystem_z_deriv_sign`, `layerSystem_normallyHyperbolic` |
| `Papers/arxiv-2507.16404/PlanarLensShooting.lean` | Subsection 3.2 | `InTrappingLens`, `inTrappingLens_iff`, `forward_stays_in_trappingLens`, `backward_stays_in_trappingLens` |
| `Papers/arxiv-2507.16404/PlanarConnectednessShooting.lean` | Subsection 3.2 | `exists_global_trappingLens_orbit` |
| `Papers/arxiv-2507.16404/HeteroclinicPersistence.lean` | Subsection 3.2 | `exists_heteroclinic_travellingWaveSystem`, `exists_heteroclinic_secondOrderTravellingWave`, `exists_heteroclinic_nonDimPDESol`, `toluene_heteroclinic_travellingWave_exists` |
| `Papers/arxiv-2507.16404/HeteroclinicUniquenessLimit.lean` | Subsection 3.2, Section 4 (Eq. (22)) | `mem_trappingLens_of_heteroclinic`, `heteroclinic_eq_of_eq_half`, `existsUnique_heteroclinic_travellingWaveSystem`, `heteroclinic_unique_up_to_shift`, `existsUnique_heteroclinic_secondOrderTravellingWave`, `heteroclinic_deriv_bound`, `heteroclinic_sub_leadingOrder_linear_bound`, `tendsto_uniform_heteroclinic_to_leadingOrder`, `profileL2Error_le_mul_peInv` |
| `Papers/arxiv-2507.16404.lean` | Umbrella | Re-exports all modules above |
