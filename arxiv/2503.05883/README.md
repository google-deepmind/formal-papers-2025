# `arxiv-2503.05883` — Open Boundary Conditions for Nonlinear Initial Boundary Value Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`)
formalization of:

> Jan Nordström, *Open Boundary Conditions for Nonlinear Initial Boundary Value Problems*,
> *Journal of Computational Physics* (2025), DOI `10.1016/j.jcp.2025.113909`
> (`arXiv:2503.05883v1`, compiled source `Note_BC_CFD_V6.tex`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Open Boundary Conditions for Nonlinear Initial Boundary Value Problems*
- **Author(s)**: Jan Nordström
- **Copyright**: Copyright © 2025 Jan Nordström (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.05883v1 (`arXiv:2503.05883v1`); DOI: https://doi.org/10.1016/j.jcp.2025.113909; Journal of Computational Physics 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holders is implied.

## Scope and Mathematical Carriers

Every compiled mathematical formulation, proposition, lemma, equation, and viscous extension in
`Note_BC_CFD_V6.tex` (Sections 1–4, lines 1–410 up to `\end{document}`) is formalized in Lean with
standard Lean axioms, using zero external megatheorems and zero open-conjecture assumptions:

- **Spatial domains and surface integration**: bounded Lipschitz domains
  $\Omega \subseteq \mathbb{R}^k$ (`MeasureTheory.IsBoundedLipschitzDomain Ω`) equipped with the
  De Giorgi reduced boundary (`TauCeti.reducedBoundary volume ⊤ Ω`), $(k - 1)$-dimensional Euclidean
  Hausdorff surface measure (`μHE[k - 1]`), and outward unit normal
  (`TauCeti.outerNormal volume ⊤ Ω`), with coordinate Euclidean Gauss–Green integration by parts
  proved for globally $C^1$ fields via smooth compact cutoffs around $\overline{\Omega}$.
- **Differential operators and energy norms**: coordinate Fréchet derivatives
  (`Papers.arxiv_2503_05883.PDE.partialSpace`), temporal derivatives
  (`Papers.arxiv_2503_05883.PDE.partialTime`), quadratic $P$-weighted volume energies
  $\|U\|_P^2 = \int_\Omega U^{\mathrm{T}} P U \, dx$ (`Papers.arxiv_2503_05883.PDE.energyNormSq`),
  Leibniz differentiation under the integral sign, and first-derivative dissipative viscous fluxes
  (`Papers.arxiv_2503_05883.PDE.gradientViscousFlux`).
- **Characteristic matrix algebra and inertia**: congruence diagonalizations
  $T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$ (orthogonal eigenvector and general non-orthogonal
  invertible congruences), Sylvester's law of inertia (`QuadraticForm.sigPos`,
  `QuadraticForm.sigNeg`), reduced (`Papers.arxiv_2503_05883.PosIndex`,
  `Papers.arxiv_2503_05883.NegIndex`) and full square-root characteristic factors,
  $\ell^2$-operator-norm Neumann series for $(I - R^{\mathrm{T}} R)^{-1}$, and block
  Schur-complement positive semidefiniteness.

## Module Architecture

All paper declarations live inside `namespace Papers.arxiv_2503_05883` (and its subnamespace
`Papers.arxiv_2503_05883.PDE`).

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2503_05883.lean` | Re-export umbrella for all four formalization modules. |
| `Papers/arxiv_2503_05883/CharacteristicSplitting.lean` | Flux-matrix symmetrization (`Papers.arxiv_2503_05883.symmetrize`), nonnegative/negative diagonal splittings (`Papers.arxiv_2503_05883.posPartDiag`, `Papers.arxiv_2503_05883.negPartDiag`) with zero entries in $\Lambda^+$, reduced projections (`Papers.arxiv_2503_05883.posProj`, `Papers.arxiv_2503_05883.negProj`), square-root characteristic factors (`Papers.arxiv_2503_05883.posCharFactor`, `Papers.arxiv_2503_05883.negCharFactor`, `Papers.arxiv_2503_05883.reducedPosCharFactor`, `Papers.arxiv_2503_05883.reducedNegCharFactor`), congruence difference-of-squares identities, Sylvester's law of inertia across invertible congruences, and finite-dimensional non-orthogonal/sonic witnesses. |
| `Papers/arxiv_2503_05883/EnergyRate.lean` | Nonlinear skew-symmetric viscous IBVP residual (`Papers.arxiv_2503_05883.PDE.ibvpResidual`), boundary residual (`Papers.arxiv_2503_05883.PDE.boundaryResidual`), $P$-energy seminorm/norm (`Papers.arxiv_2503_05883.PDE.energyNormSq`), surface lifting pairing (`Papers.arxiv_2503_05883.PDE.boundaryLiftFunctional`, `Papers.arxiv_2503_05883.PDE.constBoundaryLift`), coordinate Gauss–Green theorem on bounded Lipschitz domains (`Papers.arxiv_2503_05883.PDE.integral_sum_fderiv_single_eq_reducedBoundary`), Leibniz time differentiation (`Papers.arxiv_2503_05883.PDE.hasDerivAt_half_energyNormSq`, `Papers.arxiv_2503_05883.PDE.deriv_half_energyNormSq`), Proposition 2.2 energy-rate identities (`Papers.arxiv_2503_05883.PDE.energy_rate_eq_volume_rhs`, `Papers.arxiv_2503_05883.PDE.energy_rate_of_add_transpose_eq_zero`), dissipative bound (`Papers.arxiv_2503_05883.PDE.half_deriv_energyNormSq_le_neg_boundary`), and weakly lifted energy balance (`Papers.arxiv_2503_05883.PDE.lifted_energy_rate_of_add_transpose_eq_zero`). |
| `Papers/arxiv_2503_05883/NonlinearBoundaryConditions.lean` | Simplified vs. previous characteristic boundary operators and lifting penalties (`Papers.arxiv_2503_05883.charBoundaryResidual`, `Papers.arxiv_2503_05883.scaledCharBoundaryMatrix`, `Papers.arxiv_2503_05883.prevPenaltyMatrix`, `Papers.arxiv_2503_05883.charPenaltyMatrix`, `Papers.arxiv_2503_05883.charPenaltyVector`), Neumann series `(1 - Rᵀ * R)⁻¹ = ∑' k, (Rᵀ * R) ^ k` (`Papers.arxiv_2503_05883.inv_one_sub_transpose_mul_self`), inhomogeneous block matrix and Schur complement (`Papers.arxiv_2503_05883.inhomogBoundaryBlock`, `Papers.arxiv_2503_05883.inhomogSchurComplement`, `Papers.arxiv_2503_05883.posSemidef_inhomogBoundaryBlock_iff`), Lemma 3.2 pointwise quadratic identities and bounds for all four boundary regimes, continuous inviscid ($\varepsilon = 0$) IBVP energy-rate bounds, and `Fin 2` non-vacuity and sharpness counterexamples. |
| `Papers/arxiv_2503_05883/ViscousBoundaryConditions.lean` | Subsection 3.1 viscous surface-flux block reformulation (`Papers.arxiv_2503_05883.PDE.halfNormalViscousFlux`, `Papers.arxiv_2503_05883.viscousBoundaryMatrix`, `Papers.arxiv_2503_05883.viscousBoundaryState`, `Papers.arxiv_2503_05883.PDE.viscous_surface_flux_eq_viscousBoundaryMatrix`), explicit polynomial congruence diagonalization (`Papers.arxiv_2503_05883.viscousCongruenceMatrix`) and exact $(n, n, 0)$ Sylvester inertia (`Papers.arxiv_2503_05883.sigPos_viscousBoundaryMatrix`, `Papers.arxiv_2503_05883.sigNeg_viscousBoundaryMatrix`), first-derivative dissipative viscous fluxes (`Papers.arxiv_2503_05883.PDE.gradientViscousFlux`), all four continuous viscous ($\varepsilon \ge 0$) IBVP energy-rate bounds, time-integrated $[0, T]$ stability bounds (`Papers.arxiv_2503_05883.PDE.energyNormSq_le_initial_of_half_deriv_nonpos`, `Papers.arxiv_2503_05883.PDE.energyNormSq_le_initial_add_data_of_half_deriv_le`), and a concrete 2D unit-ball 3-component viscous nonlinear IBVP witness (`Papers.arxiv_2503_05883.PDE.exists_viscous_inhomog_ibvp_witness_ball_fin_two`). |

## Source Correspondence

| Compiled source item (`Note_BC_CFD_V6.tex`) | Lean declaration(s) (in `Papers.arxiv_2503_05883`) | Summary |
|:--- |:--- |:--- |
| Section 2, Equations (2.1)–(2.2) (lines 131–143) | `PDE.partialTime`, `PDE.partialSpace`, `PDE.energyNormSq`, `PDE.energyNormSq_nonneg`, `PDE.energyNormSq_pos_of_continuousOn_closure`, `PDE.ibvpResidual`, `PDE.boundaryResidual`, `PDE.gradientViscousFlux`, `PDE.gradientViscousFlux_dissipative` | Nonlinear skew-symmetric viscous IBVP, boundary condition, $P$-energy norm/seminorm, and dissipative first-derivative viscous fluxes. |
| Subsection 2.1, Proposition 2.2 and Equation (2.3) (lines 163–181) | `PDE.integral_sum_fderiv_single_eq_reducedBoundary`, `PDE.deriv_half_energyNormSq`, `PDE.energy_rate_eq_volume_rhs`, `PDE.energy_rate_of_add_transpose_eq_zero`, `PDE.half_deriv_energyNormSq_le_neg_boundary`, `PDE.energyNormSq_le_initial_of_half_deriv_nonpos`, `PDE.energyNormSq_le_initial_add_data_of_half_deriv_le` | Coordinate Gauss–Green divergence identity, cancellation of volume nonlinearities under $C + C^{\mathrm{T}} = 0$, viscous dissipation upper bound, and integrated $[0, T]$ energy bounds. |
| Subsection 2.2, Equation (2.4) and Remark 2.5 (lines 189–223) | `symmetrize`, `dotProduct_symmetrize_mulVec`, `posPartDiag`, `negPartDiag`, `PosIndex`, `NegIndex`, `dotProduct_congrDiag_eq_reduced_pos_add_neg`, `card_pos_congrDiag_eq_card_pos_eigenvalues`, `card_neg_congrDiag_eq_card_neg_eigenvalues`, `card_posIndex_congrDiag_eq_card_nonneg_eigenvalues`, `exists_nonOrthogonal_congruence_fin_two` | Symmetrization of normal boundary flux, congruence diagonalization into outgoing ($\ge 0$) and ingoing ($< 0$) parts, and Sylvester's law of inertia. |
| Section 3, Equations (3.1)–(3.6) and Remark 3.1 on the simplified procedure (lines 234–300) | `PDE.boundaryLiftFunctional`, `PDE.constBoundaryLift`, `PDE.lifted_energy_rate_of_add_transpose_eq_zero`, `posCharFactor`, `negCharFactor`, `reducedPosCharFactor`, `reducedNegCharFactor`, `dotProduct_congrDiag_eq_reducedCharFactor_sub`, `charBoundaryResidual`, `scaledCharBoundaryMatrix`, `scaledCharBoundaryMatrix_mulVec_sub_eq_zero_iff`, `prevReducedCharBoundaryResidual_eq_charBoundaryResidual`, `prevPenaltyMatrix`, `charPenaltyMatrix`, `charPenaltyVector`, `prevPenaltyMatrix_sqrtAbsReducedNegDiag_eq_charPenaltyMatrix` | Equivalence of previous $(R, S, \Sigma)$ characteristic formulation and simplified two-parameter $(R, S)$ formulation acting directly on $U$, together with surface lifting identities. |
| Section 3, Lemma 3.2 and Equations (3.7)–(3.8) (lines 307–351) | `inv_one_sub_transpose_mul_self`, `inhomogBoundaryBlock`, `inhomogSchurComplement`, `inhomogSchurComplement_eq_tsum`, `posSemidef_inhomogBoundaryBlock_iff`, `strong_homog_boundary_nonneg`, `strong_inhomog_boundary_ge_neg`, `weak_homog_boundary_nonneg`, `weak_inhomog_boundary_ge_neg`, `strong_homog_reducedCongrDiag_nonneg`, `strong_inhomog_reducedCongrDiag_ge_neg`, `weak_homog_reducedCongrDiag_nonneg`, `weak_inhomog_reducedCongrDiag_ge_neg`, `PDE.inviscid_strong_homog_energy_rate_nonpos`, `PDE.inviscid_strong_inhomog_energy_rate_le_data`, `PDE.inviscid_weak_homog_energy_rate_nonpos`, `PDE.inviscid_weak_inhomog_energy_rate_le_data` | Contraction condition $I - R^{\mathrm{T}} R \ge 0$, strict contraction Neumann series, Schur complement condition, and strong/weak homogeneous/inhomogeneous quadratic and continuous IBVP energy-rate bounds. |
| Subsection 3.1, Equation (3.9) (lines 368–389) | `PDE.halfNormalViscousFlux`, `viscousBoundaryMatrix`, `viscousBoundaryState`, `PDE.viscous_surface_flux_eq_symmetrize_sub_halfNormalViscousFlux`, `PDE.viscous_surface_flux_eq_viscousBoundaryMatrix`, `viscousCongruenceMatrix`, `transpose_viscousCongruenceMatrix_mul_viscousBoundaryMatrix`, `sigPos_viscousBoundaryMatrix`, `sigNeg_viscousBoundaryMatrix`, `PDE.viscous_strong_homog_energy_rate_nonpos`, `PDE.viscous_strong_inhomog_energy_rate_le_data`, `PDE.viscous_weak_homog_energy_rate_nonpos`, `PDE.viscous_weak_inhomog_energy_rate_le_data`, `PDE.viscous_weak_homog_canonical_energy_rate_nonpos`, `PDE.viscous_weak_inhomog_canonical_energy_rate_le_data`, `PDE.exists_viscous_inhomog_ibvp_witness_ball_fin_two` | Doubled symmetric block reformulation of viscous surface terms, $(n, n, 0)$ inertia and explicit congruence diagonalization, continuous viscous ($\varepsilon \ge 0$) IBVP energy-rate bounds, and 2D unit-ball nonlinear witness. |
