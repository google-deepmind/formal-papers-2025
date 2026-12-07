# Density-Based Topology Optimization for Characteristic Modes Manipulation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jonas Tucek, Miloslav Capek, and Lukas Jelinek, *Density-Based Topology Optimization for Characteristic Modes Manipulation* (`arXiv:2502.03985v1`).

## Formalization Notes

**Paper**: Jonas Tucek, Miloslav Capek, and Lukas Jelinek, *Density-Based Topology Optimization for Characteristic Modes Manipulation*, `arXiv:2502.03985v1` (2025), <https://arxiv.org/abs/2502.03985>.

The notes below record three mathematical discrepancies in compiled equations of `main.tex` (`arXiv:2502.03985v1`), together with the corresponding machine-checked counterexamples (constructed on positive-definite symmetric matrices satisfying all standing assumptions of the paper) and amended theorems in `namespace Papers.arxiv_2502_03985`.

---

### 1. Hermitian vs. Unconjugated Transpose Orthogonality for Lossy Characteristic Modes (Section II, Eqs. (4)–(5))

- **Location in `arXiv:2502.03985v1`**: Section II, Eqs. (4)–(5) (unlabeled, `main.tex` ll. 558–561, following Eq. (3) `\label{eq:lossy CMA}`).
- **Printed statement**: After introducing the lossy generalized eigenvalue problem
  $$(\mathbf{X}_0 - \mathrm{j}\mathbf{R}_\rho(\boldsymbol{\rho}))\mathbf{I}_n = \xi_n \mathbf{R}_0 \mathbf{I}_n$$
  in Eq. (3), Eqs. (4)–(5) write the inter-modal orthogonality relations with the Hermitian conjugate transpose $(\cdot)^{\mathrm{H}}$:
  $$\mathbf{I}_m^{\mathrm{H}} \mathbf{R}_0 \mathbf{I}_n = \delta_{mn}, \qquad \mathbf{I}_m^{\mathrm{H}} (\mathbf{X}_0 - \mathrm{j}\mathbf{R}_\rho(\boldsymbol{\rho})) \mathbf{I}_n = \xi_n \delta_{mn}.$$
- **Note**: Because $\mathbf{X}_0$, $\mathbf{R}_0$, and $\mathbf{R}_\rho(\boldsymbol{\rho})$ are real symmetric matrices, the complex lossy operator $\mathbf{X}_0 - \mathrm{j}\mathbf{R}_\rho$ is complex-symmetric ($(\mathbf{X}_0 - \mathrm{j}\mathbf{R}_\rho)^{\mathrm{T}} = \mathbf{X}_0 - \mathrm{j}\mathbf{R}_\rho$) rather than Hermitian or $\mathbf{R}_0$-normal unless $\mathbf{X}_0 \mathbf{R}_0^{-1} \mathbf{R}_\rho = \mathbf{R}_\rho \mathbf{R}_0^{-1} \mathbf{X}_0$. Consequently, modes with distinct complex characteristic numbers $\xi_m \ne \xi_n$ satisfy unconjugated complex-transpose orthogonality $\mathbf{I}_m^{\mathrm{T}} \mathbf{R}_0 \mathbf{I}_n = 0$ and $\mathbf{I}_m^{\mathrm{T}} (\mathbf{X}_0 - \mathrm{j}\mathbf{R}_\rho) \mathbf{I}_n = 0$, whereas the Hermitian inner products $\mathbf{I}_m^{\mathrm{H}} \mathbf{R}_0 \mathbf{I}_n$ and $\mathbf{I}_m^{\mathrm{H}} (\mathbf{X}_0 - \mathrm{j}\mathbf{R}_\rho) \mathbf{I}_n$ are generically nonzero (only diagonal $m = n$ unit radiated-power normalization $\mathbf{I}_n^{\mathrm{H}} \mathbf{R}_0 \mathbf{I}_n = 1$ holds mode-by-mode).
- **Counterexample and formalization**:
  - Counterexamples under all standing assumptions ($\mathbf{R}_0 \succ 0$, $\mathbf{X}_0^{\mathrm{T}} = \mathbf{X}_0$, $\mathbf{R}_\rho = \mathbf{R}_\rho(\boldsymbol{\rho}) \succ 0$ assembled from symmetric positive-semidefinite element matrices $\boldsymbol{\Psi}_t$ and $\boldsymbol{\rho} \in [0, 1]^T$): `Papers.arxiv_2502_03985.exists_posDef_lossyCMAMode_hermitianForm_ne_zero`, `Papers.arxiv_2502_03985.exists_posDef_lossyCMAMode_hermitianForm_lossySystemMatrix_ne_zero`, `Papers.arxiv_2502_03985.exists_posDef_not_orthonormal_lossyCMAMode_basis` (`GeneralizedEigenmodes.lean`), and `Papers.arxiv_2502_03985.exists_materialMatrix_lossyCMAMode_hermitianForm_ne_zero` (`AdjointReduction.lean`).
  - Repaired orthogonality and exact commutation characterization: `Papers.arxiv_2502_03985.IsLossyCMAMode.dotProduct_R0_eq_zero_of_ne`, `Papers.arxiv_2502_03985.IsLossyCMAMode.dotProduct_lossySystemMatrix_eq_zero_of_ne`, and `Papers.arxiv_2502_03985.exists_hermitian_orthonormal_lossyCMAMode_basis_iff_commute` (`GeneralizedEigenmodes.lean`).

---

### 2. Negated Sign on the $\partial \delta / \partial \rho$ Bracket in the Expanded Augmented-Lagrangian Derivative (Appendix B, Eq. (26))

- **Location in `arXiv:2502.03985v1`**: Appendix B, Eq. (26) (`\label{eq:gradient general}`, `main.tex` l. 1142).
- **Printed statement**: Differentiating the augmented Lagrangian (Eq. (25))
  $$L = f(\xi, \mathbf{I}, \rho) + \mathbf{z}_{\mathrm{Re}}^{\mathrm{T}} \bigl((\mathbf{X}_0 - \lambda \mathbf{R}_0)\mathbf{I}_{\mathrm{Re}} + (\mathbf{R}_\rho - \delta \mathbf{R}_0)\mathbf{I}_{\mathrm{Im}}\bigr) + \mathbf{z}_{\mathrm{Im}}^{\mathrm{T}} \bigl((-\mathbf{R}_\rho + \delta \mathbf{R}_0)\mathbf{I}_{\mathrm{Re}} + (\mathbf{X}_0 - \lambda \mathbf{R}_0)\mathbf{I}_{\mathrm{Im}}\bigr) + a(\cdots) + b I_{\mathrm{Im},k},$$
  the final line of Eq. (26) writes the term multiplying $\frac{\partial \delta}{\partial \rho}$ as
  $$+ \left[ -\frac{\partial f}{\partial \delta} + \mathbf{z}_{\mathrm{Re}}^{\mathrm{T}} \mathbf{R}_0 \mathbf{I}_{\mathrm{Im}} - \mathbf{z}_{\mathrm{Im}}^{\mathrm{T}} \mathbf{R}_0 \mathbf{I}_{\mathrm{Re}} \right] \frac{\partial \delta}{\partial \rho}.$$
- **Note**: Differentiating $f$, $-\delta\,\mathbf{z}_{\mathrm{Re}}^{\mathrm{T}} \mathbf{R}_0 \mathbf{I}_{\mathrm{Im}}$, and $+\delta\,\mathbf{z}_{\mathrm{Im}}^{\mathrm{T}} \mathbf{R}_0 \mathbf{I}_{\mathrm{Re}}$ with respect to $\delta$ yields the exact opposite sign on all three terms inside the bracket:
  $$+ \left[ \frac{\partial f}{\partial \delta} - \mathbf{z}_{\mathrm{Re}}^{\mathrm{T}} \mathbf{R}_0 \mathbf{I}_{\mathrm{Im}} + \mathbf{z}_{\mathrm{Im}}^{\mathrm{T}} \mathbf{R}_0 \mathbf{I}_{\mathrm{Re}} \right] \frac{\partial \delta}{\partial \rho}.$$
  Because setting this bracket to zero produces the same fourth row $\mathbf{I}_{\mathrm{Im}}^{\mathrm{T}} \mathbf{R}_0 \mathbf{z}_{\mathrm{Re}} - \mathbf{I}_{\mathrm{Re}}^{\mathrm{T}} \mathbf{R}_0 \mathbf{z}_{\mathrm{Im}} = \frac{\partial f}{\partial \delta}$, the downstream $(2N+2)\times(2N+2)$ adjoint system in Eqs. (27)–(29) and the reduced sensitivity expression in Eq. (30) are unaffected.
- **Counterexample and formalization**:
  - Counterexample along a smooth feasible positive-definite $2 \times 2$ CMA eigenbranch ($\rho_0 = 1/2$, nonsingular adjoint matrix $\mathbf{A}$, $\mathrm{d}\delta/\mathrm{d}\rho < 0$): `Papers.arxiv_2502_03985.exists_eq26_delta_bracket_sign_discrepancy` (`AdjointSensitivity.lean`).
  - Repaired total-derivative expansion and adjoint elimination: `Papers.arxiv_2502_03985.hasDerivAt_augmentedLagrangian` and `Papers.arxiv_2502_03985.hasDerivAt_comp_of_cmaAdjointMatrix` (`AdjointSensitivity.lean`).

---

### 3. Omitted Complex Conjugation in the Reduced $(N + 1) \times (N + 1)$ Complex Adjoint System (Appendix B, Eq. (31))

- **Location in `arXiv:2502.03985v1`**: Appendix B, Eq. (31) (`\label{eq:adjoint lambda}`, `main.tex` ll. 1193–1210).
- **Printed statement**: When the objective $f$ depends only on the complex characteristic number $\xi = \lambda - \mathrm{j}\delta$ ($\nabla_{\mathbf{I}_{\mathrm{Re}}} f = \mathbf{0}$ and $\nabla_{\mathbf{I}_{\mathrm{Im}}} f = \mathbf{0}$), Eq. (31) writes the reduced $(N+1)\times(N+1)$ complex adjoint system in terms of $\mathbf{I} = \mathbf{I}_{\mathrm{Re}} + \mathrm{j}\mathbf{I}_{\mathrm{Im}}$ and $\mathbf{z} = \mathbf{z}_{\mathrm{Re}} + \mathrm{j}\mathbf{z}_{\mathrm{Im}}$ as
  $$\begin{bmatrix} \mathbf{X}_0 - \mathrm{j}\mathbf{R}_\rho(\rho) - \xi \mathbf{R}_0 & -\mathbf{R}_0 \mathbf{I} \\ -\mathbf{I}^{\mathrm{H}} \mathbf{R}_0 & 0 \end{bmatrix} \begin{bmatrix} \mathbf{z} \\ a \end{bmatrix} = \begin{bmatrix} \mathbf{0} \\ -\dfrac{\partial f}{\partial \xi} \end{bmatrix}.$$
- **Note**: In Eq. (28), the upper-left $2N \times 2N$ real block is
  $$\begin{bmatrix} \mathbf{X}_0 - \lambda \mathbf{R}_0 & -\mathbf{R}_\rho + \delta \mathbf{R}_0 \\ \mathbf{R}_\rho - \delta \mathbf{R}_0 & \mathbf{X}_0 - \lambda \mathbf{R}_0 \end{bmatrix},$$
  which represents multiplication of the **conjugated** adjoint vector $\overline{\mathbf{z}} = \mathbf{z}_{\mathrm{Re}} - \mathrm{j}\mathbf{z}_{\mathrm{Im}}$ by $\mathbf{M} = \mathbf{X}_0 - \mathrm{j}\mathbf{R}_\rho - \xi \mathbf{R}_0$ (equivalently, multiplication of $\mathbf{z} = \mathbf{z}_{\mathrm{Re}} + \mathrm{j}\mathbf{z}_{\mathrm{Im}}$ by the Hermitian transpose $\mathbf{M}^{\mathrm{H}} = \overline{\mathbf{M}}$), rather than $\mathbf{M}\mathbf{z}$. Likewise, pairing the third and fourth rows of Eq. (28) shows that for a normalized phase-anchored mode ($I_{\mathrm{Im},k} = 0$, $I_{\mathrm{Re},k} \ne 0$) both scalar multipliers $a$ and $b$ vanish identically and
  $$\mathbf{M}\overline{\mathbf{z}} = \mathbf{0}, \qquad -\mathbf{I}^{\mathrm{T}} \mathbf{R}_0 \overline{\mathbf{z}} = -\left(\frac{\partial f}{\partial \lambda} + \mathrm{j}\frac{\partial f}{\partial \delta}\right),$$
  or equivalently in terms of $\mathbf{z} = \mathbf{z}_{\mathrm{Re}} + \mathrm{j}\mathbf{z}_{\mathrm{Im}}$,
  $$\mathbf{M}^{\mathrm{H}} \mathbf{z} = \mathbf{0}, \qquad -\mathbf{I}^{\mathrm{H}} \mathbf{R}_0 \mathbf{z} = -\frac{\partial f}{\partial \lambda} + \mathrm{j}\frac{\partial f}{\partial \delta}.$$
  In the lossless limit $\mathbf{R}_\rho = \mathbf{0}$ (where $\delta = 0$, $\mathbf{I}_{\mathrm{Im}} = \mathbf{0}$, and $\mathbf{M}^{\mathrm{H}} = \mathbf{M}$), printed Eq. (31) agrees verbatim with the exact system; for noncommuting lossy matrices $\mathbf{R}_\rho \ne \mathbf{0}$, solving printed Eq. (31) produces $\mathbf{z}' \propto \mathbf{I}$ whose bilinear sensitivity $\mathrm{Im}(\mathbf{z}'^{\mathrm{H}} \boldsymbol{\Psi}_t \mathbf{I}) = 0$ vanishes identically even when the true sensitivity from Eq. (28) is nonzero.
- **Counterexample and formalization**:
  - Counterexample under all standing assumptions ($\mathbf{R}_0 \succ 0$, $\mathbf{X}_0^{\mathrm{T}} = \mathbf{X}_0$, $\mathbf{R}_\rho = \mathbf{R}_\rho(\boldsymbol{\rho}) \succ 0$ from symmetric positive-semidefinite $\boldsymbol{\Psi}_t$, normalized max-norm phase-anchored mode, nonsingular $\mathbf{A}$): `Papers.arxiv_2502_03985.exists_eq31_complex_reduction_discrepancy` (`AdjointReduction.lean`).
  - Repaired $(N+1)\times(N+1)$ reduction and lossless limit theorem: `Papers.arxiv_2502_03985.reducedAdjointMatrix`, `Papers.arxiv_2502_03985.a_eq_zero_and_b_eq_zero_of_grad_I_eq_zero`, `Papers.arxiv_2502_03985.cmaAdjointMatrix_sol_complex_transpose_reduction`, and `Papers.arxiv_2502_03985.cmaAdjointMatrix_sol_real_reduction` (`AdjointReduction.lean`).

## Source & Attribution

- **Title**: *Density-Based Topology Optimization for Characteristic Modes Manipulation*
- **Author(s)**: Jonas Tucek, Miloslav Capek, Lukas Jelinek
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2502.03985 (`arXiv:2502.03985v1`); arXiv `math.OC` (submitted 2025-02-06)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algebraic and spectral properties, optimization problem formulations, Hellmann–Feynman derivative identities, and adjoint sensitivity derivations in `arXiv:2502.03985v1` are formalized inside `namespace Papers.arxiv_2502_03985` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero unproved conjecture hypotheses.

Numerical Method-of-Moments mesh discretizations, Method of Moving Asymptotes (MMA) solver iterations, Arnoldi eigensolver runs, and empirical antenna benchmark plots/tables in Section IV, Section V, and Appendix A are computational case studies rather than mathematical theorems; all underlying analytical formulas, constraints, objectives, and sensitivity equations used by those examples are formalized. Three mathematical discrepancies in compiled equations of `arXiv:2502.03985v1` (Eqs. (4)–(5), Eq. (26), and Eq. (31)) are documented with machine-checked counterexamples and sharp amended theorems in `## Formalization Notes`.

## Shared Upstream Foundations

The formalization builds directly on canonical shared carriers:

- **Mathlib**: `Matrix`, `Matrix.IsSymm`, `Matrix.IsHermitian`, `Matrix.PosDef`, `Matrix.PosSemidef`, `CFC.sqrt`, `Real.tanh`, `Real.arctan`, `HasDerivAt`, `HasFDerivAt`, `ContDiffOn`, `Convex`, and `LinearIndependent`.
- **TauCeti**: `Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal` (`TauCeti.Analysis.Matrix.Normal`) for normal complex matrix diagonalization in the lossless/commuting spectral theorems.
- **PaperLib**: `AdjointSensitivity.ImplicitStateChart`, `AdjointSensitivity.ImplicitStateChart.ofRegularZero`, `AdjointSensitivity.IsFirstOrderAdjoint`, `AdjointSensitivity.firstOrderAdjoint`, and `AdjointSensitivity.coordGrad_reduced_of_isFirstOrderAdjoint` (`PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder`) for smooth implicit eigenbranches and first-order reduced coordinate gradients.

## Module Map

Umbrella export: `Papers/arxiv_2502_03985.lean` (`Papers.arxiv_2502_03985`).

| Module | Paper Sections & Equations | Key Declarations |
|:--- |:--- |:--- |
| `DensityFiltering.lean` | Section III Eqs. (12)–(14), Section IV, Section V (l. 687) | `IsDesignBox`, `conicFilterWeight`, `densityFilter`, `isDesignBox_densityFilter`, `heavisideScalar`, `heavisideFilter`, `filteredDensity`, `isDesignBox_filteredDensity`, `hardThreshold`, `tendsto_heavisideFilter_atTop_hardThreshold`, `hasDerivAt_filteredDensity_coord`, `hasDerivAt_comp_filteredDensity_coord` |
| `MaterialInterpolation.lean` | Section II-A Eqs. (7)–(10), Fig. 1, Appendix A | `interpExponent`, `surfaceResistivity`, `surfaceResistivityDeriv`, `strictAntiOn_surfaceResistivity_Icc`, `strictMonoOn_surfaceResistivity_vacuum`, `strictMonoOn_neg_surfaceResistivityDeriv_vacuum`, `materialMatrix`, `isSymm_materialMatrix`, `posSemidef_materialMatrix`, `posDef_materialMatrix_of_sum_posDef`, `hasDerivAt_materialMatrix_coord`, `regionDensity`, `hasDerivAt_materialMatrix_regionDensity_finset` |
| `ModalObservables.lean` | Section II-B Eq. (11), Section V Eqs. (15), (17)–(20), Table I | `characteristicAngle`, `modalSignificance`, `cos_characteristicAngle_sq`, `resonanceObjective`, `storedEnergyMatrix`, `modalQFactor`, `realModalQFactor`, `modalQFactor_of_unit_power`, `hasFDerivAt_unitPowerModalQ_re`, `hasFDerivAt_unitPowerModalQ_im`, `normalizedSmallAntennaQ`, `half_omega_mul_deriv_lam_eq_realModalQFactor_sub`, `realModalQFactor_eq_half_omega_mul_deriv_lam_of_resonant` |
| `GeneralizedEigenmodes.lean` | Section II Eqs. (1)–(6), Footnote 1 | `impedanceMatrix`, `lossySystemMatrix`, `IsCapacitiveMode`, `IsInductiveMode`, `IsResonantMode`, `IsLosslessCMAMode`, `IsLossyCMAMode`, `exists_orthonormal_losslessCMAMode_basis`, `IsLossyCMAMode.xi_eq_modalReactanceRatio_sub_I_mul_modalDissipationFactor`, `IsLossyCMAMode.dotProduct_R0_eq_zero_of_ne`, `exists_hermitian_orthonormal_lossyCMAMode_basis_iff_commute`, `IsLosslessCMAMode.dotProduct_R0_eq_neg_of_rhs_add`, `exists_posDef_lossyCMAMode_hermitianForm_ne_zero` |
| `OptimizationTasks.lean` | Section III Eqs. (12)–(14), Section V Eqs. (15)–(16), (19), (21)–(22) | `IsFeasibleNestedTopOpt`, `IsOptimalNestedTopOpt`, `IsFeasibleFilteredTopOpt`, `IsOptimalFilteredTopOpt`, `IsFeasibleResonanceTask`, `areaFraction`, `HasMinAreaFraction`, `exists_isDesignBox_hasMinAreaFraction_iff`, `convex_isDesignBox_inter_hasMinAreaFraction`, `hasDerivAt_areaFraction_filteredDensity_coord`, `IsFeasibleModalQTask`, `mimoMaxResonanceObj`, `IsFeasibleMimoBound`, `IsOptimalMimoBound`, `linearIndependent_of_pairwise_ne_lossyCMAMode`, `isOptimalMimoBound_iff_isOptimal_mimoMax`, `exists_joint_feasible_tasks_witness` |
| `AdjointSensitivity.lean` | Appendix B Eqs. (23)–(30) | `packState`, `IsNormalizedCMAMode`, `IsPhaseAnchoredMode`, `IsMaxNormIndex`, `exists_normalized_phaseAnchored_lossyCMAMode`, `cmaStateResidual`, `cmaStateResidual_eq_zero_iff`, `augmentedLagrangian`, `cmaAdjointMatrix`, `cmaAdjointRHS`, `hasDerivAt_augmentedLagrangian`, `hasDerivAt_comp_of_cmaAdjointMatrix`, `exists_eq26_delta_bracket_sign_discrepancy`, `partialJacX_cmaStateResidual_transpose`, `cmaImplicitStateChart`, `exists_cmaImplicitStateChart_and_coordGrad` |
| `AdjointReduction.lean` | Section III l. 661, Section V Eqs. (15), (17), (19), l. 920, Appendix B Eqs. (27)–(31) | `cmaAdjointMatrix_mulVec_eq_iff`, `not_isUnit_cmaAdjointMatrix_of_two_linIndep`, `not_isUnit_cmaAdjointMatrix_of_transpose_quad_eq_zero`, `isUnit_cmaAdjointMatrix_iff`, `printedReducedAdjointMatrix`, `reducedAdjointMatrix`, `not_isUnit_printedReducedAdjointMatrix_of_two_linIndep`, `not_isUnit_reducedAdjointMatrix_of_two_linIndep`, `isUnit_reducedAdjointMatrix_iff`, `cmaAdjointMatrix_sol_complex_transpose_reduction`, `cmaAdjointMatrix_sol_real_reduction`, `exists_eq31_complex_reduction_discrepancy`, `coordGrad_resonanceObjectiveState_of_chart`, `coordGrad_modalQObjectiveState_of_chart`, `coordGrad_penalizedModalQObjectiveState_of_chart`, `exists_twoByTwo_cmaAdjointSensitivity_witness` |
