# Formalization of `arXiv:2502.13038v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorem, remarks, and appendices of
P. D. Ledger, W. R. B. Lionheart, and J. Elgy, *"How far are two symmetric matrices from commuting?
With an application to object characterisation and identification in metal detection"*
(`arXiv:2502.13038v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *How far are two symmetric matrices from commuting? With an application to object characterisation and identification in metal detection*
- **Author(s)**: P. D. Ledger, W. R. B. Lionheart, J. Elgy
- **Copyright**: Copyright © 2025 P. D. Ledger, W. R. B. Lionheart, J. Elgy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.13038 (`arXiv:2502.13038`, version `arXiv:2502.13038v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2502_13038` are verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) on Mathlib, TauCeti, and three-dimensional
$\mathbf{H}_0(\mathrm{curl}, \Omega)$ Sobolev spaces:

- **Sections 2–3 (`mptnumanalpaperv8.tex`, lines 141–637)**: Frobenius inner product and norm,
  commutator $[A, B]$, spectral radius and Euclidean operator norm, $3 \times 3$ deviatoric part,
  Rodrigues' formula on $SO(3)$, Riemannian geodesic metric $d_R$ and chordal metric $d_F$ on
  $SO(n)$, sign-flip quotient metrics $d_{\mathrm{prod}}$ on symmetric matrices with distinct
  eigenvalues, Hoffman–Wielandt permutation bounds and semi-metrics $d_E^\pm$, commutator
  semi-metric $d_C$, explicit $\theta$-independent and uniform small-angle quadratic expansions and
  normalizing matrices $M(A, B)$ and $N(A, B)$ (Lemmas 3.1, 3.2, 3.4, 3.5, and Remark 3.3),
  practical eigenvalue-only angle estimators $d_{E,\theta}$ and $d_{C,\theta}$, coordinate-frame
  rotational invariance (Section 3.4), and perturbation sensitivity bounds (Wilkinson eigenvalue
  and sign-aligned $SO(3)$ eigenvector bounds, Lemmas 3.6–3.7, and Remark 3.8).
- **Section 4 (`mptnumanalpaperv8.tex`, lines 639–705)**: Exact definitions and strict spectral
  separation bounds for the two illustrative $3 \times 3$ symmetric matrices (`exampleMatrix1` and
  the $\varepsilon$-parameterized close-eigenvalue family `exampleMatrix2`). The floating-point
  angle-sweep curves plotted in Figures 1–2 are numerical illustrations.
- **Section 5 (`mptnumanalpaperv8.tex`, lines 709–1142)**: Three-dimensional magnetic
  polarizability tensor (MPT) components $\mathcal{N}^0$, $\mathcal{R}$, $\tilde{\mathcal{R}}$,
  $\mathcal{I}$ and skew-symmetric commutators $\mathcal{Z}$, $\mathcal{Z}^{(0)}$,
  $\tilde{\mathcal{Z}}$ on $\mathbf{H}_0(\mathrm{curl}, \Omega)$, unregularized and
  $\varepsilon$-regularized magnetostatic and eddy-current weak formulations (with non-degenerate
  existence witnesses on three-dimensional balls), frequency growth bounds (Lemmas 5.1–5.2),
  continuous $\varepsilon$-regularization error bounds (Lemma 5.3 and the associated commutator
  regularization bounds), conforming $hp$-FEM Galerkin subspaces and Céa quasi-optimality,
  discretization error bounds (Lemma 5.4), combined regularization-and-discretization error bounds
  (Theorem 5.5), and discrete commutator Frobenius error bounds.
- **Section 6 & Section 7 (`mptnumanalpaperv8.tex`, lines 1144–1565)**: Empirical `NGSolve` /
  `MPT-Calculator` finite element frequency sweeps for a homogeneous irregular polyhedron and a
  multi-material toy gun, simulated noisy dictionary generation, and Bayesian logistic-regression /
  neural-network classification violin plots (Figures 3–17), followed by concluding prose; these
  computational experiments contain no additional mathematical theorems beyond the analytical MPT
  tensors, metrics, and error indicators formalized in Sections 2–5 and Appendices A–B.
- **Appendices A & B (`mptnumanalpaperv8.tex`, lines 1578–1715)**: Cardano–Smith explicit $3 \times 3$
  symmetric eigenvalue formulas, adjugate rank-one nullspace eigenvectors, $3 \times 3$ column
  cross-product eigenvectors, alternative MPT splitting
  $\mathcal{M} = \mathcal{N}^0 + \mathcal{N}^{\sigma_*} - \mathcal{C}^{\sigma_*}$ and exact
  reciprocity equivalence $\mathcal{N}^{\sigma_*} - \mathcal{C}^{\sigma_*} = \mathcal{R} + \mathrm{i}\mathcal{I}$,
  weak-form integration-by-parts penalty identities, constant-free a-posteriori tensor and
  commutator error indicators, and joint Lax–Milgram existence witnesses.

## Module Map

| Module | Source sections (`mptnumanalpaperv8.tex`) | Key declarations (`Papers.arxiv_2502_13038.*`) |
| :--- | :--- | :--- |
| `RotationMetrics.lean` | Sections 2, 3, 3.1 (lines 141–219) | `matrixCommutator`, `symmSpectralRadius`, `deviatoric3`, `exp_smul_crossProductMatrix`, `exists_unit_axis_angle_exp_eq`, `riemannianDistSO3`, `chordalDistSOn` |
| `SymmetricEigensystem.lean` | Section 3.2 & Appendix A (lines 222–235, 1578–1611) | `prodDist`, `evenSignDiagGroup`, `minSignRotDist`, `orderedEigenvalues`, `distinctSymmProdDist`, `cardanoEig₁`, `cardanoEig₂`, `cardanoEig₃`, `cardano_eigenvalues₀`, `cross_col_eigenvector_of_linearIndependent` |
| `ApproximateDistances.lean` | Sections 3.3, 3.3.1, 3.3.2 (lines 237–408) | `commutatorDist`, `hoffman_wielandt_two_sided_bounds`, `dEPlus`, `dEMinus`, `minAbsDE`, `dEPlus_taylor_two_mul_theta_sq`, `riemannianDistSO3_sq_approx_minAbsDE`, `riemannianDistSO3_sq_approx_minAbsDE_uniform`, `riemannianDistSO3_sq_approx_minAbsDE_isBigO`, `normMatrixM`, `quadForm_normMatrixM_deviatoric_bounds` |
| `CommutatorApproximations.lean` | Sections 3.3.2 & 3.4 (lines 410–546) | `commutatorNormConst`, `innerMulCommTaylorConst`, `commutatorDistTaylorConst`, `commutatorDist_sq_taylor_theta_sq`, `riemannianDistSO3_sq_approx_commutatorDist`, `riemannianDistSO3_sq_approx_commutatorDist_uniform`, `riemannianDistSO3_sq_approx_commutatorDist_isBigO`, `normMatrixN`, `commutatorNormConst_eq_quadForm_normMatrixN`, `approxDistDELB`, `approxDistDEUB`, `approxDistDCLB`, `approxDistDCUB`, `rotateSymm`, `distinctSymmProdDist_rotateSymm`, `approxDist_rotateSymm`, `rotateSymm_crossProductMatrix` |
| `PerturbationSensitivity.lean` | Sections 3.5 & 4 (lines 547–705) | `minEigGap3`, `orderedEigenvalues_perturbation_le`, `exists_aligned_perturbed_spectral_so3`, `lemma_3_6_cos_dr_df_perturbation`, `lemma_3_6_minSignRotDist_perturbation`, `lemma_3_7_semimetric_perturbation`, `remark_3_8_normMatrix_perturbation`, `exampleMatrix1_well_separated`, `exampleMatrix2_close_distinct_eigenvalues` |
| `MagneticPolarizability.lean` | Sections 5.0–5.2 (lines 709–926) | `piecewisePermeability`, `mptNu`, `skinDepth`, `nonDimSkinDepth`, `mptN0Matrix`, `mptRMatrix`, `mptRtildeMatrix`, `mptIMatrix`, `mptCommZ`, `mptCommZ0`, `mptCommZtilde`, `IsMPTEddyWeakSol`, `IsMPTRegEddyWeakSol`, `mptCommutatorGrowthBounds`, `mptExtendedCommutatorGrowthBounds`, `exists_nonzero_isMPTEddyWeakSol_concentric_balls`, `mptCommutatorGrowthBounds_nonvacuous` |
| `MPTRegularizationErrors.lean` | Section 5.2 & Appendix B (lines 842–1026, 1613–1715) | `abs_mptN0Matrix_sub_le`, `abs_mptRMatrix_sub_le`, `abs_mptIMatrix_sub_le`, `mptRegularizationTensorBounds`, `mptCommZ_reg_error_le`, `mptCommZ0_reg_error_le`, `mptCommZtilde_reg_error_le`, `commErrorIndZ`, `commErrorIndZ0`, `commErrorIndZtilde` |
| `MPTErrorIndicators.lean` | Section 5.2 (lines 860–1026) | `lemma_5_3_mptN0_rate_le`, `lemma_5_3_mptR_rate_le`, `lemma_5_3_mptI_rate_le`, `mptCommZ_eps_rate_le`, `mptCommZ0_eps_rate_le`, `mptCommZtilde_eps_rate_le`, `mptCommZtilde_printed_R_without_tilde_counterexample` |
| `AposterioriIndicators.lean` | Appendix B (lines 1613–1715) | `IsMPTMagnetostaticWeakSol`, `IsMPTRegMagnetostaticWeakSol`, `mptN0AltMatrix_eq_mptN0Matrix`, `mptNsigmaMatrix_sub_mptCsigmaMatrix_eq_add_penalty`, `mptNsigmaMatrix_sub_mptCsigmaMatrix_eq`, `mptNsigmaMatrixPrinted`, `erratum_appendix_b_nsigma_coeff_counterexample`, `aposterioriIndN0`, `aposterioriIndR`, `aposterioriIndI`, `aposterioriCommIndZ`, `aposterioriCommIndZ0`, `aposterioriCommIndZtilde` |
| `MPTWeakSolWitnesses.lean` | Section 5 & Appendix B | `exists_nonzero_isMPTRegMagnetostatic_and_eddyWeakSol`, `exists_nonzero_isMPTMagnetostatic_and_eddyWeakSol` |
| `DiscretizationCea.lean` | Sections 5.1 & 5.3 (lines 825–839, 1028–1055) | `IsConformingCurlSubspace`, `IsMPTHpMagnetostaticWeakSol`, `IsMPTHpEddyWeakSol`, `cea_quasi_optimality_regMagnetostatic`, `cea_quasi_optimality_regEddy`, `algHpRate`, `expHpRate` |
| `DiscretizationError.lean` | Section 5.3 (lines 1043–1142) | `lemma_5_4_mptN0_hp_le`, `lemma_5_4_mptR_hp_le`, `lemma_5_4_mptI_hp_le`, `thm_5_5_mptN0_full_error_le`, `thm_5_5_mptR_full_error_le`, `thm_5_5_mptI_full_error_le`, `mptCommZ_full_error_le`, `mptCommZ0_full_error_le`, `mptCommZtilde_full_error_le` |

## Formalization Notes

Eleven repairable statement or typographical discrepancies in `arXiv:2502.13038v1`
(`mptnumanalpaperv8.tex`, in Lemma 3.1, Remark 3.3, Section 5.2 Equation (62), Theorem 5.5
Equation (68a), Section 5.3 line 1135, Appendix A, and Appendix B) are recorded below, followed by
notes on quantitative asymptotic regimes and variational test spaces. Each discrepancy entry cites
the compiled `.tex` location and pairs a public counterexample theorem proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with the sharp repaired theorem formalized in
`Papers.arxiv_2502_13038`.

---

### 1. Factor of `2` in Lemma 3.1 (`mptnumanalpaperv8.tex:294–332`)

- **Source statement**: Equation (10) (lines 297–299) writes
  $$d_R(Q_A, Q_B)^2 = \frac{\min_{\pm} |d_E^{\pm}(A, B)|}{|\mathrm{tr}(K^2 \Lambda_B \Lambda_A) - \mathrm{tr}(K \Lambda_A K \Lambda_B)|} + O(\theta^3).$$
  In the proof (lines 323–331), $\mathrm{tr}(A B) - \mathrm{tr}(\Lambda_A \Lambda_B) = \theta^2 (\mathrm{tr}(K^2 \Lambda_B \Lambda_A) - \mathrm{tr}(K \Lambda_A K \Lambda_B)) + O(\theta^3)$ is substituted into $\|A - B\|_F^2 - \|\Lambda_A - \Lambda_B\|_F^2 = -2(\mathrm{tr}(A B) - \mathrm{tr}(\Lambda_A \Lambda_B))$ without carrying the factor of $2$.
- **Counterexample**: `Papers.arxiv_2502_13038.lemma_3_1_missing_factor_two_erratum_counterexample` (`ApproximateDistances.lean`) constructs $A = \mathrm{diag}(2, 1, 0)$ and $B(\theta) = \exp(\theta K)^\top A \exp(\theta K)$ about $k = (1, 0, 0)^\top$, where $\min_{\pm}|d_E^\pm(A, B(\theta))| = 2\sin^2\theta$ and $|\mathrm{tr}(K^2 \Lambda_B \Lambda_A) - \mathrm{tr}(K \Lambda_A K \Lambda_B)| = 1$, so the un-halved ratio differs from $\theta^2$ by $\theta^2 + O(\theta^4)$ rather than $O(|\theta|^3)$.
- **Repaired theorem**: `Papers.arxiv_2502_13038.dEPlus_taylor_two_mul_theta_sq`, `Papers.arxiv_2502_13038.riemannianDistSO3_sq_approx_minAbsDE`, `Papers.arxiv_2502_13038.riemannianDistSO3_sq_approx_minAbsDE_uniform`, and `Papers.arxiv_2502_13038.riemannianDistSO3_sq_approx_minAbsDE_isBigO` (`ApproximateDistances.lean`), dividing by $2\,|\mathrm{tr}(K^2 \Lambda_B \Lambda_A) - \mathrm{tr}(K \Lambda_A K \Lambda_B)|$.

---

### 2. Deviatoric Spectrum and Factor of `4` in Remark 3.3 (`mptnumanalpaperv8.tex:368–381`)

- **Source statement**: Remark 3.3 (Equation (17) and the following display) writes $\Lambda(\mathrm{dev}(A)) = \mathrm{diag}(\lambda_2 - \lambda_3, \lambda_1 - \lambda_3, \lambda_1 - \lambda_2)$ and bounds the quadratic form of $M(A, B)$ by $-\|\mathrm{dev}(A)\|_{\mathrm{op}}\,\|\mathrm{dev}(B)\|_{\mathrm{op}} \le k^\top M(A, B) k \le 0$. Because $|\lambda_i(A) - \lambda_j(A)| = |\lambda_i(\mathrm{dev}(A)) - \lambda_j(\mathrm{dev}(A))| \le 2\,\|\mathrm{dev}(A)\|_{\mathrm{op}}$, the product of two eigenvalue differences carries a factor of $4$.
- **Counterexample**: `Papers.arxiv_2502_13038.remark_3_3_erratum_counterexample` (`ApproximateDistances.lean`) exhibits $A = B = \mathrm{diag}(1, 0, -1)$ and $k = (0, 1, 0)^\top$, for which $\Lambda(\mathrm{dev}(A)) = \mathrm{diag}(1, 0, -1) \ne \mathrm{diag}(1, 2, 1)$, $\|\mathrm{dev}(A)\|_{\mathrm{op}} = 1$, and $k^\top M(A, B) k = -4 < -1$.
- **Repaired theorem**: `Papers.arxiv_2502_13038.orderedEigenvalues_deviatoric3` and `Papers.arxiv_2502_13038.quadForm_normMatrixM_deviatoric_bounds` (`ApproximateDistances.lean`), proving $\lambda_i(\mathrm{dev}(A)) = \lambda_i(A) - \frac{1}{3}\mathrm{tr}(A)$ and $-4\,\|\mathrm{dev}(A)\|_{\mathrm{op}}\,\|\mathrm{dev}(B)\|_{\mathrm{op}} \le k^\top M(A, B) k \le 0$.

---

### 3. Frequency Parameter `ν` in Theorem 5.5, Equation (68a) (`mptnumanalpaperv8.tex:1098–1100`)

- **Source statement**: Equation (68a) bounds the magnetostatic tensor error $|(\mathcal{N}^{(0)})_{ij} - (\mathcal{N}^{(0),hp})_{ij}|$ using the regularization term $C_1 \varepsilon \nu \alpha^3 (\varepsilon \nu + \|\nabla \times \tilde{\boldsymbol{\theta}}_i^{(0),\varepsilon}\|_{L^2(\Omega)} + \|\nabla \times \tilde{\boldsymbol{\theta}}_j^{(0),\varepsilon}\|_{L^2(\Omega)})$. Both $\mathcal{N}^{(0)}$ and $\mathcal{N}^{(0),hp}$ (as well as Lemma 5.3, Equation (56a)) are purely magnetostatic and independent of the eddy-current frequency parameter $\nu > 0$.
- **Counterexample**: `Papers.arxiv_2502_13038.thm_5_5_eq_36a_spurious_nu_counterexample` (`DiscretizationError.lean`) constructs concentric balls $B(0, 1) \subset B(0, 2) \subset \mathbb{R}^3$, a conforming subspace $X^{hp} \subset \mathbf{H}_0(\mathrm{curl}, \Omega)$, and genuine weak fields $\tilde{\boldsymbol{\theta}}^{(0)} \in X$ (weakly divergence-free on $\Omega \setminus \overline{B}$) and $\tilde{\boldsymbol{\theta}}^{(0),\varepsilon} = \tilde{\boldsymbol{\theta}}^{(0),hp} \in X^{hp}$ such that $|(\mathcal{N}^{(0)} - \mathcal{N}^{(0),hp})_{00}| > 0$ is fixed while the printed right-hand side becomes strictly smaller for sufficiently small $\nu > 0$ and large $N_{\mathrm{dof}}$.
- **Repaired theorem**: `Papers.arxiv_2502_13038.thm_5_5_mptN0_full_error_le` (`DiscretizationError.lean`), matching Lemma 5.3 (Equation (56a)) and Lemma 5.4 without $\nu$ in the magnetostatic bound.

---

### 4. Discrete Commutator `Z^{hp}(ν)` in Section 5.3 (`mptnumanalpaperv8.tex:1135`)

- **Source statement**: Line 1135 writes $\mathcal{Z}^{hp}(\nu) := [\mathcal{N}^{(0),hp}, \mathcal{I}^{hp}(\nu)]$, duplicating $\mathcal{Z}^{(0),hp}(\nu)$ on line 1136, whereas $\mathcal{Z}(\nu) = [\mathcal{R}(\nu), \mathcal{I}(\nu)]$ (Section 5, line 761) has discrete counterpart $[\mathcal{R}^{hp}(\nu), \mathcal{I}^{hp}(\nu)]$.
- **Counterexample**: `Papers.arxiv_2502_13038.mptCommZ_line_1135_typo_counterexample` (`DiscretizationError.lean`) exhibits symmetric $3 \times 3$ tensors with $\mathcal{R}^{hp} = \mathcal{R}$, $\mathcal{I}^{hp} = \mathcal{I}$, and $\mathcal{N}^{(0),hp} = \mathcal{N}^{(0)} = 0$ where $\|\mathcal{Z} - [\mathcal{N}^{(0),hp}, \mathcal{I}^{hp}]\|_F > 0$ even at zero discretization and regularization error.
- **Repaired theorem**: `Papers.arxiv_2502_13038.mptCommZ_full_error_le` (`DiscretizationError.lean`), bounding $\|\mathcal{Z} - [\mathcal{R}^{hp}, \mathcal{I}^{hp}]\|_F$.

---

### 5. Cardano–Smith Discriminant in Appendix A (`mptnumanalpaperv8.tex:1587`)

- **Source statement**: Line 1587 writes $3\phi = \tan^{-1}(\sqrt{p^2 - q^2}/q)$ where $3m = \mathrm{tr}(A)$, $2q = \det(A - mI)$, and $6p = \|A - mI\|_F^2$. Since $p$ has homogeneity $2$ and $q$ has homogeneity $3$ in $A - mI$, the homogeneous nonnegative quantity from Smith (1961) is $p^3 - q^2 \ge 0$ rather than $p^2 - q^2$.
- **Counterexample**: `Papers.arxiv_2502_13038.cardano_discriminant_erratum_counterexample` (`SymmetricEigensystem.lean`) shows that for $A = \mathrm{diag}(4, -1, -3)$, $p^2 - q^2 = -155/9 < 0$ whereas $p^3 - q^2 = 1225/27 > 0$.
- **Repaired theorem**: `Papers.arxiv_2502_13038.cardanoQ_sq_le_cardanoP_cube` (`SymmetricEigensystem.lean`), proving $q^2 \le p^3$ for every real symmetric $3 \times 3$ matrix.

---

### 6. Factor of `2` and Ordering in Cardano–Smith Eigenvalues in Appendix A (`mptnumanalpaperv8.tex:1582–1585`)

- **Source statement**: The explicit eigenvalue formulas in Appendix A (lines 1582–1585) write $\lambda_1(A) = m + \sqrt{p}\cos\phi$, $\lambda_2(A) = m - \sqrt{p}(\cos\phi + \sqrt{3}\sin\phi)$, and $\lambda_3(A) = m - \sqrt{p}(\cos\phi - \sqrt{3}\sin\phi)$, omitting the factor of $2$ in $\lambda_1(A) = m + 2\sqrt{p}\cos\phi$ and interchanging $\lambda_2$ and $\lambda_3$ relative to decreasing order $\lambda_1 \ge \lambda_2 \ge \lambda_3$ on $\phi \in [0, \pi/3]$.
- **Counterexample**: `Papers.arxiv_2502_13038.cardano_factor_two_erratum_counterexample` (`SymmetricEigensystem.lean`) shows that for $A = \mathrm{diag}(3, 0, -3)$, the printed value $m + \sqrt{p}\cos\phi = 3/2$ is not a root of the characteristic polynomial of $A$.
- **Repaired theorem**: `Papers.arxiv_2502_13038.cardano_eigenvalues₀` (`SymmetricEigensystem.lean`), proving that `cardanoEig₁`, `cardanoEig₂`, and `cardanoEig₃` recover the exact decreasingly ordered eigenvalues $\lambda_1(A) \ge \lambda_2(A) \ge \lambda_3(A)$ for every real symmetric $3 \times 3$ matrix.

---

### 7. Linear Independence Condition for Cross-Product Eigenvectors in Appendix A (`mptnumanalpaperv8.tex:1608`)

- **Source statement**: Line 1608 states that for $B = A - \lambda_i I = (u\;\;v\;\;w)$, "provided $u$ and $v$ are linearly dependent, the coefficients of $q_i = u \times v$ ... are also those of the eigenvector $q_i$" and "If $u$ and $v$ are not linearly dependent then $u \times v = 0$". Linear dependence and linear independence are transposed here: $u \times v \ne 0$ holds if and only if $u$ and $v$ are linearly independent.
- **Counterexample**: `Papers.arxiv_2502_13038.cross_eigenvector_erratum_counterexample` (`SymmetricEigensystem.lean`) shows that for $A = \mathrm{diag}(3, 2, 1)$ at $\lambda = 3$, the first two columns $u = (0, 0, 0)^\top$ and $v = (0, -1, 0)^\top$ of $B = A - 3I$ are linearly dependent and satisfy $u \times v = 0$.
- **Repaired theorem**: `Papers.arxiv_2502_13038.cross_col_eigenvector_of_linearIndependent` (`SymmetricEigensystem.lean`), proving that whenever $\det(A - \lambda I) = 0$ and two columns of $A - \lambda I$ are linearly independent, their cross product is a nonzero eigenvector of $A$ with eigenvalue $\lambda$.

---

### 8. Tilded Perturbation Field in Appendix B Penalty Indicator (`mptnumanalpaperv8.tex:1645–1648, 1673–1676`)

- **Source statement**: The magnetostatic regularization penalty identity and a-posteriori indicator in Appendix B (lines 1645–1648 and 1673–1676) write the penalty integral using the untilded total field $\boldsymbol{\theta}^{(0),\varepsilon} = \tilde{\boldsymbol{\theta}}^{(0),\varepsilon} + \mathbf{e} \times \boldsymbol{\xi}$ (and repeated index $j$ in the indicator on lines 1673–1676), $|(\mathcal{N}^{(0)})_{ij} - (\mathcal{N}^{(0),\varepsilon})_{ij}| = |\frac{\varepsilon\alpha^3}{4}\int_\Omega \boldsymbol{\theta}_j^{(0),\varepsilon} \cdot \boldsymbol{\theta}_j^{(0),\varepsilon}\,\mathrm{d}\boldsymbol{\xi}|$. Because the $\varepsilon$-penalty in the regularized weak formulation of Appendix B acts on the perturbation $\tilde{\boldsymbol{\theta}}_i^{(0),\varepsilon}$, integration by parts yields $\frac{\varepsilon\alpha^3}{4}\int_\Omega \tilde{\boldsymbol{\theta}}_i^{(0),\varepsilon} \cdot \tilde{\boldsymbol{\theta}}_j^{(0),\varepsilon}\,\mathrm{d}\boldsymbol{\xi}$.
- **Counterexample**: `Papers.arxiv_2502_13038.erratum_appendix_b_missing_tilde_counterexample` (`AposterioriIndicators.lean`) shows that on concentric balls $B(0, 1) \subset B(0, 2) \subset \mathbb{R}^3$ at non-magnetic permeability $\mu_r = 1$, $\tilde{\boldsymbol{\theta}}^{(0)} = \tilde{\boldsymbol{\theta}}^{(0),\varepsilon} = 0$ solves both weak problems with $(\mathcal{N}^{(0)} - \mathcal{N}^{(0),\varepsilon})_{00} = 0$, whereas the untilded integral `aposterioriIndN0PaperUntilded` is strictly positive due to the background field $\mathbf{e}_1 \times \boldsymbol{\xi}$.
- **Repaired theorem**: `Papers.arxiv_2502_13038.mptN0AltMatrix_eq_mptN0Matrix_add_penalty` and `Papers.arxiv_2502_13038.aposterioriIndN0` (`AposterioriIndicators.lean`).

---

### 9. Fourth Commutator Term in Appendix B Commutator Indicator, Equation (97c) (`mptnumanalpaperv8.tex:1709–1711`)

- **Source statement**: The linearized Frobenius commutator indicator in Appendix B (Equation (97c), lines 1709–1711) defines the bound for $\tilde{\mathcal{Z}} = [\mathcal{N}^0 + \mathcal{R}, \mathcal{I}]$ as
  $$2\,\|\mathcal{R} - \mathcal{R}^\varepsilon\|_F\,\|\mathcal{I}^\varepsilon\|_F + 2\,\|\mathcal{I} - \mathcal{I}^\varepsilon\|_F\,\|\mathcal{R}^\varepsilon\|_F + 2\,\|\mathcal{N}^0 - \mathcal{N}^{0,\varepsilon}\|_F\,\|\mathcal{I}^\varepsilon\|_F,$$
  omitting $2\,\|\mathcal{N}^{0,\varepsilon}\|_F\,\|\mathcal{I} - \mathcal{I}^\varepsilon\|_F$ (which is present in the Section 5.2 commutator regularization bound and in `commErrorIndZtilde`).
- **Counterexample**: `Papers.arxiv_2502_13038.erratum_appendix_b_eq_43c_missing_N0_counterexample` (`AposterioriIndicators.lean`) constructs real symmetric $3 \times 3$ matrices with $\mathcal{N}^0 = \mathcal{N}^{0,\varepsilon}$, $\mathcal{R} = \mathcal{R}^\varepsilon = 0$, and $\mathcal{I} \ne \mathcal{I}^\varepsilon$ for which the printed three-term expression equals $0$ while $\|\tilde{\mathcal{Z}} - \tilde{\mathcal{Z}}^\varepsilon\|_F > 0$.
- **Repaired theorem**: `Papers.arxiv_2502_13038.aposterioriCommIndZtilde` and `Papers.arxiv_2502_13038.frobenius_commutator_error_le_aposteriori_add_quad` (`AposterioriIndicators.lean`).

---

### 10. Tilded Tensor $\tilde{\mathcal{R}}$ in Section 5.2, Equation (62) (`mptnumanalpaperv8.tex:1012–1025`)

- **Source statement**: Equation (62) (lines 1019–1024) writes
  $$\|\tilde{\mathcal{Z}} - \tilde{\mathcal{Z}}^\varepsilon\|_F \le C\alpha^3 \varepsilon \left(\|\mathcal{I}\|_F + \|\mathcal{I}^\varepsilon\|_F + \nu\left(\|\mathcal{I}\|_F + \nu\|\mathcal{R}^\varepsilon\|_F + \nu\|\mathcal{R}\|_F + \|\mathcal{I}^\varepsilon\|_F\right)\right),$$
  printing $\|\mathcal{R}^\varepsilon\|_F$ and $\|\mathcal{R}\|_F$ instead of $\|\tilde{\mathcal{R}}^\varepsilon\|_F$ and $\|\tilde{\mathcal{R}}\|_F$ even though $\tilde{\mathcal{R}} = \mathcal{N}^0 + \mathcal{R}$ enters the intermediate triangle inequality on lines 1015–1016.
- **Counterexample**: `Papers.arxiv_2502_13038.mptCommZtilde_printed_R_without_tilde_counterexample` (`MPTErrorIndicators.lean`) constructs concentric balls $B(0, 1) \subset B(0, 2) \subset \mathbb{R}^3$ at $\alpha = \mu_r = \nu = 1$ with an exact solution $\boldsymbol{\theta}^{(1)} = 0$ ($\mathcal{R} = 0$, $\mathcal{I} = 0$) and $\mathcal{N}^0_{00} \ge \mathcal{N}^0_{11} + 1$, together with $\boldsymbol{\theta}^{(1),\varepsilon}$ producing rank-one commuting $\mathcal{R}^\varepsilon, \mathcal{I}^\varepsilon = \Theta(\varepsilon^2)$ such that $\|\tilde{\mathcal{Z}} - \tilde{\mathcal{Z}}^\varepsilon\|_F = \Theta(\varepsilon^2)$ while the printed right-hand side is $O(C \varepsilon^3)$, refuting the printed bound for every $C > 0$ at sufficiently small $\varepsilon > 0$.
- **Repaired theorem**: `Papers.arxiv_2502_13038.mptCommZtilde_eps_rate_le` (`MPTErrorIndicators.lean`), replacing $\|\mathcal{R}^\varepsilon\|_F$ and $\|\mathcal{R}\|_F$ with $\|\tilde{\mathcal{R}}^\varepsilon\|_F$ and $\|\tilde{\mathcal{R}}\|_F$.

---

### 11. Coefficient of $\mathcal{N}^{\sigma_*}$ in Appendix B (`mptnumanalpaperv8.tex:1618`)

- **Source statement**: Appendix B (line 1618) prints $(\mathcal{N}^{\sigma_*})_{ij} - \frac{\alpha^3}{4}\int_B (1 - \mu_r^{-1}) \mathbf{e}_i \cdot \nabla \times \boldsymbol{\theta}_j^{(1)}\,\mathrm{d}\boldsymbol{\xi}$ (with an omitted `=` and coefficient $-\frac{\alpha^3}{4}$), whereas the complex splitting $\mathcal{N}^{\sigma_*} - \mathcal{C}^{\sigma_*} = \mathcal{R} + \mathrm{i}\mathcal{I}$ requires $+\frac{\alpha^3}{2}$.
- **Counterexample**: `Papers.arxiv_2502_13038.erratum_appendix_b_nsigma_coeff_counterexample` (`AposterioriIndicators.lean`) exhibits a smooth $\mathbf{H}_0(\mathrm{curl}, \Omega)$ field on concentric balls $B(0, 1) \subset B(0, 2)$ at $\alpha = 1, \mu_r = 2$ for which the printed `mptNsigmaMatrixPrinted` is strictly negative while the true `mptNsigmaMatrix` is strictly positive, and shows that replacing `mptNsigmaMatrix` by `mptNsigmaMatrixPrinted` breaks $\mathcal{N}^{\sigma_*} - \mathcal{C}^{\sigma_*} = \mathcal{R} + \mathrm{i}\mathcal{I}$ for any weak solutions with $(\mathcal{N}^{\sigma_*})_{ij} \ne 0$.
- **Repaired theorem**: `Papers.arxiv_2502_13038.mptNsigmaMatrix` and `Papers.arxiv_2502_13038.mptNsigmaMatrix_sub_mptCsigmaMatrix_eq` (`AposterioriIndicators.lean`).

---

### Quantitative Asymptotic Regimes and Variational Test Spaces

- **Small-angle asymptotic regimes (Lemmas 3.1 and 3.4)**: The pointwise and uniform estimates in `ApproximateDistances.lean` and `CommutatorApproximations.lean` make the small-angle regime explicit via $|\theta| \le 1$ so that $d_R(Q_A, Q_B) = |\theta|$ and $|\theta|^4 \le |\theta|^3$. The companion asymptotic theorems `riemannianDistSO3_sq_approx_minAbsDE_isBigO` and `riemannianDistSO3_sq_approx_commutatorDist_isBigO` express the same estimates directly via `Asymptotics.IsBigO (nhds 0)` ($=O(\theta^3)$ as $\theta \to 0$) with no explicit $|\theta| \le 1$ cutoff.
- **Perturbation thresholds (Section 3.5, Lemmas 3.6–3.7, and Remark 3.8)**: In `PerturbationSensitivity.lean`, `lemma_3_6_cos_dr_df_perturbation`, `lemma_3_6_minSignRotDist_perturbation`, and `lemma_3_7_semimetric_perturbation` (stated for general $n \times n$ symmetric matrices) quantify the paper's "sufficiently small $\varepsilon > 0$" hypothesis existentially as $\exists \varepsilon_0 > 0,\,\forall \varepsilon \in [0, \varepsilon_0]$, while `exists_aligned_perturbed_spectral_so3` uses $0 \le \varepsilon \le \mathrm{minEigGap3}(A) / 16$ and `remark_3_8_normMatrix_perturbation` fixes the quantitative window $0 \le \varepsilon \le 1$.
- **Regularization rate regimes (Section 5.2)**: `mptCommZ_eps_rate_le`, `mptCommZ0_eps_rate_le`, and `mptCommZtilde_eps_rate_le` (`MPTErrorIndicators.lean`) quantify the paper's leading-order regime ($\varepsilon \ll 1$) via $\varepsilon \le 1$ and $\varepsilon \nu \le 1$, which is mathematically required to absorb quadratic $\varepsilon^2$ and $(\varepsilon\nu)^2$ terms from Lemma 5.3 into an $(\varepsilon, \nu)$-independent constant $C$.
- **Equivalent $\mathbf{H}_0(\mathrm{curl}, \Omega)$ test space in `IsMPTEddyWeakSol`**: In `MagneticPolarizability.lean`, `IsMPTEddyWeakSol` imposes the exterior Coulomb gauge $\nabla \cdot \boldsymbol{\theta}_i^{(1)} = 0$ in $\Omega \setminus \overline{B}$ while testing against all $\mathbf{w} \in \mathbf{H}_0(\mathrm{curl}, \Omega)$ rather than only the exterior divergence-free subspace $X$. Because every gradient field $\mathbf{w} = \nabla \varphi$ with $\varphi \in H_0^1(\Omega \setminus \overline{B})$ satisfies $\nabla \times \mathbf{w} = 0$ and vanishes on $B$, testing against all $\mathbf{H}_0(\mathrm{curl}, \Omega)$ is mathematically equivalent to testing against $X$ (via $H_0^1(\Omega \setminus \overline{B})$ gradient projection) and permits direct testing with smooth compactly supported cutoffs.
