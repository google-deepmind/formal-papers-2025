# Trigonometric Interpolation Based Approach for Second Order Fredholm Integro-Differential Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2508.09413v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Trigonometric Interpolation Based Approach for Second Order Fredholm Integro-Differential Equations*
- **Author(s)**: Xiaorong Zou
- **Copyright**: Copyright © 2025 Xiaorong Zou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.09413 (`arXiv:2508.09413v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, algorithms, exact algebraic equivalences,
integration-by-parts theorems, kernel integrability proofs, boundary-condition rank verifications,
manufactured solutions, and intended-domain witnesses in Sections 1–4 of `IDE_Fredholm.tex`
(`arXiv:2508.09413v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), reusing canonical trigonometric collocation and periodic extension carriers from
`PaperLib` (`PaperLib.NumericalAnalysis.Collocation.SineInterpolation`,
`PaperLib.NumericalAnalysis.Collocation.SineCollocation`,
`PaperLib.Analysis.PeriodicExtension.Gluing`, and
`PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian`):

- **Section 1 & Section 3 (FIDE BVP, cut-off extension, spectral collocation)**: Classical `C²`
  second-order linear Fredholm integro-differential boundary value problems, translation invariance,
  cut-off extension on `[0, b]` and restriction back to `[s, e]`, smooth `C^K` odd `2b`-periodic
  extension (`exists_contDiff_odd_periodic_extension_of_isExtendedFIDESolution`), doubly integrated
  trigonometric ansatz `(z̃_M, ũ_M, ṽ_M)`, mode-grid bijection, spectral integration matrix `Θ`,
  discrete ODE equivalence, and spectral differentiation matrix `A` (`U_e = A V_e` for all even
  `M ≥ 2` and dyadic `M = 2^q`).
- **Section 2 (1D & 2D trigonometric interpolation)**: Existence and uniqueness of odd periodic sine
  polynomial interpolation on `2M` nodes (`main_thm`), complex IFFT coefficient identity (including
  vanishing of the zero-frequency and Nyquist imaginary parts), non-periodic cut-off sine
  interpolation, two-stage tensor-product 2D interpolation (`alg:dim2`), commutativity of stages,
  exact vanishing of the normalized grid-point error `err_g`, `S_g ⊆ S_e`, extended error metric
  `err_e`, and benchmark witnesses on `[2, 3]²`.
- **Subsections 3.1–3.3 (Continuous and weakly singular kernels, `Alg:FIDE`)**: Direct bridge from
  2D cut-off sine interpolation (`nonperiodicSineInterp2D`) to continuous-kernel discretization
  (`sineKernel2D`), exact closed-form integration weights (`w_{-1}, w_0, W`), grid-value
  linearization `G = C_0 v_0 + C_M v_M + C_{rest} V`; weakly singular power-law kernels
  `|x - y|^γ` (`γ > -1`), exact primitives `k₁, k₂`, two-fold integration by parts across the
  singularity `t = x` for both Volterra (`∫_s^x`) and Fredholm (`∫_s^e`) integrals (including on
  extended FIDE solutions), exact `(M + 1) × (M + 1)` linear system equivalences for Algorithm
  `Alg:FIDE`, and concrete nonsingular Section-4-aligned Dirichlet witnesses (`IsUnit Φ.det`) for
  both continuous and singular (`γ = -1/2`) Fredholm systems.
- **Section 4 (Benchmark problems and manufactured solutions)**: Continuity and interval
  integrability (including `γ > -1`) for all four Table 1 test kernels (`K₁, K₂, Exp, Sin`),
  full-rank (`rank = 2`) proofs for all four Table 5 boundary matrices (`Neumann, Dirichlet, Mix₁,
  Mix₂`), manufactured FIDE solution verification for all four test functions
  (`cos(πx/2), cos(3πx/2), e^x, x^2`), the normalized maximum error `max_e`, and joint
  intended-domain witnesses (both continuous and `C^∞` smooth cut-off) for
  `IsExtendedFIDESolution` restricting to `IsFIDESolution`.

The empirical floating-point convergence measurements reported in Tables 2–4 (Section 2.2) and
Tables 6–12 (Subsections 4.1–4.2) are numerical experiments rather than mathematical theorems and
are not reproduced as tabular floating-point assertions.

## Formalization Notes

The following six discrepancies between literal displayed formulas in
`IDE_Fredholm.tex` (`arXiv:2508.09413v1`) and the exact identities
required by the derivations and algorithms are accompanied by compiling counterexamples on genuine
intended-domain parameters and proved in repaired form:

1. **Normalization of `O` and missing right factor in `Θ` (`IDE_Fredholm.tex:308`, `arXiv:2508.09413v1`)**:
   Line 308 writes `O = √(M / 2) S` and `Θ = O · diag(1 / K²)`, whereas `S² = (M / 2) I` requires
   `O = √(2 / M) S` and `Θ = O · diag(1 / K²) · O` for Eq. (20) (`IDE_Fredholm.tex:339`).
   - Counterexample (`M = 4, b = 4`, `B = (1, 0, 0)ᵀ`, yielding `√2 / 2 ≠ 29 √2 / 36`):
     `Papers.arxiv_2508_09413.counterexample_thetaMatrixLiteral`.
   - Repaired declarations: `Papers.arxiv_2508_09413.orthoSineMatrix`,
     `Papers.arxiv_2508_09413.thetaMatrix`, `Papers.arxiv_2508_09413.thetaMatrix_mul_inv`, and
     `Papers.arxiv_2508_09413.collocDynamic_iff_discreteODE`.
2. **Argument order of `cot(k, i)` in interior rows of `A` (`IDE_Fredholm.tex:324–327, 335`, `arXiv:2508.09413v1`)**:
   Lines 324–327 write `cot(i, :)` (row index first) in interior rows `0 < i < M`, flipping the odd
   difference term `Cot((k - i) π / N)` in `cot(k, i)` (line 335) and breaking `U_e = A V_e`.
   - Counterexample (`M = 4, b = 4`, `B = (1, 0, 0)ᵀ`, node `i = 1`, `-2 √2 / π ≠ 4 / π`):
     `Papers.arxiv_2508_09413.counterexample_diffMatrixLiteral`.
   - Repaired declarations: `Papers.arxiv_2508_09413.diffMatrix`,
     `Papers.arxiv_2508_09413.ansatzDerivExtVec_eq_diffMatrix_mulVec`, and
     `Papers.arxiv_2508_09413.ansatzDerivExtVec_eq_diffMatrix_mulVec_pow_two`.
3. **Off-diagonal indicator `δ_{n ≠ l}` in continuous-kernel weight `w_{jl}` (`IDE_Fredholm.tex:360–361`, `arXiv:2508.09413v1`)**:
   Line 360 writes `δ_{n ≠ l}` instead of `δ_{j ≠ l}` (immediately beside `δ_{j = l}` on line 361),
   dropping the `(j - l)`-frequency integral term whenever `l = n` and `j ≠ l`.
   - Counterexample (`[s, e] = [1, 3], b = 4, M = 8, m = 2, n = 4, j = 2, l = 4`, `-1 / 48 ≠ -1 / 12`
     and `2 / (3 π³) ≠ 8 / (3 π³)`): `Papers.arxiv_2508_09413.counterexample_contWeightMatLiteral`.
   - Repaired declarations: `Papers.arxiv_2508_09413.contWeightMat`,
     `Papers.arxiv_2508_09413.contIntegral_sin_mul_sin_div_sq_eq_contWeightMat`,
     `Papers.arxiv_2508_09413.contIntegralVec_eq_mode_form`, and
     `Papers.arxiv_2508_09413.contIntegralVec_eq_linear`.
4. **Exponent in second primitive `k₂` of `|x - y|^γ` (`IDE_Fredholm.tex:406`, `arXiv:2508.09413v1`)**:
   Line 406 prints `k₂(x, y) = ((1 + γ)(2 + γ))⁻¹ |x - y|^((1 + γ)(2 + γ))` instead of exponent
   `2 + γ`.
   - Counterexample (`γ = -1 / 2, x = 1, y = 2`, `1 ≠ 2`):
     `Papers.arxiv_2508_09413.counterexample_powerKernelPrim2Literal`.
   - Repaired declarations: `Papers.arxiv_2508_09413.powerKernelPrim2`,
     `Papers.arxiv_2508_09413.hasDerivAt_powerKernelPrim2`, and
     `Papers.arxiv_2508_09413.fredholm_two_fold_ibp_powerKernel`.
5. **Volterra upper limit and omitted `μ(x)` factor in Eq. (24) (`IDE_Fredholm.tex:409–411, 417–441`, `arXiv:2508.09413v1`)**:
   Line 410 prints `g(x, v) = -v(s) k₁(x, s) + u(s) k₂(x, s) + μ(x) ∫_s^x k₂(x, t) z(t) dt` and
   carries the Volterra upper limit `x` (`x_k`) through Eqs. (25)–(26) and `Alg:FIDE` Step 3(c),
   omitting `μ(x)` on the boundary terms and (for Fredholm integrals on `[s, e]`) the upper-endpoint
   terms `μ(x)(v(e) k₁(x, e) - u(e) k₂(x, e) + ∫_x^e k₂(x, t) z(t) dt)`.
   - Counterexample (`[s, e] = [1, 3], γ = -1 / 2, v ≡ 1, x = 2`, `4 ≠ 2` for both Fredholm `μ ≡ 1`
     and Volterra `μ ≡ 2`): `Papers.arxiv_2508_09413.counterexample_singularIntegralLiteral`.
   - Repaired declarations: both the Volterra (`Papers.arxiv_2508_09413.volterra_two_fold_ibp`,
     `Papers.arxiv_2508_09413.singVolterraIntegralVec_eq_linear`,
     `Papers.arxiv_2508_09413.singVolterraFideSystem_iff_colloc_and_bc`) and full Fredholm
     (`Papers.arxiv_2508_09413.fredholm_two_fold_ibp`,
     `Papers.arxiv_2508_09413.singFredholmIntegralVec_eq_linear`,
     `Papers.arxiv_2508_09413.singFredholmFideSystem_iff_colloc_and_bc`, incorporating `C_m`
     and `C_{m+n}`) discretizations.
6. **Omitted diagonal indicator `δ_{j = l}` in singular weight `w^k(j, l)` (`IDE_Fredholm.tex:422–423`, `arXiv:2508.09413v1`)**:
   Line 423 omits `δ_{j = l}` on `(π / b)(x_k - s)` in `w^k(j, l)`, adding an extraneous
   `(π / b)(x_k - s)` to every off-diagonal entry `j ≠ l`.
   - Counterexample (`M = 4, b = 4, m = 1, k = 1, j = 0, l = 1`, `π / 4` discrepancy):
     `Papers.arxiv_2508_09413.counterexample_singVolterraWeightMatLiteral`.
   - Repaired declarations: `Papers.arxiv_2508_09413.singWeightMat`,
     `Papers.arxiv_2508_09413.singVolterraWeightMat`,
     `Papers.arxiv_2508_09413.singFredholmWeightMat`,
     `Papers.arxiv_2508_09413.sing_integral_sin_mul_sin`, and
     `Papers.arxiv_2508_09413.singVolterraIntegralVec_eq_modeSum`.

Additional minor source notation and cross-reference conventions handled directly in the Lean
statements and docstrings:
- `IDE_Fredholm.tex:128, 131–144, 176`: `alg:dim2` writes `z_{jk} := f(x_j, y_k)` before shifting
  by `(o_1, o_2)`, refers to `C_1` as `M_1 × M_2` while transforming along `N_2 = 2 M_2` nodes in
  `y` (with stated cost `N_2 N_1 log₂(N_1)`), displays `h_1, h_2` as indicators on `[s_i, e_i]`, and
  denotes the shifted grid `{(o + j b / M, o + k b / M)} ∩ [s, e]^2` by `S_g`.
- `IDE_Fredholm.tex:351, 388`: line 351 prints `a_1 + a_0` for `a_{-1} + a_0 t` inside the
  integrand (immediately resolved into `w^j_{-1} a_{-1} + w^j_0 a_0` on line 352), and line 388
  prints `\dot W` for `W`.
- `IDE_Fredholm.tex:448, 458`: lines 448 and 458 cite `\ref{eq:ode_discrete_nonlinear}` (Eq. (20))
  where the second boundary condition Eq. (9) (`\ref{eq:nonlinear_ode_order2:neum_F}`) governs row
  `M`, matching lines 454 and 462–463.

## Module Map

| Source section (`IDE_Fredholm.tex`) | Lean module | Main results |
| :--- | :--- | :--- |
| Section 2 (`main_thm`, Eqs. (4)–(6), `alg:dim2`, `err_g`, `err_e`) | `Papers/arxiv_2508_09413/TrigInterpolation.lean` | `existsUnique_sinePoly_interp_of_odd_periodic`, `neg_one_pow_mul_oddSineCoeff_eq_two_mul_im_discreteIFFT`, `discreteIFFT_zero_im`, `discreteIFFT_half_im`, `nonperiodicSineInterp_eq_at_shifted_grid`, `existsUnique_sinePoly2D_interp_of_biOddPeriodic`, `gridMaxError2D_eq_zero`, `extendedMaxError2D_self_eq_zero`, `extendedMaxError2D_pos_of_ne_on_grid`, `benchmark_exp_interp2D_witness`, `benchmark_exp_extendedMaxError2D_witness` |
| Section 1 Eqs. (1)–(3), Section 3 Eqs. (7)–(18), (20) | `Papers/arxiv_2508_09413/AnsatzCollocation.lean` | `IsFIDESolution`, `IsExtendedFIDESolution`, `isFIDESolution_of_isExtendedFIDESolution`, `isFIDESolution_comp_add_right`, `exists_contDiff_odd_periodic_extension_of_isExtendedFIDESolution`, `recoverModeB_ansatzV`, `ansatzExtVec_recoverModeB`, `thetaMatrix_mul_inv`, `collocDynamic_iff_discreteODE`, `counterexample_thetaMatrixLiteral` |
| Section 3 Eq. (19) (`U_e = A V_e`) | `Papers/arxiv_2508_09413/DiffMatrix.lean` | `truncCot`, `cotPair`, `diffMatrix`, `diffMatrix_eq_spectralFirstDerivMatrix`, `ansatzDerivExtVec_eq_diffMatrix_mulVec`, `ansatzDerivExtVec_eq_diffMatrix_mulVec_pow_two`, `counterexample_diffMatrixLiteral` |
| Subsection 3.3 (`Alg:FIDE`, Eqs. (27)–(28)) | `Papers/arxiv_2508_09413/LinearSystem.lean` | `fideRhsVec`, `fideBaseMatrix`, `fideColUpdateMatrix`, `fideSystemMatrix`, `fideSystem_iff_colloc_and_bc`, `fideSystem_iff_recovered_ansatz`, `existsUnique_ansatz_of_isUnit_det` |
| Subsection 3.1 Eqs. (21)–(23) & `Alg:FIDE` | `Papers/arxiv_2508_09413/ContinuousKernel.lean` | `nonperiodicSineInterp2D_eq_sineKernel2D_of_origin_zero`, `contIntegralVec_eq_mode_form`, `contIntegralVec_eq_linear`, `contFideSystem_iff_colloc_and_bc`, `contFideSystem_existsUnique_of_isUnit_det`, `contFideSystem_nonsingular_witness`, `counterexample_contWeightMatLiteral` |
| Subsection 3.2 Eqs. (24)–(26) & Step 3(c) | `Papers/arxiv_2508_09413/SingularKernel.lean` | `hasDerivAt_powerKernelPrim1`, `hasDerivAt_powerKernelPrim2`, `volterra_two_fold_ibp_powerKernel`, `fredholm_two_fold_ibp_powerKernel`, `fredholm_two_fold_ibp_powerKernel_of_isExtendedFIDESolution`, `singVolterraFideSystem_iff_colloc_and_bc`, `singFredholmFideSystem_iff_colloc_and_bc`, `singFredholmFideSystem_existsUnique_of_isUnit_det`, `singFredholmFideSystem_nonsingular_witness`, `counterexample_powerKernelPrim2Literal`, `counterexample_singularIntegralLiteral`, `counterexample_singVolterraWeightMatLiteral` |
| Table 1, Section 4 Eqs. (29)–(32), Table 5 | `Papers/arxiv_2508_09413/NumericalBenchmarks.lean` | `intervalIntegrable_testKernelK1_mul`, `intervalIntegrable_testKernelK2_mul`, `rank_bcNeumann`, `rank_bcDirichlet`, `rank_bcMix1`, `rank_bcMix2`, `section4_manufactured_fide_solutions`, `solutionMaxError_self_eq_zero`, `extended_fide_joint_nonvacuity_witness`, `extended_fide_smooth_extension_nonvacuity_witness` |
| Umbrella export | `Papers/arxiv_2508_09413.lean` | Re-exports all seven modules |
