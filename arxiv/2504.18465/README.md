# Generalized Chebyshev Acceleration

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nurgül Gökgöz, *"Generalized Chebyshev Acceleration"*, `arXiv:2504.18465v1` (`2025-04-25`), <https://arxiv.org/abs/2504.18465>.

## Source & Attribution

- **Title**: *Generalized Chebyshev Acceleration*
- **Author(s)**: Nurgül Gökgöz
- **Copyright**: Copyright © 2025 Nurgül Gökgöz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.18465 (`arXiv:2504.18465v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All mathematical definitions, recurrences, spectral characterizations, error identities, operator-norm bounds, convergence theorems, and concrete $4 \times 4$ linear systems in `chebyacc.tex` are formalized in Lean 4 inside `namespace Papers.arxiv_2504_18465`, built atop `Mathlib` and the reusable `PaperLib` carriers `Matrix.diagPart`, `Matrix.strictLowerNegPart`, `Matrix.strictUpperNegPart`, `Matrix.jacobiMatrix`, `Matrix.IsMatrixSplitting`, `Matrix.splittingIterMatrix`, `Matrix.splittingStep` (`PaperLib.NumericalAnalysis.LinearAlgebra.Splitting`) and `Complex.a2Cosine`, `Complex.steinerDeltoid`, `Complex.chebyshevA2Bivar`, `Complex.chebyshevA2MvPoly`, `Complex.chebyshevA2`, `Complex.steinerCubic`, `Complex.steinerDiscriminant` (`PaperLib.NumericalAnalysis.Approximation.SteinerDeltoid`).

The rounded 3-decimal floating-point iterate tables in Examples 1 and 2 (`chebyacc.tex:175–200, 324–354`) and empirical geometric-mean remarks (`chebyacc.tex:221, 379`) are floating-point numerical illustrations outside exact algebraic proof scope.

## Modules & Main Declarations

- **`Papers.arxiv_2504_18465.SemiIterative`** ([`SemiIterative.lean`](Papers/arxiv_2504_18465/SemiIterative.lean)):
  - Jacobi decomposition $A = L + D + U$ (`strictLowerPart`, `strictUpperPart`, `eq_strictLowerPart_add_diagPart_add_strictUpperPart`, `jacobiMatrix_eq_neg_inv_diagPart_mul_add`, `jacobiRhs`, `jacobi_fixedPoint_iff`).
  - Stationary iteration and error recurrences (`stationaryIter`, `stationaryError`, `stationaryError_eq_pow_mulVec`, `stationaryError_eq_sum_eigenvectors`).
  - Spectral convergence criteria (`forall_tendsto_stationaryError_zero_iff_spectralRadius_lt_one`, `forall_tendsto_pow_mulVec_zero_iff_forall_norm_lt_one`).
  - Semi-iterative sequences, consistency condition, polynomial error identity, and operator-norm bound (`semiIterativeSeq`, `semiIterativeSeq_fixedPoint_iff_sum_eq_one`, `semiIterativeError`, `semiIterativePoly`, `semiIterativeError_eq_aeval_mulVec`, `semiIterativeError_eq_sum_eigenvectors`, `norm_semiIterativeError_le`).

- **`Papers.arxiv_2504_18465.ChebyshevAcceleration`** ([`ChebyshevAcceleration.lean`](Papers/arxiv_2504_18465/ChebyshevAcceleration.lean)):
  - Classical Chebyshev polynomials and normalized semi-iterative polynomials (`chebyshev_T_eval_cos`, `chebyshev_T_initial_values`, `chebyshev_T_recurrence`, `chebyshev_T_eval_inv_pos`, `chebyshevSemiIterPoly`, `eval_chebyshevSemiIterPoly`, `eval_one_chebyshevSemiIterPoly`).
  - Recurrences, two-step Chebyshev acceleration process, fixed-point consistency, and convergence (`chebyshevSemiIterPoly_recurrence`, `chebyshevError`, `chebyshevError_recurrence`, `chebyshevAccelIter`, `sub_chebyshevAccelIter_eq_chebyshevError`, `chebyshevAccelIter_fixedPoint`, `abs_eval_chebyshevSemiIterPoly_le`, `tendsto_chebyshevAccelIter`).
  - Explicit counterexamples for the intermediate recurrences at lines 144 and 146 (`printed_chebyshevSemiIter_line144_counterexample`, `printed_chebyshevError_line146_counterexample`).

- **`Papers.arxiv_2504_18465.Example1`** ([`Example1.lean`](Papers/arxiv_2504_18465/Example1.lean)):
  - Example 1 $4 \times 4$ linear system, unique solution, Jacobi matrix, and exact characteristic polynomial factorization (`example1A`, `example1B`, `example1X`, `example1A_mulVec_eq_iff`, `example1A_jacobiMatrix_eq`, `example1A_jacobiRhs_eq`, `example1M_charpoly_eq`, `example1M_isRoot_charpoly_iff`, `example1M_eigenvalue_abs_le_half`).
  - Fox–Parker asymptotic recurrence, $2 \times 2$ block companion matrix, root-modulus bound across $[-\rho, \rho]$, and numerical convergence factor $2 - \sqrt{3}$ (`asymptoticChebyshevIter`, `asymptoticChebyshevError`, `asymptoticCompanionMatrix`, `asymptoticCompanionMatrix_mulVec_error`, `asymptoticCompanionMatrix_mulVec_eigenvector_iff`, `exp_neg_eq_one_sub_sqrt_div_of_cosh_eq_inv`, `asymptoticCompanion_quadratic_at_rho`, `asymptoticCompanion_root_norm_eq_of_abs_le`, `example1_asymptotic_factor`, `printed_asymptoticCompanionMatrix_line213_counterexample`).

- **`Papers.arxiv_2504_18465.GeneralizedChebyshev`** ([`GeneralizedChebyshev.lean`](Papers/arxiv_2504_18465/GeneralizedChebyshev.lean)):
  - Generalized cosine $\Phi(\theta) = (\varphi_1(\theta), \varphi_2(\theta))$ and bivariate $A_2$ Chebyshev mappings $\mathcal{A}_m = (f_m, g_m)$ (`a2CosineSecond`, `a2GeneralizedCosine`, `chebyshevA2SecondBivar`, `chebyshevA2Bivar_eq_second_swap`, `a2ChebyshevMap`, `a2ChebyshevMap_a2GeneralizedCosine_ofReal`, `chebyshevA2_a2Cosine_ofReal`).
  - Explicit low-degree polynomials, counterexample for printed $f_3(x)$, and three-term recurrence (`chebyshevA2_initial_values`, `printed_chebyshevA2_three_counterexample`, `chebyshevA2_recurrence`).
  - Steiner deltoid $\Delta$ quartic characterization, corners at cube roots of unity, invariance, and scaled $p_m(\lambda)$ (`mem_steinerDeltoid_iff_quartic_le_four`, `steinerDeltoid_corners`, `chebyshevA2_mem_steinerDeltoid`, `chebyshevA2_image_steinerDeltoid`, `chebyshevA2_inv_ne_zero_of_norm_lt_one`, `tendsto_norm_inv_chebyshevA2_inv_zero`, `genChebyshevScalar`, `genChebyshevScalar_one`, `genChebyshevScalar_key_recursion`, `genChebyshevScalar_div_recursion`, `norm_genChebyshevScalar_le_inv_norm`, `tendsto_genChebyshevScalar_zero_of_div_mem_steinerDeltoid`).

- **`Papers.arxiv_2504_18465.MainResult`** ([`MainResult.lean`](Papers/arxiv_2504_18465/MainResult.lean)):
  - Conjugate-eigenvalue companion matrix $\widetilde{M} = P \overline{D}_0 P^{-1}$ and normal-matrix specialization (`conjEigenMatrix`, `mulVec_basis_of_eq_conj_diagonal`, `conjEigenMatrix_mulVec_basis`, `commute_conjEigenMatrix`, `conjEigenMatrix_eq_conjTranspose_of_unitary`, `conjTranspose_mulVec_of_isStarNormal`).
  - Bivariate matrix generalized Chebyshev operators $P_m(M, \widetilde{M}, \lambda_1)$, joint-eigenvector spectral action, four-term recurrence, operator-norm bound, and convergence (`chebyshevA2MatrixSeq`, `genChebyshevMatrixPoly`, `genChebyshevMatrixPoly_mulVec_eigenvector`, `genChebyshevError`, `genChebyshevError_eq_sum_eigenvectors`, `genChebyshevMatrixPoly_recurrence`, `genChebyshevError_recurrence`, `norm_genChebyshevError_le`, `tendsto_genChebyshevError_zero`).
  - Three-step generalized Chebyshev semi-iterative method, exact polynomial error correspondence, $m = 2$ initialization counterexample, and convergence for arbitrary starting triples (`genChebyshevAccelIter`, `genChebyshevAccelIter_recurrence`, `genChebyshevAccelIter_error_recurrence`, `genChebyshevAccelIter_fixedPoint`, `sub_genChebyshevAccelIter_eq_genChebyshevMatrixPoly_mulVec`, `stationaryIter_initial_genChebyshevError`, `printed_genChebyshev_m2_counterexample`, `tendsto_genChebyshevAccelIter`, `tendsto_genChebyshevAccelIter_of_any_init`, `tendsto_genChebyshevAccelIter_of_stationary_init`).

- **`Papers.arxiv_2504_18465.Example2`** ([`Example2.lean`](Papers/arxiv_2504_18465/Example2.lean)):
  - Example 2 $4 \times 4$ non-Hermitian linear system, unique solution, Jacobi iteration matrix, exact characteristic polynomial factorization, eigenvalue modulus bounds, deltoid ratio containment, explicit eigenbasis diagonalization, and joint non-vacuity (`example2A`, `example2B`, `example2X`, `example2M`, `example2G`, `example2A_mulVec_eq_example2B_iff`, `example2A_jacobiMatrix_eq`, `example2A_jacobiRhs_eq`, `example2M_charpoly_eq`, `example2M_isRoot_charpoly_iff`, `example2M_eigenvalue_norm_le`, `example2_eigenvalue_ratios_mem_steinerDeltoid`, `example2_exists_conjEigenMatrix`, `example2_joint_hypotheses_satisfied`).
  - Asymptotic $A_2$ coefficients, $3 \times 3$ block companion operator, characteristic cubic factorization via `steinerCubic`, and exact asymptotic root modulus (`asymptoticA2CoeffA`, `asymptoticA2CoeffB`, `asymptoticA2CoeffC`, `asymptoticA2Coeffs_sum_eq_one`, `asymptoticA2Iter`, `asymptoticA2Error_recurrence`, `asymptoticA2CompanionStep`, `asymptoticA2Error_companionStep`, `asymptoticA2Companion_eigenvalue_iff`, `asymptoticA2_cubic_factorization`, `asymptoticA2_root_norm_eq`, `example2_asymptotic_factor`).

- **`Papers.arxiv_2504_18465`** ([`../arxiv-2504.18465.lean`](Papers/arxiv_2504_18465/)): Umbrella module re-exporting all six modules.

## Source Correspondence

Corresponds to `chebyacc.tex` (`arXiv:2504.18465v1`):
- **Section 1** (`chebyacc.tex:76–128`, Eqs. `(1.1)`–`(1.7)` / `\label{iteration}`): `SemiIterative`.
- **Section 2** (`chebyacc.tex:130–152`, Eqs. `(2.1)`–`(2.2)` / `\label{pm}`): `ChebyshevAcceleration`.
- **Example 1** (`chebyacc.tex:153–222`): `Example1`.
- **Section 3** (`chebyacc.tex:224–273`, Eqs. `(3.1)`–`(3.4)` / `\label{gencos}`, Figure `fig:deltoid`): `GeneralizedChebyshev`.
- **Section 4** (`chebyacc.tex:275–303`, Eq. `(4.1)` / `\label{main}`): `MainResult`.
- **Example 2** (`chebyacc.tex:305–380`): `Example2`.

## Formalization Notes

During formalization of `chebyacc.tex` (`arXiv:2504.18465v1`), the following minor typographical discrepancies in intermediate displays and numerical expressions were identified, verified via explicit counterexamples, and repaired in the formalized statements:

1. **Section 2, intermediate divided recurrences (`chebyacc.tex:144, 146`, `arXiv:2504.18465v1`)**: The unnumbered intermediate displays on lines 144 and 146 omit the factor $1/\rho$ from the first coefficient (printing $\frac{2\lambda C_{m-1}(1/\rho)}{C_m(1/\rho)}$ and $\frac{2 C_{m-1}(1/\rho)}{C_m(1/\rho)}$), whereas the preceding identity on line 142 and Equation `(2.2)` (`\label{itercheby}`, line 149) retain $\rho$ in the denominator. Explicit counterexamples at $\rho = 1/2, m = 2$ are formalized in `Papers.arxiv_2504_18465.printed_chebyshevSemiIter_line144_counterexample` and `Papers.arxiv_2504_18465.printed_chebyshevError_line146_counterexample`, and the repaired recurrences with $1/\rho$ are proved in `chebyshevSemiIterPoly_recurrence`, `chebyshevSemiIterPoly_eval_recurrence`, and `chebyshevError_recurrence`.
2. **Section 2, Example 1 block companion matrix (`chebyacc.tex:213`, `arXiv:2504.18465v1`)**: In the $2 \times 2$ block companion matrix on line 213, the $(1, 2)$ block is printed as $e^{-2\theta}$ without the minus sign and identity factor $-e^{-2\theta}\mathbf{I}$ required by the error recurrence $\eta^{(m)} = (1 + e^{-2\theta})M\eta^{(m-1)} - e^{-2\theta}\eta^{(m-2)}$ on line 207 and the characteristic equation $\mu^2 - \mu(1 + e^{-2\theta})\lambda + e^{-2\theta} = 0$ on line 218. A counterexample to the $+e^{-2\theta}\mathbf{I}$ block entry is proved in `Papers.arxiv_2504_18465.printed_asymptoticCompanionMatrix_line213_counterexample`, and the repaired block companion matrix `asymptoticCompanionMatrix` satisfies `asymptoticCompanionMatrix_mulVec_error` and `asymptoticCompanionMatrix_mulVec_eigenvector_iff`.
3. **Section 3, explicit formula for $f_3(x)$ and domain of $\Phi(\theta)$ (`chebyacc.tex:227–234, 240`, `arXiv:2504.18465v1`)**: Line 240 prints $f_3(x) = 9x^2 + 9x\bar{x} + 1$, whereas both the functional identity $f_3(\Phi(\theta)) = \varphi_1(3\theta)$ and the three-term recurrence `(3.2)` (`f_3(x) = 3x f_2(x) - 3\bar{x} f_1(x) + f_0(x)`) yield $f_3(x) = 9x^3 - 9x\bar{x} + 1$. A counterexample at $x = 1 = \varphi_1(0, 0)$ is proved in `Papers.arxiv_2504_18465.printed_chebyshevA2_three_counterexample`, and the repaired identity is proved in `chebyshevA2_initial_values`. Additionally, in Equation `(3.1)` (`chebyacc.tex:227–234`), the functional equation $\mathcal{A}_m(\Phi(\theta)) = \Phi(m\theta)$ with $\varphi_2(\theta) = \overline{\varphi_1(\theta)}$ holds on $\theta \in \mathbb{R}^2$ (`a2ChebyshevMap_a2GeneralizedCosine_ofReal`), whereas on $\mathbb{C}^2$ the bivariate identity uses $(\varphi_1(\theta), \varphi_1(-\theta))$ (`Complex.chebyshevA2Bivar_a2Cosine`).
4. **Section 4, norm notation, $m = 2$ initialization, and Example 2 asymptotic parameters (`chebyacc.tex:290, 302, 355, 376`, `arXiv:2504.18465v1`)**:
   - Line 290 omits norm bars around $\eta^{(m)}$ in $\eta^{(m)} = \|p_m(M)\epsilon^{(0)}\|$ (`norm_genChebyshevError_le`).
   - Line 302 chooses $\mathbf{y}^{(2)} = \mathbf{x}^{(2)}$, for which $\mathbf{x} - \mathbf{y}^{(2)} = M^2\epsilon^{(0)} \ne P_2(M, \widetilde{M}, \lambda_1)\epsilon^{(0)}$ in general (`printed_genChebyshev_m2_counterexample`). Exact equality $\mathbf{x} - \mathbf{y}^{(m)} = P_m(M, \widetilde{M}, \lambda_1)\epsilon^{(0)}$ for all $m \ge 0$ holds when $\mathbf{x} - \mathbf{y}^{(j)} = P_j(M, \widetilde{M}, \lambda_1)\epsilon^{(0)}$ for $j = 0, 1, 2$ (`sub_genChebyshevAccelIter_eq_genChebyshevMatrixPoly_mulVec`), while convergence $\mathbf{y}^{(m)} \to \mathbf{x}$ holds for any starting triple $(\mathbf{y}^{(0)}, \mathbf{y}^{(1)}, \mathbf{y}^{(2)})$, including $(\mathbf{x}^{(0)}, \mathbf{x}^{(1)}, \mathbf{x}^{(2)})$ (`tendsto_genChebyshevAccelIter_of_any_init`, `tendsto_genChebyshevAccelIter_of_stationary_init`).
   - Line 355 writes $-2 = 1/\lambda_1 = \varphi_1(\alpha, \alpha)$ with $\alpha \approx 1.925 + \pi i$ and uses $e^{-\alpha}$ in lines 358–360, corresponding to the un-normalized exponent $\frac{1}{3}(e^\alpha + e^{-\alpha} + 1) = \varphi_1(\frac{\alpha}{2\pi i}, \frac{\alpha}{2\pi i}) = -2$ (`asymptoticA2_root_norm_eq`); and at $\lambda = \lambda_1 = -1/2$ on line 376, the companion cubic factors as $(\mu - e^{-\alpha})^3 = 0$ with exact root modulus $|\mu|_{\max} = |e^{-\alpha}| = \frac{7 - 3\sqrt{5}}{2} \approx 0.145898$ rather than `0.149` (`example2_asymptotic_factor`).
