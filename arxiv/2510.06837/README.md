# A Quantum Linear Systems Pathway for Solving Differential Equations (`arXiv:2510.06837`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Abhishek Setty, *A Quantum Linear Systems Pathway for Solving Differential Equations* (`arXiv:2510.06837v2`, DOI `10.1088/1751-8121/ae5cef`).

Every definition, theorem, discretization identity, stability criterion, Carleman linearization hierarchy, shift-delete-insert block-encoding construction, and concrete benchmark matrix assembly in the paper is formalized and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2510_06837`, with zero `sorry`, zero custom axioms, and zero megatheorem axioms. Three minor discrepancies in the compiled source are documented with compiling disproofs and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *A Quantum Linear Systems Pathway for Solving Differential Equations*
- **Author(s)**: Abhishek Setty
- **Copyright**: Copyright © 2025 Abhishek Setty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.06837 (`arXiv:2510.06837v2`); DOI: https://doi.org/10.1088/1751-8121/ae5cef
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

Root export module: [`Papers/arxiv_2510_06837.lean`](Papers/arxiv_2510_06837/).

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2510_06837.FejerRiesz` | Polynomial parity (`HasParity`, `hasParity_iff`) and real QSP polynomial completion via real palindromic Fejér–Riesz spectral factorization (`exists_real_qsp_completion`). |
| `Papers.arxiv_2510_06837.QSP` | Pauli gates (reusing `TauCeti.pauli`), $W_X$ and reflection QSP unitaries, Theorem 1 (`theorem_qsp`), exact phase conversion (`qspReflection_eq_neg_I_pow_mul_qspWX`), Appendix A.2 odd-degree disproof (`qspReflection_ne_qspWX_of_odd`), LCU real-part extraction (`exists_qspReflection_realPart_eq`), and non-vacuity witness. |
| `Papers.arxiv_2510_06837.InversePoly` | Chebyshev polynomial approximation $P_{b,d}$ to $1/x$ (`invChebyshevPoly`), exact algebraic full-sum identity, Chernoff–Hoeffding tail bound (`binomial_tail_le_exp`), explicit $O(\kappa \log(\kappa/\epsilon))$ degree bound (`invParamD_le_const_mul_kappa_log`), QSP-bounded scaling $\beta$ (`invPolyScale`), and concrete witness. |
| `Papers.arxiv_2510_06837.QSVT` | Projector-controlled phase shifts (`projPhaseShift`), block encodings (`IsBlockEncoding`), Theorem 2 (`theorem_qsvt_odd`, `theorem_qsvt_even`) over `TauCeti` singular values (`LinearMap.singularValues`, `LinearMap.rightSingularBasis`), Appendix C disproofs (`qsvt_even_literal_index_overflow`, `qsvt_even_literal_row_projector_counterexample`), end-to-end QSVT matrix-inversion spectral error bound (`qsvt_matrix_inversion_error`) via `TauCeti` Moore–Penrose pseudoinverse (`LinearMap.moorePenroseInverse`), normalized state rescaling, time-stepping phase reusability, block-diagonal pseudoinverse isolation, and $4\times 4$ witness. |
| `Papers.arxiv_2510_06837.HeatEquation` | Explicit (FTCS) and implicit (BTCS) 1D heat equation schemes, von Neumann stability analysis (`heat_explicit_von_neumann_stability_iff`, `heat_implicit_unconditional_stability`), implicit linear system matrix strict diagonal dominance and invertibility (`heatMatrix_isUnit`), and exact $8\times 8$ benchmark verification (`heat_benchmark_8x8`). |
| `Papers.arxiv_2510_06837.CarlemanBurgers` | General Carleman linearization differentiation theorem for quadratic ODEs (`carleman_hierarchy_hasDerivAt`), closed-form truncated dimension (`carlemanDim_mul_sub_one`, `carlemanDim_real_eq`), implicit Euler Carleman linear system (`carleman_implicit_euler_iff`), 1D viscous Burgers' equation discretization (`burgers_spatial_discretization_eq`), Appendix F $F_2$ sign disproof (`burgersF2_literal_sign_mismatch`), order-$N=2$ Carleman matrix, and $30\times 30$ benchmark verification (`burgers_benchmark_30x30`). |
| `Papers.arxiv_2510_06837.BlockEncoding` | Constructive Householder state preparation (`statePrepUnitary`), cyclic shift permutations (`leftShiftPerm`, `rightShiftPerm`), general shift-delete-insert block-encoding theorem (`exists_shiftDelete_isBlockEncoding`), diagonal splitting subnormalization savings (`diagonal_splitting_eq`, `burgers_diagonal_splitting_saving`), exact assembly of the complex tridiagonal ($8\times 8$), heat ($8\times 8$), and Burgers' Table 1 ($32\times 32$, $\alpha = 461/125$) matrices, Table 2 shift factorizations (`burgersTable2_shift_factorizations`), 1-bit-flip coherent permutations $\mathrm{P}_R, \mathrm{P}_L$ (`permPR_spec`, `permPL_spec`), and Burgers' block-encoding witness. |

### Upstream Reuse

- **Mathlib**: `Polynomial.Chebyshev` (`T`), `NormedSpace.exp` (`Matrix.exp_diagonal`), `Submodule.starProjection`, `Submodule.orthogonalProjectionOnto`, `EuclideanSpace.basisFun`, `LinearIsometryEquiv.piLpCongrLeft`, `HasDerivAt.fun_finsetProd`, real/complex analysis and linear algebra.
- **TauCeti**: `TauCeti.LinearAlgebra.Matrix.Pauli` (`TauCeti.pauli`), `TauCeti.Analysis.InnerProductSpace.SingularValues` (`LinearMap.singularValues`, `LinearMap.rightSingularBasis`, `sq_singularValues_eq_of_adjoint_comp_self_eigenbasis`), and `TauCeti.Analysis.InnerProductSpace.MoorePenrose` (`LinearMap.moorePenroseInverse`, `LinearMap.IsMoorePenroseInverse`, `moorePenroseInverse_apply`).

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2510_06837`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §3, `eq:U_A_Block_Encode` (L167), App. C `eq:U_A_Projectors` (L497) | `IsBlockEncoding`, `isBlockEncoding_iff`, `IsBlockEncoding.adjoint`, `IsBlockEncoding.norm_apply_le`, `singularValues_block_mem_Icc` |
| §3, `eq:LSE` (L191) — QSVT matrix inversion & state rescaling | `qsvt_inversion_error_of_poly`, `qsvt_matrix_inversion_error`, `qsvt_normalized_state_rescaling`, `qsvt_nonvacuity_witness` |
| §4.1, `eq:complex_matrix` (L208), `fig:3a_Complex` (L141) | `complexTridiagMatrix`, `complexTridiagData`, `complexTridiagShift`, `complexTridiagKeep`, `complexTridiag_assembled_eq_conjTranspose` |
| §4.2, `eq:heat_A_numerical` (L273), `fig:4a_Heat` (L234) | `heat_benchmark_8x8`, `heatBenchmarkData`, `heatBenchmarkShift`, `heatBenchmarkKeep`, `heatBenchmark_assembled_eq_conjTranspose` |
| §4.3, `table1:Burgers_operations` (L345) & block-diagonal padding | `burgers_benchmark_30x30`, `burgersTable1Vals`, `burgersTable1Shift`, `burgersTable1Keep`, `burgersTable1_assembles_blockDiag_L_transpose`, `blockDiag_moorePenroseInverse_eq`, `blockDiag_moorePenroseInverse_invariant`, `burgers_blockEncoding_witness` |
| §5, Discussion (L354) — time-stepping phase reusability | `qsvt_phase_reusability` |
| App. A.1, Theorem 1 (`theorem_qsp`, `eq:Poly_a`, L398–410) & `eq:W_x_convention` (L394) | `signalWX`, `qspWX`, `plusExpect`, `theorem_qsp`, `theorem_qsp_nonvacuity_witness`, `exists_real_qsp_completion` |
| App. A.2, `eq:reflection_convention` (L422) & phase conversion (L427) | `signalReflection`, `qspReflection`, `qspReflection_eq_neg_I_pow_mul_qspWX`, `exists_qspReflection_eq_qspWX_of_even`, `qspReflection_ne_qspWX_of_odd`, `qspReflection_exists_topLeft_poly`, `exists_qspReflection_realPart_eq` |
| App. B, `eq:inverse_function` (L451), `eq:1/x_function` (L457), `eq:beta` (L474) | `invTargetFn`, `invTargetFn_approx_inv`, `invChebyshevCoeff`, `invChebyshevPoly`, `mul_eval_invChebyshevPoly_full`, `binomial_tail_le_exp`, `invChebyshevPoly_truncation_error`, `invChebyshevPoly_approx_inv`, `invParamB`, `invParamD`, `invParamD_le_const_mul_kappa_log`, `invPolyScale`, `exists_qsp_inverse_poly` |
| App. C, `eq:A_svd` (L491) & Theorem 2 (`theorem_qsvt`, `eq:U_phi_QSVT`, L507–546) | `leftSingularVec`, `svd_apply`, `projPhaseShift`, `qsvtUnitary`, `qsvtOddProduct`, `qsvtEvenProduct`, `theorem_qsvt_odd`, `theorem_qsvt_even`, `qsvt_even_literal_index_overflow`, `qsvt_even_literal_row_projector_counterexample`, `exists_qsvtRealPart_odd` |
| App. D, `eq:heat_explicit` (L555), `eq:heat_von_Neumann` (L559), `eq:heat_implicit` (L569), `eq:heat_LSE` (L573), `eq:heat_A` (L585) | `heatLambda`, `heatExplicitStep_iff_ftcs`, `heat_explicit_von_neumann_stability_iff`, `heat_explicit_max_dt_iff`, `heat_explicit_unstable_of_gt_half`, `heatImplicitRel_iff_btcs`, `heat_implicit_unconditional_stability`, `heatMatrix`, `heatRHS`, `heatMatrix_mulVec_eq_heatRHS_iff`, `heatMatrix_linfty_coercive`, `heatMatrix_isUnit` |
| App. E, `eq:quadratic_ode` (L601), `eq:Carleman_equation` (L609), `eq:Carleman_A` (L613), `eq:Dim_A` (L640), `eq:Carleman_linear_system` (L644) | `tensorPow`, `SatisfiesQuadraticODE`, `carlemanAUp`, `carlemanADiag`, `carlemanADown`, `carleman_hierarchy_hasDerivAt`, `carlemanDim`, `carlemanDim_mul_sub_one`, `carlemanDim_real_eq`, `carleman_implicit_euler_iff` |
| App. F, `eq:Burgers_quadratic_ODE` (L666), $F_1, F_2$ (L673–699), `eq:A_truncation` (L702) | `burgersLambda1`, `burgersLambda2`, `burgersF1`, `burgersF2`, `burgersF2Literal`, `burgersF2_literal_sign_mismatch`, `burgers_spatial_discretization_eq`, `burgersCarlemanA`, `burgersCarlemanA_bottomLeft_zero`, `burgersMatrixL` |
| App. G, `fig:A3_Block_Encode` (L658), diagonal splitting (L713), `table:Common_shift` (L753), `eq:right_permute_mapping` (L758), `eq:left_permute_mapping` (L774) | `statePrepUnitary`, `statePrepUnitary_apply_zero`, `permUnitary`, `leftShiftPerm`, `rightShiftPerm`, `assembledMatrix`, `blockEncodeAlpha`, `shiftDeleteOraclePerm`, `exists_shiftDelete_isBlockEncoding`, `diagonal_splitting_eq`, `diagonal_splitting_subnorm_iff`, `burgers_diagonal_splitting_saving`, `burgersTable2_shift_factorizations`, `IsSingleBitFlip`, `permPR`, `permPR_spec`, `permPL`, `permPL_spec` |

## Formalization Notes

During formalization of `arXiv:2510.06837v2`, three minor notation/sign discrepancies were observed in the compiled TeX source (`main.tex`). In each case, the literal source expression is refuted by a compiling counterexample theorem under standard Lean axioms, and the intended mathematical statement is formalized and used in all downstream results:

1. **Global phase in Appendix A.2 QSP convention conversion (`main.tex:427`, `arXiv:2510.06837v2`)**:
   The display equation at `main.tex:427` equates $U_{\mathrm{Reflection}}(\vec{\phi})(a)$ and $U_{W_X}(\vec{\phi}')(a)$ without a global phase factor. Because $\det R(a) = -1$ while $\det W_X(a) = 1$, every reflection-convention sequence of odd degree $d$ has $\det U_{\mathrm{Reflection}}(\vec{\phi})(a) = (-1)^d = -1 \ne 1 = \det U_{W_X}(\vec{\phi}')(a)$, so literal matrix equality cannot hold for any odd $d$ and any phase vectors $\vec{\phi}, \vec{\phi}'$.
   - **Disproof**: `Papers.arxiv_2510_06837.qspReflection_ne_qspWX_of_odd`.
   - **Repair**: `Papers.arxiv_2510_06837.qspReflection_eq_neg_I_pow_mul_qspWX` proves the exact conversion identity $U_{\mathrm{Reflection}}(\vec{\phi})(a) = (-i)^d U_{W_X}(\vec{\phi}')(a)$ for all $d \in \mathbb{N}$ (defined by `Papers.arxiv_2510_06837.reflectionToWXPhases`: $\phi'_0 = \phi_0 + \pi/4$, $\phi'_d = \phi_d + \pi/4$, and $\phi'_k = \phi_k + \pi/2$ for $0 < k < d$ when $d \ge 1$, and $\phi'_0 = \phi_0$ when $d = 0$), and `Papers.arxiv_2510_06837.exists_qspReflection_eq_qspWX_of_even` confirms exact equality without global phase for even $d$.

2. **Even-degree indexing and row projector in Appendix C, Theorem 2 (`main.tex:531` and `main.tex:535`, `arXiv:2510.06837v2`)**:
   In the even-$d$ branch of Theorem 2, the product upper limit is written $k = 0 \dots d/2$ (`main.tex:531`), which expands to $d/2 + 1$ factor pairs ($d + 2$ calls to $U_A / U_A^\dagger$ and out-of-range phase index $\phi_{d+1}$), and the block-matrix array (`main.tex:535`) labels the row projector $\widetilde{\Pi}$ rather than $\Pi$ (even though the accompanying text at `main.tex:543`–`545` correctly specifies right singular vectors $|v_k\rangle\langle v_k|$ on both input and output).
   - **Disproofs**: `Papers.arxiv_2510_06837.qsvt_even_literal_index_overflow` (for `main.tex:531`) and `Papers.arxiv_2510_06837.qsvt_even_literal_row_projector_counterexample` (a concrete $2\times 2$ block encoding with $S \ne T$ and $d = 0$, $\vec{\phi} = (0)$, where $\widetilde{\Pi} U_{\vec{\phi}} \Pi = 0$ while $\Pi U_{\vec{\phi}} \Pi$ realizes the constant polynomial $\mathrm{Poly}(\sigma) = 1$).
   - **Repair**: `Papers.arxiv_2510_06837.qsvtEvenProduct` takes the product over $k = 0, \dots, d/2 - 1$ (matching `qsvtUnitary`), and `Papers.arxiv_2510_06837.theorem_qsvt_even` proves $\Pi U_{\vec{\phi}} \Pi = \sum_k \mathrm{Poly}(\sigma_k) |v_k\rangle\langle v_k|$ for all even $d$.

3. **Sign convention of $F_2$ in Appendix F (`main.tex:672` and `main.tex:689`–`698`, `arXiv:2510.06837v2`)**:
   Appendix F defines $\lambda_2 = -\frac{1}{2\Delta x}$ (`main.tex:672`) and writes $F_2 = \lambda_2 [\cdots\; 1\; 0\; {-1} \;\cdots]$ (`main.tex:689`–`698`), whose product $(F_2 u^{\otimes 2})_i = +\frac{1}{2\Delta x} u_i(u_{i+1} - u_{i-1})$ carries the opposite sign to both the discretized Burgers' ODE (`eq:Burgers_quadratic_ODE`, `main.tex:666`–`670`) and the numerical Table 1 entries (`a_6 = +0.3, a_7 = -0.3`, `main.tex:332`–`333`).
   - **Disproof**: `Papers.arxiv_2510_06837.burgersF2_literal_sign_mismatch`.
   - **Repair**: `Papers.arxiv_2510_06837.burgersF2` uses entries $+1$ at $(i, i+1)$ and $-1$ at $(i, i-1)$ multiplied by $\lambda_2 = -\frac{1}{2\Delta x}$, simultaneously satisfying `burgers_spatial_discretization_eq` (`eq:Burgers_quadratic_ODE`) and matching every entry of Table 1 (`burgersTable1_assembles_blockDiag_L_transpose`).
