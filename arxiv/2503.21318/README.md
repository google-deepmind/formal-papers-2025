# Formalization of `arXiv:2503.21318v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fabia Bayer and Remco I. Leine, *"Explicit error bounds and guaranteed convergence of the Koopman-Hill projection stability method for linear time-periodic dynamics"*.

## Formalization Notes

The notes below record mathematical discrepancies between the compiled LaTeX source (`main.tex`, `arXiv:2503.21318v2`, `2025-10-22`) and the formalization, together with the amended Lean statements and compiling counterexamples.

### 1. Non-strict vs. strict inequality in signed stars-and-bars (`arXiv:2503.21318v2`, Lemma 13, item ii)

- **Source statement**: In `arXiv:2503.21318v2`, item ii of Lemma 13 states that the set $\{ \mathbf{p} \in \mathbb{Z}^m : |\mathbf{p}| = M \}$ has *fewer than* $2^m \binom{M + m - 1}{m - 1}$ elements.
- **Note**: For $m = 1$ and any $M \ge 1$, every entry is nonzero, so $\{ [M], [-M] \}$ has cardinality $2 = 2^1 \binom{M + 0}{0}$, achieving equality rather than strict inequality (the strict inequality holds if and only if $2 \le m \lor M = 0$, assuming $m \ge 1$ so $m - 1 \ge 0$).
- **Formalization & counterexample** (`Combinatorics.lean`):
  - General non-strict upper bound: `natCard_intIndex_le` and `card_intIndexFinset_le`.
  - Exact strictness equivalence: `natCard_intIndex_lt_iff`.
  - Counterexample at $m = 1, M = 1$: `starsbars_intIndex_one_one_counterexample`.

### 2. Sign reversal in single-step path index set (`arXiv:2503.21318v2`, Lemma 11 proof)

- **Source statement**: In `arXiv:2503.21318v2` (Appendix A, Lemma 11), the index set is defined as $\mathcal{A}_{jk}^{(m)} = \{ \mathbf{p} \in \mathbb{Z}^m : k = j - \sum_{i=1}^m p_i \text{ and } |j - \sum_{i=1}^w p_i| \le N \text{ for } w = 1, \dots, m \}$. In the proof for $l = 1$, the prose writes that $\mathcal{A}_{jk}^{(1)}$ contains $p = k - j$.
- **Note**: Substituting $m = 1$ into the definition of $\mathcal{A}_{jk}^{(m)}$ gives $k = j - p_1$, so the unique element is $p_1 = j - k$ (matching the $(j, k)$-block $\mathbf{J}_{j-k}$ of $\mathbf{A}^{(1)}$) rather than $k - j$.
- **Formalization & counterexample** (`TaylorAppendix.lean`):
  - Repaired characterization: `mem_eligiblePathSet_one_iff`.
  - Counterexample at $N = 1, j = 1, k = 0$: `eligiblePathSet_one_erratum_counterexample`.

### 3. Matrix, index, and sign discrepancies in subharmonic decoupling (`arXiv:2503.21318v2`, Sections 4.1–4.2)

1. **Bottom-right block of $\tilde{\mathbf{H}}$ for $N = 1$ (`arXiv:2503.21318v2`, Section 4.1, Eq. (47))**:
   - The $5 \times 5$ block display for $N = 1$ prints $\mathbf{J}_0 - 2 i \omega \mathbf{I}$ in the $(2, 2)$ block (index $\tilde{j} = 2$), whereas the subharmonic frequency $\tilde{\omega} = \omega / 2$ yields $\tilde{j}\tilde{\omega} = \omega$ and therefore $\mathbf{J}_0 - i \omega \mathbf{I}$.
   - Counterexample (`SubharmonicDecoupling.lean`): `subhHillMatrix_bottom_right_ne_two_mul_erratum`.

2. **Block index entry in $\tilde{\mathbf{D}}$ (`arXiv:2503.21318v2`, Section 4.1)**:
   - The diagonal display $\tilde{\mathbf{D}} = \mathrm{diag}\{-N, -N + \tfrac{1}{2}, N - 1, \dots, N - \tfrac{1}{2}, N\} \otimes \mathbf{I}$ omits the minus sign on the third entry ($-N + 1$ rather than $N - 1$).
   - Counterexample at $N = 2$, block index $-2$ (`SubharmonicDecoupling.lean`): `subhHillDiag_two_neg_two_erratum`.

3. **Sign of the $0.5 i\omega$ shift defining $\hat{\mathbf{D}}$ (`arXiv:2503.21318v2`, Section 4.2)**:
   - The prose states that $\hat{\mathbf{D}}$ is obtained from $\mathbf{D}$ by removing the last $n$ rows and columns and *subtracting* $0.5 i\omega$ on the diagonal. Since the truncated $\mathbf{D}$ has diagonal blocks $-N, \dots, N - 1$ while the odd subharmonic blocks have indices $-N + \tfrac{1}{2}, \dots, N - \tfrac{1}{2}$, constructing $\hat{\mathbf{D}}$ from the truncated $\mathbf{D}$ requires *adding* $+\tfrac{1}{2}$ to the dimensionless frequency weights (equivalently $+0.5 i\omega$ in $i\omega \hat{\mathbf{D}}$).
   - Amended identity and counterexample refuting both $-0.5 i\omega$ and $-0.5$ for all $0 < \omega$ (`SubharmonicDecoupling.lean`): `oddHillDiag_eq_submatrix_add` and `oddHillDiag_sub_half_I_omega_erratum`.

4. **Block combination signs and diagonal exponent signs (`arXiv:2503.21318v2`, Section 4.2, Eq. (64))**:
   - The decoupled projection formula prints $\mathbf{W}^T e^{-i\omega \mathbf{D} t} e^{\mathbf{H} t} \mathbf{W} + \hat{\mathbf{W}}^T e^{-i\omega \hat{\mathbf{D}} t} e^{\hat{\mathbf{H}} t} \hat{\mathbf{W}}$, with $+$ between the two terms and minus signs in $e^{-i\omega \mathbf{D} t}$ and $e^{-i\omega \hat{\mathbf{D}} t}$.
   - Because $\tilde{\mathbf{Q}}(t) = e^{i\omega \tilde{\mathbf{D}} t} e^{\tilde{\mathbf{H}} t} \tilde{\mathbf{W}}$ has $+i\omega \tilde{\mathbf{D}} t$ and the alternating superposition $\tilde{\mathbf{C}}_{\mathrm{subh}} = (\mathbf{I}, -\mathbf{I}, \dots, -\mathbf{I}, \mathbf{I})$ subtracts the odd blocks from the even blocks, the exact identity is $\mathbf{W}^T e^{i\omega \mathbf{D} t} e^{\mathbf{H} t} \mathbf{W} - \hat{\mathbf{W}}^T e^{i\omega \hat{\mathbf{D}} t} e^{\hat{\mathbf{H}} t} \hat{\mathbf{W}}$.
   - Amended identity and counterexamples on the real $T$-periodic system $J(t) = 2\cos(\omega t)$ with $0 < \omega$ (`SubharmonicDecoupling.lean`): `subharmonicKoopmanHill_eq_block_sub`, `subhBlock_plus_erratum_zero`, and `subhBlock_neg_diag_sign_erratum`.

## Source & Attribution

- **Title**: *Explicit error bounds and guaranteed convergence of the Koopman-Hill projection stability method for linear time-periodic dynamics*
- **Author(s)**: Fabia Bayer, Remco I. Leine
- **Copyright**: Copyright © 2025 Fabia Bayer, Remco I. Leine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.21318 (`arXiv:2503.21318v2`); DOI: https://doi.org/10.1007/s00332-026-10287-3
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2503.21318v2`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Formalized from the `arXiv:2503.21318v2` LaTeX source archived in `main.tex` (`2025-10-22` metadata date).
- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2503_21318`.
- **Examples & numerical scope**: Section 6.1 (scalar ODE, optimal decay bound $E^*$, minimization of $\varepsilon^*$ and $\varepsilon^{**}$), Section 6.2 (Mathieu equation, `lpOp` norm bounds, carry-over of the optimal bound $E^*$ via `scalarOptBound` and Figure 8 instantiation `mathieu_fig8_subh_opt_bound`, non-commuting $2 \times 2$ joint witness, $E$-pseudospectrum containment, and certified stability/instability via Floquet theory), and Section 6.3 (Duffing vector field, exact Fréchet Jacobian, constant $\beta = 0$ regime, general linearized Duffing bounds, Table 1 Configuration 1 & 2 bounds, and concrete non-constant periodic joint witnesses across all $1 \le p \le \infty$) are formalized. In Section 6.3, the Table 1 exponential parameters $(a, b) = (5.00, 7.40)$ and $(6.74, 1.12)$ come from numerical harmonic-balance fits in the paper (where Configuration 1's displayed `5.00` is 2-decimal rounded from $\approx 5.00004$), so `duffing_table1_config1_bound` parameterizes over an unrounded amplitude `a > 0` at `b = 7.40`, `duffing_table1_config2_bound` instantiates `(a, b) = (6.74, 1.12)`, and `duffing_config1_joint_witness` (`a = 5.03`) and `duffing_config2_joint_witness` (`a = 6.74`) verify all hypotheses simultaneously on non-constant periodic trajectories across all $1 \le p \le \infty$.

## Modules & Main Results

1. [`MatrixLpNorm.lean`](Papers/arxiv_2503_21318/MatrixLpNorm.lean) — Induced $\ell^p$ matrix operator embedding `lpOp` ($1 \le p \le \infty$), submultiplicativity and norm equivalences, `fourierProd`, and $(2N+1) \times (2N+1)$ block-matrix and block-diagonal exponential calculus (`BlockIdx`, `ofBlocks`, `blockDiag`, `colBlockEntry_exp_smul_blockDiag_mul`).
2. [`Combinatorics.lean`](Papers/arxiv_2503_21318/Combinatorics.lean) — Multi-indices `natIndexFinset` and signed integer tuples `intIndexFinset`, stars-and-bars (`card_natIndexFinset_eq_choose`, `natCard_intIndex_le`, `natCard_intIndex_lt_iff`, and counterexample `starsbars_intIndex_one_one_counterexample` for Appendix C item ii), upper-entry Vandermonde identities (`sum_choose_add_mul_choose_sub`, `nestedVandermondeSum_eq_choose`), and negative-binomial Taylor series and remainders (`hasSum_choose_mul_pow`, `hasSum_taylorRemainder_choose`, `tendsto_taylorRemainder_choose`).
3. [`ScalarFactor.lean`](Papers/arxiv_2503_21318/ScalarFactor.lean) — Scalar Taylor–Fourier factor `scalarFactor` ($\xi_{\mathbf{p}}(t)$), fiber decomposition, sharp polynomial bound `norm_scalarFactor_le` ($|\xi_{\mathbf{p}}(t)| \le |t|^m / m!$), derivative recursion (`hasDerivAt_scalarFactor_one`, `hasDerivAt_scalarFactor_succ`), and finite-support Fourier periodicity criterion (`periodic_scalarFactor`).
4. [`FundMatSeries.lean`](Papers/arxiv_2503_21318/FundMatSeries.lean) — Truncated Hill matrices (`hillMatrix`, `hillQ`, `directKoopmanHill`), eligible index parallelotopes `eligibleSet` ($\mathcal{P}_j^{(m)}$), continuous LTP Floquet representation (`floquet_representation_ltp`), absolutely convergent Taylor–Fourier series for the true fundamental solution matrix (`dysonSeriesLeft_eq_tsum_scalarFactor`), lifted matrix blocks (`colBlockEntry_hillQ_eq_tsum`), and direct Koopman-Hill projection (`directKoopmanHill_eq_tsum`).
5. [`TaylorAppendix.lean`](Papers/arxiv_2503_21318/TaylorAppendix.lean) — Appendix A constructive higher-derivative Taylor expansions for $\Phi(t)$ (`jDerivMat`, `iteratedDeriv_dysonSeriesLeft`) and $Q(t)$ (`eligiblePathSet`, `qDerivMat`, `iteratedDeriv_hillQ`), with exact characterization `mem_eligiblePathSet_one_iff` and counterexample `eligiblePathSet_one_erratum_counterexample`.
6. [`DirectErrorBound.lean`](Papers/arxiv_2503_21318/DirectErrorBound.lean) — Section 3 direct truncation error series (`dysonSeriesLeft_sub_directKoopmanHill_eq_tsum`), closed-form bound `norm_lpOp_dysonSeriesLeft_sub_directKoopmanHill_le` ($\le (2 e^{-b})^N (e^{|4at|} - 1)$ for $b > \ln 2$), exponential convergence (`tendsto_lpOp_dysonSeriesLeft_sub_directKoopmanHill`), and minimum truncation order `directOrderMin`.
7. [`Subharmonic.lean`](Papers/arxiv_2503_21318/Subharmonic.lean) — Section 4.1 & 4.3 subharmonic Fourier coefficients `subhCoeff`, doubled Hill matrices (`subhHillDiag`, `subhHillMatrix`, `subhHillQ`, `subharmonicKoopmanHill`), alternating-sum series (`subharmonicKoopmanHill_eq_tsum`), doubled-rate error bound `norm_lpOp_dysonSeriesLeft_sub_subh_le` ($\le (2 e^{-b})^{2N} (e^{|4at|} - 1)$), convergence (`tendsto_lpOp_dysonSeriesLeft_sub_subh`), and minimum order `subhOrderMin`.
8. [`SubharmonicDecoupling.lean`](Papers/arxiv_2503_21318/SubharmonicDecoupling.lean) — Section 4.2 orthogonal permutation decoupling (`subhPermMatrix`, `subhHillMatrix_eq_transpose_mul_fromBlocks`, `subhHillDiag_eq_transpose_mul_fromBlocks`, `subhHillQ_eq_transpose_mul_fromBlocks_mul`), repaired block-difference formula `subharmonicKoopmanHill_eq_block_sub`, and compiling counterexamples for the Section 4.1–4.2 matrix/sign discrepancies on real $T$-periodic systems with $0 < \omega$.
9. [`ScalarExample.lean`](Papers/arxiv_2503_21318/ScalarExample.lean) — Section 6.1 scalar LTP ODE (`scalarSys`, `scalarFundMat`, `dysonSeriesLeft_scalarSys_eq`), exponential decay parameterization (`scalarDecayA`, `scalarDecayB`, `scalar_decay_le`), direct and subharmonic error bounds, piecewise optimal bound `scalarOptBound` ($E^*$), and global minimization (`pow_mul_exp_div_min`, `scalar_bound_min_of_le_beta`).
10. [`Examples.lean`](Papers/arxiv_2503_21318/Examples.lean) — Sections 6.2–6.3 Mathieu equation (`mathieuRealSys`, `mathieu_decay_le`, `norm_lpOp_dysonSeriesLeft_sub_direct_mathieu_opt_le`, `norm_lpOp_dysonSeriesLeft_sub_subh_mathieu_opt_le`, `mathieu_fig8_subh_opt_bound`, `mathieu_noncomm_joint_witness`, `pseudospectrum`, `eigenvalue_mem_pseudospectrum`, `mathieu_stable_of_pseudospectrum_disjoint_real`, `mathieu_unstable_of_pseudospectrum_disjoint_unitCircle`) and forced Duffing oscillator (`duffingField`, `hasFDerivAt_duffingField`, `duffingLinSys_beta_zero`, `norm_lpOp_dysonSeriesLeft_sub_duffing_le`, `duffing_table1_config1_bound`, `duffing_table1_config2_bound`, `duffing_config1_joint_witness`, `duffing_config2_joint_witness`).
