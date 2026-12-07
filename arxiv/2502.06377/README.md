# Formalization of `arXiv:2502.06377`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below record four minor typographical and intermediate proof-step discrepancies found in the compiled source `Revised_IBMI_Paper.tex` (`arXiv:2502.06377v2`; published in *SIAM Journal on Matrix Analysis and Applications*, DOI `10.1137/25m1732076`). Throughout `Revised_IBMI_Paper.tex`, the active compiled macros denote the SPD matrix by `\mathcal{A}`, its exact inverse by `\mathcal{H} = \mathcal{A}^{-1}`, and the IBMI approximation by `\tilde{\mathcal{H}}`. None of these items affects the validity of the paper's main statements (Lemma 3.1, Theorem 3.2, Corollary 3.4, or the final Section 4 sweep-cost formulas); each discrepancy is documented with a compiling Lean counterexample on genuine inputs and its repaired formal statement.

---

### 1. Section 2.2, Eq. (2.6) (`Revised_IBMI_Paper.tex`, lines 336–343): Superscript index in the Set 1 update

- **Printed text**: In Eq. (2.6), the retained submatrix inside the Set 1 update for iteration `r` is printed as `\tilde{\mathcal{H}}_{\mathcal{I}_1^c}^{(r-1, 1)}` rather than `\tilde{\mathcal{H}}_{\mathcal{I}_1^c}^{(r-1, 2)}` (whereas the surrounding prose on lines 327–329, Algorithm 2.1 on line 490, and the proof of Lemma 3.1 on line 553 all retain the completed previous iteration `(r - 1, 2)`).
- **Note**: For `r = 2`, the submatrix retained at `(2, 1)` comes from `(1, 2)` rather than `(1, 1)`, and these two submatrices differ in general.
- **Lean witness**: `Papers.arxiv_2502_06377.exists_twoBlock_ibmiState_ne_prev_first` in `Papers/arxiv_2502_06377/Algorithm.lean` constructs the `2 × 2` SPD matrix `[[2, 1], [1, 2]]` with `I₁ = {0}`, `I₂ = {1}`, and SPD initial guess `S₀ = 1`, where `(H̃^{(2, 1)})_{1,1} = 11 / 16` matches `(H̃^{(1, 2)})_{1,1}` and differs from `(H̃^{(1, 1)})_{1,1} = 1`.
- **Formalized statement**: `Papers.arxiv_2502_06377.twoBlock_ibmiState_succ_zero` and `Papers.arxiv_2502_06377.twoBlock_subIn_ibmiState_succ_zero` in `Papers/arxiv_2502_06377/Algorithm.lean`.

---

### 2. Section 2.4, Displayed Residual Product `\tilde{\mathcal{H}} \mathcal{A}` (`Revised_IBMI_Paper.tex`, lines 459 and 469): Subscript and sign in the motivation for Eq. (2.11)

- **Printed text**: In the unnumbered block-matrix product motivating Eq. (2.11), line 459 prints `\tilde{\mathcal{H}}_{\mathcal{I}}` instead of `\tilde{\mathcal{H}}_{\mathcal{I}^c}` inside the `(1, 1)` block, and line 469 prints `-\tilde{\mathcal{H}}_{\mathcal{I}^c} \mathcal{H}_{\mathcal{I}^c}^{-1}` instead of `+\tilde{\mathcal{H}}_{\mathcal{I}^c} \mathcal{H}_{\mathcal{I}^c}^{-1}` in the `(2, 2)` block (though line 473 immediately notes that `\tilde{\mathcal{A}}^{-1} \mathcal{A} = \mathbf{I}` when `\tilde{\mathcal{H}}_{\mathcal{I}^c} = \mathcal{H}_{\mathcal{I}^c}`).
- **Note**: Substituting the exact Schur-complement inverse `\tilde{\mathcal{H}}_{\mathcal{I}^c} = \mathcal{H}_{\mathcal{I}^c}` yields `+\tilde{\mathcal{H}}_{\mathcal{I}^c}\mathcal{H}_{\mathcal{I}^c}^{-1} = \mathbf{I}` in the `(2, 2)` block, whereas the printed minus sign yields `-\mathbf{I}`.
- **Lean witness**: `Papers.arxiv_2502_06377.exists_ibmiStep_mul_A_toBlocks₂₂_ne_neg` in `Papers/arxiv_2502_06377/Algorithm.lean` verifies on the `2 × 2` SPD identity matrix `A = 1`, `I = {0}`, and `S = subOut A⁻¹ I = 1` that the `(2, 2)` block of `P (H̃ A) Pᵀ` equals `+(S * schurOut A I) = 1 ≠ -(S * schurOut A I)`.
- **Formalized statement**: `Papers.arxiv_2502_06377.partMatrix_mul_ibmiStep_mul_A` in `Papers/arxiv_2502_06377/Algorithm.lean` establishes the exact block product with `(1, 1) = 1`, `(1, 2) = A_I⁻¹ A_{I, I^c} (1 - S * schurOut A I)`, `(2, 1) = 0`, and `(2, 2) = +(S * schurOut A I)`.

---

### 3. Section 3, Proof of Theorem 3.2 (`Revised_IBMI_Paper.tex`, lines 640 and 652): Intermediate equality and norm-vs-spectral-radius step

Both assertions of Theorem 3.2 itself — the operator-norm inequality Eq. (3.4) and convergence for every SPD initial guess — hold as stated and are proved in `Papers/arxiv_2502_06377/Convergence.lean` (`Papers.arxiv_2502_06377.twoBlock_subIn₂_error_l2_opNorm_le` and `Papers.arxiv_2502_06377.tendsto_twoBlock_subIn₂_of_posDef`). Two intermediate lines in the printed proof require minor adjustment:

- **Line 640 (`=` vs `≤`)**: The displayed derivation applies submultiplicativity of the Euclidean operator norm to Lemma 3.1, printing equality `‖M^r (H̃_{I₂}^{(0,2)} - H_{I₂}) (Mᵀ)^r‖₂ = ‖M^r‖₂^2 ‖H̃_{I₂}^{(0,2)} - H_{I₂}‖₂` instead of `≤`.
  - **Lean witness**: `Papers.arxiv_2502_06377.exists_posDef_twoBlock_error_l2_opNorm_strict_lt` in `Papers/arxiv_2502_06377/ConvergenceCounterexamples.lean` exhibits a `3 × 3` SPD matrix `A`, two-block partition `(I₁, I₂)`, and SPD initial guess `S₀` with strict inequality at `r = 1` (LHS `0`, RHS `> 0`).
  - **Amended bound**: `Papers.arxiv_2502_06377.twoBlock_subIn₂_error_l2_opNorm_le_pow_sq` in `Papers/arxiv_2502_06377/Convergence.lean`.
- **Line 652 (`‖M‖₂^(2r) → 0` vs `‖M^r‖₂^2 → 0`)**: After establishing `ρ(M) < 1` via Horn–Johnson Theorem 7.7.7 and similarity, line 652 writes `‖M‖₂^(2r) → 0` as `r → ∞`. Because `M = A_{I₂}⁻¹ A_{I₂, I₁} A_{I₁}⁻¹ A_{I₁, I₂}` is generally non-symmetric, `‖M‖₂` can strictly exceed `1` even when `A` is SPD and `ρ(M) < 1`, in which case `‖M‖₂^(2r) → +∞`.
  - **Lean witness**: `Papers.arxiv_2502_06377.exists_posDef_twoBlockIterMatrix_l2_opNorm_gt_one` in `Papers/arxiv_2502_06377/ConvergenceCounterexamples.lean` exhibits a `3 × 3` SPD matrix `A` and partition `I₁ = {0}`, `I₂ = {1, 2}` with `‖M‖₂ ≥ 5 / 2 > 1` and `‖M‖₂^(2r) → +∞`, while `ρ(M) < 1`, `‖M^r‖₂^2 → 0`, and IBMI converges to `A⁻¹`.
  - **Amended convergence proof**: Using the repaired line-640 bound `‖M^r‖₂^2 ‖E₀‖₂` together with `M^r → 0` (from `ρ(M) < 1` / discrete Lyapunov stability) yields convergence unconditionally (`Papers.arxiv_2502_06377.isSchurStable_twoBlockIterMatrix`, `Papers.arxiv_2502_06377.tendsto_l2_opNorm_twoBlockIterMatrix_pow`, and `Papers.arxiv_2502_06377.tendsto_twoBlock_subIn₂_error_l2_opNorm` in `Papers/arxiv_2502_06377/Convergence.lean`).

---

### 4. Section 4.2, Interior-Block Cost Displays (`Revised_IBMI_Paper.tex`, lines 723 and 730): Complement dimension typo and exponent placement

- **Printed text**: For interior blocks `k = 2, …, K - 1` with `|\mathcal{I}_k| = m + 2h` and `|\mathcal{I}_k^c| = (K - 1)m - 2h`, line 723 prints `\text{Cost}(\mathcal{A}_{\mathcal{I}}^{-1} \mathcal{A}_{\mathcal{I}, \mathcal{I}^c} \tilde{\mathcal{H}}_{\mathcal{I}^c}) = \mathcal{O}(2(m + 2h)((K - 1)m - h)^2)` (omitting the factor of `2` on `h`), and line 730 places the square outside `\mathcal{O}(\cdots)^2` instead of on `((K - 1)m - 2h)^2`. The simplified expression on line 731 (`\frac{1}{3}(m + 2h)^3 + 2 K^2 m^2 (m + 2h)`) and the total sweep count on line 745 are unaffected and exact.
- **Note**: Substituting `(K - 1)m - h` in place of `(K - 1)m - 2h` in the third term disagrees with the simplified total on line 731 whenever `h > 0`.
- **Lean witness**: `Papers.arxiv_2502_06377.exists_ibmiInteriorBlock_typo_ne` in `Papers/arxiv_2502_06377/Cost.lean` checks at `K = 3, m = 10, h = 1` that the printed line-723 product term and resulting sum differ from the exact complement dimension `(K - 1)m - 2h` and simplified line-731 formula.
- **Amended statements**: `Papers.arxiv_2502_06377.ibmiInteriorBlockFlops_eq` and `Papers.arxiv_2502_06377.ibmiMultiBlockSweepFlops_eq` in `Papers/arxiv_2502_06377/Cost.lean`.

## Source & Attribution

- **Title**: *An Iterative Block Matrix Inversion (IBMI) Algorithm for Symmetric Positive Definite Matrices with Applications to Covariance Matrices*
- **Author(s)**: Ann Paterson, Jennifer Pestana, Victorita Dolean
- **Copyright**: Copyright © 2025 Ann Paterson, Jennifer Pestana, Victorita Dolean (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06377 (`arXiv:2502.06377v2`); DOI: https://doi.org/10.1137/25m1732076; SIAM Journal on Matrix Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the compiled mathematical content of `Revised_IBMI_Paper.tex` (`arXiv:2502.06377v2`; published in *SIAM Journal on Matrix Analysis and Applications*, DOI `10.1137/25m1732076`). All declarations live in `namespace Papers.arxiv_2502_06377` and are exported via `Papers/arxiv_2502_06377.lean`.

- **Axioms**: Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorems.
- **Formalized scope**:
  - Section 1 background methods (Eqs. (1.1)–(1.6)): Cholesky triangular-solve inversion, Newton–Schultz iteration, Takahashi recursion, Hutchinson diagonal estimator, Monte Carlo covariance estimator, and block Rao–Blackwellized Monte Carlo (RBMC) submatrix estimation.
  - Section 2: exact Schur-complement block matrix inversion, the single-step approximate block matrix inversion map `ibmiStep` (symmetry and SPD preservation), residual product identity, stopping criterion `ibmiBlockError`, multi-block overlapping/non-overlapping Algorithm 2.1 (`ibmiSeq` / `ibmiState`), and two-block update equations.
  - Section 3: Lemma 3.1 error propagation formula, discrete Lyapunov / Horn–Johnson Theorem 7.7.7 spectral-radius bound (`ρ(M) < 1`), Theorem 3.2 operator-norm error bound and convergence for any SPD (indeed, any) initial guess, Corollary 3.4 full-matrix convergence to `A⁻¹`, and finite termination of Algorithm 2.1 for any tolerance `tol > 0`.
  - Section 4: exact rational flop counts for end blocks, interior blocks, multi-block overlapping/non-overlapping sweeps, and comparison against direct Cholesky inversion.
  - Section 5 mathematical components: all five Table 1 covariance kernels (EXP, RBF, IQUAD, Matérn 3/2, Matérn 5/2), strict positive definiteness and SPD covariance matrices on 1D and 2D grids, contiguous and red-black two-block index partitionings (§5.7), non-covering invariance/failure (§5.7), block-diagonal one-step exactness (§5.8), and end-to-end convergence of two-block IBMI from the identity initial guess `S₀ = 1` (§2.4, §5.6) across all five kernels.
- **Out-of-scope empirical material**: Empirical MATLAB CPU timings, plotted numerical error curves, condition-number tables, and multi-block (`K > 2`) overlapping convergence experiments (which Remark 3.3 notes are empirical observations without a convergence proof) are not formalized as theorems.
- **Formalization notes**: Four minor printed discrepancies in `Revised_IBMI_Paper.tex` (with Lean counterexamples on genuine SPD inputs and amended statements) are recorded in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 Introduction (Eqs. (1.1)–(1.6), background methods) | `Papers/arxiv_2502_06377/Background.lean` | `posDef_exists_cholesky_lowerTriangular_sweep`, `tendsto_newtonSchultzIter_of_spectralRadius_lt_one`, `posDef_exists_ldlt_takahashi`, `expect_hutchinsonDiagEstimator_units`, `mcCovEstimator_posSemidef`, `posDef_blockRbmcSubmatrix` |
| §2.1 Approximate Block Matrix Inversion | `Papers/arxiv_2502_06377/BlockInversion.lean` | `partMatrix`, `permMatrixFin`, `schurOut`, `posDef_inv_block_formula`, `ibmiBlock`, `ibmiStep`, `ibmiStep_subOut_inv`, `isSymm_ibmiStep`, `posDef_ibmiStep` |
| §2.2–2.4 IBMI Algorithm (Algorithm 2.1) & §5.7 Non-Covering | `Papers/arxiv_2502_06377/Algorithm.lean` | `partMatrix_mul_ibmiStep_mul_A`, `ibmiBlockError`, `ibmiSeq`, `ibmiState`, `posDef_ibmiState`, `IsPartitionTwo`, `twoBlock_ibmiState_succ_zero`, `twoBlock_ibmiState_succ_one`, `exists_ibmiState_nonCovering_failure_fin_two` |
| §3 Convergence (Lemma 3.1, Theorem 3.2, Corollary 3.4) & §5.8 Sharpness | `Papers/arxiv_2502_06377/Convergence.lean` | `twoBlockIterMatrix`, `twoBlock_subIn₂_error_eq`, `posDef_steinLinearMap_twoBlockIterMatrix`, `spectralRadius_twoBlockHornJohnsonMatrix_lt_one`, `spectralRadius_twoBlockIterMatrix_lt_one`, `twoBlock_subIn₂_error_l2_opNorm_le_pow_sq`, `twoBlock_subIn₂_error_l2_opNorm_le`, `tendsto_twoBlock_subIn₂_of_posDef`, `tendsto_twoBlock_ibmiState_one_of_posDef`, `exists_twoBlock_ibmiBlockError_le`, `twoBlock_ibmiState_one_one_eq_inv_of_subCross_eq_zero` |
| §3 Theorem 3.2 Proof-Step Counterexamples | `Papers/arxiv_2502_06377/ConvergenceCounterexamples.lean` | `exists_posDef_twoBlockIterMatrix_l2_opNorm_gt_one`, `exists_posDef_twoBlock_error_l2_opNorm_strict_lt` |
| §4 Computational Cost | `Papers/arxiv_2502_06377/Cost.lean` | `choleskyInvFlops_eq`, `ibmiEndBlockFlops_eq`, `ibmiInteriorBlockFlops_eq`, `ibmiMultiBlockSweepFlops_eq`, `ibmiMultiBlockSweepFlops_zero_overlap_lt_choleskyInvFlops`, `choleskyInvFlops_lt_mul_ibmiMultiBlockSweepFlops_zero_overlap` |
| §5 Table 1 Covariance Kernels & Grids | `Papers/arxiv_2502_06377/CovarianceKernels.lean` | `expKernel`, `rbfKernel`, `iquadKernel`, `matern32Kernel`, `matern52Kernel`, `isStrictlyPosDef_*`, `covMatrix`, `grid1D`, `grid2D`, `posDef_*CovMatrix_grid1D/2D` |
| §5.6–5.7 Partitionings & End-to-End Convergence | `Papers/arxiv_2502_06377/Applications.lean` | `isPartitionTwo_contiguous`, `isPartitionTwo_redBlack`, `isPartitionTwo_grid2D`, `tendsto_twoBlock_covMatrix_of_isStrictlyPosDef`, `tendsto_twoBlock_*CovMatrix_grid1D/2D` |
| Root Export | `Papers/arxiv_2502_06377.lean` | Re-exports all eight modules above |
