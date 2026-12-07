# Convolution and Combination Matrices in Non-stationary Filtering (`arXiv:2503.11681v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Zizler, *"Convolution and Combination Matrices in Non-stationary Filtering"* (`arXiv:2503.11681v1`).

## Scope & Verification Status

All declarations in this formalization live inside `namespace Papers.arxiv_2503_11681` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`'s discrete Fourier transform (`ZMod.dft`), circulant matrices (`Matrix.circulant`), and matrix algebra.

- **Exact algebraic scope**: Every definition, proposition, lemma, corollary, and concrete example in `main.tex` (lines 1–868) is formalized in exact complex and real arithmetic over `ZMod N`. In Example 4.6 (`N = 8`), the exact frequency-band decomposition of $\mathrm{conv}(C)\mathbf{x}$ is proved symbolically; lines 843–865 of the paper additionally display 4-decimal rounded floating-point numerical approximations of the resulting vectors and matrix entries.
- **Note**: Minor typographical clarifications in Example 4.3 (the printed matrix $\mathrm{comb}(F_0)$, `arXiv:2503.11681v1`, lines 590–595, documented with a compiling counterexample and exact repair) and Lemma 4.2 (bullet 2) are recorded in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2503_11681.lean`](Papers/arxiv_2503_11681/) | Top-level public export module re-exporting all submodules. |
| [`Papers/arxiv_2503_11681/Defs.lean`](Papers/arxiv_2503_11681/Defs.lean) | Non-stationary `conv`, `comb`, and their inverses; 2D DFT/IDFT (`dft2`, `idft2`); normalized Fourier matrix `V`; cyclic reversal `J`; frequency-response matrix `F = Vᴴ Cᵀ Vᴴ`; Fourier exponential basis vectors `exp_j`; Fourier conjugate symmetry; frequency-band slices `F_k`; frequency shift `DFT(x)_k`. |
| [`Papers/arxiv_2503_11681/BasicProperties.lean`](Papers/arxiv_2503_11681/BasicProperties.lean) | Matrix-vector actions of `conv` and `comb`, inverse identities, Proposition 1.1 (`comb(C)(i, j) = conv(C)(2i - j, i)` and `conv(C)(i, j) = comb(C)(j, 2j - i)`), stationary circulant reduction (`Matrix.circulant`), 2D DFT/IDFT conjugation identities, and Lemma 2.1 (`Vᴴ conv(C) V = comb(F)`). |
| [`Papers/arxiv_2503_11681/RankOneFiltering.lean`](Papers/arxiv_2503_11681/RankOneFiltering.lean) | Circular convolution theorem (`DFT(x ⊛ y) = DFT(x) .* DFT(y)`), Lemmas 3.1–3.3 and Corollary 3.4 for rank-one matrices `c dᴴ`, Frobenius orthonormal basis expansion, and Proposition 4.1 (`C` is real iff `F` has Fourier conjugate symmetry). |
| [`Papers/arxiv_2503_11681/FrequencyFiltering.lean`](Papers/arxiv_2503_11681/FrequencyFiltering.lean) | Lemma 4.2 (explicit rank-one/rank-two formulas for frequency-band masks `C_k`), Lemma 4.5 (frequency-band filtering actions `conv(C_k) x` for `k = 0`, Nyquist `N = 2n`, and general bands), and full band decomposition `conv(C) x = ∑_k conv(C_k) x`. |
| [`Papers/arxiv_2503_11681/Examples.lean`](Papers/arxiv_2503_11681/Examples.lean) | Concrete matrix/vector verifications for Example 4.3 (`N = 4`, including counterexample and repair for `comb(F_0)`), Example 4.4 (`N = 6`), and Example 4.6 (`N = 8`). |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1: `conv(A)`, `conv⁻¹`, `comb(A)`, `comb⁻¹` (lines 71–116) | `convMat`, `invConvMat`, `combMat`, `invCombMat`, `invConvMat_convMat`, `convMat_invConvMat`, `invCombMat_combMat`, `combMat_invCombMat` |
| Proposition 1.1 (lines 118–150) | `combMat_eq_convMat_apply`, `convMat_eq_combMat_apply` |
| Section 1: stationary circulant case (lines 152–188) | `convMat_stationary_eq_circulant`, `combMat_stationary_eq_circulant` |
| Section 2: `DFT`, `IDFT`, `DFT2`, `IDFT2`, `V`, `J`, `F = Vᴴ Cᵀ Vᴴ` (lines 195–279) | `dft2`, `idft2`, `fourierMatrix`, `reversalOp`, `freqResponseMat`, `fourierMatrix_mul_mul_fourierMatrix`, `fourierMatrix_conjTranspose_mul_mul_conjTranspose`, `freqResponseMat_eq_smul_dft2_transpose` |
| Lemma 2.1 (lines 281–315) | `fourierMatrix_conjTranspose_mul_convMat_mul_fourierMatrix`, `fourierMatrix_conjTranspose_mul_combMat_mul_fourierMatrix` |
| Lemma 3.1 (lines 320–353) | `combMat_vecMulVec_star_mulVec` |
| Lemma 3.2 (lines 355–385) | `convMat_vecMulVec_star_mulVec` |
| Lemma 3.3 (lines 387–413) | `star_idft_star`, `freqResponseMat_vecMulVec_star` |
| Corollary 3.4 (lines 415–425) | `fourierMatrix_conjTranspose_mul_convMat_vecMulVec_star`, `fourierMatrix_conjTranspose_mul_combMat_vecMulVec_star` |
| Section 4: Frobenius orthonormal expansion (lines 430–465) | `fourierExp`, `frobeniusInner`, `matrix_eq_sum_orthonormal`, `matrix_orthonormal_coeff_unique`, `frobeniusInner_rankOne_orthonormal` |
| Proposition 4.1 (lines 467–510) | `HasFourierConjSymm`, `isReal_iff_hasFourierConjSymm_freqResponseMat`, `hasFourierConjSymm_tfae` |
| Lemma 4.2 (lines 515–550) | `freqBandMat`, `freqBandMask_zero`, `freqBandMask_general`, `freqBandMask_nyquist`, `freqResponseMat_freqBandMask`, `fourierMatrix_conjTranspose_mul_convMat_freqBandMask` |
| Example 4.3 (lines 555–677) | `ex43_hasFourierConjSymm`, `ex43_freqResponseMat`, `ex43_convMat`, `ex43_freqBandMat`, `ex43_combMat_bands`, `ex43_combMat_F0_erratum`, `ex43_band_masks_and_decomp` |
| Example 4.4 (lines 680–743) | `ex44_fourierExp_one`, `ex44_hasFourierConjSymm`, `ex44_identities` |
| Lemma 4.5 (lines 745–803) | `freqShift`, `dft_fourierExp_mul`, `convMat_freqBandMask_zero_mulVec`, `convMat_freqBandMask_nyquist_mulVec`, `convMat_freqBandMask_general_mulVec`, `convMat_mulVec_freqBand_decomp` |
| Example 4.6 (lines 805–866) | `ex46_hasFourierConjSymm`, `ex46_combMat_F`, `ex46_convMat_decomp` |

## Formalization Notes

1. **Typographical entries in $\mathrm{comb}(F_0)$ in Example 4.3 (`main.tex`, lines 590–595, `arXiv:2503.11681v1`)**:
   - **Note**: For $N = 4$ and $F_0$ having row $0$ equal to $(1, 2 - i, 1, 2 + i)$ and rows $1, 2, 3$ equal to zero, the definition $(\mathrm{comb}(F_0))_{r, s} = (F_0)_{r - s, r}$ (for $r, s \in \mathbb{Z}/4\mathbb{Z}$) gives a diagonal matrix with diagonal entries $(1, 2 - i, 1, 2 + i)$ and zeros in all off-diagonal positions. In lines 590–595 of `main.tex`, the displayed matrix for $\mathrm{comb}(F_0)$ repeats row $0$ of $F_0$ across the entire top row $(1, 2 - i, 1, 2 + i)$ instead of $(1, 0, 0, 0)$, and prints $2 - i$ instead of $2 + i$ in position $(3, 3)$ (0-indexed).
   - **Formal Counterexample & Repair**: Formalized in [`Papers/arxiv_2503_11681/Examples.lean`](Papers/arxiv_2503_11681/Examples.lean):
     - `Papers.arxiv_2503_11681.ex43_combMat_F0_erratum` proves under the standing assumptions of Example 4.3 (`HasFourierConjSymm ex43F` and `freqBandMat ex43F 0 = ex43F0`) that `combMat ex43F0 ≠ ex43CombF0Printed`, specifically in entries `(0, 1)` (`0 ≠ 2 - I`) and `(3, 3)` (`2 + I ≠ 2 - I`).
     - `Papers.arxiv_2503_11681.ex43_combMat_bands` establishes the exact matrix `combMat ex43F0 = ex43CombF0` (`diag(1, 2 - i, 1, 2 + i)`), restoring the identity $\mathrm{comb}(F_0) + \mathrm{comb}(F_1) + \mathrm{comb}(F_2) = \mathrm{comb}(F)$.

2. **Index range, variable name, and standing symmetry hypothesis in Lemma 4.2, bullet 2 (`main.tex`, `arXiv:2503.11681v1`)**:
   - **Note**: In the statement of Lemma 4.2 (bullet 2), `main.tex` prints the index range as $0 \le k \le \lfloor N/2 \rfloor$ and writes $\mathbf{exp}_j$ / $\mathbf{exp}_{N-j}$ in place of $\mathbf{exp}_k$ / $\mathbf{exp}_{N-k}$, while leaving Section 4's standing Fourier conjugate symmetry assumption on $F$ implicit (the proof in `main.tex` uses $\mathbf{exp}_k$ and $\mathbf{f}_{N-k} = \mathrm{conj}(J\mathbf{f}_k)$). The boundary cases $k = 0$ and $k = N/2$ (for even $N$) are already handled separately by bullets 1 and 3 without the factor of $2$.
   - **Formalization**: In [`Papers/arxiv_2503_11681/FrequencyFiltering.lean`](Papers/arxiv_2503_11681/FrequencyFiltering.lean), `Papers.arxiv_2503_11681.freqBandMask_general` formalizes bullet 2 using the interior-band condition `-k ≠ k` in `ZMod N` (corresponding to $0 < k < N/2$, complementing `freqBandMask_zero` for $k = 0$ and `freqBandMask_nyquist` for `-k = k`), with `fourierExp k` ($\mathbf{exp}_k$) and `fourierExp (-k)` ($\mathbf{exp}_{N-k}$), and makes the standing assumption `HasFourierConjSymm F` explicit.

## Source & Attribution

- **Title**: Convolution and Combination Matrices in Non-stationary Filtering
- **Author / Creator**: Peter Zizler
- **Source**: [arXiv:2503.11681](https://arxiv.org/abs/2503.11681) (`arXiv:2503.11681v1`, submitted 2025-03-03, revised 2025-03-18)
- **Copyright**: Copyright © 2025 Peter Zizler
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL <https://creativecommons.org/licenses/by/4.0/>, legal code <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Warranty Disclaimer**: Provided as-is without warranties of any kind in accordance with Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated derivative adaptation translating the mathematical definitions, proofs, and examples of `arXiv:2503.11681v1` into formal Lean 4 code.
- **Non-Endorsement**: No endorsement of this formalization by Peter Zizler is implied.
