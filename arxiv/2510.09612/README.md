# Special-Affine Wavelets: Multi-Resolution Analysis and Function Approximation in $L^2(\mathbb{R})$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vikash K. Sahu, Waseem Z. Lone, and Amit K. Verma, *Special-Affine Wavelets: Multi-Resolution Analysis and Function Approximation in $L^2(\mathbb{R})$*, `arXiv:2510.09612` (`Vikash_Affine.tex`).

## Formalization Notes

The following discrepancies in `Vikash_Affine.tex` (`arXiv:2510.09612`) were identified during formalization, verified via compiling Lean 4 counterexamples on genuine carriers satisfying all standing assumptions of the paper (`det M = 1`, `B > 0`), and repaired in the corresponding theorems:

1. **Sign of inverse affine parameter after Eq. (2.3) and argument order in Remark 2.2 (`Vikash_Affine.tex`, lines 206 and 209)**:
   - *Discrepancy*: For $S = [M \mid \Lambda]$ with $M = \bigl[\begin{smallmatrix} A & B \\ C & D \end{smallmatrix}\bigr]$ ($\det M = 1$) and $\Lambda = (p, q)^\top$, the unnumbered display on line 206 writes $\Lambda^{-1} = (Dp - Bq, Aq - Cp)^\top$, omitting the minus sign in $-M^{-1}\Lambda = (Bq - Dp, Cp - Aq)^\top$. In addition, Remark 2.2 (line 209) writes $\mathcal{K}_{S^{-1}}(x, \zeta)$ on the left-hand side instead of $\mathcal{K}_{S^{-1}}(\zeta, x)$ (compare Eq. (2.3) on line 199).
   - *Counterexample & Repair*: `Papers.arxiv_2510_09612.not_saftKernel_inv_eq_conj_unsigned` (`Papers/arxiv_2510_09612/SAFT.lean`) refutes the unsigned $\Lambda^{-1}$ formula on `SAFTParam.exampleOne`; `SAFTParam.inv` and `saftKernel_inv_eq_conj` prove the exact inverse kernel identity with $\Lambda^{-1} = -M^{-1}\Lambda$ and $\mathcal{K}_{S^{-1}}(\zeta, x)$.

2. **Chirp parameter in Lemma 2.3(i), Eq. (2.5) (`Vikash_Affine.tex`, line 224)**:
   - *Discrepancy*: Eq. (2.5) prints $2Dx(\tfrac{1}{a} - 1)$ inside the exponential on the right-hand side instead of $2px(\tfrac{1}{a} - 1)$, whereas the proof on lines 251–260 carries $2up(\tfrac{1}{a} - 1)$ with $p$.
   - *Counterexample & Repair*: `Papers.arxiv_2510_09612.not_saftIntegral_eq_with_D_typo` (`Papers/arxiv_2510_09612/SAFT.lean`) witnesses the failure of the $2Dx$ formula; `saftIntegral_comp_mul_left` and `saftLIE_unscaledDilateCLM` prove the amended identity with $p$.

3. **Sample chirp phase in Theorem 2.5, Eq. (2.9) (`Vikash_Affine.tex`, line 335)**:
   - *Discrepancy*: Eq. (2.9) prints $A(nT)^2 + pnT$ in the sample phase factor instead of $A(nT)^2 + 2pnT$, whereas lines 368 and 370 of the proof and the Section 3 specializations (lines 390, 394, 422, 455) carry the factor $2$.
   - *Counterexample & Repair*: `Papers.arxiv_2510_09612.not_saftShannon_with_pnT_typo` (`Papers/arxiv_2510_09612/SAFTSampling.lean`) refutes the $pnT$ formula on `SAFTParam.exampleOne` at $x = 1$; `IsSAFTBandLimited.hasSum_saftShannon_L2`, `IsSAFTBandLimited.hasSum_saftShannon_pointwise`, and `IsSAFTBandLimitedFun.eq_tsum_shannon` prove the repaired $2pnT$ expansion.

4. **General scaling function in Definition 3.1(d) (`Vikash_Affine.tex`, line 474)**:
   - *Discrepancy*: Line 474 prints $f(n)\,\mathrm{sinc}(x - n)$ inside the definition of $\varphi_{S, 0, n}(x)$ instead of $\varphi(x - n)$ (carried over from the sinc specialization on line 394, whereas lines 500, 584, 775, 785, and 839 use $\varphi(x - n)$).
   - *Repair*: `Papers.arxiv_2510_09612.IsSAMRA` (`Papers/arxiv_2510_09612/SAFTSampling.lean`) defines condition (d) in terms of the general scaling atoms `saftAtomLp S φ 0 n`.

5. **Fourier transform normalization in Lemma 3.3, Eq. (3.4) (`Vikash_Affine.tex`, line 488)**:
   - *Discrepancy*: Under the unitary angular-frequency Fourier transform $\mathcal{F}[f](\zeta) = (2\pi)^{-1/2} \int_{\mathbb{R}} f(x) e^{-i\zeta x}\,dx$ fixed in Eq. (1.1) (line 140), the periodized squared modulus $\sum_{k \in \mathbb{Z}} |\mathcal{F}[\varphi](\zeta + 2k\pi)|^2$ equals $(2\pi)^{-1}$ rather than $1$ (the $= 1$ identity holds for the unnormalized angular Fourier transform $\sqrt{2\pi}\,\mathcal{F}_{\mathrm{B}}$ or for the ordinary-frequency Fourier transform).
   - *Counterexample & Repair*: `Papers.arxiv_2510_09612.not_spectralPeriodizationNormSq_eq_one_haar` (`Papers/arxiv_2510_09612/SAMRAFilters.lean`) refutes the $= 1$ normalization on `haarScalingLp`; `orthonormal_saftAtomLp_zero_iff`, `orthonormal_saftAtomLp_zero_iff_unnormalized`, and `orthonormal_saftAtomLp_zero_iff_fourierTransform` state all three equivalent normalizations.

6. **Low-pass filter phase in Eq. (3.7) (`Vikash_Affine.tex`, line 588)**:
   - *Discrepancy*: Line 588 prints $\tfrac{An^2}{4} + 2pn$ inside the exponential defining $h_n$ instead of $\tfrac{An^2}{4} + pn$, whereas Eqs. (3.8) and (3.9) (lines 592 and 598) use $pn$.
   - *Counterexample & Repair*: `Papers.arxiv_2510_09612.not_saftRefinement_with_two_p_n_typo` (`Papers/arxiv_2510_09612/SAMRAFilters.lean`) refutes the $2pn$ formula on `SAFTParam.exampleOne` and `haarScalingLp`; `saftLowPassCoeff` and `hasSum_saftRefinement` prove the exact special affine refinement equation with $pn$.

7. **Complex conjugation in cross-orthogonality QMF Eq. (3.19) (`Vikash_Affine.tex`, line 680)**:
   - *Discrepancy*: Line 680 prints $S_0(\zeta/2) S_1(\zeta/2) + S_0(\zeta/2 + \pi) S_1(\zeta/2 + \pi) = 0$, omitting the complex conjugation on $S_1$ present in lines 664–674.
   - *Repair*: `Papers.arxiv_2510_09612.saft_cross_orthogonality_qmf_iff` and `saftPolyphaseMatrix_unitary_iff` (`Papers/arxiv_2510_09612/SAMRAFilters.lean`) formalize the conjugate QMF relation $S_0(\zeta/2)\overline{S_1(\zeta/2)} + S_0(\zeta/2 + \pi)\overline{S_1(\zeta/2 + \pi)} = 0$.

8. **Wavelet filter index in Eq. (3.25) and coefficients/phases in Examples 3.5–3.6 (`Vikash_Affine.tex`, lines 769, 821–823, 855, 864, 866)**:
   - *Discrepancy*: Line 769 prints $\overline{h_k}$ instead of $\overline{h_{1 - k}}$ in $d_k = (-1)^{1 - k}\overline{h_{1 - k}}\exp\{-\frac{i}{2B}(\frac{A((1 - k)^2 + k^2)}{4} + p)\}$ (whereas the derivation in Eqs. (3.23)–(3.24) on lines 749–765 and the evaluations in Examples 3.5–3.6 on lines 799 and 864 use $\overline{h_{1 - k}}$). In Example 3.5, Eq. (3.27) (lines 821–823) omits the prefactor $\frac{2}{\pi(n - 1)}(-1)^{-n}\cos(\frac{n\pi}{2})$ inside the sum and prints $Ax^2/4$ instead of $Ax^2$ in the leading term. In Example 3.6, line 855 prints $d_0 = +\frac{1}{\sqrt{2}}$ instead of $-\frac{1}{\sqrt{2}}$, and Eq. (3.28) (lines 864 and 866) prints $Ax^2 + p$ instead of $Ax^2 + 2px$.
   - *Counterexample & Repair*: `Papers.arxiv_2510_09612.not_saftHighPass_with_h_k_typo` (`Papers/arxiv_2510_09612/SAMRAWavelets.lean`) refutes the $\overline{h_k}$ formula on `SAFTParam.exampleOne` and `haarScalingLp`; `saftWaveletCoeff`, `samraTheorem3_4_waveletHilbertBasis`, `hasSum_shannonSAFTMotherWavelet`, and `coeFn_haarSAFTMotherWavelet` formalize the amended statements.

9. **Imaginary-part restriction in Section 4, Eqs. (4.1), (4.4), and (4.5)–(4.6) (`Vikash_Affine.tex`, lines 888–916)**:
   - *Discrepancy*: Defining $h_\sigma(\varsigma)$ for $\sigma \ge 2$ via $\mp \mathrm{Im}(\psi_{S, 0, 0})$ makes $h_\sigma$ vanish identically for all $\sigma \ge 2$ whenever $A = 0$ and $p = 0$ (including the classical Fourier parameter $S = \mathrm{SAFTParam.fourier}$ with $\det M = 1, B = 1 > 0$), so $\{h_\sigma\}_{\sigma \ge 1}$ cannot span $L^2([0, 1))$.
   - *Counterexample & Repair*: `Papers.arxiv_2510_09612.saftImagWaveletFun_fourier_eq_zero` and `not_dense_span_saftImagWaveletFun_fourier` (`Papers/arxiv_2510_09612/Approximation.lean`) witness this degeneracy; retaining the full complex unimodular chirp yields an orthonormal `HilbertBasis` (`saftHaarHilbertBasis`, `hasSum_saftHaarHilbertBasis`) and nonsingular collocation matrices (`isUnit_saftHaarCollocationMatrix`) for all $S$.

## Source & Attribution

- **Title**: *Special-Affine Wavelets: Multi-Resolution Analysis and Function Approximation in L^2(R)*
- **Author(s)**: Vikash K. Sahu, Waseem Z. Lone, Amit K. Verma
- **Copyright**: Copyright © 2025 Vikash K. Sahu, Waseem Z. Lone, Amit K. Verma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.09612 (`arXiv:2510.09612v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, lemmas, theorems, examples, and counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- Every formalizable mathematical statement across Sections 2, 3, and 4 of `Vikash_Affine.tex` (lines 177–946) is formalized on canonical `Mathlib` and `PaperLib` carriers (`Lp ℂ 2 volume`, `HilbertBasis`, `Lp.bochnerPlancherelEquiv`, `Lp.dilateLinearIsometryEquiv`, `Gabor.translateLp`, `lct1DLIE`, `IsComplexDyadicMRA`, and `shannonHilbertBasis`), with every declaration scoped inside `namespace Papers.arxiv_2510_09612`.
- Minor typographical and sign/normalization discrepancies in the compiled preprint are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Overview

| Module | Source Section (`Vikash_Affine.tex`) | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2510_09612.lean`](Papers/arxiv_2510_09612/) | Sections 1–4 | Top-level entry point importing all five paper modules |
| [`Papers/arxiv_2510_09612/SAFT.lean`](Papers/arxiv_2510_09612/SAFT.lean) | Section 2 (lines 177–276) | Augmented matrices `SAFTParam` (`det M = 1`, `b ≠ 0`), inverse `SAFTParam.inv`, SAFT kernel and unitary `L²(ℝ, ℂ)` operator `saftLIE`, Parseval identity, inversion theorem, LCT specialization, and dilation-modulation identities (Definition 2.1, Remark 2.2, Lemma 2.3) |
| [`Papers/arxiv_2510_09612/SAFTSampling.lean`](Papers/arxiv_2510_09612/SAFTSampling.lean) | Sections 2–3 (lines 278–482) | SAFT band-limited subspaces, classical band-limited auxiliary signal `saftAuxSignal` (Lemma 2.4), SAFT Whittaker–Shannon sampling theorem (Theorem 2.5), dyadic SAFT spaces $\mathscr{V}_S^k$, orthonormal sinc-chirp Hilbert bases, and `IsSAMRA` (Definition 3.1, Remark 3.2) |
| [`Papers/arxiv_2510_09612/SAMRAFilters.lean`](Papers/arxiv_2510_09612/SAMRAFilters.lean) | Section 3 (lines 483–738) | SAMRA orthonormality characterization (Lemma 3.3), special affine refinement equation, $2\pi$-periodic filter symbols $S_0$ and $S_1$, QMF polyphase matrix unitarity, detail spaces $\mathscr{W}_S^k$, orthogonal decomposition $L^2(\mathbb{R}) = \bigoplus_k \mathscr{W}_S^k$, and anti-periodic Fourier vanishing |
| [`Papers/arxiv_2510_09612/SAMRAWavelets.lean`](Papers/arxiv_2510_09612/SAMRAWavelets.lean) | Section 3 (lines 740–883) | Canonical high-pass QMF symbol $S_1(\zeta) = e^{-i\zeta}\overline{S_0(\zeta + \pi)}$, wavelet filter coefficients $d_k$, completeness theorem (Theorem 3.4) constructing an orthonormal `HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 volume)`, and closed-form Shannon and Haar special affine wavelet examples (Examples 3.5 and 3.6) |
| [`Papers/arxiv_2510_09612/Approximation.lean`](Papers/arxiv_2510_09612/Approximation.lean) | Example 3.6 & Section 4 (lines 838–946) | Lepik dyadic resolution grid and index bijection on `[0, 1]`, midpoint collocation matrices and nonsingularity, complex SAFT–Haar `HilbertBasis` on `[0, 1)`, and uniform error bounds including the `x ↦ x ^ 2` Table 1 benchmark |
