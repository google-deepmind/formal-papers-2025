module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vikash K. Sahu, Waseem Z. Lone, and Amit K. Verma, "Special-Affine Wavelets: Multi-Resolution
Analysis and Function Approximation in L^2(R)", arXiv:2510.09612,
https://arxiv.org/abs/2510.09612. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.WaveletMRA.HaarMRA
public import Mathlib.Analysis.Real.Pi.Bounds
public import Papers.arxiv_2510_09612.Approximation
public import Papers.arxiv_2510_09612.SAMRAFilters

/-!
# Special Affine Wavelet Filter Coefficients, Completeness Theorem, and Shannon/Haar Examples

This module completes the formalization of Section 3 of Sahu, Lone, and Verma
(`arXiv:2510.09612`, `Vikash_Affine.tex`, lines 740–883), establishing the canonical high-pass
filter symbol `\eqref{V8}`, the explicit special affine wavelet filter coefficients `\eqref{S3E25}`
(with repaired `\overline{h_{1 - k}}` indexing and a counterexample to the printed `\overline{h_k}`
typo), the completeness theorem (Theorem 3.4) constructing an orthonormal wavelet
`HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 volume)` for any SAMRA, and the closed-form Shannon and Haar
special affine wavelet examples (Examples 3.5 and 3.6, `\label{S3EX5}` and `\label{S3EX6}`).

## Main declarations

* `Papers.arxiv_2510_09612.saftWaveletCoeff`,
  `Papers.arxiv_2510_09612.saftFilterSymbol_saftWaveletCoeff`,
  `Papers.arxiv_2510_09612.saftPolyphaseMatrix_unitary_of_saftWaveletCoeff`,
  `Papers.arxiv_2510_09612.not_saftHighPass_with_h_k_typo`:
  special affine wavelet filter coefficients `d_k` (`\eqref{S3E25}`), canonical high-pass QMF
  symbol identity `S_1(ζ) = e^{-i ζ} \overline{S_0(ζ + π)}` (`\eqref{V8}`), polyphase matrix
  unitarity, and counterexample to the `\overline{h_k}` indexing typo on line 769.
* `Papers.arxiv_2510_09612.saftLowPassCoeff_eq_mul_mraScalingCoeff`,
  `Papers.arxiv_2510_09612.saftWaveletCoeff_eq_mul_mraWaveletCoeff`,
  `Papers.arxiv_2510_09612.samraMotherWavelet`,
  `Papers.arxiv_2510_09612.hasSum_samraMotherWavelet`,
  `Papers.arxiv_2510_09612.samraMotherWavelet_mem_samraDetailSpace`,
  `Papers.arxiv_2510_09612.samraDetailHilbertBasis`,
  `Papers.arxiv_2510_09612.samraTheorem3_4_waveletHilbertBasis`:
  exact phase bridge between SAFT and classical Mallat–Meyer scaling/wavelet coefficients, the
  canonical special affine mother wavelet `\psi` (`\eqref{S3E26}`), its `L²` expansion and
  membership in `\mathscr{W}_S^0`, detail-space Hilbert basis, and Theorem 3.4's full
  `L²(ℝ, ℂ)` orthonormal wavelet Hilbert basis.
* `Papers.arxiv_2510_09612.mraScalingCoeff_sincScalingLp`,
  `Papers.arxiv_2510_09612.saftLowPassCoeff_sincScalingLp`,
  `Papers.arxiv_2510_09612.saftWaveletCoeff_sincScalingLp`,
  `Papers.arxiv_2510_09612.shannonSAFTMotherWavelet`,
  `Papers.arxiv_2510_09612.hasSum_shannonSAFTMotherWavelet`,
  `Papers.arxiv_2510_09612.shannonSAFTWavelet_hilbertBasis`:
  Example 3.5 closed-form scaling coefficients `h_n`, wavelet coefficients `d_n`,
  sinc special affine mother wavelet expansion (`\eqref{V10}`), and Shannon–SAFT Hilbert basis.
* `Papers.arxiv_2510_09612.haarSAMRASpace`, `Papers.arxiv_2510_09612.isSAMRA_haarSAMRASpace`,
  `Papers.arxiv_2510_09612.saftLowPassCoeff_haarScalingLp`,
  `Papers.arxiv_2510_09612.saftWaveletCoeff_haarScalingLp`,
  `Papers.arxiv_2510_09612.haarSAFTMotherWavelet`,
  `Papers.arxiv_2510_09612.coeFn_haarSAFTMotherWavelet`,
  `Papers.arxiv_2510_09612.haarSAFTWavelet_hilbertBasis`:
  Example 3.6 Haar SAMRA in `L²(ℝ, ℂ)`, exact Haar SAFT scaling and wavelet
  coefficients, almost-everywhere identification with `saftHaarMotherWavelet` (`\eqref{V11}`), and
  Haar–SAFT Hilbert basis of `L²(ℝ, ℂ)`.

## Source correspondence

Corresponds to `Vikash_Affine.tex`, Section 3 (lines 740–883):
* `\eqref{V8}`, `\eqref{V9}`, `\eqref{S3E25}` (lines 740–771): `saftWaveletCoeff`,
  `saftFilterSymbol_saftWaveletCoeff`, `saftPolyphaseMatrix_unitary_of_saftWaveletCoeff`,
  `not_saftHighPass_with_h_k_typo`.
* Theorem `\label{S3T1}`, `\eqref{S3E26}` (lines 773–780): `samraMotherWavelet`,
  `hasSum_samraMotherWavelet`, `samraMotherWavelet_mem_samraDetailSpace`,
  `samraDetailHilbertBasis`, `samraTheorem3_4_waveletHilbertBasis`.
* Example `\label{S3EX5}`, `\eqref{V10}` (lines 784–835): `saftLowPassCoeff_sincScalingLp`,
  `saftWaveletCoeff_sincScalingLp`, `shannonSAFTMotherWavelet`,
  `hasSum_shannonSAFTMotherWavelet`, `shannonSAFTWavelet_hilbertBasis`.
* Example `\label{S3EX6}`, `\eqref{V11}` (lines 838–883): `haarSAMRASpace`,
  `isSAMRA_haarSAMRASpace`, `saftLowPassCoeff_haarScalingLp`, `saftWaveletCoeff_haarScalingLp`,
  `haarSAFTMotherWavelet`, `coeFn_haarSAFTMotherWavelet`, `haarSAFTWavelet_hilbertBasis`.

## Formalization Notes

* Eq. `\eqref{S3E25}` (line 769) prints `\overline{h_k}` in the formula for `d_k` instead of
  `\overline{h_{1 - k}}` (whereas Eqs. `\eqref{V8}`–`\eqref{V9}` on lines 749–765 and Examples 3.5
  and 3.6 on lines 799 and 864 require `\overline{h_{1 - k}}`). Refuted on `SAFTParam.exampleOne`
  and `haarScalingLp` by `not_saftHighPass_with_h_k_typo`.
* Example `\label{S3EX5}`, Eq. `\eqref{V10}` (lines 821–823) drops the prefactor
  `\frac{2}{\pi(n - 1)} (-1)^{-n} \cos(\frac{n\pi}{2})` inside the sum and prints `\frac{A x^2}{4}`
  in the leading term instead of `A x^2`; `hasSum_shannonSAFTMotherWavelet` formalizes the exact
  series from lines 806–820.
* Example `\label{S3EX6}` (lines 853–859) prints `d_0 = +\frac{1}{\sqrt{2}}` with a plus sign
  instead of `d_0 = -\frac{1}{\sqrt{2}}`, contradicting Eq. `\eqref{V11}` on line 864
  (`-\exp\{-\frac{i}{2B}(A x^2 + 2 p x)\}` on `[0, 1/2)`).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal FourierTransform InnerProductSpace Matrix ComplexConjugate

namespace Papers.arxiv_2510_09612

/-! ### 1. Wavelet Filter Coefficients `\eqref{S3E25}` and Canonical High-Pass Symbol `\eqref{V8}`
-/

/-- Special affine wavelet filter coefficients `d_k` (`\eqref{S3E25}`, line 769, with repaired
`\overline{h_{1 - k}}` indexing):
`d_k = (-1)^{1 - k} \overline{h_{1 - k}} \exp(-i / (2 B) * (A ((1 - k)^2 + k^2) / 4 + p))`. -/
def saftWaveletCoeff (S : SAFTParam) (h : ℤ → ℂ) (k : ℤ) : ℂ :=
  ((-1 : ℂ) ^ (1 - k)) * star (h (1 - k)) *
    Complex.exp
      (-(((S.a * (((1 - k : ℤ) : ℝ) ^ 2 + (k : ℝ) ^ 2) / 4 + S.p) / (2 * S.b) : ℝ) : ℂ) *
        Complex.I)

/-- Definitional unfolding of `saftWaveletCoeff`. -/
theorem saftWaveletCoeff_def (S : SAFTParam) (h : ℤ → ℂ) (k : ℤ) :
    saftWaveletCoeff S h k =
      ((-1 : ℂ) ^ (1 - k)) * star (h (1 - k)) *
        Complex.exp
          (-(((S.a * (((1 - k : ℤ) : ℝ) ^ 2 + (k : ℝ) ^ 2) / 4 + S.p) / (2 * S.b) : ℝ) : ℂ) *
            Complex.I) := by
  unfold saftWaveletCoeff; rfl

/-- Evaluation formula for `saftWaveletCoeff`. -/
@[simp, grind =]
theorem saftWaveletCoeff_apply (S : SAFTParam) (h : ℤ → ℂ) (k : ℤ) :
    saftWaveletCoeff S h k =
      ((-1 : ℂ) ^ (1 - k)) * star (h (1 - k)) *
        Complex.exp
          (-(((S.a * (((1 - k : ℤ) : ℝ) ^ 2 + (k : ℝ) ^ 2) / 4 + S.p) / (2 * S.b) : ℝ) : ℂ) *
            Complex.I) := by
  unfold saftWaveletCoeff; rfl

private lemma saftWaveletCoeff_term_eq (S : SAFTParam) (h : ℤ → ℂ) (ζ : ℝ) (k : ℤ) :
    saftWaveletCoeff S h k * Complex.exp (-(((k : ℝ) * ζ : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((S.a * (k : ℝ) ^ 2 / 4 + S.p * (k : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
          Complex.I) =
      Complex.exp (-(ζ : ℂ) * Complex.I) *
        star (h (1 - k) * Complex.exp (-((((1 - k : ℤ) : ℝ) * (ζ + Real.pi) : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((S.a * ((1 - k : ℤ) : ℝ) ^ 2 / 4 + S.p * ((1 - k : ℤ) : ℝ)) /
            (2 * S.b) : ℝ) : ℂ) * Complex.I)) := by
  simp only [saftWaveletCoeff_apply, RCLike.star_def, map_mul, ← Complex.exp_conj, map_neg,
    Complex.conj_ofReal, Complex.conj_I]
  have hsign : ((-1 : ℂ) ^ (1 - k)) =
      Complex.exp ((((1 - k : ℤ) : ℝ) * Real.pi : ℝ) * Complex.I) := by
    have h1 : ((-1 : ℂ) ^ (1 - k)) = (Complex.exp (Real.pi * Complex.I)) ^ (1 - k) := by
      rw [Complex.exp_pi_mul_I]
    rw [h1, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  rw [hsign]
  have hL :
      Complex.exp ((((1 - k : ℤ) : ℝ) * Real.pi : ℝ) * Complex.I) * (starRingEnd ℂ) (h (1 - k)) *
          Complex.exp
            (-(((S.a * (((1 - k : ℤ) : ℝ) ^ 2 + (k : ℝ) ^ 2) / 4 + S.p) / (2 * S.b) : ℝ) : ℂ) *
              Complex.I) *
          Complex.exp (-(((k : ℝ) * ζ : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((S.a * (k : ℝ) ^ 2 / 4 + S.p * (k : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
            Complex.I) =
        (starRingEnd ℂ) (h (1 - k)) *
          (Complex.exp ((((1 - k : ℤ) : ℝ) * Real.pi : ℝ) * Complex.I) *
            Complex.exp
              (-(((S.a * (((1 - k : ℤ) : ℝ) ^ 2 + (k : ℝ) ^ 2) / 4 + S.p) / (2 * S.b) : ℝ) : ℂ) *
                Complex.I) *
            Complex.exp (-(((k : ℝ) * ζ : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((((S.a * (k : ℝ) ^ 2 / 4 + S.p * (k : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
              Complex.I)) := by ring
  have hR :
      Complex.exp (-(ζ : ℂ) * Complex.I) *
          ((starRingEnd ℂ) (h (1 - k)) *
            Complex.exp (-((((1 - k : ℤ) : ℝ) * (ζ + Real.pi) : ℝ) : ℂ) * -Complex.I) *
            Complex.exp ((((S.a * ((1 - k : ℤ) : ℝ) ^ 2 / 4 + S.p * ((1 - k : ℤ) : ℝ)) /
              (2 * S.b) : ℝ) : ℂ) * -Complex.I)) =
        (starRingEnd ℂ) (h (1 - k)) *
          (Complex.exp (-(ζ : ℂ) * Complex.I) *
            Complex.exp (-((((1 - k : ℤ) : ℝ) * (ζ + Real.pi) : ℝ) : ℂ) * -Complex.I) *
            Complex.exp ((((S.a * ((1 - k : ℤ) : ℝ) ^ 2 / 4 + S.p * ((1 - k : ℤ) : ℝ)) /
              (2 * S.b) : ℝ) : ℂ) * -Complex.I)) := by ring
  rw [hL, hR]
  congr 1
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hb : (S.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.b_ne_zero
  push_cast
  field_simp [hb]
  ring

/-- **Canonical high-pass QMF symbol identity** (`\eqref{V8}` and `\eqref{V9}`, lines 747–766):
for any absolutely summable sequence `h : ℤ → ℂ`, the filter symbol of `saftWaveletCoeff S h`
satisfies `S_1(ζ) = exp(-i ζ) * star (S_0(ζ + π))` everywhere on `ℝ`. -/
theorem saftFilterSymbol_saftWaveletCoeff (S : SAFTParam) {h : ℤ → ℂ}
    (hh_sum : Summable (fun n : ℤ ↦ ‖h n‖)) (ζ : ℝ) :
    saftFilterSymbol S (saftWaveletCoeff S h) ζ =
      Complex.exp (-(ζ : ℂ) * Complex.I) * star (saftFilterSymbol S h (ζ + Real.pi)) := by
  simp only [saftFilterSymbol_apply, RCLike.star_def, map_mul, ← Complex.ofReal_inv,
    Complex.conj_ofReal]
  have htsum :
      (∑' k : ℤ, saftWaveletCoeff S h k * Complex.exp (-(((k : ℝ) * ζ : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((S.a * (k : ℝ) ^ 2 / 4 + S.p * (k : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
          Complex.I)) =
      Complex.exp (-(ζ : ℂ) * Complex.I) *
        (starRingEnd ℂ) (∑' n : ℤ,
          h n * Complex.exp (-(((n : ℝ) * (ζ + Real.pi) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((((S.a * (n : ℝ) ^ 2 / 4 + S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
              Complex.I)) := by
    rw [Complex.conj_tsum, ← tsum_mul_left]
    have hshift :
        (∑' k : ℤ, Complex.exp (-(ζ : ℂ) * Complex.I) *
          star (h (1 - k) * Complex.exp (-((((1 - k : ℤ) : ℝ) * (ζ + Real.pi) : ℝ) : ℂ) *
            Complex.I) * Complex.exp ((((S.a * ((1 - k : ℤ) : ℝ) ^ 2 / 4 +
              S.p * ((1 - k : ℤ) : ℝ)) / (2 * S.b) : ℝ) : ℂ) * Complex.I))) =
        (∑' n : ℤ, Complex.exp (-(ζ : ℂ) * Complex.I) *
          star (h n * Complex.exp (-(((n : ℝ) * (ζ + Real.pi) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((((S.a * (n : ℝ) ^ 2 / 4 + S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
              Complex.I))) :=
      (Equiv.subLeft (1 : ℤ)).tsum_eq fun k ↦
        Complex.exp (-(ζ : ℂ) * Complex.I) *
          star (h k * Complex.exp (-(((k : ℝ) * (ζ + Real.pi) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((((S.a * (k : ℝ) ^ 2 / 4 + S.p * (k : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
              Complex.I))
    simp_rw [← RCLike.star_def]
    rw [← hshift]
    exact tsum_congr fun k ↦ saftWaveletCoeff_term_eq S h ζ k
  have _ := hh_sum
  rw [htsum]; ring

/-- Unitarity of the `2 × 2` QMF polyphase matrix formed by `saftFilterSymbol S h` and
`saftFilterSymbol S (saftWaveletCoeff S h)` whenever `h` is absolutely summable and satisfies the
low-pass QMF identity at `ζ`. -/
theorem saftPolyphaseMatrix_unitary_of_saftWaveletCoeff (S : SAFTParam) {h : ℤ → ℂ}
    (hh_sum : Summable (fun n : ℤ ↦ ‖h n‖)) (ζ : ℝ)
    (hqmf : ‖saftFilterSymbol S h ζ‖ ^ 2 + ‖saftFilterSymbol S h (ζ + Real.pi)‖ ^ 2 = 1) :
    qmfPolyphaseMatrix (saftFilterSymbol S h) (saftFilterSymbol S (saftWaveletCoeff S h)) ζ *
      (qmfPolyphaseMatrix (saftFilterSymbol S h)
        (saftFilterSymbol S (saftWaveletCoeff S h)) ζ)ᴴ = 1 := by
  have heq : saftFilterSymbol S (saftWaveletCoeff S h) =
      canonicalHighPass (saftFilterSymbol S h) := by
    ext ξ; rw [canonicalHighPass_apply]; exact saftFilterSymbol_saftWaveletCoeff S hh_sum ξ
  rw [heq]
  exact canonicalHighPass_qmf_unitary (saftFilterSymbol_isPeriodic S h) hqmf

/-! ### 2. Exact Phase Bridge to Mallat–Meyer Wavelets and Theorem 3.4 -/

/-- Exact phase relation between `saftLowPassCoeff S φ n` and the classical Mallat–Meyer scaling
coefficient `mraScalingCoeff φ n`:
`h_n = exp(-i / (2 B) * (A n² / 4 + p n)) * ⟪φ_{1, n}, φ⟫`. -/
theorem saftLowPassCoeff_eq_mul_mraScalingCoeff (S : SAFTParam)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    saftLowPassCoeff S φ n =
      Complex.exp (-(((S.a * (n : ℝ) ^ 2 / 4 + S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
        Complex.I) * mraScalingCoeff φ n := by
  rw [saftLowPassCoeff_def, mraScalingCoeff_apply, saftAtomLp_def, saftAtomLp_def,
    dyadicAtomLp_def]
  simp only [zpow_one, zpow_zero, div_one, Int.cast_zero, Gabor.translateLp_zero,
    Lp.dilateLinearIsometryEquiv_one, LinearIsometryEquiv.coe_refl, id_eq, zero_pow two_ne_zero,
    mul_zero, zero_mul, add_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero, one_smul,
    inner_smul_left]
  rw [(saftChirpEquiv S).inner_map_map]
  congr 1
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

/-- Exact phase relation between `saftWaveletCoeff S (saftLowPassCoeff S φ) k` and the classical
Mallat–Meyer wavelet coefficient `mraWaveletCoeff φ k`:
`d_k = exp(-i / (2 B) * (A k² / 4 + p k)) * (-1)^{1 - k} \overline{c_{1 - k}}`. -/
theorem saftWaveletCoeff_eq_mul_mraWaveletCoeff (S : SAFTParam)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) :
    saftWaveletCoeff S (saftLowPassCoeff S φ) k =
      Complex.exp (-(((S.a * (k : ℝ) ^ 2 / 4 + S.p * (k : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
        Complex.I) * mraWaveletCoeff φ k := by
  rw [saftWaveletCoeff_apply, saftLowPassCoeff_eq_mul_mraScalingCoeff, mraWaveletCoeff_apply]
  simp only [RCLike.star_def, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal,
    Complex.conj_I]
  have h1 :
      ((-1 : ℂ) ^ (1 - k)) *
          (Complex.exp (-(((S.a * ((1 - k : ℤ) : ℝ) ^ 2 / 4 + S.p * ((1 - k : ℤ) : ℝ)) /
              (2 * S.b) : ℝ) : ℂ) * -Complex.I) *
            (starRingEnd ℂ) (mraScalingCoeff φ (1 - k))) *
          Complex.exp
            (-(((S.a * (((1 - k : ℤ) : ℝ) ^ 2 + (k : ℝ) ^ 2) / 4 + S.p) / (2 * S.b) : ℝ) : ℂ) *
              Complex.I) =
        (Complex.exp (-(((S.a * ((1 - k : ℤ) : ℝ) ^ 2 / 4 + S.p * ((1 - k : ℤ) : ℝ)) /
            (2 * S.b) : ℝ) : ℂ) * -Complex.I) *
          Complex.exp
            (-(((S.a * (((1 - k : ℤ) : ℝ) ^ 2 + (k : ℝ) ^ 2) / 4 + S.p) / (2 * S.b) : ℝ) : ℂ) *
              Complex.I)) *
          (((-1 : ℂ) ^ (1 - k)) * (starRingEnd ℂ) (mraScalingCoeff φ (1 - k))) := by ring
  rw [h1]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  have hb : (S.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.b_ne_zero
  push_cast
  field_simp [hb]
  ring

private lemma saftWaveletCoeff_smul_saftAtomLp_one (S : SAFTParam)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) :
    saftWaveletCoeff S (saftLowPassCoeff S φ) k • saftAtomLp S φ 1 k =
      saftChirpEquiv S (mraWaveletCoeff φ k • dyadicAtomLp φ 1 k) := by
  rw [saftWaveletCoeff_eq_mul_mraWaveletCoeff, saftAtomLp_def, dyadicAtomLp_def,
    map_smul, smul_smul]
  congr 1
  have h1 :
      Complex.exp (-(((S.a * (k : ℝ) ^ 2 / 4 + S.p * (k : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
          Complex.I) * mraWaveletCoeff φ k *
        Complex.exp ((((S.a * ((k : ℝ) / (2 : ℝ) ^ (1 : ℤ)) ^ 2 +
          2 * S.p * ((k : ℝ) / (2 : ℝ) ^ (1 : ℤ))) / (2 * S.b) : ℝ) : ℂ) * Complex.I) =
      mraWaveletCoeff φ k *
        (Complex.exp (-(((S.a * (k : ℝ) ^ 2 / 4 + S.p * (k : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
            Complex.I) *
          Complex.exp ((((S.a * ((k : ℝ) / (2 : ℝ) ^ (1 : ℤ)) ^ 2 +
            2 * S.p * ((k : ℝ) / (2 : ℝ) ^ (1 : ℤ))) / (2 * S.b) : ℝ) : ℂ) * Complex.I)) := by ring
  rw [h1, ← Complex.exp_add]
  have harg : -(((S.a * (k : ℝ) ^ 2 / 4 + S.p * (k : ℝ)) / (2 * S.b) : ℝ) : ℂ) * Complex.I +
      (((S.a * ((k : ℝ) / (2 : ℝ) ^ (1 : ℤ)) ^ 2 + 2 * S.p * ((k : ℝ) / (2 : ℝ) ^ (1 : ℤ))) /
        (2 * S.b) : ℝ) : ℂ) * Complex.I = 0 := by
    simp only [zpow_one]; push_cast; ring
  rw [harg, Complex.exp_zero, mul_one]

/-- The canonical special affine mother wavelet `\psi_{S, 0, 0}` associated with a SAMRA
`hMRA : IsSAMRA S V φ` (Theorem 3.4, `\eqref{S3E26}`, lines 774–780). -/
def samraMotherWavelet {S : SAFTParam}
    {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hMRA : IsSAMRA S V φ) : Lp ℂ 2 (volume : Measure ℝ) :=
  saftChirpEquiv S (mallatMotherWavelet (isComplexDyadicMRA_of_isSAMRA hMRA))

/-- Unconditional `L²(ℝ, ℂ)` expansion (`\eqref{S3E26}`, line 777) of `samraMotherWavelet hMRA`
in terms of the special affine wavelet coefficients `saftWaveletCoeff S (saftLowPassCoeff S φ) k`
and level-1 scaling atoms `saftAtomLp S φ 1 k`. -/
theorem hasSum_samraMotherWavelet {S : SAFTParam}
    {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hMRA : IsSAMRA S V φ) :
    HasSum (fun k : ℤ ↦ saftWaveletCoeff S (saftLowPassCoeff S φ) k • saftAtomLp S φ 1 k)
      (samraMotherWavelet hMRA) := by
  have hsum := ((saftChirpEquiv S).toContinuousLinearEquiv.toContinuousLinearMap).hasSum
    (hasSum_mallatMotherWavelet (isComplexDyadicMRA_of_isSAMRA hMRA))
  refine hsum.congr_fun fun k ↦ ?_
  have hcoe : ∀ y, ((saftChirpEquiv S).toContinuousLinearEquiv.toContinuousLinearMap) y =
      saftChirpEquiv S y := fun _ ↦ rfl
  rw [hcoe (mraWaveletCoeff φ k • dyadicAtomLp φ 1 k)]
  exact saftWaveletCoeff_smul_saftAtomLp_one S φ k

/-- `saftAtomLp S (mallatMotherWavelet (isComplexDyadicMRA_of_isSAMRA hMRA)) 0 0` coincides with
`samraMotherWavelet hMRA` (`\psi_{S, 0, 0}`). -/
theorem saftAtomLp_mallatMotherWavelet_zero_zero {S : SAFTParam}
    {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hMRA : IsSAMRA S V φ) :
    saftAtomLp S (mallatMotherWavelet (isComplexDyadicMRA_of_isSAMRA hMRA)) 0 0 =
      samraMotherWavelet hMRA := by
  rw [saftAtomLp_def, samraMotherWavelet]
  simp only [zpow_zero, div_one, Int.cast_zero, Gabor.translateLp_zero,
    Lp.dilateLinearIsometryEquiv_one, LinearIsometryEquiv.coe_refl, id_eq, zero_pow two_ne_zero,
    mul_zero, zero_mul, add_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero, one_smul]

/-- The canonical special affine mother wavelet `\psi_{S, 0, 0}` belongs to the level-0 detail
subspace `\mathscr{W}_S^0` (`samraDetailSpace V 0`). -/
theorem samraMotherWavelet_mem_samraDetailSpace {S : SAFTParam}
    {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hMRA : IsSAMRA S V φ) :
    samraMotherWavelet hMRA ∈ samraDetailSpace V 0 := by
  have hD := isComplexDyadicMRA_of_isSAMRA hMRA
  let b0 := mallatDetailHilbertBasis hD
  have hmem0 : mallatMotherWavelet hD ∈
      mraDetailSpace (fun j ↦ (V j).comap (saftChirpEquiv S).toLinearMap) 0 := by
    have h0 := (b0 0).2
    rw [coe_mallatDetailHilbertBasis hD 0, Int.cast_zero, Gabor.translateLp_zero] at h0
    exact h0
  rw [samraMotherWavelet]
  exact comap_saftChirpEquiv_detailSpace_aux hMRA 0 _ hmem0
where
  comap_saftChirpEquiv_detailSpace_aux {S : SAFTParam}
      {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}
      (_ : IsSAMRA S V φ) (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
      f ∈ mraDetailSpace (fun j ↦ (V j).comap (saftChirpEquiv S).toLinearMap) k →
        saftChirpEquiv S f ∈ samraDetailSpace V k := by
    intro hf
    rw [mem_mraDetailSpace_iff] at hf
    rw [mem_samraDetailSpace]
    refine ⟨hf.1, ?_⟩
    rw [Submodule.mem_orthogonal] at hf ⊢
    intro u hu
    have hu' : (saftChirpEquiv S).symm u ∈ (V k).comap (saftChirpEquiv S).toLinearMap := by
      simp only [Submodule.mem_comap, LinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.apply_symm_apply]
      exact hu
    rw [← (saftChirpEquiv S).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
    exact hf.2 _ hu'

/-- Level-0 detail-space Hilbert basis (`\label{S3T1}`, lines 775–779): letting
`ψ := mallatMotherWavelet (isComplexDyadicMRA_of_isSAMRA hMRA)`, the level-0 SAFT wavelet atoms
`{saftAtomLp S ψ 0 n : n ∈ ℤ}` form an orthonormal `HilbertBasis` of `\mathscr{W}_S^0`
(`samraDetailSpace V 0`). -/
theorem samraDetailHilbertBasis {S : SAFTParam}
    {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hMRA : IsSAMRA S V φ) :
    ∃ b0 : HilbertBasis ℤ ℂ (samraDetailSpace V 0),
      ∀ n : ℤ, (b0 n : Lp ℂ 2 (volume : Measure ℝ)) =
        saftAtomLp S (mallatMotherWavelet (isComplexDyadicMRA_of_isSAMRA hMRA)) 0 n := by
  have hD := isComplexDyadicMRA_of_isSAMRA hMRA
  let ψ0 := mallatMotherWavelet hD
  have hmem_all : ∀ n : ℤ, saftAtomLp S ψ0 0 n ∈ samraDetailSpace V 0 := by
    intro n
    have htr_mem : Gabor.translateLp (n : ℝ) ψ0 ∈
        mraDetailSpace (fun j ↦ (V j).comap (saftChirpEquiv S).toLinearMap) 0 := by
      have hn := (mallatDetailHilbertBasis hD n).2
      rw [coe_mallatDetailHilbertBasis hD n] at hn
      exact hn
    have hch_mem : saftChirpEquiv S (Gabor.translateLp (n : ℝ) ψ0) ∈ samraDetailSpace V 0 := by
      rw [mem_mraDetailSpace_iff] at htr_mem
      rw [mem_samraDetailSpace]
      refine ⟨htr_mem.1, ?_⟩
      rw [Submodule.mem_orthogonal] at htr_mem ⊢
      intro u hu
      have hu' : (saftChirpEquiv S).symm u ∈ (V 0).comap (saftChirpEquiv S).toLinearMap := by
        simp only [Submodule.mem_comap, LinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.apply_symm_apply]
        exact hu
      rw [← (saftChirpEquiv S).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
      exact htr_mem.2 _ hu'
    rw [saftAtomLp_def]
    simp only [zpow_zero, div_one, Lp.dilateLinearIsometryEquiv_one, LinearIsometryEquiv.coe_refl,
      id_eq]
    exact Submodule.smul_mem _ _ hch_mem
  have hortho : Orthonormal ℂ
      (fun n : ℤ ↦ (⟨saftAtomLp S ψ0 0 n, hmem_all n⟩ : samraDetailSpace V 0)) := by
    rw [orthonormal_iff_ite]
    intro m n
    rw [Submodule.coe_inner]
    change ⟪saftAtomLp S ψ0 0 m, saftAtomLp S ψ0 0 n⟫_ℂ = _
    rw [saftAtomLp_def, saftAtomLp_def]
    simp only [zpow_zero, div_one, Lp.dilateLinearIsometryEquiv_one, LinearIsometryEquiv.coe_refl,
      id_eq, inner_smul_left, inner_smul_right, (saftChirpEquiv S).inner_map_map]
    have horth0 : ⟪Gabor.translateLp (m : ℝ) ψ0, Gabor.translateLp (n : ℝ) ψ0⟫_ℂ =
        if m = n then 1 else 0 :=
      orthonormal_iff_ite.mp (orthonormal_translateLp_mallatMotherWavelet hD) m n
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte] at horth0 ⊢
      rw [horth0, mul_one, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one,
        one_pow]
    · simp only [hmn, ↓reduceIte] at horth0 ⊢
      rw [horth0, mul_zero, mul_zero]
  have hbot :
      (Submodule.span ℂ (Set.range (fun n : ℤ ↦
        (⟨saftAtomLp S ψ0 0 n, hmem_all n⟩ : samraDetailSpace V 0))))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ hx_orth
    ext1
    have hx' : (saftChirpEquiv S).symm x ∈
        mraDetailSpace (fun j ↦ (V j).comap (saftChirpEquiv S).toLinearMap) 0 := by
      rw [mem_samraDetailSpace] at hx
      rw [mem_mraDetailSpace_iff]
      refine ⟨by
        simp only [Submodule.mem_comap, LinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.apply_symm_apply]
        exact hx.1, ?_⟩
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro u hu
      have hu' : saftChirpEquiv S u ∈ V 0 := hu
      rw [← (saftChirpEquiv S).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      exact hx.2 _ hu'
    have horth_b0 : ∀ n : ℤ,
        ⟪mallatDetailHilbertBasis hD n, ⟨(saftChirpEquiv S).symm x, hx'⟩⟫_ℂ = 0 := by
      intro n
      rw [Submodule.coe_inner, coe_mallatDetailHilbertBasis hD n]
      have h0 : ⟪saftAtomLp S ψ0 0 n, x⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hx_orth _ (Submodule.subset_span ⟨n, rfl⟩)
      rw [saftAtomLp_def] at h0
      simp only [zpow_zero, div_one, Lp.dilateLinearIsometryEquiv_one, LinearIsometryEquiv.coe_refl,
        id_eq, inner_smul_left] at h0
      have hstar_ne : (starRingEnd ℂ) (Complex.exp
          ((((S.a * (n : ℝ) ^ 2 + 2 * S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) * Complex.I)) ≠ 0 := by
        rw [← Complex.exp_conj]; exact Complex.exp_ne_zero _
      have h1 : ⟪saftChirpEquiv S (Gabor.translateLp (n : ℝ) ψ0), x⟫_ℂ = 0 :=
        (mul_eq_zero.mp h0).resolve_left hstar_ne
      rw [← (saftChirpEquiv S).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply] at h1
      exact h1
    have hrepr0 : (mallatDetailHilbertBasis hD).repr ⟨(saftChirpEquiv S).symm x, hx'⟩ = 0 := by
      ext n; rw [HilbertBasis.repr_apply_apply, horth_b0 n]; rfl
    have hsub0 : (⟨(saftChirpEquiv S).symm x, hx'⟩ :
        mraDetailSpace (fun j ↦ (V j).comap (saftChirpEquiv S).toLinearMap) 0) = 0 :=
      (mallatDetailHilbertBasis hD).repr.injective (by rw [map_zero]; exact hrepr0)
    have hval0 : (saftChirpEquiv S).symm x = 0 := congrArg Subtype.val hsub0
    exact (saftChirpEquiv S).symm.injective (by simpa using hval0)
  have hcs0 : CompleteSpace (samraDetailSpace V 0) := completeSpace_samraDetailSpace hMRA 0
  let b0 := HilbertBasis.mkOfOrthogonalEqBot hortho hbot
  exact ⟨b0, fun n ↦ congrArg Subtype.val
    (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hortho hbot) n)⟩

/-- **Theorem 3.4 (`\label{S3T1}`, lines 774–780)**: for any SAMRA `hMRA : IsSAMRA S V φ`, letting
`ψ := mallatMotherWavelet (isComplexDyadicMRA_of_isSAMRA hMRA)` (so `saftAtomLp S ψ 0 0 =
samraMotherWavelet hMRA` satisfies `\eqref{S3E26}`), the doubly-indexed special affine wavelet
family `{saftAtomLp S ψ k n : (k, n) ∈ ℤ × ℤ}` forms an orthonormal
`HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 volume)` of `L²(ℝ, ℂ)`. -/
theorem samraTheorem3_4_waveletHilbertBasis {S : SAFTParam}
    {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hMRA : IsSAMRA S V φ) :
    ∃ B : HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure ℝ)),
      ∀ p : ℤ × ℤ, B p =
        saftAtomLp S (mallatMotherWavelet (isComplexDyadicMRA_of_isSAMRA hMRA)) p.1 p.2 := by
  obtain ⟨b0, hb0⟩ := samraDetailHilbertBasis hMRA
  exact samraWavelet_hilbertBasis_L2 hMRA b0 hb0

/-! ### 3. Example 3.5: Shannon / Sinc Special Affine Wavelet -/

/-- Classical two-scale scaling coefficients of `sincScalingLp` (`x ↦ Real.sinc (π * x)`):
`c_0 = (√2)⁻¹` and `c_n = √2 / (π n) * sin(n π / 2)` for `n ≠ 0`. -/
theorem mraScalingCoeff_sincScalingLp (n : ℤ) :
    mraScalingCoeff sincScalingLp n =
      if n = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else (((Real.sqrt 2 / (Real.pi * (n : ℝ)) * Real.sin ((n : ℝ) * Real.pi / 2)) : ℝ) : ℂ) := by
  rw [mraScalingCoeff_apply, ← (Lp.bochnerPlancherelEquiv ℝ ℂ).inner_map_map]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hspec0 : (Lp.bochnerPlancherelEquiv ℝ ℂ sincScalingLp : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (Set.Icc (-Real.pi) Real.pi).indicator
        (fun _ ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)) ξ := by
    rw [sincScalingLp_def]
    filter_upwards [coeFn_bochnerPlancherelEquiv_sincSampleLp hpi 0] with ξ hξ
    rw [hξ, sincSampleSpectrum_apply]
    by_cases hmem : ξ ∈ Set.Icc (-Real.pi) Real.pi
    · simp [hmem]
    · simp [hmem]
  have hqmp2 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero two_ne_zero)
  have hspec1 : (Lp.bochnerPlancherelEquiv ℝ ℂ (dyadicAtomLp sincScalingLp 1 n) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        Complex.exp (-(((n : ℝ) * (ξ / 2) : ℝ) : ℂ) * Complex.I) *
        (Set.Icc (-Real.pi) Real.pi).indicator
          (fun _ ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)) (ξ / 2)) := by
    filter_upwards [hqmp2.ae_eq_comp (bochnerPlancherelEquiv_dyadicAtomLp_one sincScalingLp n),
      hqmp2.ae_eq_comp hspec0] with ξ h1 h2
    simp only [Function.comp_apply, smul_eq_mul, Complex.ofReal_inv] at h1 h2
    have h2mul : 2 * (2⁻¹ * ξ) = ξ := by ring
    have hdiv2 : 2⁻¹ * ξ = ξ / 2 := by ring
    rw [h2mul, hdiv2] at h1
    rw [hdiv2] at h2
    rw [h1, h2]
    simp only [Complex.ofReal_inv]
  rw [L2.inner_def]
  have hint_eq :
      (∫ ξ : ℝ, inner ℂ
        ((Lp.bochnerPlancherelEquiv ℝ ℂ (dyadicAtomLp sincScalingLp 1 n) : ℝ → ℂ) ξ)
        ((Lp.bochnerPlancherelEquiv ℝ ℂ sincScalingLp : ℝ → ℂ) ξ)) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((2 * Real.pi : ℝ) : ℂ)⁻¹)) *
        ∫ ξ in Set.Ioc (-Real.pi) Real.pi,
          Complex.exp ((((n : ℝ) / 2 : ℝ) * ξ : ℝ) * Complex.I) := by
    have hae : (fun ξ : ℝ ↦ inner ℂ
        ((Lp.bochnerPlancherelEquiv ℝ ℂ (dyadicAtomLp sincScalingLp 1 n) : ℝ → ℂ) ξ)
        ((Lp.bochnerPlancherelEquiv ℝ ℂ sincScalingLp : ℝ → ℂ) ξ)) =ᵐ[volume]
        fun ξ : ℝ ↦ (Set.Ioc (-Real.pi) Real.pi).indicator (fun t : ℝ ↦
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((2 * Real.pi : ℝ) : ℂ)⁻¹)) *
            Complex.exp ((((n : ℝ) / 2 : ℝ) * t : ℝ) * Complex.I)) ξ := by
      have hnull : ∀ᵐ ξ ∂volume, ξ ≠ -Real.pi :=
        ae_iff.mpr (by simpa only [ne_eq, Decidable.not_not, Set.ofPred_eq_eq_singleton] using
          measure_singleton (-Real.pi))
      filter_upwards [hspec0, hspec1, hnull] with ξ h0 h1 hne
      rw [h0, h1]
      by_cases hIoc : ξ ∈ Set.Ioc (-Real.pi) Real.pi
      · have hIcc : ξ ∈ Set.Icc (-Real.pi) Real.pi := Set.Ioc_subset_Icc_self hIoc
        have hIcc2 : ξ / 2 ∈ Set.Icc (-Real.pi) Real.pi := by
          rw [Set.mem_Icc] at hIcc ⊢; constructor <;> linarith
        rw [Set.indicator_of_mem hIoc, Set.indicator_of_mem hIcc, Set.indicator_of_mem hIcc2,
          RCLike.inner_apply]
        simp only [map_mul, map_inv₀, ← Complex.exp_conj, map_neg, Complex.conj_ofReal,
          Complex.conj_I]
        have hsq_pi : (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) = (((2 * Real.pi : ℝ) : ℂ)⁻¹) := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity : 0 ≤ 2 * Real.pi),
            Complex.ofReal_inv]
        have hexp : Complex.exp (-(((n : ℝ) * (ξ / 2) : ℝ) : ℂ) * -Complex.I) =
            Complex.exp ((((n : ℝ) / 2 : ℝ) * ξ : ℝ) * Complex.I) := by
          congr 1; push_cast; ring
        rw [hexp]
        calc
          (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                Complex.exp ((((n : ℝ) / 2 : ℝ) * ξ : ℝ) * Complex.I) *
                (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ))
            = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                ((((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
                  (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ))) *
                Complex.exp ((((n : ℝ) / 2 : ℝ) * ξ : ℝ) * Complex.I) := by ring
          _ = _ := by rw [hsq_pi]
      · rw [Set.indicator_of_notMem hIoc]
        have hnotIcc : ξ ∉ Set.Icc (-Real.pi) Real.pi := by
          intro hmem; apply hIoc
          refine ⟨lt_of_le_of_ne hmem.1 ?_, hmem.2⟩
          intro heq; exact hne heq.symm
        rw [Set.indicator_of_notMem hnotIcc, inner_zero_right]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, integral_const_mul]
  rw [hint_eq, ← intervalIntegral.integral_of_le (by linarith : -Real.pi ≤ Real.pi)]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [↓reduceIte, Int.cast_zero, zero_div, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, intervalIntegral.integral_const, sub_neg_eq_add, Complex.real_smul,
      mul_one]
    have hlen : (((Real.pi + Real.pi : ℝ) : ℂ)) = (2 * Real.pi : ℂ) := by push_cast; ring
    rw [hlen]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    calc
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((2 * Real.pi : ℝ) : ℂ)⁻¹)) * (2 * (Real.pi : ℂ))
        = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ))) := by
          push_cast; ring
      _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1 := by rw [inv_mul_cancel₀ h2pi]
      _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := mul_one _
  · simp only [hn0, ↓reduceIte]
    let c : ℂ := (((n : ℝ) / 2 : ℝ) : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      exact mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (div_ne_zero (Int.cast_ne_zero.mpr hn0) two_ne_zero))
        Complex.I_ne_zero
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp ((((n : ℝ) / 2 : ℝ) * x : ℝ) * Complex.I)) x := by
      intro x
      have hd1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have hd2 := (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x hd1
      have hd3 := hd2.div_const c
      refine hd3.congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hc_ne]
      congr 1; dsimp only [c]; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)]
    have hsin : Complex.exp (c * (Real.pi : ℂ)) - Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) =
        2 * Complex.I * (Real.sin ((n : ℝ) * Real.pi / 2) : ℂ) := by
      have harg1 : c * (Real.pi : ℂ) = (((n : ℝ) * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp only [c]; push_cast; ring
      have harg2 : c * ((-Real.pi : ℝ) : ℂ) = ((-((n : ℝ) * Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        dsimp only [c]; push_cast; ring
      rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg]
      push_cast; ring
    rw [← sub_div, hsin]
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [sq]; exact_mod_cast Real.mul_self_sqrt zero_le_two
    have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn0
    dsimp only [c]
    push_cast
    field_simp [hsq2_ne, hpi_ne, hn_ne, Complex.I_ne_zero]
    rw [hsq2]

/-- Closed-form special affine low-pass coefficients `h_n` for `sincScalingLp`
(Example 3.5, lines 787–794). -/
theorem saftLowPassCoeff_sincScalingLp (S : SAFTParam) (n : ℤ) :
    saftLowPassCoeff S sincScalingLp n =
      if n = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else (((Real.sqrt 2 / (Real.pi * (n : ℝ)) * Real.sin ((n : ℝ) * Real.pi / 2)) : ℝ) : ℂ) *
        Complex.exp (-(((S.a * (n : ℝ) ^ 2 / 4 + S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
          Complex.I) := by
  rw [saftLowPassCoeff_eq_mul_mraScalingCoeff, mraScalingCoeff_sincScalingLp]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · simp only [hn0, ↓reduceIte]; ring

/-- Closed-form special affine wavelet coefficients `d_n` for `sincScalingLp`
(Example 3.5, lines 797–803). -/
theorem saftWaveletCoeff_sincScalingLp (S : SAFTParam) (n : ℤ) :
    saftWaveletCoeff S (saftLowPassCoeff S sincScalingLp) n =
      if n = 1 then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(((S.a / 4 + S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
      else
        (((Real.sqrt 2 / (Real.pi * ((n : ℝ) - 1)) * Real.cos ((n : ℝ) * Real.pi / 2)) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ (-n)) *
          Complex.exp (-(((S.a * (n : ℝ) ^ 2 / 4 + S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
            Complex.I) := by
  rw [saftWaveletCoeff_apply, saftLowPassCoeff_sincScalingLp]
  by_cases hn1 : n = 1
  · subst hn1
    simp only [↓reduceIte, sub_self, Int.cast_zero, zero_pow two_ne_zero, zero_add,
      Complex.star_def, Complex.conj_ofReal, Int.cast_one, one_pow, mul_one, zpow_zero, one_mul]
  · have h1n : 1 - n ≠ 0 := by omega
    simp only [hn1, h1n, ↓reduceIte, RCLike.star_def, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, map_neg, Complex.conj_I]
    have hsin_cos : Real.sin (((1 - n : ℤ) : ℝ) * Real.pi / 2) =
        Real.cos ((n : ℝ) * Real.pi / 2) := by
      have harg : ((1 - n : ℤ) : ℝ) * Real.pi / 2 = Real.pi / 2 - (n : ℝ) * Real.pi / 2 := by
        push_cast; ring
      rw [harg, Real.sin_pi_div_two_sub]
    have hsign : ((-1 : ℂ) ^ (1 - n)) = -((-1 : ℂ) ^ (-n)) := by
      rw [show (1 - n : ℤ) = 1 + (-n) by omega, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        zpow_one]; ring
    have hnum_real :
        Real.sqrt 2 / (Real.pi * ((1 - n : ℤ) : ℝ)) * Real.sin (((1 - n : ℤ) : ℝ) * Real.pi / 2) =
          -(Real.sqrt 2 / (Real.pi * ((n : ℝ) - 1)) * Real.cos ((n : ℝ) * Real.pi / 2)) := by
      rw [hsin_cos]
      have hn_sub_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn1)
      have h1_sub_ne : (1 : ℝ) - (n : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (by exact_mod_cast hn1))
      push_cast
      field_simp [Real.pi_ne_zero, hn_sub_ne, h1_sub_ne]
      ring
    have hnum : (((Real.sqrt 2 / (Real.pi * ((1 - n : ℤ) : ℝ)) *
        Real.sin (((1 - n : ℤ) : ℝ) * Real.pi / 2)) : ℝ) : ℂ) =
        -(((Real.sqrt 2 / (Real.pi * ((n : ℝ) - 1)) *
          Real.cos ((n : ℝ) * Real.pi / 2)) : ℝ) : ℂ) := by
      rw [hnum_real, Complex.ofReal_neg]
    rw [hnum, hsign]
    have hreord :
        -((-1 : ℂ) ^ (-n)) *
            (-(((Real.sqrt 2 / (Real.pi * ((n : ℝ) - 1)) *
                Real.cos ((n : ℝ) * Real.pi / 2)) : ℝ) : ℂ) *
              Complex.exp (-(((S.a * ((1 - n : ℤ) : ℝ) ^ 2 / 4 + S.p * ((1 - n : ℤ) : ℝ)) /
                (2 * S.b) : ℝ) : ℂ) * -Complex.I)) *
            Complex.exp
              (-(((S.a * (((1 - n : ℤ) : ℝ) ^ 2 + (n : ℝ) ^ 2) / 4 + S.p) / (2 * S.b) : ℝ) : ℂ) *
                Complex.I) =
          (((Real.sqrt 2 / (Real.pi * ((n : ℝ) - 1)) *
              Real.cos ((n : ℝ) * Real.pi / 2)) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ (-n)) *
            (Complex.exp (-(((S.a * ((1 - n : ℤ) : ℝ) ^ 2 / 4 + S.p * ((1 - n : ℤ) : ℝ)) /
                (2 * S.b) : ℝ) : ℂ) * -Complex.I) *
              Complex.exp
                (-(((S.a * (((1 - n : ℤ) : ℝ) ^ 2 + (n : ℝ) ^ 2) / 4 + S.p) / (2 * S.b) : ℝ) : ℂ) *
                  Complex.I)) := by ring
    rw [hreord]; congr 1
    rw [← Complex.exp_add]; congr 1
    have hb : (S.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.b_ne_zero
    push_cast; field_simp [hb]; ring

/-- The Shannon–SAFT mother wavelet `\psi_{S, 0, 0}`
(Example 3.5, `\eqref{V10}`). -/
def shannonSAFTMotherWavelet (S : SAFTParam) (hb : 0 < S.b) : Lp ℂ 2 (volume : Measure ℝ) :=
  samraMotherWavelet (isSAMRA_saftDyadicSpace S hb)

/-- Unconditional `L²(ℝ, ℂ)` series expansion of `shannonSAFTMotherWavelet S hb` (`\eqref{V10}`). -/
theorem hasSum_shannonSAFTMotherWavelet (S : SAFTParam) (hb : 0 < S.b) :
    HasSum (fun n : ℤ ↦
        saftWaveletCoeff S (saftLowPassCoeff S sincScalingLp) n • saftAtomLp S sincScalingLp 1 n)
      (shannonSAFTMotherWavelet S hb) :=
  hasSum_samraMotherWavelet (isSAMRA_saftDyadicSpace S hb)

/-- The Shannon–SAFT wavelet family `{saftAtomLp S ψ k n}` (where `ψ` is the underlying Mallat
mother wavelet of the sinc SAMRA, so `saftAtomLp S ψ 0 0 = shannonSAFTMotherWavelet S hb`) forms an
orthonormal `HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 volume)` of `L²(ℝ, ℂ)`. -/
theorem shannonSAFTWavelet_hilbertBasis (S : SAFTParam) (hb : 0 < S.b) :
    ∃ B : HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure ℝ)),
      ∀ p : ℤ × ℤ, B p =
        saftAtomLp S
          (mallatMotherWavelet (isComplexDyadicMRA_of_isSAMRA (isSAMRA_saftDyadicSpace S hb)))
          p.1 p.2 :=
  samraTheorem3_4_waveletHilbertBasis (isSAMRA_saftDyadicSpace S hb)

/-! ### 4. Example 3.6: Haar Special Affine Wavelet and Haar SAMRA -/

/-- Level-`k` Haar SAMRA subspace in `L²(ℝ, ℂ)` obtained by conjugating `haarMRASpace k` by
`saftChirpEquiv S` (Example 3.6, lines 838–840). -/
def haarSAMRASpace (S : SAFTParam) (k : ℤ) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (haarMRASpace k).map (saftChirpEquiv S).toLinearMap

/-- Definitional unfolding of `haarSAMRASpace`. -/
theorem haarSAMRASpace_def (S : SAFTParam) (k : ℤ) :
    haarSAMRASpace S k = (haarMRASpace k).map (saftChirpEquiv S).toLinearMap := by
  unfold haarSAMRASpace; rfl

private lemma haarSAMRASpace_coe_eq_preimage (S : SAFTParam) (k : ℤ) :
    (haarSAMRASpace S k : Set (Lp ℂ 2 (volume : Measure ℝ))) =
      (saftChirpEquiv S).symm ⁻¹' (haarMRASpace k : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  ext x
  simp only [SetLike.mem_coe, haarSAMRASpace_def, Submodule.mem_map, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, Set.mem_preimage]
  exact ⟨by rintro ⟨a, ha, rfl⟩; simpa using ha,
    fun hx ↦ ⟨(saftChirpEquiv S).symm x, hx, (saftChirpEquiv S).apply_symm_apply x⟩⟩

/-- Verification that `(haarSAMRASpace S, haarScalingLp)` is a Special Affine Multiresolution
Analysis `IsSAMRA` in `L²(ℝ, ℂ)` for every `S : SAFTParam` (Example 3.6, line 840). -/
theorem isSAMRA_haarSAMRASpace (S : SAFTParam) :
    IsSAMRA S (haarSAMRASpace S) haarScalingLp := by
  have hH := haarMRA_isComplexDyadicMRA
  rw [isComplexDyadicMRA_def] at hH
  obtain ⟨hclosed, hmono, hdil, hinter, hunion, ⟨b0, hb0⟩⟩ := hH
  rw [isSAMRA_def]
  refine ⟨fun k ↦ ?_, fun k u hu ↦ ?_, fun k f ↦ ?_, ?_, ?_, ?_⟩
  · rw [haarSAMRASpace_coe_eq_preimage]
    exact (hclosed k).preimage (saftChirpEquiv S).symm.continuous
  · obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
    exact Submodule.mem_map.mpr ⟨v, hmono k hv, rfl⟩
  · have hmap_iff : ∀ (j : ℤ) (g : Lp ℂ 2 (volume : Measure ℝ)),
        g ∈ haarSAMRASpace S j ↔ (saftChirpEquiv S).symm g ∈ haarMRASpace j := by
      intro j g
      change g ∈ (haarSAMRASpace S j : Set _) ↔ (saftChirpEquiv S).symm g ∈ (haarMRASpace j : Set _)
      rw [haarSAMRASpace_coe_eq_preimage]; rfl
    have hmul : saftDilate2Unscaled S f =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • saftDilate2LIE S f := by
      apply Lp.ext
      filter_upwards [coeFn_saftDilate2Unscaled S f,
        Lp.coeFn_smul (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) (saftDilate2LIE S f),
        coeFn_saftDilate2LIE S f] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', Complex.ofReal_one, one_mul]
    have hsmul_iff : saftDilate2Unscaled S f ∈ haarSAMRASpace S (k + 1) ↔
        saftDilate2LIE S f ∈ haarSAMRASpace S (k + 1) := by
      rw [hmul]
      have hc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr two_pos).ne')
      exact ⟨fun hm ↦ by
        have hm' := Submodule.smul_mem (haarSAMRASpace S (k + 1)) (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)⁻¹ hm
        rwa [inv_smul_smul₀ hc] at hm', fun hm ↦ Submodule.smul_mem _ _ hm⟩
    rw [hsmul_iff, hmap_iff k f, hmap_iff (k + 1) (saftDilate2LIE S f)]
    have hconj : (saftChirpEquiv S).symm (saftDilate2LIE S f) =
        Lp.dilateLinearIsometryEquiv ℝ ℂ 2 two_ne_zero ((saftChirpEquiv S).symm f) := by
      apply (saftChirpEquiv S).injective
      rw [(saftChirpEquiv S).apply_symm_apply, ← saftDilate2LIE_saftChirpEquiv,
        (saftChirpEquiv S).apply_symm_apply]
    rw [hconj]; exact hdil k ((saftChirpEquiv S).symm f)
  · ext f
    simp only [Set.mem_iInter, SetLike.mem_coe, haarSAMRASpace_def, Submodule.mem_map,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, Set.mem_singleton_iff]
    constructor
    · intro hf
      have h0 : (saftChirpEquiv S).symm f ∈ ⋂ k : ℤ, (haarMRASpace k : Set _) := by
        refine mem_iInter.mpr fun k ↦ ?_
        obtain ⟨v, hv, rfl⟩ := hf k
        simpa using hv
      rw [hinter, Set.mem_singleton_iff] at h0
      exact (saftChirpEquiv S).symm.injective (by simpa using h0)
    · rintro rfl k; exact ⟨0, (haarMRASpace k).zero_mem, map_zero _⟩
  · rw [eq_univ_iff_forall]; intro f
    have hf : (saftChirpEquiv S).symm f ∈ closure (⋃ k : ℤ, (haarMRASpace k : Set _)) := by
      rw [hunion]; trivial
    have himg : (saftChirpEquiv S) '' (⋃ k : ℤ, (haarMRASpace k : Set _)) ⊆
        (⋃ k : ℤ, (haarSAMRASpace S k : Set _)) := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp hv
      exact mem_iUnion.mpr ⟨k, Submodule.mem_map.mpr ⟨v, hk, rfl⟩⟩
    have hmem := closure_mono himg
      (image_closure_subset_closure_image (saftChirpEquiv S).continuous ⟨_, hf, rfl⟩)
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hmem
  · have hclosed0 : IsClosed (haarSAMRASpace S 0 : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
      rw [haarSAMRASpace_coe_eq_preimage]
      exact (hclosed 0).preimage (saftChirpEquiv S).symm.continuous
    have hcs0 : CompleteSpace (haarSAMRASpace S 0) := hclosed0.completeSpace_coe
    let e0 : haarMRASpace 0 ≃ₗᵢ[ℂ] haarSAMRASpace S 0 :=
      { toFun := fun v ↦ ⟨saftChirpEquiv S v, Submodule.mem_map.mpr ⟨v.1, v.2, rfl⟩⟩
        invFun := fun u ↦ ⟨(saftChirpEquiv S).symm u, by
          obtain ⟨v, hv, heq⟩ := Submodule.mem_map.mp u.2
          rw [← heq]; simpa using hv⟩
        left_inv := fun v ↦ Subtype.ext ((saftChirpEquiv S).symm_apply_apply v.1)
        right_inv := fun u ↦ Subtype.ext ((saftChirpEquiv S).apply_symm_apply u.1)
        map_add' := fun u v ↦ Subtype.ext (map_add (saftChirpEquiv S) u.1 v.1)
        map_smul' := fun c u ↦ Subtype.ext (map_smul (saftChirpEquiv S) c u.1)
        norm_map' := fun v ↦ (saftChirpEquiv S).norm_map v.1 }
    let bS0 : HilbertBasis ℤ ℂ (haarSAMRASpace S 0) := HilbertBasis.ofRepr (e0.symm.trans b0.repr)
    let w : ℤ → ℂ := fun n ↦
      Complex.exp ((((S.a * (n : ℝ) ^ 2 + 2 * S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
    have horthS : Orthonormal ℂ (fun n : ℤ ↦ w n • bS0 n) := by
      rw [orthonormal_iff_ite]; intro m n
      rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp bS0.orthonormal m n]
      split_ifs with hmn
      · subst hmn; rw [mul_one, mul_comm, Complex.mul_conj',
          Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
      · simp
    have hbotS : (Submodule.span ℂ (Set.range (fun n : ℤ ↦ w n • bS0 n)))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x hx
      have horth_b : ∀ n : ℤ, ⟪bS0 n, x⟫_ℂ = 0 := fun n ↦ by
        have h0 : ⟪w n • bS0 n, x⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal _ x).mp hx _ (Submodule.subset_span ⟨n, rfl⟩)
        rw [inner_smul_left, mul_eq_zero] at h0
        have hw_ne : (starRingEnd ℂ) (w n) ≠ 0 := by
          rw [← Complex.exp_conj]; exact Complex.exp_ne_zero _
        exact h0.resolve_left hw_ne
      have hrepr0 : bS0.repr x = 0 := by
        ext n; rw [HilbertBasis.repr_apply_apply, horth_b n]; rfl
      exact bS0.repr.injective (by rw [map_zero]; exact hrepr0)
    let bFinal := HilbertBasis.mkOfOrthogonalEqBot horthS hbotS
    refine ⟨bFinal, fun n ↦ ?_⟩
    have hcoe : (bFinal n : haarSAMRASpace S 0) = w n • bS0 n :=
      congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot horthS hbotS) n
    have hbS0_eq : bS0 n = e0 (b0 n) := by
      classical
      rw [← bS0.repr_symm_single n]
      change (e0.symm.trans b0.repr).symm (lp.single 2 n (1 : ℂ)) = e0 (b0 n)
      simp [b0.repr_symm_single n]
    rw [congrArg Subtype.val hcoe, SetLike.val_smul, hbS0_eq]
    change w n • saftChirpEquiv S (b0 n : Lp ℂ 2 (volume : Measure ℝ)) =
      saftAtomLp S haarScalingLp 0 n
    rw [hb0 n, saftAtomLp_def]
    simp only [zpow_zero, div_one, Lp.dilateLinearIsometryEquiv_one, LinearIsometryEquiv.coe_refl,
      id_eq, w]

/-- Closed-form special affine low-pass coefficients `h_n` for `haarScalingLp`
(Example 3.6, lines 844–850). -/
theorem saftLowPassCoeff_haarScalingLp (S : SAFTParam) (n : ℤ) :
    saftLowPassCoeff S haarScalingLp n =
      if n = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else if n = 1 then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(((S.a / 4 + S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
      else 0 := by
  rw [saftLowPassCoeff_eq_mul_mraScalingCoeff, mraScalingCoeff_haarScalingLp]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hn1 : n = 1
    · subst hn1; simp [hn0, mul_comm]
    · simp [hn0, hn1]

/-- Closed-form special affine wavelet coefficients `d_n` for `haarScalingLp`
(Example 3.6, lines 853–859, with repaired `d_0 = -(√2)⁻¹`). -/
theorem saftWaveletCoeff_haarScalingLp (S : SAFTParam) (n : ℤ) :
    saftWaveletCoeff S (saftLowPassCoeff S haarScalingLp) n =
      if n = 0 then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else if n = 1 then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(((S.a / 4 + S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
      else 0 := by
  rw [saftWaveletCoeff_eq_mul_mraWaveletCoeff, mraWaveletCoeff_haarScalingLp]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hn1 : n = 1
    · subst hn1; simp [hn0, mul_comm]
    · simp [hn0, hn1]

/-- **Erratum counterexample for Eq. `\eqref{S3E25}` (line 769) and Example `\label{S3EX6}`
(line 855)**: using `\overline{h_k}` instead of `\overline{h_{1 - k}}` in `\eqref{S3E25}` on
`S = SAFTParam.exampleOne` and `h = saftLowPassCoeff S haarScalingLp` violates the canonical
high-pass identity `\eqref{V8}` at `ζ = 0` and gives `d_0 = +(√2)⁻¹` rather than `-(√2)⁻¹`. -/
theorem not_saftHighPass_with_h_k_typo :
    let S : SAFTParam := SAFTParam.exampleOne
    let h : ℤ → ℂ := saftLowPassCoeff S haarScalingLp
    let dTypo : ℤ → ℂ := fun k ↦
      ((-1 : ℂ) ^ (1 - k)) * star (h k) *
        Complex.exp
          (-(((S.a * (((1 - k : ℤ) : ℝ) ^ 2 + (k : ℝ) ^ 2) / 4 + S.p) / (2 * S.b) : ℝ) : ℂ) *
            Complex.I)
    dTypo 0 ≠ saftWaveletCoeff S h 0 ∧
      saftFilterSymbol S dTypo 0 ≠
        Complex.exp (-(0 : ℝ) * Complex.I) * star (saftFilterSymbol S h (0 + Real.pi)) := by
  intro S h dTypo
  have harg98 : (S.a / 4 + S.p) / (2 * S.b) = 9 / 8 := by
    dsimp only [S]
    rw [SAFTParam.exampleOne_a, SAFTParam.exampleOne_b, SAFTParam.exampleOne_p]
    norm_num
  have hd0_typo : dTypo 0 = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-((9 / 8 : ℝ) : ℂ) * Complex.I) := by
    have h0 : h 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      dsimp only [h]; rw [saftLowPassCoeff_haarScalingLp]; simp
    dsimp only [dTypo]
    rw [h0]
    norm_num [Complex.conj_ofReal, harg98]
  have hd0_true : saftWaveletCoeff S h 0 = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    dsimp only [h]; rw [saftWaveletCoeff_haarScalingLp]; simp
  have hexp_ne1 : Complex.exp (-((9 / 8 : ℝ) : ℂ) * Complex.I) ≠ 1 := by
    intro h1
    rw [← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨m, hm⟩ := h1
    have him : (-(9 / 8 : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
      have him_eq := congr_arg Complex.im hm
      simp at him_eq
      linarith
    have hpi : Real.pi > 3 := Real.pi_gt_three
    rcases le_or_gt m (-1) with hm_le | hm_gt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast hm_le
      nlinarith
    · have : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 0 ≤ m by omega)
      nlinarith [Real.pi_pos]
  have hsqrt_ne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr two_pos).ne')
  refine ⟨?_, ?_⟩
  · rw [hd0_typo, hd0_true]
    intro heq
    have hmul : -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-((9 / 8 : ℝ) : ℂ) * Complex.I) =
        -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1 := by simpa using heq
    exact hexp_ne1 (mul_left_cancel₀ (neg_ne_zero.mpr hsqrt_ne) hmul)
  · have hsum_h : Summable (fun n : ℤ ↦ ‖h n‖) := by
      refine summable_of_ne_finset_zero (s := ({0, 1} : Finset ℤ)) fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      dsimp only [h]; rw [saftLowPassCoeff_haarScalingLp]; simp [hn.1, hn.2]
    rw [← saftFilterSymbol_saftWaveletCoeff S hsum_h 0]
    have hsupp_t : ∀ n : ℤ, n ∉ ({0, 1} : Finset ℤ) → dTypo n = 0 := fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      dsimp only [dTypo, h]; rw [saftLowPassCoeff_haarScalingLp]; simp [hn.1, hn.2]
    have hsupp_w : ∀ n : ℤ, n ∉ ({0, 1} : Finset ℤ) → saftWaveletCoeff S h n = 0 := fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      dsimp only [h]; rw [saftWaveletCoeff_haarScalingLp]; simp [hn.1, hn.2]
    simp only [saftFilterSymbol_apply]
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ))
        (fun n hn ↦ by rw [hsupp_t n hn, zero_mul, zero_mul]),
      tsum_eq_sum (s := ({0, 1} : Finset ℤ))
        (fun n hn ↦ by rw [hsupp_w n hn, zero_mul, zero_mul]),
      Finset.sum_pair (by decide : (0 : ℤ) ≠ 1),
      Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    have hd1_typo : dTypo 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      have h1 : h 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-((9 / 8 : ℝ) : ℂ) * Complex.I) := by
        dsimp only [h]; rw [saftLowPassCoeff_haarScalingLp]; simp [harg98]
      dsimp only [dTypo]
      rw [h1]
      simp only [sub_self, zpow_zero, one_mul, Int.cast_zero, Int.cast_one, zero_pow two_ne_zero,
        one_pow, zero_add, mul_one, harg98, RCLike.star_def, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj, map_neg, Complex.conj_I]
      rw [mul_assoc, ← Complex.exp_add]
      have hzero : -((9 / 8 : ℝ) : ℂ) * -Complex.I + -((9 / 8 : ℝ) : ℂ) * Complex.I = 0 := by
        ring
      rw [hzero, Complex.exp_zero, mul_one]
    have hd1_true : saftWaveletCoeff S h 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        Complex.exp (-((9 / 8 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [h]; rw [saftWaveletCoeff_haarScalingLp]; simp [harg98]
    have h0_exp :
        Complex.exp (-(((0 : ℤ) : ℝ) * 0 : ℝ) * Complex.I) *
          Complex.exp ((((S.a * ((0 : ℤ) : ℝ) ^ 2 / 4 + S.p * ((0 : ℤ) : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
            Complex.I) = 1 := by
      simp [Complex.exp_zero]
    have h1_exp :
        Complex.exp (-(((1 : ℤ) : ℝ) * 0 : ℝ) * Complex.I) *
          Complex.exp ((((S.a * ((1 : ℤ) : ℝ) ^ 2 / 4 + S.p * ((1 : ℤ) : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
            Complex.I) = Complex.exp (((9 / 8 : ℝ) : ℂ) * Complex.I) := by
      simp only [Int.cast_one, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        one_mul, one_pow, mul_one, harg98]
    rw [mul_assoc (dTypo 0), h0_exp, mul_one, mul_assoc (dTypo 1), h1_exp,
      mul_assoc (saftWaveletCoeff S h 0), h0_exp, mul_one,
      mul_assoc (saftWaveletCoeff S h 1), h1_exp,
      hd0_typo, hd1_typo, hd0_true, hd1_true]
    intro heq
    have hsq2_ne' : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ≠ 0 := by
      rw [← Complex.ofReal_inv]; exact hsqrt_ne
    have hcancel := mul_left_cancel₀ hsq2_ne' heq
    have hrhs : -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-((9 / 8 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((9 / 8 : ℝ) : ℂ) * Complex.I) = 0 := by
      rw [mul_assoc, ← Complex.exp_add]
      have hz : -((9 / 8 : ℝ) : ℂ) * Complex.I + ((9 / 8 : ℝ) : ℂ) * Complex.I = 0 := by ring
      rw [hz, Complex.exp_zero, mul_one, neg_add_cancel]
    rw [hrhs] at hcancel
    have hlhs : -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-((9 / 8 : ℝ) : ℂ) * Complex.I) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (((9 / 8 : ℝ) : ℂ) * Complex.I) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (((9 / 8 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (-((9 / 8 : ℝ) : ℂ) * Complex.I)) := by ring
    rw [hlhs] at hcancel
    have hdiff0 : Complex.exp (((9 / 8 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((9 / 8 : ℝ) : ℂ) * Complex.I) = 0 :=
      (mul_eq_zero.mp hcancel).resolve_left hsqrt_ne
    have hexp_eq : Complex.exp (((9 / 8 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((9 / 8 : ℝ) : ℂ) * Complex.I) := sub_eq_zero.mp hdiff0
    have hexp94 : Complex.exp (((9 / 4 : ℝ) : ℂ) * Complex.I) = 1 := by
      have hprod := congrArg (· * Complex.exp (((9 / 8 : ℝ) : ℂ) * Complex.I)) hexp_eq
      rw [← Complex.exp_add, ← Complex.exp_add] at hprod
      have ha1 : ((9 / 8 : ℝ) : ℂ) * Complex.I + ((9 / 8 : ℝ) : ℂ) * Complex.I =
          ((9 / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have ha2 : -((9 / 8 : ℝ) : ℂ) * Complex.I + ((9 / 8 : ℝ) : ℂ) * Complex.I = 0 := by ring
      rwa [ha1, ha2, Complex.exp_zero] at hprod
    rw [← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int] at hexp94
    obtain ⟨m, hm⟩ := hexp94
    have him : (9 / 4 : ℝ) = (m : ℝ) * (2 * Real.pi) := by
      have him_eq := congr_arg Complex.im hm
      simp at him_eq
      linarith
    have hpi : Real.pi > 3 := Real.pi_gt_three
    rcases le_or_gt m 0 with hm_le | hm_gt
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm_le
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      nlinarith

/-- The Haar–SAFT mother wavelet `\psi_{S, 0, 0}` (Example 3.6, `\eqref{V11}`). -/
def haarSAFTMotherWavelet (S : SAFTParam) : Lp ℂ 2 (volume : Measure ℝ) :=
  samraMotherWavelet (isSAMRA_haarSAMRASpace S)

/-- Almost-everywhere identification of `haarSAFTMotherWavelet S` with `saftHaarMotherWavelet S`
(`\eqref{V11}`, lines 861–868, with repaired `A x² + 2 p x` phase). -/
theorem coeFn_haarSAFTMotherWavelet (S : SAFTParam) :
    (haarSAFTMotherWavelet S : ℝ → ℂ) =ᵐ[volume] saftHaarMotherWavelet S := by
  have hMRA : IsComplexDyadicMRA
      (fun k ↦ (haarSAMRASpace S k).comap (saftChirpEquiv S).toLinearMap) haarScalingLp :=
    isComplexDyadicMRA_of_isSAMRA (isSAMRA_haarSAMRASpace S)
  have hpsi_eq : mallatMotherWavelet hMRA = mallatMotherWavelet haarMRA_isComplexDyadicMRA :=
    (hasSum_mallatMotherWavelet hMRA).unique (hasSum_mallatMotherWavelet haarMRA_isComplexDyadicMRA)
  rw [haarSAFTMotherWavelet, samraMotherWavelet, hpsi_eq]
  filter_upwards [coeFn_saftChirpEquiv S (mallatMotherWavelet haarMRA_isComplexDyadicMRA),
    coeFn_mallatMotherWavelet_haarMRA] with x hch hhaar
  rw [hch, hhaar, saftHaarMotherWavelet_def]
  have harg : (S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) =
      (S.a * x ^ 2 + 2 * S.p * x) / (2 * S.b) := by ring
  rw [harg]
  by_cases hx0 : x ∈ Set.Ico (0 : ℝ) (1 / 2)
  · simp only [hx0, Set.mem_Ico.mp hx0, and_self, ↓reduceIte, mul_neg, mul_one]
  · simp only [hx0, Set.mem_Ico, ↓reduceIte]
    have hnot0 : ¬ (0 ≤ x ∧ x < 1 / 2) := hx0
    simp only [hnot0, ↓reduceIte]
    by_cases hx1 : 1 / 2 ≤ x ∧ x < 1
    · simp only [hx1, and_self, ↓reduceIte, mul_one]
    · simp only [hx1, ↓reduceIte, mul_zero]

/-- The Haar–SAFT wavelet family `{saftAtomLp S (mallatMotherWavelet haarMRA_isComplexDyadicMRA)
k n}` (where `saftAtomLp S _ 0 0 = haarSAFTMotherWavelet S`) forms an orthonormal
`HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 volume)` of `L²(ℝ, ℂ)` (Example 3.6). -/
theorem haarSAFTWavelet_hilbertBasis (S : SAFTParam) :
    ∃ B : HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure ℝ)),
      ∀ p : ℤ × ℤ, B p =
        saftAtomLp S (mallatMotherWavelet haarMRA_isComplexDyadicMRA) p.1 p.2 := by
  obtain ⟨B, hB⟩ := samraTheorem3_4_waveletHilbertBasis (isSAMRA_haarSAMRASpace S)
  have hMRA : IsComplexDyadicMRA
      (fun k ↦ (haarSAMRASpace S k).comap (saftChirpEquiv S).toLinearMap) haarScalingLp :=
    isComplexDyadicMRA_of_isSAMRA (isSAMRA_haarSAMRASpace S)
  have hpsi_eq : mallatMotherWavelet hMRA = mallatMotherWavelet haarMRA_isComplexDyadicMRA :=
    (hasSum_mallatMotherWavelet hMRA).unique (hasSum_mallatMotherWavelet haarMRA_isComplexDyadicMRA)
  exact ⟨B, fun p ↦ by rw [hB p, hpsi_eq]⟩

end Papers.arxiv_2510_09612
