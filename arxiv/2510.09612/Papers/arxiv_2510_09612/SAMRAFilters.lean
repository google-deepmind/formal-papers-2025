module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vikash K. Sahu, Waseem Z. Lone, and Amit K. Verma, "Special-Affine Wavelets: Multi-Resolution
Analysis and Function Approximation in L^2(R)", arXiv:2510.09612,
https://arxiv.org/abs/2510.09612. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.WaveletMRA.MallatWavelet
public import Papers.arxiv_2510_09612.SAFTSampling

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# SAMRA Orthonormality Criterion, Refinement Equation, Detail Spaces, and QMF Filters

This module formalizes Section 3's SAMRA orthonormality criterion, special affine refinement
equation, low-pass and wavelet filter symbols `S_0, S_1`, QMF polyphase matrix unitarity,
detail subspaces `\mathscr{W}_S^k`, orthogonal decomposition
`L²(ℝ) = ⨁_k \mathscr{W}_S^k`, and anti-periodic function `\rho` from Sahu, Lone, and Verma
(`arXiv:2510.09612`, `Vikash_Affine.tex`, lines 483–738), together with counterexamples for
discrepancies in the compiled source.

## Main declarations

* `Papers.arxiv_2510_09612.coeFn_saftLIE_saftAtomLp_zero`,
  `Papers.arxiv_2510_09612.inner_saftAtomLp_zero`,
  `Papers.arxiv_2510_09612.orthonormal_saftAtomLp_zero_iff`,
  `Papers.arxiv_2510_09612.orthonormal_saftAtomLp_zero_iff_unnormalized`,
  `Papers.arxiv_2510_09612.orthonormal_saftAtomLp_zero_iff_fourierTransform`,
  `Papers.arxiv_2510_09612.not_spectralPeriodizationNormSq_eq_one_haar`:
  exact SAFT action and inner-product law on level-0 atoms, Lemma 3.3 orthonormality
  characterization in unitary angular, unnormalized angular, and ordinary-frequency forms, and
  Haar counterexample to the `= 1` unitary angular normalization.
* `Papers.arxiv_2510_09612.saftLowPassCoeff`,
  `Papers.arxiv_2510_09612.saftLowPassCoeff_eq_integral`,
  `Papers.arxiv_2510_09612.hasSum_saftRefinement`,
  `Papers.arxiv_2510_09612.not_saftRefinement_with_two_p_n_typo`,
  `Papers.arxiv_2510_09612.saftFilterSymbol`,
  `Papers.arxiv_2510_09612.saftFilterSymbol_periodic`,
  `Papers.arxiv_2510_09612.bochnerPlancherelEquiv_refinement_of_summable`,
  `Papers.arxiv_2510_09612.saftLowPass_qmf`:
  special affine low-pass filter coefficients (repaired `p n` phase), integral formula,
  `2 p n` typo counterexample, special affine refinement equation, `2π`-periodic filter symbol
  `S_0`, frequency-domain refinement equation, and low-pass QMF identity.
* `Papers.arxiv_2510_09612.samraDetailSpace`,
  `Papers.arxiv_2510_09612.isClosed_samraDetailSpace`,
  `Papers.arxiv_2510_09612.completeSpace_samraDetailSpace`,
  `Papers.arxiv_2510_09612.isComplexDyadicMRA_of_isSAMRA`,
  `Papers.arxiv_2510_09612.mem_samraDetailSpace_iff_saftDilate2LIE`,
  `Papers.arxiv_2510_09612.mem_samraDetailSpace_iff_saftDilate2Unscaled`,
  `Papers.arxiv_2510_09612.samraDetailSpace_pairwise_orthogonal`,
  `Papers.arxiv_2510_09612.iSup_samraDetailSpace_dense`,
  `Papers.arxiv_2510_09612.samraDetailSpace_hilbertBasis_level`,
  `Papers.arxiv_2510_09612.samraWavelet_hilbertBasis_L2`:
  detail subspaces `\mathscr{W}_S^k`, chirp reduction from `IsSAMRA` to
  `IsComplexDyadicMRA`, scaling invariance, mutual orthogonality, density of
  `⨁_k \mathscr{W}_S^k` in `L²(ℝ, ℂ)`, and full `L²` wavelet Hilbert basis construction.
* `Papers.arxiv_2510_09612.saft_cross_orthogonality_qmf_iff`,
  `Papers.arxiv_2510_09612.saftPolyphaseMatrix_unitary_iff`,
  `Papers.arxiv_2510_09612.antiperiodic_even_fourierCoeffOn_eq_zero`:
  wavelet cross-orthogonality QMF criterion (with repaired conjugation), `2 × 2` polyphase
  matrix unitarity, and anti-periodic `ρ` even-mode vanishing.

## Source correspondence

Corresponds to `Vikash_Affine.tex`, Section 3 (lines 483–738):
* `\label{S3L3}`, `\eqref{S3E4}` (lines 485–577): `coeFn_saftLIE_saftAtomLp_zero`,
  `inner_saftAtomLp_zero`, `orthonormal_saftAtomLp_zero_iff`,
  `orthonormal_saftAtomLp_zero_iff_unnormalized`,
  `orthonormal_saftAtomLp_zero_iff_fourierTransform`, `not_spectralPeriodizationNormSq_eq_one_haar`.
* `\eqref{S3E6}`, `\eqref{V1}`, `\eqref{V2}`, `\eqref{S3E8}`–`\eqref{S3E10}` (lines 579–615):
  `saftLowPassCoeff`, `saftLowPassCoeff_eq_integral`, `hasSum_saftRefinement`,
  `not_saftRefinement_with_two_p_n_typo`, `saftFilterSymbol`, `saftFilterSymbol_periodic`,
  `bochnerPlancherelEquiv_refinement_of_summable`, `saftLowPass_qmf`.
* `\eqref{V3}`, `\eqref{S3E11}` (lines 618–630): `samraDetailSpace`,
  `isComplexDyadicMRA_of_isSAMRA`, `mem_samraDetailSpace_iff_saftDilate2Unscaled`,
  `samraDetailSpace_pairwise_orthogonal`, `iSup_samraDetailSpace_dense`,
  `samraDetailSpace_hilbertBasis_level`, `samraWavelet_hilbertBasis_L2`.
* `\eqref{S3E13}`–`\eqref{S3E15}`, `\eqref{V4}`, `\eqref{S3E19}`–`\eqref{S3E20}`, polyphase
  matrix, `\eqref{V5}`–`\eqref{V7}`, `\eqref{V6}` (lines 631–738):
  `saft_cross_orthogonality_qmf_iff`, `saftPolyphaseMatrix_unitary_iff`,
  `antiperiodic_even_fourierCoeffOn_eq_zero`.

## Formalization Notes

* Lemma `\label{S3L3}`, Eq. `\eqref{S3E4}` (line 488): under the unitary angular-frequency Fourier
  transform `\mathcal{F}[f](\xi) = (2\pi)^{-1/2} \int e^{-i x \xi} f(x)\,dx`, the periodized
  squared norm equals `(2\pi)^{-1}` rather than `1` (the `= 1` identity holds for the unnormalized
  angular FT `\sqrt{2\pi}\,\mathcal{F}_B` or ordinary-frequency `Lp.fourierTransformₗᵢ`). Witnessed
  on `haarScalingLp` by `not_spectralPeriodizationNormSq_eq_one_haar`.
* Eq. `\eqref{V1}` (line 588): prints `\tfrac{A n^2}{4} + 2 p n` in the exponential of `h_n`
  instead of `\tfrac{A n^2}{4} + p n` (whereas Eq. `\eqref{V2}` and `\eqref{S3E8}` on lines
  592 and 598 use `p n`). Refuted on `SAFTParam.exampleOne` and `haarScalingLp` by
  `not_saftRefinement_with_two_p_n_typo`.
* Eq. `\eqref{S3E20}` (line 680) drops the complex conjugation on `S_1` from lines 664–674.
  `saft_cross_orthogonality_qmf_iff` and `saftPolyphaseMatrix_unitary_iff` use the exact conjugate
  form `S_0(\zeta/2)\overline{S_1(\zeta/2)} + S_0(\zeta/2+\pi)\overline{S_1(\zeta/2+\pi)} = 0`.
-/

public section
noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal FourierTransform InnerProductSpace Matrix ComplexConjugate

namespace Papers.arxiv_2510_09612

/-! ### Private helpers -/

private lemma ae_iff_ae_comp_mul_left {c : ℝ} (hc : c ≠ 0) {P : ℝ → Prop} :
    (∀ᵐ η ∂volume, P η) ↔ ∀ᵐ ξ ∂volume, P (c * ξ) := by
  constructor
  · intro h
    simpa only [smul_eq_mul] using
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc).ae h
  · intro h
    have hinv :=
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hc)).ae h
    filter_upwards [hinv] with η hη
    simpa only [smul_eq_mul, mul_inv_cancel_left₀ hc] using hη

private lemma lctPhaseFactor_mul_phase_ne_zero (S : SAFTParam) (ζ : ℝ) :
    lctPhaseFactor S.b * ((|S.b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp ((((S.d * (ζ ^ 2 + S.p ^ 2) - 2 * ζ * (S.d * S.p - S.b * S.q)) /
        (2 * S.b) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (Complex.exp_ne_zero _)
  · intro h0
    have h1 := norm_lctPhaseFactor S.b_ne_zero
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  · exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr S.b_ne_zero) _).ne'

private lemma hilbertBasis_smul_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {ι : Type*} (b : HilbertBasis ι ℂ E) (w : ι → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    ∃ b' : HilbertBasis ι ℂ E, ∀ i : ι, b' i = w i • b i := by
  classical
  have hv_ortho : Orthonormal ℂ (fun i ↦ w i • b i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
    split_ifs with hij
    · subst hij
      rw [mul_one]
      change (starRingEnd ℂ) (w i) * w i = 1
      rw [mul_comm, Complex.mul_conj', hw i, Complex.ofReal_one, one_pow]
    · simp
  have hv_bot : (Submodule.span ℂ (Set.range (fun i ↦ w i • b i)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have horth : ∀ i : ι, ⟪b i, x⟫_ℂ = 0 := fun i ↦ by
      have h0 : ⟪w i • b i, x⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ x).mp hx _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [inner_smul_left, mul_eq_zero] at h0
      have hw_ne : (starRingEnd ℂ) (w i) ≠ 0 := by
        intro hs
        have hw0 : w i = 0 := (map_eq_zero (starRingEnd ℂ)).mp hs
        have h1 := hw i
        rw [hw0, norm_zero] at h1
        exact zero_ne_one h1
      exact h0.resolve_left hw_ne
    have hrepr0 : b.repr x = 0 := by
      ext i; rw [HilbertBasis.repr_apply_apply, horth i]; rfl
    exact b.repr.injective (by rw [map_zero]; exact hrepr0)
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_bot,
    fun i ↦ congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_bot) i⟩

private lemma saftDilate2Unscaled_eq_smul_saftDilate2LIE (S : SAFTParam)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    saftDilate2Unscaled S f = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • saftDilate2LIE S f := by
  apply Lp.ext
  filter_upwards [coeFn_saftDilate2Unscaled S f,
    Lp.coeFn_smul (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) (saftDilate2LIE S f),
    coeFn_saftDilate2LIE S f] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', Complex.ofReal_one, one_mul]

private lemma mem_sub_iff_smul_dilate {S : SAFTParam}
    {U V : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {f : Lp ℂ 2 (volume : Measure ℝ)}
    (h : f ∈ U ↔ saftDilate2Unscaled S f ∈ V) :
    f ∈ U ↔ saftDilate2LIE S f ∈ V := by
  rw [h, saftDilate2Unscaled_eq_smul_saftDilate2LIE]
  have hc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr two_pos).ne')
  exact ⟨fun hm ↦ by
    have hm' := Submodule.smul_mem V (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)⁻¹ hm
    rwa [inv_smul_smul₀ hc] at hm', fun hm ↦ Submodule.smul_mem V _ hm⟩

private lemma hilbertBasis_map_subtype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {U V : Submodule ℂ E} (e : E ≃ₗᵢ[ℂ] E)
    (hUV : ∀ x : E, x ∈ U ↔ e x ∈ V) {ι : Type*} (b : HilbertBasis ι ℂ U) :
    ∃ b' : HilbertBasis ι ℂ V, ∀ i : ι, (b' i : E) = e (b i) := by
  let eUV : U ≃ₗᵢ[ℂ] V :=
    { toFun := fun x ↦ ⟨e x, (hUV x).mp x.2⟩
      invFun := fun y ↦ ⟨e.symm y, (hUV (e.symm y)).mpr (by rw [e.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y)
      map_add' := fun x y ↦ Subtype.ext (map_add e (x : E) (y : E))
      map_smul' := fun c x ↦ Subtype.ext (map_smul e c (x : E))
      norm_map' := fun x ↦ e.norm_map x }
  let b' : HilbertBasis ι ℂ V := HilbertBasis.ofRepr (eUV.symm.trans b.repr)
  refine ⟨b', fun i ↦ ?_⟩
  classical
  have hrepr : b' i = eUV (b i) := by
    rw [← b'.repr_symm_single i]
    change (eUV.symm.trans b.repr).symm (lp.single 2 i (1 : ℂ)) = eUV (b i)
    simp [b.repr_symm_single i]
  exact congrArg Subtype.val hrepr

private lemma coeFn_saftLIE_saftChirp_translate (S : SAFTParam)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    (⇑(saftLIE S (saftChirpEquiv S (Gabor.translateLp (n : ℝ) φ))) : ℝ → ℂ) =ᵐ[volume]
      fun ζ ↦ lctPhaseFactor S.b * ((|S.b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((((S.d * (ζ ^ 2 + S.p ^ 2) - 2 * ζ * (S.d * S.p - S.b * S.q)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((((n : ℝ) * (ζ / S.b) : ℝ) : ℂ) * Complex.I)) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ζ / S.b) := by
  rw [saftLIE_saftChirpEquiv]
  let g0 := Lp.bochnerPlancherelEquiv ℝ ℂ (Gabor.translateLp (n : ℝ) φ)
  let dg := Lp.dilateLinearIsometryEquiv ℝ ℂ S.b⁻¹ (inv_ne_zero S.b_ne_zero) g0
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero S.b_ne_zero)
  have hb_pow : |S.b⁻¹| ^ ((1 : ℝ) / 2) = |S.b| ^ (-(1 / 2 : ℝ)) := by
    rw [abs_inv, Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)]
  filter_upwards [Lp.coeFn_smul (lctPhaseFactor S.b) (saftPostChirpLIE S dg),
    coeFn_quadLinChirpLIE (S.d / (2 * S.b)) (-(S.d * S.p - S.b * S.q) / S.b)
      (S.d * S.p ^ 2 / (2 * S.b)) dg,
    Lp.coeFn_dilateLinearIsometryEquiv S.b⁻¹ (inv_ne_zero S.b_ne_zero) g0,
    hqmp.ae_eq_comp (bochnerPlancherelEquiv_translateLp (n : ℝ) φ)] with ζ h1 h2 h3 h4
  dsimp only [Function.comp_apply, smul_eq_mul] at h4
  rw [h1, Pi.smul_apply, smul_eq_mul, saftPostChirpLIE_def, h2, h3, Module.finrank_self,
    Nat.cast_one, hb_pow, Complex.real_smul, smul_eq_mul]
  dsimp only [g0]; rw [h4]
  have harg1 : (S.d / (2 * S.b) * ζ ^ 2 + -(S.d * S.p - S.b * S.q) / S.b * ζ +
      S.d * S.p ^ 2 / (2 * S.b)) =
      (S.d * (ζ ^ 2 + S.p ^ 2) - 2 * ζ * (S.d * S.p - S.b * S.q)) / (2 * S.b) := by
    field_simp [S.b_ne_zero]; ring
  rw [harg1, show S.b⁻¹ * ζ = ζ / S.b by ring]; push_cast; ring

private lemma coeFn_saftLIE_saftChirp_dilate2_translate (S : SAFTParam)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    (⇑(saftLIE S (saftChirpEquiv S (Lp.dilateLinearIsometryEquiv ℝ ℂ 2 two_ne_zero
        (Gabor.translateLp (n : ℝ) φ)))) : ℝ → ℂ) =ᵐ[volume]
      fun ζ ↦ lctPhaseFactor S.b * ((|S.b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((((S.d * (ζ ^ 2 + S.p ^ 2) - 2 * ζ * (S.d * S.p - S.b * S.q)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          Complex.exp (-((((n : ℝ) * (ζ / (2 * S.b)) : ℝ) : ℂ) * Complex.I)) *
          (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ζ / (2 * S.b))) := by
  rw [saftLIE_saftChirpEquiv, bochnerPlancherelEquiv_dilateLinearIsometryEquiv]
  let g0 := Lp.dilateLinearIsometryEquiv ℝ ℂ (2 : ℝ)⁻¹ (inv_ne_zero two_ne_zero)
    (Lp.bochnerPlancherelEquiv ℝ ℂ (Gabor.translateLp (n : ℝ) φ))
  let dg := Lp.dilateLinearIsometryEquiv ℝ ℂ S.b⁻¹ (inv_ne_zero S.b_ne_zero) g0
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero S.b_ne_zero)
  have htr2 := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero (mul_ne_zero two_ne_zero S.b_ne_zero))).ae_eq_comp
    (bochnerPlancherelEquiv_translateLp (n : ℝ) φ)
  have hb_pow : |S.b⁻¹| ^ ((1 : ℝ) / 2) = |S.b| ^ (-(1 / 2 : ℝ)) := by
    rw [abs_inv, Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)]
  filter_upwards [Lp.coeFn_smul (lctPhaseFactor S.b) (saftPostChirpLIE S dg),
    coeFn_quadLinChirpLIE (S.d / (2 * S.b)) (-(S.d * S.p - S.b * S.q) / S.b)
      (S.d * S.p ^ 2 / (2 * S.b)) dg,
    Lp.coeFn_dilateLinearIsometryEquiv S.b⁻¹ (inv_ne_zero S.b_ne_zero) g0,
    hqmp.ae_eq_comp (Lp.coeFn_dilateLinearIsometryEquiv (2 : ℝ)⁻¹ (inv_ne_zero two_ne_zero)
      (Lp.bochnerPlancherelEquiv ℝ ℂ (Gabor.translateLp (n : ℝ) φ))),
    htr2] with ζ h1 h2 h3 h4 h5
  dsimp only [Function.comp_apply, smul_eq_mul] at h4 h5
  rw [h1, Pi.smul_apply, smul_eq_mul, saftPostChirpLIE_def, h2, h3, Module.finrank_self,
    Nat.cast_one, hb_pow, Complex.real_smul, smul_eq_mul]
  dsimp only [g0]
  rw [h4, Module.finrank_self, Nat.cast_one, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹),
    Real.inv_rpow zero_le_two, ← Real.sqrt_eq_rpow, Complex.real_smul,
    show (2 : ℝ)⁻¹ * (S.b⁻¹ * ζ) = (2 * S.b)⁻¹ * ζ by ring, h5,
    show (2 * S.b)⁻¹ * ζ = ζ / (2 * S.b) by ring, Complex.ofReal_inv]
  have harg1 : (S.d / (2 * S.b) * ζ ^ 2 + -(S.d * S.p - S.b * S.q) / S.b * ζ +
      S.d * S.p ^ 2 / (2 * S.b)) =
      (S.d * (ζ ^ 2 + S.p ^ 2) - 2 * ζ * (S.d * S.p - S.b * S.q)) / (2 * S.b) := by
    field_simp [S.b_ne_zero]; ring
  rw [harg1]; ring

/-! ### 1. SAFT Action on Level-0 Atoms and Lemma 3.3 -/

/-- Exact SAFT evaluation of the level-0 SAFT atom `saftAtomLp S φ 0 n` (lines 494–512). -/
theorem coeFn_saftLIE_saftAtomLp_zero (S : SAFTParam) (φ : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    (⇑(saftLIE S (saftAtomLp S φ 0 n)) : ℝ → ℂ) =ᵐ[volume] fun ζ ↦
      lctPhaseFactor S.b * ((|S.b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((((S.a * (n : ℝ) ^ 2 + 2 * S.p * (n : ℝ) + S.d * (ζ ^ 2 + S.p ^ 2) -
          2 * ζ * (S.d * S.p - S.b * S.q)) / (2 * S.b) - ζ * (n : ℝ) / S.b : ℝ) : ℂ) *
          Complex.I) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ζ / S.b) := by
  let c0 : ℂ :=
    Complex.exp ((((S.a * (n : ℝ) ^ 2 + 2 * S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
  have hatom : saftAtomLp S φ 0 n = c0 • saftChirpEquiv S (Gabor.translateLp (n : ℝ) φ) := by
    rw [saftAtomLp_def]
    simp only [zpow_zero, div_one, Lp.dilateLinearIsometryEquiv_one, LinearIsometryEquiv.coe_refl,
      id_eq, c0]
  rw [hatom, map_smul]
  filter_upwards [Lp.coeFn_smul c0 (saftLIE S (saftChirpEquiv S (Gabor.translateLp (n : ℝ) φ))),
    coeFn_saftLIE_saftChirp_translate S φ n] with ζ h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hprod :
      c0 * Complex.exp ((((S.d * (ζ ^ 2 + S.p ^ 2) - 2 * ζ * (S.d * S.p - S.b * S.q)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((((n : ℝ) * (ζ / S.b) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((((S.a * (n : ℝ) ^ 2 + 2 * S.p * (n : ℝ) + S.d * (ζ ^ 2 + S.p ^ 2) -
        2 * ζ * (S.d * S.p - S.b * S.q)) / (2 * S.b) - ζ * (n : ℝ) / S.b : ℝ) : ℂ) *
        Complex.I) := by
    dsimp only [c0]
    rw [← Complex.exp_add, ← Complex.exp_add, ← neg_mul, ← add_mul, ← add_mul]
    congr 2; push_cast
    have hb : (S.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.b_ne_zero
    field_simp [hb]; ring
  rw [← hprod]; push_cast; ring

/-- Exact `L²` inner product of level-0 SAFT atoms (lines 515–531):
`⟪saftAtomLp S φ 0 n, saftAtomLp S φ 0 l⟫_ℂ =`
`exp(i(A(l² - n²) + 2p(l - n))/(2B)) * ⟪T_n φ, T_l φ⟫_ℂ`. -/
theorem inner_saftAtomLp_zero (S : SAFTParam) (φ : Lp ℂ 2 (volume : Measure ℝ)) (n l : ℤ) :
    ⟪saftAtomLp S φ 0 n, saftAtomLp S φ 0 l⟫_ℂ =
      Complex.exp ((((S.a * ((l : ℝ) ^ 2 - (n : ℝ) ^ 2) + 2 * S.p * ((l : ℝ) - (n : ℝ))) /
        (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        ⟪Gabor.translateLp (n : ℝ) φ, Gabor.translateLp (l : ℝ) φ⟫_ℂ := by
  rw [saftAtomLp_def, saftAtomLp_def]
  simp only [zpow_zero, div_one, Lp.dilateLinearIsometryEquiv_one, LinearIsometryEquiv.coe_refl,
    id_eq, inner_smul_left, inner_smul_right, (saftChirpEquiv S).inner_map_map]
  have hstar :
      (starRingEnd ℂ) (Complex.exp ((((S.a * (n : ℝ) ^ 2 + 2 * S.p * (n : ℝ)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-(((S.a * (n : ℝ) ^ 2 + 2 * S.p * (n : ℝ)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
  rw [hstar]
  have hexp :
      Complex.exp (-(((S.a * (n : ℝ) ^ 2 + 2 * S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
          Complex.I) *
        Complex.exp ((((S.a * (l : ℝ) ^ 2 + 2 * S.p * (l : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
          Complex.I) =
      Complex.exp ((((S.a * ((l : ℝ) ^ 2 - (n : ℝ) ^ 2) + 2 * S.p * ((l : ℝ) - (n : ℝ))) /
        (2 * S.b) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← add_mul]; congr 2; push_cast; ring
  rw [← hexp]; ring

private theorem orthonormal_saftAtomLp_zero_iff_translate (S : SAFTParam)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    Orthonormal ℂ (fun n : ℤ ↦ saftAtomLp S φ 0 n) ↔
      Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) φ) := by
  rw [orthonormal_iff_ite, orthonormal_iff_ite]
  refine forall₂_congr fun n l ↦ ?_
  rw [inner_saftAtomLp_zero]
  by_cases hnl : n = l
  · subst hnl
    simp [sub_self, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  · simp only [hnl, ↓reduceIte, mul_eq_zero, Complex.exp_ne_zero, false_or]

/-- **Lemma 3.3, unitary angular-frequency form**: the level-0 SAFT atoms
`{saftAtomLp S φ 0 n : n ∈ ℤ}` form an orthonormal system in `L²(ℝ, ℂ)` if and only if
`spectralPeriodizationNormSq φ ζ = (2π)⁻¹` almost everywhere on `ℝ`. -/
theorem orthonormal_saftAtomLp_zero_iff (S : SAFTParam) (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    Orthonormal ℂ (fun n : ℤ ↦ saftAtomLp S φ 0 n) ↔
      ∀ᵐ ζ ∂volume, spectralPeriodizationNormSq φ ζ = (2 * Real.pi)⁻¹ :=
  (orthonormal_saftAtomLp_zero_iff_translate S φ).trans
    (orthonormal_translateLp_iff_spectralPeriodizationNormSq φ)

/-- **Lemma 3.3, unnormalized angular-frequency form**: equivalently,
`{saftAtomLp S φ 0 n : n ∈ ℤ}` is orthonormal iff the periodized squared norm of
`√(2π) * (bochnerPlancherelEquiv ℝ ℂ φ)` equals `1` almost everywhere on `ℝ`. -/
theorem orthonormal_saftAtomLp_zero_iff_unnormalized (S : SAFTParam)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    Orthonormal ℂ (fun n : ℤ ↦ saftAtomLp S φ 0 n) ↔
      ∀ᵐ ζ ∂volume,
        ∑' k : ℤ, ‖((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ζ + 2 * Real.pi * (k : ℝ))‖ ^ 2 = 1 := by
  rw [orthonormal_saftAtomLp_zero_iff]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
  have hterm : ∀ ζ (k : ℤ),
      ‖((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ζ + 2 * Real.pi * (k : ℝ))‖ ^ 2 =
      (2 * Real.pi) * ‖(Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ζ + 2 * Real.pi * (k : ℝ))‖ ^ 2 := by
    intro ζ k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt h2pi_pos.le]
  constructor <;> intro h <;> filter_upwards [h] with ζ hζ
  · simp_rw [hterm, tsum_mul_left, ← spectralPeriodizationNormSq_apply, hζ, mul_inv_cancel₀ h2pi_ne]
  · simp_rw [hterm, tsum_mul_left, ← spectralPeriodizationNormSq_apply] at hζ
    exact mul_left_cancel₀ h2pi_ne (by simpa only [mul_inv_cancel₀ h2pi_ne] using hζ)

/-- **Lemma 3.3, ordinary-frequency `Lp.fourierTransformₗᵢ` form**: equivalently,
`{saftAtomLp S φ 0 n : n ∈ ℤ}` is orthonormal iff
`∑' k : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ φ) (ν + k)‖ ^ 2 = 1` almost everywhere on `ℝ`. -/
theorem orthonormal_saftAtomLp_zero_iff_fourierTransform (S : SAFTParam)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    Orthonormal ℂ (fun n : ℤ ↦ saftAtomLp S φ 0 n) ↔
      ∀ᵐ ν ∂volume, ∑' k : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ φ) (ν + (k : ℝ))‖ ^ 2 = 1 :=
  (orthonormal_saftAtomLp_zero_iff_translate S φ).trans
    (orthonormal_translateLp_iff_fourierTransform φ)

/-- **Erratum counterexample for Lemma 3.3 (`\eqref{S3E4}`, line 488)**: under the unitary
angular-frequency Fourier transform `bochnerPlancherelEquiv ℝ ℂ`, the Haar scaling function
`haarScalingLp` generates an orthonormal level-0 SAFT system for every `S`, yet
`spectralPeriodizationNormSq haarScalingLp ζ = (2π)⁻¹ ≠ 1` almost everywhere. -/
theorem not_spectralPeriodizationNormSq_eq_one_haar (S : SAFTParam) :
    Orthonormal ℂ (fun n : ℤ ↦ saftAtomLp S haarScalingLp 0 n) ∧
      ¬ ∀ᵐ ζ ∂volume, spectralPeriodizationNormSq haarScalingLp ζ = 1 := by
  refine ⟨(orthonormal_saftAtomLp_zero_iff_translate S haarScalingLp).mpr
      orthonormal_translateLp_haarScalingLp, fun h1 ↦ ?_⟩
  have h0 : ∀ᵐ ζ : ℝ ∂volume, False := by
    filter_upwards [spectralPeriodizationNormSq_haarScalingLp, h1] with ζ hpi hone
    have hinv : (2 * Real.pi)⁻¹ = (1 : ℝ) := hpi.symm.trans hone
    have h2pi1 : (2 : ℝ) * Real.pi = 1 := by
      have := congrArg Inv.inv hinv
      simpa using this
    linarith [Real.pi_gt_three]
  exact absurd (ae_iff.mp h0) (by simp)

/-! ### 2. Special Affine Refinement Equation, Low-Pass Filter `S_0`, and QMF Identity -/

/-- Repaired SAFT low-pass filter coefficients `h_n = ⟪saftAtomLp S φ 1 n, saftAtomLp S φ 0 0⟫_ℂ`
(Eq. `\eqref{V1}` with repaired `p n` phase instead of `2 p n`). -/
def saftLowPassCoeff (S : SAFTParam) (φ : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) : ℂ :=
  ⟪saftAtomLp S φ 1 n, saftAtomLp S φ 0 0⟫_ℂ

/-- Definitional unfolding of `saftLowPassCoeff`. -/
theorem saftLowPassCoeff_def (S : SAFTParam) (φ : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    saftLowPassCoeff S φ n = ⟪saftAtomLp S φ 1 n, saftAtomLp S φ 0 0⟫_ℂ := by
  unfold saftLowPassCoeff; rfl

/-- Exact integral representation of `saftLowPassCoeff` (repaired Eq. `\eqref{V1}`, line 588):
`h_n = √2 * exp(-i (A n² / 4 + p n) / (2 B)) * ∫ x, φ(x) * star (φ(2 x - n))`. -/
theorem saftLowPassCoeff_eq_integral (S : SAFTParam) (φ : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    saftLowPassCoeff S φ n =
      ((Real.sqrt 2 : ℝ) : ℂ) *
        Complex.exp (-(((S.a * (n : ℝ) ^ 2 / 4 + S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
          Complex.I) *
        ∫ x : ℝ, (φ : ℝ → ℂ) x * star ((φ : ℝ → ℂ) (2 * x - (n : ℝ))) := by
  rw [saftLowPassCoeff_def, saftAtomLp_def, saftAtomLp_def]
  simp only [zpow_one, zpow_zero, Int.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, Complex.ofReal_zero,
    Lp.dilateLinearIsometryEquiv_one, LinearIsometryEquiv.coe_refl, id_eq,
    Gabor.translateLp_zero, inner_smul_left]
  rw [show Complex.exp (0 * Complex.I) = 1 by simp, one_smul, (saftChirpEquiv S).inner_map_map]
  have hstar :
      (starRingEnd ℂ) (Complex.exp ((((S.a * ((n : ℝ) / 2) ^ 2 + 2 * S.p * ((n : ℝ) / 2)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-(((S.a * (n : ℝ) ^ 2 / 4 + S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
          Complex.I) := by
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
    congr 2; push_cast; ring
  rw [hstar, L2.inner_def]
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) two_ne_zero
  have hint :
      (∫ x : ℝ, ⟪(Lp.dilateLinearIsometryEquiv ℝ ℂ 2 two_ne_zero (Gabor.translateLp (n : ℝ) φ)) x,
          (φ : ℝ → ℂ) x⟫_ℂ) =
        ((Real.sqrt 2 : ℝ) : ℂ) *
          ∫ x : ℝ, (φ : ℝ → ℂ) x * star ((φ : ℝ → ℂ) (2 * x - (n : ℝ))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv 2 two_ne_zero (Gabor.translateLp (n : ℝ) φ),
      hqmp.ae_eq_comp (Gabor.coeFn_translateLp (n : ℝ) φ)] with x h1 h2
    dsimp only [Function.comp_apply, Gabor.translateFun_apply, smul_eq_mul] at h2
    rw [RCLike.inner_apply', h1, Module.finrank_self, Nat.cast_one, abs_of_pos two_pos,
      Complex.real_smul, smul_eq_mul, ← Real.sqrt_eq_rpow]
    change (starRingEnd ℂ) (((Real.sqrt 2 : ℝ) : ℂ) *
        (Gabor.translateLp (n : ℝ) φ) (2 * x)) * (φ : ℝ → ℂ) x = _
    rw [h2, map_mul, Complex.conj_ofReal]
    rw [Gabor.translateFun_apply]
    change ((Real.sqrt 2 : ℝ) : ℂ) * star ((φ : ℝ → ℂ) (2 * x - (n : ℝ))) * (φ : ℝ → ℂ) x = _
    ring
  rw [hint]; ring

/-- **Special Affine Refinement Equation** (`\eqref{S3E6}`, lines 581–585): for any SAMRA
`IsSAMRA S V φ`, `saftAtomLp S φ 0 0` expands unconditionally in `L²(ℝ, ℂ)` as
`∑' n, saftLowPassCoeff S φ n • saftAtomLp S φ 1 n`. -/
theorem hasSum_saftRefinement {S : SAFTParam}
    {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hMRA : IsSAMRA S V φ) :
    HasSum (fun n : ℤ ↦ saftLowPassCoeff S φ n • saftAtomLp S φ 1 n) (saftAtomLp S φ 0 0) := by
  rw [isSAMRA_def] at hMRA
  obtain ⟨hclosed, hmono, hdil, -, -, ⟨b0, hb0⟩⟩ := hMRA
  have hcs1 : CompleteSpace (V 1) := (hclosed 1).completeSpace_coe
  have hmap : ∀ f : Lp ℂ 2 (volume : Measure ℝ), f ∈ V 0 ↔ saftDilate2LIE S f ∈ V 1 := fun f ↦
    mem_sub_iff_smul_dilate (hdil 0 f)
  obtain ⟨b1_raw, hb1_raw⟩ := hilbertBasis_map_subtype (saftDilate2LIE S) hmap b0
  let w : ℤ → ℂ := fun n ↦
    Complex.exp ((((S.a * ((n : ℝ) / 2) ^ 2 + 2 * S.p * ((n : ℝ) / 2)) / (2 * S.b) -
      (S.a * (n : ℝ) ^ 2 + 2 * S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
  obtain ⟨b1, hb1⟩ := hilbertBasis_smul_unit b1_raw w (fun _ ↦ Complex.norm_exp_ofReal_mul_I _)
  have hb1_val : ∀ n : ℤ, (b1 n : Lp ℂ 2 (volume : Measure ℝ)) = saftAtomLp S φ 1 n := fun n ↦ by
    rw [hb1 n, SetLike.val_smul, hb1_raw n, hb0 n, saftAtomLp_def, saftAtomLp_def, map_smul,
      saftDilate2LIE_saftChirpEquiv, smul_smul]
    simp only [zpow_zero, div_one, zpow_one, Lp.dilateLinearIsometryEquiv_one,
      LinearIsometryEquiv.coe_refl, id_eq]
    congr 1; dsimp only [w]; rw [← Complex.exp_add, ← add_mul]; congr 2; push_cast; ring
  have hmem0 : saftAtomLp S φ 0 0 ∈ V 0 := by rw [← hb0 0]; exact (b0 0).2
  let fSub : V 1 := ⟨saftAtomLp S φ 0 0, hmono 0 hmem0⟩
  have hsub := ((V 1).subtypeL).hasSum (b1.hasSum_repr fSub)
  refine hsub.congr_fun fun n ↦ ?_
  simp only [map_smul, Submodule.subtypeL_apply, HilbertBasis.repr_apply_apply,
    Submodule.coe_inner, hb1_val n, saftLowPassCoeff_def]
  rfl

/-- **Erratum counterexample for Eq. `\eqref{V1}` (line 588)**: using `2 * S.p * n` instead of
`S.p * n` inside the exponential of `h_n` breaks the special affine refinement equation on
`S = SAFTParam.exampleOne` (`A = 1, B = 1, p = 2`) and `φ = haarScalingLp`. -/
theorem not_saftRefinement_with_two_p_n_typo :
    let S : SAFTParam := SAFTParam.exampleOne
    let φ : Lp ℂ 2 (volume : Measure ℝ) := haarScalingLp
    let hTypo : ℤ → ℂ := fun n ↦
      ((Real.sqrt 2 : ℝ) : ℂ) *
        Complex.exp (-(((S.a * (n : ℝ) ^ 2 / 4 + 2 * S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
          Complex.I) *
        ∫ x : ℝ, (φ : ℝ → ℂ) x * star ((φ : ℝ → ℂ) (2 * x - (n : ℝ)))
    ¬ HasSum (fun n : ℤ ↦ hTypo n • saftAtomLp S φ 1 n) (saftAtomLp S φ 0 0) := by
  intro S φ hTypo hsum
  have hIco : ∀ n : ℤ,
      (fun t : ℝ ↦ (φ : ℝ → ℂ) t * star ((φ : ℝ → ℂ) (2 * t - (n : ℝ)))) =ᵐ[volume]
        fun t ↦ (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) t *
          (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) (2 * t - (n : ℝ)) := by
    intro n
    have hqmp := (measurePreserving_sub_right (volume : Measure ℝ)
      (n : ℝ)).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) two_ne_zero)
    filter_upwards [coeFn_haarScalingLp, hqmp.ae_eq_comp coeFn_haarScalingLp] with t h1 h2
    dsimp only [Function.comp_apply, smul_eq_mul] at h2
    rw [h1, h2]; congr 1
    by_cases ht : 2 * t - (n : ℝ) ∈ Set.Ico (0 : ℝ) 1 <;> simp [ht]
  have hsupp : ∀ n : ℤ, n ∉ ({0, 1} : Finset ℤ) → hTypo n = 0 := fun n hn ↦ by
    dsimp only [hTypo]
    have hint0 : ∫ x : ℝ, (φ : ℝ → ℂ) x * star ((φ : ℝ → ℂ) (2 * x - (n : ℝ))) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hIco n] with t ht
      rw [ht, Pi.zero_apply]
      by_cases ht1 : t ∈ Set.Ico (0 : ℝ) 1
      · have ht2 : 2 * t - (n : ℝ) ∉ Set.Ico (0 : ℝ) 1 := by
          intro ⟨hlo, hhi⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          have h1' : n < 2 := by exact_mod_cast (by linarith [ht1.2] : (n : ℝ) < 2)
          have h2' : -1 < n := by exact_mod_cast (by linarith [ht1.1] : (-1 : ℝ) < n)
          omega
        simp [Set.indicator_of_mem ht1, Set.indicator_of_notMem ht2]
      · simp [Set.indicator_of_notMem ht1]
    rw [hint0, mul_zero]
  have hfin : (∑ n ∈ ({0, 1} : Finset ℤ), hTypo n • saftAtomLp S φ 1 n) = saftAtomLp S φ 0 0 :=
    (hsum.unique (hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [hsupp n hn, zero_smul])).symm
  have hh1 : hTypo 1 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-((17 / 8 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [hTypo]
    have hint : (∫ x : ℝ, (φ : ℝ → ℂ) x * star ((φ : ℝ → ℂ) (2 * x - (1 : ℤ)))) = (1 / 2 : ℂ) := by
      have hcongr : ∫ x : ℝ, (φ : ℝ → ℂ) x * star ((φ : ℝ → ℂ) (2 * x - (1 : ℤ))) =
          ∫ t : ℝ, (Set.Ico (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) t := by
        refine integral_congr_ae ?_
        filter_upwards [hIco 1] with t ht
        rw [ht]
        by_cases hmem : t ∈ Set.Ico (1 / 2 : ℝ) 1
        · have ht1 : t ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hmem.1], hmem.2⟩
          have ht2 : 2 * t - ((1 : ℤ) : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
            push_cast; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem ht1, Set.indicator_of_mem ht2,
            mul_one]
        · rw [Set.indicator_of_notMem hmem]
          by_cases ht1 : t ∈ Set.Ico (0 : ℝ) 1
          · have ht2 : 2 * t - ((1 : ℤ) : ℝ) ∉ Set.Ico (0 : ℝ) 1 := by
              intro ⟨hlo, _⟩; exact hmem ⟨by push_cast at hlo; linarith, ht1.2⟩
            rw [Set.indicator_of_mem ht1, Set.indicator_of_notMem ht2, mul_zero]
          · rw [Set.indicator_of_notMem ht1, zero_mul]
      rw [hcongr, integral_indicator measurableSet_Ico, setIntegral_const,
        Real.volume_real_Ico_of_le (by norm_num), Complex.real_smul, mul_one]
      norm_num
    rw [hint]
    have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ) * (1 / 2 : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [sq]; exact_mod_cast Real.mul_self_sqrt zero_le_two
      have hne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
      rw [Complex.ofReal_inv]; field_simp [hne]; rw [hsq]
    have harg : (S.a * ((1 : ℤ) : ℝ) ^ 2 / 4 + 2 * S.p * ((1 : ℤ) : ℝ)) / (2 * S.b) = 17 / 8 := by
      dsimp only [S]
      rw [SAFTParam.exampleOne_a, SAFTParam.exampleOne_b, SAFTParam.exampleOne_p]
      norm_num
    rw [harg]
    calc
      ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-((17 / 8 : ℝ) : ℂ) * Complex.I) * (1 / 2 : ℂ)
        = (((Real.sqrt 2 : ℝ) : ℂ) * (1 / 2 : ℂ)) *
            Complex.exp (-((17 / 8 : ℝ) : ℂ) * Complex.I) := by ring
      _ = _ := by rw [hsqrt2]
  rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)] at hfin
  have hset : ∀ᵐ x ∂(volume.restrict (Set.Ico (1 / 2 : ℝ) 1)),
      Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-Complex.I) =
      Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) := by
    have hqmp2 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) two_ne_zero
    have hsub0 := ((measurePreserving_sub_right (volume : Measure ℝ)
      (0 : ℝ)).quasiMeasurePreserving.comp hqmp2).ae_eq_comp coeFn_haarScalingLp
    have hsub1 := ((measurePreserving_sub_right (volume : Measure ℝ)
      (1 : ℝ)).quasiMeasurePreserving.comp hqmp2).ae_eq_comp coeFn_haarScalingLp
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (hTypo 0 • saftAtomLp S φ 1 0)
        (hTypo 1 • saftAtomLp S φ 1 1)),
      ae_restrict_of_ae (Lp.coeFn_smul (hTypo 0) (saftAtomLp S φ 1 0)),
      ae_restrict_of_ae (Lp.coeFn_smul (hTypo 1) (saftAtomLp S φ 1 1)),
      ae_restrict_of_ae (coeFn_saftAtomLp S φ 1 0),
      ae_restrict_of_ae (coeFn_saftAtomLp S φ 1 1),
      ae_restrict_of_ae (coeFn_saftAtomLp S φ 0 0),
      ae_restrict_of_ae coeFn_haarScalingLp, ae_restrict_of_ae hsub0, ae_restrict_of_ae hsub1,
      ae_restrict_mem measurableSet_Ico] with x hadd hs0 hs1 ha10 ha11 ha00 hha0 hha20 hha21 hx
    dsimp only [Function.comp_apply, smul_eq_mul] at hha20 hha21
    have hx_eq : (hTypo 0 • saftAtomLp S φ 1 0 + hTypo 1 • saftAtomLp S φ 1 1 : Lp ℂ 2 volume) x =
        (saftAtomLp S φ 0 0 : Lp ℂ 2 volume) x := by
      rw [hfin]
    rw [hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ha10, ha11, ha00, saftAtomFun_apply, saftAtomFun_apply, saftAtomFun_apply,
      zpow_one, zpow_zero, Int.cast_zero, Int.cast_one,
      show (1 : ℝ) * x - 0 = x by ring, hha0, hha20, hha21] at hx_eq
    have hx0 : x ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hx20 : 2 * x - 0 ∉ Set.Ico (0 : ℝ) 1 := fun ⟨_, hhi⟩ ↦ by linarith [hx.1]
    have hx21 : 2 * x - 1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [Set.indicator_of_mem hx0, Set.indicator_of_notMem hx20,
      Set.indicator_of_mem hx21, mul_zero, zero_add, mul_one] at hx_eq
    rw [hh1, show ((2 : ℝ) ^ ((1 : ℝ) / 2) : ℝ) = Real.sqrt 2 by rw [Real.sqrt_eq_rpow],
      show ((2 : ℝ) ^ ((0 : ℝ) / 2) : ℝ) = 1 by simp, Complex.ofReal_one, one_mul,
      show S.a * (x ^ 2 - (0 / 1 : ℝ) ^ 2) + 2 * S.p * (x - 0 / 1) =
        S.a * x ^ 2 + 2 * x * S.p by ring] at hx_eq
    have hsqrt_cancel : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.mpr two_pos).ne'
    have hexp_all :
        Complex.exp (-((17 / 8 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((S.a * (x ^ 2 - (1 / 2 : ℝ) ^ 2) +
            2 * S.p * (x - 1 / 2)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [S, SAFTParam.exampleOne_a, SAFTParam.exampleOne_b, SAFTParam.exampleOne_p]
      push_cast; ring
    calc
      Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-Complex.I)
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) *
            (Complex.exp (-((17 / 8 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(((S.a * (x ^ 2 - (1 / 2 : ℝ) ^ 2) +
                2 * S.p * (x - 1 / 2)) / (2 * S.b) : ℝ) : ℂ) * Complex.I)) := by
          rw [hsqrt_cancel, one_mul, hexp_all]
      _ = Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) := by
          rw [← hx_eq]; ring
  have hexp_ne1 : Complex.exp (-Complex.I) ≠ 1 := by
    intro h1
    rw [← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨m, hm⟩ := h1
    have him : (-1 : ℝ) = (m : ℝ) * (2 * Real.pi) := by
      have hI : ((-1 : ℝ) : ℂ) * Complex.I = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; linear_combination hm
      simpa using congr_arg Complex.im hI
    have hpi : Real.pi > 3 := Real.pi_gt_three
    rcases le_or_gt m (-1) with hm_le | hm_gt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast hm_le
      nlinarith
    · have : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 0 ≤ m by omega)
      nlinarith [Real.pi_pos]
  have hnull : volume (Set.Ico (1 / 2 : ℝ) 1) = 0 := by
    have hzero_ae : ∀ᵐ x ∂(volume.restrict (Set.Ico (1 / 2 : ℝ) 1)), False :=
      hset.mono fun x hx ↦
        hexp_ne1 (mul_left_cancel₀ (Complex.exp_ne_zero _) (by rw [mul_one]; exact hx))
    have hae0 : (volume.restrict (Set.Ico (1 / 2 : ℝ) 1)) Set.univ = 0 := by
      simpa using ae_iff.mp hzero_ae
    simpa [Measure.restrict_apply_univ] using hae0
  have hpos : (0 : ℝ≥0∞) < volume (Set.Ico (1 / 2 : ℝ) 1) := by
    rw [Real.volume_Ico]; norm_num
  exact hpos.ne' hnull

/-- The `2π`-periodic SAFT filter symbol associated with a coefficient sequence `c : ℤ → ℂ`
(Eqs. `\eqref{S3E8}` and `\eqref{S3E15}`):
`ζ ↦ (√2)⁻¹ * ∑' n, c n * exp (-i n ζ) * exp (i (A n² / 4 + p n) / (2 B))`. -/
def saftFilterSymbol (S : SAFTParam) (c : ℤ → ℂ) (ζ : ℝ) : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
    ∑' n : ℤ, c n * Complex.exp (-(((n : ℝ) * ζ : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((((S.a * (n : ℝ) ^ 2 / 4 + S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) * Complex.I)

/-- Definitional unfolding of `saftFilterSymbol`. -/
theorem saftFilterSymbol_def (S : SAFTParam) (c : ℤ → ℂ) (ζ : ℝ) :
    saftFilterSymbol S c ζ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        ∑' n : ℤ, c n * Complex.exp (-(((n : ℝ) * ζ : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((S.a * (n : ℝ) ^ 2 / 4 + S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
            Complex.I) := by
  unfold saftFilterSymbol; rfl

/-- Evaluation formula for `saftFilterSymbol`. -/
@[simp, grind =]
theorem saftFilterSymbol_apply (S : SAFTParam) (c : ℤ → ℂ) (ζ : ℝ) :
    saftFilterSymbol S c ζ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        ∑' n : ℤ, c n * Complex.exp (-(((n : ℝ) * ζ : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((S.a * (n : ℝ) ^ 2 / 4 + S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
            Complex.I) := by
  unfold saftFilterSymbol; rfl

/-- Periodicity of `saftFilterSymbol` (`\eqref{S3E9}`, lines 600–603):
`saftFilterSymbol S c (ζ + 2 * k * π) = saftFilterSymbol S c ζ` for all `k : ℤ`. -/
theorem saftFilterSymbol_periodic (S : SAFTParam) (c : ℤ → ℂ) (k : ℤ) (ζ : ℝ) :
    saftFilterSymbol S c (ζ + 2 * (k : ℝ) * Real.pi) = saftFilterSymbol S c ζ := by
  simp only [saftFilterSymbol_apply]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hexp :
      -(((n : ℝ) * (ζ + 2 * (k : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I =
        -(((n : ℝ) * ζ : ℝ) : ℂ) * Complex.I +
          (((-(n * k) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact `2π`-periodicity of `saftFilterSymbol S c` as `Function.Periodic`. -/
theorem saftFilterSymbol_isPeriodic (S : SAFTParam) (c : ℤ → ℂ) :
    Function.Periodic (saftFilterSymbol S c) (2 * Real.pi) := fun ζ ↦ by
  simpa only [mul_one, Int.cast_one] using saftFilterSymbol_periodic S c 1 ζ

private lemma bochnerPlancherelEquiv_two_scale_of_summable (S : SAFTParam)
    (φ ψ : Lp ℂ 2 (volume : Measure ℝ)) (c : ℤ → ℂ) (hc_sum : Summable (fun n : ℤ ↦ ‖c n‖))
    (href : HasSum (fun n : ℤ ↦ c n • saftAtomLp S φ 1 n) (saftAtomLp S ψ 0 0)) :
    ∀ᵐ ζ ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ ψ) (ζ / S.b) =
        saftFilterSymbol S c (ζ / (2 * S.b)) *
          (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ζ / (2 * S.b)) := by
  let L : Lp ℂ 2 (volume : Measure ℝ) := saftLIE S (saftAtomLp S ψ 0 0)
  let fseq : ℤ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦ c n • saftLIE S (saftAtomLp S φ 1 n)
  have hL : HasSum fseq L := by
    have h1 := ((saftLIE S).toContinuousLinearEquiv.toContinuousLinearMap).hasSum href
    refine h1.congr_fun fun n ↦ ?_
    exact (map_smul (saftLIE S) (c n) (saftAtomLp S φ 1 n)).symm
  have hnorm_sum : Summable (fun n : ℤ ↦ ‖fseq n‖) := by
    refine (hc_sum.mul_right ‖φ‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    change ‖c n • saftLIE S (saftAtomLp S φ 1 n)‖ ≤ _
    rw [norm_smul, norm_saftLIE, saftAtomLp_def, norm_smul, Complex.norm_exp_ofReal_mul_I,
      one_mul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]
  have htsum_eq : ∑' n : ℤ, fseq n = L := hL.tsum_eq
  have he_ne_top : ∑' n : ℤ, ‖fseq n‖ₑ ≠ ∞ := by
    have hcoe : (fun n : ℤ ↦ ‖fseq n‖ₑ) = fun n ↦ ENNReal.ofReal ‖fseq n‖ := by
      ext n; exact (ofReal_norm (fseq n)).symm
    rw [hcoe]
    have hts : (∑' n : ℤ, ENNReal.ofReal ‖fseq n‖) = ENNReal.ofReal (∑' n : ℤ, ‖fseq n‖) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hnorm_sum).symm
    rw [hts]; exact ENNReal.ofReal_ne_top
  have hae_sum : ∀ᵐ ζ ∂volume, HasSum (fun n ↦ (fseq n : ℝ → ℂ) ζ) (L ζ) := by
    have h := Lp.hasSum_coeFn_tsum he_ne_top; rwa [htsum_eq] at h
  have hae_lhs : (L : ℝ → ℂ) =ᵐ[volume] fun ζ ↦
      lctPhaseFactor S.b * ((|S.b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((((S.d * (ζ ^ 2 + S.p ^ 2) - 2 * ζ * (S.d * S.p - S.b * S.q)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ ψ) (ζ / S.b) := by
    filter_upwards [coeFn_saftLIE_saftAtomLp_zero S ψ 0] with ζ hζ
    simpa [L, Int.cast_zero] using hζ
  have hae_term : ∀ᵐ ζ ∂volume, ∀ n : ℤ,
      (fseq n : ℝ → ℂ) ζ =
        lctPhaseFactor S.b * ((|S.b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((((S.d * (ζ ^ 2 + S.p ^ 2) - 2 * ζ * (S.d * S.p - S.b * S.q)) /
            (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * c n *
            Complex.exp (-(((n : ℝ) * (ζ / (2 * S.b)) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((((S.a * (n : ℝ) ^ 2 / 4 + S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
              Complex.I) *
            (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ζ / (2 * S.b))) := by
    refine ae_all_iff.mpr fun n ↦ ?_
    let cp : ℂ := Complex.exp ((((S.a * ((n : ℝ) / 2) ^ 2 + 2 * S.p * ((n : ℝ) / 2)) /
      (2 * S.b) : ℝ) : ℂ) * Complex.I)
    have hatom : saftAtomLp S φ 1 n =
        cp • saftChirpEquiv S (Lp.dilateLinearIsometryEquiv ℝ ℂ 2 two_ne_zero
          (Gabor.translateLp (n : ℝ) φ)) := by rw [saftAtomLp_def]; simp only [zpow_one, cp]
    filter_upwards [Lp.coeFn_smul (c n) (saftLIE S (saftAtomLp S φ 1 n)),
      Lp.coeFn_smul cp (saftLIE S (saftChirpEquiv S (Lp.dilateLinearIsometryEquiv ℝ ℂ 2
        two_ne_zero (Gabor.translateLp (n : ℝ) φ)))),
      coeFn_saftLIE_saftChirp_dilate2_translate S φ n] with ζ h1 h2 h3
    dsimp only [fseq]
    rw [h1, Pi.smul_apply, smul_eq_mul, hatom, map_smul, h2, Pi.smul_apply, smul_eq_mul, h3]
    have harg : (S.a * ((n : ℝ) / 2) ^ 2 + 2 * S.p * ((n : ℝ) / 2)) / (2 * S.b) =
        (S.a * (n : ℝ) ^ 2 / 4 + S.p * (n : ℝ)) / (2 * S.b) := by ring
    dsimp only [cp]; rw [harg, neg_mul]; ring
  filter_upwards [hae_sum, hae_lhs, hae_term] with ζ hsum hL_val hterm
  have hc_summable : Summable (fun n : ℤ ↦
      c n * Complex.exp (-(((n : ℝ) * (ζ / (2 * S.b)) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((S.a * (n : ℝ) ^ 2 / 4 + S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
          Complex.I)) := by
    refine Summable.of_norm ?_
    refine hc_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hn1 : ‖Complex.exp (-(((n : ℝ) * (ζ / (2 * S.b)) : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      rw [show -(((n : ℝ) * (ζ / (2 * S.b)) : ℝ) : ℂ) * Complex.I =
        ((-(n * (ζ / (2 * S.b))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hn1, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
  let pref : ℂ := lctPhaseFactor S.b * ((|S.b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    Complex.exp ((((S.d * (ζ ^ 2 + S.p ^ 2) - 2 * ζ * (S.d * S.p - S.b * S.q)) /
      (2 * S.b) : ℝ) : ℂ) * Complex.I)
  have hsum' : HasSum (fun n : ℤ ↦ pref * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (c n * Complex.exp (-(((n : ℝ) * (ζ / (2 * S.b)) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((S.a * (n : ℝ) ^ 2 / 4 + S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
          Complex.I)) * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ζ / (2 * S.b))))
      (pref * (Lp.bochnerPlancherelEquiv ℝ ℂ ψ) (ζ / S.b)) := by
    rw [← hL_val]; refine hsum.congr_fun fun n ↦ ?_; rw [hterm n]; dsimp only [pref]; ring
  have hsum_rhs : HasSum (fun n : ℤ ↦ pref * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (c n * Complex.exp (-(((n : ℝ) * (ζ / (2 * S.b)) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((S.a * (n : ℝ) ^ 2 / 4 + S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) *
          Complex.I)) * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ζ / (2 * S.b))))
      (pref * (saftFilterSymbol S c (ζ / (2 * S.b)) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ζ / (2 * S.b)))) := by
    rw [saftFilterSymbol_apply]
    have h1 := (hc_summable.hasSum.mul_left ((Real.sqrt 2 : ℝ) : ℂ)⁻¹).mul_right
      ((Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ζ / (2 * S.b)))
    refine (h1.mul_left pref).congr_fun fun n ↦ ?_; ring
  exact mul_left_cancel₀ (lctPhaseFactor_mul_phase_ne_zero S ζ) (hsum'.unique hsum_rhs)

/-- **Frequency-domain special affine refinement equation** (`\eqref{V2}`, lines 591–595):
for `c : ℤ → ℂ` with `Summable (fun n ↦ ‖c n‖)` and
`HasSum (fun n ↦ c n • saftAtomLp S φ 1 n) (saftAtomLp S φ 0 0)`,
`(bochnerPlancherelEquiv ℝ ℂ φ) (ζ / S.b) =`
`saftFilterSymbol S c (ζ / (2 * S.b)) * (bochnerPlancherelEquiv ℝ ℂ φ) (ζ / (2 * S.b))` a.e. -/
theorem bochnerPlancherelEquiv_refinement_of_summable (S : SAFTParam)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) (c : ℤ → ℂ) (hc_sum : Summable (fun n : ℤ ↦ ‖c n‖))
    (href : HasSum (fun n : ℤ ↦ c n • saftAtomLp S φ 1 n) (saftAtomLp S φ 0 0)) :
    ∀ᵐ ζ ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ζ / S.b) =
        saftFilterSymbol S c (ζ / (2 * S.b)) *
          (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ζ / (2 * S.b)) :=
  bochnerPlancherelEquiv_two_scale_of_summable S φ φ c hc_sum href

/-- **Two-scale refinement equation in standard angular frequency**: rescaling `ζ ↦ 2 * S.b * ξ`
in `bochnerPlancherelEquiv_refinement_of_summable` yields
`(bochnerPlancherelEquiv ℝ ℂ φ) (2 * ξ) = saftFilterSymbol S c ξ * (bochnerPlancherelEquiv ℝ ℂ φ) ξ`
almost everywhere on `ℝ`. -/
theorem bochnerPlancherelEquiv_two_mul_of_refinement (S : SAFTParam)
    (φ ψ : Lp ℂ 2 (volume : Measure ℝ)) (c : ℤ → ℂ) (hc_sum : Summable (fun n : ℤ ↦ ‖c n‖))
    (href : HasSum (fun n : ℤ ↦ c n • saftAtomLp S φ 1 n) (saftAtomLp S ψ 0 0)) :
    ∀ᵐ ξ ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ ψ) (2 * ξ) =
        saftFilterSymbol S c ξ * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ := by
  have h := bochnerPlancherelEquiv_two_scale_of_summable S φ ψ c hc_sum href
  have h2b : 2 * S.b ≠ 0 := mul_ne_zero two_ne_zero S.b_ne_zero
  filter_upwards [(ae_iff_ae_comp_mul_left h2b).mp h] with ξ hξ
  have h1 : 2 * S.b * ξ / S.b = 2 * ξ := by field_simp [S.b_ne_zero]
  have h2 : 2 * S.b * ξ / (2 * S.b) = ξ := by field_simp [S.b_ne_zero]
  rwa [h1, h2] at hξ

/-- **Special affine low-pass QMF identity** (`\eqref{S3E10}`, lines 605–615):
if `{saftAtomLp S φ 0 n}` is orthonormal and `φ` satisfies the special affine refinement equation
with absolutely summable coefficients `c`, then
`‖saftFilterSymbol S c (ζ / 2)‖ ^ 2 + ‖saftFilterSymbol S c (ζ / 2 + π)‖ ^ 2 = 1` a.e. -/
theorem saftLowPass_qmf (S : SAFTParam) (φ : Lp ℂ 2 (volume : Measure ℝ)) (c : ℤ → ℂ)
    (hφ : Orthonormal ℂ (fun n : ℤ ↦ saftAtomLp S φ 0 n))
    (hc_sum : Summable (fun n : ℤ ↦ ‖c n‖))
    (href : HasSum (fun n : ℤ ↦ c n • saftAtomLp S φ 1 n) (saftAtomLp S φ 0 0)) :
    ∀ᵐ ζ ∂volume,
      ‖saftFilterSymbol S c (ζ / 2)‖ ^ 2 + ‖saftFilterSymbol S c (ζ / 2 + Real.pi)‖ ^ 2 = 1 := by
  have htr : Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) φ) :=
    (orthonormal_saftAtomLp_zero_iff_translate S φ).mp hφ
  have h2 : ∀ᵐ ξ ∂volume, (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (2 * ξ) =
      saftFilterSymbol S c ξ * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ :=
    bochnerPlancherelEquiv_two_mul_of_refinement S φ φ c hc_sum href
  have hqmf := qmf_norm_sq_add_shift_pi htr (saftFilterSymbol_isPeriodic S c) h2
  filter_upwards [(ae_iff_ae_comp_mul_left (inv_ne_zero two_ne_zero)).mp hqmf] with ζ hζ
  simpa only [inv_mul_eq_div] using hζ

/-! ### 3. Detail Subspaces `\mathscr{W}_S^k`, Orthogonality, Density, and Wavelet Basis -/

/-- The `k`-th SAMRA detail subspace `\mathscr{W}_S^k = \mathscr{V}_S^{k + 1} ∩ (\mathscr{V}_S^k)^⊥`
satisfying `\mathscr{V}_S^{k + 1} = \mathscr{V}_S^k ⊕ \mathscr{W}_S^k` (line 618). -/
def samraDetailSpace (V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) (k : ℤ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  V (k + 1) ⊓ (V k)ᗮ

/-- Definitional unfolding of `samraDetailSpace`. -/
theorem samraDetailSpace_def (V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) (k : ℤ) :
    samraDetailSpace V k = V (k + 1) ⊓ (V k)ᗮ := by
  unfold samraDetailSpace; rfl

/-- Membership characterization for `samraDetailSpace`. -/
@[simp, grind =]
theorem mem_samraDetailSpace {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {k : ℤ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ samraDetailSpace V k ↔ f ∈ V (k + 1) ∧ f ∈ (V k)ᗮ := Iff.rfl

/-- Each SAMRA detail subspace `\mathscr{W}_S^k` is closed in `L²(ℝ, ℂ)` whenever `V (k + 1)` is
closed. -/
theorem isClosed_samraDetailSpace {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {k : ℤ}
    (hclosed : IsClosed (V (k + 1) : Set (Lp ℂ 2 (volume : Measure ℝ)))) :
    IsClosed (samraDetailSpace V k : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
  hclosed.inter (V k).isClosed_orthogonal

/-- Complete Hilbert space structure on `samraDetailSpace V k` when `V (k + 1)` is closed. -/
theorem completeSpace_samraDetailSpace {S : SAFTParam}
    {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hMRA : IsSAMRA S V φ) (k : ℤ) :
    CompleteSpace (samraDetailSpace V k) := by
  rw [isSAMRA_def] at hMRA
  exact (isClosed_samraDetailSpace (hMRA.1 (k + 1))).completeSpace_coe

/-- Chirp-conjugation reduction of a Special Affine Multiresolution Analysis: if `IsSAMRA S V φ`,
then the pullback subspaces `(V k).comap (saftChirpEquiv S).toLinearMap` form a classical complex
dyadic multiresolution analysis `IsComplexDyadicMRA` with scaling function `φ`. -/
theorem isComplexDyadicMRA_of_isSAMRA {S : SAFTParam}
    {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hMRA : IsSAMRA S V φ) :
    IsComplexDyadicMRA (fun k ↦ (V k).comap (saftChirpEquiv S).toLinearMap) φ := by
  rw [isSAMRA_def] at hMRA
  obtain ⟨hclosed, hmono, hdil, hinter, hunion, ⟨b0, hb0⟩⟩ := hMRA
  rw [isComplexDyadicMRA_def]
  refine ⟨fun k ↦ (hclosed k).preimage (saftChirpEquiv S).continuous,
    fun k u hu ↦ hmono k hu, fun k f ↦ ?_, ?_, ?_, ?_⟩
  · have h := mem_sub_iff_smul_dilate (hdil k (saftChirpEquiv S f))
    simpa only [Submodule.mem_comap, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, saftDilate2LIE_saftChirpEquiv] using h
  · ext f
    simp only [Set.mem_iInter, SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, Set.mem_singleton_iff]
    constructor
    · intro hf
      have h0 : saftChirpEquiv S f ∈ ⋂ k : ℤ, (V k : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
        mem_iInter.mpr hf
      rw [hinter, Set.mem_singleton_iff] at h0
      exact (saftChirpEquiv S).injective (by simpa using h0)
    · rintro rfl k; simp
  · rw [eq_univ_iff_forall]; intro f
    have hf : saftChirpEquiv S f ∈
        closure (⋃ k : ℤ, (V k : Set (Lp ℂ 2 (volume : Measure ℝ)))) := by
      rw [hunion]; trivial
    have hcont : Continuous (saftChirpEquiv S).symm := (saftChirpEquiv S).symm.continuous
    have himg : (saftChirpEquiv S).symm ''
        (⋃ k : ℤ, (V k : Set (Lp ℂ 2 (volume : Measure ℝ)))) ⊆
        (⋃ k : ℤ, ((V k).comap (saftChirpEquiv S).toLinearMap : Set _)) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨k, by
        change saftChirpEquiv S ((saftChirpEquiv S).symm y) ∈ V k
        rwa [LinearIsometryEquiv.apply_symm_apply]⟩
    have hmem := closure_mono himg (image_closure_subset_closure_image hcont ⟨_, hf, rfl⟩)
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hmem
  · have hmap : ∀ u : Lp ℂ 2 (volume : Measure ℝ),
        u ∈ V 0 ↔ (saftChirpEquiv S).symm u ∈ (V 0).comap (saftChirpEquiv S).toLinearMap :=
      fun u ↦ by
        simp only [Submodule.mem_comap, LinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.apply_symm_apply]
    have hcs0' : CompleteSpace ((V 0).comap (saftChirpEquiv S).toLinearMap) :=
      ((hclosed 0).preimage (saftChirpEquiv S).continuous).completeSpace_coe
    obtain ⟨b0', hb0'⟩ := hilbertBasis_map_subtype (saftChirpEquiv S).symm hmap b0
    let w : ℤ → ℂ := fun n ↦
      Complex.exp (-(((S.a * (n : ℝ) ^ 2 + 2 * S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
    obtain ⟨b0'', hb0''⟩ := hilbertBasis_smul_unit b0' w (fun _ ↦ by
      dsimp only [w]; rw [← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _)
    refine ⟨b0'', fun n ↦ ?_⟩
    rw [hb0'' n, SetLike.val_smul, hb0' n, hb0 n, saftAtomLp_def]
    simp only [zpow_zero, div_one, Lp.dilateLinearIsometryEquiv_one, LinearIsometryEquiv.coe_refl,
      id_eq, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul, w]
    rw [← Complex.exp_add, ← add_mul, neg_add_cancel, zero_mul, Complex.exp_zero, one_smul]

private lemma comap_saftChirpEquiv_detailSpace {S : SAFTParam}
    {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ mraDetailSpace (fun j ↦ (V j).comap (saftChirpEquiv S).toLinearMap) k ↔
      saftChirpEquiv S f ∈ samraDetailSpace V k := by
  simp only [mem_mraDetailSpace_iff, mem_samraDetailSpace, Submodule.mem_comap,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, Submodule.mem_orthogonal]
  refine and_congr Iff.rfl ⟨fun hf u hu ↦ ?_, fun hf u hu ↦ ?_⟩
  · rw [← (saftChirpEquiv S).apply_symm_apply u, (saftChirpEquiv S).inner_map_map]
    exact hf _ (by simp only [LinearIsometryEquiv.apply_symm_apply]; exact hu)
  · rw [← (saftChirpEquiv S).inner_map_map u f]
    exact hf (saftChirpEquiv S u) hu

/-- Scaling invariance of `\mathscr{W}_S^k` under the unitary dyadic SAFT dilation
`saftDilate2LIE S`: `f ∈ \mathscr{W}_S^k ↔ saftDilate2LIE S f ∈ \mathscr{W}_S^{k + 1}`. -/
theorem mem_samraDetailSpace_iff_saftDilate2LIE {S : SAFTParam}
    {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hMRA : IsSAMRA S V φ) (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ samraDetailSpace V k ↔ saftDilate2LIE S f ∈ samraDetailSpace V (k + 1) := by
  have hD := isComplexDyadicMRA_of_isSAMRA hMRA
  have h1 := (comap_saftChirpEquiv_detailSpace (S := S) (V := V) k
    ((saftChirpEquiv S).symm f)).symm
  have h2 := mraDetailSpace_dilate_iff hD k ((saftChirpEquiv S).symm f)
  have h3 := comap_saftChirpEquiv_detailSpace (S := S) (V := V) (k + 1)
    (Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num) ((saftChirpEquiv S).symm f))
  rw [(saftChirpEquiv S).apply_symm_apply] at h1
  rw [← saftDilate2LIE_saftChirpEquiv, (saftChirpEquiv S).apply_symm_apply] at h3
  exact h1.trans (h2.trans h3)

/-- Scaling invariance of `\mathscr{W}_S^k` under `saftDilate2Unscaled S` (`\eqref{V3}`,
line 620): `f ∈ \mathscr{W}_S^k ↔ saftDilate2Unscaled S f ∈ \mathscr{W}_S^{k + 1}`. -/
theorem mem_samraDetailSpace_iff_saftDilate2Unscaled {S : SAFTParam}
    {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hMRA : IsSAMRA S V φ) (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ samraDetailSpace V k ↔ saftDilate2Unscaled S f ∈ samraDetailSpace V (k + 1) := by
  have h1 := mem_samraDetailSpace_iff_saftDilate2LIE hMRA k f
  have hc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr two_pos).ne')
  rw [h1, saftDilate2Unscaled_eq_smul_saftDilate2LIE]
  exact ⟨fun hm ↦ Submodule.smul_mem _ _ hm, fun hm ↦ by
    have hm' := Submodule.smul_mem (samraDetailSpace V (k + 1)) (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)⁻¹ hm
    rwa [inv_smul_smul₀ hc] at hm'⟩

/-- Mutual orthogonality of SAMRA detail spaces (`\mathscr{W}_S^j ⊥ \mathscr{W}_S^k` for `j ≠ k`,
line 622). -/
theorem samraDetailSpace_pairwise_orthogonal {S : SAFTParam}
    {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hMRA : IsSAMRA S V φ) {j k : ℤ} (hjk : j ≠ k) {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ samraDetailSpace V j) (hg : g ∈ samraDetailSpace V k) : ⟪f, g⟫_ℂ = 0 := by
  have hD := isComplexDyadicMRA_of_isSAMRA hMRA
  have hf' : (saftChirpEquiv S).symm f ∈ mraDetailSpace _ j :=
    (comap_saftChirpEquiv_detailSpace (S := S) (V := V) j _).mpr
      (by rw [(saftChirpEquiv S).apply_symm_apply]; exact hf)
  have hg' : (saftChirpEquiv S).symm g ∈ mraDetailSpace _ k :=
    (comap_saftChirpEquiv_detailSpace (S := S) (V := V) k _).mpr
      (by rw [(saftChirpEquiv S).apply_symm_apply]; exact hg)
  rw [← (saftChirpEquiv S).symm.inner_map_map]
  exact mraDetailSpace_pairwise_orthogonal hD hjk hf' hg'

/-- Orthogonal direct-sum decomposition of `L²(ℝ, ℂ)` (`\eqref{S3E11}`, line 624):
the linear span of `⋃_k \mathscr{W}_S^k` is dense in `L²(ℝ, ℂ)`. -/
theorem iSup_samraDetailSpace_dense {S : SAFTParam}
    {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hMRA : IsSAMRA S V φ) :
    closure (↑(⨆ k : ℤ, samraDetailSpace V k) : Set (Lp ℂ 2 (volume : Measure ℝ))) = Set.univ := by
  have hD := isComplexDyadicMRA_of_isSAMRA hMRA
  let Wsup := ⨆ k : ℤ, samraDetailSpace V k
  have hbot : Wsupᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have hx' : (saftChirpEquiv S).symm x ∈
        (⨆ k : ℤ, mraDetailSpace (fun j ↦ (V j).comap (saftChirpEquiv S).toLinearMap) k)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      have hu' : saftChirpEquiv S u ∈ Wsup := by
        refine Submodule.iSup_induction _ (motive := fun y ↦ saftChirpEquiv S y ∈ Wsup) hu
          (fun k y hk ↦ Submodule.mem_iSup_of_mem k ((comap_saftChirpEquiv_detailSpace k y).mp hk))
          (by simp) fun a b ha hb ↦ by rw [map_add]; exact Wsup.add_mem ha hb
      rw [← (saftChirpEquiv S).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      exact (Submodule.mem_orthogonal _ x).mp hx _ hu'
    rw [orthogonal_iSup_mraDetailSpace_eq_bot hD, Submodule.mem_bot] at hx'
    exact (saftChirpEquiv S).symm.injective (by simpa using hx')
  have htop : Wsup.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hbot, Submodule.bot_orthogonal_eq_top]
  rw [← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]

/-- Level-`k` orthonormal wavelet basis of `\mathscr{W}_S^k` (`samraDetailSpace V k`) generated by
a mother wavelet `ψ` whose level-0 atoms form a Hilbert basis of `\mathscr{W}_S^0`. -/
theorem samraDetailSpace_hilbertBasis_level {S : SAFTParam}
    {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hMRA : IsSAMRA S V φ)
    (b0 : HilbertBasis ℤ ℂ (samraDetailSpace V 0))
    (hb0 : ∀ n : ℤ, (b0 n : Lp ℂ 2 (volume : Measure ℝ)) = saftAtomLp S ψ 0 n) (k : ℤ) :
    ∃ bk : HilbertBasis ℤ ℂ (samraDetailSpace V k),
      ∀ n : ℤ, (bk n : Lp ℂ 2 (volume : Measure ℝ)) = saftAtomLp S ψ k n := by
  have hD := isComplexDyadicMRA_of_isSAMRA hMRA
  let Dk := Lp.dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ k) (zpow_ne_zero k two_ne_zero)
  let T : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (saftChirpEquiv S).symm.trans (Dk.trans (saftChirpEquiv S))
  have hmap : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      f ∈ samraDetailSpace V 0 ↔ T f ∈ samraDetailSpace V k := fun f ↦ by
    have h1 := (comap_saftChirpEquiv_detailSpace (S := S) (V := V) 0
      ((saftChirpEquiv S).symm f)).symm
    have h2 := mraDetailSpace_dilate_zpow_iff hD k ((saftChirpEquiv S).symm f)
    have h3 := comap_saftChirpEquiv_detailSpace (S := S) (V := V) k
      (Dk ((saftChirpEquiv S).symm f))
    simpa only [LinearIsometryEquiv.apply_symm_apply, T, LinearIsometryEquiv.trans_apply] using
      h1.trans (h2.trans h3)
  have hcsk : CompleteSpace (samraDetailSpace V k) := completeSpace_samraDetailSpace hMRA k
  obtain ⟨braw, hbraw⟩ := hilbertBasis_map_subtype T hmap b0
  let w : ℤ → ℂ := fun n ↦
    Complex.exp ((((S.a * ((n : ℝ) / (2 : ℝ) ^ k) ^ 2 + 2 * S.p * ((n : ℝ) / (2 : ℝ) ^ k)) /
      (2 * S.b) - (S.a * (n : ℝ) ^ 2 + 2 * S.p * (n : ℝ)) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
  obtain ⟨bk, hbk⟩ := hilbertBasis_smul_unit braw w (fun _ ↦ Complex.norm_exp_ofReal_mul_I _)
  refine ⟨bk, fun n ↦ ?_⟩
  rw [hbk n, SetLike.val_smul, hbraw n, hb0 n, saftAtomLp_def, saftAtomLp_def]
  simp only [zpow_zero, div_one, Lp.dilateLinearIsometryEquiv_one, LinearIsometryEquiv.coe_refl,
    id_eq, T, LinearIsometryEquiv.trans_apply, map_smul, LinearIsometryEquiv.symm_apply_apply,
    smul_smul, w]
  congr 1; rw [← Complex.exp_add, ← add_mul]; congr 2; push_cast; ring

/-- **Full `L²(ℝ, ℂ)` SAFT wavelet Hilbert basis** (`\eqref{S3E11}`, lines 624–629 and Theorem 3.4):
if `{saftAtomLp S ψ 0 n}` is a Hilbert basis of `\mathscr{W}_S^0`, then the doubly-indexed
wavelet family `{(k, n) ↦ saftAtomLp S ψ k n}` forms a `HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 volume)`. -/
theorem samraWavelet_hilbertBasis_L2 {S : SAFTParam}
    {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))} {φ ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hMRA : IsSAMRA S V φ)
    (b0 : HilbertBasis ℤ ℂ (samraDetailSpace V 0))
    (hb0 : ∀ n : ℤ, (b0 n : Lp ℂ 2 (volume : Measure ℝ)) = saftAtomLp S ψ 0 n) :
    ∃ B : HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure ℝ)),
      ∀ p : ℤ × ℤ, B p = saftAtomLp S ψ p.1 p.2 := by
  choose bk hbk using fun k ↦ samraDetailSpace_hilbertBasis_level hMRA b0 hb0 k
  have hv_ortho : Orthonormal ℂ (fun p : ℤ × ℤ ↦ saftAtomLp S ψ p.1 p.2) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j, m⟩ ⟨k, n⟩
    by_cases hjk : j = k
    · subst hjk; simp only [Prod.mk.injEq, true_and]
      have hinner := orthonormal_iff_ite.mp (bk j).orthonormal m n
      rwa [← hbk j m, ← hbk j n]
    · have hne : (j, m) ≠ (k, n) := fun h ↦ hjk (congrArg Prod.fst h)
      simp only [hne, ↓reduceIte]
      exact samraDetailSpace_pairwise_orthogonal hMRA hjk
        (by rw [← hbk j m]; exact (bk j m).2) (by rw [← hbk k n]; exact (bk k n).2)
  let sp : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
    Submodule.span ℂ (Set.range (fun p : ℤ × ℤ ↦ saftAtomLp S ψ p.1 p.2))
  have hv_closure : sp.topologicalClosure = ⊤ := by
    have hle : ⨆ k : ℤ, samraDetailSpace V k ≤ sp.topologicalClosure := by
      refine iSup_le fun k f hf ↦ ?_
      have hf_mem : (⟨f, hf⟩ : samraDetailSpace V k) ∈
          (Submodule.span ℂ (Set.range (bk k))).topologicalClosure := by
        rw [(bk k).dense_span]; trivial
      have hcont : Continuous ((samraDetailSpace V k).subtypeL) :=
        (samraDetailSpace V k).subtypeL.continuous
      have hsub : (samraDetailSpace V k).subtypeL ''
          (Submodule.span ℂ (Set.range (bk k)) : Set (samraDetailSpace V k)) ⊆
          (sp : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
        rintro _ ⟨y, hy, rfl⟩
        change (y : Lp ℂ 2 (volume : Measure ℝ)) ∈ sp
        induction hy using Submodule.span_induction with
        | mem u hu => obtain ⟨n, rfl⟩ := hu; exact Submodule.subset_span ⟨(k, n), (hbk k n).symm⟩
        | zero => simp
        | add u v _ _ hu hv => simpa using Submodule.add_mem sp hu hv
        | smul c u _ hu => simpa using Submodule.smul_mem sp c hu
      exact closure_mono hsub (image_closure_subset_closure_image hcont ⟨⟨f, hf⟩, hf_mem, rfl⟩)
    rw [eq_top_iff]; intro f _
    have hf_dense : f ∈ closure (↑(⨆ k : ℤ, samraDetailSpace V k) :
        Set (Lp ℂ 2 (volume : Measure ℝ))) := by rw [iSup_samraDetailSpace_dense hMRA]; trivial
    exact (Submodule.isClosed_topologicalClosure sp).closure_subset_iff.mpr hle hf_dense
  have hv_bot : spᗮ = ⊥ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure] at hv_closure
    have hbot := congrArg Submodule.orthogonal hv_closure
    rw [Submodule.top_orthogonal_eq_bot, Submodule.orthogonal_orthogonal] at hbot
    exact hbot
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_bot,
    fun p ↦ congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_bot) p⟩

/-! ### 4. Cross-Orthogonality QMF, Polyphase Unitarity, and Anti-Periodicity -/

/-- **Wavelet cross-orthogonality QMF criterion** (`\eqref{V4}`–`\eqref{S3E20}`, lines 649–681,
with repaired conjugation on `S_1`): when `φ` has orthonormal level-0 SAFT atoms and `φ, ψ`
satisfy the two-scale SAFT equations with absolutely summable coefficients `h, d`,
`{saftAtomLp S φ 0 k}` and `{saftAtomLp S ψ 0 l}` are mutually orthogonal iff
`saftFilterSymbol S h (ζ / 2) * star (saftFilterSymbol S d (ζ / 2)) +`
`saftFilterSymbol S h (ζ / 2 + π) * star (saftFilterSymbol S d (ζ / 2 + π)) = 0` a.e. -/
theorem saft_cross_orthogonality_qmf_iff (S : SAFTParam) (φ ψ : Lp ℂ 2 (volume : Measure ℝ))
    (h d : ℤ → ℂ) (hφ : Orthonormal ℂ (fun n : ℤ ↦ saftAtomLp S φ 0 n))
    (hh_sum : Summable (fun n : ℤ ↦ ‖h n‖)) (hd_sum : Summable (fun n : ℤ ↦ ‖d n‖))
    (href0 : HasSum (fun n : ℤ ↦ h n • saftAtomLp S φ 1 n) (saftAtomLp S φ 0 0))
    (href1 : HasSum (fun n : ℤ ↦ d n • saftAtomLp S φ 1 n) (saftAtomLp S ψ 0 0)) :
    (∀ k l : ℤ, ⟪saftAtomLp S φ 0 k, saftAtomLp S ψ 0 l⟫_ℂ = 0) ↔
      ∀ᵐ ζ ∂volume,
        saftFilterSymbol S h (ζ / 2) * star (saftFilterSymbol S d (ζ / 2)) +
          saftFilterSymbol S h (ζ / 2 + Real.pi) *
            star (saftFilterSymbol S d (ζ / 2 + Real.pi)) = 0 := by
  have htr_φ : Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) φ) :=
    (orthonormal_saftAtomLp_zero_iff_translate S φ).mp hφ
  have h2_0 := bochnerPlancherelEquiv_two_mul_of_refinement S φ φ h hh_sum href0
  have h2_1 := bochnerPlancherelEquiv_two_mul_of_refinement S φ ψ d hd_sum href1
  have hinner_iff :
      (∀ k l : ℤ, ⟪saftAtomLp S φ 0 k, saftAtomLp S ψ 0 l⟫_ℂ = 0) ↔
        ∀ k l : ℤ, ⟪Gabor.translateLp (k : ℝ) φ, Gabor.translateLp (l : ℝ) ψ⟫_ℂ = 0 := by
    refine forall₂_congr fun k l ↦ ?_
    rw [saftAtomLp_def, saftAtomLp_def]
    simp only [zpow_zero, div_one, Lp.dilateLinearIsometryEquiv_one, LinearIsometryEquiv.coe_refl,
      id_eq, inner_smul_left, inner_smul_right, (saftChirpEquiv S).inner_map_map,
      mul_eq_zero, Complex.exp_ne_zero, false_or]
    have hstar_ne :
        (starRingEnd ℂ) (Complex.exp ((((S.a * (k : ℝ) ^ 2 + 2 * S.p * (k : ℝ)) /
            (2 * S.b) : ℝ) : ℂ) * Complex.I)) ≠ 0 := by
      rw [← Complex.exp_conj]; exact Complex.exp_ne_zero _
    simp only [hstar_ne, false_or]
  rw [hinner_iff, qmf_cross_orthogonality_iff htr_φ (saftFilterSymbol_isPeriodic S h)
    (saftFilterSymbol_isPeriodic S d) h2_0 h2_1]
  have hconj_iff :
      (∀ᵐ ξ ∂volume,
        star (saftFilterSymbol S h ξ) * saftFilterSymbol S d ξ +
          star (saftFilterSymbol S h (ξ + Real.pi)) * saftFilterSymbol S d (ξ + Real.pi) = 0) ↔
      ∀ᵐ ξ ∂volume,
        saftFilterSymbol S h ξ * star (saftFilterSymbol S d ξ) +
          saftFilterSymbol S h (ξ + Real.pi) * star (saftFilterSymbol S d (ξ + Real.pi)) = 0 := by
    constructor <;> intro h0 <;> filter_upwards [h0] with ξ hξ
    · have hc := congrArg (starRingEnd ℂ) hξ
      simpa only [map_add, map_mul, RingEquiv.apply_symm_apply, map_zero,
        RCLike.star_def, starRingEnd_self_apply] using hc
    · have hc := congrArg (starRingEnd ℂ) hξ
      simpa only [map_add, map_mul, RingEquiv.apply_symm_apply, map_zero,
        RCLike.star_def, starRingEnd_self_apply] using hc
  rw [hconj_iff]
  have hsc := (ae_iff_ae_comp_mul_left (inv_ne_zero two_ne_zero)
    (P := fun ξ ↦ saftFilterSymbol S h ξ * star (saftFilterSymbol S d ξ) +
      saftFilterSymbol S h (ξ + Real.pi) * star (saftFilterSymbol S d (ξ + Real.pi)) = 0)).symm
  refine hsc.symm.trans ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · filter_upwards [h0] with ζ hζ; simpa only [inv_mul_eq_div] using hζ
  · filter_upwards [h0] with ζ hζ; simpa only [inv_mul_eq_div] using hζ

/-- **QMF polyphase matrix unitarity** (line 684): for any `S : SAFTParam` and coefficient
sequences `h, d : ℤ → ℂ`, the `2 × 2` polyphase matrix
`qmfPolyphaseMatrix (saftFilterSymbol S h) (saftFilterSymbol S d) ζ` is unitary iff the low-pass
QMF, high-pass QMF, and conjugate cross-orthogonality identities hold at `ζ`. -/
theorem saftPolyphaseMatrix_unitary_iff (S : SAFTParam) (h d : ℤ → ℂ) (ζ : ℝ) :
    qmfPolyphaseMatrix (saftFilterSymbol S h) (saftFilterSymbol S d) ζ *
        (qmfPolyphaseMatrix (saftFilterSymbol S h) (saftFilterSymbol S d) ζ)ᴴ = 1 ↔
      ‖saftFilterSymbol S h ζ‖ ^ 2 + ‖saftFilterSymbol S h (ζ + Real.pi)‖ ^ 2 = 1 ∧
        ‖saftFilterSymbol S d ζ‖ ^ 2 + ‖saftFilterSymbol S d (ζ + Real.pi)‖ ^ 2 = 1 ∧
        saftFilterSymbol S h ζ * star (saftFilterSymbol S d ζ) +
          saftFilterSymbol S h (ζ + Real.pi) * star (saftFilterSymbol S d (ζ + Real.pi)) = 0 :=
  qmfPolyphaseMatrix_mul_conjTranspose_eq_one_iff (saftFilterSymbol S h) (saftFilterSymbol S d) ζ

/-- **Anti-periodic function `ρ` even-mode vanishing** (`\eqref{V6}`, lines 713–738):
if `ρ : ℝ → ℂ` is integrable on `(0, 2π]` and satisfies `ρ (ζ + π) = -ρ ζ` everywhere, then
all even Fourier coefficients `fourierCoeffOn _ ρ (2 * k)` vanish. -/
theorem antiperiodic_even_fourierCoeffOn_eq_zero {ρ : ℝ → ℂ}
    (hρ_int : IntegrableOn ρ (Set.Ioc 0 (2 * Real.pi)) volume)
    (hanti : ∀ ζ : ℝ, ρ (ζ + Real.pi) = -ρ ζ) (k : ℤ) :
    fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) ρ (2 * k) = 0 :=
  fourierCoeffOn_two_mul_eq_zero_of_antiperiodic hρ_int hanti k

end Papers.arxiv_2510_09612
