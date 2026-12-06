module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vikash K. Sahu, Waseem Z. Lone, and Amit K. Verma, "Special-Affine Wavelets: Multi-Resolution
Analysis and Function Approximation in L^2(R)", arXiv:2510.09612,
https://arxiv.org/abs/2510.09612. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Gabor.Basic
public import PaperLib.Analysis.WaveletMRA.ShannonSampling
public import Papers.arxiv_2510_09612.SAFT

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# SAFT Band-Limited Sampling Theorem and Special Affine Multiresolution Analysis (SAMRA)

This module formalizes Section 2's SAFT band-limiting and Shannon sampling theory (Lemma 2.4 and
Theorem 2.5) and Section 3's dyadic band-limited subspaces, orthonormal sinc-chirp bases,
reconstruction formulas, and Definition 3.1 of a Special Affine Multiresolution Analysis (SAMRA)
from Sahu, Lone, and Verma (`arXiv:2510.09612`, `Vikash_Affine.tex`, lines 278–482).

Throughout this module, Mathlib's unnormalized sinc `Real.sinc t = if t = 0 then 1 else sin t / t`
is related to the source's normalized sinc `\mathrm{sinc}(u) = \sin(\pi u) / (\pi u)` by
`\mathrm{sinc}(u) = Real.sinc (Real.pi * u)`. In particular, the kernel
`\mathrm{sinc}(\Omega_S (x - n T) / (B \pi))` equals `Real.sinc (Ω * (x - n * T) / S.b)`.

## Main declarations

* `Papers.arxiv_2510_09612.IsSAFTBandLimited`,
  `Papers.arxiv_2510_09612.saftBandLimitedSubspace`,
  `Papers.arxiv_2510_09612.isClosed_saftBandLimitedSubspace`,
  `Papers.arxiv_2510_09612.completeSpace_saftBandLimitedSubspace`,
  `Papers.arxiv_2510_09612.IsSAFTBandLimitedFun`,
  `Papers.arxiv_2510_09612.isSAFTBandLimitedFun_iff_saftIntegral`,
  `Papers.arxiv_2510_09612.isSAFTBandLimited_iff_isBandLimited`:
  SAFT band-limited predicates, closed Hilbert subspaces, and the unitary chirp bridge to
  classical angular-frequency band-limited spaces `Lp.IsBandLimited`.
* `Papers.arxiv_2510_09612.saftAuxSignal`,
  `Papers.arxiv_2510_09612.saftLIE_integrable_of_isSAFTBandLimited`,
  `Papers.arxiv_2510_09612.saftAuxSignal_eq_bandLimitedContRep`,
  `Papers.arxiv_2510_09612.continuous_saftAuxSignal`,
  `Papers.arxiv_2510_09612.isBandLimited_saftAuxSignal`:
  the auxiliary signal `g(x)`, spectral `L¹` integrability, exact relation to
  `bandLimitedContRep`, continuity, and classical band-limitedness (Lemma 2.4).
* `Papers.arxiv_2510_09612.saftBandLimitedContRep`,
  `Papers.arxiv_2510_09612.continuous_saftBandLimitedContRep`,
  `Papers.arxiv_2510_09612.IsSAFTBandLimited.coeFn_ae_eq_saftBandLimitedContRep`,
  `Papers.arxiv_2510_09612.IsSAFTBandLimitedFun.eq_saftBandLimitedContRep_of_continuous`,
  `Papers.arxiv_2510_09612.IsSAFTBandLimited.hasSum_saftShannon_L2`,
  `Papers.arxiv_2510_09612.IsSAFTBandLimited.hasSum_saftShannon_pointwise`,
  `Papers.arxiv_2510_09612.IsSAFTBandLimitedFun.hasSum_shannon`,
  `Papers.arxiv_2510_09612.IsSAFTBandLimitedFun.eq_tsum_shannon`,
  `Papers.arxiv_2510_09612.not_saftShannon_with_pnT_typo`:
  canonical continuous SAFT band-limited representative, `L²` and pointwise Whittaker–Shannon
  sampling theorems in the SAFT domain (Theorem 2.5 with repaired `2 p n T` phase), and an
  explicit counterexample to the `p n T` typographical omission.
* `Papers.arxiv_2510_09612.saftAtomFun`, `Papers.arxiv_2510_09612.saftAtomLp`,
  `Papers.arxiv_2510_09612.coeFn_saftAtomLp`, `Papers.arxiv_2510_09612.sincScalingLp`,
  `Papers.arxiv_2510_09612.saftDyadicSpace`, `Papers.arxiv_2510_09612.saftDyadicSpace_mono`,
  `Papers.arxiv_2510_09612.mem_saftDyadicSpace_iff_saftDilate2Unscaled`,
  `Papers.arxiv_2510_09612.mem_saftDyadicSpace_iff_saftDilate2LIE`,
  `Papers.arxiv_2510_09612.saftDyadicHilbertBasis`,
  `Papers.arxiv_2510_09612.coe_saftDyadicHilbertBasis`,
  `Papers.arxiv_2510_09612.hasSum_saftDyadic_pointwise`, `Papers.arxiv_2510_09612.IsSAMRA`,
  `Papers.arxiv_2510_09612.isSAMRA_saftDyadicSpace`,
  `Papers.arxiv_2510_09612.saftAtomLp_fourier_zero`,
  `Papers.arxiv_2510_09612.saftDilate2Unscaled_fourier`:
  general SAFT chirp-dilated-translated atoms, dyadic band-limited subspaces, orthonormal
  sinc-chirp Hilbert bases, dyadic reconstruction expansions, the SAMRA predicate (Definition 3.1),
  non-vacuity verification on the dyadic sinc-chirp spaces, and classical MRA reduction
  (Remark 3.2).

## Source correspondence

Corresponds to `Vikash_Affine.tex`, Sections 2–3 (lines 278–482):
* `\label{S2L4}`, `\eqref{S2E6}` (lines 280–325): `saftAuxSignal`,
  `saftLIE_integrable_of_isSAFTBandLimited`, `saftAuxSignal_eq_bandLimitedContRep`,
  `continuous_saftAuxSignal`, `isBandLimited_saftAuxSignal`.
* `\label{S2T8}`, `\eqref{S2E8}` (lines 332–375): `saftBandLimitedContRep`,
  `IsSAFTBandLimited.hasSum_saftShannon_L2`, `IsSAFTBandLimited.hasSum_saftShannon_pointwise`,
  `IsSAFTBandLimitedFun.hasSum_shannon`, `IsSAFTBandLimitedFun.eq_tsum_shannon`,
  `not_saftShannon_with_pnT_typo`.
* `\eqref{S3E1}`–`\eqref{S3E3}` and dyadic spaces `\mathscr{V}_S^k` (lines 384–464):
  `saftAtomFun`, `saftAtomLp`, `sincScalingLp`, `saftDyadicSpace`, `saftDyadicSpace_mono`,
  `mem_saftDyadicSpace_iff_saftDilate2Unscaled`, `mem_saftDyadicSpace_iff_saftDilate2LIE`,
  `saftDyadicHilbertBasis`, `hasSum_saftDyadic_pointwise`.
* `\label{S3D1}` (lines 467–477): `IsSAMRA`, `isSAMRA_saftDyadicSpace`.
* `\label{S3R2}` (lines 479–481): `saftAtomLp_fourier_zero`, `saftDilate2Unscaled_fourier`.

## Formalization Notes

* Equation `\eqref{S2E8}` (line 335) writes `A(nT)^2 + pnT` inside the sample chirp exponential
  instead of `A(nT)^2 + 2pnT`, whereas the proof (lines 368 and 370) and the Section 3
  specializations (lines 390, 394, 422, 455) carry the factor `2`. The counterexample
  `not_saftShannon_with_pnT_typo` witnesses that the `p n T` formula fails on
  `SAFTParam.exampleOne` at `x = 1`, and the sampling theorems formalize the repaired `2 p n T`
  identity.
* Definition `\label{S3D1}`(d) (line 474) writes `f(n) \mathrm{sinc}(x - n)` in place of
  `\varphi(x - n)` (copied from the sinc specialization on line 394), while the subsequent
  general scaling-function development (lines 500, 584, 775, 785, 839) uses `\varphi(x - n)`.
  `IsSAMRA` uses the general scaling-function atom `saftAtomLp S φ 0 n`.
-/

public section
noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal FourierTransform InnerProductSpace

namespace Papers.arxiv_2510_09612

/-! ### Private helpers -/

private lemma lp_norm_sq_eq_integral_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

private lemma lt_abs_of_not_mem_Icc {Ω ζ : ℝ} (hζ : ζ ∉ Icc (-Ω) Ω) : Ω < |ζ| := by
  by_cases hΩ : 0 ≤ Ω
  · rw [mem_Icc, ← abs_le] at hζ
    exact lt_of_not_ge hζ
  · exact lt_of_lt_of_le (lt_of_not_ge hΩ) (abs_nonneg ζ)

private lemma coeFn_saftLIE_eq_chirp_bochner (S : SAFTParam)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(saftLIE S f) : ℝ → ℂ) =ᵐ[volume] fun ζ ↦
      lctPhaseFactor S.b *
        Complex.exp ((((S.d * ζ ^ 2 - 2 * ζ * (S.d * S.p - S.b * S.q) + S.d * S.p ^ 2) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        (((|S.b⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          (Lp.bochnerPlancherelEquiv ℝ ℂ ((saftChirpEquiv S).symm f)) (S.b⁻¹ * ζ)) := by
  have hf_eq : f = saftChirpEquiv S ((saftChirpEquiv S).symm f) :=
    ((saftChirpEquiv S).apply_symm_apply f).symm
  let g := Lp.bochnerPlancherelEquiv ℝ ℂ ((saftChirpEquiv S).symm f)
  let dg := Lp.dilateLinearIsometryEquiv ℝ ℂ S.b⁻¹ (inv_ne_zero S.b_ne_zero) g
  have hcomp : saftLIE S f = lctPhaseFactor S.b • saftPostChirpLIE S dg := by
    conv_lhs => rw [hf_eq]
    exact saftLIE_saftChirpEquiv S ((saftChirpEquiv S).symm f)
  rw [hcomp]
  filter_upwards [Lp.coeFn_smul (lctPhaseFactor S.b) (saftPostChirpLIE S dg),
    coeFn_quadLinChirpLIE (S.d / (2 * S.b)) (-(S.d * S.p - S.b * S.q) / S.b)
      (S.d * S.p ^ 2 / (2 * S.b)) dg,
    Lp.coeFn_dilateLinearIsometryEquiv S.b⁻¹ (inv_ne_zero S.b_ne_zero) g] with ζ h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, saftPostChirpLIE_def, h2, h3, Module.finrank_self,
    Nat.cast_one, Complex.real_smul, smul_eq_mul, ← mul_assoc]
  congr 2
  congr 2
  congr 1
  have hb : S.b ≠ 0 := S.b_ne_zero
  field_simp [hb]
  ring

private lemma phase_mul_lctPhaseFactor_ne_zero (S : SAFTParam) (ζ : ℝ) :
    lctPhaseFactor S.b *
      Complex.exp ((((S.d * ζ ^ 2 - 2 * ζ * (S.d * S.p - S.b * S.q) + S.d * S.p ^ 2) /
        (2 * S.b) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  intro h0
  have h1 := norm_lctPhaseFactor S.b_ne_zero
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

private lemma hilbertBasis_map_subtype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {U V : Submodule ℂ E}
    (e : E ≃ₗᵢ[ℂ] E)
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

private lemma scale_hilbertBasis_bandLimited (Ω : ℝ) (hΩ : 0 < Ω) (u : ℤ → ℂ)
    (hu : ∀ n : ℤ, ‖u n‖ = 1) :
    ∃ b : HilbertBasis ℤ ℂ (Lp.bandLimitedSubspace ℝ ℂ Ω),
      ∀ n : ℤ, (b n : Lp ℂ 2 (volume : Measure ℝ)) = u n • sincSampleLp Ω hΩ n := by
  let v : ℤ → Lp.bandLimitedSubspace ℝ ℂ Ω := fun n ↦
    ⟨u n • sincSampleLp Ω hΩ n,
      Submodule.smul_mem _ (u n) (sincSampleLp_mem_bandLimitedSubspace hΩ n)⟩
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro m n
    rw [Submodule.coe_inner]
    change ⟪u m • sincSampleLp Ω hΩ m, u n • sincSampleLp Ω hΩ n⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp (orthonormal_sincSampleLp hΩ) m n]
    split_ifs with hmn
    · subst hmn
      rw [mul_one]
      change (starRingEnd ℂ) (u m) * u m = 1
      rw [mul_comm, Complex.mul_conj', hu m, Complex.ofReal_one, one_pow]
    · simp
  have hv_bot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have horth : ∀ n : ℤ, ⟪shannonHilbertBasis Ω hΩ n, f⟫_ℂ = 0 := fun n ↦ by
      have hmem : v n ∈ Submodule.span ℂ (Set.range v) := Submodule.subset_span ⟨n, rfl⟩
      have h0 : ⟪v n, f⟫_ℂ = 0 := (Submodule.mem_orthogonal _ f).mp hf _ hmem
      rw [Submodule.coe_inner] at h0
      change ⟪u n • sincSampleLp Ω hΩ n, (f : Lp ℂ 2 volume)⟫_ℂ = 0 at h0
      rw [inner_smul_left, mul_eq_zero] at h0
      have hu_ne : (starRingEnd ℂ) (u n) ≠ 0 := by
        intro hstar
        have hnorm := hu n
        have hu0 : u n = 0 := (map_eq_zero (starRingEnd ℂ)).mp hstar
        rw [hu0, norm_zero] at hnorm
        exact zero_ne_one hnorm
      rw [Submodule.coe_inner, coe_shannonHilbertBasis]
      exact h0.resolve_left hu_ne
    have hrepr0 : (shannonHilbertBasis Ω hΩ).repr f = 0 := by
      ext n
      rw [HilbertBasis.repr_apply_apply, horth n]
      rfl
    exact (shannonHilbertBasis Ω hΩ).repr.injective (by rw [map_zero]; exact hrepr0)
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_bot, fun n ↦ ?_⟩
  have h := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_bot) n
  exact congrArg Subtype.val h

/-! ### 1. SAFT Band-Limited Predicate, Subspaces, and Unitary Chirp Bridge -/

/-- An `L²` function `f : Lp ℂ 2 (volume : Measure ℝ)` is `Ω`-band-limited in the SAFT domain
associated with `S : SAFTParam` if `saftLIE S f` vanishes almost everywhere on `{ζ | Ω < |ζ|}`. -/
def IsSAFTBandLimited (S : SAFTParam) (Ω : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ᵐ ζ ∂volume, Ω < |ζ| → (saftLIE S f) ζ = 0

/-- Definitional unfolding of `IsSAFTBandLimited`. -/
theorem isSAFTBandLimited_def (S : SAFTParam) (Ω : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    IsSAFTBandLimited S Ω f = (∀ᵐ ζ ∂volume, Ω < |ζ| → (saftLIE S f) ζ = 0) := by
  unfold IsSAFTBandLimited; rfl

/-- Characterization of `IsSAFTBandLimited`. -/
@[simp, grind =]
theorem isSAFTBandLimited_iff {S : SAFTParam} {Ω : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)} :
    IsSAFTBandLimited S Ω f ↔ ∀ᵐ ζ ∂volume, Ω < |ζ| → (saftLIE S f) ζ = 0 := by
  unfold IsSAFTBandLimited; rfl

/-- SAFT band-limitedness is monotone in the bandwidth `Ω`. -/
theorem IsSAFTBandLimited.mono {S : SAFTParam} {Ω₁ Ω₂ : ℝ} (hΩ : Ω₁ ≤ Ω₂)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsSAFTBandLimited S Ω₁ f) :
    IsSAFTBandLimited S Ω₂ f :=
  Filter.Eventually.mono (isSAFTBandLimited_iff.mp hf) fun _ hζ hlt ↦
    hζ (lt_of_le_of_lt hΩ hlt)

/-- The zero `L²` function is SAFT band-limited for every `S` and `Ω`. -/
theorem isSAFTBandLimited_zero (S : SAFTParam) (Ω : ℝ) :
    IsSAFTBandLimited S Ω (0 : Lp ℂ 2 (volume : Measure ℝ)) := by
  rw [isSAFTBandLimited_iff, map_zero]
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ζ hζ _
  exact hζ

/-- SAFT band-limitedness is closed under addition. -/
theorem IsSAFTBandLimited.add {S : SAFTParam} {Ω : ℝ} {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsSAFTBandLimited S Ω f) (hg : IsSAFTBandLimited S Ω g) :
    IsSAFTBandLimited S Ω (f + g) := by
  rw [isSAFTBandLimited_iff, map_add]
  filter_upwards [isSAFTBandLimited_iff.mp hf, isSAFTBandLimited_iff.mp hg,
    Lp.coeFn_add (saftLIE S f) (saftLIE S g)] with ζ h1 h2 hadd hlt
  rw [hadd, Pi.add_apply, h1 hlt, h2 hlt, add_zero]

/-- SAFT band-limitedness is closed under negation. -/
theorem IsSAFTBandLimited.neg {S : SAFTParam} {Ω : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsSAFTBandLimited S Ω f) : IsSAFTBandLimited S Ω (-f) := by
  rw [isSAFTBandLimited_iff, map_neg]
  filter_upwards [isSAFTBandLimited_iff.mp hf, Lp.coeFn_neg (saftLIE S f)] with ζ h1 hneg hlt
  rw [hneg, Pi.neg_apply, h1 hlt, neg_zero]

/-- SAFT band-limitedness is closed under subtraction. -/
theorem IsSAFTBandLimited.sub {S : SAFTParam} {Ω : ℝ} {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsSAFTBandLimited S Ω f) (hg : IsSAFTBandLimited S Ω g) :
    IsSAFTBandLimited S Ω (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- SAFT band-limitedness is closed under complex scalar multiplication. -/
theorem IsSAFTBandLimited.smul {S : SAFTParam} {Ω : ℝ} (c : ℂ) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsSAFTBandLimited S Ω f) : IsSAFTBandLimited S Ω (c • f) := by
  rw [isSAFTBandLimited_iff, map_smul]
  filter_upwards [isSAFTBandLimited_iff.mp hf, Lp.coeFn_smul c (saftLIE S f)] with ζ h1 hsmul hlt
  rw [hsmul, Pi.smul_apply, h1 hlt, smul_zero]

/-- The complex linear subspace of `Ω`-SAFT-band-limited functions in `L²(ℝ, ℂ)`. -/
def saftBandLimitedSubspace (S : SAFTParam) (Ω : ℝ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) where
  carrier := {f | IsSAFTBandLimited S Ω f}
  add_mem' hf hg := hf.add hg
  zero_mem' := isSAFTBandLimited_zero S Ω
  smul_mem' c _ hf := hf.smul c

/-- Membership characterization for `saftBandLimitedSubspace`. -/
@[simp, grind =]
theorem mem_saftBandLimitedSubspace {S : SAFTParam} {Ω : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ saftBandLimitedSubspace S Ω ↔ IsSAFTBandLimited S Ω f := Iff.rfl

/-- `saftBandLimitedSubspace S` is monotone in the bandwidth `Ω`. -/
theorem saftBandLimitedSubspace_mono (S : SAFTParam) {Ω₁ Ω₂ : ℝ} (hΩ : Ω₁ ≤ Ω₂) :
    saftBandLimitedSubspace S Ω₁ ≤ saftBandLimitedSubspace S Ω₂ := fun _ hf ↦ hf.mono hΩ

/-- **Key unitary chirp bridge**: for `0 < S.b`, an `L²` function `f` is `Ω`-band-limited in the
SAFT domain if and only if `(saftChirpEquiv S).symm f` is `(Ω / S.b)`-band-limited in the
classical angular-frequency Fourier domain. -/
theorem isSAFTBandLimited_iff_isBandLimited (S : SAFTParam) (hB : 0 < S.b) (Ω : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    IsSAFTBandLimited S Ω f ↔ Lp.IsBandLimited (Ω / S.b) ((saftChirpEquiv S).symm f) := by
  rw [isSAFTBandLimited_iff, Lp.isBandLimited_iff]
  have hb_inv_pos : 0 < |S.b⁻¹| ^ ((1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (abs_pos.mpr (inv_ne_zero S.b_ne_zero)) _
  have hb_inv_c : (((|S.b⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hb_inv_pos.ne'
  constructor
  · intro hf
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) S.b_ne_zero
    filter_upwards [hqmp.ae hf, hqmp.ae (coeFn_saftLIE_eq_chirp_bochner S f)] with ξ h1 h2 hlt
    simp only [smul_eq_mul] at h1 h2
    have hΩlt : Ω < |S.b * ξ| := by
      rw [abs_mul, abs_of_pos hB]
      rw [Real.norm_eq_abs, div_lt_iff₀ hB] at hlt
      linarith
    have h0 := h1 hΩlt
    rw [h2, mul_eq_zero] at h0
    have h0' := h0.resolve_left (phase_mul_lctPhaseFactor_ne_zero S (S.b * ξ))
    rw [mul_eq_zero] at h0'
    have h0'' := h0'.resolve_left hb_inv_c
    rwa [inv_mul_cancel_left₀ S.b_ne_zero] at h0''
  · intro hf
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero S.b_ne_zero)
    filter_upwards [hqmp.ae hf, coeFn_saftLIE_eq_chirp_bochner S f] with ζ h1 h2 hlt
    simp only [smul_eq_mul] at h1
    rw [h2]
    have hξlt : Ω / S.b < ‖S.b⁻¹ * ζ‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hB, inv_mul_eq_div]
      exact div_lt_div_of_pos_right hlt hB
    rw [h1 hξlt, mul_zero, mul_zero]

/-- `saftChirpEquiv S` maps `Lp.bandLimitedSubspace ℝ ℂ (Ω / S.b)` onto
`saftBandLimitedSubspace S Ω` for `0 < S.b`. -/
theorem saftChirpEquiv_mem_saftBandLimitedSubspace_iff (S : SAFTParam) (hB : 0 < S.b) (Ω : ℝ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    saftChirpEquiv S g ∈ saftBandLimitedSubspace S Ω ↔
      g ∈ Lp.bandLimitedSubspace ℝ ℂ (Ω / S.b) := by
  rw [mem_saftBandLimitedSubspace, Lp.mem_bandLimitedSubspace,
    isSAFTBandLimited_iff_isBandLimited S hB Ω, LinearIsometryEquiv.symm_apply_apply]

/-- The SAFT band-limited subspace `saftBandLimitedSubspace S Ω` is closed in `L²(ℝ, ℂ)`. -/
theorem isClosed_saftBandLimitedSubspace (S : SAFTParam) (Ω : ℝ) :
    IsClosed (saftBandLimitedSubspace S Ω : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  set A : Set ℝ := {ζ : ℝ | Ω < |ζ|}
  have hA : MeasurableSet A := (isOpen_lt continuous_const continuous_abs).measurableSet
  set fHat : Lp ℂ 2 (volume : Measure ℝ) := saftLIE S f
  have hint_le : ∫ ζ in A, ‖fHat ζ‖ ^ 2 ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    set ε : ℝ := Real.sqrt δ
    have hε : 0 < ε := Real.sqrt_pos.mpr hδ
    obtain ⟨g, hg_mem, hdist⟩ := Metric.mem_closure_iff.mp hf ε hε
    set gHat : Lp ℂ 2 (volume : Measure ℝ) := saftLIE S g
    have hfg_ae : ∀ᵐ ζ ∂(volume.restrict A), ‖fHat ζ‖ ^ 2 = ‖(fHat - gHat) ζ‖ ^ 2 := by
      rw [ae_restrict_iff' hA]
      have hg_bl : ∀ᵐ ζ ∂volume, Ω < |ζ| → gHat ζ = 0 :=
        isSAFTBandLimited_iff.mp (mem_saftBandLimitedSubspace.mp hg_mem)
      filter_upwards [hg_bl, Lp.coeFn_sub fHat gHat] with ζ hζg hsub hζA
      rw [hsub, Pi.sub_apply, hζg hζA, sub_zero]
    have h1 : ∫ ζ in A, ‖fHat ζ‖ ^ 2 = ∫ ζ in A, ‖(fHat - gHat) ζ‖ ^ 2 :=
      integral_congr_ae hfg_ae
    have h2 : ∫ ζ in A, ‖(fHat - gHat) ζ‖ ^ 2 ≤ ∫ ζ : ℝ, ‖(fHat - gHat) ζ‖ ^ 2 :=
      setIntegral_le_integral (Lp.memLp (fHat - gHat)).norm.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)
    have h3 : ∫ ζ : ℝ, ‖(fHat - gHat) ζ‖ ^ 2 = ‖f - g‖ ^ 2 := by
      rw [← lp_norm_sq_eq_integral_norm_sq (fHat - gHat),
        show fHat - gHat = saftLIE S (f - g) from (map_sub _ f g).symm, norm_saftLIE]
    have h4 : ‖f - g‖ ^ 2 ≤ δ := by
      have hnorm : ‖f - g‖ < ε := by simpa [dist_eq_norm] using hdist
      calc ‖f - g‖ ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith [norm_nonneg (f - g)]) hnorm.le
        _ = δ := Real.sq_sqrt hδ.le
    linarith
  have hint_eq : ∫ ζ in A, ‖fHat ζ‖ ^ 2 = 0 :=
    le_antisymm hint_le (integral_nonneg fun _ ↦ sq_nonneg _)
  have hzero_on : (fun ζ : ℝ ↦ ‖fHat ζ‖ ^ 2) =ᵐ[volume.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (Lp.memLp fHat).norm.integrable_sq.integrableOn).mp hint_eq
  rw [SetLike.mem_coe, mem_saftBandLimitedSubspace, isSAFTBandLimited_iff]
  filter_upwards [(ae_restrict_iff' hA).mp hzero_on] with ζ hζ hlt
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hζ hlt))

/-- The SAFT band-limited subspace `saftBandLimitedSubspace S Ω` is a complete Hilbert space. -/
instance completeSpace_saftBandLimitedSubspace (S : SAFTParam) (Ω : ℝ) :
    CompleteSpace (saftBandLimitedSubspace S Ω) :=
  (isClosed_saftBandLimitedSubspace S Ω).completeSpace_coe

/-- Function-level SAFT band-limited predicate: `f : ℝ → ℂ` belongs to `L²(ℝ, ℂ)` and its `L²`
class satisfies `IsSAFTBandLimited S Ω`. -/
def IsSAFTBandLimitedFun (S : SAFTParam) (Ω : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ hf : MemLp f 2 volume, IsSAFTBandLimited S Ω (hf.toLp f)

/-- Definitional unfolding of `IsSAFTBandLimitedFun`. -/
theorem isSAFTBandLimitedFun_def (S : SAFTParam) (Ω : ℝ) (f : ℝ → ℂ) :
    IsSAFTBandLimitedFun S Ω f = (∃ hf : MemLp f 2 volume, IsSAFTBandLimited S Ω (hf.toLp f)) := by
  unfold IsSAFTBandLimitedFun; rfl

/-- Every function-level SAFT band-limited function belongs to `L²(ℝ, ℂ)`. -/
theorem IsSAFTBandLimitedFun.memLp_two {S : SAFTParam} {Ω : ℝ} {f : ℝ → ℂ}
    (hf : IsSAFTBandLimitedFun S Ω f) : MemLp f 2 volume :=
  hf.1

/-- Passing from `IsSAFTBandLimitedFun S Ω f` to `IsSAFTBandLimited S Ω (hf.memLp_two.toLp f)`. -/
theorem IsSAFTBandLimitedFun.lp_isSAFTBandLimited {S : SAFTParam} {Ω : ℝ} {f : ℝ → ℂ}
    (hf : IsSAFTBandLimitedFun S Ω f) : IsSAFTBandLimited S Ω (hf.memLp_two.toLp f) :=
  hf.2

/-- Characterization of `IsSAFTBandLimitedFun S Ω f` given `MemLp f 2 volume`. -/
theorem isSAFTBandLimitedFun_iff_lp {S : SAFTParam} {Ω : ℝ} {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) :
    IsSAFTBandLimitedFun S Ω f ↔ IsSAFTBandLimited S Ω (hf.toLp f) :=
  ⟨fun ⟨hf', h'⟩ ↦ by
    rwa [show hf.toLp f = hf'.toLp f from Lp.ext (hf.coeFn_toLp.trans hf'.coeFn_toLp.symm)],
    fun h ↦ ⟨hf, h⟩⟩

/-- On `L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`, `IsSAFTBandLimitedFun S Ω f` holds iff the pointwise SAFT integral
`saftIntegral S f` vanishes almost everywhere on `{ζ | Ω < |ζ|}`. -/
theorem isSAFTBandLimitedFun_iff_saftIntegral {S : SAFTParam} {Ω : ℝ} {f : ℝ → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    IsSAFTBandLimitedFun S Ω f ↔ ∀ᵐ ζ ∂volume, Ω < |ζ| → saftIntegral S f ζ = 0 := by
  rw [isSAFTBandLimitedFun_iff_lp hf₂, isSAFTBandLimited_iff]
  have hcoe := coeFn_saftLIE_toLp S hf₁ hf₂
  exact ⟨fun h ↦ by filter_upwards [h, hcoe] with ζ h1 h2 hlt; exact h2 ▸ h1 hlt,
    fun h ↦ by filter_upwards [h, hcoe] with ζ h1 h2 hlt; exact h2.symm ▸ h1 hlt⟩

/-! ### 2. Lemma 2.4: Auxiliary Signal `g(x)` and Classical Band-Limiting -/

/-- The auxiliary signal `g(x)` of Eq. `\eqref{S2E6}` associated with `f ∈ L²(ℝ, ℂ)`:
`g(x) = ∫ ζ, (saftLIE S f) ζ * exp (-i / (2 B) * (-2 x ζ - 2 ζ (D p - B q) + D ζ²))`. -/
def saftAuxSignal (S : SAFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) : ℂ :=
  ∫ ζ : ℝ, (saftLIE S f) ζ *
    Complex.exp (-(((-2 * x * ζ - 2 * ζ * (S.d * S.p - S.b * S.q) + S.d * ζ ^ 2) /
      (2 * S.b) : ℝ) : ℂ) * Complex.I)

/-- Definitional unfolding of `saftAuxSignal`. -/
theorem saftAuxSignal_def (S : SAFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    saftAuxSignal S f x =
      ∫ ζ : ℝ, (saftLIE S f) ζ *
        Complex.exp (-(((-2 * x * ζ - 2 * ζ * (S.d * S.p - S.b * S.q) + S.d * ζ ^ 2) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) := by
  unfold saftAuxSignal; rfl

/-- Evaluation formula for `saftAuxSignal`. -/
@[simp, grind =]
theorem saftAuxSignal_apply (S : SAFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    saftAuxSignal S f x =
      ∫ ζ : ℝ, (saftLIE S f) ζ *
        Complex.exp (-(((-2 * x * ζ - 2 * ζ * (S.d * S.p - S.b * S.q) + S.d * ζ ^ 2) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) := by
  unfold saftAuxSignal; rfl

/-- Every SAFT band-limited `L²` function has an integrable SAFT spectrum `saftLIE S f`. -/
theorem saftLIE_integrable_of_isSAFTBandLimited {S : SAFTParam} {Ω : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsSAFTBandLimited S Ω f) :
    Integrable (saftLIE S f : ℝ → ℂ) volume := by
  have : Fact (volume (Icc (-Ω) Ω) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hintOn : IntegrableOn (saftLIE S f : ℝ → ℂ) (Icc (-Ω) Ω) volume :=
    ((Lp.memLp (saftLIE S f)).restrict (Icc (-Ω) Ω)).integrable one_le_two
  refine (hintOn.integrable_indicator measurableSet_Icc).congr ?_
  filter_upwards [isSAFTBandLimited_iff.mp hf] with ζ hζ
  by_cases hmem : ζ ∈ Icc (-Ω) Ω
  · exact Set.indicator_of_mem hmem _
  · rw [Set.indicator_of_notMem hmem]
    exact (hζ (lt_abs_of_not_mem_Icc hmem)).symm

/-- Exact relation between the auxiliary signal `saftAuxSignal S f` and the classical canonical
continuous representative `bandLimitedContRep (Ω / S.b) ((saftChirpEquiv S).symm f)` for
`0 < S.b` and `hf : IsSAFTBandLimited S Ω f`. -/
theorem saftAuxSignal_eq_bandLimitedContRep {S : SAFTParam} (hB : 0 < S.b) {Ω : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsSAFTBandLimited S Ω f) (x : ℝ) :
    saftAuxSignal S f x =
      (lctPhaseFactor S.b *
        Complex.exp (((S.d * S.p ^ 2 / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        ((Real.sqrt (2 * Real.pi * S.b) : ℝ) : ℂ)) *
        bandLimitedContRep (Ω / S.b) ((saftChirpEquiv S).symm f) x := by
  set fHat := Lp.bochnerPlancherelEquiv ℝ ℂ ((saftChirpEquiv S).symm f)
  have hbl_fHat : Lp.IsBandLimited (Ω / S.b) ((saftChirpEquiv S).symm f) :=
    (isSAFTBandLimited_iff_isBandLimited S hB Ω f).mp hf
  have hcongr : saftAuxSignal S f x =
      (lctPhaseFactor S.b *
        Complex.exp (((S.d * S.p ^ 2 / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        (((|S.b⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ))) *
        ∫ ζ : ℝ, Complex.exp (((S.b⁻¹ * ζ * x : ℝ) : ℂ) * Complex.I) * fHat (S.b⁻¹ * ζ) := by
    rw [saftAuxSignal_apply, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_saftLIE_eq_chirp_bochner S f] with ζ hζ
    rw [hζ]
    have hexp_cancel :
        Complex.exp ((((S.d * ζ ^ 2 - 2 * ζ * (S.d * S.p - S.b * S.q) + S.d * S.p ^ 2) /
            (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((-2 * x * ζ - 2 * ζ * (S.d * S.p - S.b * S.q) + S.d * ζ ^ 2) /
            (2 * S.b) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((S.d * S.p ^ 2 / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((S.b⁻¹ * ζ * x : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul]
      congr 2
      have hb : (S.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.b_ne_zero
      push_cast
      field_simp [hb]
      ring
    calc
      lctPhaseFactor S.b *
          Complex.exp ((((S.d * ζ ^ 2 - 2 * ζ * (S.d * S.p - S.b * S.q) + S.d * S.p ^ 2) /
              (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          (((|S.b⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * fHat (S.b⁻¹ * ζ)) *
          Complex.exp (-(((-2 * x * ζ - 2 * ζ * (S.d * S.p - S.b * S.q) + S.d * ζ ^ 2) /
              (2 * S.b) : ℝ) : ℂ) * Complex.I)
        = lctPhaseFactor S.b * (((|S.b⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) * fHat (S.b⁻¹ * ζ) *
            (Complex.exp ((((S.d * ζ ^ 2 - 2 * ζ * (S.d * S.p - S.b * S.q) + S.d * S.p ^ 2) /
                (2 * S.b) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(((-2 * x * ζ - 2 * ζ * (S.d * S.p - S.b * S.q) + S.d * ζ ^ 2) /
                (2 * S.b) : ℝ) : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [hexp_cancel]; ring
  have hchg : (∫ ζ : ℝ, Complex.exp (((S.b⁻¹ * ζ * x : ℝ) : ℂ) * Complex.I) * fHat (S.b⁻¹ * ζ)) =
      ((S.b : ℝ) : ℂ) *
        ∫ ξ in Icc (-(Ω / S.b)) (Ω / S.b),
          Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) * fHat ξ := by
    have hmul := Measure.integral_comp_mul_left
      (fun ξ : ℝ ↦ Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) * fHat ξ) S.b⁻¹
    rw [inv_inv, abs_of_pos hB, Complex.real_smul] at hmul
    rw [hmul]
    congr 1
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [Lp.isBandLimited_iff.mp hbl_fHat] with ξ hξ
    by_cases hmem : ξ ∈ Icc (-(Ω / S.b)) (Ω / S.b)
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      have hlt : Ω / S.b < ‖ξ‖ := by
        rw [Real.norm_eq_abs]; exact lt_abs_of_not_mem_Icc hmem
      rw [hξ hlt, mul_zero]
  rw [hcongr, hchg, bandLimitedContRep_apply, Complex.real_smul]
  have hconst : (|S.b⁻¹| ^ ((1 : ℝ) / 2)) * S.b =
      Real.sqrt (2 * Real.pi * S.b) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
    rw [abs_inv, abs_of_pos hB, Real.inv_rpow hB.le, ← Real.sqrt_eq_rpow,
      show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity)]
    have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hBs : Real.sqrt S.b ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
    have hsq : Real.sqrt S.b * Real.sqrt S.b = S.b := Real.mul_self_sqrt hB.le
    field_simp [h2pi, hBs]
    nlinarith
  have hconst_c : (((|S.b⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) * ((S.b : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi * S.b) : ℝ) : ℂ) * (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
    exact_mod_cast hconst
  calc
    lctPhaseFactor S.b * Complex.exp (((S.d * S.p ^ 2 / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        (((|S.b⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) *
        (((S.b : ℝ) : ℂ) *
          ∫ ξ in Icc (-(Ω / S.b)) (Ω / S.b),
            Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) * fHat ξ)
      = lctPhaseFactor S.b * Complex.exp (((S.d * S.p ^ 2 / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          ((((|S.b⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) * ((S.b : ℝ) : ℂ)) *
          ∫ ξ in Icc (-(Ω / S.b)) (Ω / S.b),
            Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) * fHat ξ := by ring
    _ = _ := by rw [hconst_c]; ring

/-- Continuity of the auxiliary signal `saftAuxSignal S f` whenever `0 < S.b` and `f` is SAFT
band-limited (Lemma 2.4). -/
theorem continuous_saftAuxSignal {S : SAFTParam} (hB : 0 < S.b) {Ω : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsSAFTBandLimited S Ω f) :
    Continuous (saftAuxSignal S f) := by
  have heq : saftAuxSignal S f = fun x ↦
      (lctPhaseFactor S.b *
        Complex.exp (((S.d * S.p ^ 2 / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        ((Real.sqrt (2 * Real.pi * S.b) : ℝ) : ℂ)) *
        bandLimitedContRep (Ω / S.b) ((saftChirpEquiv S).symm f) x :=
    funext (saftAuxSignal_eq_bandLimitedContRep hB hf)
  rw [heq]
  exact continuous_const.mul (continuous_bandLimitedContRep (Ω / S.b) ((saftChirpEquiv S).symm f))

/-- **Lemma 2.4**: if `0 < S.b` and `f ∈ L²(ℝ, ℂ)` is `Ω`-band-limited in the
SAFT domain, then `saftAuxSignal S f` is `(Ω / S.b)`-band-limited in the classical angular
Fourier domain. -/
theorem isBandLimited_saftAuxSignal {S : SAFTParam} (hB : 0 < S.b) {Ω : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsSAFTBandLimited S Ω f) :
    IsBandLimited (Ω / S.b) (saftAuxSignal S f) := by
  have hbl : Lp.IsBandLimited (Ω / S.b) ((saftChirpEquiv S).symm f) :=
    (isSAFTBandLimited_iff_isBandLimited S hB Ω f).mp hf
  have hbl_rep : IsBandLimited (Ω / S.b)
      (bandLimitedContRep (Ω / S.b) ((saftChirpEquiv S).symm f)) :=
    hbl.isBandLimited_coeFn.of_ae_eq hbl.coeFn_ae_eq_bandLimitedContRep
  have heq : saftAuxSignal S f =
      (lctPhaseFactor S.b *
        Complex.exp (((S.d * S.p ^ 2 / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        ((Real.sqrt (2 * Real.pi * S.b) : ℝ) : ℂ)) •
        bandLimitedContRep (Ω / S.b) ((saftChirpEquiv S).symm f) :=
    funext fun x ↦ saftAuxSignal_eq_bandLimitedContRep hB hf x
  rw [heq]
  exact hbl_rep.smul _

/-! ### 3. Theorem 2.5: SAFT Shannon Sampling Theorem and `p n T` Erratum -/

/-- Canonical continuous representative of an `Ω`-SAFT-band-limited `L²` function:
`x ↦ exp (-i (A x² + 2 x p) / (2 B)) * bandLimitedContRep (Ω / B) ((saftChirpEquiv S).symm f) x`. -/
def saftBandLimitedContRep (S : SAFTParam) (Ω : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) : ℂ :=
  Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
    bandLimitedContRep (Ω / S.b) ((saftChirpEquiv S).symm f) x

/-- Definitional unfolding of `saftBandLimitedContRep`. -/
theorem saftBandLimitedContRep_def (S : SAFTParam) (Ω : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    saftBandLimitedContRep S Ω f x =
      Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        bandLimitedContRep (Ω / S.b) ((saftChirpEquiv S).symm f) x := by
  unfold saftBandLimitedContRep; rfl

/-- Evaluation formula for `saftBandLimitedContRep`. -/
@[simp, grind =]
theorem saftBandLimitedContRep_apply (S : SAFTParam) (Ω : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    saftBandLimitedContRep S Ω f x =
      Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        bandLimitedContRep (Ω / S.b) ((saftChirpEquiv S).symm f) x := by
  unfold saftBandLimitedContRep; rfl

/-- `saftBandLimitedContRep S Ω f` is continuous on `ℝ`. -/
theorem continuous_saftBandLimitedContRep (S : SAFTParam) (Ω : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : Continuous (saftBandLimitedContRep S Ω f) := by
  unfold saftBandLimitedContRep
  have hchirp : Continuous (fun x : ℝ ↦
      Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  exact hchirp.mul (continuous_bandLimitedContRep (Ω / S.b) ((saftChirpEquiv S).symm f))

/-- Every `Ω`-SAFT-band-limited `L²` function (`0 < S.b`) agrees almost everywhere on `ℝ` with its
canonical continuous representative `saftBandLimitedContRep S Ω f`. -/
theorem IsSAFTBandLimited.coeFn_ae_eq_saftBandLimitedContRep {S : SAFTParam} (hB : 0 < S.b)
    {Ω : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsSAFTBandLimited S Ω f) :
    (f : ℝ → ℂ) =ᵐ[volume] saftBandLimitedContRep S Ω f := by
  have hbl : Lp.IsBandLimited (Ω / S.b) ((saftChirpEquiv S).symm f) :=
    (isSAFTBandLimited_iff_isBandLimited S hB Ω f).mp hf
  have hf_eq : f = saftChirpEquiv S ((saftChirpEquiv S).symm f) :=
    ((saftChirpEquiv S).apply_symm_apply f).symm
  filter_upwards [coeFn_saftChirpEquiv S ((saftChirpEquiv S).symm f),
    hbl.coeFn_ae_eq_bandLimitedContRep] with x h1 h2
  rw [saftBandLimitedContRep_apply, ← h2]
  conv_lhs => rw [hf_eq]
  exact h1

/-- Every continuous `Ω`-SAFT-band-limited function (`0 < S.b`) coincides everywhere on `ℝ` with
`saftBandLimitedContRep S Ω (hf.memLp_two.toLp f)`. -/
theorem IsSAFTBandLimitedFun.eq_saftBandLimitedContRep_of_continuous {S : SAFTParam}
    (hB : 0 < S.b) {Ω : ℝ} {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf : IsSAFTBandLimitedFun S Ω f) (x : ℝ) :
    f x = saftBandLimitedContRep S Ω (hf.memLp_two.toLp f) x := by
  have hae : f =ᵐ[volume] saftBandLimitedContRep S Ω (hf.memLp_two.toLp f) :=
    hf.memLp_two.coeFn_toLp.symm.trans
      (hf.lp_isSAFTBandLimited.coeFn_ae_eq_saftBandLimitedContRep hB)
  exact congrFun ((hf_cont.ae_eq_iff_eq volume
    (continuous_saftBandLimitedContRep S Ω _)).mp hae) x

/-- **`L²` SAFT Whittaker–Shannon sampling expansion** (Theorem 2.5, `L²` form with repaired
`2 p n T` sample phase): for `0 < S.b`, `0 < Ω`, and `T = S.b * π / Ω`, every `Ω`-SAFT-band-limited
`f ∈ L²(ℝ, ℂ)` expands unconditionally in `L²(ℝ, ℂ)`. -/
theorem IsSAFTBandLimited.hasSum_saftShannon_L2 {S : SAFTParam} (hB : 0 < S.b) {Ω : ℝ}
    (hΩ : 0 < Ω) {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsSAFTBandLimited S Ω f) :
    let T : ℝ := S.b * Real.pi / Ω
    HasSum
      (fun n : ℤ ↦
        (((Real.sqrt T : ℝ) : ℂ) * saftBandLimitedContRep S Ω f ((n : ℝ) * T) *
          Complex.exp ((((S.a * ((n : ℝ) * T) ^ 2 + 2 * S.p * ((n : ℝ) * T)) /
            (2 * S.b) : ℝ) : ℂ) * Complex.I)) •
          saftChirpEquiv S (sincSampleLp (Ω / S.b) (div_pos hΩ hB) n))
      f := by
  intro T
  have hΩB : 0 < Ω / S.b := div_pos hΩ hB
  have hbl : Lp.IsBandLimited (Ω / S.b) ((saftChirpEquiv S).symm f) :=
    (isSAFTBandLimited_iff_isBandLimited S hB Ω f).mp hf
  have hclassical := (saftChirpEquiv S).toContinuousLinearEquiv.toContinuousLinearMap.hasSum
    (hbl.hasSum_shannon_L2 hΩB)
  rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply] at hclassical
  have hpi_div : Real.pi / (Ω / S.b) = T := by
    dsimp only [T]; field_simp [hB.ne', hΩ.ne']
  refine hclassical.congr_fun fun n ↦ ?_
  simp only [map_smul]
  congr 1
  have hnT : (n : ℝ) * Real.pi / (Ω / S.b) = (n : ℝ) * T := by
    dsimp only [T]; field_simp [hB.ne', hΩ.ne']
  rw [hpi_div, hnT, saftBandLimitedContRep_apply]
  have hcancel :
      Complex.exp (-(((S.a * ((n : ℝ) * T) ^ 2 + 2 * ((n : ℝ) * T) * S.p) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((S.a * ((n : ℝ) * T) ^ 2 + 2 * S.p * ((n : ℝ) * T)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have hzero :
        -(((S.a * ((n : ℝ) * T) ^ 2 + 2 * ((n : ℝ) * T) * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I +
          (((S.a * ((n : ℝ) * T) ^ 2 + 2 * S.p * ((n : ℝ) * T)) /
            (2 * S.b) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [hzero, Complex.exp_zero]
  symm
  calc
    ((Real.sqrt T : ℝ) : ℂ) *
        bandLimitedContRep (Ω / S.b) ((saftChirpEquiv S).symm f) ((n : ℝ) * T)
      = ((Real.sqrt T : ℝ) : ℂ) *
          bandLimitedContRep (Ω / S.b) ((saftChirpEquiv S).symm f) ((n : ℝ) * T) * 1 := by ring
    _ = ((Real.sqrt T : ℝ) : ℂ) *
          bandLimitedContRep (Ω / S.b) ((saftChirpEquiv S).symm f) ((n : ℝ) * T) *
          (Complex.exp (-(((S.a * ((n : ℝ) * T) ^ 2 + 2 * ((n : ℝ) * T) * S.p) /
              (2 * S.b) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((((S.a * ((n : ℝ) * T) ^ 2 + 2 * S.p * ((n : ℝ) * T)) /
              (2 * S.b) : ℝ) : ℂ) * Complex.I)) := by rw [hcancel]
    _ = _ := by ring

/-- **Pointwise SAFT Whittaker–Shannon sampling expansion** (Theorem 2.5, canonical representative
form with repaired `2 p n T` phase): for `0 < S.b`, `0 < Ω`, and `T = S.b * π / Ω`, the canonical
continuous representative `saftBandLimitedContRep S Ω f` expands unconditionally at every `x ∈ ℝ`.
Note that `Real.sinc (Ω * (x - n * T) / S.b)` equals the normalized sinc
`\mathrm{sinc}(\Omega_S (x - n T) / (B \pi))`. -/
theorem IsSAFTBandLimited.hasSum_saftShannon_pointwise {S : SAFTParam} (hB : 0 < S.b) {Ω : ℝ}
    (hΩ : 0 < Ω) {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsSAFTBandLimited S Ω f) (x : ℝ) :
    let T : ℝ := S.b * Real.pi / Ω
    HasSum
      (fun n : ℤ ↦
        Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          saftBandLimitedContRep S Ω f ((n : ℝ) * T) *
          Complex.exp ((((S.a * ((n : ℝ) * T) ^ 2 + 2 * S.p * ((n : ℝ) * T)) /
            (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          ((Real.sinc (Ω * (x - (n : ℝ) * T) / S.b) : ℝ) : ℂ))
      (saftBandLimitedContRep S Ω f x) := by
  intro T
  have hΩB : 0 < Ω / S.b := div_pos hΩ hB
  have hbl : Lp.IsBandLimited (Ω / S.b) ((saftChirpEquiv S).symm f) :=
    (isSAFTBandLimited_iff_isBandLimited S hB Ω f).mp hf
  have hpt := (hbl.hasSum_shannon_pointwise hΩB x).mul_left
    (Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I))
  rw [← saftBandLimitedContRep_apply] at hpt
  refine hpt.congr_fun fun n ↦ ?_
  have hnT : (n : ℝ) * Real.pi / (Ω / S.b) = (n : ℝ) * T := by
    dsimp only [T]; field_simp [hB.ne', hΩ.ne']
  have hsinc_arg : Ω / S.b * x - (n : ℝ) * Real.pi = Ω * (x - (n : ℝ) * T) / S.b := by
    dsimp only [T]; field_simp [hB.ne', hΩ.ne']
  rw [hnT, hsinc_arg, saftBandLimitedContRep_apply]
  have hcancel :
      Complex.exp (-(((S.a * ((n : ℝ) * T) ^ 2 + 2 * ((n : ℝ) * T) * S.p) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((S.a * ((n : ℝ) * T) ^ 2 + 2 * S.p * ((n : ℝ) * T)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have hzero :
        -(((S.a * ((n : ℝ) * T) ^ 2 + 2 * ((n : ℝ) * T) * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I +
          (((S.a * ((n : ℝ) * T) ^ 2 + 2 * S.p * ((n : ℝ) * T)) /
            (2 * S.b) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [hzero, Complex.exp_zero]
  symm
  calc
    Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        (bandLimitedContRep (Ω / S.b) ((saftChirpEquiv S).symm f) ((n : ℝ) * T) *
          ((Real.sinc (Ω * (x - (n : ℝ) * T) / S.b) : ℝ) : ℂ))
      = Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          bandLimitedContRep (Ω / S.b) ((saftChirpEquiv S).symm f) ((n : ℝ) * T) *
          1 * ((Real.sinc (Ω * (x - (n : ℝ) * T) / S.b) : ℝ) : ℂ) := by ring
    _ = Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          bandLimitedContRep (Ω / S.b) ((saftChirpEquiv S).symm f) ((n : ℝ) * T) *
          (Complex.exp (-(((S.a * ((n : ℝ) * T) ^ 2 + 2 * ((n : ℝ) * T) * S.p) /
              (2 * S.b) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((((S.a * ((n : ℝ) * T) ^ 2 + 2 * S.p * ((n : ℝ) * T)) /
              (2 * S.b) : ℝ) : ℂ) * Complex.I)) *
          ((Real.sinc (Ω * (x - (n : ℝ) * T) / S.b) : ℝ) : ℂ) := by rw [hcancel]
    _ = _ := by ring

/-- **Theorem 2.5 (`\label{S2T8}`, `HasSum` form, repaired `2 p n T` phase)**: for `0 < S.b`,
`0 < Ω`, and `T = S.b * π / Ω`, every continuous `Ω`-SAFT-band-limited function `f : ℝ → ℂ`
admits the unconditional SAFT Whittaker–Shannon sampling expansion at every `x ∈ ℝ`. -/
theorem IsSAFTBandLimitedFun.hasSum_shannon {S : SAFTParam} (hB : 0 < S.b) {Ω : ℝ} (hΩ : 0 < Ω)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf : IsSAFTBandLimitedFun S Ω f) (x : ℝ) :
    let T : ℝ := S.b * Real.pi / Ω
    HasSum
      (fun n : ℤ ↦
        Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          f ((n : ℝ) * T) *
          Complex.exp ((((S.a * ((n : ℝ) * T) ^ 2 + 2 * S.p * ((n : ℝ) * T)) /
            (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          ((Real.sinc (Ω * (x - (n : ℝ) * T) / S.b) : ℝ) : ℂ))
      (f x) := by
  intro T
  have h := hf.lp_isSAFTBandLimited.hasSum_saftShannon_pointwise hB hΩ x
  rw [← hf.eq_saftBandLimitedContRep_of_continuous hB hf_cont x] at h
  refine h.congr_fun fun n ↦ ?_
  rw [← hf.eq_saftBandLimitedContRep_of_continuous hB hf_cont ((n : ℝ) * T)]

/-- **Theorem 2.5 (`\label{S2T8}`, `tsum` form, repaired `2 p n T` phase)**: for `0 < S.b`,
`0 < Ω`, and `T = S.b * π / Ω`, every continuous `Ω`-SAFT-band-limited function `f : ℝ → ℂ`
equals the `tsum` of its SAFT Shannon sampling series at every `x ∈ ℝ`. -/
theorem IsSAFTBandLimitedFun.eq_tsum_shannon {S : SAFTParam} (hB : 0 < S.b) {Ω : ℝ} (hΩ : 0 < Ω)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf : IsSAFTBandLimitedFun S Ω f) (x : ℝ) :
    let T : ℝ := S.b * Real.pi / Ω
    f x = ∑' n : ℤ,
      Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        f ((n : ℝ) * T) *
        Complex.exp ((((S.a * ((n : ℝ) * T) ^ 2 + 2 * S.p * ((n : ℝ) * T)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        ((Real.sinc (Ω * (x - (n : ℝ) * T) / S.b) : ℝ) : ℂ) :=
  (hf.hasSum_shannon hB hΩ hf_cont x).tsum_eq.symm

/-- **Erratum counterexample for the `p n T` typo in Eq. `\eqref{S2E8}`**: replacing
`2 * S.p * (n * T)` by `S.p * (n * T)` inside the sample chirp of Theorem 2.5 fails even on
`S = SAFTParam.exampleOne`, `Ω = π` (`T = 1`), for the continuous SAFT-band-limited function
`x ↦ exp (-i (x² + 4 x) / 2) * sinc (π (x - 1))` at `x = 1`. -/
theorem not_saftShannon_with_pnT_typo :
    ¬ ∀ (S : SAFTParam) (_ : 0 < S.b) (Ω : ℝ) (_ : 0 < Ω) (f : ℝ → ℂ),
      Continuous f → IsSAFTBandLimitedFun S Ω f → ∀ x : ℝ,
        let T : ℝ := S.b * Real.pi / Ω
        f x = ∑' n : ℤ,
          Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
            f ((n : ℝ) * T) *
            Complex.exp ((((S.a * ((n : ℝ) * T) ^ 2 + S.p * ((n : ℝ) * T)) /
              (2 * S.b) : ℝ) : ℂ) * Complex.I) *
            ((Real.sinc (Ω * (x - (n : ℝ) * T) / S.b) : ℝ) : ℂ) := by
  intro hfor
  let S : SAFTParam := SAFTParam.exampleOne
  have hB : 0 < S.b := by simp [S]
  have hΩ : 0 < Real.pi := Real.pi_pos
  let fLp : Lp ℂ 2 (volume : Measure ℝ) :=
    saftChirpEquiv S (sincSampleLp Real.pi Real.pi_pos 1)
  let f : ℝ → ℂ := fun x ↦
    Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
      sincSampleFun Real.pi 1 x
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun x : ℝ ↦
        Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    exact h1.mul (continuous_sincSampleFun Real.pi 1)
  have hf_ae : (fLp : ℝ → ℂ) =ᵐ[volume] f := by
    filter_upwards [coeFn_saftChirpEquiv S (sincSampleLp Real.pi Real.pi_pos 1),
      coeFn_sincSampleLp Real.pi_pos 1] with x h1 h2
    rw [h1, h2]
  have hf₂ : MemLp f 2 volume := (Lp.memLp fLp).ae_eq hf_ae
  have hf_bl : IsSAFTBandLimitedFun S Real.pi f := by
    rw [isSAFTBandLimitedFun_iff_lp hf₂]
    have htoLp : hf₂.toLp f = fLp := Lp.ext (hf₂.coeFn_toLp.trans hf_ae.symm)
    rw [htoLp, isSAFTBandLimited_iff_isBandLimited S hB Real.pi]
    simp only [fLp, LinearIsometryEquiv.symm_apply_apply]
    have hdiv : Real.pi / S.b = Real.pi := by simp [S]
    rw [hdiv]
    exact Lp.mem_bandLimitedSubspace.mp (sincSampleLp_mem_bandLimitedSubspace Real.pi_pos 1)
  have heq := hfor S hB Real.pi hΩ f hf_cont hf_bl 1
  dsimp only at heq
  have hT : S.b * Real.pi / Real.pi = 1 := by simp [S]
  rw [hT] at heq
  have htsum_single :
      (∑' n : ℤ,
        Complex.exp (-(((S.a * 1 ^ 2 + 2 * 1 * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          f ((n : ℝ) * 1) *
          Complex.exp ((((S.a * ((n : ℝ) * 1) ^ 2 + S.p * ((n : ℝ) * 1)) /
            (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          ((Real.sinc (Real.pi * (1 - (n : ℝ) * 1) / S.b) : ℝ) : ℂ)) =
      Complex.exp (-(((S.a * 1 ^ 2 + 2 * 1 * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        f ((1 : ℤ) * 1) *
        Complex.exp ((((S.a * (((1 : ℤ) : ℝ) * 1) ^ 2 + S.p * (((1 : ℤ) : ℝ) * 1)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        ((Real.sinc (Real.pi * (1 - ((1 : ℤ) : ℝ) * 1) / S.b) : ℝ) : ℂ) := by
    refine tsum_eq_single (1 : ℤ) fun n hn ↦ ?_
    have harg : Real.pi * (1 - (n : ℝ) * 1) / S.b = (((1 - n : ℤ) : ℝ) * Real.pi) := by
      simp only [S, SAFTParam.exampleOne_b, div_one, mul_one, Int.cast_sub, Int.cast_one]
      ring
    have hne : (((1 - n : ℤ) : ℝ) * Real.pi) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hn.symm)) Real.pi_ne_zero
    rw [harg, Real.sinc_of_ne_zero hne, Real.sin_int_mul_pi, zero_div, Complex.ofReal_zero,
      mul_zero]
  rw [htsum_single] at heq
  have hf1_ne : f 1 ≠ 0 := by
    simp only [f, sincSampleFun_apply, div_self Real.pi_ne_zero, Real.sqrt_one, one_mul,
      Int.cast_one, mul_one, sub_self, Real.sinc_zero, Complex.ofReal_one, mul_one]
    exact Complex.exp_ne_zero _
  have h1_val :
      Complex.exp (-(((S.a * 1 ^ 2 + 2 * 1 * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((S.a * (((1 : ℤ) : ℝ) * 1) ^ 2 + S.p * (((1 : ℤ) : ℝ) * 1)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [S, SAFTParam.exampleOne_a, SAFTParam.exampleOne_b, SAFTParam.exampleOne_p,
      Int.cast_one]
    push_cast
    ring
  have hsinc0 : Real.sinc (Real.pi * (1 - ((1 : ℤ) : ℝ) * 1) / S.b) = 1 := by
    simp [Real.sinc_zero]
  rw [hsinc0, Complex.ofReal_one, mul_one, Int.cast_one, mul_one] at heq
  have hexp_eq : Complex.exp (-Complex.I) = 1 := by
    have heq' : f 1 * 1 = f 1 * Complex.exp (-Complex.I) := by
      calc f 1 * 1 = f 1 := mul_one _
        _ = Complex.exp (-(((S.a * 1 ^ 2 + 2 * 1 * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
              f 1 *
              Complex.exp ((((S.a * (((1 : ℤ) : ℝ) * 1) ^ 2 + S.p * (((1 : ℤ) : ℝ) * 1)) /
                (2 * S.b) : ℝ) : ℂ) * Complex.I) := by simpa using heq
        _ = f 1 *
              (Complex.exp (-(((S.a * 1 ^ 2 + 2 * 1 * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((((S.a * (((1 : ℤ) : ℝ) * 1) ^ 2 + S.p * (((1 : ℤ) : ℝ) * 1)) /
                  (2 * S.b) : ℝ) : ℂ) * Complex.I)) := by ring
        _ = f 1 * Complex.exp (-Complex.I) := by rw [h1_val]
    exact (mul_left_cancel₀ hf1_ne heq').symm
  rw [← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int] at hexp_eq
  obtain ⟨m, hm⟩ := hexp_eq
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

/-! ### 4. Dyadic SAFT Spaces `\mathscr{V}_S^k`, Sinc-Chirp Bases, and SAMRA -/

/-- General SAFT chirp-dilated-translated atom `\varphi_{S,k,n}`
(Eqs. `\eqref{S3E1}`–`\eqref{S3E3}`) for any `φ : ℝ → ℂ` and `k, n : ℤ`:
`x ↦ 2^{k/2} * exp (-i / (2 B) * (A (x² - (n / 2^k)²) + 2 p (x - n / 2^k))) * φ (2^k x - n)`. -/
def saftAtomFun (S : SAFTParam) (φ : ℝ → ℂ) (k n : ℤ) (x : ℝ) : ℂ :=
  ((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) *
    Complex.exp (-(((S.a * (x ^ 2 - ((n : ℝ) / (2 : ℝ) ^ k) ^ 2) +
      2 * S.p * (x - (n : ℝ) / (2 : ℝ) ^ k)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
    φ ((2 : ℝ) ^ k * x - (n : ℝ))

/-- Definitional unfolding of `saftAtomFun`. -/
theorem saftAtomFun_def (S : SAFTParam) (φ : ℝ → ℂ) (k n : ℤ) (x : ℝ) :
    saftAtomFun S φ k n x =
      ((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) *
        Complex.exp (-(((S.a * (x ^ 2 - ((n : ℝ) / (2 : ℝ) ^ k) ^ 2) +
          2 * S.p * (x - (n : ℝ) / (2 : ℝ) ^ k)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        φ ((2 : ℝ) ^ k * x - (n : ℝ)) := by
  unfold saftAtomFun; rfl

/-- Evaluation formula for `saftAtomFun`. -/
@[simp, grind =]
theorem saftAtomFun_apply (S : SAFTParam) (φ : ℝ → ℂ) (k n : ℤ) (x : ℝ) :
    saftAtomFun S φ k n x =
      ((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) *
        Complex.exp (-(((S.a * (x ^ 2 - ((n : ℝ) / (2 : ℝ) ^ k) ^ 2) +
          2 * S.p * (x - (n : ℝ) / (2 : ℝ) ^ k)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        φ ((2 : ℝ) ^ k * x - (n : ℝ)) := by
  unfold saftAtomFun; rfl

/-- General `L²` SAFT chirp-dilated-translated atom `saftAtomLp S φ k n` for `φ ∈ L²(ℝ, ℂ)`:
`exp (i / (2 B) * (A (n / 2^k)² + 2 p (n / 2^k))) • saftChirpEquiv S (D_{2^k} (T_n φ))`. -/
def saftAtomLp (S : SAFTParam) (φ : Lp ℂ 2 (volume : Measure ℝ)) (k n : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  Complex.exp ((((S.a * ((n : ℝ) / (2 : ℝ) ^ k) ^ 2 + 2 * S.p * ((n : ℝ) / (2 : ℝ) ^ k)) /
      (2 * S.b) : ℝ) : ℂ) * Complex.I) •
    saftChirpEquiv S
      (Lp.dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ k) (zpow_ne_zero k two_ne_zero)
        (Gabor.translateLp (n : ℝ) φ))

/-- Definitional unfolding of `saftAtomLp`. -/
theorem saftAtomLp_def (S : SAFTParam) (φ : Lp ℂ 2 (volume : Measure ℝ)) (k n : ℤ) :
    saftAtomLp S φ k n =
      Complex.exp ((((S.a * ((n : ℝ) / (2 : ℝ) ^ k) ^ 2 + 2 * S.p * ((n : ℝ) / (2 : ℝ) ^ k)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) •
        saftChirpEquiv S
          (Lp.dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ k) (zpow_ne_zero k two_ne_zero)
            (Gabor.translateLp (n : ℝ) φ)) := by
  unfold saftAtomLp; rfl

/-- Almost-everywhere evaluation formula: `saftAtomLp S φ k n` agrees almost everywhere with
`saftAtomFun S φ k n`. -/
theorem coeFn_saftAtomLp (S : SAFTParam) (φ : Lp ℂ 2 (volume : Measure ℝ)) (k n : ℤ) :
    (⇑(saftAtomLp S φ k n) : ℝ → ℂ) =ᵐ[volume] saftAtomFun S (⇑φ) k n := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := h2k_pos.ne'
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) h2k_ne
  let g1 := Gabor.translateLp (n : ℝ) φ
  let g2 := Lp.dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ k) h2k_ne g1
  let g3 := saftChirpEquiv S g2
  let c : ℂ := Complex.exp ((((S.a * ((n : ℝ) / (2 : ℝ) ^ k) ^ 2 +
      2 * S.p * ((n : ℝ) / (2 : ℝ) ^ k)) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
  rw [saftAtomLp_def]
  filter_upwards [Lp.coeFn_smul c g3, coeFn_saftChirpEquiv S g2,
    Lp.coeFn_dilateLinearIsometryEquiv ((2 : ℝ) ^ k) h2k_ne g1,
    hqmp.ae_eq_comp (Gabor.coeFn_translateLp (n : ℝ) φ)] with x h1 h2 h3 h4
  dsimp only [Function.comp_apply, Gabor.translateFun_apply, smul_eq_mul] at h4
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, Module.finrank_self, Nat.cast_one,
    abs_of_pos h2k_pos, Complex.real_smul, smul_eq_mul]
  change c * (Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
      (((((2 : ℝ) ^ k) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * g1 ((2 : ℝ) ^ k * x))) = _
  rw [h4, Gabor.translateFun_apply, saftAtomFun_apply]
  have hpow : ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_intCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  rw [hpow]
  have hexp :
      c * Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(((S.a * (x ^ 2 - ((n : ℝ) / (2 : ℝ) ^ k) ^ 2) +
        2 * S.p * (x - (n : ℝ) / (2 : ℝ) ^ k)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) := by
    dsimp only [c]
    rw [← Complex.exp_add, ← add_mul]
    congr 2
    have hb : (S.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.b_ne_zero
    push_cast
    field_simp [hb]
    ring
  calc
    c * (Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        ((((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * φ ((2 : ℝ) ^ k * x - ↑n)))
      = (((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
          (c * Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I)) *
          φ ((2 : ℝ) ^ k * x - ↑n) := by ring
    _ = _ := by rw [hexp]

/-- The classical normalized sinc scaling function `x ↦ Real.sinc (π * x)` as an element of
`L²(ℝ, ℂ)` (defined canonically via `sincSampleLp Real.pi Real.pi_pos 0`). -/
def sincScalingLp : Lp ℂ 2 (volume : Measure ℝ) :=
  sincSampleLp Real.pi Real.pi_pos 0

/-- Definitional unfolding of `sincScalingLp`. -/
theorem sincScalingLp_def : sincScalingLp = sincSampleLp Real.pi Real.pi_pos 0 := by
  unfold sincScalingLp; rfl

/-- Almost-everywhere representative formula: `sincScalingLp` agrees almost everywhere with
`x ↦ (Real.sinc (π * x) : ℂ)`. -/
theorem coeFn_sincScalingLp :
    (sincScalingLp : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (Real.sinc (Real.pi * x) : ℂ) := by
  rw [sincScalingLp_def]
  filter_upwards [coeFn_sincSampleLp Real.pi_pos 0] with x hx
  simpa [sincSampleFun_apply, div_self Real.pi_ne_zero] using hx

private lemma dilate_translate_sincScalingLp (k n : ℤ) :
    Lp.dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ k) (zpow_ne_zero k two_ne_zero)
      (Gabor.translateLp (n : ℝ) sincScalingLp) =
      sincSampleLp ((2 : ℝ) ^ k * Real.pi) (mul_pos (zpow_pos two_pos k) Real.pi_pos) n := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := h2k_pos.ne'
  have hΩk : 0 < (2 : ℝ) ^ k * Real.pi := mul_pos h2k_pos Real.pi_pos
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) h2k_ne
  apply Lp.ext
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv ((2 : ℝ) ^ k) h2k_ne
      (Gabor.translateLp (n : ℝ) sincScalingLp),
    hqmp.ae_eq_comp (Gabor.coeFn_translateLp (n : ℝ) sincScalingLp),
    hqmp.ae_eq_comp ((measurePreserving_sub_right (volume : Measure ℝ)
      (n : ℝ)).quasiMeasurePreserving.ae_eq_comp coeFn_sincScalingLp),
    coeFn_sincSampleLp hΩk n] with x h1 h2 h3 h4
  dsimp only [Function.comp_apply, Gabor.translateFun_apply, smul_eq_mul] at h2 h3
  rw [h1, Module.finrank_self, Nat.cast_one, abs_of_pos h2k_pos, Complex.real_smul]
  change ((((2 : ℝ) ^ k) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
      (Gabor.translateLp (n : ℝ) sincScalingLp) ((2 : ℝ) ^ k * x) = _
  rw [h2, Gabor.translateFun_apply, h3, h4, sincSampleFun_apply, ← Complex.ofReal_mul]
  congr 1
  have hsqrt : ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 2) = Real.sqrt (((2 : ℝ) ^ k * Real.pi) / Real.pi) := by
    rw [mul_div_cancel_right₀ _ Real.pi_ne_zero, Real.sqrt_eq_rpow]
  rw [hsqrt]
  congr 2
  ring

/-- The `k`-th dyadic SAFT band-limited subspace `\mathscr{V}_S^k` with angular SAFT bandwidth
`2^k * S.b * π` (lines 384–464 of `Vikash_Affine.tex`). -/
def saftDyadicSpace (S : SAFTParam) (k : ℤ) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  saftBandLimitedSubspace S ((2 : ℝ) ^ k * S.b * Real.pi)

/-- Definitional unfolding of `saftDyadicSpace`. -/
theorem saftDyadicSpace_def (S : SAFTParam) (k : ℤ) :
    saftDyadicSpace S k = saftBandLimitedSubspace S ((2 : ℝ) ^ k * S.b * Real.pi) := by
  unfold saftDyadicSpace; rfl

/-- Membership characterization for `saftDyadicSpace`. -/
@[simp, grind =]
theorem mem_saftDyadicSpace {S : SAFTParam} {k : ℤ} {f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ saftDyadicSpace S k ↔ IsSAFTBandLimited S ((2 : ℝ) ^ k * S.b * Real.pi) f := Iff.rfl

/-- The dyadic SAFT subspaces are closed in `L²(ℝ, ℂ)`. -/
theorem isClosed_saftDyadicSpace (S : SAFTParam) (k : ℤ) :
    IsClosed (saftDyadicSpace S k : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
  isClosed_saftBandLimitedSubspace S ((2 : ℝ) ^ k * S.b * Real.pi)

/-- The dyadic SAFT subspaces are complete Hilbert spaces. -/
instance completeSpace_saftDyadicSpace (S : SAFTParam) (k : ℤ) :
    CompleteSpace (saftDyadicSpace S k) :=
  (isClosed_saftDyadicSpace S k).completeSpace_coe

/-- Monotonicity of dyadic SAFT subspaces: `\mathscr{V}_S^k ⊆ \mathscr{V}_S^{k + 1}` for
`0 < S.b`. -/
theorem saftDyadicSpace_mono (S : SAFTParam) (hB : 0 < S.b) (k : ℤ) :
    saftDyadicSpace S k ≤ saftDyadicSpace S (k + 1) := by
  refine saftBandLimitedSubspace_mono S ?_
  have hpos : 0 < (2 : ℝ) ^ k * S.b * Real.pi :=
    mul_pos (mul_pos (zpow_pos two_pos k) hB) Real.pi_pos
  rw [zpow_add_one₀ two_ne_zero]
  linarith

private lemma mem_saftDyadicSpace_iff_chirp_classical (S : SAFTParam) (hB : 0 < S.b) (k : ℤ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ saftDyadicSpace S k ↔
      (saftChirpEquiv S).symm f ∈ Lp.bandLimitedSubspace ℝ ℂ ((2 : ℝ) ^ k * Real.pi) := by
  rw [mem_saftDyadicSpace, Lp.mem_bandLimitedSubspace,
    isSAFTBandLimited_iff_isBandLimited S hB _ f]
  have hdiv : (2 : ℝ) ^ k * S.b * Real.pi / S.b = (2 : ℝ) ^ k * Real.pi := by
    field_simp [hB.ne']
  rw [hdiv]

private lemma saftDilate2Unscaled_eq_smul_saftDilate2LIE (S : SAFTParam)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    saftDilate2Unscaled S f = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • saftDilate2LIE S f := by
  apply Lp.ext
  filter_upwards [coeFn_saftDilate2Unscaled S f,
    Lp.coeFn_smul (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) (saftDilate2LIE S f),
    coeFn_saftDilate2LIE S f] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', Complex.ofReal_one, one_mul]

/-- Scaling equivalence for `saftDilate2LIE` (unitary dyadic SAFT dilation):
`f ∈ \mathscr{V}_S^k ↔ saftDilate2LIE S f ∈ \mathscr{V}_S^{k + 1}`. -/
theorem mem_saftDyadicSpace_iff_saftDilate2LIE (S : SAFTParam) (k : ℤ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ saftDyadicSpace S k ↔ saftDilate2LIE S f ∈ saftDyadicSpace S (k + 1) := by
  have h2ne : (2 : ℝ) ≠ 0 := two_ne_zero
  have h2inv_ne : (2 : ℝ)⁻¹ ≠ 0 := inv_ne_zero h2ne
  have h2pos : (0 : ℝ) < 2 := two_pos
  have h2k1 : (2 : ℝ) ^ (k + 1) * S.b * Real.pi = 2 * ((2 : ℝ) ^ k * S.b * Real.pi) := by
    rw [zpow_add_one₀ two_ne_zero]; ring
  let qf : Lp ℂ 2 (volume : Measure ℝ) :=
    quadLinChirpLIE (-(S.a * (1 - (2 : ℝ) ^ 2)) / (2 * S.b))
      (-(S.p * (1 - 2)) / S.b) 0 (unscaledDilateCLM 2 h2ne f)
  have hdil_eq : saftDilate2LIE S f = ((Real.sqrt 2 : ℝ) : ℂ) • qf := by
    apply Lp.ext
    filter_upwards [coeFn_saftDilate2LIE S f,
      Lp.coeFn_smul ((Real.sqrt 2 : ℝ) : ℂ) qf,
      coeFn_quadLinChirpLIE (-(S.a * (1 - (2 : ℝ) ^ 2)) / (2 * S.b))
        (-(S.p * (1 - 2)) / S.b) 0 (unscaledDilateCLM 2 h2ne f),
      coeFn_unscaledDilateCLM 2 h2ne f] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, ← mul_assoc]
    congr 2; congr 2; congr 1
    have hb : S.b ≠ 0 := S.b_ne_zero
    field_simp [hb]; ring
  have hsaft_ae :
      (⇑(saftLIE S (saftDilate2LIE S f)) : ℝ → ℂ) =ᵐ[volume] fun ζ ↦
        ((Real.sqrt 2 : ℝ) : ℂ) * (((|(2 : ℝ)|⁻¹ : ℝ) : ℂ) *
          Complex.exp ((((2 * ζ * (S.d * S.p - S.b * S.q) * ((2 : ℝ)⁻¹ - 1) -
            ζ ^ 2 * S.d * (((2 : ℝ) ^ 2)⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          (saftLIE S f) (ζ / 2)) := by
    rw [hdil_eq, map_smul]
    filter_upwards [Lp.coeFn_smul ((Real.sqrt 2 : ℝ) : ℂ) (saftLIE S qf),
      saftLIE_chirp_unscaledDilateCLM S h2ne f] with ζ h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hfac_ne : ∀ ζ : ℝ,
      ((Real.sqrt 2 : ℝ) : ℂ) *
        ((((|(2 : ℝ)|⁻¹ : ℝ) : ℂ) *
          Complex.exp ((((2 * ζ * (S.d * S.p - S.b * S.q) * ((2 : ℝ)⁻¹ - 1) -
            ζ ^ 2 * S.d * (((2 : ℝ) ^ 2)⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I))) ≠ 0 :=
    fun ζ ↦ mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2pos).ne')
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (abs_ne_zero.mpr h2ne)))
        (Complex.exp_ne_zero _))
  rw [mem_saftDyadicSpace, mem_saftDyadicSpace, isSAFTBandLimited_iff, isSAFTBandLimited_iff,
    h2k1]
  constructor
  · intro hf
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) h2inv_ne
    filter_upwards [hsaft_ae, hqmp.ae hf] with ζ h1 h2 hlt
    simp only [smul_eq_mul] at h2
    rw [h1, show ζ / 2 = (2 : ℝ)⁻¹ * ζ by ring]
    have hlt' : (2 : ℝ) ^ k * S.b * Real.pi < |(2 : ℝ)⁻¹ * ζ| := by
      rw [abs_mul, abs_inv, abs_of_pos h2pos, inv_mul_eq_div]
      linarith
    rw [h2 hlt', mul_zero, mul_zero]
  · intro hf
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) h2ne
    filter_upwards [hqmp.ae hf, hqmp.ae hsaft_ae] with ζ h1 h2 hlt
    simp only [smul_eq_mul] at h1 h2
    have hlt' : 2 * ((2 : ℝ) ^ k * S.b * Real.pi) < |2 * ζ| := by
      rw [abs_mul, abs_of_pos h2pos]; linarith
    have h0 := h1 hlt'
    rw [h2, mul_div_cancel_left₀ ζ h2ne, ← mul_assoc, mul_eq_zero] at h0
    exact h0.resolve_left (hfac_ne (2 * ζ))

/-- Scaling equivalence for `saftDilate2Unscaled` (lines 436–448 and Definition 3.1(b)):
`f ∈ \mathscr{V}_S^k ↔ saftDilate2Unscaled S f ∈ \mathscr{V}_S^{k + 1}`. -/
theorem mem_saftDyadicSpace_iff_saftDilate2Unscaled (S : SAFTParam) (k : ℤ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ saftDyadicSpace S k ↔ saftDilate2Unscaled S f ∈ saftDyadicSpace S (k + 1) := by
  rw [saftDilate2Unscaled_eq_smul_saftDilate2LIE S f,
    mem_saftDyadicSpace_iff_saftDilate2LIE S k f]
  have hc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr two_pos).ne')
  exact ⟨fun h ↦ Submodule.smul_mem _ _ h, fun h ↦ by
    have h' := Submodule.smul_mem _ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)⁻¹ h
    rwa [inv_smul_smul₀ hc] at h'⟩

/-- **Orthonormal sinc-chirp Hilbert basis** of `\mathscr{V}_S^k` (`saftDyadicSpace S k`) for
every `S : SAFTParam` with `0 < S.b` and `k : ℤ` (lines 404, 432, 463 of `Vikash_Affine.tex`). -/
def saftDyadicHilbertBasis (S : SAFTParam) (hB : 0 < S.b) (k : ℤ) :
    HilbertBasis ℤ ℂ (saftDyadicSpace S k) :=
  let hΩk : 0 < (2 : ℝ) ^ k * Real.pi := mul_pos (zpow_pos two_pos k) Real.pi_pos
  let u : ℤ → ℂ := fun n ↦
    Complex.exp ((((S.a * ((n : ℝ) / (2 : ℝ) ^ k) ^ 2 +
      2 * S.p * ((n : ℝ) / (2 : ℝ) ^ k)) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
  let b0 := (scale_hilbertBasis_bandLimited ((2 : ℝ) ^ k * Real.pi) hΩk u
    (fun _ ↦ Complex.norm_exp_ofReal_mul_I _)).choose
  (hilbertBasis_map_subtype (saftChirpEquiv S) (fun g ↦ by
    rw [mem_saftDyadicSpace_iff_chirp_classical S hB k, LinearIsometryEquiv.symm_apply_apply])
    b0).choose

/-- Coercing the `n`-th vector of `saftDyadicHilbertBasis S hB k` to `L²(ℝ, ℂ)` yields the
sinc-chirp atom `saftAtomLp S sincScalingLp k n`. -/
@[simp]
theorem coe_saftDyadicHilbertBasis (S : SAFTParam) (hB : 0 < S.b) (k n : ℤ) :
    (saftDyadicHilbertBasis S hB k n : Lp ℂ 2 (volume : Measure ℝ)) =
      saftAtomLp S sincScalingLp k n := by
  let hΩk : 0 < (2 : ℝ) ^ k * Real.pi := mul_pos (zpow_pos two_pos k) Real.pi_pos
  let u : ℤ → ℂ := fun n ↦
    Complex.exp ((((S.a * ((n : ℝ) / (2 : ℝ) ^ k) ^ 2 +
      2 * S.p * ((n : ℝ) / (2 : ℝ) ^ k)) / (2 * S.b) : ℝ) : ℂ) * Complex.I)
  have h1 := (hilbertBasis_map_subtype (saftChirpEquiv S) (fun g ↦ by
    rw [mem_saftDyadicSpace_iff_chirp_classical S hB k, LinearIsometryEquiv.symm_apply_apply])
    (scale_hilbertBasis_bandLimited ((2 : ℝ) ^ k * Real.pi) hΩk u
      (fun _ ↦ Complex.norm_exp_ofReal_mul_I _)).choose).choose_spec n
  have h2 := (scale_hilbertBasis_bandLimited ((2 : ℝ) ^ k * Real.pi) hΩk u
    (fun _ ↦ Complex.norm_exp_ofReal_mul_I _)).choose_spec n
  change _ = saftAtomLp S sincScalingLp k n
  rw [saftDyadicHilbertBasis]
  dsimp only
  rw [h1, h2, map_smul, saftAtomLp_def, dilate_translate_sincScalingLp k n]

/-- **Dyadic SAFT reconstruction expansion** (lines 396, 424, 457 of `Vikash_Affine.tex`):
for `0 < S.b`, `k : ℤ`, and continuous `f` in `\mathscr{V}_S^k`,
`f(x) = ∑_n 2^{-k/2} * f(n / 2^k) * \varphi_{S,k,n}(x)` unconditionally at every `x ∈ ℝ`,
where `\varphi_{S,k,n} = saftAtomFun S (fun y ↦ (Real.sinc (π * y) : ℂ)) k n`. -/
theorem hasSum_saftDyadic_pointwise {S : SAFTParam} (hB : 0 < S.b) (k : ℤ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsSAFTBandLimitedFun S ((2 : ℝ) ^ k * S.b * Real.pi) f)
    (x : ℝ) :
    HasSum
      (fun n : ℤ ↦
        (((2 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * f ((n : ℝ) / (2 : ℝ) ^ k) *
          saftAtomFun S (fun y ↦ (Real.sinc (Real.pi * y) : ℂ)) k n x)
      (f x) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hΩk : 0 < (2 : ℝ) ^ k * S.b * Real.pi := mul_pos (mul_pos h2k_pos hB) Real.pi_pos
  have hsh := hf.hasSum_shannon hB hΩk hf_cont x
  have hT : S.b * Real.pi / ((2 : ℝ) ^ k * S.b * Real.pi) = ((2 : ℝ) ^ k)⁻¹ := by
    field_simp [hB.ne', Real.pi_ne_zero, h2k_pos.ne']
  refine hsh.congr_fun fun n ↦ ?_
  rw [hT, saftAtomFun_apply, show (n : ℝ) * ((2 : ℝ) ^ k)⁻¹ = (n : ℝ) / (2 : ℝ) ^ k by ring]
  have hsinc_arg : (2 : ℝ) ^ k * S.b * Real.pi * (x - (n : ℝ) / (2 : ℝ) ^ k) / S.b =
      Real.pi * ((2 : ℝ) ^ k * x - (n : ℝ)) := by
    field_simp [hB.ne', h2k_pos.ne']
  rw [hsinc_arg]
  have hpow : (2 : ℝ) ^ (-(k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add two_pos, show -(k : ℝ) / 2 + (k : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hpow_c : (((2 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) =
      1 := by
    exact_mod_cast hpow
  have hexp :
      Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((S.a * ((n : ℝ) / (2 : ℝ) ^ k) ^ 2 +
          2 * S.p * ((n : ℝ) / (2 : ℝ) ^ k)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(((S.a * (x ^ 2 - ((n : ℝ) / (2 : ℝ) ^ k) ^ 2) +
        2 * S.p * (x - (n : ℝ) / (2 : ℝ) ^ k)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← add_mul]
    congr 2
    have hb : (S.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.b_ne_zero
    push_cast
    field_simp [hb]
    ring
  symm
  calc
    Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        f ((n : ℝ) / (2 : ℝ) ^ k) *
        Complex.exp ((((S.a * ((n : ℝ) / (2 : ℝ) ^ k) ^ 2 +
          2 * S.p * ((n : ℝ) / (2 : ℝ) ^ k)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        ((Real.sinc (Real.pi * ((2 : ℝ) ^ k * x - (n : ℝ))) : ℝ) : ℂ)
      = 1 * f ((n : ℝ) / (2 : ℝ) ^ k) *
          (Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((((S.a * ((n : ℝ) / (2 : ℝ) ^ k) ^ 2 +
              2 * S.p * ((n : ℝ) / (2 : ℝ) ^ k)) / (2 * S.b) : ℝ) : ℂ) * Complex.I)) *
          ((Real.sinc (Real.pi * ((2 : ℝ) ^ k * x - (n : ℝ))) : ℝ) : ℂ) := by ring
    _ = ((((2 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) *
          f ((n : ℝ) / (2 : ℝ) ^ k) *
          Complex.exp (-(((S.a * (x ^ 2 - ((n : ℝ) / (2 : ℝ) ^ k) ^ 2) +
            2 * S.p * (x - (n : ℝ) / (2 : ℝ) ^ k)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          ((Real.sinc (Real.pi * ((2 : ℝ) ^ k * x - (n : ℝ))) : ℝ) : ℂ) := by rw [hpow_c, hexp]
    _ = _ := by ring

/-- **Definition 3.1** — Special Affine Multiresolution Analysis (SAMRA) in
`L²(ℝ, ℂ)`: a sequence `V : ℤ → Submodule ℂ (Lp ℂ 2 volume)` of closed subspaces with scaling
function `φ ∈ L²(ℝ, ℂ)` satisfying nestedness, SAFT dyadic dilation invariance, trivial
intersection, dense union, and orthonormal SAFT chirp-translate basis `{saftAtomLp S φ 0 n}` of
`V 0`. -/
def IsSAMRA (S : SAFTParam) (V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (φ : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  (∀ k : ℤ, IsClosed (V k : Set (Lp ℂ 2 (volume : Measure ℝ)))) ∧
  (∀ k : ℤ, V k ≤ V (k + 1)) ∧
  (∀ k : ℤ, ∀ f : Lp ℂ 2 (volume : Measure ℝ), f ∈ V k ↔ saftDilate2Unscaled S f ∈ V (k + 1)) ∧
  ((⋂ k : ℤ, (V k : Set (Lp ℂ 2 (volume : Measure ℝ)))) = {0}) ∧
  (closure (⋃ k : ℤ, (V k : Set (Lp ℂ 2 (volume : Measure ℝ)))) = Set.univ) ∧
  (∃ b : HilbertBasis ℤ ℂ (V 0), ∀ n : ℤ, (b n : Lp ℂ 2 (volume : Measure ℝ)) = saftAtomLp S φ 0 n)

/-- Definitional unfolding of `IsSAMRA`. -/
theorem isSAMRA_def (S : SAFTParam) (V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    IsSAMRA S V φ =
      ((∀ k : ℤ, IsClosed (V k : Set (Lp ℂ 2 (volume : Measure ℝ)))) ∧
        (∀ k : ℤ, V k ≤ V (k + 1)) ∧
        (∀ k : ℤ, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
          f ∈ V k ↔ saftDilate2Unscaled S f ∈ V (k + 1)) ∧
        ((⋂ k : ℤ, (V k : Set (Lp ℂ 2 (volume : Measure ℝ)))) = {0}) ∧
        (closure (⋃ k : ℤ, (V k : Set (Lp ℂ 2 (volume : Measure ℝ)))) = Set.univ) ∧
        (∃ b : HilbertBasis ℤ ℂ (V 0),
          ∀ n : ℤ, (b n : Lp ℂ 2 (volume : Measure ℝ)) = saftAtomLp S φ 0 n)) := by
  unfold IsSAMRA; rfl

/-- Trivial intersection of the dyadic SAFT subspaces: `⋂_k \mathscr{V}_S^k = {0}`. -/
theorem iInter_saftDyadicSpace_eq_singleton_zero (S : SAFTParam) :
    (⋂ k : ℤ, (saftDyadicSpace S k : Set (Lp ℂ 2 (volume : Measure ℝ)))) = {0} := by
  ext f
  simp only [mem_iInter, SetLike.mem_coe, mem_saftDyadicSpace, mem_singleton_iff]
  constructor
  · intro hf
    have hall : ∀ᵐ ζ : ℝ ∂volume, ∀ k : ℤ, (2 : ℝ) ^ k * S.b * Real.pi < |ζ| →
        (saftLIE S f) ζ = 0 :=
      ae_all_iff.mpr fun k ↦ isSAFTBandLimited_iff.mp (hf k)
    have hzero_ae : (saftLIE S f : ℝ → ℂ) =ᵐ[volume] 0 := by
      have hne0 : ∀ᵐ ζ : ℝ ∂volume, ζ ≠ 0 := by
        rw [ae_iff]
        have hset : {ζ : ℝ | ¬ ζ ≠ 0} = {0} := by ext ζ; simp
        rw [hset, Real.volume_singleton]
      filter_upwards [hall, hne0] with ζ hζ hζ0
      have habs : 0 < |ζ| := abs_pos.mpr hζ0
      have htend : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n * (S.b * Real.pi)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const (S.b * Real.pi)
      obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds habs)).exists
      have hlt : (2 : ℝ) ^ (-(n : ℤ)) * S.b * Real.pi < |ζ| := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, mul_assoc]
        exact hn
      exact hζ (-(n : ℤ)) hlt
    have hsf0 : saftLIE S f = 0 :=
      Lp.ext (hzero_ae.trans (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).symm)
    exact (saftLIE S).injective (by rw [map_zero]; exact hsf0)
  · rintro rfl k
    exact isSAFTBandLimited_zero S _

/-- Density of the union of dyadic SAFT subspaces: `closure (⋃_k \mathscr{V}_S^k) = Set.univ`
for `0 < S.b`. -/
theorem closure_iUnion_saftDyadicSpace_eq_univ (S : SAFTParam) (hB : 0 < S.b) :
    closure (⋃ k : ℤ, (saftDyadicSpace S k : Set (Lp ℂ 2 (volume : Measure ℝ)))) = Set.univ := by
  rw [eq_univ_iff_forall]
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  set g : Lp ℂ 2 (volume : Measure ℝ) := saftLIE S f
  let R : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (n : ℤ) * S.b * Real.pi
  let gFun : ℕ → ℝ → ℂ := fun n ↦ (Icc (-R n) (R n)).indicator (g : ℝ → ℂ)
  have hg_mem : ∀ n : ℕ, MemLp (gFun n) 2 volume := fun n ↦
    (Lp.memLp g).mono ((Lp.aestronglyMeasurable g).indicator measurableSet_Icc)
      (.of_forall fun ζ ↦ by by_cases h : ζ ∈ Icc (-R n) (R n) <;> simp [gFun, h])
  let gLp : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦ (hg_mem n).toLp (gFun n)
  have hdiff_tendsto : Tendsto (fun n : ℕ ↦ ∫ ζ : ℝ, ‖g ζ - gFun n ζ‖ ^ 2) atTop (𝓝 0) := by
    have hzero_int : ∫ _ : ℝ, (0 : ℝ) = 0 := integral_zero _ _
    rw [← hzero_int]
    refine tendsto_integral_of_dominated_convergence (fun ζ ↦ ‖g ζ‖ ^ 2)
      (fun n ↦ (((Lp.aestronglyMeasurable g).sub (hg_mem n).aestronglyMeasurable).norm.pow 2))
      (Lp.memLp g).norm.integrable_sq
      (fun n ↦ .of_forall fun ζ ↦ ?_)
      (.of_forall fun ζ ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hmem : ζ ∈ Icc (-R n) (R n)
      · simp [gFun, Set.indicator_of_mem hmem]
      · simp [gFun, Set.indicator_of_notMem hmem]
    · have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * (S.b * Real.pi)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (mul_pos hB Real.pi_pos)
      obtain ⟨N, hN⟩ := (htend.eventually (eventually_ge_atTop |ζ|)).exists_forall_of_atTop
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hmem : ζ ∈ Icc (-R n) (R n) := by
        rw [mem_Icc, ← abs_le]
        simpa only [R, zpow_natCast, mul_assoc] using hN n hn
      simp [gFun, Set.indicator_of_mem hmem]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨n, hn⟩ := (hdiff_tendsto.eventually (Iio_mem_nhds hε2)).exists
  let fn : Lp ℂ 2 (volume : Measure ℝ) := (saftLIE S).symm (gLp n)
  have hfn_mem : fn ∈ saftDyadicSpace S (n : ℤ) := by
    rw [mem_saftDyadicSpace, isSAFTBandLimited_iff]
    change ∀ᵐ ζ ∂volume, R n < |ζ| → (saftLIE S ((saftLIE S).symm (gLp n))) ζ = 0
    rw [LinearIsometryEquiv.apply_symm_apply]
    filter_upwards [(hg_mem n).coeFn_toLp] with ζ hζ hlt
    rw [hζ]
    dsimp only [gFun]
    rw [Set.indicator_of_notMem]
    intro hmem
    exact absurd (abs_le.mpr hmem) (not_le_of_gt hlt)
  refine ⟨fn, mem_iUnion.mpr ⟨(n : ℤ), hfn_mem⟩, ?_⟩
  have hdist_sq : dist f fn ^ 2 < ε ^ 2 := by
    rw [dist_eq_norm, ← norm_saftLIE S (f - fn), map_sub,
      show saftLIE S fn = gLp n from (saftLIE S).apply_symm_apply (gLp n),
      lp_norm_sq_eq_integral_norm_sq (g - gLp n)]
    have hcongr : ∫ ζ : ℝ, ‖(g - gLp n) ζ‖ ^ 2 = ∫ ζ : ℝ, ‖g ζ - gFun n ζ‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g (gLp n), (hg_mem n).coeFn_toLp] with ζ h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [hcongr]
    exact hn
  nlinarith [dist_nonneg (x := f) (y := fn)]

/-- **Non-vacuity of Definition 3.1**: for every SAFT parameter `S` with
`0 < S.b`, the dyadic band-limited spaces `saftDyadicSpace S` together with `sincScalingLp` form a
genuine Special Affine Multiresolution Analysis (`IsSAMRA`). -/
theorem isSAMRA_saftDyadicSpace (S : SAFTParam) (hB : 0 < S.b) :
    IsSAMRA S (saftDyadicSpace S) sincScalingLp :=
  ⟨isClosed_saftDyadicSpace S,
    saftDyadicSpace_mono S hB,
    mem_saftDyadicSpace_iff_saftDilate2Unscaled S,
    iInter_saftDyadicSpace_eq_singleton_zero S,
    closure_iUnion_saftDyadicSpace_eq_univ S hB,
    ⟨saftDyadicHilbertBasis S hB 0, coe_saftDyadicHilbertBasis S hB 0⟩⟩

/-- **Remark 3.2, basis reduction**: for the standard Fourier parameter
`S = SAFTParam.fourier`, the level-0 SAFT atoms `saftAtomLp S φ 0 n` reduce to the classical
integer translates `Gabor.translateLp (n : ℝ) φ`. -/
theorem saftAtomLp_fourier_zero (φ : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    saftAtomLp SAFTParam.fourier φ 0 n = Gabor.translateLp (n : ℝ) φ := by
  simp [saftAtomLp_def, saftChirpEquiv_def, saftPreChirpLIE_def]
  rfl

/-- **Remark 3.2, dilation reduction**: for the standard Fourier parameter
`S = SAFTParam.fourier`, the unscaled dyadic SAFT dilation `saftDilate2Unscaled` reduces to the
classical unscaled dilation `unscaledDilateCLM 2` (`f(x) ↦ f(2x)`). -/
theorem saftDilate2Unscaled_fourier :
    saftDilate2Unscaled SAFTParam.fourier = unscaledDilateCLM 2 two_ne_zero := by
  rw [saftDilate2Unscaled_def, SAFTParam.fourier_a, SAFTParam.fourier_p, SAFTParam.fourier_b]
  simp

end Papers.arxiv_2510_09612
