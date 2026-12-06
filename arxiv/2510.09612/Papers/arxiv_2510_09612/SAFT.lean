module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vikash K. Sahu, Waseem Z. Lone, and Amit K. Verma, "Special-Affine Wavelets: Multi-Resolution
Analysis and Function Approximation in L^2(R)", arXiv:2510.09612,
https://arxiv.org/abs/2510.09612. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.LinearCanonicalTransform.OneDim
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Special Affine Fourier Transform (SAFT)

This module formalizes the one-dimensional Special Affine Fourier Transform (SAFT) from Section 2
(Preliminaries) of Sahu, Lone, and Verma (`arXiv:2510.09612`, `Vikash_Affine.tex`, lines 177–276),
together with the unitary chirp conjugation framework connecting SAFT multiresolution analysis to
classical `L²(ℝ)` Fourier and dilation theory.

## Main declarations

* `Papers.arxiv_2510_09612.SAFTParam`, `Papers.arxiv_2510_09612.SAFTParam.toSL2`,
  `Papers.arxiv_2510_09612.SAFTParam.inv`, `Papers.arxiv_2510_09612.SAFTParam.inv_inv`,
  `Papers.arxiv_2510_09612.SAFTParam.fourier`, `Papers.arxiv_2510_09612.SAFTParam.exampleOne`,
  `Papers.arxiv_2510_09612.SAFTParam.exampleTwo`: augmented parameter matrices `S = [M | Λ]` with
  `det M = 1` and `b ≠ 0`, exact group inverse `S⁻¹ = [M⁻¹ | -M⁻¹ Λ]`, and canonical examples.
* `Papers.arxiv_2510_09612.saftKernel`, `Papers.arxiv_2510_09612.saftPrefactor`,
  `Papers.arxiv_2510_09612.saftKernel_inv_eq_conj`,
  `Papers.arxiv_2510_09612.saftPrefactor_mul_saftKernel_inv`,
  `Papers.arxiv_2510_09612.not_saftKernel_inv_eq_conj_unsigned`,
  `Papers.arxiv_2510_09612.saftIntegral`:
  SAFT integral kernel, inverse prefactor, exact inverse kernel identity, unsigned `Λ⁻¹`
  counterexample, and pointwise SAFT integral.
* `Papers.arxiv_2510_09612.quadLinChirpLIE`, `Papers.arxiv_2510_09612.saftPreChirpLIE`,
  `Papers.arxiv_2510_09612.saftChirpEquiv`, `Papers.arxiv_2510_09612.saftPostChirpLIE`,
  `Papers.arxiv_2510_09612.unitScalarLIE`, `Papers.arxiv_2510_09612.saftLIE`,
  `Papers.arxiv_2510_09612.saftLIE_parseval`, `Papers.arxiv_2510_09612.saftLIE_saftChirpEquiv`,
  `Papers.arxiv_2510_09612.coeFn_saftLIE_toLp`, `Papers.arxiv_2510_09612.saftLIE_symm_eq`,
  `Papers.arxiv_2510_09612.saftPrefactor_smul_saftLIE_inv_comp`,
  `Papers.arxiv_2510_09612.coeFn_eq_saftPrefactor_mul_saftIntegral_inv`,
  `Papers.arxiv_2510_09612.saftLIE_eq_lct1DLIE`: unitary quadratic-linear chirp multiplication,
  the unitary `L²(ℝ)` SAFT operator via Bochner–Plancherel and dilation, `L¹ ∩ L²` integral
  agreement, exact `L²` inversion, and LCT specialization.
* `Papers.arxiv_2510_09612.unscaledDilateCLM`,
  `Papers.arxiv_2510_09612.saftIntegral_comp_mul_left`,
  `Papers.arxiv_2510_09612.saftLIE_unscaledDilateCLM`,
  `Papers.arxiv_2510_09612.saftIntegral_chirp_comp_mul_left`,
  `Papers.arxiv_2510_09612.saftLIE_chirp_unscaledDilateCLM`,
  `Papers.arxiv_2510_09612.not_saftIntegral_eq_with_D_typo`,
  `Papers.arxiv_2510_09612.saftDilate2LIE`, `Papers.arxiv_2510_09612.saftDilate2Unscaled`,
  `Papers.arxiv_2510_09612.saftDilate2LIE_saftChirpEquiv`:
  dilation-modulation identities (both pointwise and on `L²(ℝ)`), counterexample to the `2 D x`
  typographical discrepancy, dyadic SAFT dilation operators, and conjugation with `saftChirpEquiv`.

## Source correspondence

Corresponds to `Vikash_Affine.tex`, Section 2:
* `\label{S2D1}`, `\eqref{S2E1}`–`\eqref{S2E2}` (lines 182–196): `SAFTParam`, `saftKernel`,
  `saftIntegral`.
* `\eqref{S2E3}` and `\label{S2R2}` (lines 197–210): `SAFTParam.inv`, `saftPrefactor`,
  `saftKernel_inv_eq_conj`, `saftPrefactor_mul_saftKernel_inv`, `saftLIE_symm_eq`,
  `saftPrefactor_smul_saftLIE_inv_comp`, `coeFn_eq_saftPrefactor_mul_saftIntegral_inv`.
* `\eqref{1}` (line 214): `saftLIE_parseval`, `norm_saftLIE`.
* `\label{S2L3}` and `\eqref{S2E4}`–`\eqref{S2E5}` (lines 219–276): `saftIntegral_comp_mul_left`,
  `saftLIE_unscaledDilateCLM`, `saftIntegral_chirp_comp_mul_left`,
  `saftLIE_chirp_unscaledDilateCLM`.
* Concrete matrix examples (lines 826–827): `SAFTParam.exampleOne`, `SAFTParam.exampleTwo`.

## Formalization Notes

* Line 206 writes the inverse affine parameter as `\Lambda^{-1} = (Dp - Bq, Aq - Cp)^\top`,
  omitting the minus sign in `-M^{-1}\Lambda = (Bq - Dp, Cp - Aq)^\top`, and Remark `\label{S2R2}`
  (line 209) writes `\mathcal{K}_{S^{-1}}(x, \zeta)` on the left-hand side instead of
  `\mathcal{K}_{S^{-1}}(\zeta, x)`. The counterexample `not_saftKernel_inv_eq_conj_unsigned`
  witnesses the sign omission on `SAFTParam.exampleOne`, and `SAFTParam.inv` /
  `saftKernel_inv_eq_conj` formalize the repaired statements.
* Equation `\eqref{S2E4}` (line 224) writes `2Dx(\frac{1}{a}-1)` inside the chirp on the
  right-hand side instead of `2px(\frac{1}{a}-1)` (whereas the proof on lines 251–260 uses `p`).
  The counterexample `not_saftIntegral_eq_with_D_typo` refutes the `2Dx` version on a parameter
  satisfying all standing hypotheses (`det M = 1`, `B > 0`), and `saftIntegral_comp_mul_left` /
  `saftLIE_unscaledDilateCLM` prove the repaired identity.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal InnerProductSpace MatrixGroups Real

namespace Papers.arxiv_2510_09612

/-! ### Private helpers -/

private lemma lctNormConst_neg {b : ℝ} (hb : b ≠ 0) :
    lctNormConst (-b) = star (lctNormConst b) := by
  rw [lctNormConst_eq (neg_ne_zero.mpr hb), lctNormConst_eq hb, abs_neg, star_mul, star_mul]
  simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, lctPhaseFactor_neg hb]
  have hstar : (starRingEnd ℂ) (lctPhaseFactor b) = (lctPhaseFactor b)⁻¹ := by
    rw [lctPhaseFactor_eq_exp_sign hb, ← Complex.exp_conj]
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
    rw [← Complex.exp_neg, neg_neg]
  rw [hstar]
  ring

private lemma lp2_eq_of_schwartz
    {T₁ T₂ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)}
    (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    (heq : ∀ φ : SchwartzMap ℝ ℂ, T₁ (φ.toLp 2) = T₂ (φ.toLp 2))
    (f : Lp ℂ 2 (volume : Measure ℝ)) : T₁ f = T₂ f :=
  (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on (p := fun g ↦ T₁ g = T₂ g) f (isClosed_eq h₁ h₂) heq

private lemma dilate_bochnerPlancherelEquiv (c : ℝ) (hc : c ≠ 0)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (Lp.bochnerPlancherelEquiv ℝ ℂ g) =
      Lp.bochnerPlancherelEquiv ℝ ℂ
        (Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc) g) := by
  refine lp2_eq_of_schwartz
    ((Lp.dilateLinearIsometryEquiv ℝ ℂ c hc).continuous.comp
      (Lp.bochnerPlancherelEquiv ℝ ℂ).continuous)
    ((Lp.bochnerPlancherelEquiv ℝ ℂ).continuous.comp
      (Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc)).continuous)
    (fun φ ↦ ?_) g
  have htoLp : φ.toLp 2 (μ := volume) = (φ.memLp 2 volume).toLp (φ : ℝ → ℂ) :=
    Lp.ext_iff.mpr ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm)
  let ψ : ℝ → ℂ := fun x ↦ (|c⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) • φ (c⁻¹ * x)
  have hψ_int : Integrable ψ volume :=
    (φ.integrable.comp_mul_left' (inv_ne_zero hc)).smul
      (|c⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ)
  have hψ₂ : MemLp ψ 2 volume := by
    simpa [ψ, smul_eq_mul] using (φ.memLp 2 volume).unitaryDilate (inv_ne_zero hc)
  have hdil_φ : Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc) (φ.toLp 2) =
      hψ₂.toLp ψ := by
    apply Lp.ext_iff.mpr
    have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ c⁻¹ • x) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hc)
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv c⁻¹ (inv_ne_zero hc) (φ.toLp 2),
      hqmp.ae_eq_comp (φ.coeFn_toLp 2 volume), hψ₂.coeFn_toLp] with x h1 h2 h3
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, h3]
    rfl
  dsimp only [Function.comp_apply]
  rw [hdil_φ]
  apply Lp.ext_iff.mpr
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ c • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  have hL1 := Lp.coeFn_dilateLinearIsometryEquiv c hc
    (Lp.bochnerPlancherelEquiv ℝ ℂ ((φ.memLp 2 volume).toLp (φ : ℝ → ℂ)))
  have hL2 := hqmp.ae_eq_comp (φ.integrable.coeFn_bochnerPlancherelEquiv_toLp (φ.memLp 2 volume))
  have hR := hψ_int.coeFn_bochnerPlancherelEquiv_toLp hψ₂
  filter_upwards [hL1, hL2, hR] with ξ h1 h2 h3
  dsimp only [Function.comp_apply] at h2
  rw [htoLp, h1, h2, h3, bochnerFourier_apply, bochnerFourier_apply, Module.finrank_self,
    Nat.cast_one, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  have hpull : ∫ x : ℝ, Complex.exp (-((⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • ψ x =
      ((|c⁻¹| ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp (-((⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ (c⁻¹ * x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [ψ]
    rw [smul_eq_mul, Complex.real_smul, Module.finrank_self, Nat.cast_one, mul_left_comm]
  rw [hpull]
  have hchg := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ Complex.exp (-((⟪c * y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ y) c⁻¹
  have hsimp : (fun x : ℝ ↦
      Complex.exp (-((⟪c * (c⁻¹ * x), ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ (c⁻¹ * x)) =
      fun x : ℝ ↦ Complex.exp (-((⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ (c⁻¹ * x) := by
    funext x
    rw [mul_inv_cancel_left₀ hc]
  rw [hsimp] at hchg
  rw [hchg, inv_inv, Complex.real_smul, smul_eq_mul]
  have hinner : ∫ y : ℝ, Complex.exp (-((⟪c * y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ y =
      ∫ x : ℝ, Complex.exp (-((⟪x, c • ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ x := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
    congr 2
    simp only [smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [hinner]
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hpow : |c⁻¹| ^ (1 / 2 : ℝ) * |c| = |c| ^ (1 / 2 : ℝ) := by
    rw [abs_inv, Real.inv_rpow hc_pos.le, ← Real.rpow_neg hc_pos.le]
    nth_rw 2 [← Real.rpow_one |c|]
    rw [← Real.rpow_add hc_pos]
    congr 1; norm_num
  have hpow_c : ((|c⁻¹| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((|c| : ℝ) : ℂ) =
      ((|c| ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast hpow
  linear_combination
    (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      (∫ x : ℝ, Complex.exp (-((⟪x, c • ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ x) * hpow_c.symm

/-! ### 1. SAFT parameter matrices -/

/-- Augmented unimodular parameter matrix `S = [M | Λ]` for the 1D Special Affine Fourier
Transform, consisting of `M = [[a, b], [c, d]] ∈ SL(2, ℝ)` with `b ≠ 0` and affine shift
`Λ = (p, q)ᵀ`. -/
@[ext]
structure SAFTParam where
  /-- Top-left entry `A` of the core unimodular matrix. -/
  a : ℝ
  /-- Top-right entry `B` of the core unimodular matrix (assumed nonzero). -/
  b : ℝ
  /-- Bottom-left entry `C` of the core unimodular matrix. -/
  c : ℝ
  /-- Bottom-right entry `D` of the core unimodular matrix. -/
  d : ℝ
  /-- First affine parameter `p`. -/
  p : ℝ
  /-- Second affine parameter `q`. -/
  q : ℝ
  /-- Unimodularity condition `a * d - b * c = 1`. -/
  det_eq_one : a * d - b * c = 1
  /-- Nondegeneracy condition `b ≠ 0`. -/
  b_ne_zero : b ≠ 0

/-- The core `SL(2, ℝ)` matrix `[[S.a, S.b], [S.c, S.d]]` associated with `S : SAFTParam`. -/
def SAFTParam.toSL2 (S : SAFTParam) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => S.a
    | 0, 1 => S.b
    | 1, 0 => S.c
    | 1, 1 => S.d,
  by rw [Matrix.det_fin_two]; simpa using S.det_eq_one⟩

@[simp]
theorem SAFTParam.toSL2_zero_zero (S : SAFTParam) : S.toSL2 0 0 = S.a := by rfl

@[simp]
theorem SAFTParam.toSL2_zero_one (S : SAFTParam) : S.toSL2 0 1 = S.b := by rfl

@[simp]
theorem SAFTParam.toSL2_one_zero (S : SAFTParam) : S.toSL2 1 0 = S.c := by rfl

@[simp]
theorem SAFTParam.toSL2_one_one (S : SAFTParam) : S.toSL2 1 1 = S.d := by rfl

/-- Group inverse `S⁻¹ = [M⁻¹ | -M⁻¹ Λ]` of a SAFT parameter `S`, with entries
`M⁻¹ = [[d, -b], [-c, a]]` and `-M⁻¹ Λ = (b * q - d * p, c * p - a * q)ᵀ`. -/
def SAFTParam.inv (S : SAFTParam) : SAFTParam where
  a := S.d
  b := -S.b
  c := -S.c
  d := S.a
  p := S.b * S.q - S.d * S.p
  q := S.c * S.p - S.a * S.q
  det_eq_one := by linear_combination S.det_eq_one
  b_ne_zero := neg_ne_zero.mpr S.b_ne_zero

@[simp]
theorem SAFTParam.inv_a (S : SAFTParam) : S.inv.a = S.d := by rfl

@[simp]
theorem SAFTParam.inv_b (S : SAFTParam) : S.inv.b = -S.b := by rfl

@[simp]
theorem SAFTParam.inv_c (S : SAFTParam) : S.inv.c = -S.c := by rfl

@[simp]
theorem SAFTParam.inv_d (S : SAFTParam) : S.inv.d = S.a := by rfl

@[simp]
theorem SAFTParam.inv_p (S : SAFTParam) : S.inv.p = S.b * S.q - S.d * S.p := by rfl

@[simp]
theorem SAFTParam.inv_q (S : SAFTParam) : S.inv.q = S.c * S.p - S.a * S.q := by rfl

@[simp]
theorem SAFTParam.toSL2_inv (S : SAFTParam) : S.inv.toSL2 = S.toSL2⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

/-- Involution law `S.inv.inv = S` for the augmented affine group inverse. -/
@[simp]
theorem SAFTParam.inv_inv (S : SAFTParam) : S.inv.inv = S := by
  ext
  · rfl
  · simp
  · simp
  · rfl
  · have h := S.det_eq_one
    simp only [SAFTParam.inv_b, SAFTParam.inv_q, SAFTParam.inv_d, SAFTParam.inv_p]
    linear_combination S.p * h
  · have h := S.det_eq_one
    simp only [SAFTParam.inv_c, SAFTParam.inv_p, SAFTParam.inv_a, SAFTParam.inv_q]
    linear_combination S.q * h

/-- The standard Fourier quarter-turn parameter `[[0, 1 | 0], [-1, 0 | 0]]`. -/
def SAFTParam.fourier : SAFTParam where
  a := 0
  b := 1
  c := -1
  d := 0
  p := 0
  q := 0
  det_eq_one := by norm_num
  b_ne_zero := by norm_num

@[simp] theorem SAFTParam.fourier_a : SAFTParam.fourier.a = 0 := by rfl
@[simp] theorem SAFTParam.fourier_b : SAFTParam.fourier.b = 1 := by rfl
@[simp] theorem SAFTParam.fourier_c : SAFTParam.fourier.c = -1 := by rfl
@[simp] theorem SAFTParam.fourier_d : SAFTParam.fourier.d = 0 := by rfl
@[simp] theorem SAFTParam.fourier_p : SAFTParam.fourier.p = 0 := by rfl
@[simp] theorem SAFTParam.fourier_q : SAFTParam.fourier.q = 0 := by rfl

/-- First concrete SAFT parameter example `[[1, 1 | 2], [-1, 0 | -1]]`. -/
def SAFTParam.exampleOne : SAFTParam where
  a := 1
  b := 1
  c := -1
  d := 0
  p := 2
  q := -1
  det_eq_one := by norm_num
  b_ne_zero := by norm_num

@[simp] theorem SAFTParam.exampleOne_a : SAFTParam.exampleOne.a = 1 := by rfl
@[simp] theorem SAFTParam.exampleOne_b : SAFTParam.exampleOne.b = 1 := by rfl
@[simp] theorem SAFTParam.exampleOne_c : SAFTParam.exampleOne.c = -1 := by rfl
@[simp] theorem SAFTParam.exampleOne_d : SAFTParam.exampleOne.d = 0 := by rfl
@[simp] theorem SAFTParam.exampleOne_p : SAFTParam.exampleOne.p = 2 := by rfl
@[simp] theorem SAFTParam.exampleOne_q : SAFTParam.exampleOne.q = -1 := by rfl

/-- Second concrete SAFT parameter example `[[3, 2 | 1], [1, 1 | -2]]`. -/
def SAFTParam.exampleTwo : SAFTParam where
  a := 3
  b := 2
  c := 1
  d := 1
  p := 1
  q := -2
  det_eq_one := by norm_num
  b_ne_zero := by norm_num

@[simp] theorem SAFTParam.exampleTwo_a : SAFTParam.exampleTwo.a = 3 := by rfl
@[simp] theorem SAFTParam.exampleTwo_b : SAFTParam.exampleTwo.b = 2 := by rfl
@[simp] theorem SAFTParam.exampleTwo_c : SAFTParam.exampleTwo.c = 1 := by rfl
@[simp] theorem SAFTParam.exampleTwo_d : SAFTParam.exampleTwo.d = 1 := by rfl
@[simp] theorem SAFTParam.exampleTwo_p : SAFTParam.exampleTwo.p = 1 := by rfl
@[simp] theorem SAFTParam.exampleTwo_q : SAFTParam.exampleTwo.q = -2 := by rfl

/-! ### 2. SAFT kernel, prefactor, and pointwise integral -/

/-- Nondegenerate 1D SAFT integral kernel `K_S(x, ζ)` associated with `S : SAFTParam`. -/
def saftKernel (S : SAFTParam) (x ζ : ℝ) : ℂ :=
  lctNormConst S.b *
    Complex.exp ((((S.a * x ^ 2 + 2 * x * (S.p - ζ) - 2 * ζ * (S.d * S.p - S.b * S.q) +
      S.d * (ζ ^ 2 + S.p ^ 2)) / (2 * S.b) : ℝ) : ℂ) * Complex.I)

/-- Definitional unfolding of `saftKernel`. -/
theorem saftKernel_def (S : SAFTParam) (x ζ : ℝ) :
    saftKernel S x ζ =
      lctNormConst S.b *
        Complex.exp ((((S.a * x ^ 2 + 2 * x * (S.p - ζ) - 2 * ζ * (S.d * S.p - S.b * S.q) +
          S.d * (ζ ^ 2 + S.p ^ 2)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) := by rfl

/-- Evaluation formula for `saftKernel`. -/
@[simp, grind =]
theorem saftKernel_apply (S : SAFTParam) (x ζ : ℝ) :
    saftKernel S x ζ =
      lctNormConst S.b *
        Complex.exp ((((S.a * x ^ 2 + 2 * x * (S.p - ζ) - 2 * ζ * (S.d * S.p - S.b * S.q) +
          S.d * (ζ ^ 2 + S.p ^ 2)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) := by rfl

/-- Unit-modulus inverse SAFT prefactor
`exp(i * (c * d * p² + a * b * q² - 2 * a * d * p * q) / 2)`. -/
def saftPrefactor (S : SAFTParam) : ℂ :=
  Complex.exp ((((S.c * S.d * S.p ^ 2 + S.a * S.b * S.q ^ 2 -
    2 * S.a * S.d * S.p * S.q) / 2 : ℝ) : ℂ) * Complex.I)

/-- Definitional unfolding of `saftPrefactor`. -/
theorem saftPrefactor_def (S : SAFTParam) :
    saftPrefactor S =
      Complex.exp ((((S.c * S.d * S.p ^ 2 + S.a * S.b * S.q ^ 2 -
        2 * S.a * S.d * S.p * S.q) / 2 : ℝ) : ℂ) * Complex.I) := by rfl

/-- The SAFT inversion prefactor has unit modulus. -/
@[simp]
theorem norm_saftPrefactor (S : SAFTParam) : ‖saftPrefactor S‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Product of `saftPrefactor S` and its complex conjugate equals `1`. -/
theorem saftPrefactor_mul_conj (S : SAFTParam) : saftPrefactor S * star (saftPrefactor S) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', norm_saftPrefactor, Complex.ofReal_one, one_pow]

/-- Exact inverse-kernel conjugate identity:
`saftKernel S.inv ζ x = star (saftPrefactor S * saftKernel S x ζ)`. -/
theorem saftKernel_inv_eq_conj (S : SAFTParam) (x ζ : ℝ) :
    saftKernel S.inv ζ x = star (saftPrefactor S * saftKernel S x ζ) := by
  rw [saftKernel_apply, saftKernel_apply, saftPrefactor_def, SAFTParam.inv_b,
    lctNormConst_neg S.b_ne_zero]
  simp only [SAFTParam.inv_a, SAFTParam.inv_d, SAFTParam.inv_p, SAFTParam.inv_q]
  have hrhs :
      star
          (Complex.exp
              ((((S.c * S.d * S.p ^ 2 + S.a * S.b * S.q ^ 2 -
                  2 * S.a * S.d * S.p * S.q) / 2 : ℝ) : ℂ) * Complex.I) *
            (lctNormConst S.b *
              Complex.exp
                ((((S.a * x ^ 2 + 2 * x * (S.p - ζ) - 2 * ζ * (S.d * S.p - S.b * S.q) +
                    S.d * (ζ ^ 2 + S.p ^ 2)) / (2 * S.b) : ℝ) : ℂ) * Complex.I))) =
        star (lctNormConst S.b) *
          (star
              (Complex.exp
                ((((S.a * x ^ 2 + 2 * x * (S.p - ζ) - 2 * ζ * (S.d * S.p - S.b * S.q) +
                    S.d * (ζ ^ 2 + S.p ^ 2)) / (2 * S.b) : ℝ) : ℂ) * Complex.I)) *
            star
              (Complex.exp
                ((((S.c * S.d * S.p ^ 2 + S.a * S.b * S.q ^ 2 -
                    2 * S.a * S.d * S.p * S.q) / 2 : ℝ) : ℂ) * Complex.I))) := by
    simp only [star_mul]; ring
  rw [hrhs]
  congr 1
  simp only [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul]
  rw [← add_mul, ← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_add]
  congr 2
  have hb : S.b ≠ 0 := S.b_ne_zero
  have hdet : S.a * S.d - S.b * S.c = 1 := S.det_eq_one
  have hdp : S.a * (S.b * S.q - S.d * S.p) - (-S.b) * (S.c * S.p - S.a * S.q) = -S.p := by
    linear_combination -S.p * hdet
  have hconst : S.a * (S.b * S.q - S.d * S.p) ^ 2 - S.d * S.p ^ 2 =
      S.b * (S.c * S.d * S.p ^ 2 + S.a * S.b * S.q ^ 2 - 2 * S.a * S.d * S.p * S.q) := by
    linear_combination S.d * S.p ^ 2 * hdet
  rw [hdp]
  field_simp [hb]
  linear_combination -hconst

/-- Inverse kernel scaled by `saftPrefactor S` equals the conjugate forward kernel:
`saftPrefactor S * saftKernel S.inv ζ x = star (saftKernel S x ζ)`. -/
theorem saftPrefactor_mul_saftKernel_inv (S : SAFTParam) (x ζ : ℝ) :
    saftPrefactor S * saftKernel S.inv ζ x = star (saftKernel S x ζ) := by
  rw [saftKernel_inv_eq_conj, star_mul, ← mul_assoc, mul_comm (saftPrefactor S), mul_assoc,
    saftPrefactor_mul_conj, mul_one]

/-- Counterexample showing that omitting the minus sign in `Λ⁻¹` (`Λ⁻¹ = (Dp - Bq, Aq - Cp)ᵀ`)
breaks the inverse-kernel conjugate identity on `SAFTParam.exampleOne`. -/
theorem not_saftKernel_inv_eq_conj_unsigned :
    let S := SAFTParam.exampleOne
    let S_unsigned : SAFTParam :=
      { a := S.d
        b := -S.b
        c := -S.c
        d := S.a
        p := S.d * S.p - S.b * S.q
        q := S.a * S.q - S.c * S.p
        det_eq_one := by simp [S, SAFTParam.exampleOne]
        b_ne_zero := by simp [S, SAFTParam.exampleOne] }
    saftKernel S_unsigned 0 1 ≠ star (saftPrefactor S * saftKernel S 1 0) := by
  intro S S_unsigned heq
  rw [saftKernel_apply, saftKernel_apply, saftPrefactor_def] at heq
  have hnorm_lct : lctNormConst (-1) ≠ 0 := by
    intro h0
    have h1 := norm_lctNormConst (b := (-1 : ℝ)) (by norm_num)
    rw [h0, norm_zero] at h1
    exact (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') h1.symm
  have hlhs : (S_unsigned.a * 0 ^ 2 + 2 * 0 * (S_unsigned.p - 1) -
      2 * 1 * (S_unsigned.d * S_unsigned.p - S_unsigned.b * S_unsigned.q) +
      S_unsigned.d * (1 ^ 2 + S_unsigned.p ^ 2)) / (2 * S_unsigned.b) = 1 := by
    simp [S_unsigned, S, SAFTParam.exampleOne]; norm_num
  have hsb : S_unsigned.b = -1 := by simp [S_unsigned, S, SAFTParam.exampleOne]
  have hrhs1 : (S.c * S.d * S.p ^ 2 + S.a * S.b * S.q ^ 2 - 2 * S.a * S.d * S.p * S.q) / 2 =
      1 / 2 := by
    simp [S, SAFTParam.exampleOne]
  have hrhs2 : (S.a * 1 ^ 2 + 2 * 1 * (S.p - 0) - 2 * 0 * (S.d * S.p - S.b * S.q) +
      S.d * (0 ^ 2 + S.p ^ 2)) / (2 * S.b) = 5 / 2 := by
    simp [S, SAFTParam.exampleOne]; norm_num
  have hsb0 : S.b = 1 := by rfl
  rw [hlhs, hsb, hrhs1, hrhs2, hsb0] at heq
  rw [star_mul, star_mul, mul_comm (star (Complex.exp _)) (star (lctNormConst 1)), mul_assoc,
    ← lctNormConst_neg one_ne_zero] at heq
  have hexp := mul_left_cancel₀ hnorm_lct heq
  simp only [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg] at hexp
  have hexp' : Complex.exp Complex.I = Complex.exp (-(3 : ℂ) * Complex.I) := by
    convert hexp using 2
    · push_cast; ring
    · push_cast; ring
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp'
  obtain ⟨n, hn⟩ := hexp'
  have hre : (4 : ℝ) = (n : ℝ) * (2 * Real.pi) := by
    have h4 : (((4 : ℝ) : ℂ) * Complex.I) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination hn
    simpa using congr_arg Complex.im h4
  have hpi : Real.pi > 3 := Real.pi_gt_three
  rcases le_or_gt n 0 with hn0 | hn1
  · have : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hn0
    nlinarith [Real.pi_pos]
  · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith

/-- Pointwise SAFT integral `∫ x, f x * saftKernel S x ζ`. -/
def saftIntegral (S : SAFTParam) (f : ℝ → ℂ) (ζ : ℝ) : ℂ :=
  ∫ x : ℝ, f x * saftKernel S x ζ

/-- Definitional unfolding of `saftIntegral`. -/
theorem saftIntegral_def (S : SAFTParam) (f : ℝ → ℂ) (ζ : ℝ) :
    saftIntegral S f ζ = ∫ x : ℝ, f x * saftKernel S x ζ := by rfl

/-- Evaluation formula for `saftIntegral`. -/
@[simp, grind =]
theorem saftIntegral_apply (S : SAFTParam) (f : ℝ → ℂ) (ζ : ℝ) :
    saftIntegral S f ζ = ∫ x : ℝ, f x * saftKernel S x ζ := by rfl

/-! ### 3. Unitary chirp multiplication and unitary `L²` SAFT -/

private def quadLinChirpFun (α β γ : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (((α * x ^ 2 + β * x + γ : ℝ) : ℂ) * Complex.I)

private lemma continuous_quadLinChirpFun (α β γ : ℝ) :
    Continuous (quadLinChirpFun α β γ) := by
  unfold quadLinChirpFun; fun_prop

private lemma norm_quadLinChirpFun (α β γ x : ℝ) : ‖quadLinChirpFun α β γ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma memLp_quadLinChirp (α β γ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun x ↦ quadLinChirpFun α β γ x * f x) 2 volume :=
  (Lp.memLp f).mono
    ((continuous_quadLinChirpFun α β γ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (.of_forall fun x ↦ by rw [norm_mul, norm_quadLinChirpFun, one_mul])

private def quadLinChirpLI (α β γ : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := (memLp_quadLinChirp α β γ f).toLp (fun x ↦ quadLinChirpFun α β γ x * f x)
  map_add' f g := by
    apply Lp.ext_iff.mpr
    let F := (memLp_quadLinChirp α β γ (f + g)).toLp (fun x ↦ quadLinChirpFun α β γ x * (f + g) x)
    let F1 := (memLp_quadLinChirp α β γ f).toLp (fun x ↦ quadLinChirpFun α β γ x * f x)
    let F2 := (memLp_quadLinChirp α β γ g).toLp (fun x ↦ quadLinChirpFun α β γ x * g x)
    filter_upwards [(memLp_quadLinChirp α β γ (f + g)).coeFn_toLp, Lp.coeFn_add F1 F2,
      (memLp_quadLinChirp α β γ f).coeFn_toLp, (memLp_quadLinChirp α β γ g).coeFn_toLp,
      Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext_iff.mpr
    let F1 := (memLp_quadLinChirp α β γ f).toLp (fun x ↦ quadLinChirpFun α β γ x * f x)
    filter_upwards [(memLp_quadLinChirp α β γ (c • f)).coeFn_toLp, Lp.coeFn_smul c F1,
      (memLp_quadLinChirp α β γ f).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
  norm_map' f := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    let F := (memLp_quadLinChirp α β γ f).toLp (fun x ↦ quadLinChirpFun α β γ x * f x)
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable F) (Lp.aestronglyMeasurable f) ?_
    filter_upwards [(memLp_quadLinChirp α β γ f).coeFn_toLp] with x hx
    rw [hx, norm_mul, norm_quadLinChirpFun, one_mul]

private lemma quadLinChirpLI_inv_comp (α β γ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    quadLinChirpLI (-α) (-β) (-γ) (quadLinChirpLI α β γ f) = f := by
  apply Lp.ext_iff.mpr
  dsimp only [quadLinChirpLI, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  filter_upwards [(memLp_quadLinChirp (-α) (-β) (-γ)
      ((memLp_quadLinChirp α β γ f).toLp _)).coeFn_toLp,
    (memLp_quadLinChirp α β γ f).coeFn_toLp] with x h1 h2
  rw [h1, h2, ← mul_assoc]
  have hmul : quadLinChirpFun (-α) (-β) (-γ) x * quadLinChirpFun α β γ x = 1 := by
    simp only [quadLinChirpFun, ← Complex.exp_add]
    rw [show (((-α * x ^ 2 + -β * x + -γ : ℝ) : ℂ) * Complex.I) +
        (((α * x ^ 2 + β * x + γ : ℝ) : ℂ) * Complex.I) = 0 by push_cast; ring,
      Complex.exp_zero]
  rw [hmul, one_mul]

/-- Unitary quadratic-linear chirp multiplication `f(x) ↦ exp(i * (α x² + β x + γ)) * f(x)` on
`Lp ℂ 2 (volume : Measure ℝ)`. -/
def quadLinChirpLIE (α β γ : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun := quadLinChirpLI α β γ
  invFun := quadLinChirpLI (-α) (-β) (-γ)
  left_inv := quadLinChirpLI_inv_comp α β γ
  right_inv f := by simpa using quadLinChirpLI_inv_comp (-α) (-β) (-γ) f
  map_add' := (quadLinChirpLI α β γ).map_add
  map_smul' := (quadLinChirpLI α β γ).map_smul
  norm_map' := (quadLinChirpLI α β γ).norm_map

/-- Almost-everywhere evaluation formula for `quadLinChirpLIE`. -/
theorem coeFn_quadLinChirpLIE (α β γ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(quadLinChirpLIE α β γ f) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ Complex.exp (((α * x ^ 2 + β * x + γ : ℝ) : ℂ) * Complex.I) * f x :=
  (memLp_quadLinChirp α β γ f).coeFn_toLp

/-- Inverse of `quadLinChirpLIE α β γ` is `quadLinChirpLIE (-α) (-β) (-γ)`. -/
@[simp]
theorem quadLinChirpLIE_symm (α β γ : ℝ) :
    (quadLinChirpLIE α β γ).symm = quadLinChirpLIE (-α) (-β) (-γ) := by
  ext f; rfl

/-- Composition of quadratic-linear chirp operators adds the phase coefficients. -/
theorem quadLinChirpLIE_comp (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    quadLinChirpLIE α₁ β₁ γ₁ (quadLinChirpLIE α₂ β₂ γ₂ f) =
      quadLinChirpLIE (α₁ + α₂) (β₁ + β₂) (γ₁ + γ₂) f := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_quadLinChirpLIE α₁ β₁ γ₁ _, coeFn_quadLinChirpLIE α₂ β₂ γ₂ f,
    coeFn_quadLinChirpLIE (α₁ + α₂) (β₁ + β₂) (γ₁ + γ₂) f] with x h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The zero-phase chirp `quadLinChirpLIE 0 0 0` is the identity equivalence. -/
@[simp]
theorem quadLinChirpLIE_zero :
    quadLinChirpLIE 0 0 0 = LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  apply LinearIsometryEquiv.ext
  intro f
  apply Lp.ext_iff.mpr
  rw [LinearIsometryEquiv.coe_refl, id_eq]
  filter_upwards [coeFn_quadLinChirpLIE 0 0 0 f] with x hx
  rw [hx]
  simp

private lemma quadLinChirpLIE_eq_smul_zero (α β γ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    quadLinChirpLIE α β γ f =
      Complex.exp ((γ : ℂ) * Complex.I) • quadLinChirpLIE α β 0 f := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_quadLinChirpLIE α β γ f,
    Lp.coeFn_smul (Complex.exp ((γ : ℂ) * Complex.I)) (quadLinChirpLIE α β 0 f),
    coeFn_quadLinChirpLIE α β 0 f] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Pre-Fourier quadratic-linear chirp factor `exp(i * (a x² + 2 p x) / (2 b))` for `saftLIE`. -/
def saftPreChirpLIE (S : SAFTParam) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  quadLinChirpLIE (S.a / (2 * S.b)) (S.p / S.b) 0

/-- Definitional unfolding of `saftPreChirpLIE`. -/
theorem saftPreChirpLIE_def (S : SAFTParam) :
    saftPreChirpLIE S = quadLinChirpLIE (S.a / (2 * S.b)) (S.p / S.b) 0 := by rfl

/-- Canonical chirp conjugation `(saftPreChirpLIE S).symm` multiplying a.e. by
`exp(-i * (a x² + 2 p x) / (2 b))`, linking classical `L²` MRA to SAFT MRA. -/
def saftChirpEquiv (S : SAFTParam) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (saftPreChirpLIE S).symm

/-- Definitional unfolding of `saftChirpEquiv`. -/
theorem saftChirpEquiv_def (S : SAFTParam) :
    saftChirpEquiv S = (saftPreChirpLIE S).symm := by rfl

/-- Almost-everywhere evaluation formula for `saftChirpEquiv`. -/
theorem coeFn_saftChirpEquiv (S : SAFTParam) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(saftChirpEquiv S g) : ℝ → ℂ) =ᵐ[volume] fun x ↦
      Complex.exp (-(((S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) * g x := by
  rw [saftChirpEquiv_def, saftPreChirpLIE_def, quadLinChirpLIE_symm, neg_zero]
  filter_upwards [coeFn_quadLinChirpLIE (-(S.a / (2 * S.b))) (-(S.p / S.b)) 0 g] with x hx
  rw [hx]
  congr 3
  have hb : S.b ≠ 0 := S.b_ne_zero
  push_cast
  field_simp [hb]
  ring

/-- Post-Fourier quadratic-linear chirp factor
`exp(i * (d ζ² - 2 ζ (d p - b q) + d p²) / (2 b))` for `saftLIE`. -/
def saftPostChirpLIE (S : SAFTParam) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  quadLinChirpLIE (S.d / (2 * S.b)) (-(S.d * S.p - S.b * S.q) / S.b) (S.d * S.p ^ 2 / (2 * S.b))

/-- Definitional unfolding of `saftPostChirpLIE`. -/
theorem saftPostChirpLIE_def (S : SAFTParam) :
    saftPostChirpLIE S =
      quadLinChirpLIE (S.d / (2 * S.b)) (-(S.d * S.p - S.b * S.q) / S.b)
        (S.d * S.p ^ 2 / (2 * S.b)) := by rfl

/-- Unitary scalar multiplication by a unit-modulus complex number `z` (`‖z‖ = 1`) on
`Lp ℂ 2 (volume : Measure ℝ)`. -/
def unitScalarLIE (z : ℂ) (hz : ‖z‖ = 1) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := z • f
  invFun f := z⁻¹ • f
  left_inv f := by
    have hnz : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
    dsimp only
    rw [smul_smul, inv_mul_cancel₀ hnz, one_smul]
  right_inv f := by
    have hnz : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ hnz, one_smul]
  map_add' f g := smul_add z f g
  map_smul' c f := (smul_comm c z f).symm
  norm_map' f := by change ‖z • f‖ = ‖f‖; rw [norm_smul, hz, one_mul]

/-- Evaluation formula for `unitScalarLIE`. -/
@[simp]
theorem unitScalarLIE_apply (z : ℂ) (hz : ‖z‖ = 1) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    unitScalarLIE z hz f = z • f := by rfl

/-- Almost-everywhere evaluation formula for `unitScalarLIE`. -/
theorem coeFn_unitScalarLIE (z : ℂ) (hz : ‖z‖ = 1) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(unitScalarLIE z hz f) : ℝ → ℂ) =ᵐ[volume] fun x ↦ z * f x := by
  filter_upwards [Lp.coeFn_smul z f] with x hx
  simpa [unitScalarLIE_apply, smul_eq_mul] using hx

private lemma unitScalarLIE_symm_apply (z : ℂ) (hz : ‖z‖ = 1)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (unitScalarLIE z hz).symm f = z⁻¹ • f := by rfl

/-- Unitary `L²(ℝ)` Special Affine Fourier Transform `saftLIE S` constructed as the composition of
pre-chirp, Bochner–Plancherel Fourier transform, dilation by `S.b⁻¹`, post-chirp, and the
principal-branch phase factor `lctPhaseFactor S.b`. -/
def saftLIE (S : SAFTParam) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((saftPreChirpLIE S).trans (Lp.bochnerPlancherelEquiv ℝ ℂ)).trans
    ((Lp.dilateLinearIsometryEquiv ℝ ℂ S.b⁻¹ (inv_ne_zero S.b_ne_zero)).trans
      ((saftPostChirpLIE S).trans
        (unitScalarLIE (lctPhaseFactor S.b) (norm_lctPhaseFactor S.b_ne_zero))))

/-- Definitional unfolding of `saftLIE`. -/
theorem saftLIE_def (S : SAFTParam) :
    saftLIE S =
      ((saftPreChirpLIE S).trans (Lp.bochnerPlancherelEquiv ℝ ℂ)).trans
        ((Lp.dilateLinearIsometryEquiv ℝ ℂ S.b⁻¹ (inv_ne_zero S.b_ne_zero)).trans
          ((saftPostChirpLIE S).trans
            (unitScalarLIE (lctPhaseFactor S.b) (norm_lctPhaseFactor S.b_ne_zero)))) := by rfl

/-- Parseval's inner-product identity for the unitary SAFT:
`⟪saftLIE S f, saftLIE S g⟫_ℂ = ⟪f, g⟫_ℂ`. -/
theorem saftLIE_parseval (S : SAFTParam) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪saftLIE S f, saftLIE S g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (saftLIE S).inner_map_map f g

/-- Plancherel norm preservation for the unitary SAFT: `‖saftLIE S f‖ = ‖f‖`. -/
theorem norm_saftLIE (S : SAFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖saftLIE S f‖ = ‖f‖ :=
  (saftLIE S).norm_map f

/-- Conjugating `saftLIE S` by `saftChirpEquiv S` cancels the pre-chirp factor, reducing the SAFT
to post-chirp, dilation, and classical Bochner–Plancherel Fourier transform. -/
theorem saftLIE_saftChirpEquiv (S : SAFTParam) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    saftLIE S (saftChirpEquiv S g) =
      lctPhaseFactor S.b •
        saftPostChirpLIE S
          (Lp.dilateLinearIsometryEquiv ℝ ℂ S.b⁻¹ (inv_ne_zero S.b_ne_zero)
            (Lp.bochnerPlancherelEquiv ℝ ℂ g)) := by
  simp only [saftLIE_def, saftChirpEquiv_def, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, unitScalarLIE_apply]

/-- On `L¹(ℝ) ∩ L²(ℝ)`, the unitary `L²` SAFT `saftLIE S` agrees almost everywhere with the
pointwise integral `saftIntegral S f`. -/
theorem coeFn_saftLIE_toLp (S : SAFTParam) {f : ℝ → ℂ} (hf₁ : Integrable f volume)
    (hf₂ : MemLp f 2 volume) :
    (⇑(saftLIE S (hf₂.toLp f)) : ℝ → ℂ) =ᵐ[volume] saftIntegral S f := by
  let g : ℝ → ℂ := fun x ↦
    Complex.exp (((S.a / (2 * S.b) * x ^ 2 + S.p / S.b * x + 0 : ℝ) : ℂ) * Complex.I) * f x
  have hcont : Continuous (fun x : ℝ ↦
      Complex.exp (((S.a / (2 * S.b) * x ^ 2 + S.p / S.b * x + 0 : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  have hg₁ : Integrable g volume :=
    hf₁.norm.mono' (hcont.aestronglyMeasurable.mul hf₁.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        dsimp only [g]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hg₂ : MemLp g 2 volume :=
    hf₂.mono (hcont.aestronglyMeasurable.mul hf₂.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        dsimp only [g]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hpre : saftPreChirpLIE S (hf₂.toLp f) = hg₂.toLp g := by
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_quadLinChirpLIE (S.a / (2 * S.b)) (S.p / S.b) 0 (hf₂.toLp f),
      hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x h1 h2 h3
    dsimp only [g] at h3 ⊢
    rw [saftPreChirpLIE_def, h1, h2, h3]
  have hqmp : QuasiMeasurePreserving (fun ζ : ℝ ↦ S.b⁻¹ • ζ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero S.b_ne_zero)
  let bpg := Lp.bochnerPlancherelEquiv ℝ ℂ (hg₂.toLp g)
  let dbpg := Lp.dilateLinearIsometryEquiv ℝ ℂ S.b⁻¹ (inv_ne_zero S.b_ne_zero) bpg
  have hdil := Lp.coeFn_dilateLinearIsometryEquiv S.b⁻¹ (inv_ne_zero S.b_ne_zero) bpg
  have hbp := hqmp.ae_eq_comp (hg₁.coeFn_bochnerPlancherelEquiv_toLp hg₂)
  have hpost := coeFn_quadLinChirpLIE (S.d / (2 * S.b)) (-(S.d * S.p - S.b * S.q) / S.b)
    (S.d * S.p ^ 2 / (2 * S.b)) dbpg
  have hunit := coeFn_unitScalarLIE (lctPhaseFactor S.b) (norm_lctPhaseFactor S.b_ne_zero)
    (saftPostChirpLIE S dbpg)
  filter_upwards [hunit, hpost, hdil, hbp] with ζ h1 h2 h3 h4
  rw [saftLIE_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hpre]
  dsimp only [Function.comp_apply] at h4
  rw [h1, saftPostChirpLIE_def, h2, h3, h4, bochnerFourier_apply, Module.finrank_self,
    Nat.cast_one, Complex.real_smul, smul_eq_mul, saftIntegral_apply]
  have hbabs : |S.b⁻¹| ^ ((1 : ℝ) / 2) = |S.b| ^ (-(1 / 2 : ℝ)) := by
    rw [abs_inv, Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)]
  have h2pi : (((2 * Real.pi : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ := by
    have hpos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    exact_mod_cast (show (2 * Real.pi) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ by
      rw [← Real.rpow_neg_one, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
      congr 1; ring)
  rw [Complex.real_smul, hbabs, h2pi]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [g]
  rw [saftKernel_apply, lctNormConst_eq S.b_ne_zero, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have hexp :
      Complex.exp
          (((S.d / (2 * S.b) * ζ ^ 2 + -(S.d * S.p - S.b * S.q) / S.b * ζ +
              S.d * S.p ^ 2 / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (-((S.b⁻¹ * ζ * x : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((S.a / (2 * S.b) * x ^ 2 + S.p / S.b * x + 0 : ℝ) : ℂ) * Complex.I) *
            f x)) =
      f x *
        Complex.exp
          ((((S.a * x ^ 2 + 2 * x * (S.p - ζ) - 2 * ζ * (S.d * S.p - S.b * S.q) +
              S.d * (ζ ^ 2 + S.p ^ 2)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) := by
    calc
      Complex.exp
            (((S.d / (2 * S.b) * ζ ^ 2 + -(S.d * S.p - S.b * S.q) / S.b * ζ +
                S.d * S.p ^ 2 / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (-((S.b⁻¹ * ζ * x : ℝ) : ℂ) * Complex.I) *
            (Complex.exp
                (((S.a / (2 * S.b) * x ^ 2 + S.p / S.b * x + 0 : ℝ) : ℂ) * Complex.I) *
              f x))
        = f x *
            (Complex.exp
                (((S.d / (2 * S.b) * ζ ^ 2 + -(S.d * S.p - S.b * S.q) / S.b * ζ +
                    S.d * S.p ^ 2 / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((S.b⁻¹ * ζ * x : ℝ) : ℂ) * Complex.I) *
              Complex.exp
                (((S.a / (2 * S.b) * x ^ 2 + S.p / S.b * x + 0 : ℝ) : ℂ) * Complex.I)) := by ring
      _ = _ := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 2
          rw [← Complex.ofReal_neg, ← add_mul, ← add_mul, ← Complex.ofReal_add,
            ← Complex.ofReal_add]
          congr 2
          have hb : S.b ≠ 0 := S.b_ne_zero
          field_simp [hb]
          ring
  calc
    lctPhaseFactor S.b *
        (Complex.exp
            (((S.d / (2 * S.b) * ζ ^ 2 + -(S.d * S.p - S.b * S.q) / S.b * ζ +
                S.d * S.p ^ 2 / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          (((|S.b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
              (Complex.exp (-((S.b⁻¹ * ζ * x : ℝ) : ℂ) * Complex.I) *
                (Complex.exp
                    (((S.a / (2 * S.b) * x ^ 2 + S.p / S.b * x + 0 : ℝ) : ℂ) * Complex.I) *
                  f x)))))
      = lctPhaseFactor S.b * ((|S.b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          (Complex.exp
              (((S.d / (2 * S.b) * ζ ^ 2 + -(S.d * S.p - S.b * S.q) / S.b * ζ +
                  S.d * S.p ^ 2 / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (-((S.b⁻¹ * ζ * x : ℝ) : ℂ) * Complex.I) *
              (Complex.exp
                  (((S.a / (2 * S.b) * x ^ 2 + S.p / S.b * x + 0 : ℝ) : ℂ) * Complex.I) *
                f x))) := by ring
    _ = _ := by rw [hexp]; ring

/-- Exact `L²` inversion formula: `(saftLIE S).symm f = saftPrefactor S • saftLIE S.inv f`. -/
theorem saftLIE_symm_eq (S : SAFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (saftLIE S).symm f = saftPrefactor S • saftLIE S.inv f := by
  rw [saftLIE_def S, saftLIE_def S.inv]
  simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    unitScalarLIE_symm_apply, unitScalarLIE_apply, saftPostChirpLIE_def, saftPreChirpLIE_def,
    quadLinChirpLIE_symm, neg_zero, Lp.dilateLinearIsometryEquiv_symm,
    Lp.bochnerPlancherelEquiv_symm_eq, SAFTParam.inv_b, SAFTParam.inv_a, SAFTParam.inv_d,
    SAFTParam.inv_p, SAFTParam.inv_q]
  simp only [map_smul]
  rw [← lctPhaseFactor_neg S.b_ne_zero]
  have hpre :
      quadLinChirpLIE (-(S.d / (2 * S.b))) (-(-(S.d * S.p - S.b * S.q) / S.b))
          (-(S.d * S.p ^ 2 / (2 * S.b))) f =
        Complex.exp (((-(S.d * S.p ^ 2 / (2 * S.b)) : ℝ) : ℂ) * Complex.I) •
          quadLinChirpLIE (S.d / (2 * -S.b)) ((S.b * S.q - S.d * S.p) / -S.b) 0 f := by
    rw [quadLinChirpLIE_eq_smul_zero]
    rw [show -(S.d / (2 * S.b)) = S.d / (2 * -S.b) by ring,
      show -(-(S.d * S.p - S.b * S.q) / S.b) = (S.b * S.q - S.d * S.p) / -S.b by ring]
  rw [hpre]
  simp only [map_smul]
  rw [← dilate_bochnerPlancherelEquiv S.b⁻¹ (inv_ne_zero S.b_ne_zero)]
  have hdil_inv :
      Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
          (Lp.dilateLinearIsometryEquiv ℝ ℂ S.b⁻¹ (inv_ne_zero S.b_ne_zero)
            (Lp.bochnerPlancherelEquiv ℝ ℂ
              (quadLinChirpLIE (S.d / (2 * -S.b)) ((S.b * S.q - S.d * S.p) / -S.b) 0 f))) =
        Lp.dilateLinearIsometryEquiv ℝ ℂ (-S.b)⁻¹ (inv_ne_zero (neg_ne_zero.mpr S.b_ne_zero))
          (Lp.bochnerPlancherelEquiv ℝ ℂ
            (quadLinChirpLIE (S.d / (2 * -S.b)) ((S.b * S.q - S.d * S.p) / -S.b) 0 f)) := by
    rw [← LinearIsometryEquiv.trans_apply (Lp.dilateLinearIsometryEquiv ℝ ℂ S.b⁻¹ _),
      Lp.dilateLinearIsometryEquiv_trans]
    congr 2; ring
  rw [hdil_inv]
  have hpost :
      quadLinChirpLIE (-(S.a / (2 * S.b))) (-(S.p / S.b)) 0
          (Lp.dilateLinearIsometryEquiv ℝ ℂ (-S.b)⁻¹ (inv_ne_zero (neg_ne_zero.mpr S.b_ne_zero))
            (Lp.bochnerPlancherelEquiv ℝ ℂ
              (quadLinChirpLIE (S.d / (2 * -S.b)) ((S.b * S.q - S.d * S.p) / -S.b) 0 f))) =
        Complex.exp (((S.a * (S.b * S.q - S.d * S.p) ^ 2 / (2 * S.b) : ℝ) : ℂ) * Complex.I) •
          quadLinChirpLIE (S.a / (2 * -S.b))
            (-(S.a * (S.b * S.q - S.d * S.p) - -S.b * (S.c * S.p - S.a * S.q)) / -S.b)
            (S.a * (S.b * S.q - S.d * S.p) ^ 2 / (2 * -S.b))
            (Lp.dilateLinearIsometryEquiv ℝ ℂ (-S.b)⁻¹ (inv_ne_zero (neg_ne_zero.mpr S.b_ne_zero))
              (Lp.bochnerPlancherelEquiv ℝ ℂ
                (quadLinChirpLIE (S.d / (2 * -S.b)) ((S.b * S.q - S.d * S.p) / -S.b) 0 f))) := by
    rw [quadLinChirpLIE_eq_smul_zero _ _ (S.a * (S.b * S.q - S.d * S.p) ^ 2 / (2 * -S.b)),
      smul_smul, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    have hzero : S.a * (S.b * S.q - S.d * S.p) ^ 2 / (2 * S.b) +
        S.a * (S.b * S.q - S.d * S.p) ^ 2 / (2 * -S.b) = 0 := by ring
    rw [hzero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    have hdp : S.a * (S.b * S.q - S.d * S.p) - -S.b * (S.c * S.p - S.a * S.q) = -S.p := by
      linear_combination -S.p * S.det_eq_one
    rw [hdp]
    congr 2 <;> ring
  rw [hpost, smul_smul, smul_smul, mul_assoc (lctPhaseFactor (-S.b)), ← Complex.exp_add,
    ← add_mul, ← Complex.ofReal_add]
  have hphase_eq :
      -(S.d * S.p ^ 2 / (2 * S.b)) + S.a * (S.b * S.q - S.d * S.p) ^ 2 / (2 * S.b) =
        (S.c * S.d * S.p ^ 2 + S.a * S.b * S.q ^ 2 - 2 * S.a * S.d * S.p * S.q) / 2 := by
    have hb : S.b ≠ 0 := S.b_ne_zero
    have hdet : S.a * S.d - S.b * S.c = 1 := S.det_eq_one
    field_simp [hb]
    linear_combination S.d * S.p ^ 2 * hdet
  rw [hphase_eq, ← saftPrefactor_def, mul_comm _ (saftPrefactor S), mul_smul]

/-- Left-inverse composition identity `saftPrefactor S • saftLIE S.inv (saftLIE S f) = f`. -/
theorem saftPrefactor_smul_saftLIE_inv_comp (S : SAFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    saftPrefactor S • saftLIE S.inv (saftLIE S f) = f := by
  rw [← saftLIE_symm_eq, LinearIsometryEquiv.symm_apply_apply]

/-- Almost-everywhere inversion formula when `saftLIE S f` is integrable on `ℝ`:
`f(x) = saftPrefactor S * saftIntegral S.inv (saftLIE S f) x` almost everywhere. -/
theorem coeFn_eq_saftPrefactor_mul_saftIntegral_inv (S : SAFTParam)
    (f : Lp ℂ 2 (volume : Measure ℝ))
    (h_int : Integrable (⇑(saftLIE S f) : ℝ → ℂ) volume) :
    (⇑f : ℝ → ℂ) =ᵐ[volume] fun x ↦ saftPrefactor S * saftIntegral S.inv (⇑(saftLIE S f)) x := by
  let g := saftLIE S f
  have hg₂ : MemLp (⇑g : ℝ → ℂ) 2 volume := Lp.memLp g
  have htoLp : hg₂.toLp (⇑g : ℝ → ℂ) = g := Lp.ext_iff.mpr hg₂.coeFn_toLp
  have hinv := saftPrefactor_smul_saftLIE_inv_comp S f
  have hcoe := coeFn_saftLIE_toLp S.inv h_int hg₂
  rw [htoLp] at hcoe
  filter_upwards [Lp.coeFn_smul (saftPrefactor S) (saftLIE S.inv g), hcoe] with x h1 h2
  have h0 : (⇑f : ℝ → ℂ) x = (⇑(saftPrefactor S • saftLIE S.inv g) : ℝ → ℂ) x := by
    rw [← hinv]
  rw [h0, h1, Pi.smul_apply, smul_eq_mul, h2]

private lemma chirpMulLIE_eq_quadLinChirpLIE (r : ℝ) :
    chirpMulLIE r = quadLinChirpLIE (r / 2) 0 0 := by
  apply LinearIsometryEquiv.ext
  intro f
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_chirpMulLIE r f, coeFn_quadLinChirpLIE (r / 2) 0 0 f] with x h1 h2
  rw [h1, h2]
  congr 2
  push_cast
  ring

/-- When `S.p = 0` and `S.q = 0`, `saftLIE S` coincides with the 1D LCT operator
`lct1DLIE S.toSL2`. -/
theorem saftLIE_eq_lct1DLIE (S : SAFTParam) (hp : S.p = 0) (hq : S.q = 0) :
    saftLIE S = lct1DLIE S.toSL2 := by
  apply LinearIsometryEquiv.ext
  intro f
  have hb : S.toSL2 0 1 ≠ 0 := by simpa using S.b_ne_zero
  rw [lct1DLIE_eq_comp_of_ne_zero hb, angularFourierLIE_eq_bochnerPlancherelEquiv,
    scaleLIE_eq_dilateLinearIsometryEquiv]
  simp only [SAFTParam.toSL2_zero_one, SAFTParam.toSL2_one_one, SAFTParam.toSL2_zero_zero]
  rw [saftLIE_def]
  simp only [LinearIsometryEquiv.trans_apply, unitScalarLIE_apply]
  have hpre : saftPreChirpLIE S = chirpMulLIE (S.a / S.b) := by
    rw [saftPreChirpLIE_def, chirpMulLIE_eq_quadLinChirpLIE, hp, zero_div,
      show S.a / (2 * S.b) = S.a / S.b / 2 by ring]
  have hpost : saftPostChirpLIE S = chirpMulLIE (S.d / S.b) := by
    rw [saftPostChirpLIE_def, chirpMulLIE_eq_quadLinChirpLIE, hp, hq,
      show S.d / (2 * S.b) = S.d / S.b / 2 by ring,
      show -(S.d * 0 - S.b * 0) / S.b = 0 by ring,
      show S.d * (0 : ℝ) ^ 2 / (2 * S.b) = 0 by ring]
  rw [hpre, hpost]

/-! ### 4. Dilation-modulation lemma and dyadic SAFT dilation -/

/-- Unscaled `L²` dilation operator `f ↦ (x ↦ f (a * x))` on `Lp ℂ 2 (volume : Measure ℝ)`
for `a ≠ 0`. -/
def unscaledDilateCLM (a : ℝ) (ha : a ≠ 0) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (|a| ^ (-(1 / 2 : ℝ)) : ℝ) •
    (Lp.dilateLinearIsometryEquiv ℝ ℂ a ha).toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `unscaledDilateCLM`. -/
theorem unscaledDilateCLM_def (a : ℝ) (ha : a ≠ 0) :
    unscaledDilateCLM a ha =
      (|a| ^ (-(1 / 2 : ℝ)) : ℝ) •
        (Lp.dilateLinearIsometryEquiv ℝ ℂ a ha).toLinearIsometry.toContinuousLinearMap := by rfl

/-- Almost-everywhere evaluation formula for `unscaledDilateCLM`. -/
theorem coeFn_unscaledDilateCLM (a : ℝ) (ha : a ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(unscaledDilateCLM a ha f) : ℝ → ℂ) =ᵐ[volume] fun x ↦ f (a * x) := by
  have hcoe : unscaledDilateCLM a ha f =
      ((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • Lp.dilateLinearIsometryEquiv ℝ ℂ a ha f := by
    rw [unscaledDilateCLM_def, smul_apply, Complex.coe_smul]; rfl
  have hsmul := Lp.coeFn_smul ((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    (Lp.dilateLinearIsometryEquiv ℝ ℂ a ha f)
  have hdil := Lp.coeFn_dilateLinearIsometryEquiv a ha f
  filter_upwards [hsmul, hdil] with x h1 h2
  rw [hcoe, h1, Pi.smul_apply, h2, Module.finrank_self, Nat.cast_one, smul_eq_mul,
    Complex.real_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add (abs_pos.mpr ha)]
  simp

/-- Pointwise dilation-modulation identity for the SAFT integral (part (i), with repaired linear
chirp coefficient `2 p x (a⁻¹ - 1)`). -/
theorem saftIntegral_comp_mul_left (S : SAFTParam) {a : ℝ} (ha : a ≠ 0) (f : ℝ → ℂ) (ζ : ℝ) :
    saftIntegral S (fun x ↦ f (a * x)) ζ =
      ((|a|⁻¹ : ℝ) : ℂ) *
        Complex.exp ((((2 * ζ * (S.d * S.p - S.b * S.q) * (a⁻¹ - 1) -
          ζ ^ 2 * S.d * ((a ^ 2)⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        saftIntegral S (fun x ↦
          Complex.exp ((((S.a * x ^ 2 * ((a ^ 2)⁻¹ - 1) +
            2 * S.p * x * (a⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) * f x) (ζ / a) := by
  rw [saftIntegral_apply, saftIntegral_apply]
  have hchg := Measure.integral_comp_mul_left (fun u : ℝ ↦ f u * saftKernel S (u / a) ζ) a
  have hrew : (fun x : ℝ ↦ f (a * x) * saftKernel S x ζ) =
      fun x : ℝ ↦ f (a * x) * saftKernel S ((a * x) / a) ζ := by
    funext x; rw [mul_div_cancel_left₀ x ha]
  rw [hrew, hchg, abs_inv, Complex.real_smul, mul_assoc ((|a|⁻¹ : ℝ) : ℂ)]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [saftKernel_apply, saftKernel_apply]
  have hexp :
      f u * (lctNormConst S.b *
        Complex.exp ((((S.a * (u / a) ^ 2 + 2 * (u / a) * (S.p - ζ) -
          2 * ζ * (S.d * S.p - S.b * S.q) + S.d * (ζ ^ 2 + S.p ^ 2)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((((2 * ζ * (S.d * S.p - S.b * S.q) * (a⁻¹ - 1) -
        ζ ^ 2 * S.d * ((a ^ 2)⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
      (Complex.exp ((((S.a * u ^ 2 * ((a ^ 2)⁻¹ - 1) +
          2 * S.p * u * (a⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) * f u *
        (lctNormConst S.b *
          Complex.exp ((((S.a * u ^ 2 + 2 * u * (S.p - ζ / a) -
            2 * (ζ / a) * (S.d * S.p - S.b * S.q) + S.d * ((ζ / a) ^ 2 + S.p ^ 2)) /
            (2 * S.b) : ℝ) : ℂ) * Complex.I))) := by
    have hr :
        Complex.exp ((((2 * ζ * (S.d * S.p - S.b * S.q) * (a⁻¹ - 1) -
            ζ ^ 2 * S.d * ((a ^ 2)⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          (Complex.exp ((((S.a * u ^ 2 * ((a ^ 2)⁻¹ - 1) +
            2 * S.p * u * (a⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((S.a * u ^ 2 + 2 * u * (S.p - ζ / a) -
            2 * (ζ / a) * (S.d * S.p - S.b * S.q) + S.d * ((ζ / a) ^ 2 + S.p ^ 2)) /
            (2 * S.b) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((((S.a * (u / a) ^ 2 + 2 * (u / a) * (S.p - ζ) -
          2 * ζ * (S.d * S.p - S.b * S.q) + S.d * (ζ ^ 2 + S.p ^ 2)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul,
        ← Complex.ofReal_add, ← Complex.ofReal_add]
      congr 3
      have hb : S.b ≠ 0 := S.b_ne_zero
      field_simp [ha, hb]
      ring
    rw [← hr]; ring
  exact hexp

/-- Pointwise dilation-modulation identity for the SAFT integral (part (ii)). -/
theorem saftIntegral_chirp_comp_mul_left (S : SAFTParam) {a : ℝ} (ha : a ≠ 0)
    (f : ℝ → ℂ) (ζ : ℝ) :
    saftIntegral S (fun x ↦
        Complex.exp (-(((S.a * x ^ 2 * (1 - a ^ 2) +
          2 * x * S.p * (1 - a)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) * f (a * x)) ζ =
      ((|a|⁻¹ : ℝ) : ℂ) *
        Complex.exp ((((2 * ζ * (S.d * S.p - S.b * S.q) * (a⁻¹ - 1) -
          ζ ^ 2 * S.d * ((a ^ 2)⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        saftIntegral S f (ζ / a) := by
  let h : ℝ → ℂ := fun u ↦
    Complex.exp (-(((S.a * u ^ 2 * ((a ^ 2)⁻¹ - 1) +
      2 * S.p * u * (a⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) * f u
  have hcomp :
      (fun x : ℝ ↦
        Complex.exp (-(((S.a * x ^ 2 * (1 - a ^ 2) +
          2 * x * S.p * (1 - a)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) * f (a * x)) =
      fun x : ℝ ↦ h (a * x) := by
    funext x
    dsimp only [h]
    congr 2
    have hb : S.b ≠ 0 := S.b_ne_zero
    rw [← Complex.ofReal_neg, ← Complex.ofReal_neg]
    congr 2
    field_simp [ha, hb]
  rw [hcomp, saftIntegral_comp_mul_left S ha h ζ]
  congr 1
  rw [saftIntegral_apply, saftIntegral_apply]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only [h]
  congr 1
  rw [← mul_assoc, ← Complex.exp_add]
  have h0 :
      (((S.a * u ^ 2 * ((a ^ 2)⁻¹ - 1) + 2 * S.p * u * (a⁻¹ - 1)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I +
        -(((S.a * u ^ 2 * ((a ^ 2)⁻¹ - 1) + 2 * S.p * u * (a⁻¹ - 1)) /
          (2 * S.b) : ℝ) : ℂ) * Complex.I = 0 := by
    ring
  rw [h0, Complex.exp_zero, one_mul]

private lemma saftLIE_unscaledDilateCLM_eq (S : SAFTParam) {a : ℝ} (ha : a ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    saftLIE S (unscaledDilateCLM a ha f) =
      ((|a|⁻¹ : ℝ) : ℂ) •
        quadLinChirpLIE (-(S.d * ((a ^ 2)⁻¹ - 1)) / (2 * S.b))
          ((S.d * S.p - S.b * S.q) * (a⁻¹ - 1) / S.b) 0
          (unscaledDilateCLM a⁻¹ (inv_ne_zero ha)
            (saftLIE S (quadLinChirpLIE (S.a * ((a ^ 2)⁻¹ - 1) / (2 * S.b))
              (S.p * (a⁻¹ - 1) / S.b) 0 f))) := by
  refine lp2_eq_of_schwartz
    ((saftLIE S).continuous.comp (unscaledDilateCLM a ha).continuous)
    (Continuous.const_smul
      ((quadLinChirpLIE _ _ 0).continuous.comp
        ((unscaledDilateCLM a⁻¹ (inv_ne_zero ha)).continuous.comp
          ((saftLIE S).continuous.comp (quadLinChirpLIE _ _ 0).continuous)))
      ((|a|⁻¹ : ℝ) : ℂ))
    (fun φ ↦ ?_) f
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ a • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume ha
  let φ_dil : ℝ → ℂ := fun x ↦ φ (a * x)
  have hφ_dil₁ : Integrable φ_dil volume := φ.integrable.comp_mul_left' ha
  have hφ_dil₂ : MemLp φ_dil 2 volume := by
    refine (Lp.memLp (unscaledDilateCLM a ha (φ.toLp 2))).ae_eq ?_
    filter_upwards [coeFn_unscaledDilateCLM a ha (φ.toLp 2),
      hqmp.ae_eq_comp (φ.coeFn_toLp 2 volume)] with x h1 h2
    dsimp only [Function.comp_apply, smul_eq_mul] at h2
    rw [h1, h2]
  have h_dil_toLp : unscaledDilateCLM a ha (φ.toLp 2) = hφ_dil₂.toLp φ_dil := by
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_unscaledDilateCLM a ha (φ.toLp 2),
      hqmp.ae_eq_comp (φ.coeFn_toLp 2 volume), hφ_dil₂.coeFn_toLp] with x h1 h2 h3
    dsimp only [Function.comp_apply, smul_eq_mul] at h2
    rw [h1, h2, h3]
  let ψ : ℝ → ℂ := fun x ↦
    Complex.exp (((S.a * ((a ^ 2)⁻¹ - 1) / (2 * S.b) * x ^ 2 +
      S.p * (a⁻¹ - 1) / S.b * x + 0 : ℝ) : ℂ) * Complex.I) * φ x
  have hcont_ψ : Continuous (fun x : ℝ ↦
      Complex.exp (((S.a * ((a ^ 2)⁻¹ - 1) / (2 * S.b) * x ^ 2 +
        S.p * (a⁻¹ - 1) / S.b * x + 0 : ℝ) : ℂ) * Complex.I)) := by fun_prop
  have hψ₁ : Integrable ψ volume :=
    φ.integrable.norm.mono' (hcont_ψ.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        dsimp only [ψ]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hψ₂ : MemLp ψ 2 volume :=
    (φ.memLp 2 volume).mono (hcont_ψ.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        dsimp only [ψ]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have h_chirp_toLp :
      quadLinChirpLIE (S.a * ((a ^ 2)⁻¹ - 1) / (2 * S.b))
        (S.p * (a⁻¹ - 1) / S.b) 0 (φ.toLp 2) = hψ₂.toLp ψ := by
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_quadLinChirpLIE (S.a * ((a ^ 2)⁻¹ - 1) / (2 * S.b))
        (S.p * (a⁻¹ - 1) / S.b) 0 (φ.toLp 2),
      φ.coeFn_toLp 2 volume, hψ₂.coeFn_toLp] with x h1 h2 h3
    dsimp only [ψ] at h3 ⊢
    rw [h1, h2, h3]
  dsimp only [Function.comp_apply, Pi.smul_apply]
  rw [h_dil_toLp, h_chirp_toLp]
  apply Lp.ext_iff.mpr
  have hqmp_inv : QuasiMeasurePreserving (fun ζ : ℝ ↦ a⁻¹ • ζ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ha)
  let R1 := saftLIE S (hψ₂.toLp ψ)
  let R2 := unscaledDilateCLM a⁻¹ (inv_ne_zero ha) R1
  let R3 := quadLinChirpLIE (-(S.d * ((a ^ 2)⁻¹ - 1)) / (2 * S.b))
    ((S.d * S.p - S.b * S.q) * (a⁻¹ - 1) / S.b) 0 R2
  filter_upwards [coeFn_saftLIE_toLp S hφ_dil₁ hφ_dil₂, Lp.coeFn_smul ((|a|⁻¹ : ℝ) : ℂ) R3,
    coeFn_quadLinChirpLIE (-(S.d * ((a ^ 2)⁻¹ - 1)) / (2 * S.b))
      ((S.d * S.p - S.b * S.q) * (a⁻¹ - 1) / S.b) 0 R2,
    coeFn_unscaledDilateCLM a⁻¹ (inv_ne_zero ha) R1,
    hqmp_inv.ae_eq_comp (coeFn_saftLIE_toLp S hψ₁ hψ₂)] with ζ hL hR1 hR2 hR3 hR4
  dsimp only [Function.comp_apply, smul_eq_mul] at hR4
  rw [hL, hR1, Pi.smul_apply, smul_eq_mul, hR2, hR3, hR4]
  have h_ex := saftIntegral_comp_mul_left S ha (φ : ℝ → ℂ) ζ
  dsimp only [φ_dil]
  rw [h_ex, mul_assoc]
  congr 1
  congr 1
  · congr 3
    have hb : S.b ≠ 0 := S.b_ne_zero
    field_simp [hb]
    ring
  · rw [show ζ / a = a⁻¹ * ζ by ring]
    congr 1
    funext x
    dsimp only [ψ]
    congr 4
    have hb : S.b ≠ 0 := S.b_ne_zero
    field_simp [hb]
    ring

/-- Dilation-modulation identity on `Lp ℂ 2 (volume : Measure ℝ)` (repaired `2 p x` form of
Lemma `\label{S2L3}` (i)). -/
theorem saftLIE_unscaledDilateCLM (S : SAFTParam) {a : ℝ} (ha : a ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(saftLIE S (unscaledDilateCLM a ha f)) : ℝ → ℂ) =ᵐ[volume] fun ζ ↦
      ((|a|⁻¹ : ℝ) : ℂ) *
        Complex.exp ((((2 * ζ * (S.d * S.p - S.b * S.q) * (a⁻¹ - 1) -
          ζ ^ 2 * S.d * ((a ^ 2)⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        (saftLIE S (quadLinChirpLIE (S.a * ((a ^ 2)⁻¹ - 1) / (2 * S.b))
          (S.p * (a⁻¹ - 1) / S.b) 0 f)) (ζ / a) := by
  rw [saftLIE_unscaledDilateCLM_eq S ha f]
  let g := saftLIE S (quadLinChirpLIE (S.a * ((a ^ 2)⁻¹ - 1) / (2 * S.b))
    (S.p * (a⁻¹ - 1) / S.b) 0 f)
  let d_g := unscaledDilateCLM a⁻¹ (inv_ne_zero ha) g
  let q_dg := quadLinChirpLIE (-(S.d * ((a ^ 2)⁻¹ - 1)) / (2 * S.b))
    ((S.d * S.p - S.b * S.q) * (a⁻¹ - 1) / S.b) 0 d_g
  filter_upwards [Lp.coeFn_smul ((|a|⁻¹ : ℝ) : ℂ) q_dg,
    coeFn_quadLinChirpLIE (-(S.d * ((a ^ 2)⁻¹ - 1)) / (2 * S.b))
      ((S.d * S.p - S.b * S.q) * (a⁻¹ - 1) / S.b) 0 d_g,
    coeFn_unscaledDilateCLM a⁻¹ (inv_ne_zero ha) g] with ζ h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, ← mul_assoc, show a⁻¹ * ζ = ζ / a by ring]
  congr 2
  congr 2
  congr 1
  have hb : S.b ≠ 0 := S.b_ne_zero
  field_simp [hb]
  ring

private lemma unscaledDilateCLM_quadLinChirpLIE (α₁ β₁ α₂ β₂ : ℝ) {a : ℝ} (ha : a ≠ 0)
    (hα : α₁ = α₂ * a ^ 2) (hβ : β₁ = β₂ * a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    unscaledDilateCLM a ha (quadLinChirpLIE α₂ β₂ 0 f) =
      quadLinChirpLIE α₁ β₁ 0 (unscaledDilateCLM a ha f) := by
  apply Lp.ext_iff.mpr
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ a • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume ha
  filter_upwards [coeFn_unscaledDilateCLM a ha (quadLinChirpLIE α₂ β₂ 0 f),
    hqmp.ae_eq_comp (coeFn_quadLinChirpLIE α₂ β₂ 0 f),
    coeFn_quadLinChirpLIE α₁ β₁ 0 (unscaledDilateCLM a ha f),
    coeFn_unscaledDilateCLM a ha f] with x h1 h2 h3 h4
  dsimp only [Function.comp_apply, smul_eq_mul] at h2
  rw [h1, h2, h3, h4]
  congr 2
  rw [hα, hβ]
  push_cast
  ring

/-- Dilation-modulation identity on `Lp ℂ 2 (volume : Measure ℝ)` (part (ii)). -/
theorem saftLIE_chirp_unscaledDilateCLM (S : SAFTParam) {a : ℝ} (ha : a ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(saftLIE S (quadLinChirpLIE (-(S.a * (1 - a ^ 2)) / (2 * S.b))
        (-(S.p * (1 - a)) / S.b) 0 (unscaledDilateCLM a ha f))) : ℝ → ℂ) =ᵐ[volume] fun ζ ↦
      ((|a|⁻¹ : ℝ) : ℂ) *
        Complex.exp ((((2 * ζ * (S.d * S.p - S.b * S.q) * (a⁻¹ - 1) -
          ζ ^ 2 * S.d * ((a ^ 2)⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        (saftLIE S f) (ζ / a) := by
  let h := quadLinChirpLIE (-(S.a * ((a ^ 2)⁻¹ - 1) / (2 * S.b)))
    (-(S.p * (a⁻¹ - 1) / S.b)) 0 f
  have hcomm :
      quadLinChirpLIE (-(S.a * (1 - a ^ 2)) / (2 * S.b))
        (-(S.p * (1 - a)) / S.b) 0 (unscaledDilateCLM a ha f) =
      unscaledDilateCLM a ha h := by
    refine (unscaledDilateCLM_quadLinChirpLIE _ _ _ _ ha ?_ ?_ f).symm
    · have hb : S.b ≠ 0 := S.b_ne_zero; field_simp [ha, hb]
    · have hb : S.b ≠ 0 := S.b_ne_zero; field_simp [ha, hb]
  have hcancel :
      quadLinChirpLIE (S.a * ((a ^ 2)⁻¹ - 1) / (2 * S.b)) (S.p * (a⁻¹ - 1) / S.b) 0 h = f := by
    dsimp only [h]
    rw [quadLinChirpLIE_comp, add_neg_cancel, add_neg_cancel, add_zero, quadLinChirpLIE_zero,
      LinearIsometryEquiv.coe_refl, id_eq]
  rw [hcomm]
  simpa [hcancel] using saftLIE_unscaledDilateCLM S ha h

/-- Counterexample showing that replacing `2 p x (a⁻¹ - 1)` by `2 D x (a⁻¹ - 1)` inside the
right-hand side of the dilation-modulation identity fails for `f ∈ L¹(ℝ) ∩ L²(ℝ)` even when
`det M = 1` and `0 < S.b`. -/
theorem not_saftIntegral_eq_with_D_typo :
    ¬ ∀ (S : SAFTParam) (a : ℝ), a ≠ 0 → 0 < S.b →
      ∀ (f : ℝ → ℂ), Integrable f volume → MemLp f 2 volume → ∀ ζ : ℝ,
        saftIntegral S (fun x ↦ f (a * x)) ζ =
          ((|a|⁻¹ : ℝ) : ℂ) *
            Complex.exp ((((2 * ζ * (S.d * S.p - S.b * S.q) * (a⁻¹ - 1) -
              ζ ^ 2 * S.d * ((a ^ 2)⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
            saftIntegral S (fun x ↦
              Complex.exp ((((S.a * x ^ 2 * ((a ^ 2)⁻¹ - 1) +
                2 * S.d * x * (a⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) * f x)
              (ζ / a) := by
  intro hfor
  let S : SAFTParam :=
    { a := 0
      b := 1
      c := -1
      d := 0
      p := 1
      q := 0
      det_eq_one := by norm_num
      b_ne_zero := by norm_num }
  let s : Set ℝ := Set.Ioc (0 : ℝ) (2 * Real.pi)
  let f : ℝ → ℂ := s.indicator (fun _ ↦ (1 : ℂ))
  have hf_int : Integrable f volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const measure_Ioc_lt_top.ne (by simp)
  have hf₂ : MemLp f 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℂ)
      (Or.inr measure_Ioc_lt_top.ne)
  have h_typo := hfor S 2 (by norm_num) (by norm_num) f hf_int hf₂ 0
  have h_rep := saftIntegral_comp_mul_left S (by norm_num : (2 : ℝ) ≠ 0) f 0
  rw [h_rep] at h_typo
  have hnorm_lct : lctNormConst 1 ≠ 0 := by
    intro h0
    have h1 := norm_lctNormConst (b := (1 : ℝ)) one_ne_zero
    rw [h0, norm_zero] at h1
    exact (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') h1.symm
  have h_coeff_nz : (((|2|⁻¹ : ℝ) : ℂ) * 1) * lctNormConst 1 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ one_ne_zero) hnorm_lct
    norm_num
  have h_lhs_val :
      saftIntegral S (fun x ↦
        Complex.exp ((((S.a * x ^ 2 * ((2 ^ 2)⁻¹ - 1) +
          2 * S.p * x * (2⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) * f x) (0 / 2) =
      lctNormConst 1 * (4 * Complex.I) := by
    rw [saftIntegral_apply, zero_div]
    have hsimp : (fun x : ℝ ↦
        Complex.exp ((((S.a * x ^ 2 * ((2 ^ 2)⁻¹ - 1) +
          2 * S.p * x * (2⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) * f x *
          saftKernel S x 0) =
        fun x : ℝ ↦ lctNormConst 1 * s.indicator
          (fun y : ℝ ↦ Complex.exp (((1 / 2 : ℂ) * Complex.I) * (y : ℂ))) x := by
      funext x
      simp only [S, saftKernel_apply]
      by_cases hx : x ∈ s
      · simp only [f, Set.indicator_of_mem hx, mul_one]
        rw [← mul_assoc, mul_comm (Complex.exp _) (lctNormConst 1), mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast; ring
      · simp [f, Set.indicator_of_notMem hx]
    rw [hsimp, integral_const_mul]
    congr 1
    rw [integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hc : (1 / 2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    rw [_root_.integral_exp_mul_complex hc]
    have hexp_pi : Complex.exp (((1 / 2 : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = -1 := by
      have harg : ((1 / 2 : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) = Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp_pi]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  have h_rhs_val :
      saftIntegral S (fun x ↦
        Complex.exp ((((S.a * x ^ 2 * ((2 ^ 2)⁻¹ - 1) +
          2 * S.d * x * (2⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) * f x) (0 / 2) = 0 := by
    rw [saftIntegral_apply, zero_div]
    have hsimp : (fun x : ℝ ↦
        Complex.exp ((((S.a * x ^ 2 * ((2 ^ 2)⁻¹ - 1) +
          2 * S.d * x * (2⁻¹ - 1)) / (2 * S.b) : ℝ) : ℂ) * Complex.I) * f x *
          saftKernel S x 0) =
        fun x : ℝ ↦ lctNormConst 1 * s.indicator
          (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ))) x := by
      funext x
      simp only [S, saftKernel_apply]
      by_cases hx : x ∈ s
      · simp only [f, Set.indicator_of_mem hx]
        rw [mul_one, show ((0 * x ^ 2 * ((2 ^ 2)⁻¹ - 1) + 2 * 0 * x * (2⁻¹ - 1)) / (2 * 1) : ℝ) = 0
          by norm_num, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
        congr 2
        push_cast; ring
      · simp [f, Set.indicator_of_notMem hx]
    rw [hsimp, integral_const_mul, integral_indicator measurableSet_Ioc]
    have hinter : ∫ x in s, Complex.exp (Complex.I * (x : ℂ)) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (x : ℂ)) := by
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    rw [hinter, _root_.integral_exp_mul_complex Complex.I_ne_zero]
    have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [mul_comm, Complex.ofReal_mul, Complex.ofReal_ofNat]
      exact Complex.exp_two_pi_mul_I
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, h2pi, sub_self, zero_div, mul_zero]
  rw [show (2 * 0 * (S.d * S.p - S.b * S.q) * (2⁻¹ - 1) -
        0 ^ 2 * S.d * ((2 ^ 2)⁻¹ - 1)) / (2 * S.b) = 0 by norm_num,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, zero_div] at h_typo
  rw [zero_div] at h_lhs_val h_rhs_val
  rw [h_lhs_val, h_rhs_val, mul_zero] at h_typo
  have hcontra : (((|2|⁻¹ : ℝ) : ℂ) * 1) * lctNormConst 1 * (4 * Complex.I) = 0 := by
    linear_combination h_typo
  have h4i : (4 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact h4i (mul_left_cancel₀ h_coeff_nz (by simpa using hcontra))

/-- Unitary dyadic SAFT dilation operator
`f(x) ↦ √2 * exp(i / (2 b) * (3 a x² + 2 x p)) * f(2 x)` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
def saftDilate2LIE (S : SAFTParam) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num)).trans
    (quadLinChirpLIE (3 * S.a / (2 * S.b)) (S.p / S.b) 0)

/-- Definitional unfolding of `saftDilate2LIE`. -/
theorem saftDilate2LIE_def (S : SAFTParam) :
    saftDilate2LIE S =
      (Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num)).trans
        (quadLinChirpLIE (3 * S.a / (2 * S.b)) (S.p / S.b) 0) := by rfl

/-- Almost-everywhere evaluation formula for `saftDilate2LIE`. -/
theorem coeFn_saftDilate2LIE (S : SAFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(saftDilate2LIE S f) : ℝ → ℂ) =ᵐ[volume] fun x ↦
      ((Real.sqrt 2 : ℝ) : ℂ) *
        Complex.exp ((((3 * S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        f (2 * x) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [saftDilate2LIE_def, LinearIsometryEquiv.trans_apply]
  filter_upwards [coeFn_quadLinChirpLIE (3 * S.a / (2 * S.b)) (S.p / S.b) 0
      (Lp.dilateLinearIsometryEquiv ℝ ℂ 2 h2 f),
    Lp.coeFn_dilateLinearIsometryEquiv 2 h2 f] with x h1 h2a
  rw [h1, h2a, Module.finrank_self, Nat.cast_one, abs_of_pos (by norm_num), ← Real.sqrt_eq_rpow,
    Complex.real_smul, smul_eq_mul]
  have hb : S.b ≠ 0 := S.b_ne_zero
  rw [mul_left_comm (Complex.exp _), ← mul_assoc]
  congr 3
  push_cast
  field_simp [hb]
  ring

/-- Unscaled dyadic SAFT dilation operator
`f(x) ↦ exp(i / (2 b) * (3 a x² + 2 x p)) * f(2 x)` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
def saftDilate2Unscaled (S : SAFTParam) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (quadLinChirpLIE (3 * S.a / (2 * S.b))
    (S.p / S.b) 0).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (unscaledDilateCLM 2 (by norm_num))

/-- Definitional unfolding of `saftDilate2Unscaled`. -/
theorem saftDilate2Unscaled_def (S : SAFTParam) :
    saftDilate2Unscaled S =
      (quadLinChirpLIE (3 * S.a / (2 * S.b))
        (S.p / S.b) 0).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (unscaledDilateCLM 2 (by norm_num)) := by rfl

/-- Almost-everywhere evaluation formula for `saftDilate2Unscaled`. -/
theorem coeFn_saftDilate2Unscaled (S : SAFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(saftDilate2Unscaled S f) : ℝ → ℂ) =ᵐ[volume] fun x ↦
      Complex.exp ((((3 * S.a * x ^ 2 + 2 * x * S.p) / (2 * S.b) : ℝ) : ℂ) * Complex.I) *
        f (2 * x) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [saftDilate2Unscaled_def, ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_quadLinChirpLIE (3 * S.a / (2 * S.b)) (S.p / S.b) 0
      (unscaledDilateCLM 2 h2 f),
    coeFn_unscaledDilateCLM 2 h2 f] with x h1 h2a
  change (⇑(quadLinChirpLIE (3 * S.a / (2 * S.b)) (S.p / S.b) 0
    (unscaledDilateCLM 2 h2 f))) x = _
  rw [h1, h2a]
  have hb : S.b ≠ 0 := S.b_ne_zero
  congr 3
  push_cast
  field_simp [hb]
  ring

/-- Key conjugation theorem: `saftDilate2LIE S` conjugates `saftChirpEquiv S` to the classical
unitary dyadic dilation `Lp.dilateLinearIsometryEquiv ℝ ℂ 2 _`. -/
theorem saftDilate2LIE_saftChirpEquiv (S : SAFTParam) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    saftDilate2LIE S (saftChirpEquiv S g) =
      saftChirpEquiv S (Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num) g) := by
  rw [saftDilate2LIE_def, LinearIsometryEquiv.trans_apply, saftChirpEquiv_def,
    saftPreChirpLIE_def, quadLinChirpLIE_symm, neg_zero]
  apply Lp.ext_iff.mpr
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ (2 : ℝ) • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume h2
  let g1 := quadLinChirpLIE (-(S.a / (2 * S.b))) (-(S.p / S.b)) 0 g
  let g2 := Lp.dilateLinearIsometryEquiv ℝ ℂ 2 h2 g
  filter_upwards [coeFn_quadLinChirpLIE (3 * S.a / (2 * S.b)) (S.p / S.b) 0
      (Lp.dilateLinearIsometryEquiv ℝ ℂ 2 h2 g1),
    Lp.coeFn_dilateLinearIsometryEquiv 2 h2 g1,
    hqmp.ae_eq_comp (coeFn_quadLinChirpLIE (-(S.a / (2 * S.b))) (-(S.p / S.b)) 0 g),
    coeFn_quadLinChirpLIE (-(S.a / (2 * S.b))) (-(S.p / S.b)) 0 g2,
    Lp.coeFn_dilateLinearIsometryEquiv 2 h2 g] with x h1 h2a h3 h4 h5
  dsimp only [Function.comp_apply] at h3
  rw [h1, h2a, h3, h4, h5]
  simp only [smul_eq_mul, Complex.real_smul]
  calc
    Complex.exp (((3 * S.a / (2 * S.b) * x ^ 2 + S.p / S.b * x + 0 : ℝ) : ℂ) * Complex.I) *
        (((|(2 : ℝ)| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp
              (((-(S.a / (2 * S.b)) * (2 * x) ^ 2 + -(S.p / S.b) * (2 * x) + 0 : ℝ) : ℂ) *
                Complex.I) *
            g (2 * x)))
      = ((|(2 : ℝ)| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ) *
          ((Complex.exp (((3 * S.a / (2 * S.b) * x ^ 2 + S.p / S.b * x + 0 : ℝ) : ℂ) *
              Complex.I) *
            Complex.exp
              (((-(S.a / (2 * S.b)) * (2 * x) ^ 2 + -(S.p / S.b) * (2 * x) + 0 : ℝ) : ℂ) *
                Complex.I)) *
            g (2 * x)) := by ring
    _ = ((|(2 : ℝ)| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (((-(S.a / (2 * S.b)) * x ^ 2 + -(S.p / S.b) * x + 0 : ℝ) : ℂ) *
              Complex.I) *
            g (2 * x)) := by
      rw [← Complex.exp_add]
      congr 3
      push_cast
      ring
    _ = _ := by ring

end Papers.arxiv_2510_09612
