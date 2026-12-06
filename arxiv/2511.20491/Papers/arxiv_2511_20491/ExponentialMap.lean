module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. Sachkov, "Family of Riemannian problems
   on the Heisenberg group", arXiv:2511.20491, https://arxiv.org/abs/2511.20491. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2511_20491.Manifold

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Geodesic Exponential Map and Levi-Civita Identification

Formalization of the explicit trigonometric geodesic exponential map from Section 3
(eqs. (5)–(8)) of Yu. Sachkov, *"Family of Riemannian problems on the Heisenberg
group"* (`arXiv:2511.20491v1`):

- Smooth real-analytic auxiliary functions `cosSubOneDiv` (`(cos x - 1) / x`) and `subSinDivSq`
  (`(x - sin x) / x^2`), the entire real-analytic Cartesian exponential map `cartExpEps ε`, and
  its ellipsoid-parameterized forms `expEps ε θ φ t` (`φ ∈ ℝ`) and `expEpsCircle ε θ φ t`
  (`φ ∈ AddCircle (2 * Real.pi)`).
- Explicit Levi-Civita connection and Christoffel symbols on `HeisenbergSpace ε hε`, proving that
  `TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) 0` agrees globally with
  `toHeisenberg ε hε ∘ cartExpEps ε`.

## Main declarations

- `Papers.«arxiv-2511.20491».cosSubOneDiv`, `Papers.«arxiv-2511.20491».subSinDivSq`,
  `Papers.«arxiv-2511.20491».cartExpEps`, `Papers.«arxiv-2511.20491».unitTangent`,
  `Papers.«arxiv-2511.20491».unitTangentCircle`, `Papers.«arxiv-2511.20491».expEps`,
  `Papers.«arxiv-2511.20491».expEpsCircle`: real-analytic geodesic exponential map on `ℝ³` and
  on `ℝ/(2πℤ)`.
- `Papers.«arxiv-2511.20491».isGeodesicCurve_cartExpEps`,
  `Papers.«arxiv-2511.20491».riemannianExp_heisenbergSpace_eq`: exact identification of the
  Riemannian exponential map on `HeisenbergSpace ε hε` with `cartExpEps ε`.

## Source correspondence

- `riem_heis.tex`, Section 3 (eqs. (5)–(8)).
-/

public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2511_20491

/-! ### 1. Real-Analytic Auxiliary Functions and Geodesic Exponential Map -/

section AnalyticExponential

/-- Smooth real-analytic function `(cos x - 1) / x` (with value `0` at `x = 0`). -/
@[expose, nolint defsWithUnderscore] def cosSubOneDiv (x : ℝ) : ℝ := dslope Real.cos 0 x

@[simp] theorem cosSubOneDiv_zero : cosSubOneDiv 0 = 0 := by
  simp [cosSubOneDiv]

theorem cosSubOneDiv_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    cosSubOneDiv x = (Real.cos x - 1) / x := by
  rw [cosSubOneDiv, dslope_of_ne _ hx, slope_def_field]
  simp

@[simp] theorem cosSubOneDiv_neg (x : ℝ) : cosSubOneDiv (-x) = -cosSubOneDiv x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [cosSubOneDiv_of_ne_zero (neg_ne_zero.mpr hx), cosSubOneDiv_of_ne_zero hx, Real.cos_neg]
    ring

theorem analyticAt_sinc (x : ℝ) : AnalyticAt ℝ Real.sinc x := by
  rw [Real.sinc_eq_dslope]
  exact Real.analyticAt_sin.dslope 0

theorem contDiff_sinc : ContDiff ℝ ω Real.sinc :=
  contDiff_omega_iff_analyticOnNhd.mpr fun x _ ↦ analyticAt_sinc x

theorem analyticAt_cosSubOneDiv (x : ℝ) : AnalyticAt ℝ cosSubOneDiv x :=
  Real.analyticAt_cos.dslope 0

theorem contDiff_cosSubOneDiv : ContDiff ℝ ω cosSubOneDiv :=
  contDiff_omega_iff_analyticOnNhd.mpr fun x _ ↦ analyticAt_cosSubOneDiv x

private lemma deriv_sinc_zero : deriv Real.sinc 0 = 0 := by
  have hd : DifferentiableAt ℝ Real.sinc 0 := (analyticAt_sinc 0).differentiableAt
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sinc (-t)) (-deriv Real.sinc 0) 0 := by
    have hcomp := (by simpa using hd : DifferentiableAt ℝ Real.sinc (-0)).hasDerivAt.comp
      (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using hcomp
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sinc (-t)) (deriv Real.sinc 0) 0 := by
    simpa [Real.sinc_neg] using hd.hasDerivAt
  linarith [h1.unique h2]

/-- Smooth real-analytic function `(x - sin x) / x ^ 2` (with value `0` at `x = 0`). -/
@[expose, nolint defsWithUnderscore] def subSinDivSq (x : ℝ) : ℝ :=
  dslope (fun t : ℝ ↦ 1 - Real.sinc t) 0 x

@[simp] theorem subSinDivSq_zero : subSinDivSq 0 = 0 := by
  rw [subSinDivSq, dslope_same]
  have hd : HasDerivAt (fun t : ℝ ↦ 1 - Real.sinc t) (0 - deriv Real.sinc 0) 0 :=
    (hasDerivAt_const 0 (1 : ℝ)).sub (analyticAt_sinc 0).differentiableAt.hasDerivAt
  rw [hd.deriv, deriv_sinc_zero, sub_zero]

theorem subSinDivSq_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    subSinDivSq x = (x - Real.sin x) / x ^ 2 := by
  rw [subSinDivSq, dslope_of_ne _ hx, slope_def_field, Real.sinc_zero, Real.sinc_of_ne_zero hx]
  field_simp
  ring

@[simp] theorem subSinDivSq_neg (x : ℝ) : subSinDivSq (-x) = -subSinDivSq x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [subSinDivSq_of_ne_zero (neg_ne_zero.mpr hx), subSinDivSq_of_ne_zero hx, Real.sin_neg]
    ring

theorem subSinDivSq_pos {x : ℝ} (hx : 0 < x) : 0 < subSinDivSq x := by
  rw [subSinDivSq_of_ne_zero hx.ne']
  exact div_pos (sub_pos.mpr (Real.sin_lt hx)) (sq_pos_of_pos hx)

theorem analyticAt_subSinDivSq (x : ℝ) : AnalyticAt ℝ subSinDivSq x :=
  (analyticAt_const.sub (analyticAt_sinc x)).dslope 0

theorem contDiff_subSinDivSq : ContDiff ℝ ω subSinDivSq :=
  contDiff_omega_iff_analyticOnNhd.mpr fun x _ ↦ analyticAt_subSinDivSq x

/-- Cartesian geodesic exponential map `v ↦ exp_0(v)` on `M = ℝ³` for metric parameter `ε`. -/
@[expose, nolint defsWithUnderscore] def cartExpEps (ε : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let freq := v.2.2 / ε ^ 2
  (v.1 * Real.sinc freq + v.2.1 * cosSubOneDiv freq,
    v.2.1 * Real.sinc freq - v.1 * cosSubOneDiv freq,
    v.2.2 + (v.1 ^ 2 + v.2.1 ^ 2) / 2 * subSinDivSq freq)

theorem contDiff_cartExpEps (ε : ℝ) : ContDiff ℝ ω (cartExpEps ε) := by
  have hfreq : ContDiff ℝ ω (fun v : ℝ × ℝ × ℝ ↦ v.2.2 / ε ^ 2) :=
    (contDiff_snd.comp contDiff_snd).div_const (ε ^ 2)
  have hsinc : ContDiff ℝ ω (fun v : ℝ × ℝ × ℝ ↦ Real.sinc (v.2.2 / ε ^ 2)) :=
    contDiff_sinc.comp hfreq
  have hcos : ContDiff ℝ ω (fun v : ℝ × ℝ × ℝ ↦ cosSubOneDiv (v.2.2 / ε ^ 2)) :=
    contDiff_cosSubOneDiv.comp hfreq
  have hsub : ContDiff ℝ ω (fun v : ℝ × ℝ × ℝ ↦ subSinDivSq (v.2.2 / ε ^ 2)) :=
    contDiff_subSinDivSq.comp hfreq
  have hv1 : ContDiff ℝ ω (fun v : ℝ × ℝ × ℝ ↦ v.1) := contDiff_fst
  have hv2 : ContDiff ℝ ω (fun v : ℝ × ℝ × ℝ ↦ v.2.1) := contDiff_fst.comp contDiff_snd
  have hv3 : ContDiff ℝ ω (fun v : ℝ × ℝ × ℝ ↦ v.2.2) := contDiff_snd.comp contDiff_snd
  exact ((hv1.mul hsinc).add (hv2.mul hcos)).prodMk
    (((hv2.mul hsinc).sub (hv1.mul hcos)).prodMk
      (hv3.add ((((hv1.pow 2).add (hv2.pow 2)).div_const 2).mul hsub)))

@[simp] theorem cartExpEps_zero (ε : ℝ) : cartExpEps ε 0 = 0 := by
  simp [cartExpEps]

theorem cartExpEps_smul_of_v3_eq_zero {ε : ℝ} {v : ℝ × ℝ × ℝ} (hv3 : v.2.2 = 0) (t : ℝ) :
    cartExpEps ε (t • v) = (t * v.1, t * v.2.1, 0) := by
  simp [cartExpEps, hv3]

theorem cartExpEps_smul_of_v3_ne_zero {ε : ℝ} (hε : ε ≠ 0) {v : ℝ × ℝ × ℝ}
    (hv3 : v.2.2 ≠ 0) (t : ℝ) :
    let freq := v.2.2 / ε ^ 2
    cartExpEps ε (t • v) =
      ((v.1 * Real.sin (freq * t) + v.2.1 * (Real.cos (freq * t) - 1)) / freq,
        (v.2.1 * Real.sin (freq * t) - v.1 * (Real.cos (freq * t) - 1)) / freq,
        v.2.2 * t + (v.1 ^ 2 + v.2.1 ^ 2) / (2 * freq ^ 2) *
          (freq * t - Real.sin (freq * t))) := by
  intro freq
  have hfreq : freq ≠ 0 := div_ne_zero hv3 (pow_ne_zero 2 hε)
  rcases eq_or_ne t 0 with rfl | ht
  · simp [cartExpEps]
  · have htf : t * v.2.2 / ε ^ 2 = freq * t := by dsimp [freq]; ring
    have htf_ne : freq * t ≠ 0 := mul_ne_zero hfreq ht
    simp only [cartExpEps, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, htf,
      Real.sinc_of_ne_zero htf_ne, cosSubOneDiv_of_ne_zero htf_ne, subSinDivSq_of_ne_zero htf_ne]
    ext <;> dsimp only <;> field_simp [hfreq, ht]

/-- Unit tangent vector at the origin parameterized by `(θ, φ) ∈ [-π/2, π/2] × ℝ`:
`(cos θ cos φ, cos θ sin φ, ε sin θ)`. -/
@[expose, nolint defsWithUnderscore] def unitTangent (ε θ φ : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, ε * Real.sin θ)

@[simp] lemma unitTangent_fst (ε θ φ : ℝ) :
    (unitTangent ε θ φ).1 = Real.cos θ * Real.cos φ := rfl

@[simp] lemma unitTangent_snd_fst (ε θ φ : ℝ) :
    (unitTangent ε θ φ).2.1 = Real.cos θ * Real.sin φ := rfl

@[simp] lemma unitTangent_snd_snd (ε θ φ : ℝ) :
    (unitTangent ε θ φ).2.2 = ε * Real.sin θ := rfl

theorem heisenbergBilinearForm_unitTangent {ε : ℝ} (hε : ε ≠ 0) (θ φ : ℝ) :
    heisenbergBilinearForm ε 0 (unitTangent ε θ φ) (unitTangent ε θ φ) = 1 := by
  rw [heisenbergBilinearForm_apply]
  simp only [unitTangent_fst, unitTangent_snd_fst, unitTangent_snd_snd, contactOneForm_apply,
    Prod.fst_zero, Prod.snd_zero, zero_div, zero_mul, add_zero, sub_zero]
  have h1 : (Real.cos θ * Real.cos φ) * (Real.cos θ * Real.cos φ) +
      (Real.cos θ * Real.sin φ) * (Real.cos θ * Real.sin φ) = Real.cos θ ^ 2 := by
    linear_combination Real.cos θ ^ 2 * Real.cos_sq_add_sin_sq φ
  have h2 : (ε ^ 2)⁻¹ * (ε * Real.sin θ) * (ε * Real.sin θ) = Real.sin θ ^ 2 := by
    field_simp [hε]
  rw [h1, h2, Real.cos_sq_add_sin_sq]

theorem exists_unitTangent_eq {ε : ℝ} (hε : ε ≠ 0) {w : ℝ × ℝ × ℝ}
    (hw : w.1 ^ 2 + w.2.1 ^ 2 + (w.2.2 / ε) ^ 2 = 1) :
    ∃ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∃ φ : ℝ, unitTangent ε θ φ = w := by
  let s := w.2.2 / ε
  have hs_abs : |s| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg w.1, sq_nonneg w.2.1]
  have hs_mem : s ∈ Icc (-1 : ℝ) 1 := abs_le.mp hs_abs
  refine ⟨Real.arcsin s, Real.arcsin_mem_Icc s, ?_⟩
  set θ := Real.arcsin s
  have hsin_θ : Real.sin θ = s := Real.sin_arcsin hs_mem.1 hs_mem.2
  have hcos_sq : Real.cos θ ^ 2 = w.1 ^ 2 + w.2.1 ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq θ
    rw [hsin_θ] at h1
    dsimp [s] at h1
    linarith
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc (Real.arcsin_mem_Icc s)
  rcases eq_or_ne (Real.cos θ) 0 with hcos0 | hcos_ne
  · rw [hcos0, sq, zero_mul] at hcos_sq
    have hw1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2.1]
    have hw2 : w.2.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2.1]
    refine ⟨0, ?_⟩
    ext <;> simp [unitTangent, hcos0, hsin_θ, s, hw1, hw2, mul_div_cancel₀ _ hε]
  · set c := Real.cos θ
    set u := w.1 / c
    set v := w.2.1 / c
    have huv : u ^ 2 + v ^ 2 = 1 := by
      dsimp [u, v]
      rw [div_pow, div_pow, ← add_div, ← hcos_sq, div_self (pow_ne_zero 2 hcos_ne)]
    set z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    have hz_norm : ‖z‖ = 1 := by
      have hns : Complex.normSq z = u ^ 2 + v ^ 2 := by
        simp [z, Complex.normSq_apply, sq]
      rw [Complex.norm_def, hns, huv, Real.sqrt_one]
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz_norm
      norm_num at hz_norm
    refine ⟨Complex.arg z, ?_⟩
    have hcos_arg : Real.cos (Complex.arg z) = u := by
      have h := Complex.cos_arg hz_ne
      have hre : z.re = u := by simp [z]
      rw [hre, hz_norm, div_one] at h
      exact h
    have hsin_arg : Real.sin (Complex.arg z) = v := by
      have h := Complex.sin_arg z
      have him : z.im = v := by simp [z]
      rw [him, hz_norm, div_one] at h
      exact h
    ext
    · simp only [unitTangent_fst]
      rw [show Real.cos θ = c from rfl, hcos_arg, mul_div_cancel₀ _ hcos_ne]
    · simp only [unitTangent_snd_fst]
      rw [show Real.cos θ = c from rfl, hsin_arg, mul_div_cancel₀ _ hcos_ne]
    · simp only [unitTangent_snd_snd]
      rw [hsin_θ, mul_div_cancel₀ _ hε]

/-- Geodesic exponential map `Exp_ε(θ, φ, t)` from the identity
(Section 3 of `arXiv:2511.20491v1`). -/
@[expose, nolint defsWithUnderscore] def expEps (ε θ φ t : ℝ) : ℝ × ℝ × ℝ :=
  cartExpEps ε (t • unitTangent ε θ φ)

lemma expEps_def (ε θ φ t : ℝ) :
    expEps ε θ φ t = cartExpEps ε (t • unitTangent ε θ φ) := rfl

@[simp] theorem expEps_zero_time (ε θ φ : ℝ) : expEps ε θ φ 0 = 0 := by
  simp [expEps]

/-- Real-analytic smoothness of `t ↦ expEps ε θ φ t`. -/
theorem contDiff_expEps (ε θ φ : ℝ) : ContDiff ℝ ω (expEps ε θ φ) :=
  (contDiff_cartExpEps ε).comp (contDiff_id.smul contDiff_const)

theorem expEps_zero_theta (ε φ t : ℝ) :
    expEps ε 0 φ t = (t * Real.cos φ, t * Real.sin φ, 0) := by
  rw [expEps, cartExpEps_smul_of_v3_eq_zero (by simp)]
  simp

theorem expEps_of_sin_ne_zero {ε : ℝ} (hε : ε ≠ 0) {θ : ℝ} (hsin : Real.sin θ ≠ 0) (φ t : ℝ) :
    let h₁ := Real.cos θ * Real.cos φ
    let h₂ := Real.cos θ * Real.sin φ
    let h₃ := Real.sin θ / ε
    let τ := h₃ * t
    expEps ε θ φ t =
      ((h₁ * Real.sin τ + h₂ * (Real.cos τ - 1)) / h₃,
        (h₂ * Real.sin τ - h₁ * (Real.cos τ - 1)) / h₃,
        (1 - ε ^ 2 * h₃ ^ 2) * (τ - Real.sin τ) / (2 * h₃ ^ 2) + ε ^ 2 * τ) := by
  intro h₁ h₂ h₃ τ
  have hv3 : (unitTangent ε θ φ).2.2 ≠ 0 := mul_ne_zero hε hsin
  have h := cartExpEps_smul_of_v3_ne_zero hε hv3 t
  have hω : (unitTangent ε θ φ).2.2 / ε ^ 2 = h₃ := by
    simp only [unitTangent_snd_snd, h₃]
    field_simp [hε]
  rw [expEps, h, hω]
  simp only [unitTangent_fst, unitTangent_snd_fst, unitTangent_snd_snd]
  have hsq : h₁ ^ 2 + h₂ ^ 2 = 1 - ε ^ 2 * h₃ ^ 2 := by
    have hc : (Real.cos θ * Real.cos φ) ^ 2 + (Real.cos θ * Real.sin φ) ^ 2 =
        Real.cos θ ^ 2 := by
      linear_combination Real.cos θ ^ 2 * Real.cos_sq_add_sin_sq φ
    have hs : ε ^ 2 * (Real.sin θ / ε) ^ 2 = Real.sin θ ^ 2 := by field_simp [hε]
    rw [show h₁ = Real.cos θ * Real.cos φ from rfl, show h₂ = Real.cos θ * Real.sin φ from rfl,
      hc, hs]
    linear_combination Real.cos_sq_add_sin_sq θ
  have hh3 : h₃ ≠ 0 := div_ne_zero hsin hε
  refine Prod.ext rfl (Prod.ext rfl ?_)
  have hz : ε * Real.sin θ * t = ε ^ 2 * (h₃ * t) := by
    dsimp [h₃]; field_simp [hε]
  rw [hsq, hz]
  dsimp [τ]
  ring

theorem expEps_pi_div_two (ε φ t : ℝ) :
    expEps ε (Real.pi / 2) φ t = (0, 0, ε * t) := by
  simp [expEps, cartExpEps, unitTangent, mul_comm]

theorem expEps_neg_pi_div_two (ε φ t : ℝ) :
    expEps ε (-Real.pi / 2) φ t = (0, 0, -ε * t) := by
  have hcos : Real.cos (-Real.pi / 2) = 0 := by
    rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  have hsin : Real.sin (-Real.pi / 2) = -1 := by
    rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  simp [expEps, cartExpEps, unitTangent, hcos, hsin, mul_comm]

theorem expEps_add_two_pi (ε θ φ t : ℝ) :
    expEps ε θ (φ + 2 * Real.pi) t = expEps ε θ φ t := by
  simp [expEps, unitTangent, Real.cos_add_two_pi, Real.sin_add_two_pi]


/-- Periodicity `unitTangent ε θ (φ + 2π) = unitTangent ε θ φ`. -/
theorem periodic_unitTangent (ε θ : ℝ) :
    Function.Periodic (fun φ ↦ unitTangent ε θ φ) (2 * Real.pi) := fun φ ↦ by
  simp [unitTangent, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Unit tangent vector at the origin parameterized by `(θ, φ) ∈ [-π/2, π/2] × ℝ/(2πℤ)`. -/
@[nolint defsWithUnderscore]
def unitTangentCircle (ε θ : ℝ) (φ : AddCircle (2 * Real.pi)) : ℝ × ℝ × ℝ :=
  (periodic_unitTangent ε θ).lift φ

@[simp] theorem unitTangentCircle_coe (ε θ φ : ℝ) :
    unitTangentCircle ε θ (φ : AddCircle (2 * Real.pi)) = unitTangent ε θ φ :=
  (periodic_unitTangent ε θ).lift_coe φ

/-- Periodicity `expEps ε θ (φ + 2π) t = expEps ε θ φ t`. -/
theorem periodic_expEps (ε θ t : ℝ) :
    Function.Periodic (fun φ ↦ expEps ε θ φ t) (2 * Real.pi) := fun φ ↦
  expEps_add_two_pi ε θ φ t

/-- Geodesic exponential map `Exp_ε(θ, φ, t)` with angular parameter `φ ∈ ℝ/(2πℤ)`. -/
@[nolint defsWithUnderscore]
def expEpsCircle (ε θ : ℝ) (φ : AddCircle (2 * Real.pi)) (t : ℝ) : ℝ × ℝ × ℝ :=
  (periodic_expEps ε θ t).lift φ

@[simp] theorem expEpsCircle_coe (ε θ φ t : ℝ) :
    expEpsCircle ε θ (φ : AddCircle (2 * Real.pi)) t = expEps ε θ φ t :=
  (periodic_expEps ε θ t).lift_coe φ

/-- Relation `expEpsCircle ε θ φ t = cartExpEps ε (t • unitTangentCircle ε θ φ)`. -/
theorem expEpsCircle_eq_cartExpEps_smul (ε θ : ℝ) (φ : AddCircle (2 * Real.pi)) (t : ℝ) :
    expEpsCircle ε θ φ t = cartExpEps ε (t • unitTangentCircle ε θ φ) := by
  induction φ using QuotientAddGroup.induction_on with
  | H x => rfl

end AnalyticExponential

/-! ### 2. Levi-Civita Connection and Riemannian Exponential Identification -/

section LeviCivitaGeodesic

private def christoffelEps (ε : ℝ) (q u v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let θu := contactOneForm q u
  let θv := contactOneForm q v
  ((ε ^ 2)⁻¹ * (u.2.1 * θv + v.2.1 * θu) / 2,
    -(ε ^ 2)⁻¹ * (u.1 * θv + v.1 * θu) / 2,
    -(ε ^ 2)⁻¹ * (q.1 * (u.1 * θv + v.1 * θu) + q.2.1 * (u.2.1 * θv + v.2.1 * θu)) / 4)

private lemma fderiv_heisenbergBilinearForm_apply (ε : ℝ) (q u a b : ℝ × ℝ × ℝ) :
    fderiv ℝ (heisenbergBilinearForm ε) q u a b =
      (ε ^ 2)⁻¹ * (((u.2.1 * a.1 - u.1 * a.2.1) / 2) * contactOneForm q b +
        contactOneForm q a * ((u.2.1 * b.1 - u.1 * b.2.1) / 2)) := by
  have hd : DifferentiableAt ℝ (heisenbergBilinearForm ε) q :=
    (contDiff_heisenbergBilinearForm ε).differentiable (by simp) q
  have hg : DifferentiableAt ℝ (fun r : ℝ × ℝ × ℝ ↦ heisenbergBilinearForm ε r a b)
      (q + (0 : ℝ) • u) := by
    rw [zero_smul, add_zero]
    exact (hd.clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const b)
  have hline : HasDerivAt (fun t : ℝ ↦ q + t • u) u 0 := by
    simpa [zero_smul, add_zero] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add q
  have hc : HasDerivAt (fun t : ℝ ↦ heisenbergBilinearForm ε (q + t • u) a b)
      (fderiv ℝ (heisenbergBilinearForm ε) q u a b) 0 := by
    have hcomp : HasDerivAt ((fun r : ℝ × ℝ × ℝ ↦ heisenbergBilinearForm ε r a b) ∘
        fun t : ℝ ↦ q + t • u)
        (fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ heisenbergBilinearForm ε r a b) (q + (0 : ℝ) • u) u) 0 :=
      hg.hasFDerivAt.comp_hasDerivAt 0 hline
    rw [zero_smul, add_zero, TauCeti.fderiv_clm_apply_const_apply₂ hd a b u] at hcomp
    exact hcomp
  have hθ : ∀ c : ℝ × ℝ × ℝ, HasDerivAt
      (fun t : ℝ ↦ contactOneForm (q + t • u) c) ((u.2.1 * c.1 - u.1 * c.2.1) / 2) 0 := fun c ↦ by
    have hlin : (fun t : ℝ ↦ contactOneForm (q + t • u) c) =
        fun t : ℝ ↦ contactOneForm q c + t * ((u.2.1 * c.1 - u.1 * c.2.1) / 2) := by
      funext t; simp [contactOneForm_apply]; ring
    rw [hlin]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((u.2.1 * c.1 - u.1 * c.2.1) / 2)).const_add
      (contactOneForm q c)
  have hprod : HasDerivAt
      (fun t : ℝ ↦ heisenbergBilinearForm ε (q + t • u) a b)
      ((ε ^ 2)⁻¹ * (((u.2.1 * a.1 - u.1 * a.2.1) / 2) * contactOneForm q b +
        contactOneForm q a * ((u.2.1 * b.1 - u.1 * b.2.1) / 2))) 0 := by
    have hfun : (fun t : ℝ ↦ heisenbergBilinearForm ε (q + t • u) a b) =
        fun t : ℝ ↦ a.1 * b.1 + a.2.1 * b.2.1 +
          (ε ^ 2)⁻¹ * (contactOneForm (q + t • u) a * contactOneForm (q + t • u) b) := by
      funext t; rw [heisenbergBilinearForm_apply]; ring
    rw [hfun]
    convert (((hθ a).mul (hθ b)).const_mul (ε ^ 2)⁻¹).const_add (a.1 * b.1 + a.2.1 * b.2.1)
      using 1
    simp only [zero_smul, add_zero]
  exact hc.unique hprod

private lemma two_mul_heisenbergBilinearForm_christoffelEps (ε : ℝ) (q u v w : ℝ × ℝ × ℝ) :
    2 * heisenbergBilinearForm ε q (christoffelEps ε q u v) w =
      fderiv ℝ (heisenbergBilinearForm ε) q u v w +
        fderiv ℝ (heisenbergBilinearForm ε) q v w u -
        fderiv ℝ (heisenbergBilinearForm ε) q w u v := by
  rw [heisenbergBilinearForm_apply, fderiv_heisenbergBilinearForm_apply,
    fderiv_heisenbergBilinearForm_apply, fderiv_heisenbergBilinearForm_apply, christoffelEps]
  simp only [contactOneForm_apply]
  ring

private lemma leviCivitaConnection_heisenbergSpace_const_apply {ε : ℝ} {hε : 0 < ε}
    (p : HeisenbergSpace ε hε) (u v : ℝ × ℝ × ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p
      (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
        (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) q).symm v) p
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm u)) =
      christoffelEps ε (ofHeisenberg ε hε p) u v := by
  let _ : RiemannianBundle (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :=
    inferInstanceAs (RiemannianBundle
      (fun q : HeisenbergSpace ε hε ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q))
  have _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) 1 (ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :=
    inferInstanceAs (IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) 1 (ℝ × ℝ × ℝ)
      (fun q : HeisenbergSpace ε hε ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q))
  have hg : ∀ (y : ℝ × ℝ × ℝ) (a b : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) y),
      inner ℝ a b = heisenbergBilinearForm ε y
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) y a)
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) y b) :=
    fun y a b ↦ heisenbergSpace_inner_def (toHeisenberg ε hε y) a b
  have h := TauCeti.Manifold.leviCivitaConnection_model_space_eq_fderiv_add
    (F := ℝ × ℝ × ℝ) (g := heisenbergBilinearForm ε) (x := ofHeisenberg ε hε p)
    (V := fun _ : ℝ × ℝ × ℝ ↦ v)
    hg (differentiableAt_const v) u (christoffelEps ε (ofHeisenberg ε hε p) u v)
    fun w ↦ two_mul_heisenbergBilinearForm_christoffelEps ε (ofHeisenberg ε hε p) u _ w
  rw [fderiv_const_apply, zero_apply, zero_add] at h
  exact h

private lemma christoffelMap_heisenbergSpace_apply {ε : ℝ} {hε : 0 < ε}
    (p : HeisenbergSpace ε hε) (u v : ℝ × ℝ × ℝ) :
    TauCeti.Manifold.christoffelMap (Module.finBasis ℝ (ℝ × ℝ × ℝ))
      ((leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)).isCovariantDerivativeOn
        (s := (trivializationAt (ℝ × ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) p).baseSet))
      p v u = christoffelEps ε (ofHeisenberg ε hε p) u v := by
  let _ : RiemannianBundle (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :=
    inferInstanceAs (RiemannianBundle
      (fun q : HeisenbergSpace ε hε ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q))
  have _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) 1 (ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :=
    inferInstanceAs (IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) 1 (ℝ × ℝ × ℝ)
      (fun q : HeisenbergSpace ε hε ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q))
  exact (TauCeti.Manifold.christoffelMap_model_space (F := ℝ × ℝ × ℝ)
    (x := ofHeisenberg ε hε p) (Module.finBasis ℝ (ℝ × ℝ × ℝ)) _ v u).trans
    (leviCivitaConnection_heisenbergSpace_const_apply p u v)

theorem isGeodesicCurve_cartExpEps {ε : ℝ} (hε : 0 < ε) (v : ℝ × ℝ × ℝ) :
    TauCeti.Manifold.IsGeodesicCurveOnFrom 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun t : ℝ ↦ toHeisenberg ε hε (cartExpEps ε (t • v)))
      Set.univ (toHeisenberg ε hε 0)
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm v) := by
  let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦ cartExpEps ε (t • v)
  have hγ_smooth : ContDiff ℝ ω γ :=
    (contDiff_cartExpEps ε).comp (contDiff_id.smul contDiff_const)
  let γ' : ℝ → ℝ × ℝ × ℝ := fun t ↦
    let freq := v.2.2 / ε ^ 2
    (v.1 * Real.cos (freq * t) - v.2.1 * Real.sin (freq * t),
      v.2.1 * Real.cos (freq * t) + v.1 * Real.sin (freq * t),
      v.2.2 + (v.1 ^ 2 + v.2.1 ^ 2) / 4 * (freq * t ^ 2 * Real.sinc (freq * t / 2) ^ 2))
  have hderiv1 : ∀ t, HasDerivAt γ (γ' t) t := by
    intro t
    by_cases hv3 : v.2.2 = 0
    · have hlin : γ = fun s : ℝ ↦ (s * v.1, s * v.2.1, (0 : ℝ)) := by
        funext s; exact cartExpEps_smul_of_v3_eq_zero hv3 s
      rw [hlin]
      have h1 : HasDerivAt (fun s : ℝ ↦ s * v.1) v.1 t := by
        simpa using (hasDerivAt_id t).mul_const v.1
      have h2 : HasDerivAt (fun s : ℝ ↦ s * v.2.1) v.2.1 t := by
        simpa using (hasDerivAt_id t).mul_const v.2.1
      have h3 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
      simpa [γ', hv3] using h1.prodMk (h2.prodMk h3)
    · set freq := v.2.2 / ε ^ 2
      have hfreq : freq ≠ 0 := div_ne_zero hv3 (pow_ne_zero 2 hε.ne')
      have htrig : γ = fun s : ℝ ↦
          ((v.1 * Real.sin (freq * s) + v.2.1 * (Real.cos (freq * s) - 1)) / freq,
            (v.2.1 * Real.sin (freq * s) - v.1 * (Real.cos (freq * s) - 1)) / freq,
            v.2.2 * s + (v.1 ^ 2 + v.2.1 ^ 2) / (2 * freq ^ 2) *
              (freq * s - Real.sin (freq * s))) := by
        funext s; exact cartExpEps_smul_of_v3_ne_zero hε.ne' hv3 s
      rw [htrig]
      have harg : HasDerivAt (fun s : ℝ ↦ freq * s) freq t := by
        simpa using (hasDerivAt_id t).const_mul freq
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (freq * s)) (Real.cos (freq * t) * freq) t :=
        harg.sin
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (freq * s)) (-Real.sin (freq * t) * freq) t :=
        harg.cos
      have h1 : HasDerivAt
          (fun s : ℝ ↦ (v.1 * Real.sin (freq * s) + v.2.1 * (Real.cos (freq * s) - 1)) / freq)
          (v.1 * Real.cos (freq * t) - v.2.1 * Real.sin (freq * t)) t := by
        convert ((hsin.const_mul v.1).add ((hcos.sub_const 1).const_mul v.2.1)).div_const freq
          using 1
        field_simp [hfreq]; ring
      have h2 : HasDerivAt
          (fun s : ℝ ↦ (v.2.1 * Real.sin (freq * s) - v.1 * (Real.cos (freq * s) - 1)) / freq)
          (v.2.1 * Real.cos (freq * t) + v.1 * Real.sin (freq * t)) t := by
        convert ((hsin.const_mul v.2.1).sub ((hcos.sub_const 1).const_mul v.1)).div_const freq
          using 1
        field_simp [hfreq]; ring
      have h3 : HasDerivAt
          (fun s : ℝ ↦
            v.2.2 * s + (v.1 ^ 2 + v.2.1 ^ 2) / (2 * freq ^ 2) *
              (freq * s - Real.sin (freq * s)))
          (v.2.2 + (v.1 ^ 2 + v.2.1 ^ 2) / 4 *
            (freq * t ^ 2 * Real.sinc (freq * t / 2) ^ 2)) t := by
        have hv2 : HasDerivAt (fun s : ℝ ↦ v.2.2 * s) v.2.2 t := by
          simpa using (hasDerivAt_id t).const_mul v.2.2
        have hrem : HasDerivAt (fun s : ℝ ↦ freq * s - Real.sin (freq * s))
            (freq * (1 - Real.cos (freq * t))) t := by
          convert harg.sub hsin using 1; ring
        convert hv2.add (hrem.const_mul ((v.1 ^ 2 + v.2.1 ^ 2) / (2 * freq ^ 2))) using 1
        rcases eq_or_ne t 0 with rfl | ht
        · simp
        · have htf2 : freq * t / 2 ≠ 0 := div_ne_zero (mul_ne_zero hfreq ht) two_ne_zero
          rw [Real.sinc_of_ne_zero htf2]
          have hcs : Real.cos (freq * t / 2) ^ 2 = 1 - Real.sin (freq * t / 2) ^ 2 :=
            eq_sub_of_add_eq (Real.cos_sq_add_sin_sq (freq * t / 2))
          rw [show freq * t = 2 * (freq * t / 2) by ring, Real.cos_two_mul', hcs]
          field_simp [hfreq, ht]
          ring
      exact h1.prodMk (h2.prodMk h3)
  have hderiv_eq : deriv γ = γ' := funext fun t ↦ (hderiv1 t).deriv
  have hode : ∀ t, deriv (deriv γ) t + christoffelEps ε (γ t) (deriv γ t) (deriv γ t) = 0 := by
    intro t
    rw [hderiv_eq]
    by_cases hv3 : v.2.2 = 0
    · have hlin' : γ' = fun _ : ℝ ↦ (v.1, v.2.1, (0 : ℝ)) := by
        funext s; ext <;> simp [γ', hv3]
      have hγt : γ t = (t * v.1, t * v.2.1, (0 : ℝ)) := cartExpEps_smul_of_v3_eq_zero hv3 t
      rw [hlin', deriv_const', hγt]
      have hθ0 : contactOneForm (t * v.1, t * v.2.1, (0 : ℝ)) (v.1, v.2.1, (0 : ℝ)) = 0 := by
        rw [contactOneForm_apply]; ring
      ext <;> simp [christoffelEps, hθ0]
    · set freq := v.2.2 / ε ^ 2
      have hfreq : freq ≠ 0 := div_ne_zero hv3 (pow_ne_zero 2 hε.ne')
      have htrig' : γ' = fun s : ℝ ↦
          (v.1 * Real.cos (freq * s) - v.2.1 * Real.sin (freq * s),
            v.2.1 * Real.cos (freq * s) + v.1 * Real.sin (freq * s),
            v.2.2 + (v.1 ^ 2 + v.2.1 ^ 2) / (2 * freq) * (1 - Real.cos (freq * s))) := by
        funext s
        refine Prod.ext rfl (Prod.ext rfl ?_)
        rcases eq_or_ne s 0 with rfl | hs
        · simp [γ']
        · have hsf2 : freq * s / 2 ≠ 0 := div_ne_zero (mul_ne_zero hfreq hs) two_ne_zero
          dsimp [γ']
          rw [show v.2.2 / ε ^ 2 * s = freq * s from rfl, Real.sinc_of_ne_zero hsf2]
          have hcs : Real.cos (freq * s / 2) ^ 2 = 1 - Real.sin (freq * s / 2) ^ 2 :=
            eq_sub_of_add_eq (Real.cos_sq_add_sin_sq (freq * s / 2))
          have hv22 : v.2.2 = ε ^ 2 * freq := by dsimp [freq]; field_simp [hε.ne']
          rw [show freq * s = 2 * (freq * s / 2) by ring, Real.cos_two_mul', hcs]
          field_simp [hfreq, hs]
          rw [hv22]
          ring
      have harg : HasDerivAt (fun s : ℝ ↦ freq * s) freq t := by
        simpa using (hasDerivAt_id t).const_mul freq
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (freq * s)) (Real.cos (freq * t) * freq) t :=
        harg.sin
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (freq * s)) (-Real.sin (freq * t) * freq) t :=
        harg.cos
      have hd2 : HasDerivAt γ'
          (-freq * (v.1 * Real.sin (freq * t) + v.2.1 * Real.cos (freq * t)),
            freq * (v.1 * Real.cos (freq * t) - v.2.1 * Real.sin (freq * t)),
            (v.1 ^ 2 + v.2.1 ^ 2) / 2 * Real.sin (freq * t)) t := by
        rw [htrig']
        have h1 : HasDerivAt
            (fun s : ℝ ↦ v.1 * Real.cos (freq * s) - v.2.1 * Real.sin (freq * s))
            (-freq * (v.1 * Real.sin (freq * t) + v.2.1 * Real.cos (freq * t))) t := by
          convert (hcos.const_mul v.1).sub (hsin.const_mul v.2.1) using 1; ring
        have h2 : HasDerivAt
            (fun s : ℝ ↦ v.2.1 * Real.cos (freq * s) + v.1 * Real.sin (freq * s))
            (freq * (v.1 * Real.cos (freq * t) - v.2.1 * Real.sin (freq * t))) t := by
          convert (hcos.const_mul v.2.1).add (hsin.const_mul v.1) using 1; ring
        have h3 : HasDerivAt (fun s : ℝ ↦
            v.2.2 + (v.1 ^ 2 + v.2.1 ^ 2) / (2 * freq) * (1 - Real.cos (freq * s)))
            ((v.1 ^ 2 + v.2.1 ^ 2) / 2 * Real.sin (freq * t)) t := by
          convert ((hasDerivAt_const t (1 : ℝ)).sub hcos).const_mul
            ((v.1 ^ 2 + v.2.1 ^ 2) / (2 * freq)) |>.const_add v.2.2 using 1
          field_simp [hfreq]; ring
        exact h1.prodMk (h2.prodMk h3)
      have hγt : γ t =
          ((v.1 * Real.sin (freq * t) + v.2.1 * (Real.cos (freq * t) - 1)) / freq,
            (v.2.1 * Real.sin (freq * t) - v.1 * (Real.cos (freq * t) - 1)) / freq,
            v.2.2 * t + (v.1 ^ 2 + v.2.1 ^ 2) / (2 * freq ^ 2) *
              (freq * t - Real.sin (freq * t))) :=
        cartExpEps_smul_of_v3_ne_zero hε.ne' hv3 t
      rw [hd2.deriv, hγt, htrig']
      have hθ : contactOneForm
          ((v.1 * Real.sin (freq * t) + v.2.1 * (Real.cos (freq * t) - 1)) / freq,
            (v.2.1 * Real.sin (freq * t) - v.1 * (Real.cos (freq * t) - 1)) / freq,
            v.2.2 * t + (v.1 ^ 2 + v.2.1 ^ 2) / (2 * freq ^ 2) *
              (freq * t - Real.sin (freq * t)))
          (v.1 * Real.cos (freq * t) - v.2.1 * Real.sin (freq * t),
            v.2.1 * Real.cos (freq * t) + v.1 * Real.sin (freq * t),
            v.2.2 + (v.1 ^ 2 + v.2.1 ^ 2) / (2 * freq) * (1 - Real.cos (freq * t))) = v.2.2 := by
        rw [contactOneForm_apply]
        have hsq : Real.sin (freq * t) ^ 2 + Real.cos (freq * t) ^ 2 = 1 :=
          Real.sin_sq_add_cos_sq (freq * t)
        field_simp [hfreq]
        linear_combination -(v.1 ^ 2 + v.2.1 ^ 2) * hsq
      simp only [christoffelEps, hθ]
      have hfreq_inv : (ε ^ 2)⁻¹ * v.2.2 = freq := by dsimp [freq]; ring
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add, Prod.fst_zero]
        linear_combination (v.1 * Real.sin (freq * t) + v.2.1 * Real.cos (freq * t)) * hfreq_inv
      · simp only [Prod.snd_add, Prod.fst_add, Prod.snd_zero, Prod.fst_zero]
        linear_combination -(v.1 * Real.cos (freq * t) - v.2.1 * Real.sin (freq * t)) * hfreq_inv
      · simp only [Prod.snd_add, Prod.snd_zero]
        have heps : (ε ^ 2)⁻¹ = freq / v.2.2 := by
          rw [← hfreq_inv]
          field_simp [hv3]
        rw [heps]
        field_simp [hfreq, hv3]
        ring
  have hgeo : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun t : ℝ ↦ toHeisenberg ε hε (γ t)) Set.univ := by
    rw [TauCeti.Manifold.isGeodesicCurveOn_iff_chart uniqueDiffOn_univ]
    have hγ_mdiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ω
        (fun t : ℝ ↦ toHeisenberg ε hε (γ t)) := hγ_smooth.contMDiff
    refine ⟨(hγ_mdiff.contMDiffOn).of_le (by simp), fun t _ ↦ ?_⟩
    have hchart : extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε (γ t)) ∘
        (fun s : ℝ ↦ toHeisenberg ε hε (γ s)) = γ := funext fun _ ↦ rfl
    rw [hchart, derivWithin_univ, derivWithin_univ]
    have hchr := christoffelMap_heisenbergSpace_apply (toHeisenberg ε hε (γ t))
      (deriv γ t) (deriv γ t)
    simp only [ofHeisenberg_toHeisenberg] at hchr
    rw [hchr]
    exact hode t
  have hbase : toHeisenberg ε hε (γ 0) = toHeisenberg ε hε 0 := by simp [γ]
  have hmd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε) (γ 0)
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        (toHeisenberg ε hε (γ 0))).symm.toContinuousLinearMap) :=
    (hasFDerivAt_id (γ 0)).hasMFDerivAt
  have hcv : TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun t : ℝ ↦ toHeisenberg ε hε (γ t)) Set.univ 0 =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε (γ 0))).symm v := by
    rw [TauCeti.Manifold.curveVelocityWithin_univ]
    have hd0 : HasDerivAt γ v 0 := by
      have h0' := hderiv1 0
      simpa [γ'] using h0'
    exact (hmd.mdifferentiableAt.curveVelocity_comp_mfderiv hd0).trans
      (by rw [hmd.mfderiv]; rfl)
  refine ⟨hgeo, Set.mem_univ 0, ?_⟩
  change TotalSpace.mk' (ℝ × ℝ × ℝ) (toHeisenberg ε hε (γ 0))
    (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun t : ℝ ↦ toHeisenberg ε hε (γ t)) Set.univ 0) = _
  generalize toHeisenberg ε hε (γ 0) = p₀ at hbase hcv ⊢
  cases hbase
  rw [hcv]

/-- Exact identification of `TauCeti.Manifold.riemannianExp` at the origin of
`HeisenbergSpace ε hε` with `toHeisenberg ε hε ∘ cartExpEps ε`. -/
theorem riemannianExp_heisenbergSpace_eq {ε : ℝ} (hε : 0 < ε) (v : ℝ × ℝ × ℝ) :
    TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
        (toHeisenberg ε hε 0)
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm v) =
      toHeisenberg ε hε (cartExpEps ε v) := by
  rw [TauCeti.Manifold.riemannianExp_def,
    (isGeodesicCurve_cartExpEps hε v).eq_maximalGeodesic_of_univ 1, one_smul]

theorem dist_heisenbergSpace_cartExpEps_le {ε : ℝ} (hε : 0 < ε) (v : ℝ × ℝ × ℝ) :
    dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (cartExpEps ε v)) ≤
      √(v.1 ^ 2 + v.2.1 ^ 2 + (ε ^ 2)⁻¹ * v.2.2 ^ 2) := by
  let V := (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm v
  have hle := TauCeti.Manifold.dist_riemannianExp_le (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (M := HeisenbergSpace ε hε) (toHeisenberg ε hε 0) V
  have hnorm : ‖V‖ = √(v.1 ^ 2 + v.2.1 ^ 2 + (ε ^ 2)⁻¹ * v.2.2 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg V), heisenbergSpace_norm_sq_eq]
    simp [V, contactOneForm_apply]
  simpa [V, riemannianExp_heisenbergSpace_eq hε v, hnorm] using hle

theorem dist_heisenbergSpace_expEps_le {ε : ℝ} (hε : 0 < ε) (θ φ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (expEps ε θ φ t)) ≤ t := by
  have h := dist_heisenbergSpace_cartExpEps_le hε (t • unitTangent ε θ φ)
  have h1 : (t * (Real.cos θ * Real.cos φ)) ^ 2 + (t * (Real.cos θ * Real.sin φ)) ^ 2 +
      (ε ^ 2)⁻¹ * (t * (ε * Real.sin θ)) ^ 2 = t ^ 2 := by
    have hsc : (Real.cos θ * Real.cos φ) ^ 2 + (Real.cos θ * Real.sin φ) ^ 2 =
        Real.cos θ ^ 2 := by
      linear_combination Real.cos θ ^ 2 * Real.cos_sq_add_sin_sq φ
    have hε2 : (ε ^ 2)⁻¹ * (t * (ε * Real.sin θ)) ^ 2 = t ^ 2 * Real.sin θ ^ 2 := by
      field_simp [hε.ne']
    rw [show (t * (Real.cos θ * Real.cos φ)) ^ 2 + (t * (Real.cos θ * Real.sin φ)) ^ 2 =
        t ^ 2 * ((Real.cos θ * Real.cos φ) ^ 2 + (Real.cos θ * Real.sin φ) ^ 2) by ring,
      hsc, hε2]
    linear_combination t ^ 2 * Real.cos_sq_add_sin_sq θ
  simpa [expEps, unitTangent, h1, Real.sqrt_sq ht] using h

end LeviCivitaGeodesic

end Papers.arxiv_2511_20491
