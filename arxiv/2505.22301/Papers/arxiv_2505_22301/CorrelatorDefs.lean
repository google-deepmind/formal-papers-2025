module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Critical
   ageing correlators from Schrödinger-invariance", arXiv:2505.22301 (v2),
   https://arxiv.org/abs/2505.22301, DOI: https://doi.org/10.1088/1751-8121/ae2075. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2505_22301.ResponseKernels

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Ageing Correlator Scaling Forms and Integral Representation (`corr-gen`)

Formalizes the physical-ageing correlator and response scaling forms (`gl:1`, `gl:intro`), the
asymptotic equivalence of the two-time response scaling form (`2reponseR`, `gl:3a`), and the
general Janssen–de Dominicis / Schrödinger-invariant integral representation `corr-gen` of the
two-time critical correlator `C(t, s; r)` together with its spatial translation invariance,
`O(d)` rotation invariance, causal temporal support, and `z = 2` scaling covariance from
Sections 1, 2.1, and 3 of Malte Henkel and Stoimen Stoimenov, *Critical ageing correlators from
Schrödinger-invariance* (`arXiv:2505.22301v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_22301.singleTimeFromTwoTime`,
  `Papers.arxiv_2505_22301.autoFromTwoTime`: single-time `C(s; r) = C(s, s; r)` and
  auto-correlator `C(t, s) = C(t, s; 0)` specializations (`gl:1`, line 270).
* `Papers.arxiv_2505_22301.ageingCorrelatorScalingForm`,
  `Papers.arxiv_2505_22301.ageingResponseScalingForm`: dynamical ageing scaling forms (`gl:2`).
* `twoTimeResponseScalingForm_eq_ageing`, `twoTimeResponseScalingForm_auto_tendsto`: identification
  of `2reponseR` with `gl:2` (`z = 2`) and `f_R(y) ~ y^{-λ_R/2}` asymptotics (`gl:3a`).
* `Papers.arxiv_2505_22301.corrGenIntegrand`, `Papers.arxiv_2505_22301.corrGen`: general
  three-point-response integral formula for `C(t, s; r)` (`corr-gen`, lines 522–526).
* `corrGenIntegrand_eq_nonEquilThreePointResponse`: derivation from `corrFT` and `reponseHE`.
* `corrGen_eq_Ioo`, `corrGen_spatialTranslationInvariance`, `corrGen_orthogonalInvariance`,
  `corrGen_scale`: causal `(0, s)` restriction, independence of `r₀`, `O(d)` rotational
  invariance, and `z = 2` dilatation covariance with ageing exponent
  `b = -2ξ + 2δ + 2δ̃₂ - 2ξ̃₂ - 1 - d/2`.

## Source correspondence

* `stoimenov15-correlateur-arxiv.tex`:
  - Section 1, Equations `gl:1`, `gl:2`, `gl:3a` (lines 262–271, 318–327): correlator/response
    specializations, ageing scaling forms, and large-`y` power-law asymptotics.
  - Section 2.1, Equation `corrFT` (lines 385–390): Janssen–de Dominicis white-noise formula.
  - Section 3, Equation `corr-gen` (lines 514–531): explicit three-point integral formula and
    spatial translation invariance.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22301

open Filter MeasureTheory Set Topology
open scoped Pointwise

/-! ### Ageing specializations and scaling forms (`gl:1`, `gl:2`, `gl:3a`) -/

/-- Single-time correlator `C(s; r) := C(s, s; r)` (`gl:1`, line 270). -/
def singleTimeFromTwoTime {d : ℕ} (C : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  C s s r

theorem singleTimeFromTwoTime_def {d : ℕ} (C : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    singleTimeFromTwoTime C = fun s r ↦ C s s r := by
  funext s r; rfl

@[simp]
theorem singleTimeFromTwoTime_apply {d : ℕ} (C : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    singleTimeFromTwoTime C s r = C s s r := by
  rfl

/-- Two-time auto-correlator (or auto-response) at `r = 0`: `C(t, s) := C(t, s; 0)` (line 270). -/
def autoFromTwoTime {d : ℕ} (C : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t s : ℝ) : ℝ :=
  C t s 0

theorem autoFromTwoTime_def {d : ℕ} (C : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    autoFromTwoTime C = fun t s ↦ C t s 0 := by
  funext t s; rfl

@[simp]
theorem autoFromTwoTime_apply {d : ℕ} (C : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t s : ℝ) :
    autoFromTwoTime C t s = C t s 0 := by
  rfl

/-- Generic two-time correlator dynamical scaling form `s^{-b} F_C(t/s; ‖r‖ / s^{1/z})`
(`gl:2`, line 319). -/
def ageingCorrelatorScalingForm {d : ℕ} (z b : ℝ) (F_C : ℝ → ℝ → ℝ) (t s : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  s ^ (-b) * F_C (t / s) (‖r‖ / s ^ (1 / z))

theorem ageingCorrelatorScalingForm_def {d : ℕ} (z b : ℝ) (F_C : ℝ → ℝ → ℝ) :
    ageingCorrelatorScalingForm (d := d) z b F_C =
      fun t s r ↦ s ^ (-b) * F_C (t / s) (‖r‖ / s ^ (1 / z)) := by
  funext t s r; rfl

@[simp]
theorem ageingCorrelatorScalingForm_apply {d : ℕ} (z b : ℝ) (F_C : ℝ → ℝ → ℝ) (t s : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    ageingCorrelatorScalingForm z b F_C t s r =
      s ^ (-b) * F_C (t / s) (‖r‖ / s ^ (1 / z)) := by
  rfl

/-- Auto-correlator specialization `ageingCorrelatorScalingForm z b F_C t s 0 = s^{-b} F_C(t/s, 0)`
(`gl:3a`, line 326). -/
theorem ageingCorrelatorScalingForm_auto {d : ℕ} (z b : ℝ) (F_C : ℝ → ℝ → ℝ) (t s : ℝ) :
    autoFromTwoTime (ageingCorrelatorScalingForm (d := d) z b F_C) t s =
      s ^ (-b) * F_C (t / s) 0 := by
  simp [autoFromTwoTime_apply, ageingCorrelatorScalingForm_apply]

/-- Generic two-time response dynamical scaling form `s^{-1-a} F_R(t/s; ‖r‖ / s^{1/z})`
(`gl:2`, line 320). -/
def ageingResponseScalingForm {d : ℕ} (z a : ℝ) (F_R : ℝ → ℝ → ℝ) (t s : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  s ^ (-1 - a) * F_R (t / s) (‖r‖ / s ^ (1 / z))

theorem ageingResponseScalingForm_def {d : ℕ} (z a : ℝ) (F_R : ℝ → ℝ → ℝ) :
    ageingResponseScalingForm (d := d) z a F_R =
      fun t s r ↦ s ^ (-1 - a) * F_R (t / s) (‖r‖ / s ^ (1 / z)) := by
  funext t s r; rfl

@[simp]
theorem ageingResponseScalingForm_apply {d : ℕ} (z a : ℝ) (F_R : ℝ → ℝ → ℝ) (t s : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    ageingResponseScalingForm z a F_R t s r =
      s ^ (-1 - a) * F_R (t / s) (‖r‖ / s ^ (1 / z)) := by
  rfl

/-- Auto-response specialization `ageingResponseScalingForm z a F_R t s 0 = s^{-1-a} F_R(t/s, 0)`
(`gl:3a`, line 326). -/
theorem ageingResponseScalingForm_auto {d : ℕ} (z a : ℝ) (F_R : ℝ → ℝ → ℝ) (t s : ℝ) :
    autoFromTwoTime (ageingResponseScalingForm (d := d) z a F_R) t s =
      s ^ (-1 - a) * F_R (t / s) 0 := by
  simp [autoFromTwoTime_apply, ageingResponseScalingForm_apply]

/-- Identification of the Schrödinger-covariant response `twoTimeResponseScalingForm` (`2reponseR`)
with `ageingResponseScalingForm` at dynamical exponent `z = 2` (`gl:2`, lines 320, 504–505). -/
theorem twoTimeResponseScalingForm_eq_ageing {d : ℕ} (R₀ M a a' lambdaR t s : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) (hs : 0 < s) :
    twoTimeResponseScalingForm R₀ M a a' lambdaR t s r =
      ageingResponseScalingForm 2 a
        (fun y ρ ↦ R₀ * y ^ (1 + a' - lambdaR / 2) * (y - 1) ^ (-1 - a') *
          Real.exp (-(M / 2) * (ρ ^ 2 / (y - 1)))) t s r := by
  have hne : s ≠ 0 := ne_of_gt hs
  have hs12 : (s ^ (1 / 2 : ℝ)) ^ 2 = s := by
    rw [← Real.rpow_natCast (s ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hs)]
    norm_num
  have harg : (‖r‖ / s ^ (1 / 2 : ℝ)) ^ 2 / (t / s - 1) = ‖r‖ ^ 2 / (t - s) := by
    rw [div_pow, hs12]
    field_simp [hne]
  rw [twoTimeResponseScalingForm_apply, ageingResponseScalingForm_apply, harg]
  ring

/-- Large-`y` power-law asymptotics `f_R(y) ~ R₀ y^{-λ_R / 2}` of `twoTimeResponseScalingForm`
at `z = 2` (`gl:3a`, line 326). -/
theorem twoTimeResponseScalingForm_auto_tendsto {d : ℕ} (R₀ M a a' lambdaR s : ℝ) (hs : 0 < s) :
    Tendsto
      (fun y : ℝ ↦ y ^ (lambdaR / 2) *
        (s ^ (1 + a) * autoFromTwoTime
          (twoTimeResponseScalingForm (d := d) R₀ M a a' lambdaR) (y * s) s))
      atTop (𝓝 R₀) := by
  have hne : s ≠ 0 := ne_of_gt hs
  have hspow : s ^ (1 + a) * s ^ (-1 - a) = 1 := by
    rw [← Real.rpow_add hs, show (1 + a) + (-1 - a) = 0 from by ring, Real.rpow_zero]
  have hsub : Tendsto (fun y : ℝ ↦ 1 - y⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  have hpow : Tendsto (fun y : ℝ ↦ (1 - y⁻¹) ^ (-1 - a')) atTop (𝓝 ((1 : ℝ) ^ (-1 - a'))) :=
    (Real.continuousAt_rpow_const 1 (-1 - a') (Or.inl one_ne_zero)).tendsto.comp hsub
  have hlim : Tendsto (fun y : ℝ ↦ R₀ * (1 - y⁻¹) ^ (-1 - a')) atTop (𝓝 R₀) := by
    simpa only [Real.one_rpow, mul_one] using hpow.const_mul R₀
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with y (hy : 1 < y)
  have hy0 : 0 < y := lt_trans zero_lt_one hy
  have hy1 : 0 < 1 - y⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hy)
  have hys_div : y * s / s = y := mul_div_cancel_right₀ y hne
  have hrat : y - 1 = y * (1 - y⁻¹) := by field_simp [ne_of_gt hy0]
  have hprod : y ^ (lambdaR / 2) * y ^ (1 + a' - lambdaR / 2) * y ^ (-1 - a') = 1 := by
    rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]
    simp only [show lambdaR / 2 + (1 + a' - lambdaR / 2) + (-1 - a') = 0 from by ring,
      Real.rpow_zero]
  rw [autoFromTwoTime_apply, twoTimeResponseScalingForm_apply, norm_zero, zero_pow two_ne_zero,
    zero_div, mul_zero, Real.exp_zero, mul_one, hys_div, hrat,
    Real.mul_rpow (le_of_lt hy0) (le_of_lt hy1)]
  calc
    R₀ * (1 - y⁻¹) ^ (-1 - a')
      = R₀ * ((y ^ (lambdaR / 2) * y ^ (1 + a' - lambdaR / 2) * y ^ (-1 - a')) *
          (1 - y⁻¹) ^ (-1 - a')) * (s ^ (1 + a) * s ^ (-1 - a)) := by
        rw [hprod, hspow, one_mul, mul_one]
    _ = y ^ (lambdaR / 2) * (s ^ (1 + a) *
          (R₀ * s ^ (-1 - a) * y ^ (1 + a' - lambdaR / 2) *
            (y ^ (-1 - a') * (1 - y⁻¹) ^ (-1 - a')))) := by
        ring

/-! ### General correlator integral representation (`corr-gen`, lines 522–526) -/

/-- Integrand of the general two-time correlator formula (`corr-gen`, lines 522–526):
`T Θ(t-u) Θ(s-u) (ts)^ξ (t-s)^{-2(δ-δ̃₂)} u^{2ξ̃₂} (t-u)^{-2δ̃₂} (s-u)^{-2δ̃₂}`
`exp(-M/2 (‖r+r₀-R‖^2/(t-u) + ‖r₀-R‖^2/(s-u))) Φ(threePointSchrodingerInv t s u (r+r₀) r₀ R)`. -/
def corrGenIntegrand {d : ℕ} (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ)
    (t s : ℝ) (r r₀ : EuclideanSpace ℝ (Fin d)) (u : ℝ) (R : EuclideanSpace ℝ (Fin d)) : ℝ :=
  T * heaviside (t - u) * heaviside (s - u) * (t * s) ^ ξ *
    (t - s) ^ (-2 * (δ - δTilde₂)) * u ^ (2 * ξTilde₂) *
    (t - u) ^ (-2 * δTilde₂) * (s - u) ^ (-2 * δTilde₂) *
    Real.exp (-(M / 2) * (‖r + r₀ - R‖ ^ 2 / (t - u)) -
      (M / 2) * (‖r₀ - R‖ ^ 2 / (s - u))) *
    Φ (threePointSchrodingerInv t s u (r + r₀) r₀ R)

theorem corrGenIntegrand_def {d : ℕ} (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ) :
    corrGenIntegrand (d := d) T ξ ξTilde₂ M δ δTilde₂ Φ = fun t s r r₀ u R ↦
      T * heaviside (t - u) * heaviside (s - u) * (t * s) ^ ξ *
        (t - s) ^ (-2 * (δ - δTilde₂)) * u ^ (2 * ξTilde₂) *
        (t - u) ^ (-2 * δTilde₂) * (s - u) ^ (-2 * δTilde₂) *
        Real.exp (-(M / 2) * (‖r + r₀ - R‖ ^ 2 / (t - u)) -
          (M / 2) * (‖r₀ - R‖ ^ 2 / (s - u))) *
        Φ (threePointSchrodingerInv t s u (r + r₀) r₀ R) := by
  funext t s r r₀ u R; rfl

@[simp]
theorem corrGenIntegrand_apply {d : ℕ} (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ)
    (t s : ℝ) (r r₀ : EuclideanSpace ℝ (Fin d)) (u : ℝ) (R : EuclideanSpace ℝ (Fin d)) :
    corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ u R =
      T * heaviside (t - u) * heaviside (s - u) * (t * s) ^ ξ *
        (t - s) ^ (-2 * (δ - δTilde₂)) * u ^ (2 * ξTilde₂) *
        (t - u) ^ (-2 * δTilde₂) * (s - u) ^ (-2 * δTilde₂) *
        Real.exp (-(M / 2) * (‖r + r₀ - R‖ ^ 2 / (t - u)) -
          (M / 2) * (‖r₀ - R‖ ^ 2 / (s - u))) *
        Φ (threePointSchrodingerInv t s u (r + r₀) r₀ R) := by
  rfl

/-- General integral representation (`corr-gen`, lines 522–526) of the two-time critical
correlator `C(t, s; r)` derived from `corrFT`, `reponseHE`, and `3points`. -/
def corrGen {d : ℕ} (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ)
    (t s : ℝ) (r r₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u in Ioi (0 : ℝ), ∫ R : EuclideanSpace ℝ (Fin d),
    corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ u R

theorem corrGen_def {d : ℕ} (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ) :
    corrGen (d := d) T ξ ξTilde₂ M δ δTilde₂ Φ = fun t s r r₀ ↦
      ∫ u in Ioi (0 : ℝ), ∫ R : EuclideanSpace ℝ (Fin d),
        corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ u R := by
  funext t s r r₀; rfl

@[simp]
theorem corrGen_apply {d : ℕ} (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ)
    (t s : ℝ) (r r₀ : EuclideanSpace ℝ (Fin d)) :
    corrGen T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ =
      ∫ u in Ioi (0 : ℝ), ∫ R : EuclideanSpace ℝ (Fin d),
        corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ u R := by
  rfl

/-- Derivation of `corrGenIntegrand` (`corr-gen`, lines 522–526) from `nonEquilThreePointResponse`
(`corrFT` + `reponseHE` + `3points`) with `δ_a = δ_b = δ`, `ξ_a = ξ_b = ξ`, `δ_c = 2 δ̃₂`,
and `ξ̃_c = 2 ξ̃₂`. -/
theorem corrGenIntegrand_eq_nonEquilThreePointResponse {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (r r₀ : EuclideanSpace ℝ (Fin d)) (u : ℝ) (R : EuclideanSpace ℝ (Fin d)) :
    corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ u R =
      T * nonEquilThreePointResponse ξ ξ (2 * ξTilde₂) M M δ δ (2 * δTilde₂) Φ t s u
        (r + r₀) r₀ R := by
  rw [corrGenIntegrand_apply, nonEquilThreePointResponse_apply,
    equilibriumThreePointResponse_apply, Real.mul_rpow ht hs]
  have h1 : -(δ + 2 * δTilde₂ - δ) = -2 * δTilde₂ := by ring
  have h2 : -(δ + δ - 2 * δTilde₂) = -2 * (δ - δTilde₂) := by ring
  rw [h1, h2]
  ring

/-- Causal vanishing of `corrGenIntegrand` when `s ≤ u` (for `u ∈ Ioi 0 \ Ioo 0 s`). -/
theorem corrGenIntegrand_eq_zero_of_le {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ) {t s : ℝ}
    (r r₀ : EuclideanSpace ℝ (Fin d)) {u : ℝ} (hsu : s ≤ u) (R : EuclideanSpace ℝ (Fin d)) :
    corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ u R = 0 := by
  simp [corrGenIntegrand_apply, heaviside_nonpos (sub_nonpos.mpr hsu)]

/-- Causal restriction of the temporal integral in `corrGen` from `Ioi 0` to `Ioo 0 s`
for `0 < s < t` (used in `3.4`, line 539). -/
theorem corrGen_eq_Ioo {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ) (t s : ℝ)
    (r r₀ : EuclideanSpace ℝ (Fin d)) :
    corrGen T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ =
      ∫ u in Ioo (0 : ℝ) s, ∫ R : EuclideanSpace ℝ (Fin d),
        corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ u R := by
  rw [corrGen_apply]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun u hu ↦ hu.1) (fun u hu ↦ ?_)
  have hsu : s ≤ u := not_lt.mp fun hus ↦ hu.2 ⟨hu.1, hus⟩
  have hzero : ∀ R, corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ u R = 0 :=
    fun R ↦ corrGenIntegrand_eq_zero_of_le T ξ ξTilde₂ M δ δTilde₂ Φ r r₀ hsu R
  simp_rw [hzero, integral_zero]

/-- Pointwise spatial shift identity eliminating `r₀` via `R ↦ R + r₀`. -/
theorem corrGenIntegrand_add_r0 {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ) (t s : ℝ)
    (r r₀ : EuclideanSpace ℝ (Fin d)) (u : ℝ) (R : EuclideanSpace ℝ (Fin d)) :
    corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ u (R + r₀) =
      corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r 0 u R := by
  have hr : r + r₀ - (R + r₀) = r - R := by abel
  have hr0 : r₀ - (R + r₀) = 0 - R := by abel
  simp only [corrGenIntegrand_apply, threePointSchrodingerInv_apply, hr, hr0, add_zero]

/-- Spatial translation invariance of `corrGen` (line 530): shifting `R ↦ R + r₀` eliminates
any dependence on the reference point `r₀`. -/
theorem corrGen_spatialTranslationInvariance {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ) (t s : ℝ)
    (r r₀ : EuclideanSpace ℝ (Fin d)) :
    corrGen T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ =
      corrGen T ξ ξTilde₂ M δ δTilde₂ Φ t s r 0 := by
  simp only [corrGen_apply]
  congr 1
  funext u
  rw [← MeasureTheory.integral_add_right_eq_self
    (fun R ↦ corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ u R) r₀]
  congr 1
  funext R
  exact corrGenIntegrand_add_r0 T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ u R

/-- Pointwise `O(d)` invariance of `corrGenIntegrand` under any linear isometry equivalence
`U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)`. -/
theorem corrGenIntegrand_linearIsometryEquiv {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ) (t s : ℝ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d)) (u : ℝ) (R : EuclideanSpace ℝ (Fin d)) :
    corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s (U r) 0 u (U R) =
      corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r 0 u R := by
  have h1 : ‖U r + 0 - U R‖ = ‖r + 0 - R‖ := by
    rw [add_zero, add_zero, ← map_sub, U.norm_map]
  have h2 : ‖(0 : EuclideanSpace ℝ (Fin d)) - U R‖ = ‖(0 : EuclideanSpace ℝ (Fin d)) - R‖ := by
    rw [zero_sub, zero_sub, norm_neg, norm_neg, U.norm_map]
  have h3 : ‖(s - u) • (U r + 0 - U R) - (t - u) • ((0 : EuclideanSpace ℝ (Fin d)) - U R)‖ =
      ‖(s - u) • (r + 0 - R) - (t - u) • ((0 : EuclideanSpace ℝ (Fin d)) - R)‖ := by
    rw [add_zero, add_zero, zero_sub, zero_sub, ← map_sub, ← map_smul, ← map_neg, ← map_smul,
      ← map_sub, U.norm_map]
  simp only [corrGenIntegrand_apply, threePointSchrodingerInv_apply, h1, h2, h3]

/-- Spatial `O(d)` rotation invariance of `corrGen` (line 268): `C(t, s; U r)` equals
`C(t, s; r)` for any orthogonal linear isometry `U`. -/
theorem corrGen_orthogonalInvariance {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ) (t s : ℝ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (r r₀ r₁ : EuclideanSpace ℝ (Fin d)) :
    corrGen T ξ ξTilde₂ M δ δTilde₂ Φ t s (U r) r₀ =
      corrGen T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₁ := by
  rw [corrGen_spatialTranslationInvariance T ξ ξTilde₂ M δ δTilde₂ Φ t s (U r) r₀,
    corrGen_spatialTranslationInvariance T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₁]
  simp only [corrGen_apply]
  congr 1
  funext u
  rw [← (U.measurePreserving).integral_comp U.toHomeomorph.measurableEmbedding
    (fun R ↦ corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s (U r) 0 u R)]
  congr 1
  funext R
  exact corrGenIntegrand_linearIsometryEquiv T ξ ξTilde₂ M δ δTilde₂ Φ t s U r u R

/-- Pointwise `z = 2` rescaling of `corrGenIntegrand` on the causal sector `0 < s < t`,
`u ∈ Ioo 0 s`. -/
theorem corrGenIntegrand_scale {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {t s u : ℝ} (hs : 0 < s) (hst : s < t) (hu0 : 0 < u) (hus : u < s)
    (r r₀ R : EuclideanSpace ℝ (Fin d)) :
    corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ (lam ^ 2 * t) (lam ^ 2 * s)
        (lam • r) (lam • r₀) (lam ^ 2 * u) (lam • R) =
      lam ^ (-4 * (δ - ξ + δTilde₂ - ξTilde₂)) *
        corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ u R := by
  have ht : 0 < t := lt_trans hs hst
  have hut : u < t := lt_trans hus hst
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hsmul1 : lam • r + lam • r₀ = lam • (r + r₀) := (smul_add lam r r₀).symm
  rw [corrGenIntegrand_eq_nonEquilThreePointResponse _ _ _ _ _ _ Φ
        (mul_nonneg (le_of_lt hlam2) (le_of_lt ht))
        (mul_nonneg (le_of_lt hlam2) (le_of_lt hs)) _ _ _ _,
    corrGenIntegrand_eq_nonEquilThreePointResponse _ _ _ _ _ _ Φ (le_of_lt ht) (le_of_lt hs)
      _ _ _ _,
    hsmul1,
    nonEquilThreePointResponse_scale _ _ _ _ _ _ _ _ Φ hlam ht hs hu0 hst (r + r₀) r₀ R]
  have hexp : -2 * ((δ - ξ) + (δ - ξ) + (2 * δTilde₂ - 2 * ξTilde₂)) =
      -4 * (δ - ξ + δTilde₂ - ξTilde₂) := by ring
  rw [hexp]
  ring

/-- `z = 2` dilatation covariance of `corrGen` (`C(λ^2 t, λ^2 s; λ r) = (λ^2)^{-b} C(t, s; r)`)
with ageing exponent `b = -2ξ + 2δ + 2δ̃₂ - 2ξ̃₂ - 1 - d/2` (`exposants`, line 551). -/
theorem corrGen_scale {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {t s : ℝ} (hs : 0 < s) (hst : s < t)
    (r r₀ : EuclideanSpace ℝ (Fin d)) :
    let b : ℝ := -2 * ξ + 2 * δ + 2 * δTilde₂ - 2 * ξTilde₂ - 1 - (d : ℝ) / 2
    corrGen T ξ ξTilde₂ M δ δTilde₂ Φ (lam ^ 2 * t) (lam ^ 2 * s) (lam • r) (lam • r₀) =
      (lam ^ 2) ^ (-b) * corrGen T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ := by
  intro b
  have ht : 0 < t := lt_trans hs hst
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hs' : 0 < lam ^ 2 * s := mul_pos hlam2 hs
  have hst' : lam ^ 2 * s < lam ^ 2 * t := mul_lt_mul_of_pos_left hst hlam2
  rw [corrGen_eq_Ioo T ξ ξTilde₂ M δ δTilde₂ Φ (lam ^ 2 * t) (lam ^ 2 * s) (lam • r) (lam • r₀),
    corrGen_eq_Ioo T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀]
  let G : ℝ → ℝ := fun v ↦ ∫ R : EuclideanSpace ℝ (Fin d),
    corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ (lam ^ 2 * t) (lam ^ 2 * s)
      (lam • r) (lam • r₀) v R
  have hsmul_set : lam ^ 2 • Ioo (0 : ℝ) s = Ioo (0 : ℝ) (lam ^ 2 * s) := by
    ext v
    rw [mem_smul_set_iff_inv_smul_mem₀ (ne_of_gt hlam2)]
    simp only [smul_eq_mul, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩
    · refine ⟨?_, ?_⟩
      · have hpos := mul_pos hlam2 h1
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam2), one_mul] at hpos
        exact hpos
      · calc v = lam ^ 2 * ((lam ^ 2)⁻¹ * v) := by field_simp [ne_of_gt hlam2]
          _ < lam ^ 2 * s := mul_lt_mul_of_pos_left h2 hlam2
    · refine ⟨mul_pos (inv_pos.mpr hlam2) h1, ?_⟩
      calc (lam ^ 2)⁻¹ * v < (lam ^ 2)⁻¹ * (lam ^ 2 * s) :=
            mul_lt_mul_of_pos_left h2 (inv_pos.mpr hlam2)
        _ = s := by field_simp [ne_of_gt hlam2]
  have hsub_u := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
    (μ := (volume : Measure ℝ)) G (Ioo (0 : ℝ) s) hlam2
  rw [Module.finrank_self, pow_one, hsmul_set] at hsub_u
  have h_u_eq : (∫ v in Ioo (0 : ℝ) (lam ^ 2 * s), G v) =
      lam ^ 2 * ∫ u in Ioo (0 : ℝ) s, G (lam ^ 2 * u) := by
    have hmul := congrArg (fun x ↦ lam ^ 2 * x) hsub_u
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam2), one_mul] at hmul
    exact hmul.symm
  have h_inner : ∀ u ∈ Ioo (0 : ℝ) s, G (lam ^ 2 * u) =
      lam ^ ((d : ℝ) - 4 * (δ - ξ + δTilde₂ - ξTilde₂)) *
        ∫ R : EuclideanSpace ℝ (Fin d),
          corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ u R := by
    intro u hu
    let H : EuclideanSpace ℝ (Fin d) → ℝ := fun R' ↦
      corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ (lam ^ 2 * t) (lam ^ 2 * s)
        (lam • r) (lam • r₀) (lam ^ 2 * u) R'
    have hsub_R := MeasureTheory.Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) H lam (hR := le_of_lt hlam)
    rw [finrank_euclideanSpace_fin] at hsub_R
    have hR_eq : (∫ R', H R') = lam ^ d * ∫ R : EuclideanSpace ℝ (Fin d), H (lam • R) := by
      have hmul := congrArg (fun x ↦ lam ^ d * x) hsub_R
      rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d (ne_of_gt hlam)),
        one_mul] at hmul
      exact hmul.symm
    have hpt : (∫ R : EuclideanSpace ℝ (Fin d), H (lam • R)) =
        lam ^ (-4 * (δ - ξ + δTilde₂ - ξTilde₂)) *
          ∫ R : EuclideanSpace ℝ (Fin d),
            corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ u R := by
      rw [← integral_const_mul]
      congr 1
      funext R
      exact corrGenIntegrand_scale T ξ ξTilde₂ M δ δTilde₂ Φ hlam hs hst hu.1 hu.2 r r₀ R
    change (∫ R', H R') = _
    rw [hR_eq, hpt, ← Real.rpow_natCast lam d, ← mul_assoc, ← Real.rpow_add hlam]
    congr 3
    ring
  rw [h_u_eq]
  have h_congr : (∫ u in Ioo (0 : ℝ) s, G (lam ^ 2 * u)) =
      lam ^ ((d : ℝ) - 4 * (δ - ξ + δTilde₂ - ξTilde₂)) *
        ∫ u in Ioo (0 : ℝ) s, ∫ R : EuclideanSpace ℝ (Fin d),
          corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ u R := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo h_inner
  rw [h_congr, ← mul_assoc]
  have hpow_tot : lam ^ 2 * lam ^ ((d : ℝ) - 4 * (δ - ξ + δTilde₂ - ξTilde₂)) =
      (lam ^ 2) ^ (-b) := by
    calc
      lam ^ 2 * lam ^ ((d : ℝ) - 4 * (δ - ξ + δTilde₂ - ξTilde₂))
        = lam ^ (2 : ℝ) * lam ^ ((d : ℝ) - 4 * (δ - ξ + δTilde₂ - ξTilde₂)) := by norm_cast
      _ = lam ^ (2 + ((d : ℝ) - 4 * (δ - ξ + δTilde₂ - ξTilde₂))) :=
          (Real.rpow_add hlam _ _).symm
      _ = lam ^ (2 * (-b)) := by
          congr 1; dsimp only [b]; ring
      _ = (lam ^ 2) ^ (-b) := by
          rw [← Real.rpow_natCast lam 2, ← Real.rpow_mul (le_of_lt hlam), Nat.cast_ofNat]
  rw [hpow_tot]

end Papers.arxiv_2505_22301
