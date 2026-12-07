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
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.TricomiSpecialValues
public import Papers.arxiv_2505_22301.CorrelatorDefs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Single-Time Correlator (`gl:corr-spat`, `gl:expo-spat`)

Formalizes Section 3.2 (Single-time correlator, lines 577–605 of
`stoimenov15-correlateur-arxiv.tex`) of Malte Henkel and Stoimen
Stoimenov, *Critical ageing correlators from Schrödinger-invariance* (`arXiv:2505.22301v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_22301.singleTimeExponentB`, `singleTimeCInf`, `singleTimeCInfLiteral`:
  single-time ageing exponent `\mathfrak{b}` (`gl:expo-spat`, line 599), the repaired
  normalization `T Φ_∞ (π / M)^{d/2}`, and the literal source normalization
  `T Φ_∞ (2π / M)^{d/2}` (line 600).
* `singleTimeExponentB_eq_twoTime`: identification `\mathfrak{b} = b` at `δ̃₂ = δ` (line 603).
* `equalTimeGaussian_shift_identity`: quadratic completion under `R ↦ R + r / 2` yielding
  Eq. `3.7` (line 585).
* `Papers.arxiv_2505_22301.singleTimeCorrStep37`: single-time integral formula (`3.7`,
  line 585).
* `tendsto_corrGen_sub_eps_eq_singleTimeIntegral`: rigorous `ε → 0⁺` limit derivation of
  `singleTimeCorrStep37` from `corrGen T ξ ξ̃₂ M δ δ̃₂ Φ t (t - ε) r r₀` via spatial change of
  variables and dominated convergence.
* `singleTimeCorrStep37_eq_unitIntegral`, `singleTimeCorr_eq_tricomiU`: spatial Gaussian
  integration (`3.9`) and closed-form evaluation in terms of Tricomi's `U` (`3.10`).
* `Papers.arxiv_2505_22301.singleTimeCorrLiteral38`,
  `erratum_singleTime_gaussianFactor_counterexample`,
  `Papers.arxiv_2505_22301.singleTimeCorrLiteral310`,
  `erratum_singleTime_gammaPrefactor_counterexample`: Case-1 source discrepancy witnesses
  (`README.md#formalization-notes`).

## Source correspondence

* `stoimenov15-correlateur-arxiv.tex`:
  - Section 3.2, Equations `gl:corr-spat` (`3.7`–`3.10`) and `gl:expo-spat` (lines 577–605).

## Formalization Notes

* Lines 588 and 600 print `exp(-(M/2) ‖R‖² / (t - u))` and `C_∞ = T Φ_∞ (2π/M)^{d/2}` in place of
  `exp(-M ‖R‖² / (t - u))` and `T Φ_∞ (π/M)^{d/2}` from Eq. `3.7`
  (`erratum_singleTime_gaussianFactor_counterexample`).
* Line 592 prints the prefactor `Γ(4 δ̃₂ - d / 2)` instead of `Γ(2 ξ̃₂ + 1)` when passing from
  Eq. `3.9` to Eq. `3.10` (`erratum_singleTime_gammaPrefactor_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22301

open Filter MeasureTheory Set Topology
open scoped Pointwise Real Nat

/-! ### Single-time exponent, normalization, and Gaussian shift -/

/-- Single-time ageing exponent `\mathfrak{b} = -2ξ - 2ξ̃₂ + 4δ̃₂ - d/2 - 1` (`gl:expo-spat`). -/
def singleTimeExponentB (d : ℕ) (ξ ξTilde₂ δTilde₂ : ℝ) : ℝ :=
  -2 * ξ - 2 * ξTilde₂ + 4 * δTilde₂ - (d : ℝ) / 2 - 1

theorem singleTimeExponentB_def (d : ℕ) (ξ ξTilde₂ δTilde₂ : ℝ) :
    singleTimeExponentB d ξ ξTilde₂ δTilde₂ =
      -2 * ξ - 2 * ξTilde₂ + 4 * δTilde₂ - (d : ℝ) / 2 - 1 := by
  rfl

@[simp]
theorem singleTimeExponentB_apply (d : ℕ) (ξ ξTilde₂ δTilde₂ : ℝ) :
    singleTimeExponentB d ξ ξTilde₂ δTilde₂ =
      -2 * ξ - 2 * ξTilde₂ + 4 * δTilde₂ - (d : ℝ) / 2 - 1 := by
  rfl

/-- Repaired single-time normalization `T Φ_∞ (π / M)^{d/2}` consistent with the Gaussian in
`singleTimeCorrStep37` and the `ε → 0⁺` limit of `corrGen`. -/
def singleTimeCInf (d : ℕ) (T Φ_inf M : ℝ) : ℝ :=
  T * Φ_inf * (Real.pi / M) ^ ((d : ℝ) / 2)

theorem singleTimeCInf_def (d : ℕ) (T Φ_inf M : ℝ) :
    singleTimeCInf d T Φ_inf M = T * Φ_inf * (Real.pi / M) ^ ((d : ℝ) / 2) := by
  rfl

@[simp]
theorem singleTimeCInf_apply (d : ℕ) (T Φ_inf M : ℝ) :
    singleTimeCInf d T Φ_inf M = T * Φ_inf * (Real.pi / M) ^ ((d : ℝ) / 2) := by
  rfl

/-- Literal printed single-time normalization `T Φ_∞ (2π / M)^{d/2}` (`gl:expo-spat`). -/
def singleTimeCInfLiteral (d : ℕ) (T Φ_inf M : ℝ) : ℝ :=
  T * Φ_inf * (2 * Real.pi / M) ^ ((d : ℝ) / 2)

theorem singleTimeCInfLiteral_def (d : ℕ) (T Φ_inf M : ℝ) :
    singleTimeCInfLiteral d T Φ_inf M = T * Φ_inf * (2 * Real.pi / M) ^ ((d : ℝ) / 2) := by
  rfl

@[simp]
theorem singleTimeCInfLiteral_apply (d : ℕ) (T Φ_inf M : ℝ) :
    singleTimeCInfLiteral d T Φ_inf M = T * Φ_inf * (2 * Real.pi / M) ^ ((d : ℝ) / 2) := by
  rfl

/-- Identification `\mathfrak{b} = b` of the single-time and two-time ageing exponents when
`δ̃₂ = δ`. -/
theorem singleTimeExponentB_eq_twoTime (d : ℕ) (ξ ξTilde₂ δ δTilde₂ : ℝ) (hδ : δTilde₂ = δ) :
    singleTimeExponentB d ξ ξTilde₂ δTilde₂ =
      -2 * ξ + 2 * δ + 2 * δTilde₂ - 2 * ξTilde₂ - 1 - (d : ℝ) / 2 := by
  simp only [singleTimeExponentB_apply]
  linarith

/-- Quadratic completion identity under the shift `R ↦ R + (1/2) • r`, symmetrizing
`-(M/2) (‖r - R'‖² + ‖0 - R'‖²) / dt` into `-(M/dt) (‖r‖² / 4 + ‖R‖²)`. -/
theorem equalTimeGaussian_shift_identity {d : ℕ} (M dt : ℝ) (_hdt : dt ≠ 0)
    (r R : EuclideanSpace ℝ (Fin d)) :
    -(M / 2) * (‖r - (R + (1 / 2 : ℝ) • r)‖ ^ 2 / dt) -
        (M / 2) * (‖0 - (R + (1 / 2 : ℝ) • r)‖ ^ 2 / dt) =
      -(M / dt) * (‖r‖ ^ 2 / 4 + ‖R‖ ^ 2) := by
  have h1 : r - (R + (1 / 2 : ℝ) • r) = (1 / 2 : ℝ) • r - R := by module
  have h2 : 0 - (R + (1 / 2 : ℝ) • r) = -((1 / 2 : ℝ) • r + R) := by module
  have hpar := parallelogram_law_with_norm ℝ ((1 / 2 : ℝ) • r) R
  have hhalf : ‖(1 / 2 : ℝ) • r‖ ^ 2 = ‖r‖ ^ 2 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    ring
  rw [h1, h2, norm_neg]
  calc
    -(M / 2) * (‖(1 / 2 : ℝ) • r - R‖ ^ 2 / dt) -
        (M / 2) * (‖(1 / 2 : ℝ) • r + R‖ ^ 2 / dt)
      = -(M / (2 * dt)) * (‖(1 / 2 : ℝ) • r + R‖ ^ 2 + ‖(1 / 2 : ℝ) • r - R‖ ^ 2) := by ring
    _ = -(M / (2 * dt)) * (2 * (‖(1 / 2 : ℝ) • r‖ ^ 2 + ‖R‖ ^ 2)) := by rw [hpar]
    _ = -(M / dt) * (‖r‖ ^ 2 / 4 + ‖R‖ ^ 2) := by rw [hhalf]; ring

/-! ### Single-time integral representation and Tricomi `U` evaluation (`gl:corr-spat`) -/

/-- Single-time correlator integral representation (`gl:corr-spat`) after taking `ε → 0⁺` in
`corrGen` and symmetrizing the spatial Gaussian around `r / 2`. -/
def singleTimeCorrStep37 {d : ℕ} (T Φ_inf M ξ ξTilde₂ δTilde₂ t : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  T * Φ_inf * t ^ (2 * ξ) * ∫ u in Ioo (0 : ℝ) t,
    u ^ (2 * ξTilde₂) * (t - u) ^ (-4 * δTilde₂) *
      ∫ R : EuclideanSpace ℝ (Fin d),
        Real.exp (-(M / (t - u)) * (‖r‖ ^ 2 / 4 + ‖R‖ ^ 2))

theorem singleTimeCorrStep37_def {d : ℕ} (T Φ_inf M ξ ξTilde₂ δTilde₂ t : ℝ) :
    singleTimeCorrStep37 (d := d) T Φ_inf M ξ ξTilde₂ δTilde₂ t = fun r ↦
      T * Φ_inf * t ^ (2 * ξ) * ∫ u in Ioo (0 : ℝ) t,
        u ^ (2 * ξTilde₂) * (t - u) ^ (-4 * δTilde₂) *
          ∫ R : EuclideanSpace ℝ (Fin d),
            Real.exp (-(M / (t - u)) * (‖r‖ ^ 2 / 4 + ‖R‖ ^ 2)) := by
  funext r; rfl

@[simp]
theorem singleTimeCorrStep37_apply {d : ℕ} (T Φ_inf M ξ ξTilde₂ δTilde₂ t : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    singleTimeCorrStep37 T Φ_inf M ξ ξTilde₂ δTilde₂ t r =
      T * Φ_inf * t ^ (2 * ξ) * ∫ u in Ioo (0 : ℝ) t,
        u ^ (2 * ξTilde₂) * (t - u) ^ (-4 * δTilde₂) *
          ∫ R : EuclideanSpace ℝ (Fin d),
            Real.exp (-(M / (t - u)) * (‖r‖ ^ 2 / 4 + ‖R‖ ^ 2)) := by
  rfl

private lemma integral_rexp_neg_mul_sq_euclidean {d : ℕ} {b : ℝ} (hb : 0 < b) :
    ∫ R : EuclideanSpace ℝ (Fin d), Real.exp (-b * ‖R‖ ^ 2) =
      (Real.pi / b) ^ ((d : ℝ) / 2) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin d)) hb
  rw [finrank_euclideanSpace_fin] at h
  exact h

private lemma integrable_rexp_neg_mul_sq_euclidean {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun R : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖R‖ ^ 2)) := by
  have hcexp : Integrable
      (fun R : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(b : ℂ) * ‖R‖ ^ 2)) := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin d)) (b := (b : ℂ)) (by simpa using hb) 0 0
  refine (Complex.reCLM.integrable_comp hcexp).congr (Filter.Eventually.of_forall fun R ↦ ?_)
  change (Complex.exp (-(b : ℂ) * (‖R‖ : ℂ) ^ 2)).re = Real.exp (-b * ‖R‖ ^ 2)
  rw [show -(b : ℂ) * (‖R‖ : ℂ) ^ 2 = ((-b * ‖R‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_ofReal_re]

private lemma bijOn_affine_unit_to_Ioo {t : ℝ} (ht : 0 < t) :
    BijOn (fun v : ℝ ↦ t * (1 - v)) (Ioo 0 1) (Ioo 0 t) := by
  refine ⟨fun v ⟨hv0, hv1⟩ ↦ ⟨mul_pos ht (sub_pos.mpr hv1), ?_⟩,
    fun v₁ _ v₂ _ h ↦ ?_, fun u ⟨hu0, hut⟩ ↦ ⟨1 - u / t, ⟨sub_pos.mpr ?_, ?_⟩, ?_⟩⟩
  · nlinarith
  · have hsub : 1 - v₁ = 1 - v₂ := mul_left_cancel₀ ht.ne' h
    linarith
  · exact (div_lt_one ht).mpr hut
  · exact sub_lt_self 1 (div_pos hu0 ht)
  · field_simp [ht.ne']; ring

/-- Reduction of `singleTimeCorrStep37` to the unit-interval integral over `v = 1 - u / t`. -/
theorem singleTimeCorrStep37_eq_unitIntegral {d : ℕ} (T Φ_inf M ξ ξTilde₂ δTilde₂ t : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) (ht : 0 < t) (hM : 0 < M) :
    singleTimeCorrStep37 T Φ_inf M ξ ξTilde₂ δTilde₂ t r =
      singleTimeCInf d T Φ_inf M * t ^ (-singleTimeExponentB d ξ ξTilde₂ δTilde₂) *
        ∫ v in Ioo (0 : ℝ) 1,
          (1 - v) ^ (2 * ξTilde₂) * v ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
            Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / v) := by
  have hinner : ∀ u ∈ Ioo (0 : ℝ) t,
      u ^ (2 * ξTilde₂) * (t - u) ^ (-4 * δTilde₂) *
          ∫ R : EuclideanSpace ℝ (Fin d), Real.exp (-(M / (t - u)) * (‖r‖ ^ 2 / 4 + ‖R‖ ^ 2)) =
        (Real.pi / M) ^ ((d : ℝ) / 2) *
          (u ^ (2 * ξTilde₂) * (t - u) ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
            Real.exp (-(M * ‖r‖ ^ 2 / 4) / (t - u))) := by
    intro u ⟨_, hut⟩
    have htu : 0 < t - u := sub_pos.mpr hut
    have hb : 0 < M / (t - u) := div_pos hM htu
    have hexp : (fun R : EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-(M / (t - u)) * (‖r‖ ^ 2 / 4 + ‖R‖ ^ 2))) =
        fun R ↦ Real.exp (-(M / (t - u)) * (‖r‖ ^ 2 / 4)) *
          Real.exp (-(M / (t - u)) * ‖R‖ ^ 2) := funext fun R ↦ by
      rw [mul_add, Real.exp_add]
    have hR : ∫ R : EuclideanSpace ℝ (Fin d),
          Real.exp (-(M / (t - u)) * (‖r‖ ^ 2 / 4 + ‖R‖ ^ 2)) =
        Real.exp (-(M * ‖r‖ ^ 2 / 4) / (t - u)) *
          ((Real.pi / M) ^ ((d : ℝ) / 2) * (t - u) ^ ((d : ℝ) / 2)) := by
      rw [hexp, integral_const_mul, integral_rexp_neg_mul_sq_euclidean hb]
      rw [show -(M / (t - u)) * (‖r‖ ^ 2 / 4) = -(M * ‖r‖ ^ 2 / 4) / (t - u) by ring,
        show Real.pi / (M / (t - u)) = (Real.pi / M) * (t - u) by field_simp,
        Real.mul_rpow (div_nonneg Real.pi_pos.le hM.le) htu.le]
    have hpow : (t - u) ^ (-4 * δTilde₂) * (t - u) ^ ((d : ℝ) / 2) =
        (t - u) ^ ((d : ℝ) / 2 - 4 * δTilde₂) := by
      rw [← Real.rpow_add htu]; congr 1; ring
    rw [hR]
    calc
      u ^ (2 * ξTilde₂) * (t - u) ^ (-4 * δTilde₂) *
          (Real.exp (-(M * ‖r‖ ^ 2 / 4) / (t - u)) *
            ((Real.pi / M) ^ ((d : ℝ) / 2) * (t - u) ^ ((d : ℝ) / 2)))
        = (Real.pi / M) ^ ((d : ℝ) / 2) *
            (u ^ (2 * ξTilde₂) * ((t - u) ^ (-4 * δTilde₂) * (t - u) ^ ((d : ℝ) / 2)) *
              Real.exp (-(M * ‖r‖ ^ 2 / 4) / (t - u))) := by ring
      _ = (Real.pi / M) ^ ((d : ℝ) / 2) *
            (u ^ (2 * ξTilde₂) * (t - u) ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
              Real.exp (-(M * ‖r‖ ^ 2 / 4) / (t - u))) := by rw [hpow]
  have hbij := bijOn_affine_unit_to_Ioo ht
  have hderiv : ∀ v ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ t * (1 - x)) (-t) (Ioo 0 1) v := fun v _ ↦
    (((hasDerivAt_id' v).const_sub 1).const_mul t).hasDerivWithinAt |>.congr_deriv (by ring)
  have hsubst : ∫ u in Ioo (0 : ℝ) t,
        u ^ (2 * ξTilde₂) * (t - u) ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
          Real.exp (-(M * ‖r‖ ^ 2 / 4) / (t - u)) =
      t ^ (1 + 2 * ξTilde₂ + ((d : ℝ) / 2 - 4 * δTilde₂)) *
        ∫ v in Ioo (0 : ℝ) 1,
          (1 - v) ^ (2 * ξTilde₂) * v ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
            Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / v) := by
    rw [← hbij.image_eq,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hbij.injOn]
    have hcongr : ∫ v in Ioo (0 : ℝ) 1,
          |-t| • ((t * (1 - v)) ^ (2 * ξTilde₂) *
            (t - t * (1 - v)) ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
            Real.exp (-(M * ‖r‖ ^ 2 / 4) / (t - t * (1 - v)))) =
        ∫ v in Ioo (0 : ℝ) 1,
          t ^ (1 + 2 * ξTilde₂ + ((d : ℝ) / 2 - 4 * δTilde₂)) *
            ((1 - v) ^ (2 * ξTilde₂) * v ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
              Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / v)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun v ⟨hv0, hv1⟩ ↦ ?_
      have hv1_pos : 0 < 1 - v := sub_pos.mpr hv1
      have htu : t - t * (1 - v) = t * v := by ring
      have hexp_arg : -(M * ‖r‖ ^ 2 / 4) / (t * v) = -(M * ‖r‖ ^ 2 / (4 * t)) / v := by
        field_simp [ht.ne', hv0.ne']
      have ht_pow : t * t ^ (2 * ξTilde₂) * t ^ ((d : ℝ) / 2 - 4 * δTilde₂) =
          t ^ (1 + 2 * ξTilde₂ + ((d : ℝ) / 2 - 4 * δTilde₂)) := by
        calc
          t * t ^ (2 * ξTilde₂) * t ^ ((d : ℝ) / 2 - 4 * δTilde₂)
            = t ^ (1 : ℝ) * t ^ (2 * ξTilde₂) * t ^ ((d : ℝ) / 2 - 4 * δTilde₂) := by
              rw [Real.rpow_one]
          _ = t ^ (1 + 2 * ξTilde₂) * t ^ ((d : ℝ) / 2 - 4 * δTilde₂) := by
              rw [← Real.rpow_add ht]
          _ = t ^ (1 + 2 * ξTilde₂ + ((d : ℝ) / 2 - 4 * δTilde₂)) := by
              rw [← Real.rpow_add ht]
      rw [smul_eq_mul, abs_neg, abs_of_pos ht, htu,
        Real.mul_rpow ht.le hv1_pos.le, Real.mul_rpow ht.le hv0.le, hexp_arg]
      calc
        t * (t ^ (2 * ξTilde₂) * (1 - v) ^ (2 * ξTilde₂) *
            (t ^ ((d : ℝ) / 2 - 4 * δTilde₂) * v ^ ((d : ℝ) / 2 - 4 * δTilde₂)) *
            Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / v))
          = (t * t ^ (2 * ξTilde₂) * t ^ ((d : ℝ) / 2 - 4 * δTilde₂)) *
              ((1 - v) ^ (2 * ξTilde₂) * v ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
                Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / v)) := by ring
        _ = _ := by rw [ht_pow]
    rw [hcongr, integral_const_mul]
  have hpow_b : t ^ (2 * ξ) * t ^ (1 + 2 * ξTilde₂ + ((d : ℝ) / 2 - 4 * δTilde₂)) =
      t ^ (-singleTimeExponentB d ξ ξTilde₂ δTilde₂) := by
    rw [← Real.rpow_add ht]
    congr 1
    simp only [singleTimeExponentB_apply]
    ring
  rw [singleTimeCorrStep37_apply, setIntegral_congr_fun measurableSet_Ioo hinner,
    integral_const_mul, hsubst, singleTimeCInf_apply]
  calc
    T * Φ_inf * t ^ (2 * ξ) *
        ((Real.pi / M) ^ ((d : ℝ) / 2) *
          (t ^ (1 + 2 * ξTilde₂ + ((d : ℝ) / 2 - 4 * δTilde₂)) *
            ∫ v in Ioo (0 : ℝ) 1,
              (1 - v) ^ (2 * ξTilde₂) * v ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
                Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / v)))
      = T * Φ_inf * (Real.pi / M) ^ ((d : ℝ) / 2) *
          (t ^ (2 * ξ) * t ^ (1 + 2 * ξTilde₂ + ((d : ℝ) / 2 - 4 * δTilde₂))) *
          ∫ v in Ioo (0 : ℝ) 1,
            (1 - v) ^ (2 * ξTilde₂) * v ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
              Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / v) := by ring
    _ = _ := by rw [hpow_b]

/-- Closed-form evaluation of `singleTimeCorrStep37` in terms of Tricomi's confluent
hypergeometric function `Complex.tricomiU` (`gl:corr-spat`). -/
theorem singleTimeCorr_eq_tricomiU {d : ℕ} (T Φ_inf M ξ ξTilde₂ δTilde₂ t : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) (ht : 0 < t) (hM : 0 < M) (hr : r ≠ 0)
    (hξ : -1 / 2 < ξTilde₂) :
    singleTimeCorrStep37 T Φ_inf M ξ ξTilde₂ δTilde₂ t r =
      singleTimeCInf d T Φ_inf M * Real.Gamma (2 * ξTilde₂ + 1) *
        t ^ (-singleTimeExponentB d ξ ξTilde₂ δTilde₂) *
        Real.exp (-(M * ‖r‖ ^ 2 / (4 * t))) *
        (Complex.tricomiU ((2 * ξTilde₂ + 1 : ℝ) : ℂ) ((4 * δTilde₂ - (d : ℝ) / 2 : ℝ) : ℂ)
          ((M * ‖r‖ ^ 2 / (4 * t) : ℝ) : ℂ)).re := by
  have ha : 0 < 2 * ξTilde₂ + 1 := by linarith
  have hz : 0 < M * ‖r‖ ^ 2 / (4 * t) := by
    have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    positivity
  have htricomi := Real.integral_Ioo_one_sub_rpow_mul_rpow_exp_neg_div_eq_tricomiU
    ha (4 * δTilde₂ - (d : ℝ) / 2) hz
  have hexp_congr :
      (fun v : ℝ ↦ (1 - v) ^ (2 * ξTilde₂) * v ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
        Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / v)) =
      fun v : ℝ ↦ (1 - v) ^ (2 * ξTilde₂ + 1 - 1) * v ^ (-(4 * δTilde₂ - (d : ℝ) / 2)) *
        Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / v) := by
    funext v
    rw [show 2 * ξTilde₂ + 1 - 1 = 2 * ξTilde₂ by ring,
      show -(4 * δTilde₂ - (d : ℝ) / 2) = (d : ℝ) / 2 - 4 * δTilde₂ by ring]
  rw [singleTimeCorrStep37_eq_unitIntegral T Φ_inf M ξ ξTilde₂ δTilde₂ t r ht hM,
    hexp_congr, htricomi]
  ring

/-! ### `ε → 0⁺` limit derivation from `corrGen` (`gl:corr-spat`) -/

private lemma corrGen_gaussian_shift_exponent {d : ℕ} {t s u : ℝ}
    (hus : u < s) (hst : s < t) (r P : EuclideanSpace ℝ (Fin d)) :
    let D := t + s - 2 * u
    let α := Real.sqrt ((t - u) * (s - u) / D)
    let R := ((s - u) / D) • r + α • P
    ‖r + 0 - R‖ ^ 2 / (t - u) + ‖(0 : EuclideanSpace ℝ (Fin d)) - R‖ ^ 2 / (s - u) =
      ‖r‖ ^ 2 / D + ‖P‖ ^ 2 := by
  intro D α R
  have htu : t - u ≠ 0 := by linarith
  have hsu : s - u ≠ 0 := by linarith
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hα_sq : α ^ 2 = (t - u) * (s - u) / D :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (by linarith)) hD_pos.le)
  have hsub : r + 0 - R = ((t - u) / D) • r - α • P := by
    have hcoeff : (1 : ℝ) - (s - u) / D = (t - u) / D := by
      rw [one_sub_div hD_ne]
      dsimp only [D]; ring
    dsimp only [R]
    rw [add_zero, show r - (((s - u) / D) • r + α • P) =
        ((1 : ℝ) - (s - u) / D) • r - α • P by module, hcoeff]
  have hneg : (0 : EuclideanSpace ℝ (Fin d)) - R = -(((s - u) / D) • r + α • P) := by
    dsimp only [R]; module
  rw [hsub, hneg, norm_neg, norm_sub_sq_real, norm_add_sq_real,
    norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, starRingEnd_apply, star_trivial, star_trivial, hα_sq]
  field_simp [htu, hsu, hD_ne]
  dsimp only [D]
  ring

private lemma corrGen_threePointInv_shift {d : ℕ} {t s u : ℝ}
    (hus : u < s) (hst : s < t) (r P : EuclideanSpace ℝ (Fin d)) :
    let D := t + s - 2 * u
    let α := Real.sqrt ((t - u) * (s - u) / D)
    let R := ((s - u) / D) • r + α • P
    let c₁ := 2 * Real.sqrt ((t - u) * (s - u) / (t - s)) / D
    let c₂ := Real.sqrt ((t - s) / D)
    threePointSchrodingerInv t s u (r + 0) 0 R = ‖c₁ • r + c₂ • P‖ ^ 2 := by
  intro D α R c₁ c₂
  have hts : 0 < t - s := sub_pos.mpr hst
  have hsu : 0 < s - u := sub_pos.mpr hus
  have htu : 0 < t - u := by linarith
  have hD : 0 < D := by dsimp only [D]; linarith
  let K := (t - s) * (t - u) * (s - u)
  have hK : 0 < K := mul_pos (mul_pos hts htu) hsu
  have hK1 : Real.sqrt K * c₁ = 2 * (t - u) * (s - u) / D := by
    have hsq : Real.sqrt K * Real.sqrt ((t - u) * (s - u) / (t - s)) = (t - u) * (s - u) := by
      rw [← Real.sqrt_mul hK.le,
        show K * ((t - u) * (s - u) / (t - s)) = ((t - u) * (s - u)) ^ 2 by
          dsimp only [K]; field_simp [hts.ne'],
        Real.sqrt_sq (mul_nonneg htu.le hsu.le)]
    dsimp only [c₁]
    calc
      Real.sqrt K * (2 * Real.sqrt ((t - u) * (s - u) / (t - s)) / D)
        = 2 * (Real.sqrt K * Real.sqrt ((t - u) * (s - u) / (t - s))) / D := by ring
      _ = 2 * (t - u) * (s - u) / D := by rw [hsq]; ring
  have hK2 : Real.sqrt K * c₂ = (t - s) * α := by
    dsimp only [α, K, c₂]
    rw [← Real.sqrt_mul hK.le,
      show (t - s) * (t - u) * (s - u) * ((t - s) / D) =
        (t - s) ^ 2 * ((t - u) * (s - u) / D) by ring,
      Real.sqrt_mul (sq_nonneg (t - s)), Real.sqrt_sq hts.le]
  have hvec : (s - u) • ((r + 0) - R) - (t - u) • (0 - R) =
      Real.sqrt K • (c₁ • r + c₂ • P) := by
    have hcr : (s - u) - (s - u) * ((s - u) / D) + (t - u) * ((s - u) / D) =
        2 * (t - u) * (s - u) / D := by
      have hD_ne : D ≠ 0 := hD.ne'
      field_simp [hD_ne]
      dsimp only [D]; ring
    have hcP : -((s - u) * α) + (t - u) * α = (t - s) * α := by ring
    have hstep : (s - u) • ((r + 0) - R) - (t - u) • (0 - R) =
        (2 * (t - u) * (s - u) / D) • r + ((t - s) * α) • P := by
      dsimp only [R]
      rw [add_zero, zero_sub, smul_neg, sub_neg_eq_add, smul_sub, smul_add, smul_add,
        smul_smul, smul_smul, smul_smul, smul_smul]
      calc
        ((s - u) • r - (((s - u) * ((s - u) / D)) • r + ((s - u) * α) • P)) +
            (((t - u) * ((s - u) / D)) • r + ((t - u) * α) • P)
          = ((s - u) - (s - u) * ((s - u) / D) + (t - u) * ((s - u) / D)) • r +
              (-((s - u) * α) + (t - u) * α) • P := by module
        _ = (2 * (t - u) * (s - u) / D) • r + ((t - s) * α) • P := by rw [hcr, hcP]
    rw [hstep, smul_add, smul_smul, smul_smul, hK1, hK2]
  rw [threePointSchrodingerInv_apply, hvec, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg K),
    mul_pow, Real.sq_sqrt hK.le]
  change (K * ‖c₁ • r + c₂ • P‖ ^ 2) / K = ‖c₁ • r + c₂ • P‖ ^ 2
  exact mul_div_cancel_left₀ _ hK.ne'

private lemma rpow_neg_half_mul_exp_neg_div_le (d : ℕ) {c Z : ℝ} (hc : 0 < c) (hZ : 0 < Z) :
    Z ^ (-(d : ℝ) / 2) * Real.exp (-c / Z) ≤ 1 + (d ! : ℝ) / c ^ d := by
  have hexp_pos : 0 < Real.exp (-c / Z) := Real.exp_pos _
  have hfac_nonneg : 0 ≤ (d ! : ℝ) / c ^ d := by positivity
  rcases le_or_gt 1 Z with hZ1 | hZ1
  · have hp : Z ^ (-(d : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hZ1 (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have he : Real.exp (-c / Z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hZ.le)
    calc
      Z ^ (-(d : ℝ) / 2) * Real.exp (-c / Z) ≤ 1 * 1 := mul_le_mul hp he hexp_pos.le zero_le_one
      _ ≤ 1 + (d ! : ℝ) / c ^ d := by linarith
  · have hp : Z ^ (-(d : ℝ) / 2) ≤ Z ^ (-(d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hZ hZ1.le (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have hZ_pow : Z ^ (-(d : ℝ)) = (Z ^ d)⁻¹ := by
      rw [Real.rpow_neg hZ.le, Real.rpow_natCast]
    have htay : (c / Z) ^ d / (d ! : ℝ) ≤ Real.exp (c / Z) :=
      Real.pow_div_factorial_le_exp (c / Z) (div_pos hc hZ).le d
    have htay_pos : 0 < (c / Z) ^ d / (d ! : ℝ) := by positivity
    have he : Real.exp (-c / Z) ≤ (d ! : ℝ) / c ^ d * Z ^ d := by
      rw [neg_div, Real.exp_neg]
      calc
        (Real.exp (c / Z))⁻¹ ≤ ((c / Z) ^ d / (d ! : ℝ))⁻¹ :=
          inv_anti₀ htay_pos htay
        _ = (d ! : ℝ) / c ^ d * Z ^ d := by
            have hcne : c ≠ 0 := hc.ne'
            have hZne : Z ≠ 0 := hZ.ne'
            rw [div_pow]
            field_simp [hcne, hZne]
    calc
      Z ^ (-(d : ℝ) / 2) * Real.exp (-c / Z)
        ≤ (Z ^ d)⁻¹ * ((d ! : ℝ) / c ^ d * Z ^ d) := by
          rw [← hZ_pow]
          exact mul_le_mul hp he hexp_pos.le (Real.rpow_pos_of_pos hZ _).le
      _ = (d ! : ℝ) / c ^ d := by
          have hZd : Z ^ d ≠ 0 := pow_ne_zero d hZ.ne'
          field_simp [hZd]
      _ ≤ 1 + (d ! : ℝ) / c ^ d := by linarith

private lemma corrGen_sub_eps_eq_scaled_w_integral {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ) (r r₀ : EuclideanSpace ℝ (Fin d))
    (hδ : δTilde₂ = δ) {t ε : ℝ} (hε0 : 0 < ε) (hεt : ε < t) :
    let s := t - ε
    corrGen T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀ =
      T * (t * s) ^ ξ * s ^ (1 + 2 * ξTilde₂ + (d : ℝ) / 2 - 2 * δTilde₂) *
        ∫ w in Ioo (0 : ℝ) 1,
          w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (t - s * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (t + s - 2 * s * w) ^ (-(d : ℝ) / 2) *
            Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t + s - 2 * s * w))) *
            ∫ P : EuclideanSpace ℝ (Fin d),
              Real.exp (-(M / 2) * ‖P‖ ^ 2) *
                Φ (‖(2 * Real.sqrt ((t - s * w) * (s - s * w) / ε) /
                  (t + s - 2 * s * w)) • r +
                  Real.sqrt (ε / (t + s - 2 * s * w)) • P‖ ^ 2) := by
  intro s
  have hs : 0 < s := sub_pos.mpr hεt
  have hst : s < t := sub_lt_self t hε0
  have hts : t - s = ε := by dsimp only [s]; ring
  rw [corrGen_spatialTranslationInvariance T ξ ξTilde₂ M δ δTilde₂ Φ t s r r₀,
    corrGen_eq_Ioo T ξ ξTilde₂ M δ δTilde₂ Φ t s r 0]
  have hinner_u : ∀ u ∈ Ioo (0 : ℝ) s,
      (∫ R : EuclideanSpace ℝ (Fin d), corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r 0 u R) =
        T * (t * s) ^ ξ *
          (u ^ (2 * ξTilde₂) * (t - u) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (s - u) ^ ((d : ℝ) / 2 - 2 * δTilde₂) * (t + s - 2 * u) ^ (-(d : ℝ) / 2) *
            Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t + s - 2 * u))) *
            ∫ P : EuclideanSpace ℝ (Fin d),
              Real.exp (-(M / 2) * ‖P‖ ^ 2) *
                Φ (‖(2 * Real.sqrt ((t - u) * (s - u) / ε) / (t + s - 2 * u)) • r +
                  Real.sqrt (ε / (t + s - 2 * u)) • P‖ ^ 2)) := by
    intro u ⟨hu0, hus⟩
    have htu : 0 < t - u := by linarith
    have hsu : 0 < s - u := sub_pos.mpr hus
    have hD : 0 < t + s - 2 * u := by linarith
    let D := t + s - 2 * u
    let α := Real.sqrt ((t - u) * (s - u) / D)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos (mul_pos htu hsu) hD)
    let shift := ((s - u) / D) • r
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun R ↦ corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r 0 u R) shift]
    have hscale := MeasureTheory.Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun R ↦ corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r 0 u (R + shift))
      α (hR := hα_pos.le)
    rw [finrank_euclideanSpace_fin] at hscale
    have hR_eq : (∫ R : EuclideanSpace ℝ (Fin d),
          corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r 0 u (R + shift)) =
        α ^ d * ∫ P : EuclideanSpace ℝ (Fin d),
          corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r 0 u (shift + α • P) := by
      have hmul := congrArg (fun x ↦ α ^ d * x) hscale
      rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hα_pos.ne'), one_mul] at hmul
      refine hmul.symm.trans ?_
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun P ↦ ?_)
      dsimp only
      rw [add_comm]
    have hpt : ∀ P : EuclideanSpace ℝ (Fin d),
        corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s r 0 u (shift + α • P) =
          (T * (t * s) ^ ξ * u ^ (2 * ξTilde₂) * (t - u) ^ (-2 * δTilde₂) *
            (s - u) ^ (-2 * δTilde₂) * Real.exp (-(M / 2) * (‖r‖ ^ 2 / D))) *
            (Real.exp (-(M / 2) * ‖P‖ ^ 2) *
              Φ (‖(2 * Real.sqrt ((t - u) * (s - u) / ε) / D) • r +
                Real.sqrt (ε / D) • P‖ ^ 2)) := by
      intro P
      have hshift_exp := corrGen_gaussian_shift_exponent hus hst r P
      have hshift_inv := corrGen_threePointInv_shift hus hst r P
      dsimp only at hshift_exp hshift_inv
      have hexp_split : Real.exp (-(M / 2) * (‖r + 0 - (shift + α • P)‖ ^ 2 / (t - u)) -
            (M / 2) * (‖0 - (shift + α • P)‖ ^ 2 / (s - u))) =
          Real.exp (-(M / 2) * (‖r‖ ^ 2 / D)) * Real.exp (-(M / 2) * ‖P‖ ^ 2) := by
        rw [show -(M / 2) * (‖r + 0 - (shift + α • P)‖ ^ 2 / (t - u)) -
              (M / 2) * (‖0 - (shift + α • P)‖ ^ 2 / (s - u)) =
            -(M / 2) * (‖r + 0 - (shift + α • P)‖ ^ 2 / (t - u) +
              ‖0 - (shift + α • P)‖ ^ 2 / (s - u)) by ring,
          hshift_exp, mul_add, Real.exp_add]
      rw [corrGenIntegrand_apply, heaviside_pos htu, heaviside_pos hsu,
        show -2 * (δ - δTilde₂) = 0 by linarith, Real.rpow_zero,
        hexp_split, hshift_inv, hts]
      have hΦ_arg : (2 * Real.sqrt ((t - u) * (s - u) / ε) / D) • r +
            Real.sqrt (ε / D) • P =
          (2 * Real.sqrt ((t - u) * (s - u) / ε) / (t + s - 2 * u)) • r +
            Real.sqrt (ε / (t + s - 2 * u)) • P := by
        rfl
      rw [hΦ_arg]
      ring
    have hα_pow : α ^ d = (t - u) ^ ((d : ℝ) / 2) * (s - u) ^ ((d : ℝ) / 2) *
        D ^ (-(d : ℝ) / 2) := by
      have h1 : α ^ d = ((t - u) * (s - u) / D) ^ ((d : ℝ) / 2) := by
        dsimp only [α]
        rw [← Real.rpow_natCast (Real.sqrt _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (div_nonneg (mul_nonneg htu.le hsu.le) hD.le)]
        congr 1; ring
      rw [h1, Real.div_rpow (mul_nonneg htu.le hsu.le) hD.le, Real.mul_rpow htu.le hsu.le,
        div_eq_mul_inv, ← Real.rpow_neg hD.le, show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring]
    have hpt_tu : (t - u) ^ (-2 * δTilde₂) * (t - u) ^ ((d : ℝ) / 2) =
        (t - u) ^ ((d : ℝ) / 2 - 2 * δTilde₂) := by
      rw [← Real.rpow_add htu]; congr 1; ring
    have hpt_su : (s - u) ^ (-2 * δTilde₂) * (s - u) ^ ((d : ℝ) / 2) =
        (s - u) ^ ((d : ℝ) / 2 - 2 * δTilde₂) := by
      rw [← Real.rpow_add hsu]; congr 1; ring
    simp_rw [hR_eq, hpt, integral_const_mul, hα_pow]
    calc
      (t - u) ^ ((d : ℝ) / 2) * (s - u) ^ ((d : ℝ) / 2) * D ^ (-(d : ℝ) / 2) *
          (T * (t * s) ^ ξ * u ^ (2 * ξTilde₂) * (t - u) ^ (-2 * δTilde₂) *
            (s - u) ^ (-2 * δTilde₂) * Real.exp (-(M / 2) * (‖r‖ ^ 2 / D)) *
            ∫ P : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * ‖P‖ ^ 2) *
              Φ (‖(2 * Real.sqrt ((t - u) * (s - u) / ε) / D) • r +
                Real.sqrt (ε / D) • P‖ ^ 2))
        = T * (t * s) ^ ξ * (u ^ (2 * ξTilde₂) *
            ((t - u) ^ (-2 * δTilde₂) * (t - u) ^ ((d : ℝ) / 2)) *
            ((s - u) ^ (-2 * δTilde₂) * (s - u) ^ ((d : ℝ) / 2)) * D ^ (-(d : ℝ) / 2) *
            Real.exp (-(M / 2) * (‖r‖ ^ 2 / D)) *
            ∫ P : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * ‖P‖ ^ 2) *
              Φ (‖(2 * Real.sqrt ((t - u) * (s - u) / ε) / D) • r +
                Real.sqrt (ε / D) • P‖ ^ 2)) := by ring
      _ = _ := by rw [hpt_tu, hpt_su]
  have hsmul_set : s • Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) s := by
    ext u
    rw [mem_smul_set_iff_inv_smul_mem₀ hs.ne']
    simp only [smul_eq_mul, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩
    · refine ⟨by nlinarith [inv_pos.mpr hs], ?_⟩
      calc u = s * (s⁻¹ * u) := by field_simp [hs.ne']
        _ < s * 1 := mul_lt_mul_of_pos_left h2 hs
        _ = s := mul_one s
    · refine ⟨mul_pos (inv_pos.mpr hs) h1, ?_⟩
      calc s⁻¹ * u < s⁻¹ * s := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hs)
        _ = 1 := inv_mul_cancel₀ hs.ne'
  rw [setIntegral_congr_fun measurableSet_Ioo hinner_u, integral_const_mul]
  let g : ℝ → ℝ := fun u ↦
    u ^ (2 * ξTilde₂) * (t - u) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
      (s - u) ^ ((d : ℝ) / 2 - 2 * δTilde₂) * (t + s - 2 * u) ^ (-(d : ℝ) / 2) *
      Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t + s - 2 * u))) *
      ∫ P : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * ‖P‖ ^ 2) *
        Φ (‖(2 * Real.sqrt ((t - u) * (s - u) / ε) / (t + s - 2 * u)) • r +
          Real.sqrt (ε / (t + s - 2 * u)) • P‖ ^ 2)
  have hsub_u := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
    (μ := (volume : Measure ℝ)) g (Ioo (0 : ℝ) 1) hs
  rw [Module.finrank_self, pow_one, hsmul_set] at hsub_u
  have hu_eq : (∫ u in Ioo (0 : ℝ) s, g u) = s * ∫ w in Ioo (0 : ℝ) 1, g (s * w) := by
    have hmul := congrArg (fun x ↦ s * x) hsub_u
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at hmul
    exact hmul.symm
  have hgw : ∀ w ∈ Ioo (0 : ℝ) 1, g (s * w) =
      s ^ (2 * ξTilde₂ + ((d : ℝ) / 2 - 2 * δTilde₂)) *
        (w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          (t - s * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          (t + s - 2 * s * w) ^ (-(d : ℝ) / 2) *
          Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t + s - 2 * s * w))) *
          ∫ P : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * ‖P‖ ^ 2) *
            Φ (‖(2 * Real.sqrt ((t - s * w) * (s - s * w) / ε) /
              (t + s - 2 * s * w)) • r +
              Real.sqrt (ε / (t + s - 2 * s * w)) • P‖ ^ 2)) := by
    intro w ⟨hw0, hw1⟩
    have hw1_pos : 0 < 1 - w := sub_pos.mpr hw1
    dsimp only [g]
    have hs_sub : s - s * w = s * (1 - w) := by ring
    have hs_pow2 : s ^ (2 * ξTilde₂) * s ^ ((d : ℝ) / 2 - 2 * δTilde₂) =
        s ^ (2 * ξTilde₂ + ((d : ℝ) / 2 - 2 * δTilde₂)) := (Real.rpow_add hs _ _).symm
    rw [hs_sub, Real.mul_rpow hs.le hw0.le, Real.mul_rpow hs.le hw1_pos.le,
      show 2 * (s * w) = 2 * s * w by ring]
    calc
      s ^ (2 * ξTilde₂) * w ^ (2 * ξTilde₂) * (t - s * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          (s ^ ((d : ℝ) / 2 - 2 * δTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂)) *
          (t + s - 2 * s * w) ^ (-(d : ℝ) / 2) *
          Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t + s - 2 * s * w))) *
          ∫ P : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * ‖P‖ ^ 2) *
            Φ (‖(2 * Real.sqrt ((t - s * w) * (s * (1 - w)) / ε) /
              (t + s - 2 * s * w)) • r +
              Real.sqrt (ε / (t + s - 2 * s * w)) • P‖ ^ 2)
        = (s ^ (2 * ξTilde₂) * s ^ ((d : ℝ) / 2 - 2 * δTilde₂)) *
            (w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
              (t - s * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
              (t + s - 2 * s * w) ^ (-(d : ℝ) / 2) *
              Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t + s - 2 * s * w))) *
              ∫ P : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * ‖P‖ ^ 2) *
                Φ (‖(2 * Real.sqrt ((t - s * w) * (s * (1 - w)) / ε) /
                  (t + s - 2 * s * w)) • r +
                  Real.sqrt (ε / (t + s - 2 * s * w)) • P‖ ^ 2)) := by ring
      _ = _ := by rw [hs_pow2, ← hs_sub]
  have hs_pow : s * s ^ (2 * ξTilde₂ + ((d : ℝ) / 2 - 2 * δTilde₂)) =
      s ^ (1 + 2 * ξTilde₂ + (d : ℝ) / 2 - 2 * δTilde₂) := by
    calc
      s * s ^ (2 * ξTilde₂ + ((d : ℝ) / 2 - 2 * δTilde₂))
        = s ^ (1 : ℝ) * s ^ (2 * ξTilde₂ + ((d : ℝ) / 2 - 2 * δTilde₂)) := by rw [Real.rpow_one]
      _ = s ^ (1 + 2 * ξTilde₂ + (d : ℝ) / 2 - 2 * δTilde₂) := by
          rw [← Real.rpow_add hs]; congr 1; ring
  change T * (t * s) ^ ξ * ∫ u in Ioo (0 : ℝ) s, g u = _
  rw [hu_eq, setIntegral_congr_fun measurableSet_Ioo hgw, integral_const_mul,
    ← mul_assoc, ← mul_assoc, mul_assoc (T * (t * s) ^ ξ), hs_pow]

private lemma tendsto_inner_gaussian_limit {d : ℕ} (M Φ_inf t w : ℝ) (Φ : ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin d)) (hM : 0 < M) (ht : 0 < t) (hr : r ≠ 0)
    (hw : w ∈ Ioo (0 : ℝ) 1) (hΦ_cont : Continuous Φ)
    (hΦ_bd : ∃ C : ℝ, ∀ x : ℝ, |Φ x| ≤ C) (hΦ_lim : Tendsto Φ atTop (𝓝 Φ_inf)) :
    Tendsto (fun ε : ℝ ↦ ∫ P : EuclideanSpace ℝ (Fin d),
        Real.exp (-(M / 2) * ‖P‖ ^ 2) *
          Φ (‖(2 * Real.sqrt ((t - (t - ε) * w) * ((t - ε) - (t - ε) * w) / ε) /
              (t + (t - ε) - 2 * (t - ε) * w)) • r +
            Real.sqrt (ε / (t + (t - ε) - 2 * (t - ε) * w)) • P‖ ^ 2))
      (𝓝[>] 0) (𝓝 (Φ_inf * (2 * Real.pi / M) ^ ((d : ℝ) / 2))) := by
  obtain ⟨C, hC⟩ := hΦ_bd
  let c₁ : ℝ → ℝ := fun ε ↦
    2 * Real.sqrt ((t - (t - ε) * w) * ((t - ε) - (t - ε) * w) / ε) /
      (t + (t - ε) - 2 * (t - ε) * w)
  let c₂ : ℝ → ℝ := fun ε ↦ Real.sqrt (ε / (t + (t - ε) - 2 * (t - ε) * w))
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε P ↦
    Real.exp (-(M / 2) * ‖P‖ ^ 2) * Φ (‖c₁ ε • r + c₂ ε • P‖ ^ 2)
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun P ↦ C * Real.exp (-(M / 2) * ‖P‖ ^ 2)
  have hG_int : Integrable (fun P : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(M / 2) * ‖P‖ ^ 2)) :=
    integrable_rexp_neg_mul_sq_euclidean (half_pos hM)
  have h_lim_val : ∫ P : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * ‖P‖ ^ 2) * Φ_inf =
      Φ_inf * (2 * Real.pi / M) ^ ((d : ℝ) / 2) := by
    simp_rw [mul_comm _ Φ_inf, integral_const_mul,
      integral_rexp_neg_mul_sq_euclidean (half_pos hM),
      show Real.pi / (M / 2) = 2 * Real.pi / M by ring]
  have hw1 : 0 < 1 - w := sub_pos.mpr hw.2
  have hD0 : 0 < t + (t - 0) - 2 * (t - 0) * w := by
    have : t + (t - 0) - 2 * (t - 0) * w = 2 * t * (1 - w) := by ring
    rw [this]; positivity
  have hc1_tendsto : Tendsto c₁ (𝓝[>] 0) atTop := by
    let num : ℝ → ℝ := fun ε ↦
      2 * Real.sqrt ((t - (t - ε) * w) * ((t - ε) - (t - ε) * w)) /
        (t + (t - ε) - 2 * (t - ε) * w)
    have hnum_cont : ContinuousAt num 0 := by
      refine ContinuousAt.div ?_ ?_ hD0.ne'
      · refine continuousAt_const.mul (ContinuousAt.sqrt ?_)
        fun_prop
      · fun_prop
    have hnum_val : num 0 = 1 := by
      dsimp only [num]
      have hsq : (t - (t - 0) * w) * ((t - 0) - (t - 0) * w) = (t * (1 - w)) ^ 2 := by ring
      have hden : t + (t - 0) - 2 * (t - 0) * w = 2 * (t * (1 - w)) := by ring
      rw [hsq, Real.sqrt_sq (mul_pos ht hw1).le, hden]
      have htw : t * (1 - w) ≠ 0 := (mul_pos ht hw1).ne'
      field_simp [htw]
    have hnum_lim : Tendsto num (𝓝[>] 0) (𝓝 1) := by
      have htend : Tendsto num (𝓝[>] 0) (𝓝 (num 0)) := hnum_cont.continuousWithinAt.tendsto
      rwa [hnum_val] at htend
    have hsqrt_gt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact Real.sqrt_pos.mpr hε
    have hinv_sqrt : Tendsto (fun ε : ℝ ↦ (Real.sqrt ε)⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsqrt_gt
    have hprod : Tendsto (fun ε : ℝ ↦ num ε * (Real.sqrt ε)⁻¹) (𝓝[>] 0) atTop :=
      hnum_lim.pos_mul_atTop zero_lt_one hinv_sqrt
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with ε ⟨hε0, hεt⟩
    have hnum_nn : 0 ≤ (t - (t - ε) * w) * ((t - ε) - (t - ε) * w) := by
      have h1 : 0 < t - (t - ε) * w := by nlinarith [hw.1, hw.2, hε0]
      have h2 : 0 < (t - ε) - (t - ε) * w := by
        rw [show (t - ε) - (t - ε) * w = (t - ε) * (1 - w) by ring]
        exact mul_pos (sub_pos.mpr hεt) hw1
      exact mul_nonneg h1.le h2.le
    dsimp only [c₁, num]
    conv_rhs =>
      rw [div_eq_mul_inv ((t - (t - ε) * w) * ((t - ε) - (t - ε) * w)) ε,
        Real.sqrt_mul hnum_nn, Real.sqrt_inv]
    ring
  have hc2_tendsto : Tendsto c₂ (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt c₂ 0 := by
      refine ContinuousAt.sqrt (ContinuousAt.div continuousAt_id ?_ hD0.ne')
      fun_prop
    have hval : c₂ 0 = 0 := by dsimp only [c₂]; simp
    have htend : Tendsto c₂ (𝓝[>] 0) (𝓝 (c₂ 0)) := hcont.continuousWithinAt.tendsto
    rwa [hval] at htend
  rw [← h_lim_val]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun ε ↦ ?_
    have hcont : Continuous (F ε) := by
      dsimp only [F]
      exact (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
        (hΦ_cont.comp ((Continuous.norm
          (continuous_const.add (continuous_id.const_smul (c₂ ε)))).pow 2))
    exact hcont.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun P ↦ ?_
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (Real.exp_pos _).le
  · exact hG_int.const_mul C
  · refine Filter.Eventually.of_forall fun P ↦ ?_
    have hnorm_atTop : Tendsto (fun ε : ℝ ↦ ‖c₁ ε • r + c₂ ε • P‖ ^ 2) (𝓝[>] 0) atTop := by
      have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
      have hdiff : Tendsto (fun ε : ℝ ↦ c₁ ε * ‖r‖ - c₂ ε * ‖P‖) (𝓝[>] 0) atTop := by
        simpa [sub_eq_add_neg] using
          (hc1_tendsto.atTop_mul_const hr_pos).atTop_add
            (hc2_tendsto.mul_const ‖P‖).neg
      have hnorm_lim : Tendsto (fun ε : ℝ ↦ ‖c₁ ε • r + c₂ ε • P‖) (𝓝[>] 0) atTop := by
        refine tendsto_atTop_mono' _ ?_ hdiff
        filter_upwards [Ioo_mem_nhdsGT ht] with ε ⟨hε0, hεt⟩
        have hc1_nn : 0 ≤ c₁ ε := by
          dsimp only [c₁]
          have hD : 0 < t + (t - ε) - 2 * (t - ε) * w := by
            have : t + (t - ε) - 2 * (t - ε) * w = ε + 2 * (t - ε) * (1 - w) := by ring
            rw [this]; nlinarith
          positivity
        have hc2_nn : 0 ≤ c₂ ε := Real.sqrt_nonneg _
        have htri := norm_sub_le (c₁ ε • r + c₂ ε • P) (c₂ ε • P)
        rw [add_sub_cancel_right, norm_smul, norm_smul, Real.norm_of_nonneg hc1_nn,
          Real.norm_of_nonneg hc2_nn] at htri
        linarith
      exact (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm_lim
    exact tendsto_const_nhds.mul (hΦ_lim.comp hnorm_atTop)

private lemma continuousOn_inner_gaussian_w {d : ℕ} (M t ε : ℝ) (Φ : ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin d)) (hM : 0 < M) (hε0 : 0 < ε) (hεt : ε < t)
    (hΦ_cont : Continuous Φ) (hΦ_bd : ∃ C : ℝ, ∀ x : ℝ, |Φ x| ≤ C) :
    ContinuousOn (fun w : ℝ ↦ ∫ P : EuclideanSpace ℝ (Fin d),
        Real.exp (-(M / 2) * ‖P‖ ^ 2) *
          Φ (‖(2 * Real.sqrt ((t - (t - ε) * w) * ((t - ε) - (t - ε) * w) / ε) /
              (t + (t - ε) - 2 * (t - ε) * w)) • r +
            Real.sqrt (ε / (t + (t - ε) - 2 * (t - ε) * w)) • P‖ ^ 2))
      (Ioo (0 : ℝ) 1) := by
  obtain ⟨C, hC⟩ := hΦ_bd
  have hs : 0 < t - ε := sub_pos.mpr hεt
  have hG_int : Integrable (fun P : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(M / 2) * ‖P‖ ^ 2)) :=
    integrable_rexp_neg_mul_sq_euclidean (half_pos hM)
  intro w₀ hw₀
  refine ContinuousAt.continuousWithinAt ?_
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun w P ↦
    Real.exp (-(M / 2) * ‖P‖ ^ 2) *
      Φ (‖(2 * Real.sqrt ((t - (t - ε) * w) * ((t - ε) - (t - ε) * w) / ε) /
          (t + (t - ε) - 2 * (t - ε) * w)) • r +
        Real.sqrt (ε / (t + (t - ε) - 2 * (t - ε) * w)) • P‖ ^ 2)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun P ↦ C * Real.exp (-(M / 2) * ‖P‖ ^ 2)) ?_ ?_ (hG_int.const_mul C) ?_
  · refine Filter.Eventually.of_forall fun w ↦ ?_
    have hcont : Continuous (F w) := by
      dsimp only [F]
      exact (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
        (hΦ_cont.comp ((Continuous.norm (continuous_const.add (continuous_id.const_smul
          (Real.sqrt (ε / (t + (t - ε) - 2 * (t - ε) * w)))))).pow 2))
    exact hcont.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun w ↦ Filter.Eventually.of_forall fun P ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (Real.exp_pos _).le
  · refine Filter.Eventually.of_forall fun P ↦ ?_
    have hD0 : t + (t - ε) - 2 * (t - ε) * w₀ ≠ 0 := by
      have : t + (t - ε) - 2 * (t - ε) * w₀ = ε + 2 * (t - ε) * (1 - w₀) := by ring
      rw [this]; nlinarith [hw₀.1, hw₀.2]
    have hcont_w : ContinuousAt (fun w : ℝ ↦ F w P) w₀ := by
      dsimp only [F]
      refine continuousAt_const.mul (hΦ_cont.continuousAt.comp ((ContinuousAt.norm ?_).pow 2))
      have hden : ContinuousAt (fun w : ℝ ↦ t + (t - ε) - 2 * (t - ε) * w) w₀ := by fun_prop
      have hnum : ContinuousAt (fun w : ℝ ↦
          2 * Real.sqrt ((t - (t - ε) * w) * ((t - ε) - (t - ε) * w) / ε)) w₀ :=
        continuousAt_const.mul (ContinuousAt.sqrt (by fun_prop))
      refine ContinuousAt.add ?_ ?_
      · exact ContinuousAt.smul (ContinuousAt.div hnum hden hD0) continuousAt_const
      · exact ContinuousAt.smul (ContinuousAt.sqrt (ContinuousAt.div continuousAt_const hden hD0))
          continuousAt_const
    exact hcont_w.tendsto

/-- Rigorous `ε → 0⁺` derivation of the single-time correlator `singleTimeCorrStep37` (`3.7`)
from the general two-time correlator `corrGen` (`corr-gen`) at `s = t - ε`. -/
theorem tendsto_corrGen_sub_eps_eq_singleTimeIntegral {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ Φ_inf t : ℝ) (Φ : ℝ → ℝ)
    (r r₀ : EuclideanSpace ℝ (Fin d))
    (hM : 0 < M) (ht : 0 < t) (hr : r ≠ 0) (hδ : δTilde₂ = δ)
    (hξ : -1 / 2 < ξTilde₂) (hdim : 0 ≤ (d : ℝ) / 2 - 2 * δTilde₂)
    (hΦ_cont : Continuous Φ) (hΦ_bd : ∃ C : ℝ, ∀ x : ℝ, |Φ x| ≤ C)
    (hΦ_lim : Tendsto Φ atTop (𝓝 Φ_inf)) :
    Tendsto (fun ε : ℝ ↦ corrGen T ξ ξTilde₂ M δ δTilde₂ Φ t (t - ε) r r₀)
      (𝓝[>] 0) (𝓝 (singleTimeCorrStep37 T Φ_inf M ξ ξTilde₂ δTilde₂ t r)) := by
  obtain ⟨C, hC⟩ := hΦ_bd
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hc_pos : 0 < (M / 2) * ‖r‖ ^ 2 := by positivity
  let pref : ℝ → ℝ := fun ε ↦
    T * (t * (t - ε)) ^ ξ * (t - ε) ^ (1 + 2 * ξTilde₂ + (d : ℝ) / 2 - 2 * δTilde₂)
  let F : ℝ → ℝ → ℝ := fun ε w ↦
    w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
      (t - (t - ε) * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
      (t + (t - ε) - 2 * (t - ε) * w) ^ (-(d : ℝ) / 2) *
      Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t + (t - ε) - 2 * (t - ε) * w))) *
      ∫ P : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * ‖P‖ ^ 2) *
        Φ (‖(2 * Real.sqrt ((t - (t - ε) * w) * ((t - ε) - (t - ε) * w) / ε) /
            (t + (t - ε) - 2 * (t - ε) * w)) • r +
          Real.sqrt (ε / (t + (t - ε) - 2 * (t - ε) * w)) • P‖ ^ 2)
  let Flim : ℝ → ℝ := fun w ↦
    w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
      (t * (1 - w)) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
      (2 * t * (1 - w)) ^ (-(d : ℝ) / 2) *
      Real.exp (-(M / 2) * (‖r‖ ^ 2 / (2 * t * (1 - w)))) *
      (Φ_inf * (2 * Real.pi / M) ^ ((d : ℝ) / 2))
  have hpref_lim : Tendsto pref (𝓝[>] 0)
      (𝓝 (T * (t * t) ^ ξ * t ^ (1 + 2 * ξTilde₂ + (d : ℝ) / 2 - 2 * δTilde₂))) := by
    have hcont : ContinuousAt pref 0 := by
      refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) ?_
      · exact ContinuousAt.rpow (continuousAt_const.mul (by fun_prop)) continuousAt_const
          (Or.inl (by simpa using (mul_pos ht ht).ne'))
      · exact ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl (by simpa using ht.ne'))
    have hval : pref 0 = T * (t * t) ^ ξ * t ^ (1 + 2 * ξTilde₂ + (d : ℝ) / 2 - 2 * δTilde₂) := by
      dsimp only [pref]; simp
    have htend : Tendsto pref (𝓝[>] 0) (𝓝 (pref 0)) := hcont.continuousWithinAt.tendsto
    rwa [hval] at htend
  let C_P : ℝ := C * (2 * Real.pi / M) ^ ((d : ℝ) / 2)
  have hC_nn : 0 ≤ C := (abs_nonneg (Φ 0)).trans (hC 0)
  have hCP_nn : 0 ≤ C_P := by positivity
  let K : ℝ := t ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
    (1 + (d ! : ℝ) / ((M / 2) * ‖r‖ ^ 2) ^ d) * C_P
  let bound : ℝ → ℝ := fun w ↦ K * w ^ (2 * ξTilde₂)
  have hbound_int : Integrable bound (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have h1 : IntegrableOn (fun w : ℝ ↦ w ^ (2 * ξTilde₂)) (Ioo (0 : ℝ) 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    exact h1.const_mul K
  have hF_lim : Tendsto (fun ε : ℝ ↦ ∫ w in Ioo (0 : ℝ) 1, F ε w) (𝓝[>] 0)
      (𝓝 (∫ w in Ioo (0 : ℝ) 1, Flim w)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
      ?_ ?_ hbound_int ?_
    · filter_upwards [Ioo_mem_nhdsGT ht] with ε ⟨hε0, hεt⟩
      have hcont_inner := continuousOn_inner_gaussian_w M t ε Φ r hM hε0 hεt hΦ_cont ⟨C, hC⟩
      have hcont_pre : ContinuousOn (fun w : ℝ ↦
          w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (t - (t - ε) * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (t + (t - ε) - 2 * (t - ε) * w) ^ (-(d : ℝ) / 2) *
            Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t + (t - ε) - 2 * (t - ε) * w))))
          (Ioo (0 : ℝ) 1) := by
        intro w ⟨hw0, hw1⟩
        have htu : t - (t - ε) * w ≠ 0 := by
          have : t - (t - ε) * w = t * (1 - w) + ε * w := by ring
          rw [this]; nlinarith
        have hD : t + (t - ε) - 2 * (t - ε) * w ≠ 0 := by
          have : t + (t - ε) - 2 * (t - ε) * w = ε + 2 * (t - ε) * (1 - w) := by ring
          rw [this]; nlinarith
        refine ContinuousAt.continuousWithinAt ?_
        refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul
          (ContinuousAt.mul ?_ ?_) ?_) ?_) ?_
        · exact ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hw0.ne')
        · exact ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl (sub_pos.mpr hw1).ne')
        · exact ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl htu)
        · exact ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl hD)
        · exact Real.continuous_exp.continuousAt.comp (ContinuousAt.mul continuousAt_const
            (ContinuousAt.div continuousAt_const (by fun_prop) hD))
      exact (hcont_pre.mul hcont_inner).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [Ioo_mem_nhdsGT ht] with ε ⟨hε0, hεt⟩
      refine (ae_restrict_mem measurableSet_Ioo).mono fun w ⟨hw0, hw1⟩ ↦ ?_
      have hw1_pos : 0 < 1 - w := sub_pos.mpr hw1
      have htsw_pos : 0 < t - (t - ε) * w := by
        have : t - (t - ε) * w = t * (1 - w) + ε * w := by ring
        rw [this]; nlinarith
      have htsw_le : t - (t - ε) * w ≤ t := by nlinarith [sub_pos.mpr hεt]
      have hD_pos : 0 < t + (t - ε) - 2 * (t - ε) * w := by
        have : t + (t - ε) - 2 * (t - ε) * w = ε + 2 * (t - ε) * (1 - w) := by ring
        rw [this]; nlinarith [sub_pos.mpr hεt]
      have h1w_le : (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) ≤ 1 :=
        Real.rpow_le_one hw1_pos.le (by linarith) hdim
      have htsw_rpow : (t - (t - ε) * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) ≤
          t ^ ((d : ℝ) / 2 - 2 * δTilde₂) :=
        Real.rpow_le_rpow htsw_pos.le htsw_le hdim
      have hZ_bd : (t + (t - ε) - 2 * (t - ε) * w) ^ (-(d : ℝ) / 2) *
            Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t + (t - ε) - 2 * (t - ε) * w))) ≤
          1 + (d ! : ℝ) / ((M / 2) * ‖r‖ ^ 2) ^ d := by
        rw [show -(M / 2) * (‖r‖ ^ 2 / (t + (t - ε) - 2 * (t - ε) * w)) =
          -((M / 2) * ‖r‖ ^ 2) / (t + (t - ε) - 2 * (t - ε) * w) by ring]
        exact rpow_neg_half_mul_exp_neg_div_le d hc_pos hD_pos
      have hP_bd : ‖∫ P : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * ‖P‖ ^ 2) *
            Φ (‖(2 * Real.sqrt ((t - (t - ε) * w) * ((t - ε) - (t - ε) * w) / ε) /
                (t + (t - ε) - 2 * (t - ε) * w)) • r +
              Real.sqrt (ε / (t + (t - ε) - 2 * (t - ε) * w)) • P‖ ^ 2)‖ ≤ C_P := by
        have hG_int : Integrable
            (fun P : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(M / 2) * ‖P‖ ^ 2)) :=
          integrable_rexp_neg_mul_sq_euclidean (half_pos hM)
        have h_int_norm : (∫ P : EuclideanSpace ℝ (Fin d),
              ‖Real.exp (-(M / 2) * ‖P‖ ^ 2) *
                Φ (‖(2 * Real.sqrt ((t - (t - ε) * w) * ((t - ε) - (t - ε) * w) / ε) /
                    (t + (t - ε) - 2 * (t - ε) * w)) • r +
                  Real.sqrt (ε / (t + (t - ε) - 2 * (t - ε) * w)) • P‖ ^ 2)‖) ≤ C_P := by
          refine (integral_mono_of_nonneg ?_ (hG_int.const_mul C) ?_).trans_eq ?_
          · exact Eventually.of_forall fun _ ↦ norm_nonneg _
          · refine Eventually.of_forall fun P ↦ ?_
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hC _) (Real.exp_pos _).le
          · rw [integral_const_mul, integral_rexp_neg_mul_sq_euclidean (half_pos hM),
              show Real.pi / (M / 2) = 2 * Real.pi / M by ring]
        exact (norm_integral_le_integral_norm _).trans h_int_norm
      have hw_nn : 0 ≤ w ^ (2 * ξTilde₂) := Real.rpow_nonneg hw0.le _
      have hprod_nn : 0 ≤ w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          (t - (t - ε) * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          (t + (t - ε) - 2 * (t - ε) * w) ^ (-(d : ℝ) / 2) *
          Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t + (t - ε) - 2 * (t - ε) * w))) := by positivity
      have hZ_step : w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (t - (t - ε) * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (t + (t - ε) - 2 * (t - ε) * w) ^ (-(d : ℝ) / 2) *
            Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t + (t - ε) - 2 * (t - ε) * w))) ≤
          w ^ (2 * ξTilde₂) * 1 * t ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (1 + (d ! : ℝ) / ((M / 2) * ‖r‖ ^ 2) ^ d) := by
        rw [mul_assoc (w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          (t - (t - ε) * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂))]
        gcongr
      rw [Real.norm_eq_abs] at hP_bd
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hprod_nn]
      calc
        w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (t - (t - ε) * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (t + (t - ε) - 2 * (t - ε) * w) ^ (-(d : ℝ) / 2) *
            Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t + (t - ε) - 2 * (t - ε) * w))) *
            |∫ P : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * ‖P‖ ^ 2) *
              Φ (‖(2 * Real.sqrt ((t - (t - ε) * w) * ((t - ε) - (t - ε) * w) / ε) /
                  (t + (t - ε) - 2 * (t - ε) * w)) • r +
                Real.sqrt (ε / (t + (t - ε) - 2 * (t - ε) * w)) • P‖ ^ 2)|
          ≤ (w ^ (2 * ξTilde₂) * 1 * t ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
              (1 + (d ! : ℝ) / ((M / 2) * ‖r‖ ^ 2) ^ d)) * C_P :=
            mul_le_mul hZ_step hP_bd (abs_nonneg _) (by positivity)
        _ = K * w ^ (2 * ξTilde₂) := by dsimp only [K]; ring
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun w hw ↦ ?_
      have hw1 : 0 < 1 - w := sub_pos.mpr hw.2
      have htw_pos : 0 < t * (1 - w) := mul_pos ht hw1
      have h2tw_pos : 0 < 2 * t * (1 - w) := by positivity
      have hcont_pre : ContinuousAt (fun ε : ℝ ↦
          w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (t - (t - ε) * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (t + (t - ε) - 2 * (t - ε) * w) ^ (-(d : ℝ) / 2) *
            Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t + (t - ε) - 2 * (t - ε) * w)))) 0 := by
        have htw0 : t - (t - 0) * w ≠ 0 := by
          rw [show t - (t - 0) * w = t * (1 - w) by ring]; exact htw_pos.ne'
        have hD0 : t + (t - 0) - 2 * (t - 0) * w ≠ 0 := by
          rw [show t + (t - 0) - 2 * (t - 0) * w = 2 * t * (1 - w) by ring]; exact h2tw_pos.ne'
        refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul
          continuousAt_const continuousAt_const) ?_) ?_) ?_
        · exact ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl htw0)
        · exact ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl hD0)
        · exact Real.continuous_exp.continuousAt.comp (ContinuousAt.mul continuousAt_const
            (ContinuousAt.div continuousAt_const (by fun_prop) hD0))
      have hpre_lim : Tendsto (fun ε : ℝ ↦
          w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (t - (t - ε) * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (t + (t - ε) - 2 * (t - ε) * w) ^ (-(d : ℝ) / 2) *
            Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t + (t - ε) - 2 * (t - ε) * w)))) (𝓝[>] 0)
          (𝓝 (w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (t * (1 - w)) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (2 * t * (1 - w)) ^ (-(d : ℝ) / 2) *
            Real.exp (-(M / 2) * (‖r‖ ^ 2 / (2 * t * (1 - w)))))) := by
        have htend : Tendsto (fun ε : ℝ ↦
            w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
              (t - (t - ε) * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
              (t + (t - ε) - 2 * (t - ε) * w) ^ (-(d : ℝ) / 2) *
              Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t + (t - ε) - 2 * (t - ε) * w)))) (𝓝[>] 0)
            (𝓝 (w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
              (t - (t - 0) * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
              (t + (t - 0) - 2 * (t - 0) * w) ^ (-(d : ℝ) / 2) *
              Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t + (t - 0) - 2 * (t - 0) * w))))) :=
          hcont_pre.continuousWithinAt.tendsto
        rwa [show t - (t - (0 : ℝ)) * w = t * (1 - w) by ring,
          show t + (t - (0 : ℝ)) - 2 * (t - (0 : ℝ)) * w = 2 * t * (1 - w) by ring] at htend
      exact hpre_lim.mul (tendsto_inner_gaussian_limit M Φ_inf t w Φ r hM ht hr hw
        hΦ_cont ⟨C, hC⟩ hΦ_lim)
  have hlim_eq : T * (t * t) ^ ξ * t ^ (1 + 2 * ξTilde₂ + (d : ℝ) / 2 - 2 * δTilde₂) *
        ∫ w in Ioo (0 : ℝ) 1, Flim w =
      singleTimeCorrStep37 T Φ_inf M ξ ξTilde₂ δTilde₂ t r := by
    have hcongr_w : ∀ w ∈ Ioo (0 : ℝ) 1, Flim w =
        (t ^ ((d : ℝ) / 2 - 2 * δTilde₂) * t ^ (-(d : ℝ) / 2) *
          Φ_inf * (Real.pi / M) ^ ((d : ℝ) / 2)) *
          (w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
            Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / (1 - w))) := by
      intro w ⟨_, hw1⟩
      have hw1_pos : 0 < 1 - w := sub_pos.mpr hw1
      have h2t : (2 * t * (1 - w)) ^ (-(d : ℝ) / 2) =
          (2 : ℝ) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * (1 - w) ^ (-(d : ℝ) / 2) := by
        rw [Real.mul_rpow (by positivity) hw1_pos.le, Real.mul_rpow zero_le_two ht.le]
      have hpi : (2 * Real.pi / M) ^ ((d : ℝ) / 2) =
          (2 : ℝ) ^ ((d : ℝ) / 2) * (Real.pi / M) ^ ((d : ℝ) / 2) := by
        rw [show 2 * Real.pi / M = 2 * (Real.pi / M) by ring,
          Real.mul_rpow zero_le_two (div_nonneg Real.pi_pos.le hM.le)]
      have h2cancel : (2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add zero_lt_two, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring,
          Real.rpow_zero]
      have hw1_pow : (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) * (1 - w) ^ (-(d : ℝ) / 2) =
          (1 - w) ^ ((d : ℝ) / 2 - 4 * δTilde₂) := by
        rw [← Real.rpow_add hw1_pos, ← Real.rpow_add hw1_pos]; congr 1; ring
      have hexp_arg : -(M / 2) * (‖r‖ ^ 2 / (2 * t * (1 - w))) =
          -(M * ‖r‖ ^ 2 / (4 * t)) / (1 - w) := by
        field_simp [ht.ne', hw1_pos.ne']; ring
      dsimp only [Flim]
      rw [Real.mul_rpow ht.le hw1_pos.le, h2t, hpi, hexp_arg]
      calc
        w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (t ^ ((d : ℝ) / 2 - 2 * δTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂)) *
            ((2 : ℝ) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * (1 - w) ^ (-(d : ℝ) / 2)) *
            Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / (1 - w)) *
            (Φ_inf * ((2 : ℝ) ^ ((d : ℝ) / 2) * (Real.pi / M) ^ ((d : ℝ) / 2)))
          = (t ^ ((d : ℝ) / 2 - 2 * δTilde₂) * t ^ (-(d : ℝ) / 2) *
              Φ_inf * (Real.pi / M) ^ ((d : ℝ) / 2)) *
              ((2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2)) *
              (w ^ (2 * ξTilde₂) *
                ((1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
                  (1 - w) ^ (-(d : ℝ) / 2)) *
                Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / (1 - w))) := by ring
        _ = _ := by rw [h2cancel, mul_one, hw1_pow]
    have hbij : BijOn (fun v : ℝ ↦ 1 - v) (Ioo 0 1) (Ioo 0 1) :=
      ⟨fun v ⟨hv0, hv1⟩ ↦ ⟨by linarith, by linarith⟩, fun _ _ _ _ h ↦ by linarith,
        fun w ⟨hw0, hw1⟩ ↦ ⟨1 - w, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hderiv : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ ↦ 1 - x) (-1) (Ioo 0 1) v :=
      fun v _ ↦ ((hasDerivAt_id' v).const_sub 1).hasDerivWithinAt
    have hreflect : ∫ w in Ioo (0 : ℝ) 1,
          w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
            Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / (1 - w)) =
        ∫ v in Ioo (0 : ℝ) 1,
          (1 - v) ^ (2 * ξTilde₂) * v ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
            Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / v) := by
      conv_lhs => rw [← hbij.image_eq]
      rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hbij.injOn]
      refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
      rw [abs_neg, abs_one, one_smul, sub_sub_cancel]
    have ht_tot : (t * t) ^ ξ * t ^ (1 + 2 * ξTilde₂ + (d : ℝ) / 2 - 2 * δTilde₂) *
          (t ^ ((d : ℝ) / 2 - 2 * δTilde₂) * t ^ (-(d : ℝ) / 2)) =
        t ^ (-singleTimeExponentB d ξ ξTilde₂ δTilde₂) := by
      rw [Real.mul_rpow ht.le ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht,
        ← Real.rpow_add ht]
      congr 1
      simp only [singleTimeExponentB_apply]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr_w, integral_const_mul, hreflect,
      singleTimeCorrStep37_eq_unitIntegral T Φ_inf M ξ ξTilde₂ δTilde₂ t r ht hM,
      singleTimeCInf_apply]
    calc
      T * (t * t) ^ ξ * t ^ (1 + 2 * ξTilde₂ + (d : ℝ) / 2 - 2 * δTilde₂) *
          ((t ^ ((d : ℝ) / 2 - 2 * δTilde₂) * t ^ (-(d : ℝ) / 2) *
            Φ_inf * (Real.pi / M) ^ ((d : ℝ) / 2)) *
            ∫ v in Ioo (0 : ℝ) 1, (1 - v) ^ (2 * ξTilde₂) * v ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
              Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / v))
        = T * Φ_inf * (Real.pi / M) ^ ((d : ℝ) / 2) *
            ((t * t) ^ ξ * t ^ (1 + 2 * ξTilde₂ + (d : ℝ) / 2 - 2 * δTilde₂) *
              (t ^ ((d : ℝ) / 2 - 2 * δTilde₂) * t ^ (-(d : ℝ) / 2))) *
            ∫ v in Ioo (0 : ℝ) 1, (1 - v) ^ (2 * ξTilde₂) * v ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
              Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / v) := by ring
      _ = _ := by rw [ht_tot]
  have hprod_lim : Tendsto (fun ε : ℝ ↦ pref ε * ∫ w in Ioo (0 : ℝ) 1, F ε w)
      (𝓝[>] 0) (𝓝 (singleTimeCorrStep37 T Φ_inf M ξ ξTilde₂ δTilde₂ t r)) := by
    have h := hpref_lim.mul hF_lim
    rwa [hlim_eq] at h
  refine hprod_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with ε ⟨hε0, hεt⟩
  exact (corrGen_sub_eps_eq_scaled_w_integral T ξ ξTilde₂ M δ δTilde₂ Φ r r₀ hδ hε0 hεt).symm

/-! ### Case-1 source discrepancy counterexamples (`README.md#formalization-notes`) -/

/-- Literal Eq. `3.8` (line 588) of the source paper, using `exp(-(M/2) ‖R‖² / (t - u))` instead
of `exp(-M ‖R‖² / (t - u))` from Eq. `3.7`. -/
def singleTimeCorrLiteral38 {d : ℕ} (T Φ_inf M ξ ξTilde₂ δTilde₂ t : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  T * Φ_inf * t ^ (2 * ξ) * ∫ u in Ioo (0 : ℝ) t,
    u ^ (2 * ξTilde₂) * (t - u) ^ (-4 * δTilde₂) *
      Real.exp (-(M / 4) * (‖r‖ ^ 2 / (t - u))) *
      ∫ R : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * (‖R‖ ^ 2 / (t - u)))

theorem singleTimeCorrLiteral38_def {d : ℕ} (T Φ_inf M ξ ξTilde₂ δTilde₂ t : ℝ) :
    singleTimeCorrLiteral38 (d := d) T Φ_inf M ξ ξTilde₂ δTilde₂ t = fun r ↦
      T * Φ_inf * t ^ (2 * ξ) * ∫ u in Ioo (0 : ℝ) t,
        u ^ (2 * ξTilde₂) * (t - u) ^ (-4 * δTilde₂) *
          Real.exp (-(M / 4) * (‖r‖ ^ 2 / (t - u))) *
          ∫ R : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * (‖R‖ ^ 2 / (t - u))) := by
  funext r; rfl

@[simp]
theorem singleTimeCorrLiteral38_apply {d : ℕ} (T Φ_inf M ξ ξTilde₂ δTilde₂ t : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    singleTimeCorrLiteral38 T Φ_inf M ξ ξTilde₂ δTilde₂ t r =
      T * Φ_inf * t ^ (2 * ξ) * ∫ u in Ioo (0 : ℝ) t,
        u ^ (2 * ξTilde₂) * (t - u) ^ (-4 * δTilde₂) *
          Real.exp (-(M / 4) * (‖r‖ ^ 2 / (t - u))) *
          ∫ R : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * (‖R‖ ^ 2 / (t - u))) := by
  rfl

/-- Literal Eq. `3.8` equals `2^{d/2}` times `singleTimeCorrStep37` (`3.7`) for `0 < M`. -/
theorem singleTimeCorrLiteral38_eq_twoPow_mul_singleTimeCorrStep37 {d : ℕ}
    (T Φ_inf M ξ ξTilde₂ δTilde₂ t : ℝ) (r : EuclideanSpace ℝ (Fin d))
    (hM : 0 < M) :
    singleTimeCorrLiteral38 T Φ_inf M ξ ξTilde₂ δTilde₂ t r =
      (2 : ℝ) ^ ((d : ℝ) / 2) * singleTimeCorrStep37 T Φ_inf M ξ ξTilde₂ δTilde₂ t r := by
  have hinner : ∀ u ∈ Ioo (0 : ℝ) t,
      u ^ (2 * ξTilde₂) * (t - u) ^ (-4 * δTilde₂) *
          Real.exp (-(M / 4) * (‖r‖ ^ 2 / (t - u))) *
          ∫ R : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * (‖R‖ ^ 2 / (t - u))) =
        (2 : ℝ) ^ ((d : ℝ) / 2) *
          (u ^ (2 * ξTilde₂) * (t - u) ^ (-4 * δTilde₂) *
            ∫ R : EuclideanSpace ℝ (Fin d),
              Real.exp (-(M / (t - u)) * (‖r‖ ^ 2 / 4 + ‖R‖ ^ 2))) := by
    intro u ⟨_, hut⟩
    have htu : 0 < t - u := sub_pos.mpr hut
    have hb1 : 0 < M / (t - u) := div_pos hM htu
    have hb2 : 0 < (M / 2) / (t - u) := div_pos (half_pos hM) htu
    have hR38 : ∫ R : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * (‖R‖ ^ 2 / (t - u))) =
        (2 : ℝ) ^ ((d : ℝ) / 2) * (Real.pi / (M / (t - u))) ^ ((d : ℝ) / 2) := by
      have harg : (fun R : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(M / 2) * (‖R‖ ^ 2 / (t - u)))) =
          fun R ↦ Real.exp (-((M / 2) / (t - u)) * ‖R‖ ^ 2) := funext fun R ↦ by ring_nf
      rw [harg, integral_rexp_neg_mul_sq_euclidean hb2,
        show Real.pi / ((M / 2) / (t - u)) = 2 * (Real.pi / (M / (t - u))) by field_simp,
        Real.mul_rpow zero_le_two (div_nonneg Real.pi_pos.le hb1.le)]
    have hR37 : ∫ R : EuclideanSpace ℝ (Fin d),
          Real.exp (-(M / (t - u)) * (‖r‖ ^ 2 / 4 + ‖R‖ ^ 2)) =
        Real.exp (-(M / 4) * (‖r‖ ^ 2 / (t - u))) *
          (Real.pi / (M / (t - u))) ^ ((d : ℝ) / 2) := by
      have hexp : (fun R : EuclideanSpace ℝ (Fin d) ↦
            Real.exp (-(M / (t - u)) * (‖r‖ ^ 2 / 4 + ‖R‖ ^ 2))) =
          fun R ↦ Real.exp (-(M / 4) * (‖r‖ ^ 2 / (t - u))) *
            Real.exp (-(M / (t - u)) * ‖R‖ ^ 2) := funext fun R ↦ by
        rw [mul_add, Real.exp_add]
        congr 2; ring
      rw [hexp, integral_const_mul, integral_rexp_neg_mul_sq_euclidean hb1]
    rw [hR38, hR37]
    ring
  rw [singleTimeCorrLiteral38_apply, singleTimeCorrStep37_apply,
    setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul]
  ring

/-- Counterexample showing the literal Eq. `3.8` / line 600 normalization differs from
`singleTimeCorrStep37` (`3.7`) by the factor `2^{d/2}` (at `d = 1, M = 1, t = 2, T = 1, Φ_inf = 1,
ξ = 0, ξ̃₂ = 0, δ̃₂ = 0, r = 0`). -/
theorem erratum_singleTime_gaussianFactor_counterexample :
    let d : ℕ := 1
    let T : ℝ := 1
    let Φ_inf : ℝ := 1
    let M : ℝ := 1
    let ξ : ℝ := 0
    let ξTilde₂ : ℝ := 0
    let δTilde₂ : ℝ := 0
    let t : ℝ := 2
    let r : EuclideanSpace ℝ (Fin d) := 0
    singleTimeCorrLiteral38 T Φ_inf M ξ ξTilde₂ δTilde₂ t r =
        (2 : ℝ) ^ ((d : ℝ) / 2) * singleTimeCorrStep37 T Φ_inf M ξ ξTilde₂ δTilde₂ t r ∧
      singleTimeCorrLiteral38 T Φ_inf M ξ ξTilde₂ δTilde₂ t r ≠
        singleTimeCorrStep37 T Φ_inf M ξ ξTilde₂ δTilde₂ t r ∧
      singleTimeCInfLiteral d T Φ_inf M =
        (2 : ℝ) ^ ((d : ℝ) / 2) * singleTimeCInf d T Φ_inf M ∧
      singleTimeCInfLiteral d T Φ_inf M ≠ singleTimeCInf d T Φ_inf M := by
  intro d T Φ_inf M ξ ξTilde₂ δTilde₂ t r
  have hrel := singleTimeCorrLiteral38_eq_twoPow_mul_singleTimeCorrStep37
    T Φ_inf M ξ ξTilde₂ δTilde₂ t r (by norm_num)
  have hc_rel : singleTimeCInfLiteral d T Φ_inf M =
      (2 : ℝ) ^ ((d : ℝ) / 2) * singleTimeCInf d T Φ_inf M := by
    dsimp only [d, T, Φ_inf, M]
    simp only [singleTimeCInfLiteral_apply, singleTimeCInf_apply, div_one]
    rw [Real.mul_rpow zero_le_two Real.pi_pos.le]
    ring
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ ((d : ℝ) / 2) := by
    dsimp only [d]
    norm_num
    rw [← Real.sqrt_eq_rpow]
    exact (Real.lt_sqrt_of_sq_lt (by norm_num)).trans_eq rfl
  have hc_pos : 0 < singleTimeCInf d T Φ_inf M := by
    dsimp only [d, T, Φ_inf, M]
    simp only [singleTimeCInf_apply]
    positivity
  have hint_pos : 0 < ∫ v in Ioo (0 : ℝ) 1,
      (1 - v) ^ (2 * ξTilde₂) * v ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
        Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / v) := by
    have hcongr : ∫ v in Ioo (0 : ℝ) 1,
          (1 - v) ^ (2 * ξTilde₂) * v ^ ((d : ℝ) / 2 - 4 * δTilde₂) *
            Real.exp (-(M * ‖r‖ ^ 2 / (4 * t)) / v) =
        ∫ v in Ioo (0 : ℝ) 1, v ^ (1 / 2 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
      dsimp only [d, M, ξTilde₂, δTilde₂, t, r]
      simp [Real.rpow_zero, Real.exp_zero]
    rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
    norm_num
  have h37_pos : 0 < singleTimeCorrStep37 T Φ_inf M ξ ξTilde₂ δTilde₂ t r := by
    rw [singleTimeCorrStep37_eq_unitIntegral T Φ_inf M ξ ξTilde₂ δTilde₂ t r
      (by norm_num) (by norm_num)]
    exact mul_pos (mul_pos hc_pos (Real.rpow_pos_of_pos (by norm_num) _)) hint_pos
  refine ⟨hrel, ?_, hc_rel, ?_⟩
  · rw [hrel]; exact ne_of_gt (lt_mul_left h37_pos h2pow_gt)
  · rw [hc_rel]; exact ne_of_gt (lt_mul_left hc_pos h2pow_gt)

/-- Literal Eq. `3.10` (line 592) using the printed Gamma prefactor `Γ(4δ̃₂ - d/2)` instead of
`Γ(2ξ̃₂ + 1)` (with `singleTimeCInf` to isolate the Gamma prefactor error). -/
def singleTimeCorrLiteral310 {d : ℕ} (T Φ_inf M ξ ξTilde₂ δTilde₂ t : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  singleTimeCInf d T Φ_inf M * Real.Gamma (4 * δTilde₂ - (d : ℝ) / 2) *
    t ^ (-singleTimeExponentB d ξ ξTilde₂ δTilde₂) *
    Real.exp (-(M * ‖r‖ ^ 2 / (4 * t))) *
    (Complex.tricomiU ((2 * ξTilde₂ + 1 : ℝ) : ℂ) ((4 * δTilde₂ - (d : ℝ) / 2 : ℝ) : ℂ)
      ((M * ‖r‖ ^ 2 / (4 * t) : ℝ) : ℂ)).re

theorem singleTimeCorrLiteral310_def {d : ℕ} (T Φ_inf M ξ ξTilde₂ δTilde₂ t : ℝ) :
    singleTimeCorrLiteral310 (d := d) T Φ_inf M ξ ξTilde₂ δTilde₂ t = fun r ↦
      singleTimeCInf d T Φ_inf M * Real.Gamma (4 * δTilde₂ - (d : ℝ) / 2) *
        t ^ (-singleTimeExponentB d ξ ξTilde₂ δTilde₂) *
        Real.exp (-(M * ‖r‖ ^ 2 / (4 * t))) *
        (Complex.tricomiU ((2 * ξTilde₂ + 1 : ℝ) : ℂ) ((4 * δTilde₂ - (d : ℝ) / 2 : ℝ) : ℂ)
          ((M * ‖r‖ ^ 2 / (4 * t) : ℝ) : ℂ)).re := by
  funext r; rfl

@[simp]
theorem singleTimeCorrLiteral310_apply {d : ℕ} (T Φ_inf M ξ ξTilde₂ δTilde₂ t : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    singleTimeCorrLiteral310 T Φ_inf M ξ ξTilde₂ δTilde₂ t r =
      singleTimeCInf d T Φ_inf M * Real.Gamma (4 * δTilde₂ - (d : ℝ) / 2) *
        t ^ (-singleTimeExponentB d ξ ξTilde₂ δTilde₂) *
        Real.exp (-(M * ‖r‖ ^ 2 / (4 * t))) *
        (Complex.tricomiU ((2 * ξTilde₂ + 1 : ℝ) : ℂ) ((4 * δTilde₂ - (d : ℝ) / 2 : ℝ) : ℂ)
          ((M * ‖r‖ ^ 2 / (4 * t) : ℝ) : ℂ)).re := by
  rfl

/-- Counterexample showing the literal Eq. `3.10` prefactor `Γ(4δ̃₂ - d/2)` differs from the true
prefactor `Γ(2ξ̃₂ + 1)` at `d = 5, δ̃₂ = 5/4, ξ̃₂ = 0, T = 1, Φ_inf = 1, M = 1, ξ = 0, t = 1`
(where `Γ(5/2) ≠ Γ(1)` and `tricomiU 1 (5/2) 1 > 0`). -/
theorem erratum_singleTime_gammaPrefactor_counterexample :
    let d : ℕ := 5
    let T : ℝ := 1
    let Φ_inf : ℝ := 1
    let M : ℝ := 1
    let ξ : ℝ := 0
    let ξTilde₂ : ℝ := 0
    let δTilde₂ : ℝ := 5 / 4
    let t : ℝ := 1
    let r : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 2
    Real.Gamma (4 * δTilde₂ - (d : ℝ) / 2) ≠ Real.Gamma (2 * ξTilde₂ + 1) ∧
      singleTimeCorrLiteral310 T Φ_inf M ξ ξTilde₂ δTilde₂ t r ≠
        singleTimeCorrStep37 T Φ_inf M ξ ξTilde₂ δTilde₂ t r := by
  intro d T Φ_inf M ξ ξTilde₂ δTilde₂ t r
  have hr_ne : r ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) h
    simp [r] at h0
  have hr_sq : ‖r‖ ^ 2 = 4 := by
    dsimp only [r]
    rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have harg_eq : M * ‖r‖ ^ 2 / (4 * t) = 1 := by
    dsimp only [M, t]; rw [hr_sq]; norm_num
  have hgam_52 : Real.Gamma (5 / 2 : ℝ) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hgam_gt : Real.Gamma (2 * ξTilde₂ + 1) < Real.Gamma (4 * δTilde₂ - (d : ℝ) / 2) := by
    have hval1 : 2 * ξTilde₂ + 1 = 1 := by dsimp only [ξTilde₂]; norm_num
    have hval2 : 4 * δTilde₂ - (d : ℝ) / 2 = 5 / 2 := by dsimp only [δTilde₂, d]; norm_num
    rw [hval1, hval2, Real.Gamma_one, hgam_52]
    have hsq : (4 / 3 : ℝ) ^ 2 < Real.pi := by linarith [Real.pi_gt_three]
    have hsqrt : 4 / 3 < Real.sqrt Real.pi := (Real.lt_sqrt_of_sq_lt hsq).trans_eq rfl
    linarith
  have hU_pos : 0 < (Complex.tricomiU ((2 * ξTilde₂ + 1 : ℝ) : ℂ)
      ((4 * δTilde₂ - (d : ℝ) / 2 : ℝ) : ℂ) ((M * ‖r‖ ^ 2 / (4 * t) : ℝ) : ℂ)).re :=
    Real.tricomiU_pos (by dsimp only [ξTilde₂]; norm_num) _ (by rw [harg_eq]; norm_num)
  have hc_pos : 0 < singleTimeCInf d T Φ_inf M := by
    dsimp only [d, T, Φ_inf, M]
    simp only [singleTimeCInf_apply]
    positivity
  have hfac_pos : 0 < singleTimeCInf d T Φ_inf M *
      t ^ (-singleTimeExponentB d ξ ξTilde₂ δTilde₂) * Real.exp (-(M * ‖r‖ ^ 2 / (4 * t))) *
      (Complex.tricomiU ((2 * ξTilde₂ + 1 : ℝ) : ℂ) ((4 * δTilde₂ - (d : ℝ) / 2 : ℝ) : ℂ)
        ((M * ‖r‖ ^ 2 / (4 * t) : ℝ) : ℂ)).re := by
    have ht_pos : 0 < t ^ (-singleTimeExponentB d ξ ξTilde₂ δTilde₂) :=
      Real.rpow_pos_of_pos (by dsimp only [t]; norm_num) _
    positivity
  refine ⟨ne_of_gt hgam_gt, ?_⟩
  rw [singleTimeCorrLiteral310_apply,
    singleTimeCorr_eq_tricomiU T Φ_inf M ξ ξTilde₂ δTilde₂ t r (by norm_num) (by norm_num)
      hr_ne (by dsimp only [ξTilde₂]; norm_num)]
  have hlhs : singleTimeCInf d T Φ_inf M * Real.Gamma (4 * δTilde₂ - (d : ℝ) / 2) *
      t ^ (-singleTimeExponentB d ξ ξTilde₂ δTilde₂) * Real.exp (-(M * ‖r‖ ^ 2 / (4 * t))) *
      (Complex.tricomiU ((2 * ξTilde₂ + 1 : ℝ) : ℂ) ((4 * δTilde₂ - (d : ℝ) / 2 : ℝ) : ℂ)
        ((M * ‖r‖ ^ 2 / (4 * t) : ℝ) : ℂ)).re =
      Real.Gamma (4 * δTilde₂ - (d : ℝ) / 2) * (singleTimeCInf d T Φ_inf M *
        t ^ (-singleTimeExponentB d ξ ξTilde₂ δTilde₂) * Real.exp (-(M * ‖r‖ ^ 2 / (4 * t))) *
        (Complex.tricomiU ((2 * ξTilde₂ + 1 : ℝ) : ℂ) ((4 * δTilde₂ - (d : ℝ) / 2 : ℝ) : ℂ)
          ((M * ‖r‖ ^ 2 / (4 * t) : ℝ) : ℂ)).re) := by ring
  have hrhs : singleTimeCInf d T Φ_inf M * Real.Gamma (2 * ξTilde₂ + 1) *
      t ^ (-singleTimeExponentB d ξ ξTilde₂ δTilde₂) * Real.exp (-(M * ‖r‖ ^ 2 / (4 * t))) *
      (Complex.tricomiU ((2 * ξTilde₂ + 1 : ℝ) : ℂ) ((4 * δTilde₂ - (d : ℝ) / 2 : ℝ) : ℂ)
        ((M * ‖r‖ ^ 2 / (4 * t) : ℝ) : ℂ)).re =
      Real.Gamma (2 * ξTilde₂ + 1) * (singleTimeCInf d T Φ_inf M *
        t ^ (-singleTimeExponentB d ξ ξTilde₂ δTilde₂) * Real.exp (-(M * ‖r‖ ^ 2 / (4 * t))) *
        (Complex.tricomiU ((2 * ξTilde₂ + 1 : ℝ) : ℂ) ((4 * δTilde₂ - (d : ℝ) / 2 : ℝ) : ℂ)
          ((M * ‖r‖ ^ 2 / (4 * t) : ℝ) : ℂ)).re) := by ring
  rw [hlhs, hrhs]
  exact ne_of_gt (mul_lt_mul_of_pos_right hgam_gt hfac_pos)

end Papers.arxiv_2505_22301

end
