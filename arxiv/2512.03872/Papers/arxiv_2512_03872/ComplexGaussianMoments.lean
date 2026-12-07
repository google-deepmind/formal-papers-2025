module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Movable
   Signals with Dual-Polarized Fixed Intelligent Surfaces: Beyond Diagonal Reflection Matrices",
   arXiv:2512.03872 (v1), https://arxiv.org/abs/2512.03872. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.GaussianChannel

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Circularly Symmetric Complex Gaussian Moments

This module derives the first radial moment `𝔼[‖Z‖] = √(π * v / 4)` and expanded quadratic
expectation `𝔼[(a + b * ‖Z‖)^2]` of a zero-mean scalar proper complex Gaussian distribution
`InformationTheory.complexGaussian1D 0 v` on `ℂ` (`v ≥ 0`), directly reusing
`PaperLib.InformationTheory.GaussianChannel`,
`TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus`, and
`TauCeti.Probability.Distributions.Chi.Moments` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_03872.integrable_norm_complexGaussian1D`: integrability of `z ↦ ‖z‖`
  under `InformationTheory.complexGaussian1D m v`.
- `Papers.arxiv_2512_03872.integral_norm_complexGaussian1D`: first radial moment
  `∫ z : ℂ, ‖z‖ ∂InformationTheory.complexGaussian1D 0 v = √(π * v / 4)` (`0 ≤ v`).
- `Papers.arxiv_2512_03872.integral_linear_norm_sq_complexGaussian1D`: quadratic expectation
  `∫ z : ℂ, (a + b * ‖z‖) ^ 2 ∂InformationTheory.complexGaussian1D 0 v` (`0 ≤ v`).

## Source correspondence

- `main.tex` (`arXiv:2512.03872v2`), Sections III and IV, equations
  `\eqref{eq:E-same-DRIS}`, `\eqref{eq:E-oppo-DRIS}`, and `\eqref{eq:E-oppo-BDRIS}`:
  moments $\mathbb{E}[|Z|] = \sqrt{\pi v / 4}$ and $\mathbb{E}[|Z|^2] = v$ for
  $Z \sim \mathcal{CN}(0, v)$ (applied in the source with $v = N / 2$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03872

open InformationTheory MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ComplexOrder

/-- The modulus `z ↦ ‖z‖` is integrable with respect to `complexGaussian1D m v`. -/
theorem integrable_norm_complexGaussian1D (m : ℂ) (v : ℝ) :
    Integrable (fun z : ℂ ↦ ‖z‖) (complexGaussian1D m v) :=
  ((memLp_id_complexGaussian1D m v 1 (by simp)).norm).integrable (by simp)

/-- The first radial moment of a zero-mean scalar proper complex Gaussian distribution
`complexGaussian1D 0 v` (`0 ≤ v`) equals `√(π * v / 4)`. -/
theorem integral_norm_complexGaussian1D {v : ℝ} (hv : 0 ≤ v) :
    ∫ z : ℂ, ‖z‖ ∂complexGaussian1D 0 v = Real.sqrt (Real.pi * v / 4) := by
  rcases hv.eq_or_lt with rfl | hvpos
  · simp [complexGaussian1D_zero_var]
  have hdiag : (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) =
      Matrix.diagonal (fun _ : Unit ↦ (v : ℂ)) := by
    ext i j
    simp
  have hC : (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosSemidef := by
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun _ ↦ Complex.nonneg_iff.mpr ⟨hv, rfl⟩
  have hm : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  rw [complexGaussian1D_def, integral_map hm.aemeasurable (by fun_prop)]
  have hmap := map_norm_sub_eval_properComplexGaussianMeasure
    (fun _ : Unit ↦ (0 : ℂ)) hC () (by simp [hvpos])
  have hnorm_eq : (fun z : Unit → ℂ ↦ ‖z () - (fun _ : Unit ↦ (0 : ℂ)) ()‖) =
      (fun z : Unit → ℂ ↦ ‖z ()‖) := by
    funext z
    simp
  rw [hnorm_eq] at hmap
  have hmeas_norm : Measurable (fun z : Unit → ℂ ↦ ‖z ()‖) := by fun_prop
  have hid : ∫ x : ℝ, x ∂((properComplexGaussianMeasure (fun _ : Unit ↦ (0 : ℂ))
      (Matrix.of fun _ _ : Unit ↦ (v : ℂ))).map (fun z ↦ ‖z ()‖)) =
      ∫ z : Unit → ℂ, ‖z ()‖ ∂properComplexGaussianMeasure (fun _ : Unit ↦ (0 : ℂ))
        (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) :=
    integral_map hmeas_norm.aemeasurable aestronglyMeasurable_id
  rw [← hid, hmap]
  simp only [Matrix.of_apply, Complex.ofReal_re]
  rw [integral_id_chiMeasure (by norm_num) (Real.sqrt_pos.mpr (half_pos hvpos))]
  have h32 : ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 := by ring
  rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have h22 : (2 : ℝ) / 2 = 1 := by ring
  rw [h22, Real.Gamma_one, div_one]
  have hsq : Real.sqrt (v / 2) * Real.sqrt 2 = Real.sqrt v := by
    rw [← Real.sqrt_mul (half_pos hvpos).le]
    congr 1
    ring
  have hsqrt4 : Real.sqrt (Real.pi * v / 4) = Real.sqrt Real.pi * Real.sqrt v / 2 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_nonneg,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]
  calc
    Real.sqrt (v / 2) * Real.sqrt 2 * (1 / 2 * Real.sqrt Real.pi)
      = Real.sqrt v * (1 / 2 * Real.sqrt Real.pi) := by rw [hsq]
    _ = Real.sqrt Real.pi * Real.sqrt v / 2 := by ring

/-- The expected squared shifted modulus `∫ z : ℂ, (a + b * ‖z‖) ^ 2` under
`complexGaussian1D 0 v` (`0 ≤ v`) expands in terms of the first and second radial moments. -/
theorem integral_linear_norm_sq_complexGaussian1D (a b : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ∫ z : ℂ, (a + b * ‖z‖) ^ 2 ∂complexGaussian1D 0 v =
      a ^ 2 + 2 * a * b * Real.sqrt (Real.pi * v / 4) + b ^ 2 * v := by
  have hexp : ∀ z : ℂ, (a + b * ‖z‖) ^ 2 =
      a ^ 2 + (2 * a * b) * ‖z‖ + b ^ 2 * ‖z‖ ^ 2 := fun z ↦ by ring
  simp_rw [hexp]
  have h0 : Integrable (fun _ : ℂ ↦ a ^ 2) (complexGaussian1D 0 v) := integrable_const _
  have h1 : Integrable (fun z : ℂ ↦ (2 * a * b) * ‖z‖) (complexGaussian1D 0 v) :=
    (integrable_norm_complexGaussian1D 0 v).const_mul _
  have h2 : Integrable (fun z : ℂ ↦ b ^ 2 * ‖z‖ ^ 2) (complexGaussian1D 0 v) :=
    (integrable_norm_sq_complexGaussian1D 0 v).const_mul _
  have hint12 :
      ∫ z : ℂ, (a ^ 2 + (2 * a * b) * ‖z‖ + b ^ 2 * ‖z‖ ^ 2) ∂complexGaussian1D 0 v =
        (∫ z : ℂ, (a ^ 2 + (2 * a * b) * ‖z‖) ∂complexGaussian1D 0 v) +
        ∫ z : ℂ, b ^ 2 * ‖z‖ ^ 2 ∂complexGaussian1D 0 v :=
    integral_add (h0.add h1) h2
  have hint01 :
      ∫ z : ℂ, (a ^ 2 + (2 * a * b) * ‖z‖) ∂complexGaussian1D 0 v =
        (∫ _ : ℂ, a ^ 2 ∂complexGaussian1D 0 v) +
        ∫ z : ℂ, (2 * a * b) * ‖z‖ ∂complexGaussian1D 0 v :=
    integral_add h0 h1
  rw [hint12, hint01, integral_const, integral_const_mul, integral_const_mul,
    integral_norm_complexGaussian1D hv, integral_norm_sq_complexGaussian1D hv]
  simp [smul_eq_mul]

end Papers.arxiv_2512_03872

end
