module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Rendon Restrepo, O. Gressel, "An
   efficient spectral Poisson solver for the nirvana-III code: the shearing-box case with
   vertical vacuum boundary conditions", arXiv:2510.10070 (v2),
   https://arxiv.org/abs/2510.10070v2, DOI: https://doi.org/10.1051/0004-6361/202557659. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10070.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Algebra.Order.Field

/-!
# Vertical Fourier Transform of the Truncated Green's Function (`arXiv:2510.10070v2`)

Formalization of Section 2.3 and Appendix A of S. Rendon Restrepo and O. Gressel, *"An efficient
spectral Poisson solver for the nirvana-III code: the shearing-box case with vertical vacuum
boundary conditions"* (`arXiv:2510.10070v2`, `A&A` 706, A65, 2026), establishing the closed-form
Fourier-space Green's function `𝒢̂^L(k, k_z)`, its regularization at `(k, k_z) = (0, 0)`, the
screening discontinuity as `k → 0⁺`, the vertical Fourier convolution identity, and the exact
inverse Fourier transform potential recovery (Eq. (15)).

## Main declarations

* `truncatedGreen1D_even`, `fourierGreen1D_eq_two_mul_intervalIntegral`: even parity and
  reduction of the infinite complex Fourier integral to a half-interval cosine integral
  (`aa57659-25.tex`, Sect. 2.3, Eqs. (12)–(13), Appendix A Eq. (A.1)).
* `fourierGreen1D_zero_zero`, `fourierGreen1D_zero_ne_zero`, `fourierGreen1D_ne_zero`,
  `fourierGreen1D_eq_formula`: exact evaluation of `𝒢̂^L(k, k_z)` across the three wave-number
  regimes `(0, 0)`, `(0, k_z ≠ 0)`, and `(k ≠ 0, k_z)` (`aa57659-25.tex`, Sect. 2.3, Eq. (14),
  Appendix A Eqs. (A.2)–(A.4)).
* `tendsto_fourierGreenFormula_zero`, `fourierGreenFormula_zero_continuous`: continuity of
  `k_z ↦ 𝒢̂^L(0, k_z)` across the removable singularity at `k_z = 0` (`aa57659-25.tex`,
  Sect. 2.3, Eq. (14), Appendix A Eqs. (A.2)–(A.3)).
* `tendsto_abs_fourierGreenFormula_atTop_of_sin_ne_zero`: divergence `|𝒢̂^L(k, k_z)| → ∞` as
  `k → 0⁺` whenever `sin(k_z L) ≠ 0`, capturing the monopole-to-screened discontinuity
  (`aa57659-25.tex`, Sect. 2.3).
* `fourierTransform_truncatedGreen_conv`, `fourierTransform_truncatedGreenConvolution1D`:
  vertical Fourier convolution theorem (`aa57659-25.tex`, Sect. 2.3, Eqs. (12), (15)).
* `fourierInv_truncatedGreenConvolution1D`, `fourierInv_VGF_eq_greenConvolution1D`,
  `integrable_fourierGreenFormula_mul_fourierTransform_of_contDiff`,
  `exists_vgf_fourierInversion_nondegenerate`: exact inverse Fourier transform recovery of the
  vertical gravitational potential `4 π G · ℱ⁻¹(𝒢̂^L · ρ̂)`, automatic `L¹` frequency-space
  integrability for `C¹` vertical density profiles, and a non-degenerate `C¹` compactly supported
  witness (`aa57659-25.tex`, Sect. 2.3, Eqs. (12)–(15)).

## Source correspondence

Compiled source `aa57659-25.tex` (`arXiv:2510.10070v2`), Section 2.3
and Appendix A.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10070

open MeasureTheory Set Filter Real

/-! ### Parity, Compact Support, and Cosine Reduction -/

/-- Even symmetry of the rectangular window `rect(-u) = rect(u)`. -/
private theorem rectWindow_neg (u : ℝ) : rectWindow (-u) = rectWindow u := by
  simp [rectWindow_def]

/-- Inside `[-1/2, 1/2]`, the rectangular window evaluates to `1`. -/
private theorem rectWindow_of_abs_le {u : ℝ} (hu : |u| ≤ 1 / 2) : rectWindow u = 1 := by
  simp only [rectWindow_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hu h

/-- Outside `[-1/2, 1/2]`, the rectangular window evaluates to `0`. -/
private theorem rectWindow_of_half_lt_abs {u : ℝ} (hu : 1 / 2 < |u|) : rectWindow u = 0 := by
  simp only [rectWindow_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu)

/-- Even symmetry of the screened 1D Helmholtz Green's function `𝒢_k(-z) = 𝒢_k(z)`. -/
private theorem helmholtzGreen1D_even (k z : ℝ) :
    helmholtzGreen1D k (-z) = helmholtzGreen1D k z := by
  simp [helmholtzGreen1D_def]

/-- Continuity of `z ↦ 𝒢_k(z)` for every horizontal wave-number `k`. -/
private theorem continuous_helmholtzGreen1D (k : ℝ) :
    Continuous (fun z : ℝ ↦ helmholtzGreen1D k z) := by
  by_cases hk : k = 0
  · subst hk
    simp only [helmholtzGreen1D_zero]
    fun_prop
  · have hfn : (fun z : ℝ ↦ helmholtzGreen1D k z) =
        fun z : ℝ ↦ -(1 / (2 * k)) * Real.exp (-k * |z|) :=
      funext (helmholtzGreen1D_of_ne_zero hk)
    rw [hfn]
    fun_prop

/-- Even symmetry of the truncated 1D Green's function `𝒢^L(-z) = 𝒢^L(z)`
(`aa57659-25.tex`, Appendix A). -/
theorem truncatedGreen1D_even (L k z : ℝ) :
    truncatedGreen1D L k (-z) = truncatedGreen1D L k z := by
  rw [truncatedGreen1D_def, truncatedGreen1D_def, neg_div, rectWindow_neg, helmholtzGreen1D_even]

/-- Vanishing of the truncated 1D Green's function `𝒢^L(z) = 0` for `|z| > L` when `L > 0`
(`aa57659-25.tex`, Sect. 2.3, Eq. (12), Appendix A). -/
private theorem truncatedGreen1D_eq_zero_of_lt_abs
    {L : ℝ} (hL : 0 < L) (k : ℝ) {z : ℝ} (hz : L < |z|) :
    truncatedGreen1D L k z = 0 := by
  rw [truncatedGreen1D_def]
  have h2L : 0 < 2 * L := by positivity
  have habs : 1 / 2 < |z / (2 * L)| := by
    rw [abs_div, abs_of_pos h2L, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) h2L]
    linarith
  rw [rectWindow_of_half_lt_abs habs, zero_mul]

/-- Inside `[-L, L]`, the truncated 1D Green's function agrees with `𝒢_k(z)`. -/
private theorem truncatedGreen1D_eq_of_abs_le {L : ℝ} (hL : 0 < L) (k : ℝ) {z : ℝ}
    (hz : |z| ≤ L) : truncatedGreen1D L k z = helmholtzGreen1D k z := by
  rw [truncatedGreen1D_def]
  have h2L : 0 < 2 * L := by positivity
  have habs : |z / (2 * L)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h2L, div_le_iff₀ h2L]
    linarith
  rw [rectWindow_of_abs_le habs, one_mul]

/-- Complex exponential expansion `(g : ℂ) * exp(i k_z z)` into real and imaginary parts. -/
private lemma complex_mul_exp_I_mul_mul (g kz z : ℝ) :
    (g : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ)) =
      ((g * Real.cos (kz * z) : ℝ) : ℂ) +
        ((g * Real.sin (kz * z) : ℝ) : ℂ) * Complex.I := by
  have harg : Complex.I * (kz : ℂ) * (z : ℂ) = ((kz * z : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

/-- Reduction of the vertical Fourier integral `𝒢̂^L(k, k_z)` over `(-∞, ∞)` to twice the
half-interval cosine integral over `[0, L]` (`aa57659-25.tex`, Sect. 2.3, Eq. (13),
Appendix A Eq. (A.1)). -/
theorem fourierGreen1D_eq_two_mul_intervalIntegral {L : ℝ} (hL : 0 < L) (k kz : ℝ) :
    fourierGreen1D L k kz =
      ((2 * ∫ z in (0 : ℝ)..L, helmholtzGreen1D k z * Real.cos (kz * z) : ℝ) : ℂ) := by
  rw [fourierGreen1D_def]
  have hcompl : ∀ z : ℝ, z ∉ Set.Icc (-L) L →
      (truncatedGreen1D L k z : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ)) = 0 := by
    intro z hz
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
    have habs : L < |z| := by
      rcases hz with hlt | hgt
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        exact hgt
    rw [truncatedGreen1D_eq_zero_of_lt_abs hL k habs, Complex.ofReal_zero, zero_mul]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  have hcongr :
      (∫ z in (-L)..L,
        (truncatedGreen1D L k z : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))) =
      ∫ z in (-L)..L,
        (helmholtzGreen1D k z : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ)) := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le (by linarith : -L ≤ L), Set.mem_Icc] at hz
    have habs : |z| ≤ L := abs_le.mpr hz
    rw [truncatedGreen1D_eq_of_abs_le hL k habs]
  rw [hcongr]
  have hcont_cos : Continuous (fun z : ℝ ↦ helmholtzGreen1D k z * Real.cos (kz * z)) :=
    (continuous_helmholtzGreen1D k).mul (by fun_prop)
  have hcont_sin : Continuous (fun z : ℝ ↦ helmholtzGreen1D k z * Real.sin (kz * z)) :=
    (continuous_helmholtzGreen1D k).mul (by fun_prop)
  have hint_cos :
      IntervalIntegrable (fun z : ℝ ↦ ((helmholtzGreen1D k z * Real.cos (kz * z) : ℝ) : ℂ))
        volume (-L) L :=
    (Complex.continuous_ofReal.comp hcont_cos).intervalIntegrable _ _
  have hint_sin :
      IntervalIntegrable
        (fun z : ℝ ↦ ((helmholtzGreen1D k z * Real.sin (kz * z) : ℝ) : ℂ) * Complex.I)
        volume (-L) L :=
    ((Complex.continuous_ofReal.comp hcont_sin).mul continuous_const).intervalIntegrable _ _
  have hsplit_exp :
      (∫ z in (-L)..L,
        (helmholtzGreen1D k z : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))) =
      ((∫ z in (-L)..L, helmholtzGreen1D k z * Real.cos (kz * z) : ℝ) : ℂ) +
        ((∫ z in (-L)..L, helmholtzGreen1D k z * Real.sin (kz * z) : ℝ) : ℂ) * Complex.I := by
    simp_rw [complex_mul_exp_I_mul_mul]
    rw [intervalIntegral.integral_add hint_cos hint_sin,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  rw [hsplit_exp]
  have hcos_even :
      (∫ z in (-L)..L, helmholtzGreen1D k z * Real.cos (kz * z)) =
        2 * ∫ z in (0 : ℝ)..L, helmholtzGreen1D k z * Real.cos (kz * z) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_cos.intervalIntegrable (-L) 0) (hcont_cos.intervalIntegrable 0 L)]
    have hneg :
        (∫ z in (-L)..(0 : ℝ), helmholtzGreen1D k z * Real.cos (kz * z)) =
          ∫ z in (0 : ℝ)..L, helmholtzGreen1D k z * Real.cos (kz * z) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun z : ℝ ↦ helmholtzGreen1D k z * Real.cos (kz * z)) (a := -L) (b := 0)
      simp only [neg_zero, neg_neg, helmholtzGreen1D_even, mul_neg, Real.cos_neg] at hcomp
      exact hcomp
    linarith
  have hsin_odd :
      (∫ z in (-L)..L, helmholtzGreen1D k z * Real.sin (kz * z)) = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_sin.intervalIntegrable (-L) 0) (hcont_sin.intervalIntegrable 0 L)]
    have hneg :
        (∫ z in (-L)..(0 : ℝ), helmholtzGreen1D k z * Real.sin (kz * z)) =
          -(∫ z in (0 : ℝ)..L, helmholtzGreen1D k z * Real.sin (kz * z)) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun z : ℝ ↦ helmholtzGreen1D k z * Real.sin (kz * z)) (a := -L) (b := 0)
      simp only [neg_zero, neg_neg, helmholtzGreen1D_even, mul_neg, Real.sin_neg, mul_neg] at hcomp
      rw [intervalIntegral.integral_neg] at hcomp
      linarith
    linarith
  rw [hcos_even, hsin_odd, Complex.ofReal_zero, zero_mul, add_zero]

/-! ### Exact Evaluation in All Three Wave-Number Regimes (Eq. (14), Appendix A Eqs. (A.2)–(A.4)) -/

/-- Exact evaluation of `𝒢̂^L(0, 0) = L² / 2` (`aa57659-25.tex`, Sect. 2.3, Eq. (14),
Appendix A Eq. (A.3)). -/
theorem fourierGreen1D_zero_zero {L : ℝ} (hL : 0 < L) :
    fourierGreen1D L 0 0 = ((L ^ 2 / 2 : ℝ) : ℂ) := by
  rw [fourierGreen1D_eq_two_mul_intervalIntegral hL 0 0]
  congr 1
  have hcongr :
      (∫ z in (0 : ℝ)..L, helmholtzGreen1D 0 z * Real.cos (0 * z)) =
        ∫ z in (0 : ℝ)..L, z / 2 := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le hL.le, Set.mem_Icc] at hz
    rw [helmholtzGreen1D_zero, abs_of_nonneg hz.1, zero_mul, Real.cos_zero]
    ring
  rw [hcongr]
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) L, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (z / 2) z := by
    intro z _
    convert ((hasDerivAt_pow 2 z).div_const 4) using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t / 2) volume 0 L :=
    (by fun_prop : Continuous fun t : ℝ ↦ t / 2).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Exact evaluation of `𝒢̂^L(0, k_z)` for `k_z ≠ 0` (`aa57659-25.tex`, Sect. 2.3, Eq. (14),
Appendix A Eq. (A.2)). -/
theorem fourierGreen1D_zero_ne_zero {L : ℝ} (hL : 0 < L) {kz : ℝ} (hkz : kz ≠ 0) :
    fourierGreen1D L 0 kz =
      (((kz * L * Real.sin (kz * L) + Real.cos (kz * L) - 1) / kz ^ 2 : ℝ) : ℂ) := by
  rw [fourierGreen1D_eq_two_mul_intervalIntegral hL 0 kz]
  congr 1
  have hcongr :
      (∫ z in (0 : ℝ)..L, helmholtzGreen1D 0 z * Real.cos (kz * z)) =
        ∫ z in (0 : ℝ)..L, (1 / 2 : ℝ) * (z * Real.cos (kz * z)) := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le hL.le, Set.mem_Icc] at hz
    rw [helmholtzGreen1D_zero, abs_of_nonneg hz.1]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun z ↦ z * Real.sin (kz * z) / kz + Real.cos (kz * z) / kz ^ 2
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) L, HasDerivAt F (z * Real.cos (kz * z)) z := by
    intro z _
    have h1 : HasDerivAt (fun t : ℝ ↦ kz * t) kz z := by
      simpa using (hasDerivAt_id z).const_mul kz
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (kz * t)) (Real.cos (kz * z) * kz) z :=
      (Real.hasDerivAt_sin (kz * z)).comp z h1
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (kz * t)) (-Real.sin (kz * z) * kz) z :=
      (Real.hasDerivAt_cos (kz * z)).comp z h1
    have hterm1 :
        HasDerivAt (fun t : ℝ ↦ t * Real.sin (kz * t) / kz)
          ((1 * Real.sin (kz * z) + z * (Real.cos (kz * z) * kz)) / kz) z :=
      ((hasDerivAt_id z).mul hsin).div_const kz
    have hterm2 :
        HasDerivAt (fun t : ℝ ↦ Real.cos (kz * t) / kz ^ 2)
          ((-Real.sin (kz * z) * kz) / kz ^ 2) z :=
      hcos.div_const (kz ^ 2)
    convert hterm1.add hterm2 using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * Real.cos (kz * t)) volume 0 L :=
    (by fun_prop : Continuous fun t : ℝ ↦ t * Real.cos (kz * t)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [mul_zero, Real.sin_zero, Real.cos_zero]
  field_simp
  ring

/-- Exact evaluation of `𝒢̂^L(k, k_z)` for `k ≠ 0` and arbitrary `k_z`
(`aa57659-25.tex`, Sect. 2.3, Eq. (14), Appendix A Eq. (A.4)). -/
theorem fourierGreen1D_ne_zero {L : ℝ} (hL : 0 < L) {k : ℝ} (hk : k ≠ 0) (kz : ℝ) :
    fourierGreen1D L k kz =
      ((-((Real.exp (-k * L) * ((kz / k) * Real.sin (kz * L) - Real.cos (kz * L)) + 1) /
        (k ^ 2 + kz ^ 2)) : ℝ) : ℂ) := by
  rw [fourierGreen1D_eq_two_mul_intervalIntegral hL k kz]
  congr 1
  have hcongr :
      (∫ z in (0 : ℝ)..L, helmholtzGreen1D k z * Real.cos (kz * z)) =
        ∫ z in (0 : ℝ)..L, -(1 / (2 * k)) * (Real.exp (-k * z) * Real.cos (kz * z)) := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le hL.le, Set.mem_Icc] at hz
    rw [helmholtzGreen1D_of_ne_zero hk, abs_of_nonneg hz.1]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hdenom : k ^ 2 + kz ^ 2 ≠ 0 := by positivity
  let G : ℝ → ℝ := fun z ↦
    Real.exp (-k * z) * (kz * Real.sin (kz * z) - k * Real.cos (kz * z)) / (k ^ 2 + kz ^ 2)
  have hderiv :
      ∀ z ∈ Set.uIcc (0 : ℝ) L, HasDerivAt G (Real.exp (-k * z) * Real.cos (kz * z)) z := by
    intro z _
    have hk_lin : HasDerivAt (fun t : ℝ ↦ -k * t) (-k) z := by
      simpa using (hasDerivAt_id z).const_mul (-k)
    have hkz_lin : HasDerivAt (fun t : ℝ ↦ kz * t) kz z := by
      simpa using (hasDerivAt_id z).const_mul kz
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-k * t)) (Real.exp (-k * z) * (-k)) z :=
      (Real.hasDerivAt_exp (-k * z)).comp z hk_lin
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (kz * t)) (Real.cos (kz * z) * kz) z :=
      (Real.hasDerivAt_sin (kz * z)).comp z hkz_lin
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (kz * t)) (-Real.sin (kz * z) * kz) z :=
      (Real.hasDerivAt_cos (kz * z)).comp z hkz_lin
    have hcomb :
        HasDerivAt (fun t : ℝ ↦ kz * Real.sin (kz * t) - k * Real.cos (kz * t))
          (kz * (Real.cos (kz * z) * kz) - k * (-Real.sin (kz * z) * kz)) z :=
      (hsin.const_mul kz).sub (hcos.const_mul k)
    convert ((hexp.mul hcomb).div_const (k ^ 2 + kz ^ 2)) using 1
    field_simp
    ring
  have hint :
      IntervalIntegrable (fun t : ℝ ↦ Real.exp (-k * t) * Real.cos (kz * t)) volume 0 L :=
    (by fun_prop :
      Continuous fun t : ℝ ↦ Real.exp (-k * t) * Real.cos (kz * t)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [G]
  rw [mul_zero, mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]
  field_simp
  ring

/-- Unified closed-form evaluation `𝒢̂^L(k, k_z) = fourierGreenFormula L k k_z` for all `L > 0`
and `(k, k_z) ∈ ℝ²` (`aa57659-25.tex`, Sect. 2.3, Eq. (14), Appendix A Eqs. (A.2)–(A.4)). -/
theorem fourierGreen1D_eq_formula {L : ℝ} (hL : 0 < L) (k kz : ℝ) :
    fourierGreen1D L k kz = (fourierGreenFormula L k kz : ℂ) := by
  rw [fourierGreenFormula_def]
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte]
    by_cases hkz : kz = 0
    · subst hkz
      simp only [↓reduceIte]
      exact fourierGreen1D_zero_zero hL
    · simp only [hkz, ↓reduceIte]
      exact fourierGreen1D_zero_ne_zero hL hkz
  · simp only [hk, ↓reduceIte]
    exact fourierGreen1D_ne_zero hL hk kz

/-! ### Singularity Removal at `(0, 0)` and Screening Discontinuity as `k → 0⁺` -/

/-- Fourth-order Taylor sandwich `x² / 2 - x⁴ / 8 ≤ x sin x + cos x - 1 ≤ x² / 2` for all
`x ≥ 0`. -/
private theorem trig_reg_bounds_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / 2 - x ^ 4 / 8 ≤ x * Real.sin x + Real.cos x - 1 ∧
      x * Real.sin x + Real.cos x - 1 ≤ x ^ 2 / 2 := by
  constructor
  · let hLo : ℝ → ℝ := fun t ↦ t * Real.sin t + Real.cos t - 1 - t ^ 2 / 2 + t ^ 4 / 8
    have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
        HasDerivAt hLo (t * (Real.cos t - (1 - t ^ 2 / 2))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.sin s + Real.cos s - 1)
          (1 * Real.sin t + t * Real.cos t + (-Real.sin t)) t :=
        (((hasDerivAt_id t).mul (Real.hasDerivAt_sin t)).add (Real.hasDerivAt_cos t)).sub_const 1
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1
        ring
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 8) (t ^ 3 / 2) t := by
        convert ((hasDerivAt_pow 4 t).div_const 8) using 1
        ring
      convert (h1.sub h2).add h3 using 1
      ring
    have hmono : MonotoneOn hLo (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop)
        (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) fun t ht ↦ ?_
      rw [interior_Ici, Set.mem_Ioi] at ht
      have hcos : 0 ≤ Real.cos t - (1 - t ^ 2 / 2) :=
        sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos
      exact mul_nonneg ht.le hcos
    have h0 : hLo 0 ≤ hLo x := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
    dsimp only [hLo] at h0
    simp only [zero_mul, Real.sin_zero, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, add_zero] at h0
    linarith
  · let hUp : ℝ → ℝ := fun t ↦ t * Real.sin t + Real.cos t - 1 - t ^ 2 / 2
    have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
        HasDerivAt hUp (t * (Real.cos t - 1)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.sin s + Real.cos s - 1)
          (1 * Real.sin t + t * Real.cos t + (-Real.sin t)) t :=
        (((hasDerivAt_id t).mul (Real.hasDerivAt_sin t)).add (Real.hasDerivAt_cos t)).sub_const 1
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1
        ring
      convert h1.sub h2 using 1
      ring
    have hantitone : AntitoneOn hUp (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (by fun_prop)
        (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) fun t ht ↦ ?_
      rw [interior_Ici, Set.mem_Ioi] at ht
      have hcos : Real.cos t - 1 ≤ 0 := sub_nonpos.mpr (Real.cos_le_one t)
      exact mul_nonpos_of_nonneg_of_nonpos ht.le hcos
    have h0 : hUp x ≤ hUp 0 := hantitone (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
    dsimp only [hUp] at h0
    simp only [zero_mul, Real.sin_zero, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div] at h0
    linarith

/-- Symmetric fourth-order Taylor sandwich `x² / 2 - x⁴ / 8 ≤ x sin x + cos x - 1 ≤ x² / 2`
for all `x ∈ ℝ`. -/
private theorem trig_reg_bounds (x : ℝ) :
    x ^ 2 / 2 - x ^ 4 / 8 ≤ x * Real.sin x + Real.cos x - 1 ∧
      x * Real.sin x + Real.cos x - 1 ≤ x ^ 2 / 2 := by
  rcases le_total 0 x with hx | hx
  · exact trig_reg_bounds_nonneg hx
  · have hneg := trig_reg_bounds_nonneg (neg_nonneg.mpr hx)
    have hsym : (-x) * Real.sin (-x) + Real.cos (-x) - 1 = x * Real.sin x + Real.cos x - 1 := by
      rw [Real.sin_neg, Real.cos_neg]
      ring
    have hpow2 : (-x) ^ 2 = x ^ 2 := by ring
    have hpow4 : (-x) ^ 4 = x ^ 4 := by ring
    rw [hsym, hpow2, hpow4] at hneg
    exact hneg

/-- Global quadratic squeeze `L² / 2 - k_z² L⁴ / 8 ≤ 𝒢̂^L(0, k_z) ≤ L² / 2` for all `L, k_z`. -/
private theorem fourierGreenFormula_zero_bounds (L kz : ℝ) :
    L ^ 2 / 2 - kz ^ 2 * L ^ 4 / 8 ≤ fourierGreenFormula L 0 kz ∧
      fourierGreenFormula L 0 kz ≤ L ^ 2 / 2 := by
  rw [fourierGreenFormula_def]
  simp only [↓reduceIte]
  by_cases hkz : kz = 0
  · subst hkz
    simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_div, sub_zero, le_refl, and_self]
  · simp only [hkz, ↓reduceIte]
    have hk2 : 0 < kz ^ 2 := sq_pos_of_ne_zero hkz
    obtain ⟨hlo, hhi⟩ := trig_reg_bounds (kz * L)
    constructor
    · rw [le_div_iff₀ hk2]
      calc
        (L ^ 2 / 2 - kz ^ 2 * L ^ 4 / 8) * kz ^ 2 =
            (kz * L) ^ 2 / 2 - (kz * L) ^ 4 / 8 := by ring
        _ ≤ kz * L * Real.sin (kz * L) + Real.cos (kz * L) - 1 := hlo
    · rw [div_le_iff₀ hk2]
      calc
        kz * L * Real.sin (kz * L) + Real.cos (kz * L) - 1 ≤ (kz * L) ^ 2 / 2 := hhi
        _ = L ^ 2 / 2 * kz ^ 2 := by ring

/-- Resolution of the removable singularity at `(k, k_z) = (0, 0)`:
`lim_{k_z → 0} 𝒢̂^L(0, k_z) = 𝒢̂^L(0, 0) = L² / 2` (`aa57659-25.tex`, Sect. 2.3, Eq. (14),
Appendix A Eqs. (A.2)–(A.3)). -/
theorem tendsto_fourierGreenFormula_zero (L : ℝ) :
    Filter.Tendsto (fun kz ↦ fourierGreenFormula L 0 kz) (nhds 0)
      (nhds (fourierGreenFormula L 0 0)) := by
  have hval : fourierGreenFormula L 0 0 = L ^ 2 / 2 := by
    simp [fourierGreenFormula_def]
  rw [hval]
  have hlo_tendsto :
      Filter.Tendsto (fun kz : ℝ ↦ L ^ 2 / 2 - kz ^ 2 * L ^ 4 / 8) (nhds 0) (nhds (L ^ 2 / 2)) := by
    have hcont : Continuous (fun kz : ℝ ↦ L ^ 2 / 2 - kz ^ 2 * L ^ 4 / 8) := by fun_prop
    simpa using hcont.tendsto 0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_tendsto tendsto_const_nhds
    (fun kz ↦ (fourierGreenFormula_zero_bounds L kz).1)
    (fun kz ↦ (fourierGreenFormula_zero_bounds L kz).2)

/-- Global continuity of `k_z ↦ 𝒢̂^L(0, k_z)` across `ℝ` (`aa57659-25.tex`, Sect. 2.3, Eq. (14),
Appendix A Eqs. (A.2)–(A.3)). -/
theorem fourierGreenFormula_zero_continuous (L : ℝ) :
    Continuous (fun kz ↦ fourierGreenFormula L 0 kz) := by
  rw [continuous_iff_continuousAt]
  intro kz
  by_cases hkz : kz = 0
  · subst hkz
    exact tendsto_fourierGreenFormula_zero L
  · have hev : (fun y ↦ fourierGreenFormula L 0 y) =ᶠ[nhds kz]
        fun y ↦ (y * L * Real.sin (y * L) + Real.cos (y * L) - 1) / y ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hkz] with y hy
      simp [fourierGreenFormula_def, hy]
    refine ContinuousAt.congr ?_ hev.symm
    have hnum : Continuous (fun y : ℝ ↦ y * L * Real.sin (y * L) + Real.cos (y * L) - 1) := by
      fun_prop
    have hden : Continuous (fun y : ℝ ↦ y ^ 2) := by fun_prop
    exact hnum.continuousAt.div hden.continuousAt (pow_ne_zero 2 hkz)

/-- Algebraic decomposition of `𝒢̂^L(k, k_z)` for `k ≠ 0` separating the `O(1/k)` monopole term
from the regular `O(1)` remainder. -/
private theorem fourierGreenFormula_ne_zero_split {L k kz : ℝ} (hk : k ≠ 0) :
    fourierGreenFormula L k kz =
      -(Real.exp (-k * L) * (kz * Real.sin (kz * L)) / (k ^ 2 + kz ^ 2)) * k⁻¹ +
        (Real.exp (-k * L) * Real.cos (kz * L) - 1) / (k ^ 2 + kz ^ 2) := by
  rw [fourierGreenFormula_def]
  simp only [hk, ↓reduceIte]
  have hden : k ^ 2 + kz ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Screening discontinuity as `k → 0⁺`: whenever `k_z ≠ 0` and `sin(k_z L) ≠ 0`, the magnitude
`|𝒢̂^L(k, k_z)|` diverges to `+∞` as `k → 0⁺`, reflecting the uncanceled zero-mode monopole in
the unscreened `k = 0` Green's function (`aa57659-25.tex`, Sect. 2.3). -/
theorem tendsto_abs_fourierGreenFormula_atTop_of_sin_ne_zero {L kz : ℝ}
    (hkz : kz ≠ 0) (hsin : Real.sin (kz * L) ≠ 0) :
    Filter.Tendsto (fun k ↦ |fourierGreenFormula L k kz|)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hnum_ne : kz * Real.sin (kz * L) ≠ 0 := mul_ne_zero hkz hsin
  let A : ℝ → ℝ := fun k ↦ Real.exp (-k * L) * |kz * Real.sin (kz * L)| / (k ^ 2 + kz ^ 2)
  let B : ℝ → ℝ := fun k ↦ |(Real.exp (-k * L) * Real.cos (kz * L) - 1) / (k ^ 2 + kz ^ 2)|
  have hA_tendsto :
      Filter.Tendsto A (nhdsWithin 0 (Set.Ioi 0))
        (nhds (|kz * Real.sin (kz * L)| / kz ^ 2)) := by
    have hcont : Continuous A := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun k ↦ ?_
      positivity
    have h0 : A 0 = |kz * Real.sin (kz * L)| / kz ^ 2 := by
      simp [A]
    rw [← h0]
    exact hcont.continuousWithinAt
  have hA_pos : 0 < |kz * Real.sin (kz * L)| / kz ^ 2 :=
    div_pos (abs_pos.mpr hnum_ne) (sq_pos_of_ne_zero hkz)
  have hprod_tendsto :
      Filter.Tendsto (fun k : ℝ ↦ A k * k⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    hA_tendsto.pos_mul_atTop hA_pos tendsto_inv_nhdsGT_zero
  have hB_tendsto :
      Filter.Tendsto B (nhdsWithin 0 (Set.Ioi 0))
        (nhds |(Real.cos (kz * L) - 1) / kz ^ 2|) := by
    have hcont : Continuous B := by
      refine Continuous.abs (Continuous.div (by fun_prop) (by fun_prop) fun k ↦ ?_)
      positivity
    have h0 : B 0 = |(Real.cos (kz * L) - 1) / kz ^ 2| := by
      simp [B]
    rw [← h0]
    exact hcont.continuousWithinAt
  have hdiff_tendsto :
      Filter.Tendsto (fun k : ℝ ↦ A k * k⁻¹ - B k) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa [sub_eq_add_neg] using Filter.Tendsto.atTop_add hprod_tendsto hB_tendsto.neg
  refine Filter.tendsto_atTop_mono' (nhdsWithin 0 (Set.Ioi 0)) ?_ hdiff_tendsto
  filter_upwards [self_mem_nhdsWithin] with k hk_mem
  rw [Set.mem_Ioi] at hk_mem
  rw [fourierGreenFormula_ne_zero_split hk_mem.ne']
  set u : ℝ := -(Real.exp (-k * L) * (kz * Real.sin (kz * L)) / (k ^ 2 + kz ^ 2)) * k⁻¹
  set v : ℝ := (Real.exp (-k * L) * Real.cos (kz * L) - 1) / (k ^ 2 + kz ^ 2)
  have hu : |u| = A k * k⁻¹ := by
    dsimp only [u, A]
    rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < k ^ 2 + kz ^ 2), abs_of_pos (inv_pos.mpr hk_mem)]
  have hv : |v| = B k := rfl
  rw [← hu, ← hv]
  simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub u (-v)

/-! ### Vertical Fourier Convolution Theorem and Inverse Recovery (Eq. (15)) -/

/-- Measurability of the truncated 1D Green's function `z ↦ 𝒢^L(z)`. -/
private theorem measurable_truncatedGreen1D (L k : ℝ) :
    Measurable (fun z : ℝ ↦ truncatedGreen1D L k z) := by
  have hfn : (fun z : ℝ ↦ truncatedGreen1D L k z) =
      fun z : ℝ ↦ rectWindow (z / (2 * L)) * helmholtzGreen1D k z :=
    funext (truncatedGreen1D_def L k)
  rw [hfn]
  have hrect : Measurable (fun z : ℝ ↦ rectWindow (z / (2 * L))) := by
    have hrect_fn : (fun z : ℝ ↦ rectWindow (z / (2 * L))) =
        fun z : ℝ ↦ if |z / (2 * L)| ≤ 1 / 2 then (1 : ℝ) else 0 := by
      ext z
      rw [rectWindow_def]
    rw [hrect_fn]
    exact Measurable.ite
      (isClosed_le (continuous_abs.comp (continuous_id.div_const (2 * L)))
        continuous_const).measurableSet
      measurable_const measurable_const
  exact hrect.mul (continuous_helmholtzGreen1D k).measurable

/-- Global integrability of the truncated 1D Green's function `z ↦ 𝒢^L(z)` on `ℝ` for `L > 0`. -/
private theorem integrable_truncatedGreen1D {L : ℝ} (hL : 0 < L) (k : ℝ) :
    Integrable (fun z : ℝ ↦ truncatedGreen1D L k z) := by
  have hcont_on : ContinuousOn (fun z : ℝ ↦ truncatedGreen1D L k z) (Set.Icc (-L) L) := by
    refine (continuous_helmholtzGreen1D k).continuousOn.congr fun z hz ↦ ?_
    exact truncatedGreen1D_eq_of_abs_le hL k (abs_le.mpr hz)
  have hint_ind :
      Integrable ((Set.Icc (-L) L).indicator (fun z : ℝ ↦ truncatedGreen1D L k z)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hcont_on.integrableOn_Icc
  have heq :
      (Set.Icc (-L) L).indicator (fun z : ℝ ↦ truncatedGreen1D L k z) =
        fun z : ℝ ↦ truncatedGreen1D L k z := by
    ext z
    by_cases hz : z ∈ Set.Icc (-L) L
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
      have habs : L < |z| := by
        rcases hz with hlt | hgt
        · rw [abs_of_neg (by linarith)]
          linarith
        · rw [abs_of_pos (by linarith)]
          exact hgt
      exact (truncatedGreen1D_eq_zero_of_lt_abs hL k habs).symm
  rwa [heq] at hint_ind

/-- Unit modulus of the complex Fourier kernel `exp(i k_z z)`. -/
private lemma norm_exp_I_mul_mul (kz z : ℝ) :
    ‖Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))‖ = 1 := by
  have harg : Complex.I * (kz : ℂ) * (z : ℂ) = ((kz * z : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Vertical Fourier convolution theorem (`aa57659-25.tex`, Sect. 2.3, Eqs. (12), (15)): the
vertical Fourier transform of the convolution of `𝒢^L(k, ·)` with a continuous vertical density
profile `ρ̃` on `[-L_z/2, L_z/2]` factors as the product `𝒢̂^L(k, k_z) · ρ̂(k_z)`. -/
theorem fourierTransform_truncatedGreen_conv {L : ℝ} (hL : 0 < L) (Lz k kz : ℝ)
    {ρtilde : ℝ → ℝ} (hρ : Continuous ρtilde) :
    (∫ z : ℝ,
      ((∫ z' in (-Lz / 2)..(Lz / 2), truncatedGreen1D L k (z - z') * ρtilde z' : ℝ) : ℂ) *
        Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))) =
      fourierGreen1D L k kz *
        ∫ z' in (-Lz / 2)..(Lz / 2),
          (ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ)) := by
  let g : ℝ → ℝ → ℂ := fun z' z ↦
    ((truncatedGreen1D L k (z - z') * ρtilde z' : ℝ) : ℂ) *
      Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))
  have hlhs :
      (∫ z : ℝ,
        ((∫ z' in (-Lz / 2)..(Lz / 2), truncatedGreen1D L k (z - z') * ρtilde z' : ℝ) : ℂ) *
          Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))) =
        ∫ z : ℝ, ∫ z' in (-Lz / 2)..(Lz / 2), g z' z := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [g]
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
  have hg_meas : Measurable (Function.uncurry g) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ truncatedGreen1D L k (p.2 - p.1) * ρtilde p.1) :=
      ((measurable_truncatedGreen1D L k).comp (measurable_snd.sub measurable_fst)).mul
        (hρ.measurable.comp measurable_fst)
    have h2 : Measurable (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (kz : ℂ) * (p.2 : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_snd))
    exact (Complex.continuous_ofReal.measurable.comp h1).mul h2
  have hg_int_right : ∀ z' : ℝ, Integrable (fun z : ℝ ↦ g z' z) volume := by
    intro z'
    have hbase : Integrable (fun z : ℝ ↦ ((truncatedGreen1D L k (z - z') * ρtilde z' : ℝ) : ℂ))
        volume :=
      (((integrable_truncatedGreen1D hL k).comp_sub_right z').mul_const (ρtilde z')).ofReal
    have hexp_meas :
        AEStronglyMeasurable (fun z : ℝ ↦ Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))) volume :=
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.continuous_ofReal.measurable)).aestronglyMeasurable
    have hmul :
        Integrable
          (fun z : ℝ ↦
            Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ)) *
              ((truncatedGreen1D L k (z - z') * ρtilde z' : ℝ) : ℂ)) volume :=
      Integrable.bdd_mul hbase hexp_meas (Filter.Eventually.of_forall fun z ↦ by
        rw [norm_exp_I_mul_mul])
    simpa only [g, mul_comm] using hmul
  have hg_norm_int :
      Integrable (fun z' : ℝ ↦ ∫ z : ℝ, ‖g z' z‖)
        (volume.restrict (Set.uIoc (-Lz / 2) (Lz / 2))) := by
    have hnorm_eq :
        (fun z' : ℝ ↦ ∫ z : ℝ, ‖g z' z‖) =
          fun z' : ℝ ↦ (∫ z : ℝ, |truncatedGreen1D L k z|) * |ρtilde z'| := by
      ext z'
      have hpt : ∀ z : ℝ, ‖g z' z‖ = |truncatedGreen1D L k (z - z')| * |ρtilde z'| := by
        intro z
        simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul_mul, mul_one]
      simp_rw [hpt]
      rw [MeasureTheory.integral_mul_const,
        MeasureTheory.integral_sub_right_eq_self (fun z : ℝ ↦ |truncatedGreen1D L k z|) z']
    rw [hnorm_eq]
    exact (continuous_const.mul hρ.norm).integrableOn_uIoc
  have hprod_int :
      Integrable (Function.uncurry g)
        ((volume.restrict (Set.uIoc (-Lz / 2) (Lz / 2))).prod volume) :=
    (MeasureTheory.integrable_prod_iff hg_meas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hg_int_right, hg_norm_int⟩
  rw [hlhs, ← MeasureTheory.intervalIntegral_integral_swap hprod_int]
  have hinner :
      ∀ z' : ℝ,
        (∫ z : ℝ, g z' z) =
          fourierGreen1D L k kz *
            ((ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ))) := by
    intro z'
    have hpt :
        ∀ z : ℝ,
          g z' z =
            ((truncatedGreen1D L k (z - z') : ℂ) *
              Complex.exp (Complex.I * (kz : ℂ) * ((z - z' : ℝ) : ℂ))) *
              ((ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ))) := by
      intro z
      dsimp only [g]
      have hexp :
          Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ)) =
            Complex.exp (Complex.I * (kz : ℂ) * ((z - z' : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      push_cast
      ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_mul_const,
      MeasureTheory.integral_sub_right_eq_self
        (fun z : ℝ ↦
          (truncatedGreen1D L k z : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))) z',
      ← fourierGreen1D_def]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul]

/-- Vertical Fourier transform of the scaled truncated Green's function convolution
`4 π G ∫_{-L_z/2}^{L_z/2} 𝒢^L(z - z') ρ̃(z') dz'` (`aa57659-25.tex`, Sect. 2.3, Eqs. (12), (15)). -/
theorem fourierTransform_truncatedGreenConvolution1D {L : ℝ} (hL : 0 < L)
    (G Lz k kz : ℝ) {ρtilde : ℝ → ℝ} (hρ : Continuous ρtilde) :
    (∫ z : ℝ,
      (truncatedGreenConvolution1D G Lz L k ρtilde z : ℂ) *
        Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))) =
      ((4 * π * G : ℝ) : ℂ) * fourierGreen1D L k kz *
        ∫ z' in (-Lz / 2)..(Lz / 2),
          (ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ)) := by
  have hpt :
      ∀ z : ℝ,
        (truncatedGreenConvolution1D G Lz L k ρtilde z : ℂ) *
          Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ)) =
          ((4 * π * G : ℝ) : ℂ) *
            (((∫ z' in (-Lz / 2)..(Lz / 2),
                truncatedGreen1D L k (z - z') * ρtilde z' : ℝ) : ℂ) *
              Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))) := by
    intro z
    rw [truncatedGreenConvolution1D_def]
    push_cast
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, fourierTransform_truncatedGreen_conv hL Lz k kz hρ,
    ← mul_assoc]

/-! ### Inverse Fourier Transform Potential Recovery (Eq. (15)) -/

/-- Global uniform bound on the truncated 1D Green's function `|𝒢^L(r)| ≤ M` for `L > 0`. -/
private theorem exists_bound_truncatedGreen1D {L : ℝ} (hL : 0 < L) (k : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, |truncatedGreen1D L k r| ≤ M := by
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc (a := -L) (b := L)).exists_bound_of_continuousOn
      (continuous_helmholtzGreen1D k).continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun r ↦ ?_⟩
  by_cases hr : |r| ≤ L
  · rw [truncatedGreen1D_eq_of_abs_le hL k hr]
    exact (hM₀ r (abs_le.mp hr)).trans (le_max_left _ _)
  · rw [truncatedGreen1D_eq_zero_of_lt_abs hL k (not_le.mp hr), abs_zero]
    exact le_max_right _ _

private theorem continuous_truncatedGreenConvolution1D {L : ℝ} (hL : 0 < L) (G Lz k : ℝ)
    {ρtilde : ℝ → ℝ} (hρ : Continuous ρtilde) :
    Continuous (fun z : ℝ ↦ truncatedGreenConvolution1D G Lz L k ρtilde z) := by
  have hfn :
      (fun z : ℝ ↦ truncatedGreenConvolution1D G Lz L k ρtilde z) =
        fun z : ℝ ↦ 4 * π * G *
          ∫ z' in (-Lz / 2)..(Lz / 2), truncatedGreen1D L k (z - z') * ρtilde z' :=
    funext (truncatedGreenConvolution1D_def G Lz L k ρtilde)
  rw [hfn]
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun z₀ ↦ ?_)
  obtain ⟨M, _, hM⟩ := exists_bound_truncatedGreen1D hL k
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun z' ↦ M * |ρtilde z'|) ?_ ?_
    ((continuous_const.mul hρ.abs).intervalIntegrable _ _) ?_
  · exact Filter.Eventually.of_forall fun z ↦
      (((measurable_truncatedGreen1D L k).comp
        (measurable_const.sub measurable_id)).mul hρ.measurable).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z ↦ Filter.Eventually.of_forall fun z' _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM (z - z')) (abs_nonneg _)
  · have hnull : volume ({z₀ - L, z₀ + L} : Set ℝ) = 0 :=
      (Set.toFinite ({z₀ - L, z₀ + L} : Set ℝ)).measure_zero volume
    have hae : ∀ᵐ z' ∂volume, z' ∉ ({z₀ - L, z₀ + L} : Set ℝ) :=
      compl_mem_ae_iff.mpr hnull
    filter_upwards [hae] with z' hz' _
    have hne : |z₀ - z'| ≠ L := by
      intro heq; apply hz'
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases eq_or_eq_neg_of_abs_eq heq with h1 | h2
      · left; linarith
      · right; linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev :
          (fun z : ℝ ↦ truncatedGreen1D L k (z - z') * ρtilde z') =ᶠ[nhds z₀]
            fun z : ℝ ↦ helmholtzGreen1D k (z - z') * ρtilde z' := by
        have hopen : IsOpen {z : ℝ | |z - z'| < L} :=
          isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
        filter_upwards [hopen.mem_nhds hlt] with z hz
        rw [truncatedGreen1D_eq_of_abs_le hL k (le_of_lt hz)]
      exact (((continuous_helmholtzGreen1D k).comp
        (continuous_id.sub continuous_const)).mul continuous_const).continuousAt.congr hev.symm
    · have hev :
          (fun z : ℝ ↦ truncatedGreen1D L k (z - z') * ρtilde z') =ᶠ[nhds z₀]
            fun _ : ℝ ↦ (0 : ℝ) := by
        have hopen : IsOpen {z : ℝ | L < |z - z'|} :=
          isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
        filter_upwards [hopen.mem_nhds hgt] with z hz
        rw [truncatedGreen1D_eq_zero_of_lt_abs hL k hz, zero_mul]
      exact continuousAt_const.congr hev.symm

private theorem truncatedGreenConvolution1D_eq_zero_of_lt_abs {L : ℝ} (hL : 0 < L)
    (G Lz k : ℝ) (ρtilde : ℝ → ℝ) {z : ℝ} (hz : |Lz| / 2 + L < |z|) :
    truncatedGreenConvolution1D G Lz L k ρtilde z = 0 := by
  rw [truncatedGreenConvolution1D_def]
  have hint :
      (∫ z' in (-Lz / 2)..(Lz / 2), truncatedGreen1D L k (z - z') * ρtilde z') = 0 := by
    have hzero :
        (∫ z' in (-Lz / 2)..(Lz / 2), truncatedGreen1D L k (z - z') * ρtilde z') =
          ∫ _ in (-Lz / 2)..(Lz / 2), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
      have hz'_abs : |z'| ≤ |Lz| / 2 := by
        rw [Set.mem_uIcc] at hz'
        rw [abs_le]
        rcases hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · constructor <;> linarith [neg_abs_le Lz, le_abs_self Lz]
        · constructor <;> linarith [neg_abs_le Lz, le_abs_self Lz]
      have hdiff : L < |z - z'| := by
        have htri : |z| - |z'| ≤ |z - z'| := abs_sub_abs_le_abs_sub z z'
        linarith
      rw [truncatedGreen1D_eq_zero_of_lt_abs hL k hdiff, zero_mul]
    rw [hzero, intervalIntegral.integral_zero]
  rw [hint, mul_zero]

private theorem integrable_truncatedGreenConvolution1D {L : ℝ} (hL : 0 < L) (G Lz k : ℝ)
    {ρtilde : ℝ → ℝ} (hρ : Continuous ρtilde) :
    Integrable (fun z : ℝ ↦ truncatedGreenConvolution1D G Lz L k ρtilde z) := by
  set R : ℝ := |Lz| / 2 + L
  have hcont := continuous_truncatedGreenConvolution1D hL G Lz k hρ
  have hint_ind :
      Integrable ((Set.Icc (-R) R).indicator
        (fun z : ℝ ↦ truncatedGreenConvolution1D G Lz L k ρtilde z)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hcont.continuousOn.integrableOn_Icc
  have heq :
      (Set.Icc (-R) R).indicator (fun z : ℝ ↦ truncatedGreenConvolution1D G Lz L k ρtilde z) =
        fun z : ℝ ↦ truncatedGreenConvolution1D G Lz L k ρtilde z := by
    ext z
    by_cases hz : z ∈ Set.Icc (-R) R
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz]
      have habs : R < |z| := by
        by_contra hle
        exact hz (abs_le.mp (not_lt.mp hle))
      exact (truncatedGreenConvolution1D_eq_zero_of_lt_abs hL G Lz k ρtilde habs).symm
  rwa [heq] at hint_ind

/-- Exact inverse Fourier transform recovery of the truncated vertical Green's function
convolution (`aa57659-25.tex`, Sect. 2.3, Eq. (15)): under the paper's `exp(+i k_z z)` forward
convention, the inverse Fourier integral of `4 π G · 𝒢̂^L(k, k_z) · ρ̂(k_z)` reproduces
`truncatedGreenConvolution1D G Lz L k ρtilde z` at every `z ∈ ℝ`. -/
theorem fourierInv_truncatedGreenConvolution1D {L : ℝ} (hL : 0 < L) (G Lz k : ℝ)
    {ρtilde : ℝ → ℝ} (hρ : Continuous ρtilde)
    (hInt :
      Integrable (fun kz : ℝ ↦
        (fourierGreenFormula L k kz : ℂ) *
          ∫ z' in (-Lz / 2)..(Lz / 2),
            (ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ))))
    (z : ℝ) :
    ((1 / (2 * π) : ℝ) : ℂ) *
        ∫ kz : ℝ,
          ((4 * π * G : ℝ) : ℂ) * (fourierGreenFormula L k kz : ℂ) *
            (∫ z' in (-Lz / 2)..(Lz / 2),
              (ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ))) *
            Complex.exp (-Complex.I * (kz : ℂ) * (z : ℂ)) =
      (truncatedGreenConvolution1D G Lz L k ρtilde z : ℂ) := by
  let φ : ℝ → ℂ := fun y ↦ (truncatedGreenConvolution1D G Lz L k ρtilde y : ℂ)
  let F : ℝ → ℂ := fun kz ↦
    ((4 * π * G : ℝ) : ℂ) * (fourierGreenFormula L k kz : ℂ) *
      ∫ z' in (-Lz / 2)..(Lz / 2),
        (ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ))
  have hφ_cont : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_truncatedGreenConvolution1D hL G Lz k hρ)
  have hφ_int : Integrable φ :=
    (integrable_truncatedGreenConvolution1D hL G Lz k hρ).ofReal
  have hfour_eq : (FourierTransform.fourier φ : ℝ → ℂ) = fun w ↦ F (-2 * π * w) := by
    ext w
    rw [Real.fourier_eq']
    have hcongr :
        (∫ v : ℝ, Complex.exp (((-2 * π * inner ℝ v w : ℝ) : ℂ) * Complex.I) • φ v) =
          ∫ v : ℝ,
            φ v * Complex.exp (Complex.I * ((-2 * π * w : ℝ) : ℂ) * (v : ℂ)) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [smul_eq_mul, Real.inner_apply, mul_comm]
      congr 2; push_cast; ring
    rw [hcongr]
    dsimp only [φ, F]
    rw [fourierTransform_truncatedGreenConvolution1D hL G Lz k (-2 * π * w) hρ,
      fourierGreen1D_eq_formula hL k (-2 * π * w)]
  have hF_int_base : Integrable F := by
    have hFeq :
        F = fun kz : ℝ ↦
          ((4 * π * G : ℝ) : ℂ) *
            ((fourierGreenFormula L k kz : ℂ) *
              ∫ z' in (-Lz / 2)..(Lz / 2),
                (ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ))) := by
      ext kz; dsimp only [F]; ring
    rw [hFeq]
    exact hInt.const_mul _
  have h2pi_ne : (-2 * π : ℝ) ≠ 0 := by linarith [Real.pi_pos]
  have hfour_int : Integrable (FourierTransform.fourier φ) := by
    rw [hfour_eq]
    simpa only [mul_assoc] using hF_int_base.comp_mul_left' h2pi_ne
  have hinv := congr_fun (hφ_cont.fourierInv_fourier_eq hφ_int hfour_int) z
  rw [Real.fourierInv_eq', hfour_eq] at hinv
  let g : ℝ → ℂ := fun kz ↦ F kz * Complex.exp (-Complex.I * (kz : ℂ) * (z : ℂ))
  have hlhs :
      (∫ w : ℝ, Complex.exp (((2 * π * inner ℝ w z : ℝ) : ℂ) * Complex.I) • F (-2 * π * w)) =
        ∫ w : ℝ, g ((-2 * π) * w) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [g]
    rw [smul_eq_mul, Real.inner_apply, mul_comm]
    congr 2; push_cast; ring
  rw [hlhs, Measure.integral_comp_mul_left g (-2 * π)] at hinv
  have hscale : |(-2 * π : ℝ)⁻¹| = 1 / (2 * π) := by
    rw [abs_inv, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, one_div]
  rw [hscale, Complex.real_smul] at hinv
  exact hinv

/-- Full VGF-HybridBC Fourier-space potential recovery (`aa57659-25.tex`, Sect. 2.3,
Eqs. (12)–(15)): for an enclosure `L = α L_z` with `α > 1` and `z ∈ [-L_z/2, L_z/2]`, the inverse
Fourier transform of `4 π G · 𝒢̂^L(k, k_z) · ρ̂(k_z)` equals the exact untruncated vertical
Green's function convolution `greenConvolution1D G Lz k ρtilde z`. -/
theorem fourierInv_VGF_eq_greenConvolution1D {G Lz α L k : ℝ} {ρtilde : ℝ → ℝ}
    (hLz : 0 < Lz) (hα : 1 < α) (hL : L = α * Lz) (hρ : Continuous ρtilde)
    (hInt :
      Integrable (fun kz : ℝ ↦
        (fourierGreenFormula L k kz : ℂ) *
          ∫ z' in (-Lz / 2)..(Lz / 2),
            (ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ))))
    {z : ℝ} (hz : z ∈ Set.Icc (-Lz / 2) (Lz / 2)) :
    ((1 / (2 * π) : ℝ) : ℂ) *
        ∫ kz : ℝ,
          ((4 * π * G : ℝ) : ℂ) * (fourierGreenFormula L k kz : ℂ) *
            (∫ z' in (-Lz / 2)..(Lz / 2),
              (ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ))) *
            Complex.exp (-Complex.I * (kz : ℂ) * (z : ℂ)) =
      (greenConvolution1D G Lz k ρtilde z : ℂ) := by
  have hL_pos : 0 < L := by
    rw [hL]
    exact mul_pos (by linarith) hLz
  rw [fourierInv_truncatedGreenConvolution1D hL_pos G Lz k hρ hInt z]
  congr 1
  rw [truncatedGreenConvolution1D_def, greenConvolution1D_def]
  congr 1
  refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
  rw [Set.uIcc_of_le (by linarith : -Lz / 2 ≤ Lz / 2), Set.mem_Icc] at hz'
  have hLz_le_L : Lz ≤ L := by
    rw [hL]
    nlinarith
  have hdiff : |z - z'| ≤ L := by
    rw [abs_le]
    constructor <;> linarith [hz.1, hz.2, hz'.1, hz'.2]
  rw [truncatedGreen1D_eq_of_abs_le hL_pos k hdiff]

/-- Global continuity of `k_z ↦ 𝒢̂^L(k, k_z)` for every horizontal wave-number `k ∈ ℝ`. -/
private theorem continuous_fourierGreenFormula (L k : ℝ) :
    Continuous (fun kz : ℝ ↦ fourierGreenFormula L k kz) := by
  by_cases hk : k = 0
  · subst hk
    exact fourierGreenFormula_zero_continuous L
  · have hfn :
        (fun kz : ℝ ↦ fourierGreenFormula L k kz) =
          fun kz : ℝ ↦
            -((Real.exp (-k * L) * ((kz / k) * Real.sin (kz * L) - Real.cos (kz * L)) + 1) /
              (k ^ 2 + kz ^ 2)) := by
      ext kz
      simp [fourierGreenFormula_def, hk]
    rw [hfn]
    refine Continuous.neg (Continuous.div (by fun_prop) (by fun_prop) fun kz ↦ ?_)
    positivity

/-- Asymptotic `O(1 / |k_z|)` decay of `𝒢̂^L(k, k_z)` for `|k_z| ≥ 1`. -/
private theorem exists_decay_fourierGreenFormula {L : ℝ} (hL : 0 < L) (k : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ kz : ℝ, 1 ≤ |kz| → |fourierGreenFormula L k kz| ≤ C / |kz| := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨L + 2, by positivity, fun kz hkz ↦ ?_⟩
    have hkz_ne : kz ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hkz
      linarith
    have hkz_pos : 0 < |kz| := by linarith
    rw [fourierGreenFormula_def]
    simp only [↓reduceIte, hkz_ne]
    rw [abs_div, abs_pow, div_le_div_iff₀ (pow_pos hkz_pos 2) hkz_pos]
    have hnum : |kz * L * Real.sin (kz * L) + Real.cos (kz * L) - 1| ≤ |kz| * L + 2 := by
      calc
        |kz * L * Real.sin (kz * L) + Real.cos (kz * L) - 1|
            ≤ |kz * L * Real.sin (kz * L) + Real.cos (kz * L)| + |1| := abs_sub _ _
        _ ≤ |kz * L * Real.sin (kz * L)| + |Real.cos (kz * L)| + 1 := by
            gcongr
            · exact abs_add_le _ _
            · simp
        _ ≤ |kz| * L * 1 + 1 + 1 := by
            rw [abs_mul, abs_mul, abs_of_pos hL]
            gcongr
            · exact Real.abs_sin_le_one _
            · exact Real.abs_cos_le_one _
        _ = |kz| * L + 2 := by ring
    nlinarith [sq_abs kz]
  · refine ⟨Real.exp (-k * L) * (1 / |k| + 1) + 1, by positivity, fun kz hkz ↦ ?_⟩
    have hkz_pos : 0 < |kz| := by linarith
    have hk_pos : 0 < |k| := abs_pos.mpr hk
    have hden_pos : 0 < k ^ 2 + kz ^ 2 := by positivity
    rw [fourierGreenFormula_def]
    simp only [hk, ↓reduceIte, abs_neg, abs_div, abs_of_pos hden_pos]
    have hnum :
        |Real.exp (-k * L) * ((kz / k) * Real.sin (kz * L) - Real.cos (kz * L)) + 1| ≤
          Real.exp (-k * L) * (|kz| / |k| + 1) + 1 := by
      calc
        |Real.exp (-k * L) * ((kz / k) * Real.sin (kz * L) - Real.cos (kz * L)) + 1|
            ≤ |Real.exp (-k * L) * ((kz / k) * Real.sin (kz * L) - Real.cos (kz * L))| + |1| :=
              abs_add_le _ _
        _ = Real.exp (-k * L) * |(kz / k) * Real.sin (kz * L) - Real.cos (kz * L)| + 1 := by
              rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_one]
        _ ≤ Real.exp (-k * L) * (|(kz / k) * Real.sin (kz * L)| + |Real.cos (kz * L)|) + 1 := by
              gcongr
              exact abs_sub _ _
        _ ≤ Real.exp (-k * L) * ((|kz| / |k|) * 1 + 1) + 1 := by
              rw [abs_mul, abs_div]
              gcongr
              · exact Real.abs_sin_le_one _
              · exact Real.abs_cos_le_one _
        _ = Real.exp (-k * L) * (|kz| / |k| + 1) + 1 := by ring
    have hkz_sq : |kz| ^ 2 ≤ k ^ 2 + kz ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg k]
    calc
      |Real.exp (-k * L) * ((kz / k) * Real.sin (kz * L) - Real.cos (kz * L)) + 1| /
          (k ^ 2 + kz ^ 2)
          ≤ (Real.exp (-k * L) * (|kz| / |k| + 1) + 1) / |kz| ^ 2 := by
            exact div_le_div₀ (by positivity) hnum (pow_pos hkz_pos 2) hkz_sq
      _ ≤ (Real.exp (-k * L) * (1 / |k| + 1) + 1) / |kz| := by
            rw [div_le_div_iff₀ (pow_pos hkz_pos 2) hkz_pos]
            have h1 : Real.exp (-k * L) * (|kz| / |k| + 1) + 1 ≤
                (Real.exp (-k * L) * (1 / |k| + 1) + 1) * |kz| := by
              have hdiv : |kz| / |k| = (1 / |k|) * |kz| := by ring
              rw [hdiv]
              nlinarith [Real.exp_pos (-k * L)]
            nlinarith

/-- Continuity of the vertical density Fourier transform `k_z ↦ ρ̂(k_z)`. -/
private theorem continuous_densityFourierTransform (Lz : ℝ) {ρtilde : ℝ → ℝ}
    (hρ : Continuous ρtilde) :
    Continuous (fun kz : ℝ ↦
      ∫ z' in (-Lz / 2)..(Lz / 2),
        (ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ))) := by
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun z' ↦ |ρtilde z'|)
    ?_ ?_ (hρ.abs.intervalIntegrable _ _) ?_
  · intro kz
    exact ((Complex.continuous_ofReal.comp hρ).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · intro kz
    refine Filter.Eventually.of_forall fun z' _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul_mul, mul_one]
  · refine Filter.Eventually.of_forall fun z' _ ↦ ?_
    exact continuous_const.mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))

/-- Asymptotic `O(1 / |k_z|)` decay of `ρ̂(k_z)` for any `C¹` vertical density `ρ̃`, proved via
integration by parts on `[-L_z/2, L_z/2]`. -/
private theorem exists_decay_densityFourierTransform (Lz : ℝ) {ρtilde : ℝ → ℝ}
    (hρ : ContDiff ℝ 1 ρtilde) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ kz : ℝ, kz ≠ 0 →
        ‖∫ z' in (-Lz / 2)..(Lz / 2),
          (ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ))‖ ≤ C / |kz| := by
  have hderiv_cont : Continuous (deriv ρtilde) := hρ.continuous_deriv le_rfl
  obtain ⟨M', hM'⟩ :=
    (isCompact_uIcc (a := -Lz / 2) (b := Lz / 2)).exists_bound_of_continuousOn
      hderiv_cont.continuousOn
  set M : ℝ := max M' 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  refine ⟨|ρtilde (Lz / 2)| + |ρtilde (-Lz / 2)| + M * |Lz|, by positivity, fun kz hkz ↦ ?_⟩
  have hikz : Complex.I * (kz : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hkz)
  let F : ℝ → ℂ := fun t ↦
    (ρtilde t : ℂ) * (Complex.exp (Complex.I * (kz : ℂ) * (t : ℂ)) / (Complex.I * (kz : ℂ)))
  have hF_deriv :
      ∀ t ∈ Set.uIcc (-Lz / 2) (Lz / 2),
        HasDerivAt F
          (((deriv ρtilde t : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (kz : ℂ) * (t : ℂ)) / (Complex.I * (kz : ℂ))) +
            (ρtilde t : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (t : ℂ))) t := by
    intro t _
    have hρ_d : HasDerivAt (fun s : ℝ ↦ (ρtilde s : ℂ)) ((deriv ρtilde t : ℝ) : ℂ) t :=
      ((hρ.differentiable one_ne_zero t).hasDerivAt).ofReal_comp
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (kz : ℂ) * (s : ℂ))
        (Complex.I * (kz : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (kz : ℂ))
    have hexp :
        HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (kz : ℂ) * (s : ℂ)))
          (Complex.exp (Complex.I * (kz : ℂ) * (t : ℂ)) * (Complex.I * (kz : ℂ))) t :=
      (Complex.hasDerivAt_exp _).comp t hlin
    have hquot :
        HasDerivAt
          (fun s : ℝ ↦ Complex.exp (Complex.I * (kz : ℂ) * (s : ℂ)) / (Complex.I * (kz : ℂ)))
          (Complex.exp (Complex.I * (kz : ℂ) * (t : ℂ))) t := by
      convert hexp.div_const (Complex.I * (kz : ℂ)) using 1
      exact (mul_div_cancel_right₀ _ hikz).symm
    exact hρ_d.mul hquot
  have hint1 :
      IntervalIntegrable
        (fun t : ℝ ↦
          ((deriv ρtilde t : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (kz : ℂ) * (t : ℂ)) / (Complex.I * (kz : ℂ))))
        volume (-Lz / 2) (Lz / 2) :=
    ((Complex.continuous_ofReal.comp hderiv_cont).mul
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).div_const _)).intervalIntegrable _ _
  have hint2 :
      IntervalIntegrable
        (fun t : ℝ ↦ (ρtilde t : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (t : ℂ)))
        volume (-Lz / 2) (Lz / 2) :=
    ((Complex.continuous_ofReal.comp hρ.continuous).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hsolve :
      (∫ t in (-Lz / 2)..(Lz / 2),
        (ρtilde t : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (t : ℂ))) =
        F (Lz / 2) - F (-Lz / 2) -
          ∫ t in (-Lz / 2)..(Lz / 2),
            ((deriv ρtilde t : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (kz : ℂ) * (t : ℂ)) / (Complex.I * (kz : ℂ))) := by
    linear_combination hftc
  rw [hsolve]
  have hnorm_ikz : ‖Complex.I * (kz : ℂ)‖ = |kz| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hF_norm : ∀ t : ℝ, ‖F t‖ = |ρtilde t| / |kz| := fun t ↦ by
    dsimp only [F]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul_mul, hnorm_ikz,
      mul_one_div]
  have hrem_norm :
      ‖∫ t in (-Lz / 2)..(Lz / 2),
        ((deriv ρtilde t : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (kz : ℂ) * (t : ℂ)) / (Complex.I * (kz : ℂ)))‖ ≤
        (M / |kz|) * |Lz| := by
    have hbound :
        ∀ t ∈ Set.uIoc (-Lz / 2) (Lz / 2),
          ‖((deriv ρtilde t : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (kz : ℂ) * (t : ℂ)) / (Complex.I * (kz : ℂ)))‖ ≤
            M / |kz| := by
      intro t ht
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul_mul, hnorm_ikz,
        mul_one_div]
      exact div_le_div_of_nonneg_right
        ((hM' t (Set.uIoc_subset_uIcc ht)).trans (le_max_left _ _)) (abs_nonneg _)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hlen : |Lz / 2 - -Lz / 2| = |Lz| := by congr 1; ring
    rwa [hlen] at hle
  calc
    ‖F (Lz / 2) - F (-Lz / 2) -
        ∫ t in (-Lz / 2)..(Lz / 2),
          ((deriv ρtilde t : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (kz : ℂ) * (t : ℂ)) / (Complex.I * (kz : ℂ)))‖
        ≤ ‖F (Lz / 2) - F (-Lz / 2)‖ +
          ‖∫ t in (-Lz / 2)..(Lz / 2),
            ((deriv ρtilde t : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (kz : ℂ) * (t : ℂ)) / (Complex.I * (kz : ℂ)))‖ :=
          norm_sub_le _ _
    _ ≤ (‖F (Lz / 2)‖ + ‖F (-Lz / 2)‖) + (M / |kz|) * |Lz| := by gcongr; exact norm_sub_le _ _
    _ = (|ρtilde (Lz / 2)| + |ρtilde (-Lz / 2)| + M * |Lz|) / |kz| := by
          rw [hF_norm, hF_norm]; ring

/-- Automatic frequency-space `L¹` integrability for every `C¹` vertical density profile `ρ̃`
(`aa57659-25.tex`, Sect. 2.3, Eq. (15)): since `𝒢̂^L(k, k_z) = O(1/|k_z|)` and
`ρ̂(k_z) = O(1/|k_z|)`, their product decays as `O(1/(1 + k_z²))` and is globally integrable. -/
theorem integrable_fourierGreenFormula_mul_fourierTransform_of_contDiff {L : ℝ} (hL : 0 < L)
    (Lz k : ℝ) {ρtilde : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρtilde) :
    Integrable (fun kz : ℝ ↦
      (fourierGreenFormula L k kz : ℂ) *
        ∫ z' in (-Lz / 2)..(Lz / 2),
          (ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ))) := by
  let g : ℝ → ℂ := fun kz ↦
    (fourierGreenFormula L k kz : ℂ) *
      ∫ z' in (-Lz / 2)..(Lz / 2),
        (ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ))
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp (continuous_fourierGreenFormula L k)).mul
      (continuous_densityFourierTransform Lz hρ.continuous)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg_cont.continuousOn
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ := exists_decay_fourierGreenFormula hL k
  obtain ⟨C₂, hC₂_nonneg, hC₂⟩ := exists_decay_densityFourierTransform Lz hρ
  set K : ℝ := max (2 * max M₀ 0) (2 * (C₁ * C₂))
  refine (integrable_inv_one_add_sq.const_mul K).mono' hg_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun kz ↦ ?_)
  have h1sq_pos : 0 < 1 + kz ^ 2 := by positivity
  by_cases hkz : |kz| ≤ 1
  · have hM_le : ‖g kz‖ ≤ max M₀ 0 := (hM₀ kz (abs_le.mp hkz)).trans (le_max_left _ _)
    have h1sq_le : 1 + kz ^ 2 ≤ 2 := by
      have : kz ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg kz]
      linarith
    have hK_ge : 2 * max M₀ 0 ≤ K := le_max_left _ _
    have hmul : ‖g kz‖ * (1 + kz ^ 2) ≤ K := by
      calc
        ‖g kz‖ * (1 + kz ^ 2) ≤ max M₀ 0 * 2 :=
          mul_le_mul hM_le h1sq_le h1sq_pos.le (le_max_right _ _)
        _ = 2 * max M₀ 0 := by ring
        _ ≤ K := hK_ge
    exact (le_mul_inv_iff₀ h1sq_pos).mpr hmul
  · have hkz_ge : 1 ≤ |kz| := le_of_not_ge hkz
    have hkz_ne : kz ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hkz_ge
      linarith
    have hprod : ‖g kz‖ ≤ (C₁ * C₂) / kz ^ 2 := by
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        |fourierGreenFormula L k kz| *
            ‖∫ z' in (-Lz / 2)..(Lz / 2),
              (ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ))‖
            ≤ (C₁ / |kz|) * (C₂ / |kz|) :=
              mul_le_mul (hC₁ kz hkz_ge) (hC₂ kz hkz_ne) (norm_nonneg _)
                (div_nonneg hC₁_nonneg (abs_nonneg _))
        _ = (C₁ * C₂) / kz ^ 2 := by
              rw [div_mul_div_comm, ← sq, sq_abs]
    have h1sq_le : 1 + kz ^ 2 ≤ 2 * kz ^ 2 := by
      have : 1 ≤ kz ^ 2 := by
        rw [← sq_abs]
        nlinarith
      linarith
    have hK_ge : 2 * (C₁ * C₂) ≤ K := le_max_right _ _
    have hmul : ‖g kz‖ * (1 + kz ^ 2) ≤ K := by
      have hkz2_pos : 0 < kz ^ 2 := sq_pos_of_ne_zero hkz_ne
      calc
        ‖g kz‖ * (1 + kz ^ 2) ≤ ((C₁ * C₂) / kz ^ 2) * (2 * kz ^ 2) :=
          mul_le_mul hprod h1sq_le h1sq_pos.le (div_nonneg (mul_nonneg hC₁_nonneg hC₂_nonneg)
            hkz2_pos.le)
        _ = 2 * (C₁ * C₂) := by field_simp
        _ ≤ K := hK_ge
    exact (le_mul_inv_iff₀ h1sq_pos).mpr hmul

/-- Non-degenerate compactly supported `C¹` polynomial bump profile on `[-L_z/2, L_z/2]`:
`ρ̃(z') = (1 - (2 z' / L_z)²)²` for `|z'| ≤ L_z / 2` and `0` outside. -/
private noncomputable def vgfBumpProfile (Lz z' : ℝ) : ℝ :=
  if |z'| ≤ Lz / 2 then (1 - (2 * z' / Lz) ^ 2) ^ 2 else 0

/-- Derivative profile of `vgfBumpProfile Lz`. -/
private noncomputable def vgfBumpProfileDeriv (Lz z' : ℝ) : ℝ :=
  if |z'| ≤ Lz / 2 then -(16 * z' / Lz ^ 2) * (1 - (2 * z' / Lz) ^ 2) else 0

/-- Global `C¹` regularity of `vgfBumpProfile Lz` for `L_z > 0`. -/
private theorem contDiff_one_vgfBumpProfile {Lz : ℝ} (hLz : 0 < Lz) :
    ContDiff ℝ 1 (vgfBumpProfile Lz) := by
  have hLz_ne : Lz ≠ 0 := hLz.ne'
  have hsq_of_eq : ∀ z₀ : ℝ, |z₀| = Lz / 2 → (2 * z₀ / Lz) ^ 2 = 1 := by
    intro z₀ heq
    have h2 : |2 * z₀ / Lz| = 1 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hLz, heq]
      field_simp
    rw [← sq_abs, h2, one_pow]
  have hd_cont : Continuous (vgfBumpProfileDeriv Lz) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    by_cases hlt : |z₀| < Lz / 2
    · have hev : vgfBumpProfileDeriv Lz =ᶠ[nhds z₀]
          fun t ↦ -(16 * t / Lz ^ 2) * (1 - (2 * t / Lz) ^ 2) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with t ht
        simp [vgfBumpProfileDeriv, le_of_lt ht]
      exact (by fun_prop : Continuous fun t : ℝ ↦
        -(16 * t / Lz ^ 2) * (1 - (2 * t / Lz) ^ 2)).continuousAt.congr hev.symm
    · by_cases hgt : Lz / 2 < |z₀|
      · have hev : vgfBumpProfileDeriv Lz =ᶠ[nhds z₀] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with t ht
          simp [vgfBumpProfileDeriv, not_le.mpr ht]
        exact continuousAt_const.congr hev.symm
      · have heq : |z₀| = Lz / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hsq := hsq_of_eq z₀ heq
        have hval0 : vgfBumpProfileDeriv Lz z₀ = 0 := by simp [vgfBumpProfileDeriv, heq, hsq]
        rw [ContinuousAt, hval0, Metric.tendsto_nhds]
        intro ε hε
        have hpoly_tendsto :
            Filter.Tendsto (fun t : ℝ ↦ -(16 * t / Lz ^ 2) * (1 - (2 * t / Lz) ^ 2))
              (nhds z₀) (nhds 0) := by
          simpa [hsq] using (by fun_prop : Continuous fun t : ℝ ↦
            -(16 * t / Lz ^ 2) * (1 - (2 * t / Lz) ^ 2)).tendsto z₀
        filter_upwards [(Metric.tendsto_nhds.mp hpoly_tendsto) ε hε] with t ht
        by_cases htm : |t| ≤ Lz / 2
        · simpa [vgfBumpProfileDeriv, htm] using ht
        · simpa [vgfBumpProfileDeriv, htm] using hε
  have hhasDeriv : ∀ z₀ : ℝ, HasDerivAt (vgfBumpProfile Lz) (vgfBumpProfileDeriv Lz z₀) z₀ := by
    intro z₀
    by_cases hlt : |z₀| < Lz / 2
    · have hev : vgfBumpProfile Lz =ᶠ[nhds z₀] fun t ↦ (1 - (2 * t / Lz) ^ 2) ^ 2 := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with t ht
        simp [vgfBumpProfile, le_of_lt ht]
      have hd_poly :
          HasDerivAt (fun t : ℝ ↦ (1 - (2 * t / Lz) ^ 2) ^ 2)
            (-(16 * z₀ / Lz ^ 2) * (1 - (2 * z₀ / Lz) ^ 2)) z₀ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t / Lz) (2 / Lz) z₀ := by
          simpa [mul_one] using ((hasDerivAt_id z₀).const_mul 2).div_const Lz
        have h2 : HasDerivAt (fun t : ℝ ↦ 1 - (2 * t / Lz) ^ 2)
            (-(2 * (2 * z₀ / Lz) * (2 / Lz))) z₀ := by
          convert (hasDerivAt_const z₀ (1 : ℝ)).sub (h1.pow 2) using 1
          ring
        convert h2.pow 2 using 1
        simp only [div_eq_mul_inv]
        ring
      have hval : vgfBumpProfileDeriv Lz z₀ =
          -(16 * z₀ / Lz ^ 2) * (1 - (2 * z₀ / Lz) ^ 2) := by
        simp [vgfBumpProfileDeriv, le_of_lt hlt]
      rw [hval]
      exact hd_poly.congr_of_eventuallyEq hev
    · by_cases hgt : Lz / 2 < |z₀|
      · have hev : vgfBumpProfile Lz =ᶠ[nhds z₀] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with t ht
          simp [vgfBumpProfile, not_le.mpr ht]
        have hval : vgfBumpProfileDeriv Lz z₀ = 0 := by
          simp [vgfBumpProfileDeriv, not_le.mpr hgt]
        rw [hval]
        exact (hasDerivAt_const z₀ (0 : ℝ)).congr_of_eventuallyEq hev
      · have heq : |z₀| = Lz / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hsq := hsq_of_eq z₀ heq
        have hval0 : vgfBumpProfile Lz z₀ = 0 := by simp [vgfBumpProfile, heq, hsq]
        have hd0 : vgfBumpProfileDeriv Lz z₀ = 0 := by simp [vgfBumpProfileDeriv, heq, hsq]
        rw [hd0, hasDerivAt_iff_tendsto_slope_zero]
        have hslope_le : ∀ h : ℝ, h ≠ 0 →
            |h⁻¹ • (vgfBumpProfile Lz (z₀ + h) - vgfBumpProfile Lz z₀)| ≤
              (16 / Lz ^ 2) * |h| := by
          intro h hh
          rw [hval0, sub_zero, smul_eq_mul, abs_mul, abs_inv]
          by_cases hm : |z₀ + h| ≤ Lz / 2
          · simp only [vgfBumpProfile, hm, ↓reduceIte]
            have hbound_fac : |1 - (2 * (z₀ + h) / Lz) ^ 2| ≤ (4 / Lz) * |h| := by
              have hdiff :
                  1 - (2 * (z₀ + h) / Lz) ^ 2 = -(4 / Lz ^ 2) * (2 * z₀ + h) * h := by
                rw [← hsq]; field_simp; ring
              rw [hdiff, abs_mul, abs_mul, abs_neg,
                abs_of_pos (by positivity : 0 < 4 / Lz ^ 2)]
              have hsum_le : |2 * z₀ + h| ≤ Lz := by
                calc
                  |2 * z₀ + h| = |z₀ + (z₀ + h)| := by ring_nf
                  _ ≤ |z₀| + |z₀ + h| := abs_add_le _ _
                  _ ≤ Lz / 2 + Lz / 2 := add_le_add (le_of_eq heq) hm
                  _ = Lz := by ring
              calc
                4 / Lz ^ 2 * |2 * z₀ + h| * |h| ≤ 4 / Lz ^ 2 * Lz * |h| := by gcongr
                _ = 4 / Lz * |h| := by field_simp
            have hsq_bound :
                |(1 - (2 * (z₀ + h) / Lz) ^ 2) ^ 2| ≤ (16 / Lz ^ 2) * |h| ^ 2 := by
              rw [abs_pow]
              calc
                |1 - (2 * (z₀ + h) / Lz) ^ 2| ^ 2 ≤ ((4 / Lz) * |h|) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hbound_fac 2
                _ = (16 / Lz ^ 2) * |h| ^ 2 := by ring
            calc
              |h|⁻¹ * |(1 - (2 * (z₀ + h) / Lz) ^ 2) ^ 2|
                  ≤ |h|⁻¹ * ((16 / Lz ^ 2) * |h| ^ 2) := by gcongr
              _ = (16 / Lz ^ 2) * |h| := by
                  have hpos : |h| ≠ 0 := abs_ne_zero.mpr hh
                  field_simp
          · simp only [vgfBumpProfile, hm, ↓reduceIte, abs_zero, mul_zero]; positivity
        refine squeeze_zero_norm' ?_ (by
          simpa using (by fun_prop : Continuous fun h : ℝ ↦ (16 / Lz ^ 2) * |h|).tendsto 0
            |>.mono_left nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin] with h hh
        rw [Real.norm_eq_abs]
        exact hslope_le h hh
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z₀ ↦ (hhasDeriv z₀).differentiableAt, ?_⟩
  have hdeq : deriv (vgfBumpProfile Lz) = vgfBumpProfileDeriv Lz :=
    funext fun z₀ ↦ (hhasDeriv z₀).deriv
  rwa [hdeq]

/-- Non-degenerate witness for the VGF-HybridBC Fourier inversion theorem (`aa57659-25.tex`,
Sect. 2.3, Eqs. (12)–(15)): for every `G > 0`, `L_z > 0`, `α > 1`, `L = α L_z`, and horizontal
wave-number `k ∈ ℝ`, there exists a `C¹` compactly supported vertical density profile `ρ̃` on
`[-L_z/2, L_z/2]` with `ρ̃(0) ≠ 0`, nonzero gravitational potential `greenConvolution1D ≠ 0`,
globally integrable Fourier-space product `𝒢̂^L(k, k_z) · ρ̂(k_z)`, and exact Eq. (15) inverse
Fourier recovery at every `z ∈ [-L_z/2, L_z/2]`. -/
theorem exists_vgf_fourierInversion_nondegenerate {G Lz α L : ℝ} (hG : 0 < G)
    (hLz : 0 < Lz) (hα : 1 < α) (hL : L = α * Lz) (k : ℝ) :
    ∃ ρtilde : ℝ → ℝ,
      ContDiff ℝ 1 ρtilde ∧
      (∀ z' : ℝ, z' ∉ Set.Icc (-Lz / 2) (Lz / 2) → ρtilde z' = 0) ∧
      ρtilde 0 ≠ 0 ∧
      greenConvolution1D G Lz k ρtilde 0 ≠ 0 ∧
      Integrable (fun kz : ℝ ↦
        (fourierGreenFormula L k kz : ℂ) *
          ∫ z' in (-Lz / 2)..(Lz / 2),
            (ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ))) ∧
      ∀ z ∈ Set.Icc (-Lz / 2) (Lz / 2),
        ((1 / (2 * π) : ℝ) : ℂ) *
            ∫ kz : ℝ,
              ((4 * π * G : ℝ) : ℂ) * (fourierGreenFormula L k kz : ℂ) *
                (∫ z' in (-Lz / 2)..(Lz / 2),
                  (ρtilde z' : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z' : ℂ))) *
                Complex.exp (-Complex.I * (kz : ℂ) * (z : ℂ)) =
          (greenConvolution1D G Lz k ρtilde z : ℂ) := by
  have hL_pos : 0 < L := by rw [hL]; exact mul_pos (by linarith) hLz
  have hρ_c1 : ContDiff ℝ 1 (vgfBumpProfile Lz) := contDiff_one_vgfBumpProfile hLz
  have hρ_int := integrable_fourierGreenFormula_mul_fourierTransform_of_contDiff hL_pos Lz k hρ_c1
  have hρ0 : vgfBumpProfile Lz 0 = 1 := by
    have h0 : (0 : ℝ) ≤ Lz / 2 := by positivity
    simp [vgfBumpProfile, h0]
  refine ⟨vgfBumpProfile Lz, hρ_c1, ?_, by rw [hρ0]; norm_num, ?_, hρ_int, fun z hz ↦
    fourierInv_VGF_eq_greenConvolution1D hLz hα hL hρ_c1.continuous hρ_int hz⟩
  · intro z' hz'
    have hnot : ¬ |z'| ≤ Lz / 2 := fun hle ↦
      hz' ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩
    simp [vgfBumpProfile, hnot]
  · rw [greenConvolution1D_def]
    refine mul_ne_zero (by positivity : (0 : ℝ) < 4 * π * G).ne' ?_
    have hρ_nonneg : ∀ z' : ℝ, 0 ≤ vgfBumpProfile Lz z' := by
      intro z'; dsimp only [vgfBumpProfile]; split_ifs <;> positivity
    have hcont_integrand :
        Continuous (fun z' : ℝ ↦ helmholtzGreen1D k (0 - z') * vgfBumpProfile Lz z') :=
      ((continuous_helmholtzGreen1D k).comp (continuous_const.sub continuous_id)).mul
        hρ_c1.continuous
    rcases lt_trichotomy k 0 with hk_neg | hk_zero | hk_pos
    · have hc : 0 < -(1 / (2 * k)) := by
        rw [neg_pos]; exact div_neg_of_pos_of_neg one_pos (by linarith)
      have hpos :
          0 < ∫ z' in (-Lz / 2)..(Lz / 2), helmholtzGreen1D k (0 - z') * vgfBumpProfile Lz z' := by
        refine intervalIntegral.integral_pos (by linarith) hcont_integrand.continuousOn
          (fun z' _ ↦ ?_) ⟨0, ⟨by linarith, by linarith⟩, ?_⟩
        · rw [helmholtzGreen1D_of_ne_zero hk_neg.ne]
          exact mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le) (hρ_nonneg z')
        · rw [helmholtzGreen1D_of_ne_zero hk_neg.ne, hρ0, mul_one]
          exact mul_pos hc (Real.exp_pos _)
      exact hpos.ne'
    · subst hk_zero
      have hpos :
          0 < ∫ z' in (-Lz / 2)..(Lz / 2), helmholtzGreen1D 0 (0 - z') * vgfBumpProfile Lz z' := by
        refine intervalIntegral.integral_pos (by linarith) hcont_integrand.continuousOn
          (fun z' _ ↦ ?_) ⟨Lz / 4, ⟨by linarith, by linarith⟩, ?_⟩
        · rw [helmholtzGreen1D_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (hρ_nonneg z')
        · rw [helmholtzGreen1D_zero, zero_sub, abs_neg, abs_of_pos (by linarith : 0 < Lz / 4)]
          have hmem : |Lz / 4| ≤ Lz / 2 := by
            rw [abs_of_pos (by linarith : 0 < Lz / 4)]; linarith
          have hb : vgfBumpProfile Lz (Lz / 4) = (3 / 4 : ℝ) ^ 2 := by
            simp only [vgfBumpProfile, hmem, ↓reduceIte]
            have hdiv : 2 * (Lz / 4) / Lz = 1 / 2 := by field_simp [hLz.ne']; ring
            rw [hdiv]; norm_num
          rw [hb]; positivity
      exact hpos.ne'
    · have hpos :
          0 < ∫ z' in (-Lz / 2)..(Lz / 2),
            -(helmholtzGreen1D k (0 - z') * vgfBumpProfile Lz z') := by
        refine intervalIntegral.integral_pos (by linarith) hcont_integrand.neg.continuousOn
          (fun z' _ ↦ ?_) ⟨0, ⟨by linarith, by linarith⟩, ?_⟩
        · rw [helmholtzGreen1D_of_ne_zero hk_pos.ne']
          have hrew : -(-(1 / (2 * k)) * Real.exp (-k * |0 - z'|) * vgfBumpProfile Lz z') =
              (1 / (2 * k)) * Real.exp (-k * |0 - z'|) * vgfBumpProfile Lz z' := by ring
          rw [hrew]
          exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (hρ_nonneg z')
        · rw [helmholtzGreen1D_of_ne_zero hk_pos.ne', hρ0, mul_one]
          have hrew : -(-(1 / (2 * k)) * Real.exp (-k * |0 - 0|)) =
              (1 / (2 * k)) * Real.exp (-k * |0 - 0|) := by ring
          rw [hrew]
          exact mul_pos (by positivity) (Real.exp_pos _)
      rw [intervalIntegral.integral_neg] at hpos
      linarith

end Papers.arxiv_2510_10070
