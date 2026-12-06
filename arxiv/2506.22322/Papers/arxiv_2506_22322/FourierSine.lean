module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lung-Hui Chen, "Recovering the Topology in
   One Point Interaction Problem on Extended Non-Local Star Graphs", arXiv:2506.22322 (v1),
   https://arxiv.org/abs/2506.22322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.IntervalSineSeries
public import Papers.arxiv_2506_22322.Defs

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Fourier-Sine Series, Parseval Identity, and Cardinal-Sine Expansion on `(0, L)`

This module recalls the `L²(0, L)` harmonic analysis of the Fourier-sine basis
`{sin((nπ / L)(L - x))}_{n ≥ 1}` on `(0, L)` (`0 < L`) from
`PaperLib.Analysis.Fourier.IntervalSineSeries` into `Papers.arxiv_2506_22322`, together with
pointwise vanishing for continuous functions on `[0, L]` whose Fourier-sine coefficients vanish.
All results are proved under the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_22322.oddReflect`: odd reflection of a function on `(0, L)` onto `(-L, L)`.
* `Papers.arxiv_2506_22322.fourierCoeffOn_oddReflect`,
  `Papers.arxiv_2506_22322.fourierCoeffOn_oddReflect_zero`,
  `Papers.arxiv_2506_22322.fourierCoeffOn_oddReflect_natSucc`,
  `Papers.arxiv_2506_22322.fourierCoeffOn_oddReflect_neg_natSucc`: exact formulas relating
  the complex exponential Fourier coefficients of `oddReflect L f` on `[-L, L]` to the
  Fourier-sine coefficients `fourierSineCoeff L f (n + 1)`.
* `Papers.arxiv_2506_22322.hasSum_sq_fourierSineCoeff`,
  `Papers.arxiv_2506_22322.tsum_sq_fourierSineCoeff`: Parseval's identity
  `∑' n, ‖q_{n+1}‖^2 = (2 / L) * ∫ x in (0)..L, ‖f x‖^2`.
* `Papers.arxiv_2506_22322.summable_norm_sq_fourierSineCoeff`,
  `Papers.arxiv_2506_22322.summable_norm_fourierSineCoeff_div`,
  `Papers.arxiv_2506_22322.norm_fourierSineCoeff_sq_le`: `ℓ²` and weighted `ℓ¹` summability
  estimates for Fourier-sine coefficients of `L²(0, L)` potentials.
* `Papers.arxiv_2506_22322.ae_eq_zero_of_fourierSineCoeff_eq_zero`,
  `Papers.arxiv_2506_22322.ae_eq_zero_of_fourierSineTransform_int_eq_zero`,
  `Papers.arxiv_2506_22322.eq_zero_on_Icc_of_continuousOn_of_fourierSineCoeff_eq_zero`:
  completeness of the Fourier-sine system in `L²(0, L)` (`q_{n+1} = 0` for all `n` implies
  `f = 0` a.e. on `(0, L)`, and everywhere on `[0, L]` when `f` is continuous on `[0, L]`).
* `Papers.arxiv_2506_22322.tsum_conj_mul_fourierSineCoeff`,
  `Papers.arxiv_2506_22322.integral_mul_sin_sub_eq_tsum`,
  `Papers.arxiv_2506_22322.integral_rescaled_sin_eq_tsum`: polarized Parseval identity and
  cardinal-sine expansion of the finite Fourier-sine transform.

## Source correspondence

* `Top_Star.tex` (`arXiv:2506.22322v1`):
  Section 2 (Eq. (2.1)) and Section 3 (Lemma 3.3, Eq. (3.10) and completeness).

## Formalization notes

* In Lemma 3.3 (`Top_Star.tex:222`), the right-hand side integrand writes `sin(z x)` without the
  change-of-variables scale `z * L / π` and prefactor `L / π` matching `η = z * L / π`; both the
  unscaled integral `∫_0^L f(x) sin(z(L - x)) dx` and the rescaled integral
  `(L / π) ∫_0^π f((L / π)(π - y)) sin((z * L / π) y) dy` are recalled below.
-/

namespace Papers.arxiv_2506_22322

public section

open scoped ComplexConjugate
open MeasureTheory Set AddCircle intervalIntegral

/-! ### Odd Reflection onto `(-L, L)` -/

/-- Odd reflection of `f : ℝ → ℂ` from `(0, L)` onto `(-L, L)`: `f (L - x)` for `0 < x`,
`-f (L + x)` for `x < 0`, and `0` at `x = 0`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev oddReflect (L : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  MeasureTheory.oddReflect L f x

/-- Value of `oddReflect L f` at positive points. -/
theorem oddReflect_of_pos {L x : ℝ} (f : ℝ → ℂ) (hx : 0 < x) :
    oddReflect L f x = f (L - x) :=
  MeasureTheory.oddReflect_of_pos f hx

/-- Value of `oddReflect L f` at negative points. -/
theorem oddReflect_of_neg {L x : ℝ} (f : ℝ → ℂ) (hx : x < 0) :
    oddReflect L f x = -f (L + x) :=
  MeasureTheory.oddReflect_of_neg f hx

/-- Square-integrability of `oddReflect L f` on `(-L, L]` when `f ∈ L²(0, L)`. -/
theorem memLp_oddReflect {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    MemLp (oddReflect L f) 2 (volume.restrict (Ioc (-L) L)) :=
  MeasureTheory.memLp_oddReflect hL hf

/-- `L²` norm-squared doubling identity `∫_{-L}^L ‖oddReflect L f x‖^2 dx = 2 ∫_0^L ‖f x‖^2 dx`. -/
theorem integral_norm_sq_oddReflect {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    ∫ x in (-L)..L, ‖oddReflect L f x‖ ^ 2 = 2 * ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2 :=
  MeasureTheory.integral_norm_sq_oddReflect hL hf

/-! ### Fourier Coefficients of the Odd Reflection -/

/-- General formula for the `k`-th complex Fourier coefficient of `oddReflect L f` on `[-L, L]`. -/
theorem fourierCoeffOn_oddReflect {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (k : ℤ) :
    fourierCoeffOn (by linarith : -L < L) (oddReflect L f) k =
      (-Complex.I / L) * ∫ x in (0 : ℝ)..L,
        f x * Complex.sin ((k : ℂ) * Real.pi * (L - x) / L) :=
  MeasureTheory.fourierCoeffOn_oddReflect hL hf k

/-- The zeroth complex Fourier coefficient of `oddReflect L f` on `[-L, L]` vanishes. -/
theorem fourierCoeffOn_oddReflect_zero {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    fourierCoeffOn (by linarith : -L < L) (oddReflect L f) 0 = 0 :=
  MeasureTheory.fourierCoeffOn_oddReflect_zero hL hf

/-- The `(n + 1)`-st complex Fourier coefficient of `oddReflect L f` on `[-L, L]` equals
`(-I / 2) * fourierSineCoeff L f (n + 1)`. -/
theorem fourierCoeffOn_oddReflect_natSucc {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (n : ℕ) :
    fourierCoeffOn (by linarith : -L < L) (oddReflect L f) (n + 1 : ℕ) =
      (-Complex.I / 2) * fourierSineCoeff L f (n + 1) :=
  MeasureTheory.fourierCoeffOn_oddReflect_natSucc hL hf n

/-- The `-(n + 1)`-st complex Fourier coefficient of `oddReflect L f` on `[-L, L]` equals
`(I / 2) * fourierSineCoeff L f (n + 1)`. -/
theorem fourierCoeffOn_oddReflect_neg_natSucc {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (n : ℕ) :
    fourierCoeffOn (by linarith : -L < L) (oddReflect L f) (-(n + 1 : ℕ)) =
      (Complex.I / 2) * fourierSineCoeff L f (n + 1) :=
  MeasureTheory.fourierCoeffOn_oddReflect_neg_natSucc hL hf n

/-! ### Parseval's Identity and Completeness for Fourier-Sine Series -/

/-- Parseval's identity (as `HasSum`) for the Fourier-sine coefficients of `f ∈ L²(0, L)`. -/
theorem hasSum_sq_fourierSineCoeff {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    HasSum (fun n : ℕ ↦ ‖fourierSineCoeff L f (n + 1)‖ ^ 2)
      ((2 / L) * ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2) :=
  MeasureTheory.hasSum_sq_fourierSineCoeff hL hf

/-- Parseval's identity (as `tsum`) for the Fourier-sine coefficients of `f ∈ L²(0, L)`. -/
theorem tsum_sq_fourierSineCoeff {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    ∑' n : ℕ, ‖fourierSineCoeff L f (n + 1)‖ ^ 2 = (2 / L) * ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2 :=
  MeasureTheory.tsum_sq_fourierSineCoeff hL hf

/-- Square-summability of the Fourier-sine coefficients of `f ∈ L²(0, L)`. -/
theorem summable_norm_sq_fourierSineCoeff {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    Summable (fun n : ℕ ↦ ‖fourierSineCoeff L f (n + 1)‖ ^ 2) :=
  MeasureTheory.summable_norm_sq_fourierSineCoeff hL hf

/-- Individual `L²` bound `‖q_{n+1}‖^2 ≤ (2 / L) * ∫_0^L ‖f x‖^2 dx` on each Fourier-sine
coefficient. -/
theorem norm_fourierSineCoeff_sq_le {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (n : ℕ) :
    ‖fourierSineCoeff L f (n + 1)‖ ^ 2 ≤ (2 / L) * ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2 :=
  MeasureTheory.norm_fourierSineCoeff_sq_le hL hf n

/-- Weighted `ℓ¹` summability `∑' n, ‖q_{n+1}‖ / (n + 1) < ∞` for `f ∈ L²(0, L)`. -/
theorem summable_norm_fourierSineCoeff_div {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    Summable (fun n : ℕ ↦ ‖fourierSineCoeff L f (n + 1)‖ / (n + 1 : ℝ)) :=
  MeasureTheory.summable_norm_fourierSineCoeff_div hL hf

/-- Completeness of the Fourier-sine system in `L²(0, L)` (Lemma 3.3, second claim): if every
Fourier-sine coefficient `fourierSineCoeff L f (n + 1)` vanishes, then `f = 0` almost everywhere
on `(0, L]`. -/
theorem ae_eq_zero_of_fourierSineCoeff_eq_zero {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L)))
    (hzero : ∀ n : ℕ, fourierSineCoeff L f (n + 1) = 0) :
    f =ᵐ[volume.restrict (Ioc 0 L)] 0 :=
  MeasureTheory.ae_eq_zero_of_fourierSineCoeff_eq_zero hL hf hzero

/-- Completeness of the Fourier-sine system in `L²(0, L)` indexed by `ℤ`: if
`fourierSineTransform L f n = 0` for all `n : ℤ`, then `f = 0` almost everywhere on `(0, L]`. -/
theorem ae_eq_zero_of_fourierSineTransform_int_eq_zero {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L)))
    (hzero : ∀ n : ℤ, fourierSineTransform L f n = 0) :
    f =ᵐ[volume.restrict (Ioc 0 L)] 0 :=
  MeasureTheory.ae_eq_zero_of_fourierSineTransform_int_eq_zero hL hf hzero

/-- Pointwise completeness of the Fourier-sine system for functions continuous on `[0, L]`: if `f`
is continuous on `[0, L]` and `fourierSineCoeff L f (n + 1) = 0` for all `n : ℕ`, then `f x = 0`
for every `x ∈ [0, L]`. -/
theorem eq_zero_on_Icc_of_continuousOn_of_fourierSineCoeff_eq_zero {L : ℝ} (hL : 0 < L)
    {f : ℝ → ℂ} (hcont : ContinuousOn f (Set.Icc 0 L))
    (hzero : ∀ n : ℕ, fourierSineCoeff L f (n + 1) = 0) :
    ∀ x ∈ Set.Icc 0 L, f x = 0 := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc 0 L)) := ⟨by simp⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have haesm : AEStronglyMeasurable f (volume.restrict (Ioc 0 L)) :=
    (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hf : MemLp f 2 (volume.restrict (Ioc 0 L)) := by
    refine MemLp.of_bound haesm M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x (Ioc_subset_Icc_self hx)
  have hae : f =ᵐ[volume.restrict (Ioc 0 L)] 0 :=
    ae_eq_zero_of_fourierSineCoeff_eq_zero hL hf hzero
  rw [restrict_Ioc_eq_restrict_Icc] at hae
  exact Measure.eqOn_Icc_of_ae_eq volume hL.ne hae hcont continuous_zero.continuousOn

/-! ### Polarized Parseval Identity and Cardinal-Sine Expansion (Lemma 3.3) -/

/-- Polarized Parseval identity on `(0, L)`: for `f₁, f₂ ∈ L²(0, L)`,
`∑' n, conj (fourierSineCoeff L f₁ (n + 1)) * fourierSineCoeff L f₂ (n + 1) =
  (2 / L) * ∫ x in (0)..L, conj (f₁ x) * f₂ x`. -/
theorem tsum_conj_mul_fourierSineCoeff {L : ℝ} (hL : 0 < L) {f₁ f₂ : ℝ → ℂ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioc 0 L)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioc 0 L))) :
    ∑' n : ℕ, conj (fourierSineCoeff L f₁ (n + 1)) * fourierSineCoeff L f₂ (n + 1) =
      (2 / (L : ℂ)) * ∫ x in (0 : ℝ)..L, conj (f₁ x) * f₂ x :=
  MeasureTheory.tsum_conj_mul_fourierSineCoeff hL hf₁ hf₂

/-- Cardinal-sine expansion of the finite Fourier-sine transform on `(0, L)` (Lemma 3.3, first
identity): for `f ∈ L²(0, L)` and `z ∈ ℂ` away from the poles `±nπ / L`,
`∫_0^L f(x) sin(z(L - x)) dx = sin(z L) ∑' n, (-1)^{n+1} ((n+1)π / L) q_{n+1} /
(z^2 - ((n+1)π / L)^2)`. -/
theorem integral_mul_sin_sub_eq_tsum {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (z : ℂ)
    (hz : ∀ n : ℕ, z ^ 2 ≠ (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2) :
    ∫ x in (0 : ℝ)..L, f x * Complex.sin (z * (L - x)) =
      Complex.sin (z * L) * ∑' n : ℕ,
        ((-1 : ℂ) ^ (n + 1) * (((n + 1 : ℕ) : ℂ) * Real.pi / L) *
          fourierSineCoeff L f (n + 1)) /
          (z ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2) :=
  MeasureTheory.integral_mul_sin_sub_eq_tsum hL hf z hz

/-- Change-of-variables form of Lemma 3.3 on `(0, π)`:
`(L / π) ∫_0^π f((L / π)(π - y)) sin((z * L / π) y) dy = ∫_0^L f(x) sin(z(L - x)) dx`. -/
theorem integral_rescaled_sin_eq_tsum {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (z : ℂ)
    (hz : ∀ n : ℕ, z ^ 2 ≠ (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2) :
    ((L / Real.pi : ℝ) : ℂ) *
        ∫ y in (0 : ℝ)..Real.pi,
          f ((L / Real.pi) * (Real.pi - y)) * Complex.sin ((z * L / Real.pi) * y) =
      Complex.sin (z * L) * ∑' n : ℕ,
        ((-1 : ℂ) ^ (n + 1) * (((n + 1 : ℕ) : ℂ) * Real.pi / L) *
          fourierSineCoeff L f (n + 1)) /
          (z ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2) :=
  MeasureTheory.integral_rescaled_sin_eq_tsum hL hf z hz

end

end Papers.arxiv_2506_22322
