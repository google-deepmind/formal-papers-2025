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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2505_22301.CorrelatorDefs
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Two-Time Critical Auto-Correlator, Ageing Scaling Form, and Appell `F₁` Representation

Formalizes Section 3.1 (lines 534–575) of Malte Henkel and Stoimen Stoimenov, *Critical ageing
correlators from Schrödinger-invariance* (`arXiv:2505.22301v2`), under standard Lean axioms:

1. **Gaussian variable change and reduced kernel `Ψ`**: deriving the single-variable temporal
   integral representation of the two-time auto-correlator `C(t, s) = C(t, s; 0)` with reduced
   spatial kernel `psiKernel` (`Ψ`).
2. **Ageing scaling form (`3.4`) and exponents (`exposants`, `gl:lambda`)**: substituting `t = y s`
   and `u = s w` to obtain `s^{-b} f_C(y)` with `b = -2ξ + 2δ + 2δ̃₂ - 2ξ̃₂ - 1 - d/2`,
   proving large-`y` asymptotics `y^{2δ - ξ} f_C(y) → T Ψ(1) B(2ξ̃₂ + 1, d/2 - 2δ̃₂ + 1)` via
   dominated convergence, and inferring `λ_C / 2 = 2δ - ξ = λ_R / 2` (`λ_C = λ_R`).
3. **Power-law ansatz and Appell `F₁` formula (`gl:autoC`)**: evaluating `C(y s, s)` in terms of
   `Hypergeometric.appellF1` when `Ψ(Y) = Ψ_∞ Y^ν` on `(0, 1)`, together with a genuine Gaussian
   constant-kernel non-vacuity witness.

## Main declarations

* `Papers.arxiv_2505_22301.psiKernel`: reduced spatial Gaussian-weighted kernel `Ψ(Y)`.
* `Papers.arxiv_2505_22301.twoTimeAutoExponentB`: auto-correlator ageing exponent `b`.
* `Papers.arxiv_2505_22301.corrGen_auto_eq_integral_psiKernel`: two-time auto-correlator
  reduction to `psiKernel`.
* `Papers.arxiv_2505_22301.twoTimeAutoScalingFn`,
  `Papers.arxiv_2505_22301.corrGen_auto_eq_scalingForm`,
  `Papers.arxiv_2505_22301.corrGen_auto_eq_ageingCorrelatorScalingForm`: ageing scaling form
  `C(y s, s) = s^{-b} f_C(y)` (`3.4`).
* `Papers.arxiv_2505_22301.twoTimeAutoScalingFn_tendsto_asymptotic`,
  `Papers.arxiv_2505_22301.twoTimeAutoScalingFn_lambdaC_eq_lambdaR`: large-`y` asymptotics and
  exponent equality `λ_C = λ_R` (`exposants`, `gl:lambda`).
* `Papers.arxiv_2505_22301.twoTimePowerLawCInf`,
  `Papers.arxiv_2505_22301.twoTimeAutoCorrelator_eq_appellF1`: explicit Appell `F₁`
  representation (`gl:autoC`).
* `Papers.arxiv_2505_22301.psiKernel_const`,
  `Papers.arxiv_2505_22301.psiKernel_const_nonvacuity`: Gaussian integral evaluation and joint
  satisfiability witness.

## Source correspondence

* `stoimenov15-correlateur-arxiv.tex`:
  - Section 3.1, lines 536–541: `psiKernel`, `corrGen_auto_eq_integral_psiKernel`.
  - Section 3.1, Equation `3.4` (lines 542–548): `twoTimeAutoScalingFn`,
    `corrGen_auto_eq_scalingForm`, `corrGen_auto_eq_ageingCorrelatorScalingForm`.
  - Section 3.1, Equations `exposants` and `gl:lambda` (lines 549–559):
    `twoTimeAutoExponentB`, `twoTimeAutoScalingFn_tendsto_asymptotic`,
    `twoTimeAutoScalingFn_lambdaC_eq_lambdaR`.
  - Section 3.1, Equation `gl:autoC` (lines 561–574): `twoTimePowerLawCInf`,
    `twoTimeAutoCorrelator_eq_appellF1`.

## Formalization Notes

None in Section 3.1 (lines 534–575).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22301

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Pointwise

/-! ### Reduced spatial kernel `Ψ` and variable change in `corrGen` -/

/-- Reduced Gaussian-weighted spatial kernel
`Ψ(Y) = ∫_{ℝ^d} exp(-(M/2) ‖P‖^2) Φ(‖P‖^2 Y) dP`. -/
def psiKernel {d : ℕ} (M : ℝ) (Φ : ℝ → ℝ) (Y : ℝ) : ℝ :=
  ∫ P : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * ‖P‖ ^ 2) * Φ (‖P‖ ^ 2 * Y)

theorem psiKernel_def {d : ℕ} (M : ℝ) (Φ : ℝ → ℝ) :
    psiKernel (d := d) M Φ = fun Y ↦
      ∫ P : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * ‖P‖ ^ 2) * Φ (‖P‖ ^ 2 * Y) := by
  funext Y; rfl

@[simp]
theorem psiKernel_apply {d : ℕ} (M : ℝ) (Φ : ℝ → ℝ) (Y : ℝ) :
    psiKernel (d := d) M Φ Y =
      ∫ P : EuclideanSpace ℝ (Fin d), Real.exp (-(M / 2) * ‖P‖ ^ 2) * Φ (‖P‖ ^ 2 * Y) := by
  rfl

/-- Auto-correlator ageing exponent `b = -2ξ + 2δ + 2δ̃₂ - 2ξ̃₂ - 1 - d/2`. -/
def twoTimeAutoExponentB (d : ℕ) (ξ δ δTilde₂ ξTilde₂ : ℝ) : ℝ :=
  -2 * ξ + 2 * δ + 2 * δTilde₂ - 2 * ξTilde₂ - 1 - (d : ℝ) / 2

theorem twoTimeAutoExponentB_def (d : ℕ) :
    twoTimeAutoExponentB d = fun ξ δ δTilde₂ ξTilde₂ ↦
      -2 * ξ + 2 * δ + 2 * δTilde₂ - 2 * ξTilde₂ - 1 - (d : ℝ) / 2 := by
  funext ξ δ δTilde₂ ξTilde₂; rfl

@[simp]
theorem twoTimeAutoExponentB_apply (d : ℕ) (ξ δ δTilde₂ ξTilde₂ : ℝ) :
    twoTimeAutoExponentB d ξ δ δTilde₂ ξTilde₂ =
      -2 * ξ + 2 * δ + 2 * δTilde₂ - 2 * ξTilde₂ - 1 - (d : ℝ) / 2 := by
  rfl

private lemma corrGenIntegrand_auto_smul {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ)
    {t s u : ℝ} (hst : s < t) (hus : u < s) (P : EuclideanSpace ℝ (Fin d)) :
    let c : ℝ := Real.sqrt ((t - u) * (s - u) / (t + s - 2 * u))
    corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s 0 0 u (c • P) =
      (T * (t * s) ^ ξ * (t - s) ^ (-2 * (δ - δTilde₂)) *
        (u ^ (2 * ξTilde₂) * (t - u) ^ (-2 * δTilde₂) * (s - u) ^ (-2 * δTilde₂))) *
      (Real.exp (-(M / 2) * ‖P‖ ^ 2) * Φ (‖P‖ ^ 2 * ((t - s) / (t + s - 2 * u)))) := by
  intro c
  have hts : 0 < t - s := sub_pos.mpr hst
  have hsu : 0 < s - u := sub_pos.mpr hus
  have htu : 0 < t - u := sub_pos.mpr (lt_trans hus hst)
  have htsu : 0 < t + s - 2 * u := by linarith
  have hc2 : c ^ 2 = (t - u) * (s - u) / (t + s - 2 * u) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg htu.le hsu.le) htsu.le)
  have hnorm_smul : ‖-(c • P)‖ ^ 2 = c ^ 2 * ‖P‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hr1 : ‖(0 : EuclideanSpace ℝ (Fin d)) + 0 - c • P‖ ^ 2 = c ^ 2 * ‖P‖ ^ 2 := by
    simpa [add_zero, zero_sub] using hnorm_smul
  have hr2 : ‖(0 : EuclideanSpace ℝ (Fin d)) - c • P‖ ^ 2 = c ^ 2 * ‖P‖ ^ 2 := by
    simpa [zero_sub] using hnorm_smul
  have hexp_arg : -(M / 2) * (‖(0 : EuclideanSpace ℝ (Fin d)) + 0 - c • P‖ ^ 2 / (t - u)) -
        (M / 2) * (‖(0 : EuclideanSpace ℝ (Fin d)) - c • P‖ ^ 2 / (s - u)) =
      -(M / 2) * ‖P‖ ^ 2 := by
    rw [hr1, hr2, hc2]
    field_simp [htu.ne', hsu.ne', htsu.ne']
    ring
  have hinv_vec : (s - u) • ((0 : EuclideanSpace ℝ (Fin d)) + 0 - c • P) -
        (t - u) • ((0 : EuclideanSpace ℝ (Fin d)) - c • P) =
      ((t - s) * c) • P := by
    module
  have hinv : threePointSchrodingerInv t s u (0 + 0) 0 (c • P) =
      ‖P‖ ^ 2 * ((t - s) / (t + s - 2 * u)) := by
    rw [threePointSchrodingerInv_apply, hinv_vec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      mul_pow, hc2]
    field_simp [hts.ne', htu.ne', hsu.ne', htsu.ne']
  rw [corrGenIntegrand_apply, heaviside_pos htu, heaviside_pos hsu, mul_one, mul_one,
    hexp_arg, hinv]
  ring

/-- Reduction of the two-time auto-correlator `C(t, s; 0)` (`s < t`) to a single temporal
integral over `(0, s)` weighted by `psiKernel`. -/
theorem corrGen_auto_eq_integral_psiKernel {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ)
    {t s : ℝ} (hst : s < t) (r₀ : EuclideanSpace ℝ (Fin d)) :
    corrGen T ξ ξTilde₂ M δ δTilde₂ Φ t s 0 r₀ =
      T * (t * s) ^ ξ * (t - s) ^ (-2 * (δ - δTilde₂)) *
        ∫ u in Set.Ioo (0 : ℝ) s,
          u ^ (2 * ξTilde₂) * (t - u) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (s - u) ^ ((d : ℝ) / 2 - 2 * δTilde₂) * (t + s - 2 * u) ^ (-(d : ℝ) / 2) *
            psiKernel (d := d) M Φ ((t - s) / (t + s - 2 * u)) := by
  rw [corrGen_spatialTranslationInvariance, corrGen_eq_Ioo]
  have h_inner : ∀ u ∈ Set.Ioo (0 : ℝ) s,
      (∫ R : EuclideanSpace ℝ (Fin d),
        corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s 0 0 u R) =
      (T * (t * s) ^ ξ * (t - s) ^ (-2 * (δ - δTilde₂))) *
        (u ^ (2 * ξTilde₂) * (t - u) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          (s - u) ^ ((d : ℝ) / 2 - 2 * δTilde₂) * (t + s - 2 * u) ^ (-(d : ℝ) / 2) *
          psiKernel (d := d) M Φ ((t - s) / (t + s - 2 * u))) := by
    intro u hu
    have htu : 0 < t - u := sub_pos.mpr (lt_trans hu.2 hst)
    have hsu : 0 < s - u := sub_pos.mpr hu.2
    have htsu : 0 < t + s - 2 * u := by linarith
    let c : ℝ := Real.sqrt ((t - u) * (s - u) / (t + s - 2 * u))
    have hc : 0 < c := Real.sqrt_pos.mpr (div_pos (mul_pos htu hsu) htsu)
    have hsub := MeasureTheory.Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun R ↦ corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s 0 0 u R) c (hR := hc.le)
    rw [finrank_euclideanSpace_fin] at hsub
    have hR_eq : (∫ R : EuclideanSpace ℝ (Fin d),
          corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s 0 0 u R) =
        c ^ d * ∫ P : EuclideanSpace ℝ (Fin d),
          corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s 0 0 u (c • P) := by
      have hmul := congrArg (fun x ↦ c ^ d * x) hsub
      rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hc.ne'), one_mul] at hmul
      exact hmul.symm
    have hpt : (∫ P : EuclideanSpace ℝ (Fin d),
          corrGenIntegrand T ξ ξTilde₂ M δ δTilde₂ Φ t s 0 0 u (c • P)) =
        (T * (t * s) ^ ξ * (t - s) ^ (-2 * (δ - δTilde₂)) *
          (u ^ (2 * ξTilde₂) * (t - u) ^ (-2 * δTilde₂) * (s - u) ^ (-2 * δTilde₂))) *
        psiKernel (d := d) M Φ ((t - s) / (t + s - 2 * u)) := by
      rw [psiKernel_apply, ← integral_const_mul]
      congr 1
      funext P
      exact corrGenIntegrand_auto_smul T ξ ξTilde₂ M δ δTilde₂ Φ hst hu.2 P
    have hcd : c ^ d = (t - u) ^ ((d : ℝ) / 2) * (s - u) ^ ((d : ℝ) / 2) *
        (t + s - 2 * u) ^ (-(d : ℝ) / 2) := by
      dsimp only [c]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (div_nonneg (mul_nonneg htu.le hsu.le) htsu.le),
        show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 from by ring,
        Real.div_rpow (mul_nonneg htu.le hsu.le) htsu.le, Real.mul_rpow htu.le hsu.le,
        div_eq_mul_inv, ← Real.rpow_neg htsu.le, neg_div]
    have htu_pow : (t - u) ^ ((d : ℝ) / 2) * (t - u) ^ (-2 * δTilde₂) =
        (t - u) ^ ((d : ℝ) / 2 - 2 * δTilde₂) := by
      rw [← Real.rpow_add htu]; congr 1; ring
    have hsu_pow : (s - u) ^ ((d : ℝ) / 2) * (s - u) ^ (-2 * δTilde₂) =
        (s - u) ^ ((d : ℝ) / 2 - 2 * δTilde₂) := by
      rw [← Real.rpow_add hsu]; congr 1; ring
    rw [hR_eq, hpt, hcd]
    linear_combination
      (T * (t * s) ^ ξ * (t - s) ^ (-2 * (δ - δTilde₂)) * u ^ (2 * ξTilde₂) *
        (t + s - 2 * u) ^ (-(d : ℝ) / 2) * psiKernel (d := d) M Φ ((t - s) / (t + s - 2 * u)) *
        (s - u) ^ ((d : ℝ) / 2) * (s - u) ^ (-2 * δTilde₂)) * htu_pow +
      (T * (t * s) ^ ξ * (t - s) ^ (-2 * (δ - δTilde₂)) * u ^ (2 * ξTilde₂) *
        (t - u) ^ ((d : ℝ) / 2 - 2 * δTilde₂) * (t + s - 2 * u) ^ (-(d : ℝ) / 2) *
        psiKernel (d := d) M Φ ((t - s) / (t + s - 2 * u))) * hsu_pow
  rw [setIntegral_congr_fun measurableSet_Ioo h_inner, integral_const_mul]

/-! ### Ageing scaling form and large-`y` asymptotics (`3.4`, `exposants`, `gl:lambda`) -/

/-- Two-time auto-correlator ageing scaling function `f_C(y)` (`3.4`). -/
def twoTimeAutoScalingFn {d : ℕ} (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  T * y ^ ((d : ℝ) / 2 + ξ - 2 * δTilde₂) * (y - 1) ^ (-2 * (δ - δTilde₂)) *
    (y + 1) ^ (-(d : ℝ) / 2) *
    ∫ w in Set.Ioo (0 : ℝ) 1,
      w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
        (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
        (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) *
        psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w))

theorem twoTimeAutoScalingFn_def {d : ℕ} (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ) :
    twoTimeAutoScalingFn (d := d) T ξ ξTilde₂ M δ δTilde₂ Φ = fun y ↦
      T * y ^ ((d : ℝ) / 2 + ξ - 2 * δTilde₂) * (y - 1) ^ (-2 * (δ - δTilde₂)) *
        (y + 1) ^ (-(d : ℝ) / 2) *
        ∫ w in Set.Ioo (0 : ℝ) 1,
          w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) *
            psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w)) := by
  funext y; rfl

@[simp]
theorem twoTimeAutoScalingFn_apply {d : ℕ} (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ) (y : ℝ) :
    twoTimeAutoScalingFn (d := d) T ξ ξTilde₂ M δ δTilde₂ Φ y =
      T * y ^ ((d : ℝ) / 2 + ξ - 2 * δTilde₂) * (y - 1) ^ (-2 * (δ - δTilde₂)) *
        (y + 1) ^ (-(d : ℝ) / 2) *
        ∫ w in Set.Ioo (0 : ℝ) 1,
          w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) *
            psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w)) := by
  rfl

private lemma smul_Ioo_zero_one {s : ℝ} (hs : 0 < s) :
    s • Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) s := by
  ext u
  rw [mem_smul_set_iff_inv_smul_mem₀ hs.ne']
  simp only [smul_eq_mul, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩
  · refine ⟨?_, ?_⟩
    · have hpos := mul_pos hs h1
      rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at hpos
    · calc u = s * (s⁻¹ * u) := by field_simp [hs.ne']
        _ < s * 1 := mul_lt_mul_of_pos_left h2 hs
        _ = s := mul_one s
  · refine ⟨mul_pos (inv_pos.mpr hs) h1, ?_⟩
    calc s⁻¹ * u < s⁻¹ * s := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hs)
      _ = 1 := inv_mul_cancel₀ hs.ne'

/-- Ageing scaling representation `C(y s, s; 0) = s^{-b} f_C(y)` for `0 < s` and `1 < y`. -/
theorem corrGen_auto_eq_scalingForm {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ)
    {s y : ℝ} (hs : 0 < s) (hy : 1 < y) (r₀ : EuclideanSpace ℝ (Fin d)) :
    corrGen T ξ ξTilde₂ M δ δTilde₂ Φ (y * s) s 0 r₀ =
      s ^ (-twoTimeAutoExponentB d ξ δ δTilde₂ ξTilde₂) *
        twoTimeAutoScalingFn (d := d) T ξ ξTilde₂ M δ δTilde₂ Φ y := by
  have hy0 : 0 < y := lt_trans zero_lt_one hy
  have hy1 : 0 < y - 1 := sub_pos.mpr hy
  have hy_add : 0 < y + 1 := by linarith
  have hst : s < y * s := by nlinarith
  rw [corrGen_auto_eq_integral_psiKernel T ξ ξTilde₂ M δ δTilde₂ Φ hst r₀]
  let G : ℝ → ℝ := fun u ↦
    u ^ (2 * ξTilde₂) * (y * s - u) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
      (s - u) ^ ((d : ℝ) / 2 - 2 * δTilde₂) * (y * s + s - 2 * u) ^ (-(d : ℝ) / 2) *
      psiKernel (d := d) M Φ ((y * s - s) / (y * s + s - 2 * u))
  have hsub := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
    (μ := (volume : Measure ℝ)) G (Set.Ioo (0 : ℝ) 1) hs
  rw [Module.finrank_self, pow_one, smul_Ioo_zero_one hs] at hsub
  have h_u_eq : (∫ u in Set.Ioo (0 : ℝ) s, G u) = s * ∫ w in Set.Ioo (0 : ℝ) 1, G (s * w) := by
    have hmul := congrArg (fun x ↦ s * x) hsub
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at hmul
    exact hmul.symm
  have hG_integrand : ∀ w ∈ Set.Ioo (0 : ℝ) 1, G (s * w) =
      (s ^ (2 * ξTilde₂ + 2 * ((d : ℝ) / 2 - 2 * δTilde₂) + -(d : ℝ) / 2) *
        y ^ ((d : ℝ) / 2 - 2 * δTilde₂) * (y + 1) ^ (-(d : ℝ) / 2)) *
      (w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
        (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
        (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) *
        psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w))) := by
    intro w hw
    have h1w : 0 < 1 - w := sub_pos.mpr hw.2
    have hyw : 0 < 1 - y⁻¹ * w := by
      have : y⁻¹ * w < 1 := by
        calc y⁻¹ * w < y⁻¹ * 1 := mul_lt_mul_of_pos_left hw.2 (inv_pos.mpr hy0)
          _ = y⁻¹ := mul_one _
          _ < 1 := inv_lt_one_of_one_lt₀ hy
      linarith
    have hy2w : 0 < 1 - 2 / (y + 1) * w := by
      have h2y : 2 / (y + 1) < 1 := (div_lt_one hy_add).mpr (by linarith)
      have hnonneg : 0 ≤ 2 / (y + 1) := div_nonneg zero_le_two hy_add.le
      nlinarith [hw.1, hw.2]
    have hp1 : (s * w) ^ (2 * ξTilde₂) = s ^ (2 * ξTilde₂) * w ^ (2 * ξTilde₂) :=
      Real.mul_rpow hs.le hw.1.le
    have hp2 : (y * s - s * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) =
        s ^ ((d : ℝ) / 2 - 2 * δTilde₂) * y ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) := by
      rw [show y * s - s * w = (s * y) * (1 - y⁻¹ * w) from by
        field_simp [hy0.ne'],
        Real.mul_rpow (mul_pos hs hy0).le hyw.le, Real.mul_rpow hs.le hy0.le]
    have hp3 : (s - s * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) =
        s ^ ((d : ℝ) / 2 - 2 * δTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) := by
      rw [show s - s * w = s * (1 - w) from by ring, Real.mul_rpow hs.le h1w.le]
    have hp4 : (y * s + s - 2 * (s * w)) ^ (-(d : ℝ) / 2) =
        s ^ (-(d : ℝ) / 2) * (y + 1) ^ (-(d : ℝ) / 2) *
          (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) := by
      rw [show y * s + s - 2 * (s * w) = (s * (y + 1)) * (1 - 2 / (y + 1) * w) from by
        field_simp [hy_add.ne'],
        Real.mul_rpow (mul_pos hs hy_add).le hy2w.le, Real.mul_rpow hs.le hy_add.le]
    have harg : (y * s - s) / (y * s + s - 2 * (s * w)) = (y - 1) / (y + 1 - 2 * w) := by
      field_simp [hs.ne']
    have hspow : s ^ (2 * ξTilde₂) * s ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          s ^ ((d : ℝ) / 2 - 2 * δTilde₂) * s ^ (-(d : ℝ) / 2) =
        s ^ (2 * ξTilde₂ + 2 * ((d : ℝ) / 2 - 2 * δTilde₂) + -(d : ℝ) / 2) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1; ring
    dsimp only [G]
    rw [hp1, hp2, hp3, hp4, harg]
    calc
      s ^ (2 * ξTilde₂) * w ^ (2 * ξTilde₂) *
          (s ^ ((d : ℝ) / 2 - 2 * δTilde₂) * y ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂)) *
          (s ^ ((d : ℝ) / 2 - 2 * δTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂)) *
          (s ^ (-(d : ℝ) / 2) * (y + 1) ^ (-(d : ℝ) / 2) *
            (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2)) *
          psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w))
        = (s ^ (2 * ξTilde₂) * s ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            s ^ ((d : ℝ) / 2 - 2 * δTilde₂) * s ^ (-(d : ℝ) / 2)) *
            (y ^ ((d : ℝ) / 2 - 2 * δTilde₂) * (y + 1) ^ (-(d : ℝ) / 2) *
              (w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
                (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
                (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) *
                psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w)))) := by ring
      _ = _ := by rw [hspow]; ring
  have hpre1 : (y * s * s) ^ ξ = s ^ (2 * ξ) * y ^ ξ := by
    rw [show y * s * s = s ^ 2 * y from by ring,
      Real.mul_rpow (sq_nonneg s) hy0.le, ← Real.rpow_natCast s 2,
      ← Real.rpow_mul hs.le, Nat.cast_ofNat, mul_comm (2 : ℝ) ξ]
  have hpre2 : (y * s - s) ^ (-2 * (δ - δTilde₂)) =
      s ^ (-2 * (δ - δTilde₂)) * (y - 1) ^ (-2 * (δ - δTilde₂)) := by
    rw [show y * s - s = s * (y - 1) from by ring, Real.mul_rpow hs.le hy1.le]
  have hpow_s : s ^ (2 * ξ) * s ^ (-2 * (δ - δTilde₂)) * s *
        s ^ (2 * ξTilde₂ + 2 * ((d : ℝ) / 2 - 2 * δTilde₂) + -(d : ℝ) / 2) =
      s ^ (-twoTimeAutoExponentB d ξ δ δTilde₂ ξTilde₂) := by
    conv_lhs => lhs; rhs; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 1; rw [twoTimeAutoExponentB_apply]; ring
  have hpow_y : y ^ ξ * y ^ ((d : ℝ) / 2 - 2 * δTilde₂) = y ^ ((d : ℝ) / 2 + ξ - 2 * δTilde₂) := by
    rw [← Real.rpow_add hy0]
    congr 1; ring
  change T * (y * s * s) ^ ξ * (y * s - s) ^ (-2 * (δ - δTilde₂)) *
      (∫ u in Set.Ioo (0 : ℝ) s, G u) = _
  rw [h_u_eq, setIntegral_congr_fun measurableSet_Ioo hG_integrand, integral_const_mul,
    hpre1, hpre2, twoTimeAutoScalingFn_apply]
  calc
    T * (s ^ (2 * ξ) * y ^ ξ) *
        (s ^ (-2 * (δ - δTilde₂)) * (y - 1) ^ (-2 * (δ - δTilde₂))) *
        (s * ((s ^ (2 * ξTilde₂ + 2 * ((d : ℝ) / 2 - 2 * δTilde₂) + -(d : ℝ) / 2) *
            y ^ ((d : ℝ) / 2 - 2 * δTilde₂) * (y + 1) ^ (-(d : ℝ) / 2)) *
          ∫ w in Set.Ioo (0 : ℝ) 1, _))
      = (s ^ (2 * ξ) * s ^ (-2 * (δ - δTilde₂)) * s *
            s ^ (2 * ξTilde₂ + 2 * ((d : ℝ) / 2 - 2 * δTilde₂) + -(d : ℝ) / 2)) *
          (T * (y ^ ξ * y ^ ((d : ℝ) / 2 - 2 * δTilde₂)) *
            (y - 1) ^ (-2 * (δ - δTilde₂)) * (y + 1) ^ (-(d : ℝ) / 2) *
            ∫ w in Set.Ioo (0 : ℝ) 1, _) := by ring
    _ = _ := by rw [hpow_s, hpow_y]

/-- Identification of `corrGen` at `r = 0` with `ageingCorrelatorScalingForm` at `z = 2`
(`gl:2`). -/
theorem corrGen_auto_eq_ageingCorrelatorScalingForm {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ)
    {s y : ℝ} (hs : 0 < s) (hy : 1 < y) (r₀ : EuclideanSpace ℝ (Fin d)) :
    corrGen T ξ ξTilde₂ M δ δTilde₂ Φ (y * s) s 0 r₀ =
      ageingCorrelatorScalingForm (d := d) 2 (twoTimeAutoExponentB d ξ δ δTilde₂ ξTilde₂)
        (fun u _ ↦ twoTimeAutoScalingFn (d := d) T ξ ξTilde₂ M δ δTilde₂ Φ u) (y * s) s 0 := by
  rw [corrGen_auto_eq_scalingForm T ξ ξTilde₂ M δ δTilde₂ Φ hs hy r₀,
    ageingCorrelatorScalingForm_apply, mul_div_cancel_right₀ y hs.ne']

private lemma psiKernel_eq_sqrt_scale {d : ℕ} (M : ℝ) (Φ : ℝ → ℝ) {Y : ℝ} (hY : 0 < Y) :
    psiKernel (d := d) M Φ Y = (Real.sqrt Y ^ d)⁻¹ *
      ∫ Q : EuclideanSpace ℝ (Fin d), Real.exp (-(M / (2 * Y)) * ‖Q‖ ^ 2) * Φ (‖Q‖ ^ 2) := by
  let r : ℝ := Real.sqrt Y
  have hr : 0 < r := Real.sqrt_pos.mpr hY
  have hr2 : r ^ 2 = Y := Real.sq_sqrt hY.le
  let H : EuclideanSpace ℝ (Fin d) → ℝ := fun Q ↦
    Real.exp (-(M / (2 * Y)) * ‖Q‖ ^ 2) * Φ (‖Q‖ ^ 2)
  have hsub := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) H r (hR := hr.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsub
  rw [psiKernel_apply, ← hsub]
  congr 1
  funext P
  have hnorm : ‖r • P‖ ^ 2 = Y * ‖P‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hr2]
  dsimp only [H]
  rw [hnorm]
  have hexp : -(M / (2 * Y)) * (Y * ‖P‖ ^ 2) = -(M / 2) * ‖P‖ ^ 2 := by
    field_simp [hY.ne']
  rw [hexp, mul_comm Y (‖P‖ ^ 2)]

private lemma measurable_gaussianParamKernel {d : ℕ} (Φ : ℝ → ℝ) :
    Measurable fun c : ℝ ↦
      ∫ Q : EuclideanSpace ℝ (Fin d), Real.exp (-c * ‖Q‖ ^ 2) * Φ (‖Q‖ ^ 2) := by
  let g : ℝ → ℝ := fun c ↦
    ∫ Q : EuclideanSpace ℝ (Fin d), Real.exp (-c * ‖Q‖ ^ 2) * Φ (‖Q‖ ^ 2)
  let base : EuclideanSpace ℝ (Fin d) → ℝ := fun Q ↦ Φ (‖Q‖ ^ 2)
  by_cases hbase : AEStronglyMeasurable base volume
  · let S : Set ℝ := {c : ℝ |
      Integrable (fun Q : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-c * ‖Q‖ ^ 2) * Φ (‖Q‖ ^ 2)) volume}
    have hS_cont : ∀ {c₀ c : ℝ}, c₀ ∈ S → c₀ < c → ContinuousAt g c := by
      intro c₀ c hc₀ hlt
      let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun c' Q ↦
        Real.exp (-c' * ‖Q‖ ^ 2) * Φ (‖Q‖ ^ 2)
      let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun Q ↦ ‖F c₀ Q‖
      have hF_meas : ∀ᶠ c' in 𝓝 c, AEStronglyMeasurable (F c') volume := by
        refine Filter.Eventually.of_forall fun c' ↦ ?_
        have hcont_exp : Continuous fun Q : EuclideanSpace ℝ (Fin d) ↦
            Real.exp (-c' * ‖Q‖ ^ 2) := by
          fun_prop
        exact hcont_exp.aestronglyMeasurable.mul hbase
      have h_bound : ∀ᶠ c' in 𝓝 c, ∀ᵐ Q ∂volume, ‖F c' Q‖ ≤ bound Q := by
        filter_upwards [isOpen_Ioi.mem_nhds hlt] with c' (hc' : c₀ < c')
        refine Filter.Eventually.of_forall fun Q ↦ ?_
        have hexp_le : Real.exp (-c' * ‖Q‖ ^ 2) ≤ Real.exp (-c₀ * ‖Q‖ ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖Q‖])
        dsimp only [F, bound]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
      have h_cont : ∀ᵐ Q ∂volume, ContinuousAt (fun c' ↦ F c' Q) c := by
        refine Filter.Eventually.of_forall fun Q ↦ ?_
        dsimp only [F]
        fun_prop
      exact MeasureTheory.continuousAt_of_dominated hF_meas h_bound hc₀.norm h_cont
    by_cases hSne : S.Nonempty
    · by_cases hBdd : BddBelow S
      · let a : ℝ := sInf S
        have hg_compl : ContinuousOn g ({a}ᶜ) := by
          refine continuousOn_of_forall_continuousAt fun c hc ↦ ?_
          rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hc) with hca | hac
          · have hev : g =ᶠ[𝓝 c] 0 := by
              filter_upwards [isOpen_Iio.mem_nhds hca] with c' (hc' : c' < a)
              have hc'_not : c' ∉ S := fun hc'S ↦ absurd (csInf_le hBdd hc'S) (not_le.mpr hc')
              exact integral_undef hc'_not
            exact continuousAt_const.congr hev.symm
          · obtain ⟨c₀, hc₀S, hc₀c⟩ := exists_lt_of_csInf_lt hSne hac
            exact hS_cont hc₀S hc₀c
        exact measurable_of_continuousOn_compl_singleton a hg_compl
      · have hg_cont : Continuous g := by
          rw [continuous_iff_continuousAt]
          intro c
          have hnot : ¬ (∀ c₀ ∈ S, c ≤ c₀) := fun h ↦ hBdd ⟨c, h⟩
          push Not at hnot
          obtain ⟨c₀, hc₀S, hc₀c⟩ := hnot
          exact hS_cont hc₀S hc₀c
        exact hg_cont.measurable
    · have hg_zero : g = 0 := by
        funext c
        have hc_not : c ∉ S := fun hcS ↦ hSne ⟨c, hcS⟩
        exact integral_undef hc_not
      change Measurable g
      rw [hg_zero]
      exact measurable_const
  · have hg_zero : g = 0 := by
      funext c
      have hnot_int : ¬ Integrable
          (fun Q : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖Q‖ ^ 2) * Φ (‖Q‖ ^ 2)) volume := by
        intro hint
        have h_prod : AEStronglyMeasurable
            (fun Q : EuclideanSpace ℝ (Fin d) ↦
              Real.exp (c * ‖Q‖ ^ 2) * (Real.exp (-c * ‖Q‖ ^ 2) * Φ (‖Q‖ ^ 2))) volume :=
          (by fun_prop : Continuous fun Q : EuclideanSpace ℝ (Fin d) ↦
            Real.exp (c * ‖Q‖ ^ 2)).aestronglyMeasurable.mul hint.aestronglyMeasurable
        have h_eq : (fun Q : EuclideanSpace ℝ (Fin d) ↦
              Real.exp (c * ‖Q‖ ^ 2) * (Real.exp (-c * ‖Q‖ ^ 2) * Φ (‖Q‖ ^ 2))) = base := by
          funext Q
          rw [← mul_assoc, ← Real.exp_add,
            show c * ‖Q‖ ^ 2 + -c * ‖Q‖ ^ 2 = 0 from by ring, Real.exp_zero, one_mul]
        exact hbase (h_eq ▸ h_prod)
      exact integral_undef hnot_int
    change Measurable g
    rw [hg_zero]
    exact measurable_const

private lemma aestronglyMeasurable_psiKernel_comp {d : ℕ} (M : ℝ) (Φ : ℝ → ℝ)
    {y : ℝ} (hy : 1 < y) :
    AEStronglyMeasurable (fun w : ℝ ↦ psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  let g : ℝ → ℝ := fun c ↦
    ∫ Q : EuclideanSpace ℝ (Fin d), Real.exp (-c * ‖Q‖ ^ 2) * Φ (‖Q‖ ^ 2)
  have hg : Measurable g := measurable_gaussianParamKernel (d := d) Φ
  let ψ₀ : ℝ → ℝ := fun Y ↦ (Real.sqrt Y ^ d)⁻¹ * g (M / (2 * Y))
  have hψ₀ : Measurable ψ₀ := by
    have hm1 : Measurable fun Y : ℝ ↦ (Real.sqrt Y ^ d)⁻¹ :=
      (Real.continuous_sqrt.measurable.pow_const d).inv
    have hm2 : Measurable fun Y : ℝ ↦ g (M / (2 * Y)) :=
      hg.comp (measurable_const.div (measurable_const.mul measurable_id))
    exact hm1.mul hm2
  have hcomp : Measurable fun w : ℝ ↦ ψ₀ ((y - 1) / (y + 1 - 2 * w)) :=
    hψ₀.comp (measurable_const.div (measurable_const.sub (measurable_const.mul measurable_id)))
  refine hcomp.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  have harg_pos : 0 < (y - 1) / (y + 1 - 2 * w) :=
    div_pos (sub_pos.mpr hy) (by linarith [hw.2])
  exact (psiKernel_eq_sqrt_scale (d := d) M Φ harg_pos).symm

/-- Large-`y` power-law asymptotics of the two-time auto-correlator scaling function (`exposants`,
`gl:lambda`), giving `y^{2δ - ξ} f_C(y) → T Ψ(1) B(2ξ̃₂ + 1, d/2 - 2δ̃₂ + 1)` as `y → ∞`. -/
theorem twoTimeAutoScalingFn_tendsto_asymptotic {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ : ℝ) (Φ : ℝ → ℝ)
    (hξ : -1 / 2 < ξTilde₂) (hδ : 2 * δTilde₂ < 1 + (d : ℝ) / 2)
    (hcont : ContinuousAt (psiKernel (d := d) M Φ) 1)
    (hbdd : ∃ CΨ, ∀ Y ∈ Set.Ioo (0 : ℝ) 1, ‖psiKernel (d := d) M Φ Y‖ ≤ CΨ) :
    Tendsto
      (fun y : ℝ ↦ y ^ (2 * δ - ξ) * twoTimeAutoScalingFn (d := d) T ξ ξTilde₂ M δ δTilde₂ Φ y)
      atTop
      (𝓝 (T * psiKernel (d := d) M Φ 1 *
        ProbabilityTheory.beta (2 * ξTilde₂ + 1) ((d : ℝ) / 2 - 2 * δTilde₂ + 1))) := by
  obtain ⟨CΨ, hCΨ⟩ := hbdd
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun y w ↦
    w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
      (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
      (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) *
      psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w))
  let fLim : ℝ → ℝ := fun w ↦
    w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) * psiKernel (d := d) M Φ 1
  let K : ℝ := max 1 ((1 / 2 : ℝ) ^ ((d : ℝ) / 2 - 2 * δTilde₂)) *
    (1 / 3 : ℝ) ^ (-(d : ℝ) / 2) * max CΨ 0
  let bound : ℝ → ℝ := fun w ↦ K * (w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂))
  have hF_meas : ∀ᶠ y in atTop, AEStronglyMeasurable (F y) μ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    have hm1 : AEStronglyMeasurable
        (fun w : ℝ ↦ w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2)) μ :=
      ((((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).mul
        ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const _)).mul
        ((measurable_const.sub
          (measurable_const.mul measurable_id)).pow_const _)).aestronglyMeasurable
    exact hm1.mul (aestronglyMeasurable_psiKernel_comp (d := d) M Φ hy)
  have h_bound : ∀ᶠ y in atTop, ∀ᵐ w ∂μ, ‖F y w‖ ≤ bound w := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with y (hy : 2 ≤ y)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have hy0 : 0 < y := by linarith
    have hw0 : 0 ≤ w := hw.1.le
    have h1w : 0 < 1 - w := sub_pos.mpr hw.2
    have h1yw_lo : (1 / 2 : ℝ) ≤ 1 - y⁻¹ * w := by
      have hyinv : y⁻¹ ≤ 1 / 2 := by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by norm_num) hy
      nlinarith [hw.1, hw.2]
    have h1yw_hi : 1 - y⁻¹ * w ≤ 1 := by
      have : 0 ≤ y⁻¹ * w := mul_nonneg (inv_nonneg.mpr hy0.le) hw0
      linarith
    have h1yw_le : (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) ≤
        max 1 ((1 / 2 : ℝ) ^ ((d : ℝ) / 2 - 2 * δTilde₂)) := by
      rcases le_total 0 ((d : ℝ) / 2 - 2 * δTilde₂) with hp | hp
      · exact (Real.rpow_le_rpow (by linarith) h1yw_hi hp).trans
          (by rw [Real.one_rpow]; exact le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) h1yw_lo hp).trans (le_max_right _ _)
    have h2yw_lo : (1 / 3 : ℝ) ≤ 1 - 2 / (y + 1) * w := by
      have hdiv : 2 / (y + 1) ≤ 2 / 3 :=
        div_le_div_of_nonneg_left zero_le_two (by norm_num) (by linarith)
      have hnn : 0 ≤ 2 / (y + 1) := by positivity
      nlinarith [hw.1, hw.2]
    have h2yw_le : (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) ≤ (1 / 3 : ℝ) ^ (-(d : ℝ) / 2) := by
      have hneg : -(d : ℝ) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) h2yw_lo hneg
    have hY_mem : (y - 1) / (y + 1 - 2 * w) ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos (by linarith) (by linarith [hw.2]), (div_lt_one (by linarith [hw.2])).mpr ?_⟩
      linarith [hw.2]
    have hpsi_le : ‖psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w))‖ ≤ max CΨ 0 :=
      (hCΨ _ hY_mem).trans (le_max_left _ _)
    have hnorm_eq : ‖F y w‖ =
        (w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂)) *
          ((1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) *
            ‖psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w))‖) := by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hw0 _), abs_of_nonneg (Real.rpow_nonneg h1w.le _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.norm_eq_abs]
      ring
    have hfac1 : 0 ≤ (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) :=
      Real.rpow_nonneg (by linarith) _
    have hfac2 : 0 ≤ (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) :=
      Real.rpow_nonneg (by linarith) _
    have hfac3 : 0 ≤ ‖psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w))‖ := norm_nonneg _
    have hprod_le : (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) *
          ‖psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w))‖ ≤ K := by
      dsimp only [K]
      gcongr
    rw [hnorm_eq]
    calc
      (w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂)) *
          ((1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) *
            ‖psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w))‖)
        ≤ (w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂)) * K :=
          mul_le_mul_of_nonneg_left hprod_le
            (mul_nonneg (Real.rpow_nonneg hw0 _) (Real.rpow_nonneg h1w.le _))
      _ = bound w := by dsimp only [bound]; ring
  have ha_pos : 0 < 2 * ξTilde₂ + 1 := by linarith
  have hb_pos : 0 < (d : ℝ) / 2 - 2 * δTilde₂ + 1 := by linarith
  have hbeta_int : IntegrableOn
      (fun w : ℝ ↦ w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂))
      (Set.Ioo (0 : ℝ) 1) volume := by
    simpa only [add_sub_cancel_right] using
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha_pos, hb_pos⟩
  have hbound_int : Integrable bound μ := hbeta_int.const_mul K
  have h_lim : ∀ᵐ w ∂μ, Tendsto (fun y ↦ F y w) atTop (𝓝 (fLim w)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have h1 : Tendsto (fun y : ℝ ↦ (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂))
        atTop (𝓝 ((1 : ℝ) ^ ((d : ℝ) / 2 - 2 * δTilde₂))) :=
      (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).tendsto.comp
        (by simpa only [zero_mul, sub_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.mul_const w))
    rw [Real.one_rpow] at h1
    have h2 : Tendsto (fun y : ℝ ↦ (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2))
        atTop (𝓝 ((1 : ℝ) ^ (-(d : ℝ) / 2))) := by
      refine (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).tendsto.comp ?_
      have hdiv0 : Tendsto (fun y : ℝ ↦ 2 / (y + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_id)
      simpa only [zero_mul, sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv0.mul_const w)
    rw [Real.one_rpow] at h2
    have harg_lim : Tendsto (fun y : ℝ ↦ (y - 1) / (y + 1 - 2 * w)) atTop (𝓝 (1 : ℝ)) := by
      have hnum : Tendsto (fun y : ℝ ↦ 1 - y⁻¹) atTop (𝓝 (1 : ℝ)) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
      have hden : Tendsto (fun y : ℝ ↦ 1 + (1 - 2 * w) * y⁻¹) atTop (𝓝 (1 : ℝ)) := by
        simpa only [mul_zero, add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul (1 - 2 * w))
      have hq : Tendsto (fun y : ℝ ↦ (1 - y⁻¹) / (1 + (1 - 2 * w) * y⁻¹)) atTop (𝓝 ((1 : ℝ) / 1)) :=
        hnum.div hden one_ne_zero
      rw [div_one] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      have hy0 : y ≠ 0 := by linarith
      field_simp [hy0]
      ring
    have h3 : Tendsto (fun y : ℝ ↦ psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w)))
        atTop (𝓝 (psiKernel (d := d) M Φ 1)) := hcont.tendsto.comp harg_lim
    have hprod := ((tendsto_const_nhds (x := w ^ (2 * ξTilde₂) *
      (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂))).mul h1).mul h2 |>.mul h3
    simpa only [F, fLim, mul_one] using hprod
  have hint_lim : Tendsto (fun y ↦ ∫ w in Set.Ioo (0 : ℝ) 1, F y w) atTop
      (𝓝 (∫ w in Set.Ioo (0 : ℝ) 1, fLim w)) :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound hbound_int h_lim
  have hfLim_val : (∫ w in Set.Ioo (0 : ℝ) 1, fLim w) =
      psiKernel (d := d) M Φ 1 *
        ProbabilityTheory.beta (2 * ξTilde₂ + 1) ((d : ℝ) / 2 - 2 * δTilde₂ + 1) := by
    dsimp only [fLim]
    rw [integral_mul_const, mul_comm _ (psiKernel (d := d) M Φ 1)]
    congr 1
    have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow ha_pos hb_pos
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hbeta
    simpa only [add_sub_cancel_right] using hbeta
  rw [hfLim_val] at hint_lim
  have h1sub : Tendsto (fun y : ℝ ↦ (1 - y⁻¹) ^ (-2 * (δ - δTilde₂))) atTop (𝓝 (1 : ℝ)) := by
    have hbase : Tendsto (fun y : ℝ ↦ 1 - y⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
    have hpow : Tendsto (fun y : ℝ ↦ (1 - y⁻¹) ^ (-2 * (δ - δTilde₂)))
        atTop (𝓝 ((1 : ℝ) ^ (-2 * (δ - δTilde₂)))) :=
      (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).tendsto.comp hbase
    rwa [Real.one_rpow] at hpow
  have h1add : Tendsto (fun y : ℝ ↦ (1 + y⁻¹) ^ (-(d : ℝ) / 2)) atTop (𝓝 (1 : ℝ)) := by
    have hbase : Tendsto (fun y : ℝ ↦ 1 + y⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
    have hpow : Tendsto (fun y : ℝ ↦ (1 + y⁻¹) ^ (-(d : ℝ) / 2))
        atTop (𝓝 ((1 : ℝ) ^ (-(d : ℝ) / 2))) :=
      (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).tendsto.comp hbase
    rwa [Real.one_rpow] at hpow
  have hfull := (((tendsto_const_nhds (x := T)).mul h1sub).mul h1add).mul hint_lim
  have hlim_simp : T * 1 * 1 * (psiKernel (d := d) M Φ 1 *
        ProbabilityTheory.beta (2 * ξTilde₂ + 1) ((d : ℝ) / 2 - 2 * δTilde₂ + 1)) =
      T * psiKernel (d := d) M Φ 1 *
        ProbabilityTheory.beta (2 * ξTilde₂ + 1) ((d : ℝ) / 2 - 2 * δTilde₂ + 1) := by ring
  rw [hlim_simp] at hfull
  refine hfull.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with y (hy : 1 < y)
  have hy0 : 0 < y := lt_trans zero_lt_one hy
  have hy_sub : 0 < 1 - y⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hy)
  have hy_add : 0 < 1 + y⁻¹ := by positivity
  have h_sub_eq : y - 1 = y * (1 - y⁻¹) := by field_simp [hy0.ne']
  have h_add_eq : y + 1 = y * (1 + y⁻¹) := by field_simp [hy0.ne']
  have hsub_pow : (y - 1) ^ (-2 * (δ - δTilde₂)) =
      y ^ (-2 * (δ - δTilde₂)) * (1 - y⁻¹) ^ (-2 * (δ - δTilde₂)) := by
    rw [h_sub_eq, Real.mul_rpow hy0.le hy_sub.le]
  have hadd_pow : (y + 1) ^ (-(d : ℝ) / 2) =
      y ^ (-(d : ℝ) / 2) * (1 + y⁻¹) ^ (-(d : ℝ) / 2) := by
    rw [h_add_eq, Real.mul_rpow hy0.le hy_add.le]
  have h_ypow : y ^ (2 * δ - ξ) * y ^ ((d : ℝ) / 2 + ξ - 2 * δTilde₂) *
      y ^ (-2 * (δ - δTilde₂)) * y ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hy0, ← Real.rpow_add hy0, ← Real.rpow_add hy0]
    simp only [show (2 * δ - ξ) + ((d : ℝ) / 2 + ξ - 2 * δTilde₂) +
      (-2 * (δ - δTilde₂)) + (-(d : ℝ) / 2) = 0 from by ring, Real.rpow_zero]
  rw [twoTimeAutoScalingFn_apply, hsub_pow, hadd_pow]
  change T * (1 - y⁻¹) ^ (-2 * (δ - δTilde₂)) * (1 + y⁻¹) ^ (-(d : ℝ) / 2) *
      (∫ w in Set.Ioo (0 : ℝ) 1, F y w) = _
  calc
    T * (1 - y⁻¹) ^ (-2 * (δ - δTilde₂)) * (1 + y⁻¹) ^ (-(d : ℝ) / 2) *
        (∫ w in Set.Ioo (0 : ℝ) 1, F y w)
      = T * (y ^ (2 * δ - ξ) * y ^ ((d : ℝ) / 2 + ξ - 2 * δTilde₂) *
            y ^ (-2 * (δ - δTilde₂)) * y ^ (-(d : ℝ) / 2)) *
          (1 - y⁻¹) ^ (-2 * (δ - δTilde₂)) * (1 + y⁻¹) ^ (-(d : ℝ) / 2) *
          (∫ w in Set.Ioo (0 : ℝ) 1, F y w) := by rw [h_ypow, mul_one]
    _ = y ^ (2 * δ - ξ) *
          (T * y ^ ((d : ℝ) / 2 + ξ - 2 * δTilde₂) *
            (y ^ (-2 * (δ - δTilde₂)) * (1 - y⁻¹) ^ (-2 * (δ - δTilde₂))) *
            (y ^ (-(d : ℝ) / 2) * (1 + y⁻¹) ^ (-(d : ℝ) / 2)) *
            ∫ w in Set.Ioo (0 : ℝ) 1, F y w) := by ring

/-- Identification of the auto-correlation exponent `λ_C / 2 = 2δ - ξ` and equality
`λ_C = λ_R` (`exposants`, `gl:lambda`) whenever `y^{λ_C/2} f_C(y) → C₀ ≠ 0`. -/
theorem twoTimeAutoScalingFn_lambdaC_eq_lambdaR {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ lambdaC lambdaR C₀ : ℝ) (Φ : ℝ → ℝ)
    (hT : T ≠ 0) (hpsi : psiKernel (d := d) M Φ 1 ≠ 0)
    (hξ : -1 / 2 < ξTilde₂) (hδ : 2 * δTilde₂ < 1 + (d : ℝ) / 2)
    (hcont : ContinuousAt (psiKernel (d := d) M Φ) 1)
    (hbdd : ∃ CΨ, ∀ Y ∈ Set.Ioo (0 : ℝ) 1, ‖psiKernel (d := d) M Φ Y‖ ≤ CΨ)
    (hC₀ : C₀ ≠ 0)
    (hlimC : Tendsto
      (fun y : ℝ ↦ y ^ (lambdaC / 2) * twoTimeAutoScalingFn (d := d) T ξ ξTilde₂ M δ δTilde₂ Φ y)
      atTop (𝓝 C₀))
    (hlamR : lambdaR / 2 = 2 * δ - ξ) :
    lambdaC / 2 = 2 * δ - ξ ∧ lambdaC = lambdaR := by
  have hlim_exp := twoTimeAutoScalingFn_tendsto_asymptotic T ξ ξTilde₂ M δ δTilde₂ Φ
    hξ hδ hcont hbdd
  let L : ℝ := T * psiKernel (d := d) M Φ 1 *
    ProbabilityTheory.beta (2 * ξTilde₂ + 1) ((d : ℝ) / 2 - 2 * δTilde₂ + 1)
  have hbeta_pos : 0 < ProbabilityTheory.beta (2 * ξTilde₂ + 1) ((d : ℝ) / 2 - 2 * δTilde₂ + 1) :=
    ProbabilityTheory.beta_pos (by linarith) (by linarith)
  have hL : L ≠ 0 := mul_ne_zero (mul_ne_zero hT hpsi) hbeta_pos.ne'
  have hdiv : Tendsto (fun y : ℝ ↦ y ^ (lambdaC / 2 - (2 * δ - ξ))) atTop (𝓝 (C₀ / L)) := by
    have hq := hlimC.div hlim_exp hL
    refine hq.congr' ?_
    have h_nz : ∀ᶠ y in atTop,
        y ^ (2 * δ - ξ) * twoTimeAutoScalingFn (d := d) T ξ ξTilde₂ M δ δTilde₂ Φ y ≠ 0 :=
      (hlim_exp.eventually_ne hL)
    filter_upwards [eventually_gt_atTop (0 : ℝ), h_nz] with y hy0 hy_nz
    have hfn_nz : twoTimeAutoScalingFn (d := d) T ξ ξTilde₂ M δ δTilde₂ Φ y ≠ 0 :=
      right_ne_zero_of_mul hy_nz
    dsimp only [Pi.div_apply]
    rw [mul_div_mul_right _ _ hfn_nz, ← Real.rpow_sub hy0]
  have h_eq : lambdaC / 2 = 2 * δ - ξ := by
    rcases lt_trichotomy (lambdaC / 2) (2 * δ - ξ) with hlt | heq | hgt
    · have h0 : Tendsto (fun y : ℝ ↦ y ^ (lambdaC / 2 - (2 * δ - ξ))) atTop (𝓝 0) := by
        refine (tendsto_rpow_atTop
          (by linarith : 0 < -(lambdaC / 2 - (2 * δ - ξ)))).inv_tendsto_atTop.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        dsimp only [Function.comp_apply, Pi.inv_apply]
        rw [← Real.rpow_neg hy.le, neg_neg]
      exact False.elim (div_ne_zero hC₀ hL (tendsto_nhds_unique hdiv h0))
    · exact heq
    · have htop : Tendsto (fun y : ℝ ↦ y ^ (lambdaC / 2 - (2 * δ - ξ))) atTop atTop :=
        tendsto_rpow_atTop (by linarith)
      exact False.elim (not_tendsto_atTop_of_tendsto_nhds hdiv htop)
  exact ⟨h_eq, by linarith⟩

/-! ### Power-law ansatz `Ψ(Y) = Ψ_∞ Y^ν` and Appell `F₁` (`gl:autoC`) -/

/-- Normalization prefactor `C_∞ = T Ψ_∞ Γ(2ξ̃₂ + 1) Γ(1 + d/2 - 2δ̃₂) / Γ(2 + d/2 + 2ξ̃₂ - 2δ̃₂)`
for the power-law ansatz (`gl:autoC`). -/
def twoTimePowerLawCInf (T Ψ_inf ξTilde₂ δTilde₂ : ℝ) (d : ℕ) : ℝ :=
  T * Ψ_inf *
    (Real.Gamma (2 * ξTilde₂ + 1) * Real.Gamma (1 + (d : ℝ) / 2 - 2 * δTilde₂) /
      Real.Gamma (2 + (d : ℝ) / 2 + 2 * ξTilde₂ - 2 * δTilde₂))

theorem twoTimePowerLawCInf_def (T Ψ_inf ξTilde₂ δTilde₂ : ℝ) :
    twoTimePowerLawCInf T Ψ_inf ξTilde₂ δTilde₂ = fun d : ℕ ↦
      T * Ψ_inf *
        (Real.Gamma (2 * ξTilde₂ + 1) * Real.Gamma (1 + (d : ℝ) / 2 - 2 * δTilde₂) /
          Real.Gamma (2 + (d : ℝ) / 2 + 2 * ξTilde₂ - 2 * δTilde₂)) := by
  funext d; rfl

@[simp]
theorem twoTimePowerLawCInf_apply (T Ψ_inf ξTilde₂ δTilde₂ : ℝ) (d : ℕ) :
    twoTimePowerLawCInf T Ψ_inf ξTilde₂ δTilde₂ d =
      T * Ψ_inf *
        (Real.Gamma (2 * ξTilde₂ + 1) * Real.Gamma (1 + (d : ℝ) / 2 - 2 * δTilde₂) /
          Real.Gamma (2 + (d : ℝ) / 2 + 2 * ξTilde₂ - 2 * δTilde₂)) := by
  rfl

/-- Appell `F₁` evaluation of the two-time auto-correlator `C(y s, s; 0)` (`gl:autoC`) under the
power-law ansatz `Ψ(Y) = Ψ_∞ Y^ν` on `(0, 1)`. -/
theorem twoTimeAutoCorrelator_eq_appellF1 {d : ℕ}
    (T ξ ξTilde₂ M δ δTilde₂ Ψ_inf ν : ℝ) (Φ : ℝ → ℝ)
    {s y : ℝ} (hs : 0 < s) (hy : 1 < y)
    (hξ : -1 / 2 < ξTilde₂) (hδ : 2 * δTilde₂ < 1 + (d : ℝ) / 2)
    (hpsi : ∀ Y ∈ Set.Ioo (0 : ℝ) 1, psiKernel (d := d) M Φ Y = Ψ_inf * Y ^ ν)
    (r₀ : EuclideanSpace ℝ (Fin d)) :
    corrGen T ξ ξTilde₂ M δ δTilde₂ Φ (y * s) s 0 r₀ =
      twoTimePowerLawCInf T Ψ_inf ξTilde₂ δTilde₂ d *
        s ^ (-twoTimeAutoExponentB d ξ δ δTilde₂ ξTilde₂) *
        y ^ (ξ + (d : ℝ) / 2 - 2 * δTilde₂) *
        (y + 1) ^ (-(d : ℝ) / 2 - ν) *
        (y - 1) ^ (-2 * (δ - δTilde₂) + ν) *
        Hypergeometric.appellF1 (2 * ξTilde₂ + 1) (2 * δTilde₂ - (d : ℝ) / 2)
          ((d : ℝ) / 2 + ν) (2 + (d : ℝ) / 2 + 2 * ξTilde₂ - 2 * δTilde₂)
          (1 / y) (2 / (y + 1)) := by
  have hy0 : 0 < y := lt_trans zero_lt_one hy
  have hy1 : 0 < y - 1 := sub_pos.mpr hy
  have hy_add : 0 < y + 1 := by linarith
  have ha : 0 < 2 * ξTilde₂ + 1 := by linarith
  have hc_sub_a : 0 < (2 + (d : ℝ) / 2 + 2 * ξTilde₂ - 2 * δTilde₂) - (2 * ξTilde₂ + 1) := by
    linarith
  have hac : 2 * ξTilde₂ + 1 < 2 + (d : ℝ) / 2 + 2 * ξTilde₂ - 2 * δTilde₂ := by linarith
  have hc_pos : 0 < 2 + (d : ℝ) / 2 + 2 * ξTilde₂ - 2 * δTilde₂ := by linarith
  have hw_abs : |1 / y| < 1 := by
    rw [abs_of_pos (div_pos one_pos hy0)]
    exact (div_lt_one hy0).mpr hy
  have hz_abs : |2 / (y + 1)| < 1 := by
    rw [abs_of_pos (div_pos two_pos hy_add)]
    exact (div_lt_one hy_add).mpr (by linarith)
  have hF1 := Hypergeometric.appellF1_eq_euler_integral (2 * δTilde₂ - (d : ℝ) / 2)
    ((d : ℝ) / 2 + ν) ha hac hw_abs hz_abs
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hF1
  have hGa : Real.Gamma (2 * ξTilde₂ + 1) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGca : Real.Gamma (1 + (d : ℝ) / 2 - 2 * δTilde₂) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + (d : ℝ) / 2 - 2 * δTilde₂)).ne'
  have hGc : Real.Gamma (2 + (d : ℝ) / 2 + 2 * ξTilde₂ - 2 * δTilde₂) ≠ 0 :=
    (Real.Gamma_pos_of_pos hc_pos).ne'
  have hc_diff : (2 + (d : ℝ) / 2 + 2 * ξTilde₂ - 2 * δTilde₂) - (2 * ξTilde₂ + 1) =
      1 + (d : ℝ) / 2 - 2 * δTilde₂ := by ring
  have h_int_F1 :
      (∫ w in Set.Ioo (0 : ℝ) 1,
        w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          (1 - (1 / y) * w) ^ (-((2 * δTilde₂ - (d : ℝ) / 2))) *
          (1 - (2 / (y + 1)) * w) ^ (-((d : ℝ) / 2 + ν))) =
      (Real.Gamma (2 * ξTilde₂ + 1) * Real.Gamma (1 + (d : ℝ) / 2 - 2 * δTilde₂) /
          Real.Gamma (2 + (d : ℝ) / 2 + 2 * ξTilde₂ - 2 * δTilde₂)) *
        Hypergeometric.appellF1 (2 * ξTilde₂ + 1) (2 * δTilde₂ - (d : ℝ) / 2)
          ((d : ℝ) / 2 + ν) (2 + (d : ℝ) / 2 + 2 * ξTilde₂ - 2 * δTilde₂)
          (1 / y) (2 / (y + 1)) := by
    let I : ℝ := ∫ w in Set.Ioo (0 : ℝ) 1,
      w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
        (1 - (1 / y) * w) ^ (-((2 * δTilde₂ - (d : ℝ) / 2))) *
        (1 - (2 / (y + 1)) * w) ^ (-((d : ℝ) / 2 + ν))
    let A : ℝ := Real.Gamma (2 * ξTilde₂ + 1)
    let B : ℝ := Real.Gamma (1 + (d : ℝ) / 2 - 2 * δTilde₂)
    let C : ℝ := Real.Gamma (2 + (d : ℝ) / 2 + 2 * ξTilde₂ - 2 * δTilde₂)
    have hA : A ≠ 0 := hGa
    have hB : B ≠ 0 := hGca
    have hC : C ≠ 0 := hGc
    have hinv : (A * B / C) * (C / (A * B)) = 1 := by field_simp [hA, hB, hC]
    change I = _
    rw [hF1, hc_diff, show 2 * ξTilde₂ + 1 - 1 = 2 * ξTilde₂ from by ring,
      show 1 + (d : ℝ) / 2 - 2 * δTilde₂ - 1 = (d : ℝ) / 2 - 2 * δTilde₂ from by ring]
    change I = (A * B / C) * (C / (A * B) * I)
    rw [← mul_assoc, hinv, one_mul]
  have h_congr :
      (∫ w in Set.Ioo (0 : ℝ) 1,
        w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) *
          psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w))) =
      (Ψ_inf * (y - 1) ^ ν * (y + 1) ^ (-ν)) *
        ∫ w in Set.Ioo (0 : ℝ) 1,
          w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
            (1 - (1 / y) * w) ^ (-((2 * δTilde₂ - (d : ℝ) / 2))) *
            (1 - (2 / (y + 1)) * w) ^ (-((d : ℝ) / 2 + ν)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    have hY_mem : (y - 1) / (y + 1 - 2 * w) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hy1 (by linarith [hw.2]), (div_lt_one (by linarith [hw.2])).mpr (by linarith [hw.2])⟩
    have h2yw : 0 < 1 - 2 / (y + 1) * w := by
      have hdiv : 2 / (y + 1) < 1 := (div_lt_one hy_add).mpr (by linarith)
      have hnn : 0 ≤ 2 / (y + 1) := by positivity
      nlinarith [hw.1, hw.2]
    have hpsi_w : psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w)) =
        Ψ_inf * (y - 1) ^ ν * (y + 1) ^ (-ν) * (1 - 2 / (y + 1) * w) ^ (-ν) := by
      rw [hpsi _ hY_mem]
      have harg : (y - 1) / (y + 1 - 2 * w) = ((y - 1) / (y + 1)) / (1 - 2 / (y + 1) * w) := by
        field_simp [hy_add.ne']
      rw [harg, Real.div_rpow (div_nonneg hy1.le hy_add.le) h2yw.le,
        Real.div_rpow hy1.le hy_add.le, div_eq_mul_inv, div_eq_mul_inv,
        ← Real.rpow_neg hy_add.le, ← Real.rpow_neg h2yw.le]
      ring
    have hcomb_2yw : (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) * (1 - 2 / (y + 1) * w) ^ (-ν) =
        (1 - (2 / (y + 1)) * w) ^ (-((d : ℝ) / 2 + ν)) := by
      rw [← Real.rpow_add h2yw]
      congr 1; ring
    have he1 : y⁻¹ * w = (1 / y) * w := by ring
    have he2 : (d : ℝ) / 2 - 2 * δTilde₂ = -(2 * δTilde₂ - (d : ℝ) / 2) := by ring
    rw [psiKernel_apply, ← psiKernel_apply, hpsi_w]
    calc
      w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
          (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) *
          (Ψ_inf * (y - 1) ^ ν * (y + 1) ^ (-ν) * (1 - 2 / (y + 1) * w) ^ (-ν))
        = (Ψ_inf * (y - 1) ^ ν * (y + 1) ^ (-ν)) *
            (w ^ (2 * ξTilde₂) * (1 - w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
              (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * δTilde₂) *
              ((1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) * (1 - 2 / (y + 1) * w) ^ (-ν))) := by
          ring
      _ = _ := by rw [hcomb_2yw, he1, he2]
  have hadd_y : (y + 1) ^ (-(d : ℝ) / 2) * (y + 1) ^ (-ν) = (y + 1) ^ (-(d : ℝ) / 2 - ν) := by
    rw [← Real.rpow_add hy_add, sub_eq_add_neg]
  have hsub_y : (y - 1) ^ (-2 * (δ - δTilde₂)) * (y - 1) ^ ν =
      (y - 1) ^ (-2 * (δ - δTilde₂) + ν) := by
    rw [← Real.rpow_add hy1]
  rw [corrGen_auto_eq_scalingForm T ξ ξTilde₂ M δ δTilde₂ Φ hs hy r₀,
    twoTimeAutoScalingFn_apply, h_congr, h_int_F1, twoTimePowerLawCInf_apply]
  calc
    s ^ (-twoTimeAutoExponentB d ξ δ δTilde₂ ξTilde₂) *
        (T * y ^ ((d : ℝ) / 2 + ξ - 2 * δTilde₂) * (y - 1) ^ (-2 * (δ - δTilde₂)) *
          (y + 1) ^ (-(d : ℝ) / 2) *
          ((Ψ_inf * (y - 1) ^ ν * (y + 1) ^ (-ν)) *
            ((Real.Gamma (2 * ξTilde₂ + 1) * Real.Gamma (1 + (d : ℝ) / 2 - 2 * δTilde₂) /
                Real.Gamma (2 + (d : ℝ) / 2 + 2 * ξTilde₂ - 2 * δTilde₂)) *
              Hypergeometric.appellF1 (2 * ξTilde₂ + 1) (2 * δTilde₂ - (d : ℝ) / 2)
                ((d : ℝ) / 2 + ν) (2 + (d : ℝ) / 2 + 2 * ξTilde₂ - 2 * δTilde₂)
                (1 / y) (2 / (y + 1)))))
      = (T * Ψ_inf *
          (Real.Gamma (2 * ξTilde₂ + 1) * Real.Gamma (1 + (d : ℝ) / 2 - 2 * δTilde₂) /
            Real.Gamma (2 + (d : ℝ) / 2 + 2 * ξTilde₂ - 2 * δTilde₂))) *
          s ^ (-twoTimeAutoExponentB d ξ δ δTilde₂ ξTilde₂) *
          y ^ (ξ + (d : ℝ) / 2 - 2 * δTilde₂) *
          ((y + 1) ^ (-(d : ℝ) / 2) * (y + 1) ^ (-ν)) *
          ((y - 1) ^ (-2 * (δ - δTilde₂)) * (y - 1) ^ ν) *
          Hypergeometric.appellF1 (2 * ξTilde₂ + 1) (2 * δTilde₂ - (d : ℝ) / 2)
            ((d : ℝ) / 2 + ν) (2 + (d : ℝ) / 2 + 2 * ξTilde₂ - 2 * δTilde₂)
            (1 / y) (2 / (y + 1)) := by
        rw [add_comm ((d : ℝ) / 2) ξ]; ring
    _ = _ := by rw [hadd_y, hsub_y]

/-! ### Gaussian constant-kernel evaluation and non-vacuity witness -/

/-- Exact Gaussian evaluation of `psiKernel` for a constant scaling function `Φ ≡ Φ₀` with
`M > 0`: `Ψ(Y) = Φ₀ (2π / M)^{d/2}`. -/
theorem psiKernel_const {d : ℕ} {M : ℝ} (hM : 0 < M) (Φ₀ Y : ℝ) :
    psiKernel (d := d) M (fun _ ↦ Φ₀) Y = Φ₀ * (2 * Real.pi / M) ^ ((d : ℝ) / 2) := by
  rw [psiKernel_apply, integral_mul_const]
  have hgauss := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin d)) (half_pos hM)
  rw [finrank_euclideanSpace_fin, show Real.pi / (M / 2) = 2 * Real.pi / M from by ring] at hgauss
  rw [hgauss, mul_comm]

/-- Non-vacuity witness showing that the hypotheses of `twoTimeAutoScalingFn_tendsto_asymptotic`
and `twoTimeAutoCorrelator_eq_appellF1` are jointly satisfiable for any dimension `d ≥ 1`,
mass `M > 0`, and nonzero constant `Φ₀` (`ν = 0`). -/
theorem psiKernel_const_nonvacuity {d : ℕ} (hd : 1 ≤ d) {M : ℝ} (hM : 0 < M)
    {Φ₀ : ℝ} (hΦ : Φ₀ ≠ 0) :
    let Φ : ℝ → ℝ := fun _ ↦ Φ₀
    let Ψ_inf : ℝ := Φ₀ * (2 * Real.pi / M) ^ ((d : ℝ) / 2)
    let ξTilde₂ : ℝ := 0
    let δTilde₂ : ℝ := 1 / 4;
    (-1 / 2) < ξTilde₂ ∧ 2 * δTilde₂ < 1 + (d : ℝ) / 2 ∧
      ContinuousAt (psiKernel (d := d) M Φ) 1 ∧
      (∃ CΨ, ∀ Y ∈ Set.Ioo (0 : ℝ) 1, ‖psiKernel (d := d) M Φ Y‖ ≤ CΨ) ∧
      (∀ Y ∈ Set.Ioo (0 : ℝ) 1, psiKernel (d := d) M Φ Y = Ψ_inf * Y ^ (0 : ℝ)) ∧
      Ψ_inf ≠ 0 := by
  intro Φ Ψ_inf ξTilde₂ δTilde₂
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hconst_fn : psiKernel (d := d) M Φ = fun _ ↦ Ψ_inf :=
    funext fun Y ↦ psiKernel_const (d := d) hM Φ₀ Y
  refine ⟨by norm_num, by linarith, ?_, ⟨|Ψ_inf|, fun Y _ ↦ ?_⟩, fun Y _ ↦ ?_, ?_⟩
  · rw [hconst_fn]
    exact continuousAt_const
  · rw [psiKernel_const (d := d) hM Φ₀ Y, Real.norm_eq_abs]
  · rw [psiKernel_const (d := d) hM Φ₀ Y, Real.rpow_zero, mul_one]
  · exact mul_ne_zero hΦ (Real.rpow_pos_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hM) _).ne'

end Papers.arxiv_2505_22301
