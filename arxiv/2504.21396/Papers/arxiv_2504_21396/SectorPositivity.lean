module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Ehrhardt, Jochen Glück, Pavel
   Petrov, Stefan Tappe, "Square Root Operators and the Well-Posedness of Pseudodifferential
   Parabolic Models of Wave Phenomena", arXiv:2504.21396 (v1), https://arxiv.org/abs/2504.21396v1,
   DOI: https://doi.org/10.1016/j.aml.2025.109644. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2504_21396.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# C⋆-CFC Quarter-Sector Positivity and Scalar Cayley Kernel (`arxiv-2504.21396`)

Scalar and continuous-functional-calculus positivity estimates in the closed sector
`quarterSector = {z : ℂ | |z.im| ≤ z.re}` supporting Kato's `m`-sectorial square root construction
(`Kato V.3.35`, cited in Proposition 3.3 of `arXiv:2504.21396v1`):

1. Positivity of quadratic forms `⟪y, cfcHom ha f y⟫_ℂ ∈ quarterSector` for normal operators
   when `f` takes values in `quarterSector`.
2. The scalar Cayley kernel `cayleyKernel s ζ = (s + 1)⁻¹ (1 + ζ) (1 - ((1 - s)/(1 + s)) ζ)⁻¹`
   and proof via the inversion `u = b² / s` on `(0, ∞)` that every cutoff integral
   `∫_{ε}^∞ s^{-1/2} cayleyKernel s ζ ds` (`ε > 0`, `‖ζ‖ = 1`) lies in `quarterSector`.

## Main declarations

- `Papers.arxiv_2504_21396.cfcHom_mem_quarterSector`: C⋆-CFC preservation of `quarterSector`
  for numerical-range vectors.
- `Papers.arxiv_2504_21396.cayleyKernel`, `Papers.arxiv_2504_21396.cayleyKernel_def`:
  scalar Cayley kernel on `(0, ∞) × S¹`.
- `Papers.arxiv_2504_21396.integral_cutoff_mem_quarterSector`: cutoff Balakrishnan-type scalar
  integral membership in `quarterSector`.

## Source correspondence

- `arXiv_preprint-2.tex` (`arXiv:2504.21396v1`):
  - Section 3, Proposition 3.3 (citing Kato V.3.35 at line 319).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_21396

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContinuousFunctionalCalculus InnerProductSpace

/-! ### C⋆-algebra continuous functional calculus in `quarterSector` -/

section CFCSector

/-- If `f : C(spectrum ℂ a, ℂ)` is pointwise valued in `quarterSector`, then for every vector `y`
in a complex Hilbert space `K`, `⟪y, cfcHom ha f y⟫_ℂ` lies in `quarterSector`. -/
theorem cfcHom_mem_quarterSector {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {a : K →L[ℂ] K} (ha : IsStarNormal a) (f : C(spectrum ℂ a, ℂ))
    (hf : ∀ ζ : spectrum ℂ a, f ζ ∈ quarterSector) (y : K) :
    ⟪y, cfcHom ha f y⟫_ℂ ∈ quarterSector := by
  let F : K →L[ℂ] K := cfcHom ha f
  have h_pos_form : ∀ c : ℂ,
      (∀ ζ : spectrum ℂ a, 0 ≤ (c * f ζ).re) →
      0 ≤ (c * ⟪y, F y⟫_ℂ).re := fun c hc ↦ by
    let hfun : spectrum ℂ a → ℂ := fun ζ ↦
      ((Real.sqrt (2 * (c * f ζ).re) : ℝ) : ℂ)
    have hh_cont : Continuous hfun :=
      Complex.continuous_ofReal.comp <| Real.continuous_sqrt.comp <|
        continuous_const.mul <| Complex.continuous_re.comp <|
          continuous_const.mul f.continuous
    let hmap : C(spectrum ℂ a, ℂ) := ⟨hfun, hh_cont⟩
    have hprod : star hmap * hmap = c • f + star (c • f) := by
      ext ζ
      have hnonneg : 0 ≤ 2 * (c * f ζ).re := mul_nonneg (by norm_num) (hc ζ)
      simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, smul_eq_mul, hmap, ContinuousMap.coe_mk, hfun]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg]
      apply Complex.ext <;> simp <;> ring
    let H : K →L[ℂ] K := cfcHom ha hmap
    have hH_eq : H.adjoint ∘L H = c • F + (c • F).adjoint := by
      have h1 := congrArg (cfcHom ha) hprod
      rw [map_mul, map_star, map_add, map_star, map_smul] at h1
      change star H * H = c • F + star (c • F) at h1
      simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using h1
    have hinner_H : ⟪y, (H.adjoint ∘L H) y⟫_ℂ = ((‖H y‖ ^ 2 : ℝ) : ℂ) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      simp
    have hinner_F : ⟪y, (c • F + (c • F).adjoint) y⟫_ℂ =
        ((2 * (c * ⟪y, F y⟫_ℂ).re : ℝ) : ℂ) := by
      rw [add_apply, smul_apply, inner_add_right, inner_smul_right,
        ContinuousLinearMap.adjoint_inner_right, smul_apply, inner_smul_left,
        ← inner_conj_symm (F y) y, ← map_mul, Complex.add_conj]
    have hre := congrArg Complex.re
      (hinner_H.symm.trans (congrArg (fun T ↦ ⟪y, T y⟫_ℂ) hH_eq |>.trans hinner_F))
    simp only [Complex.ofReal_re] at hre
    linarith [sq_nonneg ‖H y‖]
  have h1 : 0 ≤ (((1 : ℂ) + Complex.I) * ⟪y, F y⟫_ℂ).re := h_pos_form (1 + Complex.I) fun ζ ↦ by
    have hζ := abs_le.mp (mem_quarterSector_iff.mp (hf ζ))
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, add_zero, zero_add]
    linarith
  have h2 : 0 ≤ (((1 : ℂ) - Complex.I) * ⟪y, F y⟫_ℂ).re := h_pos_form (1 - Complex.I) fun ζ ↦ by
    have hζ := abs_le.mp (mem_quarterSector_iff.mp (hf ζ))
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, sub_zero, zero_sub]
    linarith
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, add_zero, zero_add, sub_zero,
    zero_sub] at h1 h2
  rw [mem_quarterSector_iff]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end CFCSector

/-! ### Scalar Cayley kernel and cutoff integrals -/

section ScalarCayleyKernel

/-- The scalar Cayley kernel `(s + 1)⁻¹ (1 + ζ) (1 - ((1 - s)/(1 + s)) ζ)⁻¹` on
`(0, ∞) × S¹`. -/
@[nolint defsWithUnderscore]
noncomputable def cayleyKernel (s : ℝ) (ζ : ℂ) : ℂ :=
  ((s + 1 : ℝ) : ℂ)⁻¹ * (1 + ζ) * (1 - ((((1 - s) / (1 + s) : ℝ) : ℂ) * ζ))⁻¹

/-- Definitional formula for `cayleyKernel`. -/
theorem cayleyKernel_def (s : ℝ) (ζ : ℂ) :
    cayleyKernel s ζ =
      ((s + 1 : ℝ) : ℂ)⁻¹ * (1 + ζ) * (1 - ((((1 - s) / (1 + s) : ℝ) : ℂ) * ζ))⁻¹ := by
  rw [cayleyKernel]

/-- For `s > 0`, the Cayley parameter `(1 - s) / (1 + s)` has absolute value strictly below `1`. -/
lemma abs_one_sub_div_one_add_lt_one {s : ℝ} (hs : 0 < s) :
    |(1 - s) / (1 + s)| < 1 := by
  rw [abs_div, abs_of_pos (by linarith : 0 < 1 + s), div_lt_one (by linarith)]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma re_one_sub_div_one_add_eq_zero {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ((1 - ζ) / (1 + ζ)).re = 0 := by
  have hnorm_sq : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, one_pow, Complex.ofReal_one]
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.ofReal_inv, ← div_eq_mul_inv,
    Complex.div_ofReal_re]
  have hnum : ((1 - ζ) * conj (1 + ζ)).re = 0 := by
    rw [map_add, map_one]
    have hexp : (1 - ζ) * (1 + conj ζ) = (1 - ζ * conj ζ) + (conj ζ - ζ) := by ring
    rw [hexp, hnorm_sq, sub_self, zero_add, Complex.sub_re, Complex.conj_re, sub_self]
  rw [hnum, zero_div]

private lemma cayleyKernel_eq_add_mul_I_inv {s : ℝ} (hs : 0 < s) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hζ1 : ζ ≠ -1) :
    let b : ℝ := ((1 - ζ) / (1 + ζ)).im
    cayleyKernel s ζ = ((s : ℂ) + (b : ℂ) * Complex.I)⁻¹ := by
  intro b
  have h1ζ : 1 + ζ ≠ 0 := fun h ↦ hζ1 (eq_neg_of_add_eq_zero_right h)
  have hre0 : ((1 - ζ) / (1 + ζ)).re = 0 := re_one_sub_div_one_add_eq_zero hζ
  have hquot : (1 - ζ) / (1 + ζ) = (b : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hre0]
    · simp [b]
  have hs1 : ((s : ℂ) + 1) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hs1' : ((1 : ℂ) + (s : ℂ)) ≠ 0 := by rw [add_comm]; exact hs1
  have hsζ : (s : ℂ) * (1 + ζ) + (1 - ζ) ≠ 0 := by
    intro h0
    have hdiv : (s : ℂ) + (1 - ζ) / (1 + ζ) = 0 := by
      calc (s : ℂ) + (1 - ζ) / (1 + ζ)
          = ((s : ℂ) * (1 + ζ) + (1 - ζ)) / (1 + ζ) := by field_simp [h1ζ]
        _ = 0 := by rw [h0, zero_div]
    rw [hquot] at hdiv
    have hre := congrArg Complex.re hdiv
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.zero_re] at hre
    linarith
  have hsb : (s : ℂ) + (b : ℂ) * Complex.I = ((s : ℂ) * (1 + ζ) + (1 - ζ)) / (1 + ζ) := by
    rw [← hquot]; field_simp [h1ζ]
  have hden : 1 - ((((1 - s) / (1 + s) : ℝ) : ℂ) * ζ) =
      ((s : ℂ) * (1 + ζ) + (1 - ζ)) / ((s : ℂ) + 1) := by
    push_cast
    rw [show (1 : ℂ) + (s : ℂ) = (s : ℂ) + 1 by ring]
    field_simp [hs1]
    ring
  rw [cayleyKernel_def]
  push_cast
  rw [show (1 : ℂ) + (s : ℂ) = (s : ℂ) + 1 by ring]
  have hden' : 1 - (1 - (s : ℂ)) / ((s : ℂ) + 1) * ζ =
      ((s : ℂ) * (1 + ζ) + (1 - ζ)) / ((s : ℂ) + 1) := by
    field_simp [hs1]; ring
  rw [hden', hsb]
  field_simp [hs1, hsζ, h1ζ]

/-- Uniform `1 / s` norm bound for `cayleyKernel s ζ` on the unit circle (`s > 0`). -/
lemma norm_cayleyKernel_le {s : ℝ} (hs : 0 < s) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖cayleyKernel s ζ‖ ≤ 1 / s := by
  by_cases hζ1 : ζ = -1
  · subst hζ1
    simp only [cayleyKernel_def, add_neg_cancel, mul_zero, zero_mul, norm_zero]
    positivity
  · rw [cayleyKernel_eq_add_mul_I_inv hs hζ hζ1, norm_inv]
    have hre : s ≤ ‖(s : ℂ) + (((((1 - ζ) / (1 + ζ)).im : ℝ) : ℂ) * Complex.I)‖ := by
      have h := Complex.re_le_norm ((s : ℂ) + (((((1 - ζ) / (1 + ζ)).im : ℝ) : ℂ) * Complex.I))
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] using h
    simpa only [one_div] using inv_anti₀ hs hre

/-- Locally Lipschitz bound in `s > 0` for `cayleyKernel s ζ` uniformly on the unit circle. -/
lemma dist_cayleyKernel_le {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    dist (cayleyKernel s ζ) (cayleyKernel s' ζ) ≤ (s * s')⁻¹ * |s - s'| := by
  rw [Complex.dist_eq]
  by_cases hζ1 : ζ = -1
  · subst hζ1
    simp only [cayleyKernel_def, add_neg_cancel, mul_zero, zero_mul, sub_zero, norm_zero]
    positivity
  · let b : ℝ := ((1 - ζ) / (1 + ζ)).im
    have hs_eq : cayleyKernel s ζ = ((s : ℂ) + (b : ℂ) * Complex.I)⁻¹ :=
      cayleyKernel_eq_add_mul_I_inv hs hζ hζ1
    have hs'_eq : cayleyKernel s' ζ = ((s' : ℂ) + (b : ℂ) * Complex.I)⁻¹ :=
      cayleyKernel_eq_add_mul_I_inv hs' hζ hζ1
    have hne1 : (s : ℂ) + (b : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at hre
      linarith
    have hne2 : (s' : ℂ) + (b : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at hre
      linarith
    have hsub : cayleyKernel s ζ - cayleyKernel s' ζ =
        ((s' - s : ℝ) : ℂ) * (cayleyKernel s ζ * cayleyKernel s' ζ) := by
      rw [hs_eq, hs'_eq]
      field_simp [hne1, hne2]
      push_cast
      ring
    rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm s' s]
    have h1 := norm_cayleyKernel_le hs hζ
    have h2 := norm_cayleyKernel_le hs' hζ
    calc |s - s'| * (‖cayleyKernel s ζ‖ * ‖cayleyKernel s' ζ‖)
        ≤ |s - s'| * ((1 / s) * (1 / s')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
            (abs_nonneg _)
      _ = (s * s')⁻¹ * |s - s'| := by
          rw [one_div, one_div, ← mul_inv]
          ring

private lemma add_mul_I_inv_eq {s b : ℝ} (hs : 0 < s) :
    ((s : ℂ) + (b : ℂ) * Complex.I)⁻¹ =
      ((s : ℂ) - (b : ℂ) * Complex.I) / ((s ^ 2 + b ^ 2 : ℝ) : ℂ) := by
  have hden : (s ^ 2 + b ^ 2 : ℝ) ≠ 0 := by positivity
  have hmul : ((s : ℂ) + (b : ℂ) * Complex.I) * ((s : ℂ) - (b : ℂ) * Complex.I) =
      ((s ^ 2 + b ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [sq]
    · simp [sq]; ring
  have hne : (s : ℂ) + (b : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have h := congrArg (· * ((s : ℂ) - (b : ℂ) * Complex.I)) h0
    rw [zero_mul, hmul] at h
    exact hden (Complex.ofReal_eq_zero.mp h)
  rw [inv_eq_one_div, div_eq_div_iff hne (Complex.ofReal_ne_zero.mpr hden), one_mul, mul_comm, hmul]

private lemma abs_sub_abs_le_add {s b : ℝ} (hs0 : 0 < s) : |s - (|b|)| ≤ s + |b| := by
  rw [abs_le]
  constructor <;> linarith [abs_nonneg b]

private lemma rpow_neg_half_mul_sub_abs_integrableOn {b : ℝ} (hb : b ≠ 0) :
    IntegrableOn (fun s : ℝ ↦ (s - |b|) * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2)) (Ioi 0) := by
  let h : ℝ → ℝ := fun s ↦ (s - |b|) * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2)
  change IntegrableOn h (Ioi 0)
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  have hcont : ContinuousOn h (Ioi 0) := by
    refine (((continuousOn_id.sub continuousOn_const).mul ?_).div
      ((continuousOn_id.pow 2).add continuousOn_const) fun s hs ↦ ?_)
    · exact fun s hs ↦ (ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inl (mem_Ioi.mp hs).ne')).continuousWithinAt
    · have hs0 : 0 < s := mem_Ioi.mp hs
      exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hs0) (sq_nonneg b)).ne'
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  refine IntegrableOn.union ?_ ?_
  · have hmaj : IntegrableOn (fun s : ℝ ↦ ((1 + |b|) / b ^ 2) * s ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))).1.mono_set le_rfl).const_mul _
    refine hmaj.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s ≤ 1 := hs.2
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < s ^ 2 + b ^ 2),
      abs_of_nonneg (Real.rpow_nonneg hs0.le _)]
    have hnum : |s - (|b|)| ≤ 1 + |b| := (abs_sub_abs_le_add hs0).trans (by linarith)
    have hle1 : |s - (|b|)| * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2) ≤
        ((1 + |b|) * s ^ (-(1 / 2 : ℝ))) / b ^ 2 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hs0.le _))
        hb2 (by linarith [sq_nonneg s])
    exact hle1.trans_eq (by ring)
  · have hmaj : IntegrableOn (fun s : ℝ ↦ (1 + |b|) * s ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul _
    refine hmaj.mono' ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs1 : 1 < s := hs
    have hs0 : 0 < s := zero_lt_one.trans hs1
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < s ^ 2 + b ^ 2),
      abs_of_nonneg (Real.rpow_nonneg hs0.le _)]
    have hnum : |s - (|b|)| ≤ (1 + |b|) * s :=
      (abs_sub_abs_le_add hs0).trans (by nlinarith [abs_nonneg b])
    have hle2 : |s - (|b|)| * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2) ≤
        ((1 + |b|) * s) * s ^ (-(1 / 2 : ℝ)) / s ^ 2 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hs0.le _))
        (sq_pos_of_pos hs0) (by linarith [sq_nonneg b])
    refine hle2.trans_eq ?_
    have hrpow : s * s ^ (-(1 / 2 : ℝ)) / s ^ 2 = s ^ (-(3 / 2 : ℝ)) := by
      rw [show s ^ (-(3 / 2 : ℝ)) = s ^ (1 + (-(1 / 2 : ℝ)) - 2) by congr 1; norm_num,
        Real.rpow_sub hs0, Real.rpow_add hs0, Real.rpow_one,
        show (s ^ (2 : ℝ)) = s ^ (2 : ℕ) by norm_cast]
    calc ((1 + |b|) * s) * s ^ (-(1 / 2 : ℝ)) / s ^ 2
        = (1 + |b|) * (s * s ^ (-(1 / 2 : ℝ)) / s ^ 2) := by ring
      _ = (1 + |b|) * s ^ (-(3 / 2 : ℝ)) := by rw [hrpow]

private lemma integral_rpow_neg_half_mul_sub_abs_Ioi_zero {b : ℝ} (hb : b ≠ 0) :
    ∫ s in Ioi (0 : ℝ), (s - |b|) * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2) = 0 := by
  let h : ℝ → ℝ := fun s ↦ (s - |b|) * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2)
  change ∫ s in Ioi (0 : ℝ), h s = 0
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have habs_pos : 0 < |b| := abs_pos.mpr hb
  let φ : ℝ → ℝ := fun u ↦ b ^ 2 / u
  have himg : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s
    refine ⟨?_, fun hs ↦ ⟨b ^ 2 / s, div_pos hb2 (mem_Ioi.mp hs), by
      dsimp only [φ]; rw [div_div_cancel₀ hb2.ne']⟩⟩
    rintro ⟨u, hu, rfl⟩
    exact div_pos hb2 (mem_Ioi.mp hu)
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-(b ^ 2) / u ^ 2) (Ioi 0) u := by
    intro u hu
    have hu0 : u ≠ 0 := (mem_Ioi.mp hu).ne'
    have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(u ^ 2)⁻¹) u := by
      simpa using hasDerivAt_inv hu0
    have hd : HasDerivAt (fun x : ℝ ↦ b ^ 2 * x⁻¹) (b ^ 2 * -(u ^ 2)⁻¹) u :=
      hinv.const_mul (b ^ 2)
    refine (hd.hasDerivWithinAt).congr_deriv ?_
    ring
  have hinj : InjOn φ (Ioi (0 : ℝ)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    dsimp only [φ] at heq
    have h1 := congrArg (b ^ 2 / ·) heq
    rw [div_div_cancel₀ hb2.ne', div_div_cancel₀ hb2.ne'] at h1
    exact h1
  have hchg := integral_image_eq_integral_abs_deriv_smul (f' := fun u ↦ -(b ^ 2) / u ^ 2)
    measurableSet_Ioi hderiv hinj h
  rw [himg] at hchg
  have hneg : ∫ u in Ioi (0 : ℝ), |-(b ^ 2) / u ^ 2| • h (φ u) =
      ∫ u in Ioi (0 : ℝ), -h u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hjac : |-(b ^ 2) / u ^ 2| = b ^ 2 / u ^ 2 := by
      rw [abs_div, abs_neg, abs_of_pos hb2, abs_of_pos (sq_pos_of_pos hu0)]
    rw [smul_eq_mul, hjac]
    dsimp only [h, φ]
    have hrpow : (b ^ 2 / u) ^ (-(1 / 2 : ℝ)) = |b|⁻¹ * u ^ (1 / 2 : ℝ) := by
      have hsq : b ^ 2 / u = (|b| ^ (2 : ℝ)) * u⁻¹ := by
        rw [show (|b| ^ (2 : ℝ)) = |b| ^ (2 : ℕ) by norm_cast, sq_abs, div_eq_mul_inv]
      rw [hsq, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (abs_nonneg b), show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, Real.inv_rpow hu0.le, Real.rpow_neg hu0.le, inv_inv]
    have hu_half : u ^ (1 / 2 : ℝ) * u⁻¹ = u ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hu0]
      congr 1; norm_num
    rw [hrpow, ← sq_abs b]
    have h_alg : (|b| ^ 2 / u - |b|) * (|b|⁻¹ * u ^ (1 / 2 : ℝ)) /
          ((|b| ^ 2 / u) ^ 2 + |b| ^ 2) =
        (|b| - u) * (u ^ (1 / 2 : ℝ) * u⁻¹) * u ^ 2 / (|b| ^ 2 * (u ^ 2 + |b| ^ 2)) := by
      field_simp [habs_pos.ne', hu0.ne']
      ring
    rw [← hu_half]
    calc (|b| ^ 2 / u ^ 2) *
          ((|b| ^ 2 / u - |b|) * (|b|⁻¹ * u ^ (1 / 2 : ℝ)) / ((|b| ^ 2 / u) ^ 2 + |b| ^ 2))
        = (|b| ^ 2 / u ^ 2) *
            ((|b| - u) * (u ^ (1 / 2 : ℝ) * u⁻¹) * u ^ 2 / (|b| ^ 2 * (u ^ 2 + |b| ^ 2))) := by
          rw [h_alg]
      _ = -((u - |b|) * (u ^ (1 / 2 : ℝ) * u⁻¹) / (u ^ 2 + |b| ^ 2)) := by
          field_simp [habs_pos.ne', hu0.ne']
          ring
  rw [hneg, integral_neg] at hchg
  linarith

/-- For every `ε > 0` and every point `ζ` on the unit circle, the cutoff integral
`∫ s in Ioi ε, (s ^ (-(1 / 2 : ℝ)) : ℝ) • cayleyKernel s ζ` lies in `quarterSector`. -/
theorem integral_cutoff_mem_quarterSector {ε : ℝ} (hε : 0 < ε) {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    (∫ s in Ioi ε, (s ^ (-(1 / 2 : ℝ)) : ℝ) • cayleyKernel s ζ) ∈ quarterSector := by
  have hζ_norm : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
  by_cases hζ1 : ζ = -1
  · subst hζ1
    have hzero : (fun s : ℝ ↦ (s ^ (-(1 / 2 : ℝ)) : ℝ) • cayleyKernel s (-1)) =
        fun _ ↦ (0 : ℂ) := by
      ext s; simp [cayleyKernel_def]
    rw [hzero, integral_zero]
    simp
  set b : ℝ := ((1 - ζ) / (1 + ζ)).im
  have hcont : ContinuousOn (fun s : ℝ ↦ (s ^ (-(1 / 2 : ℝ)) : ℝ) • cayleyKernel s ζ) (Ioi ε) := by
    refine ContinuousOn.smul (f := fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)))
      (g := fun s : ℝ ↦ cayleyKernel s ζ) ?_ ?_
    · exact fun s hs ↦ (ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inl (lt_trans hε hs).ne')).continuousWithinAt
    · refine Metric.continuousOn_iff.mpr fun s hs δ hδ ↦ ?_
      have hs0 : 0 < s := lt_trans hε hs
      refine ⟨min (s / 2) (δ * s ^ 2 / 4), lt_min (half_pos hs0) (by positivity),
        fun s' hs' hdist ↦ ?_⟩
      have hs'0 : 0 < s' := lt_trans hε hs'
      have hs'_ge : s / 2 ≤ s' := by
        have hlt := lt_of_lt_of_le hdist (min_le_left _ _)
        rw [Real.dist_eq, abs_lt] at hlt
        linarith
      have hdist2 : |s' - s| < δ * s ^ 2 / 4 := by
        rw [← Real.dist_eq]
        exact lt_of_lt_of_le hdist (min_le_right _ _)
      refine (dist_cayleyKernel_le hs'0 hs0 hζ_norm).trans_lt ?_
      calc (s' * s)⁻¹ * |s' - s|
          ≤ ((s / 2) * s)⁻¹ * |s' - s| :=
            mul_le_mul_of_nonneg_right
              (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hs'_ge hs0.le))
              (abs_nonneg _)
        _ = (2 / s ^ 2) * |s' - s| := by ring
        _ < (2 / s ^ 2) * (δ * s ^ 2 / 4) := by gcongr
        _ = δ / 2 := by field_simp [hs0.ne']; ring
        _ < δ := half_lt_self hδ
  have hint_c : IntegrableOn (fun s : ℝ ↦ (s ^ (-(1 / 2 : ℝ)) : ℝ) • cayleyKernel s ζ) (Ioi ε) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hε).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans hε hs
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
    refine (mul_le_mul_of_nonneg_left (norm_cayleyKernel_le hs0 hζ_norm)
      (Real.rpow_nonneg hs0.le _)).trans_eq ?_
    calc s ^ (-(1 / 2 : ℝ)) * (1 / s)
        = s ^ (-(1 / 2 : ℝ)) * s ^ (-1 : ℝ) := by rw [one_div s, Real.rpow_neg_one s]
      _ = s ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_add hs0]; congr 1; norm_num
  have hre : (∫ s in Ioi ε, (s ^ (-(1 / 2 : ℝ)) : ℝ) • cayleyKernel s ζ).re =
      ∫ s in Ioi ε, s * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := lt_trans hε hs
    have hck := cayleyKernel_eq_add_mul_I_inv hs0 hζ_norm hζ1
    dsimp only at hck
    rw [Complex.reCLM_apply, hck, add_mul_I_inv_eq hs0, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.div_ofReal_re]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
    ring
  have him : (∫ s in Ioi ε, (s ^ (-(1 / 2 : ℝ)) : ℝ) • cayleyKernel s ζ).im =
      (-b) * ∫ s in Ioi ε, s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2) := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_c, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := lt_trans hε hs
    have hck := cayleyKernel_eq_add_mul_I_inv hs0 hζ_norm hζ1
    dsimp only at hck
    rw [Complex.imCLM_apply, hck, add_mul_I_inv_eq hs0, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.div_ofReal_im]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_sub]
    ring
  have hpos_int : 0 ≤ ∫ s in Ioi ε, s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      div_nonneg (Real.rpow_nonneg (lt_trans hε hs).le _) (by positivity)
  have hint_b : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2)) (Ioi ε) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) hε).mono' ?_ ?_
    · refine (ContinuousOn.div ?_ ((continuousOn_id.pow 2).add continuousOn_const)
        fun s hs ↦ ?_).aestronglyMeasurable measurableSet_Ioi
      · exact fun s hs ↦ (ContinuousAt.rpow continuousAt_id continuousAt_const
          (Or.inl (lt_trans hε hs).ne')).continuousWithinAt
      · exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos (lt_trans hε hs)) (sq_nonneg b)).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := lt_trans hε hs
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hs0.le _) (by positivity))]
      have hle : s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2) ≤ s ^ (-(1 / 2 : ℝ)) / s ^ 2 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hs0.le _) (sq_pos_of_pos hs0)
          (by linarith [sq_nonneg b])
      refine hle.trans_eq ?_
      rw [div_eq_mul_inv, show (s ^ 2)⁻¹ = s ^ (-2 : ℝ) by rw [Real.rpow_neg hs0.le]; norm_cast,
        ← Real.rpow_add hs0]
      congr 1; norm_num
  have hint_re : IntegrableOn (fun s : ℝ ↦ s * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2)) (Ioi ε) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hε).mono' ?_ ?_
    · refine ((continuousOn_id.mul ?_).div ((continuousOn_id.pow 2).add continuousOn_const)
        fun s hs ↦ ?_).aestronglyMeasurable measurableSet_Ioi
      · exact fun s hs ↦ (ContinuousAt.rpow continuousAt_id continuousAt_const
          (Or.inl (lt_trans hε hs).ne')).continuousWithinAt
      · exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos (lt_trans hε hs)) (sq_nonneg b)).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := lt_trans hε hs
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hs0.le (Real.rpow_nonneg hs0.le _))
        (by positivity))]
      have hle : s * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2) ≤ s * s ^ (-(1 / 2 : ℝ)) / s ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hs0.le (Real.rpow_nonneg hs0.le _))
          (sq_pos_of_pos hs0) (by linarith [sq_nonneg b])
      refine hle.trans_eq ?_
      rw [show s ^ (-(3 / 2 : ℝ)) = s ^ (1 + -(1 / 2 : ℝ) - 2) by congr 1; norm_num,
        Real.rpow_sub hs0, Real.rpow_add hs0, Real.rpow_one,
        show (s ^ (2 : ℝ)) = s ^ (2 : ℕ) by norm_cast]
  have hdiff : (∫ s in Ioi ε, (s ^ (-(1 / 2 : ℝ)) : ℝ) • cayleyKernel s ζ).re -
      |(∫ s in Ioi ε, (s ^ (-(1 / 2 : ℝ)) : ℝ) • cayleyKernel s ζ).im| =
      ∫ s in Ioi ε, (s - |b|) * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2) := by
    rw [hre, him, abs_mul, abs_neg, abs_of_nonneg hpos_int, ← integral_const_mul,
      ← integral_sub hint_re (hint_b.const_mul |b|)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    ring
  rw [mem_quarterSector_iff, ← sub_nonneg, hdiff]
  by_cases hbeps : |b| ≤ ε
  · refine setIntegral_nonneg measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := lt_trans hε hs
    have hsb : 0 ≤ s - |b| := sub_nonneg.mpr (hbeps.trans (mem_Ioi.mp hs).le)
    exact div_nonneg (mul_nonneg hsb (Real.rpow_nonneg hs0.le _)) (by positivity)
  · push Not at hbeps
    have hb_ne : b ≠ 0 := fun hb0 ↦ by rw [hb0, abs_zero] at hbeps; linarith
    have hint_all := rpow_neg_half_mul_sub_abs_integrableOn hb_ne
    have hsplit : (∫ s in Ioi (0 : ℝ), (s - |b|) * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2)) =
        (∫ s in Ioc 0 ε, (s - |b|) * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2)) +
          ∫ s in Ioi ε, (s - |b|) * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2) := by
      rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi hε.le)),
        Ioc_union_Ioi_eq_Ioi hε.le]
    rw [integral_rpow_neg_half_mul_sub_abs_Ioi_zero hb_ne] at hsplit
    have heq_neg : (∫ s in Ioi ε, (s - |b|) * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2)) =
        ∫ s in Ioc 0 ε, (|b| - s) * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2) := by
      have hneg_fn : (fun s : ℝ ↦ (|b| - s) * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2)) =
          fun s : ℝ ↦ -((s - |b|) * s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + b ^ 2)) := by
        ext s; ring
      rw [hneg_fn, integral_neg]
      linarith
    rw [heq_neg]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    have hsb : 0 ≤ |b| - s := sub_nonneg.mpr (hs.2.trans hbeps.le)
    exact div_nonneg (mul_nonneg hsb (Real.rpow_nonneg hs.1.le _)) (by positivity)

end ScalarCayleyKernel

end Papers.arxiv_2504_21396
