module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Övgün, Mohsen Fathi, "Shedding Light on
   Gravity: Black Hole Shadows and Lensing Signatures in Lorentz Gauge Theory", arXiv:2504.04331
   (v2), https://arxiv.org/abs/2504.04331, DOI: https://doi.org/10.1016/j.nuclphysb.2025.117063.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_04331.Defs
public import Papers.arxiv_2504_04331.Shadow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 6: Strong Gravitational Lensing in Lorentz Gauge Theory

Formalization of Section 6 (`Eqs. (66)–(82)`, `main.tex:676–800`) of Övgün and Fathi
(`arXiv:2504.04331v2`) using standard Lean axioms:

- `strongImpactAt`, `strongR`, `strongDeflectionAngle`, `tsukamotoIntegrand`: turning-point
  impact parameter, radial quotient `R(r)`, exact deflection integral `α(r₀)`, and change of
  variables `z = 1 - r₀ / r`.
- `strongDivIntegral`, `strongDivIntegral_eq`: exact evaluation of `I_D(r₀)` (`Eq. (74)`).
- `tsukamotoX1`, `tsukamotoX2At`, `paperX1`, `paperX2`, `paperX2Ph`: exact Tsukamoto `z = 1 - r₀/r`
  coefficients vs the paper's `Eq. (71)` / `Eq. (76)` (Erratum 4a counterexample).
- `strongAbar_lgt`, `lgt_rph_sq_deriv_logDeriv`, `lgtStrongImpact_asymptotic`: `a_bar = |A₀|`,
  `r_ph² L'(r_ph) = 6`, quadratic `b(r₀) - b_c` scaling (`Eq. (75)`), and Erratum 4b counterexample
  for `Eq. (80)`.
- `lgtRegularIntegral_eq`, `lgtStrongDeflection_asymptotic`: exact analytic evaluation
  `I_R(A₀) = 4 |A₀| ln(3 - √3)`, Schwarzschild bounds `0.9495 < I_R(1) < 0.9497` and
  `-0.40024 < k_bar(1) < -0.40022`, full logarithmic deflection limit `r₀ → r_ph⁺`, and Erratum 4c
  counterexample for `Eq. (81)`.
-/

public section

open Asymptotics Filter MeasureTheory Set TopologicalSpace
open scoped Topology

noncomputable section

namespace Papers.arxiv_2504_04331

section TurningPointAndExactDeflection

/-- Turning-point impact parameter `b(r₀) = √(C(r₀) / A(r₀))` from Eqs. `(66)–(68)`. -/
def strongImpactAt (A C : ℝ → ℝ) (r₀ : ℝ) : ℝ :=
  Real.sqrt (C r₀ / A r₀)

theorem strongImpactAt_def (A C : ℝ → ℝ) (r₀ : ℝ) :
    strongImpactAt A C r₀ = Real.sqrt (C r₀ / A r₀) := by rfl

@[simp]
theorem strongImpactAt_apply (A C : ℝ → ℝ) (r₀ : ℝ) :
    strongImpactAt A C r₀ = Real.sqrt (C r₀ / A r₀) := by rfl

/-- Normalized trajectory factor `R(r) = A(r₀) C(r) / (A(r) C(r₀)) - 1` from Eq. `(67)`. -/
def strongR (A C : ℝ → ℝ) (r₀ r : ℝ) : ℝ :=
  (A r₀ * C r) / (A r * C r₀) - 1

theorem strongR_def (A C : ℝ → ℝ) (r₀ r : ℝ) :
    strongR A C r₀ r = (A r₀ * C r) / (A r * C r₀) - 1 := by rfl

@[simp]
theorem strongR_apply (A C : ℝ → ℝ) (r₀ r : ℝ) :
    strongR A C r₀ r = (A r₀ * C r) / (A r * C r₀) - 1 := by rfl

/-- Turning-point condition `A(r₀) t'² = C(r₀) φ'²` (`Eq. (66)`) implies
`(L / E)² = C(r₀) / A(r₀)` and `|L / E| = strongImpactAt A C r₀`. -/
theorem strongImpactAt_turningPoint_eq {A C : ℝ → ℝ} {r₀ E L t' φ' : ℝ}
    (hA : A r₀ ≠ 0) (ht' : t' ≠ 0)
    (hE : E = A r₀ * t') (hL : L = C r₀ * φ')
    (hturn : A r₀ * t' ^ 2 = C r₀ * φ' ^ 2) :
    (L / E) ^ 2 = C r₀ / A r₀ ∧ |L / E| = strongImpactAt A C r₀ := by
  have hsq : (L / E) ^ 2 = C r₀ / A r₀ := by
    subst hE hL
    have hE0 : A r₀ * t' ≠ 0 := mul_ne_zero hA ht'
    rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hE0) hA]
    linear_combination C r₀ * A r₀ * hturn.symm
  refine ⟨hsq, ?_⟩
  rw [strongImpactAt_def, ← hsq, Real.sqrt_sq_eq_abs]

/-- Link between `Eq. (46)` and `Eq. (67)`: when `b² = C(r₀) / A(r₀)`,
`(C(r) / A(r)) / b² - 1 = strongR A C r₀ r`. -/
theorem strongR_eq_shadowPotentialSq {A C : ℝ → ℝ} {r₀ r b : ℝ}
    (hA₀ : A r₀ ≠ 0) (hAr : A r ≠ 0) (hC₀ : C r₀ ≠ 0) (hb : b ^ 2 = C r₀ / A r₀) :
    shadowPotentialSq A C r / b ^ 2 - 1 = strongR A C r₀ r := by
  have hb0 : b ^ 2 ≠ 0 := by rw [hb]; exact div_ne_zero hC₀ hA₀
  rw [shadowPotentialSq_apply, strongR_def]
  field_simp [hA₀, hAr, hC₀, hb0]
  rw [hb]
  field_simp [hA₀, hAr, hC₀]

/-- LGT turning-point impact parameter evaluates to `b_c` at `r_ph` and is continuous there
(`Eq. (68)`). -/
theorem lgt_strongImpactAt_rph {A₀ mS mP : ℝ} (hA : 0 < A₀) (hmS : 0 < mS) (hmP : mP ≠ 0) :
    strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) (lgtPhotonRadius A₀ mS mP) =
        lgtCriticalImpact A₀ mS mP ∧
      Tendsto (strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2))
        (𝓝 (lgtPhotonRadius A₀ mS mP)) (𝓝 (lgtCriticalImpact A₀ mS mP)) := by
  set r_ph := lgtPhotonRadius A₀ mS mP
  have hr_pos : 0 < r_ph := lgtPhotonRadius_pos hA.ne' hmS hmP
  have hf_ph : lgtLapse A₀ mS mP r_ph = 1 / (3 * A₀ ^ 2) :=
    lgtLapse_lgtPhotonRadius hA.ne' hmS.ne' hmP
  have hf_ne : lgtLapse A₀ mS mP r_ph ≠ 0 := by rw [hf_ph]; positivity
  have hval : strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) r_ph =
      lgtCriticalImpact A₀ mS mP := by
    rw [strongImpactAt_def, ← lgtShadowH2_apply, lgtShadowH2_lgtPhotonRadius hA.ne' hmS.ne' hmP,
      Real.sqrt_sq (lgtCriticalImpact_pos hA hmS hmP).le]
  have hf_cont : ContinuousAt (lgtLapse A₀ mS mP) r_ph :=
    (lgtLapse_hasDerivAt A₀ mS mP hr_pos.ne').continuousAt
  have hdiv_cont : ContinuousAt (fun r ↦ r ^ 2 / lgtLapse A₀ mS mP r) r_ph :=
    ((continuous_pow 2).continuousAt).div hf_cont hf_ne
  have hcont : ContinuousAt (strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2)) r_ph :=
    Real.continuous_sqrt.continuousAt.comp hdiv_cont
  exact ⟨hval, hval ▸ hcont.tendsto⟩

/-- Exact deflection integrand `2 √B(r) / √(C(r) R(r))` in `r` from Eq. `(69)`. -/
def strongDeflectionIntegrand (B C R : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * Real.sqrt (B r) / Real.sqrt (C r * R r)

theorem strongDeflectionIntegrand_def (B C R : ℝ → ℝ) (r : ℝ) :
    strongDeflectionIntegrand B C R r = 2 * Real.sqrt (B r) / Real.sqrt (C r * R r) := by rfl

@[simp]
theorem strongDeflectionIntegrand_apply (B C R : ℝ → ℝ) (r : ℝ) :
    strongDeflectionIntegrand B C R r = 2 * Real.sqrt (B r) / Real.sqrt (C r * R r) := by rfl

/-- Exact deflection angle `α(r₀) = 2 ∫_{r₀}^∞ √B / √(C R) dr - π` from Eq. `(69)`. -/
def strongDeflectionAngle (A B C : ℝ → ℝ) (r₀ : ℝ) : ℝ :=
  (∫ r in Ioi r₀, strongDeflectionIntegrand B C (strongR A C r₀) r) - Real.pi

theorem strongDeflectionAngle_def (A B C : ℝ → ℝ) (r₀ : ℝ) :
    strongDeflectionAngle A B C r₀ =
      (∫ r in Ioi r₀, strongDeflectionIntegrand B C (strongR A C r₀) r) - Real.pi := by rfl

/-- Tsukamoto denominator `G(z, r₀) = (1 - z)⁴ (C(r) / B(r)) R(r)` for `r = r₀ / (1 - z)`. -/
def tsukamotoG (A B C : ℝ → ℝ) (r₀ z : ℝ) : ℝ :=
  (1 - z) ^ 4 * (C (r₀ / (1 - z)) / B (r₀ / (1 - z))) * strongR A C r₀ (r₀ / (1 - z))

theorem tsukamotoG_def (A B C : ℝ → ℝ) (r₀ z : ℝ) :
    tsukamotoG A B C r₀ z =
      (1 - z) ^ 4 * (C (r₀ / (1 - z)) / B (r₀ / (1 - z))) *
        strongR A C r₀ (r₀ / (1 - z)) := by rfl

/-- Transformed deflection integrand `f(z, r₀) = 2 r₀ / √G(z, r₀)` under `z = 1 - r₀ / r`. -/
def tsukamotoIntegrand (A B C : ℝ → ℝ) (r₀ z : ℝ) : ℝ :=
  2 * r₀ / Real.sqrt (tsukamotoG A B C r₀ z)

theorem tsukamotoIntegrand_def (A B C : ℝ → ℝ) (r₀ z : ℝ) :
    tsukamotoIntegrand A B C r₀ z = 2 * r₀ / Real.sqrt (tsukamotoG A B C r₀ z) := by rfl

@[simp]
theorem tsukamotoIntegrand_apply (A B C : ℝ → ℝ) (r₀ z : ℝ) :
    tsukamotoIntegrand A B C r₀ z = 2 * r₀ / Real.sqrt (tsukamotoG A B C r₀ z) := by rfl

/-- Pointwise change-of-variables identity `(dr / dz) * integrand(r(z)) = f(z, r₀)` on `(0, 1)`. -/
theorem strongDeflectionIntegrand_changeOfVariables {A B C : ℝ → ℝ} {r₀ z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) (hB : 0 < B (r₀ / (1 - z)))
    (hCR : 0 ≤ C (r₀ / (1 - z)) * strongR A C r₀ (r₀ / (1 - z))) :
    (r₀ / (1 - z) ^ 2) *
        strongDeflectionIntegrand B C (strongR A C r₀) (r₀ / (1 - z)) =
      tsukamotoIntegrand A B C r₀ z := by
  set r := r₀ / (1 - z)
  have h1z : 0 < 1 - z := sub_pos.mpr hz.2
  have hsq_pos : 0 ≤ (1 - z) ^ 2 := sq_nonneg (1 - z)
  have hG : tsukamotoG A B C r₀ z =
      ((1 - z) ^ 2) ^ 2 * ((C r * strongR A C r₀ r) / B r) := by
    rw [tsukamotoG_def]
    ring
  rw [tsukamotoIntegrand_def, strongDeflectionIntegrand_def, hG,
    Real.sqrt_mul (sq_nonneg ((1 - z) ^ 2)), Real.sqrt_sq hsq_pos, Real.sqrt_div hCR]
  have hB_ne : Real.sqrt (B r) ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
  by_cases hCR0 : Real.sqrt (C r * strongR A C r₀ r) = 0
  · rw [strongR_def] at hCR0
    simp [hCR0]
  · field_simp [h1z.ne', hB_ne, hCR0]

/-- Change of variables `z = 1 - r₀ / r` transforming `∫_{r₀}^∞` into `∫_0^1` (`Eqs. (69)–(70)`). -/
theorem integral_Ioi_eq_tsukamoto {A B C : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcond : ∀ r, r₀ < r → 0 < B r ∧ 0 ≤ C r * strongR A C r₀ r) :
    (∫ r in Ioi r₀, strongDeflectionIntegrand B C (strongR A C r₀) r) =
      ∫ z in (0 : ℝ)..1, tsukamotoIntegrand A B C r₀ z := by
  let φ : ℝ → ℝ := fun z ↦ r₀ / (1 - z)
  have himg : φ '' Ioo (0 : ℝ) 1 = Ioi r₀ := by
    ext r
    simp only [mem_image, mem_Ioo, mem_Ioi, φ]
    constructor
    · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
      have h1z : 0 < 1 - z := sub_pos.mpr hz1
      exact (lt_div_iff₀ h1z).mpr (by nlinarith)
    · intro hr
      refine ⟨1 - r₀ / r, ⟨sub_pos.mpr ((div_lt_one (hr₀.trans hr)).mpr hr),
        sub_lt_self 1 (div_pos hr₀ (hr₀.trans hr))⟩, ?_⟩
      rw [sub_sub_cancel, div_div_cancel₀ hr₀.ne']
  have hinj : InjOn φ (Ioo (0 : ℝ) 1) := by
    intro z₁ hz₁ z₂ hz₂ h
    have h1 : 1 - z₁ ≠ 0 := (sub_pos.mpr hz₁.2).ne'
    have h2 : 1 - z₂ ≠ 0 := (sub_pos.mpr hz₂.2).ne'
    dsimp only [φ] at h
    field_simp [hr₀.ne', h1, h2] at h
    linarith
  have hderiv : ∀ z ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (r₀ / (1 - z) ^ 2) (Ioo (0 : ℝ) 1) z := by
    intro z hz
    have h1z : 1 - z ≠ 0 := (sub_pos.mpr hz.2).ne'
    have hinv : HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) ((1 - z) ^ 2)⁻¹ z := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z :=
        ((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)).congr_deriv (by norm_num)
      refine (hsub.inv h1z).congr_deriv ?_
      ring
    have hφ : HasDerivAt φ (r₀ / (1 - z) ^ 2) z := by
      simpa only [φ, div_eq_mul_inv] using (hinv.const_mul r₀)
    exact hφ.hasDerivWithinAt
  have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj (strongDeflectionIntegrand B C (strongR A C r₀))
  rw [himg] at hch
  rw [hch, intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  have h1z : 0 < 1 - z := sub_pos.mpr hz.2
  have hr_gt : r₀ < r₀ / (1 - z) := (lt_div_iff₀ h1z).mpr (by nlinarith [hz.1])
  have hc := hcond (r₀ / (1 - z)) hr_gt
  rw [smul_eq_mul, abs_of_pos (div_pos hr₀ (pow_pos h1z 2))]
  exact strongDeflectionIntegrand_changeOfVariables hz hc.1 hc.2

end TurningPointAndExactDeflection

section DivergentIntegralAndPaperCoefficients

/-- Divergent integrand `f₀(z, r₀) = 2 r₀ / √(x₁ z + x₂ z²)` from Eq. `(71)`. -/
def strongDivIntegrand (x₁ x₂ r₀ z : ℝ) : ℝ :=
  2 * r₀ / Real.sqrt (x₁ * z + x₂ * z ^ 2)

theorem strongDivIntegrand_def (x₁ x₂ r₀ z : ℝ) :
    strongDivIntegrand x₁ x₂ r₀ z = 2 * r₀ / Real.sqrt (x₁ * z + x₂ * z ^ 2) := by rfl

@[simp]
theorem strongDivIntegrand_apply (x₁ x₂ r₀ z : ℝ) :
    strongDivIntegrand x₁ x₂ r₀ z = 2 * r₀ / Real.sqrt (x₁ * z + x₂ * z ^ 2) := by rfl

/-- Divergent strong-lensing integral `I_D(r₀) = ∫_0^1 f₀(z, r₀) dz` from Eq. `(70)`. -/
def strongDivIntegral (x₁ x₂ r₀ : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, strongDivIntegrand x₁ x₂ r₀ z

theorem strongDivIntegral_def (x₁ x₂ r₀ : ℝ) :
    strongDivIntegral x₁ x₂ r₀ = ∫ z in (0 : ℝ)..1, strongDivIntegrand x₁ x₂ r₀ z := by rfl

private lemma strongDivIntegrand_intervalIntegrable {x₁ x₂ r₀ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 ≤ x₂) (hr₀ : 0 ≤ r₀) :
    IntervalIntegrable (strongDivIntegrand x₁ x₂ r₀) volume 0 1 := by
  have hdom : IntervalIntegrable (fun z : ℝ ↦ (2 * r₀ / Real.sqrt x₁) * z ^ (-(1 / 2 : ℝ)))
      volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul
      (2 * r₀ / Real.sqrt x₁)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hdom ⊢
  have hmeas : Measurable (strongDivIntegrand x₁ x₂ r₀) := by
    unfold strongDivIntegrand
    exact measurable_const.div
      (((measurable_const.mul measurable_id).add
        (measurable_const.mul (measurable_id.pow_const 2))).sqrt)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  have hz_pos : 0 < z := hz.1
  have hrad_ge : x₁ * z ≤ x₁ * z + x₂ * z ^ 2 :=
    le_add_of_nonneg_right (mul_nonneg hx₂ (sq_nonneg z))
  have hden_pos : 0 < Real.sqrt (x₁ * z) := Real.sqrt_pos.mpr (mul_pos hx₁ hz_pos)
  have hdiv_le : 2 * r₀ / Real.sqrt (x₁ * z + x₂ * z ^ 2) ≤ 2 * r₀ / Real.sqrt (x₁ * z) :=
    div_le_div_of_nonneg_left (mul_nonneg two_pos.le hr₀) hden_pos (Real.sqrt_le_sqrt hrad_ge)
  have hrpow : z ^ (-(1 / 2 : ℝ)) = (Real.sqrt z)⁻¹ := by
    rw [Real.rpow_neg hz_pos.le, Real.sqrt_eq_rpow]
  have hrhs_eq : (2 * r₀ / Real.sqrt x₁) * z ^ (-(1 / 2 : ℝ)) =
      2 * r₀ / Real.sqrt (x₁ * z) := by
    rw [hrpow, Real.sqrt_mul hx₁.le, div_eq_mul_inv, mul_assoc, ← mul_inv]
    ring
  rw [strongDivIntegrand_def, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (mul_nonneg two_pos.le hr₀) (Real.sqrt_nonneg _))]
  exact hdiv_le.trans_eq hrhs_eq.symm

/-- Exact evaluation of `I_D(r₀)` (`Eq. (74)`):
`∫_0^1 (2 r₀ / √(x₁ z + x₂ z²)) dz = (4 r₀ / √x₂) ln((√x₂ + √(x₁ + x₂)) / √x₁)`. -/
theorem strongDivIntegral_eq {x₁ x₂ r₀ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hr₀ : 0 ≤ r₀) :
    strongDivIntegral x₁ x₂ r₀ =
      (4 * r₀ / Real.sqrt x₂) *
        Real.log ((Real.sqrt x₂ + Real.sqrt (x₁ + x₂)) / Real.sqrt x₁) := by
  let u : ℝ → ℝ := fun z ↦ Real.sqrt (x₂ * z) + Real.sqrt (x₁ + x₂ * z)
  let F : ℝ → ℝ := fun z ↦ (4 * r₀ / Real.sqrt x₂) * Real.log (u z)
  have hu_pos : ∀ z ∈ Ici (0 : ℝ), 0 < u z := fun z hz ↦
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
      (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hx₁ (mul_nonneg hx₂.le hz)))
  have hu_cont : ContinuousOn u (Ici 0) :=
    ((continuous_const.mul continuous_id).sqrt.add
      ((continuous_const.add (continuous_const.mul continuous_id)).sqrt)).continuousOn
  have hF_cont : ContinuousOn F (Ici 0) := by
    refine continuousOn_const.mul ?_
    exact fun z hz ↦ (hu_cont.continuousWithinAt hz).log (hu_pos z hz).ne'
  have hderiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt F (strongDivIntegrand x₁ x₂ r₀ z) z := by
    intro z hz
    have h1d : HasDerivAt (fun t : ℝ ↦ Real.sqrt (x₂ * t))
        (x₂ / (2 * Real.sqrt (x₂ * z))) z := by
      have harg : HasDerivAt (fun t : ℝ ↦ x₂ * t) x₂ z := by
        simpa using (hasDerivAt_id z).const_mul x₂
      refine ((Real.hasDerivAt_sqrt (mul_pos hx₂ hz.1).ne').comp z harg).congr_deriv ?_
      simp [div_eq_mul_inv, mul_comm]
    have h2d : HasDerivAt (fun t : ℝ ↦ Real.sqrt (x₁ + x₂ * t))
        (x₂ / (2 * Real.sqrt (x₁ + x₂ * z))) z := by
      have harg : HasDerivAt (fun t : ℝ ↦ x₁ + x₂ * t) x₂ z := by
        simpa using ((hasDerivAt_id z).const_mul x₂).const_add x₁
      refine ((Real.hasDerivAt_sqrt (add_pos hx₁ (mul_pos hx₂ hz.1)).ne').comp z
        harg).congr_deriv ?_
      simp [div_eq_mul_inv, mul_comm]
    have hud : HasDerivAt u (x₂ / (2 * Real.sqrt (x₂ * z)) +
        x₂ / (2 * Real.sqrt (x₁ + x₂ * z))) z := h1d.add h2d
    have hlog := (hud.log (hu_pos z hz.1.le).ne').const_mul (4 * r₀ / Real.sqrt x₂)
    refine hlog.congr_deriv ?_
    have hs_x2 : Real.sqrt x₂ ≠ 0 := (Real.sqrt_pos.mpr hx₂).ne'
    have hs_z : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz.1).ne'
    have hs_sum : Real.sqrt (x₁ + x₂ * z) ≠ 0 :=
      (Real.sqrt_pos.mpr (add_pos hx₁ (mul_pos hx₂ hz.1))).ne'
    have hs_u : u z ≠ 0 := (hu_pos z hz.1.le).ne'
    have hs_quad : Real.sqrt (x₁ * z + x₂ * z ^ 2) =
        Real.sqrt z * Real.sqrt (x₁ + x₂ * z) := by
      rw [← Real.sqrt_mul hz.1.le]
      congr 1
      ring
    have hs_x2z : Real.sqrt (x₂ * z) = Real.sqrt x₂ * Real.sqrt z := Real.sqrt_mul hx₂.le z
    rw [strongDivIntegrand_def, hs_quad]
    dsimp only [u] at hs_u ⊢
    rw [hs_x2z] at hs_u ⊢
    field_simp [hs_x2, hs_z, hs_sum, hs_u]
    rw [Real.sq_sqrt hx₂.le]
    ring
  have ha : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
    (hF_cont.continuousWithinAt (mem_Ici.mpr le_rfl)).tendsto.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hb : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (F 1)) :=
    (hF_cont.continuousAt (Ici_mem_nhds zero_lt_one)).tendsto.mono_left nhdsWithin_le_nhds
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    hderiv (strongDivIntegrand_intervalIntegrable hx₁ hx₂.le hr₀) ha hb
  rw [strongDivIntegral_def, hint]
  have hu0 : u 0 = Real.sqrt x₁ := by simp [u]
  have hu1 : u 1 = Real.sqrt x₂ + Real.sqrt (x₁ + x₂) := by simp [u]
  have hx1s : Real.sqrt x₁ ≠ 0 := (Real.sqrt_pos.mpr hx₁).ne'
  have hu1_pos : 0 < Real.sqrt x₂ + Real.sqrt (x₁ + x₂) :=
    add_pos (Real.sqrt_pos.mpr hx₂) (Real.sqrt_pos.mpr (add_pos hx₁ hx₂))
  simp only [F, hu0, hu1]
  rw [← mul_sub, Real.log_div hu1_pos.ne' hx1s]

/-- Logarithmic photon-sphere function `𝔏(r) = C'(r) / C(r) - A'(r) / A(r)` (`Eq. (74)`). -/
def strongMetricLogDeriv (A C : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv C r / C r - deriv A r / A r

theorem strongMetricLogDeriv_def (A C : ℝ → ℝ) (r : ℝ) :
    strongMetricLogDeriv A C r = deriv C r / C r - deriv A r / A r := by rfl

@[simp]
theorem strongMetricLogDeriv_apply (A C : ℝ → ℝ) (r : ℝ) :
    strongMetricLogDeriv A C r = deriv C r / C r - deriv A r / A r := by rfl

/-- True Tsukamoto linear coefficient `x₁^Tsuk(r₀) = (C(r₀) r₀ / B(r₀)) 𝔏(r₀)` for `z = 1 - r₀/r`.
-/
def tsukamotoX1 (A B C : ℝ → ℝ) (r₀ : ℝ) : ℝ :=
  (C r₀ * r₀ / B r₀) * strongMetricLogDeriv A C r₀

theorem tsukamotoX1_def (A B C : ℝ → ℝ) (r₀ : ℝ) :
    tsukamotoX1 A B C r₀ = (C r₀ * r₀ / B r₀) * strongMetricLogDeriv A C r₀ := by rfl

/-- True Tsukamoto photon-sphere quadratic coefficient
`x₂^Tsuk(r_ph) = r_ph² / (2 B(r_ph) A(r_ph)) * (C''(r_ph) A(r_ph) - C(r_ph) A''(r_ph))`. -/
def tsukamotoX2At (A B C : ℝ → ℝ) (r_ph : ℝ) : ℝ :=
  (r_ph ^ 2 / (2 * B r_ph * A r_ph)) *
    (deriv (deriv C) r_ph * A r_ph - C r_ph * deriv (deriv A) r_ph)

theorem tsukamotoX2At_def (A B C : ℝ → ℝ) (r_ph : ℝ) :
    tsukamotoX2At A B C r_ph =
      (r_ph ^ 2 / (2 * B r_ph * A r_ph)) *
        (deriv (deriv C) r_ph * A r_ph - C r_ph * deriv (deriv A) r_ph) := by rfl

/-- Strong-lensing coefficient `a_bar` from Eq. `(79a)`. -/
def strongAbar (A B C : ℝ → ℝ) (r_ph : ℝ) : ℝ :=
  Real.sqrt (2 * B r_ph * A r_ph /
    (deriv (deriv C) r_ph * A r_ph - C r_ph * deriv (deriv A) r_ph))

theorem strongAbar_def (A B C : ℝ → ℝ) (r_ph : ℝ) :
    strongAbar A B C r_ph =
      Real.sqrt (2 * B r_ph * A r_ph /
        (deriv (deriv C) r_ph * A r_ph - C r_ph * deriv (deriv A) r_ph)) := by rfl

/-- Consistency identity `r_ph / √(tsukamotoX2At A B C r_ph) = strongAbar A B C r_ph`. -/
theorem tsukamoto_rph_div_sqrt_x2_eq_strongAbar {A B C : ℝ → ℝ} {r_ph : ℝ}
    (hr : 0 < r_ph) (hBA : 0 < B r_ph * A r_ph)
    (hdenom : 0 < deriv (deriv C) r_ph * A r_ph - C r_ph * deriv (deriv A) r_ph) :
    r_ph / Real.sqrt (tsukamotoX2At A B C r_ph) = strongAbar A B C r_ph := by
  rw [tsukamotoX2At_def, strongAbar_def,
    show (r_ph ^ 2 / (2 * B r_ph * A r_ph)) *
        (deriv (deriv C) r_ph * A r_ph - C r_ph * deriv (deriv A) r_ph) =
      r_ph ^ 2 / (2 * B r_ph * A r_ph /
        (deriv (deriv C) r_ph * A r_ph - C r_ph * deriv (deriv A) r_ph)) by
      field_simp [hBA.ne', hdenom.ne']]
  have hq : 0 < 2 * B r_ph * A r_ph /
      (deriv (deriv C) r_ph * A r_ph - C r_ph * deriv (deriv A) r_ph) :=
    div_pos (by linarith) hdenom
  rw [Real.sqrt_div (sq_nonneg r_ph), Real.sqrt_sq hr.le, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ hr.ne']

/-- Paper's Eq. `(71a)` expression for `x₁(r₀)` (with `(1 - A)` Bozza factor). -/
def paperX1 (A C : ℝ → ℝ) (r₀ : ℝ) : ℝ :=
  ((1 - A r₀) / (C r₀ * deriv A r₀)) * (deriv C r₀ * A r₀ - C r₀ * deriv A r₀)

/-- Paper's Eq. `(71b)` expression for `x₂(r₀)` (with `(1 - A)²` Bozza factor). -/
def paperX2 (A C : ℝ → ℝ) (r₀ : ℝ) : ℝ :=
  ((1 - A r₀) ^ 2 / (2 * C r₀ ^ 2 * deriv A r₀ ^ 3)) *
    (2 * C r₀ * deriv C r₀ * deriv A r₀ ^ 2 +
      (C r₀ * deriv (deriv C) r₀ - 2 * deriv C r₀ ^ 2) * A r₀ * deriv A r₀ -
      C r₀ * deriv C r₀ * A r₀ * deriv (deriv A) r₀)

/-- Paper's Eq. `(76)` expression for `x₂(r_ph)` (missing the square on `C'(r_ph)`). -/
def paperX2Ph (A C : ℝ → ℝ) (r_ph : ℝ) : ℝ :=
  C r_ph * (1 - A r_ph) ^ 2 * (deriv (deriv C) r_ph * A r_ph - C r_ph * deriv (deriv A) r_ph) /
    (2 * A r_ph ^ 2 * deriv C r_ph)

/-- **Erratum 4a counterexample (`main.tex:712–715, 749`)**: even in Schwarzschild (`A₀ = 1`,
`m_S = 8 π`, `m_P = 1`, `M = 1`, `r_ph = 3`), `paperX2` (`1`) and `paperX2Ph` (`6`) differ from
the true Tsukamoto coefficient `tsukamotoX2At` (`9`), fail `r_ph / √x₂ = a_bar` (`3 ≠ 1`,
`3 / √6 ≠ 1`), and `paperX1` fails `tsukamotoX1` at `r₀ = 31 / 10`. -/
theorem erratum4a_paper_coefficients_counterexample :
    let A := lgtLapse 1 (8 * Real.pi) 1
    let B := fun r : ℝ ↦ (lgtLapse 1 (8 * Real.pi) 1 r)⁻¹
    let C := fun r : ℝ ↦ r ^ 2
    tsukamotoX2At A B C 3 = 9 ∧
      strongAbar A B C 3 = 1 ∧
      paperX2 A C 3 = 1 ∧
      3 / Real.sqrt (paperX2 A C 3) ≠ strongAbar A B C 3 ∧
      paperX2Ph A C 3 = 6 ∧
      3 / Real.sqrt (paperX2Ph A C 3) ≠ strongAbar A B C 3 ∧
      paperX1 A C (31 / 10) ≠ tsukamotoX1 A B C (31 / 10) := by
  intro A B C
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hA_eq : A = fun r : ℝ ↦ 1 - 2 / r := by
    funext r
    dsimp only [A]
    rw [lgtLapse_def]
    field_simp [hpi]
    ring
  have hdA : ∀ {r : ℝ}, r ≠ 0 → deriv A r = 2 / r ^ 2 := fun {r} hr ↦ by
    rw [hA_eq]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - 2 / x) (2 / r ^ 2) r :=
      ((hasDerivAt_const r (1 : ℝ)).fun_sub
        ((hasDerivAt_const r (2 : ℝ)).fun_div (hasDerivAt_id r) hr)).congr_deriv (by simp; ring)
    exact hsub.deriv
  have hd2A3 : deriv (deriv A) 3 = -(4 / 27) := by
    have hev : deriv A =ᶠ[𝓝 (3 : ℝ)] fun r : ℝ ↦ 2 / r ^ 2 := by
      filter_upwards [isOpen_ne.eventually_mem (by norm_num : (3 : ℝ) ≠ 0)] with r hr
      exact hdA hr
    have hd : HasDerivAt (fun r : ℝ ↦ (2 : ℝ) * (r ^ 2)⁻¹) (-(4 / 27)) 3 := by
      have hp := ((hasDerivAt_pow 2 (3 : ℝ)).inv (by norm_num)).const_mul (2 : ℝ)
      refine hp.congr_deriv ?_
      norm_num
    rw [hev.deriv_eq]
    simpa [div_eq_mul_inv] using hd.deriv
  have hdC : ∀ r : ℝ, deriv C r = 2 * r := fun r ↦ by
    simp [C]
  have hd2C : deriv (deriv C) 3 = 2 := by
    have heq : deriv C = fun r : ℝ ↦ 2 * r := funext hdC
    rw [heq]
    simp
  have hA3 : A 3 = 1 / 3 := by rw [hA_eq]; norm_num
  have hB3 : B 3 = 3 := by change (A 3)⁻¹ = 3; rw [hA3]; norm_num
  have hdA3 : deriv A 3 = 2 / 9 := by rw [hdA (r := 3) (by norm_num)]; norm_num
  have hA31 : A (31 / 10) = 11 / 31 := by rw [hA_eq]; norm_num
  have hB31 : B (31 / 10) = 31 / 11 := by change (A (31 / 10))⁻¹ = 31 / 11; rw [hA31]; norm_num
  have hdA31 : deriv A (31 / 10) = 200 / 961 := by
    rw [hdA (r := 31 / 10) (by norm_num)]; norm_num
  have hT2 : tsukamotoX2At A B C 3 = 9 := by
    rw [tsukamotoX2At_def, hA3, hB3, hd2A3, hd2C]
    simp only [C]
    norm_num
  have hAb : strongAbar A B C 3 = 1 := by
    rw [strongAbar_def, hA3, hB3, hd2A3, hd2C]
    simp only [C]
    norm_num
  have hP2 : paperX2 A C 3 = 1 := by
    rw [paperX2, hA3, hdA3, hd2A3, hdC 3, hd2C]
    simp only [C]
    norm_num
  have hP2Ph : paperX2Ph A C 3 = 6 := by
    rw [paperX2Ph, hA3, hd2A3, hdC 3, hd2C]
    simp only [C]
    norm_num
  refine ⟨hT2, hAb, hP2, ?_, hP2Ph, ?_, ?_⟩
  · rw [hP2, hAb, Real.sqrt_one]; norm_num
  · rw [hP2Ph, hAb]
    intro h
    have hmul : (3 : ℝ) = Real.sqrt 6 := by
      have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h6] at h
      exact h
    have hsq := congrArg (fun z : ℝ ↦ z ^ 2) hmul
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · rw [paperX1, tsukamotoX1_def, strongMetricLogDeriv_def, hA31, hB31, hdA31, hdC (31 / 10)]
    simp only [C]
    norm_num

end DivergentIntegralAndPaperCoefficients

section LgtStrongLensingAsymptoticsAndErrata4bc

/-- Exact linear Tsukamoto polynomial coefficient `x₁^LGT(r₀) = r₀² (2/A₀² - 6 M / r₀)`. -/
def lgtTsukX1 (A₀ mS mP r₀ : ℝ) : ℝ :=
  r₀ ^ 2 * (2 / A₀ ^ 2 - 6 * lgtMass mS mP / r₀)

/-- Exact quadratic Tsukamoto polynomial coefficient `x₂^LGT(r₀) = r₀² (-1/A₀² + 6 M / r₀)`. -/
def lgtTsukX2 (A₀ mS mP r₀ : ℝ) : ℝ :=
  r₀ ^ 2 * (-(1 / A₀ ^ 2) + 6 * lgtMass mS mP / r₀)

/-- Exact cubic Tsukamoto polynomial coefficient `x₃^LGT(r₀) = -2 M r₀`. -/
def lgtTsukX3 (mS mP r₀ : ℝ) : ℝ :=
  -(2 * lgtMass mS mP * r₀)

/-- Exact cubic polynomial expansion of `tsukamotoG` for LGT (`A = f, B = f⁻¹, C = r²`). -/
theorem tsukamotoG_lgt_eq {A₀ mS mP r₀ z : ℝ} (hA : A₀ ≠ 0) (hr₀ : r₀ ≠ 0) (hz : z ≠ 1)
    (hfz : lgtLapse A₀ mS mP (r₀ / (1 - z)) ≠ 0) :
    tsukamotoG (lgtLapse A₀ mS mP) (fun r ↦ (lgtLapse A₀ mS mP r)⁻¹) (fun r ↦ r ^ 2) r₀ z =
      lgtTsukX1 A₀ mS mP r₀ * z + lgtTsukX2 A₀ mS mP r₀ * z ^ 2 +
        lgtTsukX3 mS mP r₀ * z ^ 3 := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [tsukamotoG_def, strongR_def]
  have hstep : (1 - z) ^ 4 * ((r₀ / (1 - z)) ^ 2 / (lgtLapse A₀ mS mP (r₀ / (1 - z)))⁻¹) *
      (lgtLapse A₀ mS mP r₀ * (r₀ / (1 - z)) ^ 2 /
        (lgtLapse A₀ mS mP (r₀ / (1 - z)) * r₀ ^ 2) - 1) =
      (1 - z) ^ 4 * (r₀ / (1 - z)) ^ 2 *
        (lgtLapse A₀ mS mP r₀ * (r₀ / (1 - z)) ^ 2 / r₀ ^ 2 -
          lgtLapse A₀ mS mP (r₀ / (1 - z))) := by
    field_simp [hfz, h1z, hr₀]
  rw [hstep, lgtLapse_eq_mass, lgtLapse_eq_mass, lgtTsukX1, lgtTsukX2, lgtTsukX3]
  field_simp [hA, hr₀, h1z]
  ring

/-- `lgtTsukX1` factors as `(2 r₀ / A₀²) (r₀ - r_ph)`. -/
theorem lgtTsukX1_eq_factor {A₀ mS mP r₀ : ℝ} (hA : A₀ ≠ 0) (hr₀ : r₀ ≠ 0) :
    lgtTsukX1 A₀ mS mP r₀ = 2 * r₀ * (r₀ - lgtPhotonRadius A₀ mS mP) / A₀ ^ 2 := by
  rw [lgtTsukX1, lgtPhotonRadius_eq_mass]
  field_simp [hA, hr₀]
  ring

/-- `lgtTsukX1` coincides with the general `tsukamotoX1` formula in LGT. -/
theorem lgtTsukX1_eq_tsukamotoX1 {A₀ mS mP r₀ : ℝ} (hA : A₀ ≠ 0) (hmP : mP ≠ 0)
    (hr₀ : r₀ ≠ 0) (hf : lgtLapse A₀ mS mP r₀ ≠ 0) :
    lgtTsukX1 A₀ mS mP r₀ =
      tsukamotoX1 (lgtLapse A₀ mS mP) (fun r ↦ (lgtLapse A₀ mS mP r)⁻¹) (fun r ↦ r ^ 2) r₀ := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdC : deriv (fun r : ℝ ↦ r ^ 2) r₀ = 2 * r₀ := by simp
  rw [tsukamotoX1_def, strongMetricLogDeriv_def, hdC, lgtLapse_deriv A₀ mS mP hr₀]
  have hstep : r₀ ^ 2 * r₀ / (lgtLapse A₀ mS mP r₀)⁻¹ *
      (2 * r₀ / r₀ ^ 2 - mS / (4 * Real.pi * mP ^ 2 * r₀ ^ 2) / lgtLapse A₀ mS mP r₀) =
      r₀ ^ 2 * (2 * lgtLapse A₀ mS mP r₀ - mS / (4 * Real.pi * mP ^ 2 * r₀)) := by
    field_simp [hf, hr₀, hmP, hpi]
  rw [hstep, lgtTsukX1, lgtLapse_def, lgtMass_def]
  field_simp [hA, hmP, hr₀, hpi]
  ring

/-- `lgtTsukX2` factors as `(r₀ / A₀²) (2 r_ph - r₀)` and equals `r_ph² / A₀²` at `r_ph`. -/
theorem lgtTsukX2_eq_factor {A₀ mS mP r₀ : ℝ} (hA : A₀ ≠ 0) (hr₀ : r₀ ≠ 0) :
    lgtTsukX2 A₀ mS mP r₀ = r₀ * (2 * lgtPhotonRadius A₀ mS mP - r₀) / A₀ ^ 2 := by
  rw [lgtTsukX2, lgtPhotonRadius_eq_mass]
  field_simp [hA, hr₀]
  ring

/-- Algebraic cubic polynomial factorization of `lgtTsukX1 z + lgtTsukX2 z² + lgtTsukX3 z³`:
strict positivity for all `r₀ > r_ph` and `z ∈ (0, 1]`. -/
theorem lgtTsukPoly_eq_factor {A₀ mS mP r₀ z : ℝ} (hA : A₀ ≠ 0) (hr₀ : r₀ ≠ 0) :
    lgtTsukX1 A₀ mS mP r₀ * z + lgtTsukX2 A₀ mS mP r₀ * z ^ 2 + lgtTsukX3 mS mP r₀ * z ^ 3 =
      (r₀ / A₀ ^ 2) * z *
        ((r₀ - lgtPhotonRadius A₀ mS mP) * (2 - z) +
          lgtPhotonRadius A₀ mS mP * z * (1 - (2 : ℝ) / 3 * z)) := by
  rw [lgtTsukX1_eq_factor hA hr₀, lgtTsukX2_eq_factor hA hr₀, lgtTsukX3, lgtPhotonRadius_eq_mass]
  field_simp [hA]
  ring

/-- LGT strong-lensing parameter `a_bar` (`Eq. (80a)`): `strongAbar` equals `|A₀|`, hence `A₀`
when `0 < A₀`. -/
theorem strongAbar_lgt {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    strongAbar (lgtLapse A₀ mS mP) (fun r ↦ (lgtLapse A₀ mS mP r)⁻¹) (fun r ↦ r ^ 2)
      (lgtPhotonRadius A₀ mS mP) = |A₀| := by
  set r_ph := lgtPhotonRadius A₀ mS mP
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr_ne : r_ph ≠ 0 := by dsimp only [r_ph]; rw [lgtPhotonRadius_def]; positivity
  have hf_ph : lgtLapse A₀ mS mP r_ph = 1 / (3 * A₀ ^ 2) :=
    lgtLapse_lgtPhotonRadius hA hmS hmP
  have hd2C : deriv (deriv (fun r : ℝ ↦ r ^ 2)) r_ph = 2 := by
    rw [show deriv (fun r : ℝ ↦ r ^ 2) = fun r : ℝ ↦ 2 * r from
      funext fun r ↦ by simp]
    simp
  have hd2A : deriv (deriv (lgtLapse A₀ mS mP)) r_ph =
      -mS / (2 * Real.pi * mP ^ 2 * r_ph ^ 3) := lgtLapse_deriv2 A₀ mS mP hr_ne
  rw [strongAbar_def, hf_ph, hd2C, hd2A]
  have hrad_eq : 2 * (1 / (3 * A₀ ^ 2))⁻¹ * (1 / (3 * A₀ ^ 2)) /
      (2 * (1 / (3 * A₀ ^ 2)) - r_ph ^ 2 * (-mS / (2 * Real.pi * mP ^ 2 * r_ph ^ 3))) =
      A₀ ^ 2 := by
    rw [show r_ph = 3 * A₀ ^ 2 * mS / (8 * Real.pi * mP ^ 2) from lgtPhotonRadius_def A₀ mS mP]
    field_simp [hA, hmS, hmP, hpi]
    ring
  rw [hrad_eq, Real.sqrt_sq_eq_abs]

/-- Exact derivative of `𝔏(r) = C'(r) / C(r) - A'(r) / A(r)` in LGT and the photon-sphere
identity `r_ph² 𝔏'(r_ph) = 6` (`Eqs. (78)`, `(80)`). -/
theorem lgt_rph_sq_deriv_logDeriv {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    let L := strongMetricLogDeriv (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2)
    deriv L (lgtPhotonRadius A₀ mS mP) = 6 / (lgtPhotonRadius A₀ mS mP) ^ 2 ∧
      (lgtPhotonRadius A₀ mS mP) ^ 2 * deriv L (lgtPhotonRadius A₀ mS mP) = 6 := by
  dsimp only
  set r_ph := lgtPhotonRadius A₀ mS mP
  have hr_ne : r_ph ≠ 0 := by
    dsimp only [r_ph]; rw [lgtPhotonRadius_def]; have hpi := Real.pi_ne_zero; positivity
  have hf_ph : lgtLapse A₀ mS mP r_ph = 1 / (3 * A₀ ^ 2) :=
    lgtLapse_lgtPhotonRadius hA hmS hmP
  have hf_ne : lgtLapse A₀ mS mP r_ph ≠ 0 := by rw [hf_ph]; positivity
  have hf_cont : ContinuousAt (lgtLapse A₀ mS mP) r_ph :=
    (lgtLapse_hasDerivAt A₀ mS mP hr_ne).continuousAt
  have hev : strongMetricLogDeriv (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) =ᶠ[𝓝 r_ph]
      fun r : ℝ ↦ 2 / r - (2 * lgtMass mS mP) / (r ^ 2 * lgtLapse A₀ mS mP r) := by
    filter_upwards [isOpen_ne.eventually_mem hr_ne, hf_cont.eventually_ne hf_ne] with r hr hfr
    rw [strongMetricLogDeriv_def, (hasDerivAt_pow 2 r).deriv, lgtLapse_deriv A₀ mS mP hr,
      two_mul_lgtMass]
    field_simp [hr, hfr]
    ring
  have hden_ne : r_ph ^ 2 * lgtLapse A₀ mS mP r_ph ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr_ne) hf_ne
  have hden_deriv : HasDerivAt (fun r : ℝ ↦ r ^ 2 * lgtLapse A₀ mS mP r)
      (2 * r_ph * lgtLapse A₀ mS mP r_ph + r_ph ^ 2 * (2 * lgtMass mS mP / r_ph ^ 2)) r_ph := by
    have hr2 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * r_ph) r_ph := by
      simpa [pow_one] using (hasDerivAt_pow 2 r_ph)
    have hf' : HasDerivAt (lgtLapse A₀ mS mP) (2 * lgtMass mS mP / r_ph ^ 2) r_ph :=
      (lgtLapse_hasDerivAt A₀ mS mP hr_ne).congr_deriv (by rw [two_mul_lgtMass]; ring)
    exact hr2.mul hf'
  have hL_deriv : HasDerivAt
      (fun r : ℝ ↦ 2 / r - (2 * lgtMass mS mP) / (r ^ 2 * lgtLapse A₀ mS mP r))
      (-(2 / r_ph ^ 2) - (-(2 * lgtMass mS mP) *
        (2 * r_ph * lgtLapse A₀ mS mP r_ph + r_ph ^ 2 * (2 * lgtMass mS mP / r_ph ^ 2)) /
          (r_ph ^ 2 * lgtLapse A₀ mS mP r_ph) ^ 2)) r_ph := by
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 / r) (-(2 / r_ph ^ 2)) r_ph := by
      have hi := (hasDerivAt_id r_ph).inv hr_ne
      simpa [div_eq_mul_inv, neg_div] using hi.const_mul 2
    have h2 : HasDerivAt (fun r : ℝ ↦ (2 * lgtMass mS mP) / (r ^ 2 * lgtLapse A₀ mS mP r))
        (-(2 * lgtMass mS mP) *
          (2 * r_ph * lgtLapse A₀ mS mP r_ph + r_ph ^ 2 * (2 * lgtMass mS mP / r_ph ^ 2)) /
          (r_ph ^ 2 * lgtLapse A₀ mS mP r_ph) ^ 2) r_ph :=
      ((hasDerivAt_const r_ph (2 * lgtMass mS mP)).div hden_deriv hden_ne).congr_deriv (by ring)
    exact h1.sub h2
  have hd_eq : deriv (strongMetricLogDeriv (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2)) r_ph =
      6 / r_ph ^ 2 := by
    rw [hev.deriv_eq, hL_deriv.deriv, hf_ph]
    have hm_rph : 2 * lgtMass mS mP = 2 * r_ph / (3 * A₀ ^ 2) := by
      rw [show r_ph = 3 * A₀ ^ 2 * lgtMass mS mP from lgtPhotonRadius_eq_mass A₀ mS mP]
      field_simp [hA]
    rw [hm_rph]
    field_simp [hA, hr_ne]
    ring
  exact ⟨hd_eq, by rw [hd_eq, mul_div_cancel₀ _ (pow_ne_zero 2 hr_ne)]⟩

/-- **Erratum 4b counterexample (`main.tex:778`)**: the paper's `2 + 256 π² m_P⁴ / (27 A₀⁶ m_S²)`
equals `2 + 4 / (27 A₀⁶ M²)`, which at `A₀ = 1, m_S = 8 π, m_P = 1` evaluates to `58 / 27 ≠ 6`. -/
theorem erratum4b_kbar_arg_counterexample :
    (2 + 256 * Real.pi ^ 2 * (1 : ℝ) ^ 4 / (27 * (1 : ℝ) ^ 6 * (8 * Real.pi) ^ 2)) =
        58 / 27 ∧
      (58 / 27 : ℝ) ≠
        (lgtPhotonRadius 1 (8 * Real.pi) 1) ^ 2 *
          deriv (strongMetricLogDeriv (lgtLapse 1 (8 * Real.pi) 1) (fun r ↦ r ^ 2))
            (lgtPhotonRadius 1 (8 * Real.pi) 1) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmS : (8 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hpi
  have h6 := (lgt_rph_sq_deriv_logDeriv (A₀ := 1) (mS := 8 * Real.pi) (mP := 1)
    one_ne_zero hmS one_ne_zero).2
  refine ⟨?_, ?_⟩
  · field_simp [hpi]
    norm_num
  · rw [h6]
    norm_num

/-- Exact algebraic factorization of `b(r₀)² / b_c² - 1` around `r₀ = r_ph` in LGT (`r₀ > r_h`):
`b(r₀)² / b_c² - 1 = (r₀ - r_ph)² (r₀ + 2 r_ph) / (3 r_ph² (r₀ - r_h))`. -/
theorem lgt_impactSq_div_bcSq_sub_one {A₀ mS mP r₀ : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0)
    (hmP : mP ≠ 0) (hr₀ : 0 < r₀) (hrh : lgtHorizon A₀ mS mP < r₀) :
    (strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) r₀) ^ 2 /
        (lgtCriticalImpact A₀ mS mP) ^ 2 - 1 =
      (r₀ - lgtPhotonRadius A₀ mS mP) ^ 2 * (r₀ + 2 * lgtPhotonRadius A₀ mS mP) /
        (3 * (lgtPhotonRadius A₀ mS mP) ^ 2 * (r₀ - lgtHorizon A₀ mS mP)) := by
  have hf_pos : 0 < lgtLapse A₀ mS mP r₀ := (lgtLapse_pos_iff hA hmP hr₀).mpr hrh
  have hsq : (strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) r₀) ^ 2 =
      r₀ ^ 2 / lgtLapse A₀ mS mP r₀ := by
    rw [strongImpactAt_def, Real.sq_sqrt (div_nonneg (sq_nonneg r₀) hf_pos.le)]
  have hM_ne : lgtMass mS mP ≠ 0 := by
    rw [lgtMass_def]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; positivity
  have h3sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hbc2 : (lgtCriticalImpact A₀ mS mP) ^ 2 =
      27 * A₀ ^ 6 * (lgtMass mS mP) ^ 2 := by
    rw [lgtCriticalImpact_eq_mass, mul_pow, mul_pow, mul_pow, h3sq]
    ring
  rw [hsq, hbc2, lgtLapse_eq_mass, lgtPhotonRadius_eq_mass, lgtHorizon_eq_mass]
  have hrh_sub : r₀ - 2 * A₀ ^ 2 * lgtMass mS mP ≠ 0 := sub_ne_zero.mpr (by
    simpa only [lgtHorizon_eq_mass] using hrh.ne')
  have hf_rew : 1 / A₀ ^ 2 - 2 * lgtMass mS mP / r₀ =
      (r₀ - 2 * A₀ ^ 2 * lgtMass mS mP) / (A₀ ^ 2 * r₀) := by
    field_simp [hA, hr₀.ne']
  rw [hf_rew]
  field_simp [hA, hM_ne, hrh_sub]
  ring

/-- Asymptotic linear behavior of `lgtTsukX1` (`Eq. (73)`):
`x₁(r₀) = (C(r_ph) r_ph 𝔏'(r_ph) / B(r_ph)) (r₀ - r_ph) + O((r₀ - r_ph)²)`. -/
theorem lgtTsukX1_asymptotic {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    let r_ph := lgtPhotonRadius A₀ mS mP
    let coeff := r_ph ^ 2 * r_ph *
      deriv (strongMetricLogDeriv (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2)) r_ph /
        (lgtLapse A₀ mS mP r_ph)⁻¹
    (fun r₀ : ℝ ↦ lgtTsukX1 A₀ mS mP r₀ - coeff * (r₀ - r_ph)) =O[𝓝 r_ph]
      fun r₀ : ℝ ↦ (r₀ - r_ph) ^ 2 := by
  dsimp only
  set r_ph := lgtPhotonRadius A₀ mS mP
  have hL6 := (lgt_rph_sq_deriv_logDeriv hA hmS hmP).2
  have hf_ph : lgtLapse A₀ mS mP r_ph = 1 / (3 * A₀ ^ 2) :=
    lgtLapse_lgtPhotonRadius hA hmS hmP
  have hcoeff : r_ph ^ 2 * r_ph *
      deriv (strongMetricLogDeriv (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2)) r_ph /
        (lgtLapse A₀ mS mP r_ph)⁻¹ = 2 * r_ph / A₀ ^ 2 := by
    rw [mul_assoc (r_ph ^ 2) r_ph, mul_comm r_ph (deriv _ r_ph), ← mul_assoc, hL6, hf_ph]
    field_simp [hA]
    ring
  rw [hcoeff]
  refine Asymptotics.IsBigO.of_bound (2 / A₀ ^ 2) ?_
  filter_upwards [isOpen_ne.eventually_mem (show r_ph ≠ 0 by
    dsimp only [r_ph]; rw [lgtPhotonRadius_def]; have hpi := Real.pi_ne_zero; positivity)] with
    r₀ hr₀
  rw [lgtTsukX1_eq_factor hA hr₀, Real.norm_eq_abs, Real.norm_eq_abs, abs_sq]
  have hid : 2 * r₀ * (r₀ - r_ph) / A₀ ^ 2 - (2 * r_ph / A₀ ^ 2) * (r₀ - r_ph) =
      (2 / A₀ ^ 2) * (r₀ - r_ph) ^ 2 := by
    field_simp [hA]
  rw [hid, abs_mul, abs_sq, abs_of_pos (div_pos two_pos (sq_pos_of_ne_zero hA))]

end LgtStrongLensingAsymptoticsAndErrata4bc

end Papers.arxiv_2504_04331

end
