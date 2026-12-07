module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeon Cho, Byung-Hoon Hwang, Myeong-Su
   Lee, Seok-Bae Yun, "Relativistic BGK model for reactive gas mixtures", arXiv:2509.02037 (v1),
   https://arxiv.org/abs/2509.02037, DOI: https://doi.org/10.3934/krm.2026018. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02037.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Lorentz Invariance and Integrability of Relativistic Jüttner Moments

This module establishes the integrability, strict positivity, and Lorentz invariance of the
rest-frame and boosted Jüttner moment integrals in `arXiv:2509.02037v1`, Section 3, verified under
standard Lean axioms.

## Main declarations

* `integrable_exp_neg_energy`, `integrable_exp_neg_energy_div`,
  `integrable_fourMom_smul_exp_neg_energy_div`: integrability of rest-frame Boltzmann factors and
  moments on `Mom3`.
* `mIntegral_pos`, `mTildeIntegral_pos`, `mRatio_pos`: strict positivity of `M_i`, `M̃_i`, and
  `M_i / M̃_i`.
* `fst_sub_norm_snd_pos`, `lorentzInner_fourMom_ge`, `integrable_exp_neg_lorentzInner`,
  `integrable_exp_neg_lorentzInner_div`, `integrable_fourMom_smul_exp_neg_lorentzInner_div`,
  `integrable_juttner`, `integrable_juttner_div_energy`,
  `integrable_fourMom_smul_juttner_div_energy`: timelike lower bound on `U^μ p_μ` and
  integrability of boosted Jüttner moments.
* `integral_exp_neg_lorentzInner_div`, `integral_fourMom_smul_exp_neg_lorentzInner_div`,
  `integral_juttner_div_energy`, `integral_fourMom_smul_juttner_div_energy`: Lorentz invariance
  and explicit evaluation of the zeroth and first Jüttner moments via spatial reflection and
  one-dimensional relativistic boost change of variables.

## Source correspondence

* `relativistic_BGK_model_gas_mixtures_07_04_2024.tex`
  (`\eqref{notations}`, `\eqref{1}`, `\eqref{first line}`, `\eqref{first 2}`,
  L303–345).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped InnerProductSpace

namespace Papers.arxiv_2509_02037

/-! ### Rest-frame integrability and positivity -/

/-- The rest-frame Boltzmann weight `p ↦ exp(-c β p⁰)` is integrable on `Mom3`. -/
theorem integrable_exp_neg_energy {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    Integrable (fun p : Mom3 ↦ Real.exp (-c * β * energy c m p)) := by
  have hdom : Integrable (fun p : Mom3 ↦ Real.exp (-(c * β * ‖p‖))) :=
    TauCeti.integrable_exp_neg_mul_norm (volume : Measure Mom3) (mul_pos hc hβ)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
  · exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_energy c m))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hnorm : ‖p‖ ≤ energy c m p := (norm_lt_energy hc hm p).le
    have hcb : 0 ≤ c * β := mul_nonneg hc.le hβ.le
    nlinarith

/-- The Lorentz-invariant rest-frame weight `p ↦ exp(-c β p⁰) / p⁰` is integrable on `Mom3`. -/
theorem integrable_exp_neg_energy_div {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    Integrable (fun p : Mom3 ↦ Real.exp (-c * β * energy c m p) / energy c m p) := by
  have hdom : Integrable (fun p : Mom3 ↦ (c * m)⁻¹ * Real.exp (-c * β * energy c m p)) :=
    (integrable_exp_neg_energy hc hm hβ).const_mul (c * m)⁻¹
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
  · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_energy c m))).div
      (continuous_energy c m) (fun q ↦ (energy_pos hc hm q).ne')).aestronglyMeasurable
  · have hEpos : 0 < energy c m p := energy_pos hc hm p
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hEpos.le)]
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact inv_anti₀ (mul_pos hc hm) (mul_le_energy hc.le hm.le p)

/-- Continuity of `p ↦ fourMom c m p`. -/
private theorem continuous_fourMom (c m : ℝ) : Continuous (fourMom c m) := by
  rw [show fourMom c m = fun p ↦ (energy c m p, p) from funext (fourMom_def c m)]
  exact (continuous_energy c m).prodMk continuous_id

/-- Norm identity `‖fourMom c m p‖ = energy c m p` for positive `c, m`. -/
private theorem norm_fourMom_eq {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (p : Mom3) :
    ‖fourMom c m p‖ = energy c m p := by
  rw [fourMom_def, Prod.norm_mk, Real.norm_of_nonneg (energy_nonneg c m p)]
  exact max_eq_left (norm_lt_energy hc hm p).le

/-- The rest-frame four-momentum moment integrand `p ↦ (exp(-c β p⁰) / p⁰) • p^μ` is
integrable on `Mom3`. -/
theorem integrable_fourMom_smul_exp_neg_energy_div {c m β : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hβ : 0 < β) :
    Integrable (fun p : Mom3 ↦
      (Real.exp (-c * β * energy c m p) / energy c m p) • fourMom c m p) := by
  refine (integrable_exp_neg_energy hc hm hβ).mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
  · refine Continuous.aestronglyMeasurable ?_
    have hcont : Continuous (fun p : Mom3 ↦ Real.exp (-c * β * energy c m p) / energy c m p) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_energy c m))).div
        (continuous_energy c m) (fun q ↦ (energy_pos hc hm q).ne')
    exact hcont.smul (continuous_fourMom c m)
  · have hEpos : 0 < energy c m p := energy_pos hc hm p
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hEpos.le),
      norm_fourMom_eq hc hm p, div_mul_cancel₀ _ hEpos.ne']

/-- Positivity of `volume` on `Set.univ : Set Mom3`. -/
private theorem volume_mom3_univ_pos : 0 < (volume : Measure Mom3) Set.univ :=
  IsOpen.measure_pos (volume : Measure Mom3) isOpen_univ Set.univ_nonempty

/-- Strict positivity of the rest-frame moment integral `mIntegral c m β`. -/
theorem mIntegral_pos {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    0 < mIntegral c m β := by
  rw [mIntegral_def, integral_pos_iff_support_of_nonneg
    (fun p ↦ (Real.exp_pos _).le) (integrable_exp_neg_energy hc hm hβ)]
  have hsupp : Function.support (fun p : Mom3 ↦ Real.exp (-c * β * energy c m p)) = Set.univ := by
    ext p
    simp [(Real.exp_pos _).ne']
  rw [hsupp]
  exact volume_mom3_univ_pos

/-- Strict positivity of the Lorentz-invariant rest-frame integral `mTildeIntegral c m β`. -/
theorem mTildeIntegral_pos {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    0 < mTildeIntegral c m β := by
  rw [mTildeIntegral_def, integral_pos_iff_support_of_nonneg
    (fun p ↦ div_nonneg (Real.exp_pos _).le (energy_nonneg c m p))
    (integrable_exp_neg_energy_div hc hm hβ)]
  have hsupp :
      Function.support (fun p : Mom3 ↦ Real.exp (-c * β * energy c m p) / energy c m p) =
        Set.univ := by
    ext p
    simp [(Real.exp_pos _).ne', (energy_pos hc hm p).ne']
  rw [hsupp]
  exact volume_mom3_univ_pos

/-- Strict positivity of the moment ratio `mRatio c m β = M_i(β̃) / M̃_i(β̃)`. -/
theorem mRatio_pos {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    0 < mRatio c m β := by
  rw [mRatio_apply]
  exact div_pos (mIntegral_pos hc hm hβ) (mTildeIntegral_pos hc hm hβ)

/-! ### Boosted Jüttner lower bound and integrability -/

/-- For a future-directed four-vector `U` with `TauCeti.minkowskiNormSq U = c ^ 2` and `0 < c`,
the difference `U.1 - ‖U.2‖` is strictly positive. -/
theorem fst_sub_norm_snd_pos {c : ℝ} {U : FourVec} (hc : 0 < c) (hU0 : 0 < U.1)
    (hUc : TauCeti.minkowskiNormSq U = c ^ 2) : 0 < U.1 - ‖U.2‖ := by
  rw [TauCeti.minkowskiNormSq_def] at hUc
  have hsq : ‖U.2‖ ^ 2 < U.1 ^ 2 := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    linarith
  have hlt : ‖U.2‖ < U.1 := by nlinarith [norm_nonneg U.2]
  linarith

/-- Lower bound `(U.1 - ‖U.2‖) * p⁰ ≤ U^μ p_μ` on the Lorentz pairing with an on-shell
four-momentum. -/
theorem lorentzInner_fourMom_ge {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (U : FourVec) (p : Mom3) :
    (U.1 - ‖U.2‖) * energy c m p ≤ lorentzInner U (fourMom c m p) := by
  rw [lorentzInner_apply, fourMom_fst, fourMom_snd]
  have hcs : ⟪U.2, p⟫_ℝ ≤ ‖U.2‖ * ‖p‖ := real_inner_le_norm U.2 p
  have hle : ‖U.2‖ * ‖p‖ ≤ ‖U.2‖ * energy c m p :=
    mul_le_mul_of_nonneg_left (norm_lt_energy hc hm p).le (norm_nonneg U.2)
  linarith

/-- The boosted Jüttner exponential weight `p ↦ exp(-β (U^μ p_μ))` is integrable on `Mom3`. -/
theorem integrable_exp_neg_lorentzInner {c m β : ℝ} {U : FourVec} (hc : 0 < c) (hm : 0 < m)
    (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2) :
    Integrable (fun p : Mom3 ↦ Real.exp (-β * lorentzInner U (fourMom c m p))) := by
  have hpos : 0 < U.1 - ‖U.2‖ := fst_sub_norm_snd_pos hc hU0 hUc
  let β' : ℝ := β * (U.1 - ‖U.2‖) / c
  have hβ' : 0 < β' := div_pos (mul_pos hβ hpos) hc
  refine (integrable_exp_neg_energy hc hm hβ').mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine Real.continuous_exp.comp (continuous_const.mul ?_)
    simp_rw [lorentzInner_apply, fourMom_fst, fourMom_snd]
    exact (continuous_const.mul (continuous_energy c m)).sub
      (continuous_const.inner continuous_id)
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hge := lorentzInner_fourMom_ge hc hm U p
    have hcb : -c * β' = -(β * (U.1 - ‖U.2‖)) := by
      dsimp [β']
      field_simp [hc.ne']
    rw [hcb]
    nlinarith

/-- The boosted invariant weight `p ↦ exp(-β (U^μ p_μ)) / p⁰` is integrable on `Mom3`. -/
theorem integrable_exp_neg_lorentzInner_div {c m β : ℝ} {U : FourVec} (hc : 0 < c) (hm : 0 < m)
    (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2) :
    Integrable
      (fun p : Mom3 ↦ Real.exp (-β * lorentzInner U (fourMom c m p)) / energy c m p) := by
  have hdom := (integrable_exp_neg_lorentzInner hc hm hβ hU0 hUc).const_mul (c * m)⁻¹
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine Continuous.div ?_ (continuous_energy c m) (fun q ↦ (energy_pos hc hm q).ne')
    refine Real.continuous_exp.comp (continuous_const.mul ?_)
    simp_rw [lorentzInner_apply, fourMom_fst, fourMom_snd]
    exact (continuous_const.mul (continuous_energy c m)).sub
      (continuous_const.inner continuous_id)
  · have hEpos : 0 < energy c m p := energy_pos hc hm p
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hEpos.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (mul_pos hc hm) (mul_le_energy hc.le hm.le p)) (Real.exp_pos _).le

/-- The boosted four-momentum integrand `p ↦ (exp(-β (U^μ p_μ)) / p⁰) • p^μ` is integrable on
`Mom3`. -/
theorem integrable_fourMom_smul_exp_neg_lorentzInner_div {c m β : ℝ} {U : FourVec} (hc : 0 < c)
    (hm : 0 < m) (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2) :
    Integrable (fun p : Mom3 ↦
      (Real.exp (-β * lorentzInner U (fourMom c m p)) / energy c m p) • fourMom c m p) := by
  refine (integrable_exp_neg_lorentzInner hc hm hβ hU0 hUc).mono' ?_
    (Filter.Eventually.of_forall fun p ↦ ?_)
  · refine Continuous.aestronglyMeasurable ?_
    have hL : Continuous (fun p : Mom3 ↦ lorentzInner U (fourMom c m p)) := by
      simp_rw [lorentzInner_apply, fourMom_fst, fourMom_snd]
      exact (continuous_const.mul (continuous_energy c m)).sub
        (continuous_const.inner continuous_id)
    have hcont :
        Continuous (fun p : Mom3 ↦
          Real.exp (-β * lorentzInner U (fourMom c m p)) / energy c m p) :=
      (Real.continuous_exp.comp (continuous_const.mul hL)).div
        (continuous_energy c m) (fun q ↦ (energy_pos hc hm q).ne')
    exact hcont.smul (continuous_fourMom c m)
  · have hEpos : 0 < energy c m p := energy_pos hc hm p
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hEpos.le),
      norm_fourMom_eq hc hm p, div_mul_cancel₀ _ hEpos.ne']

/-- The relativistic Jüttner distribution `juttner c h g m μ U β` is integrable on `Mom3`. -/
theorem integrable_juttner {c h g m μ β : ℝ} {U : FourVec} (hc : 0 < c) (hm : 0 < m)
    (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2) :
    Integrable (juttner c h g m μ U β) := by
  rw [show juttner c h g m μ U β =
      fun p ↦ juttnerCoeff h g μ β * Real.exp (-β * lorentzInner U (fourMom c m p)) from
    funext (juttner_eq_coeff_mul_exp c h g m μ U β)]
  exact (integrable_exp_neg_lorentzInner hc hm hβ hU0 hUc).const_mul _

/-- The function `p ↦ juttner c h g m μ U β p / energy c m p` is integrable on `Mom3`. -/
theorem integrable_juttner_div_energy {c h g m μ β : ℝ} {U : FourVec} (hc : 0 < c) (hm : 0 < m)
    (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2) :
    Integrable (fun p : Mom3 ↦ juttner c h g m μ U β p / energy c m p) := by
  simp_rw [juttner_eq_coeff_mul_exp, mul_div_assoc]
  exact (integrable_exp_neg_lorentzInner_div hc hm hβ hU0 hUc).const_mul _

/-- The function `p ↦ (juttner c h g m μ U β p / energy c m p) • fourMom c m p` is integrable on
`Mom3`. -/
theorem integrable_fourMom_smul_juttner_div_energy {c h g m μ β : ℝ} {U : FourVec} (hc : 0 < c)
    (hm : 0 < m) (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2) :
    Integrable (fun p : Mom3 ↦
      (juttner c h g m μ U β p / energy c m p) • fourMom c m p) := by
  simp_rw [juttner_eq_coeff_mul_exp, mul_div_assoc, mul_smul]
  exact (integrable_fourMom_smul_exp_neg_lorentzInner_div hc hm hβ hU0 hUc).smul
    (juttnerCoeff h g μ β)

/-! ### Rest-frame vector moment and Lorentz boost invariance -/

/-- Rest-frame first moment evaluation
`∫ (exp(-c β p⁰) / p⁰) p^μ dp = (M_i(β̃), 0)`. -/
theorem integral_fourMom_smul_exp_neg_energy_div {c m β : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hβ : 0 < β) :
    (∫ p : Mom3, (Real.exp (-c * β * energy c m p) / energy c m p) • fourMom c m p) =
      (mIntegral c m β, (0 : Mom3)) := by
  have hint := integrable_fourMom_smul_exp_neg_energy_div hc hm hβ
  refine Prod.ext ?_ ?_
  · have h1 := (ContinuousLinearMap.fst ℝ ℝ Mom3).integral_comp_comm hint
    dsimp only [ContinuousLinearMap.coe_fst'] at h1
    rw [← h1, mIntegral_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Prod.smul_fst, smul_eq_mul, fourMom_fst]
    exact div_mul_cancel₀ _ (energy_pos hc hm p).ne'
  · have h2 := (ContinuousLinearMap.snd ℝ ℝ Mom3).integral_comp_comm hint
    dsimp only [ContinuousLinearMap.coe_snd'] at h2
    rw [← h2]
    simp only [Prod.smul_snd, fourMom_snd]
    let g : Mom3 → Mom3 := fun p ↦ (Real.exp (-c * β * energy c m p) / energy c m p) • p
    have hg_neg : ∀ p : Mom3, g (-p) = -g p := by
      intro p
      have hE : energy c m (-p) = energy c m p := by
        simp only [energy_def, norm_neg]
      simp only [g, hE, smul_neg]
    have hmp : MeasurePreserving (Neg.neg : Mom3 → Mom3) volume volume :=
      Measure.measurePreserving_neg volume
    have heq : (∫ p : Mom3, g p) = ∫ p : Mom3, g (-p) :=
      (hmp.integral_comp (Homeomorph.neg Mom3).measurableEmbedding g).symm
    have hneg : (∫ p : Mom3, g p) = - ∫ p : Mom3, g p := by
      calc
        (∫ p : Mom3, g p) = ∫ p : Mom3, g (-p) := heq
        _ = ∫ p : Mom3, -g p := by simp_rw [hg_neg]
        _ = - ∫ p : Mom3, g p := integral_neg g
    have hadd : (2 : ℝ) • (∫ p : Mom3, g p) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hneg
    exact (smul_eq_zero.mp hadd).resolve_left two_ne_zero

/-- One-dimensional relativistic energy function `E_a(x) = √(x² + a²)`. -/
private def boostEnergy (a x : ℝ) : ℝ :=
  √(x ^ 2 + a ^ 2)

private theorem boostEnergy_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < boostEnergy a x :=
  Real.sqrt_pos.mpr (by positivity)

private theorem boostEnergy_sq (a x : ℝ) : boostEnergy a x ^ 2 = x ^ 2 + a ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem abs_le_boostEnergy (a x : ℝ) : |x| ≤ boostEnergy a x := by
  rw [boostEnergy, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg a))

private theorem hasDerivAt_boostEnergy {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (boostEnergy a) (x / boostEnergy a x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + a ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (a ^ 2)
  have h2 := h1.sqrt (by positivity : x ^ 2 + a ^ 2 ≠ 0)
  have hEq : (2 * x) / (2 * √(x ^ 2 + a ^ 2)) = x / boostEnergy a x := by
    rw [boostEnergy]
    have hsqrt : √(x ^ 2 + a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsqrt]
  rwa [hEq] at h2

/-- Forward one-dimensional Lorentz boost `Φ(x) = γ x - v E_a(x)`. -/
private def boostFwd (γ v a x : ℝ) : ℝ :=
  γ * x - v * boostEnergy a x

/-- Inverse one-dimensional Lorentz boost `Ψ(z) = γ z + v E_a(z)`. -/
private def boostInv (γ v a z : ℝ) : ℝ :=
  γ * z + v * boostEnergy a z

private theorem vel_lt_gamma {γ v : ℝ} (hγ : 0 < γ) (hv : 0 ≤ v) (hγv : γ ^ 2 - v ^ 2 = 1) :
    v < γ := by
  have hsq : v ^ 2 < γ ^ 2 := by linarith
  nlinarith

private theorem gamma_mul_boostEnergy_sub_pos {γ v a : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hv : 0 ≤ v)
    (hγv : γ ^ 2 - v ^ 2 = 1) (x : ℝ) : 0 < γ * boostEnergy a x - v * x := by
  have hvlt : v < γ := vel_lt_gamma hγ hv hγv
  have h1 : v * x ≤ v * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) hv
  have h2 : v * |x| ≤ v * boostEnergy a x := mul_le_mul_of_nonneg_left (abs_le_boostEnergy a x) hv
  have h3 : v * boostEnergy a x < γ * boostEnergy a x :=
    mul_lt_mul_of_pos_right hvlt (boostEnergy_pos ha x)
  linarith

private theorem gamma_mul_boostEnergy_add_pos {γ v a : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hv : 0 ≤ v)
    (hγv : γ ^ 2 - v ^ 2 = 1) (z : ℝ) : 0 < γ * boostEnergy a z + v * z := by
  have hvlt : v < γ := vel_lt_gamma hγ hv hγv
  have h1 : -(v * z) ≤ v * |z| := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs z) hv
  have h2 : v * |z| ≤ v * boostEnergy a z := mul_le_mul_of_nonneg_left (abs_le_boostEnergy a z) hv
  have h3 : v * boostEnergy a z < γ * boostEnergy a z :=
    mul_lt_mul_of_pos_right hvlt (boostEnergy_pos ha z)
  linarith

private theorem boostEnergy_boostFwd {γ v a : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hv : 0 ≤ v)
    (hγv : γ ^ 2 - v ^ 2 = 1) (x : ℝ) :
    boostEnergy a (boostFwd γ v a x) = γ * boostEnergy a x - v * x := by
  have hpos : 0 ≤ γ * boostEnergy a x - v * x :=
    (gamma_mul_boostEnergy_sub_pos ha hγ hv hγv x).le
  rw [boostEnergy, ← Real.sqrt_sq hpos]
  congr 1
  have hEsq : boostEnergy a x ^ 2 = x ^ 2 + a ^ 2 := boostEnergy_sq a x
  rw [boostFwd]
  linear_combination (x ^ 2 - boostEnergy a x ^ 2) * hγv - hEsq

private theorem boostEnergy_boostInv {γ v a : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hv : 0 ≤ v)
    (hγv : γ ^ 2 - v ^ 2 = 1) (z : ℝ) :
    boostEnergy a (boostInv γ v a z) = γ * boostEnergy a z + v * z := by
  have hpos : 0 ≤ γ * boostEnergy a z + v * z :=
    (gamma_mul_boostEnergy_add_pos ha hγ hv hγv z).le
  rw [boostEnergy, ← Real.sqrt_sq hpos]
  congr 1
  have hEsq : boostEnergy a z ^ 2 = z ^ 2 + a ^ 2 := boostEnergy_sq a z
  rw [boostInv]
  linear_combination (z ^ 2 - boostEnergy a z ^ 2) * hγv - hEsq

private theorem boostInv_boostFwd {γ v a : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hv : 0 ≤ v)
    (hγv : γ ^ 2 - v ^ 2 = 1) (x : ℝ) :
    boostInv γ v a (boostFwd γ v a x) = x := by
  rw [boostInv, boostEnergy_boostFwd ha hγ hv hγv x, boostFwd]
  linear_combination x * hγv

private theorem boostFwd_boostInv {γ v a : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hv : 0 ≤ v)
    (hγv : γ ^ 2 - v ^ 2 = 1) (z : ℝ) :
    boostFwd γ v a (boostInv γ v a z) = z := by
  rw [boostFwd, boostEnergy_boostInv ha hγ hv hγv z, boostInv]
  linear_combination z * hγv

private theorem hasDerivAt_boostFwd {γ v a : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hv : 0 ≤ v)
    (hγv : γ ^ 2 - v ^ 2 = 1) (x : ℝ) :
    HasDerivAt (boostFwd γ v a) (boostEnergy a (boostFwd γ v a x) / boostEnergy a x) x := by
  have h0 : HasDerivAt (fun t : ℝ ↦ γ * t - v * boostEnergy a t)
      (γ - v * (x / boostEnergy a x)) x := by
    simpa using
      ((hasDerivAt_id' x).const_mul γ).fun_sub ((hasDerivAt_boostEnergy ha x).const_mul v)
  have hEq :
      γ - v * (x / boostEnergy a x) = boostEnergy a (boostFwd γ v a x) / boostEnergy a x := by
    rw [boostEnergy_boostFwd ha hγ hv hγv x]
    have hEne : boostEnergy a x ≠ 0 := (boostEnergy_pos ha x).ne'
    field_simp [hEne]
  rwa [hEq] at h0

/-- One-dimensional boost change of variables for any Banach-space-valued function `g : ℝ → F`. -/
private theorem integral_boost_oneDim {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ v a : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hv : 0 ≤ v) (hγv : γ ^ 2 - v ^ 2 = 1) (g : ℝ → F) :
    (∫ z : ℝ, g z) =
      ∫ x : ℝ, (boostEnergy a (boostFwd γ v a x) / boostEnergy a x) • g (boostFwd γ v a x) := by
  have himg : boostFwd γ v a '' Set.univ = Set.univ := by
    ext z
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨boostInv γ v a z, boostFwd_boostInv ha hγ hv hγv z⟩
  have hinj : Set.InjOn (boostFwd γ v a) Set.univ := by
    intro x₁ _ x₂ _ hx
    have := congrArg (boostInv γ v a) hx
    simpa only [boostInv_boostFwd ha hγ hv hγv] using this
  have hJac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ ↦ (hasDerivAt_boostFwd ha hγ hv hγv x).hasDerivWithinAt) hinj g
  rw [himg, Measure.restrict_univ] at hJac
  rw [hJac]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [abs_of_pos (div_pos (boostEnergy_pos ha (boostFwd γ v a x)) (boostEnergy_pos ha x))]

/-- Coordinate splitting `Mom3 ≃ᵐ ℝ × (Fin 2 → ℝ)` preserving Lebesgue volume. -/
private def momSplitEquiv : Mom3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)

private theorem measurePreserving_momSplitEquiv :
    MeasurePreserving momSplitEquiv (volume : Measure Mom3)
      (volume : Measure (ℝ × (Fin 2 → ℝ))) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  exact h2.comp h1

private theorem momSplitEquiv_symm_apply (x : ℝ) (y : Fin 2 → ℝ) :
    momSplitEquiv.symm (x, y) = WithLp.toLp 2 (Fin.cons x y) := by
  ext i
  simp only [momSplitEquiv, MeasurableEquiv.trans_symm, MeasurableEquiv.symm_symm,
    MeasurableEquiv.coe_trans, Function.comp_apply]
  refine Fin.cases rfl (fun j ↦ rfl) i

private def perpMass (c m : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  √((c * m) ^ 2 + ∑ j : Fin 2, y j ^ 2)

private theorem perpMass_pos {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (y : Fin 2 → ℝ) :
    0 < perpMass c m y :=
  Real.sqrt_pos.mpr (by positivity)

private theorem energy_cons_eq_boostEnergy (c m x : ℝ) (y : Fin 2 → ℝ) :
    energy c m (WithLp.toLp 2 (Fin.cons x y)) = boostEnergy (perpMass c m y) x := by
  rw [energy_def, boostEnergy, perpMass, Real.sq_sqrt (by positivity)]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2]
  have hsum :
      (∑ i : Fin 3, ‖Fin.cons (α := fun _ ↦ ℝ) x y i‖ ^ 2) = x ^ 2 + ∑ j : Fin 2, y j ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsum]
  ring

/-- Canonical unit vector along coordinate `0` in `Mom3`. -/
private def unitE0 : Mom3 :=
  EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private theorem norm_unitE0 : ‖unitE0‖ = 1 := by
  rw [unitE0, PiLp.norm_single]
  simp

/-- Pure boost linear map in direction `unitE0` mapping `(c, 0)` to `(γ c, v c • unitE0)` and
transforming rest-frame boosted 4-momentum back to the lab frame. -/
private def axisBoostCLM (γ v : ℝ) : FourVec →L[ℝ] FourVec :=
  let proj0 : FourVec →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ Mom3)
  let fstL : FourVec →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Mom3
  let sndL : FourVec →L[ℝ] Mom3 := ContinuousLinearMap.snd ℝ ℝ Mom3
  (γ • fstL + v • proj0).prod (sndL + (((γ - 1) • proj0) + v • fstL).smulRight unitE0)

private theorem axisBoostCLM_fst (γ v : ℝ) (P : FourVec) :
    (axisBoostCLM γ v P).1 = γ * P.1 + v * P.2 0 := by
  simp [axisBoostCLM]

private theorem axisBoostCLM_snd_zero (γ v : ℝ) (P : FourVec) :
    (axisBoostCLM γ v P).2 0 = γ * P.2 0 + v * P.1 := by
  simp only [axisBoostCLM, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
    Pi.smul_apply, smul_eq_mul, PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, unitE0,
    PiLp.single_apply, ↓reduceIte, mul_one]
  ring

private theorem axisBoostCLM_snd_succ (γ v : ℝ) (P : FourVec) (j : Fin 2) :
    (axisBoostCLM γ v P).2 j.succ = P.2 j.succ := by
  simp only [axisBoostCLM, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitE0, PiLp.single_apply,
    Fin.succ_ne_zero, ↓reduceIte, mul_zero, add_zero]

private theorem axisBoostCLM_rest (γ v c : ℝ) :
    axisBoostCLM γ v (c, (0 : Mom3)) = (γ * c, (v * c) • unitE0) := by
  refine Prod.ext ?_ ?_
  · rw [axisBoostCLM_fst]
    simp
  · ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [axisBoostCLM_snd_zero]
      simp [unitE0]
    · rw [axisBoostCLM_snd_succ]
      simp [unitE0, Fin.succ_ne_zero]

private theorem axisBoostCLM_fourMom_boostFwd {c m γ v x : ℝ} {y : Fin 2 → ℝ}
    (hc : 0 < c) (hm : 0 < m) (hγ : 0 < γ) (hv : 0 ≤ v) (hγv : γ ^ 2 - v ^ 2 = 1) :
    axisBoostCLM γ v
        (fourMom c m (WithLp.toLp 2 (Fin.cons (boostFwd γ v (perpMass c m y) x) y))) =
      fourMom c m (WithLp.toLp 2 (Fin.cons x y)) := by
  have ha : 0 < perpMass c m y := perpMass_pos hc hm y
  let z := boostFwd γ v (perpMass c m y) x
  refine Prod.ext ?_ ?_
  · rw [axisBoostCLM_fst, fourMom_fst, fourMom_snd, fourMom_fst]
    change γ * energy c m (WithLp.toLp 2 (Fin.cons z y)) + v * z =
      energy c m (WithLp.toLp 2 (Fin.cons x y))
    rw [energy_cons_eq_boostEnergy, energy_cons_eq_boostEnergy]
    dsimp [z]
    rw [boostEnergy_boostFwd ha hγ hv hγv x, boostFwd]
    linear_combination boostEnergy (perpMass c m y) x * hγv
  · ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [axisBoostCLM_snd_zero, fourMom_fst, fourMom_snd, fourMom_snd]
      change γ * z + v * energy c m (WithLp.toLp 2 (Fin.cons z y)) = x
      rw [energy_cons_eq_boostEnergy]
      exact boostInv_boostFwd ha hγ hv hγv x
    · rw [axisBoostCLM_snd_succ, fourMom_snd, fourMom_snd]
      rfl

/-- Spatial reflection sending `U.2` to `‖U.2‖ • unitE0` as a `LinearIsometryEquiv`. -/
private def alignReflection (u : Mom3) : Mom3 ≃ₗᵢ[ℝ] Mom3 :=
  Submodule.reflection (ℝ ∙ (u - ‖u‖ • unitE0))ᗮ

private theorem alignReflection_apply_self (u : Mom3) :
    alignReflection u u = ‖u‖ • unitE0 := by
  refine Submodule.reflection_sub ?_
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg u), norm_unitE0, mul_one]

private theorem alignReflection_apply_aligned (u : Mom3) :
    alignReflection u (‖u‖ • unitE0) = u := by
  have h1 := alignReflection_apply_self u
  have h2 := Submodule.reflection_involutive (ℝ ∙ (u - ‖u‖ • unitE0))ᗮ u
  rw [← h1]
  exact h2

private theorem lorentzInner_alignReflection {c m : ℝ} (U : FourVec) (q : Mom3) :
    lorentzInner U (fourMom c m (alignReflection U.2 q)) =
      U.1 * energy c m q - ‖U.2‖ * q 0 := by
  rw [lorentzInner_apply, fourMom_fst, fourMom_snd]
  have hE : energy c m (alignReflection U.2 q) = energy c m q := by
    simp only [energy_def, (alignReflection U.2).norm_map]
  have hinner : ⟪U.2, alignReflection U.2 q⟫_ℝ = ‖U.2‖ * q 0 := by
    calc
      ⟪U.2, alignReflection U.2 q⟫_ℝ
        = ⟪alignReflection U.2 (‖U.2‖ • unitE0), alignReflection U.2 q⟫_ℝ := by
            rw [alignReflection_apply_aligned U.2]
      _ = ⟪‖U.2‖ • unitE0, q⟫_ℝ := (alignReflection U.2).inner_map_map _ _
      _ = ‖U.2‖ * q 0 := by
            rw [real_inner_smul_left, unitE0, EuclideanSpace.inner_single_left]
            simp
  rw [hE, hinner]

private theorem exp_neg_aligned_cons {c m β U0 uNorm x : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hU0 : 0 < U0) (hu : 0 ≤ uNorm) (hUc : U0 ^ 2 - uNorm ^ 2 = c ^ 2) (y : Fin 2 → ℝ) :
    Real.exp (-β * (U0 * energy c m (WithLp.toLp 2 (Fin.cons x y)) - uNorm * x)) =
      Real.exp (-c * β *
        boostEnergy (perpMass c m y) (boostFwd (U0 / c) (uNorm / c) (perpMass c m y) x)) := by
  have ha : 0 < perpMass c m y := perpMass_pos hc hm y
  have hγ : 0 < U0 / c := div_pos hU0 hc
  have hv : 0 ≤ uNorm / c := div_nonneg hu hc.le
  have hγv : (U0 / c) ^ 2 - (uNorm / c) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← sub_div, hUc, div_self (sq_pos_of_pos hc).ne']
  rw [energy_cons_eq_boostEnergy, boostEnergy_boostFwd ha hγ hv hγv x]
  congr 1
  field_simp [hc.ne']

private theorem integral_mom3_split {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : Mom3 → F} (hφ : Integrable φ) :
    (∫ q : Mom3, φ q) =
      ∫ y : Fin 2 → ℝ, ∫ x : ℝ, φ (WithLp.toLp 2 (Fin.cons x y)) := by
  have hsplit := measurePreserving_momSplitEquiv.symm
  rw [← hsplit.integral_comp' (f := momSplitEquiv.symm), Measure.volume_eq_prod]
  have hint_prod :
      Integrable (fun z : ℝ × (Fin 2 → ℝ) ↦ φ (momSplitEquiv.symm z)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hsplit.integrable_comp_emb momSplitEquiv.symm.measurableEmbedding).mpr hφ
  rw [integral_prod_symm _ hint_prod]
  simp only [momSplitEquiv_symm_apply]

/-- Lorentz invariance of the zeroth invariant Jüttner moment: for any future-timelike
four-velocity `U` with `U⁰ > 0` and `U^μ U_μ = c²`, the boosted integral equals the rest-frame
moment `mTildeIntegral c m β`. -/
theorem integral_exp_neg_lorentzInner_div {c m β : ℝ} {U : FourVec} (hc : 0 < c) (hm : 0 < m)
    (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2) :
    (∫ p : Mom3, Real.exp (-β * lorentzInner U (fourMom c m p)) / energy c m p) =
      mTildeIntegral c m β := by
  let R := alignReflection U.2
  let fRot : Mom3 → ℝ :=
    fun q ↦ Real.exp (-β * (U.1 * energy c m q - ‖U.2‖ * q 0)) / energy c m q
  have hrot :
      (∫ p : Mom3, Real.exp (-β * lorentzInner U (fourMom c m p)) / energy c m p) =
        ∫ q : Mom3, fRot q := by
    have hmp := R.measurePreserving
    rw [← hmp.integral_comp' (f := R.toMeasurableEquiv)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [fRot, R]
    rw [LinearIsometryEquiv.coe_toMeasurableEquiv, lorentzInner_alignReflection]
    have hE : energy c m (alignReflection U.2 q) = energy c m q := by
      simp only [energy_def, (alignReflection U.2).norm_map]
    rw [hE]
  have hfRot_int : Integrable fRot := by
    have h_orig := integrable_exp_neg_lorentzInner_div hc hm hβ hU0 hUc
    have hcomp :
        Integrable (fun q : Mom3 ↦
          (Real.exp (-β * lorentzInner U (fourMom c m (R.toMeasurableEquiv q))) /
            energy c m (R.toMeasurableEquiv q))) :=
      (R.measurePreserving.integrable_comp_emb R.toMeasurableEquiv.measurableEmbedding).mpr h_orig
    refine hcomp.congr (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [fRot, R]
    rw [LinearIsometryEquiv.coe_toMeasurableEquiv, lorentzInner_alignReflection]
    have hE : energy c m (alignReflection U.2 q) = energy c m q := by
      simp only [energy_def, (alignReflection U.2).norm_map]
    rw [hE]
  let fRest : Mom3 → ℝ :=
    fun q ↦ Real.exp (-c * β * energy c m q) / energy c m q
  have hfRest_int : Integrable fRest := integrable_exp_neg_energy_div hc hm hβ
  have hrot_prod := integral_mom3_split hfRot_int
  have hrest_prod := integral_mom3_split hfRest_int
  have hUcsq : U.1 ^ 2 - ‖U.2‖ ^ 2 = c ^ 2 := by
    rw [← TauCeti.minkowskiNormSq_def]
    exact hUc
  have hγ : 0 < U.1 / c := div_pos hU0 hc
  have hv : 0 ≤ ‖U.2‖ / c := div_nonneg (norm_nonneg _) hc.le
  have hγv : (U.1 / c) ^ 2 - (‖U.2‖ / c) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← sub_div, hUcsq, div_self (sq_pos_of_pos hc).ne']
  have hslice : ∀ y : Fin 2 → ℝ,
      (∫ x : ℝ, fRot (WithLp.toLp 2 (Fin.cons x y))) =
        ∫ z : ℝ, fRest (WithLp.toLp 2 (Fin.cons z y)) := by
    intro y
    have ha : 0 < perpMass c m y := perpMass_pos hc hm y
    let g : ℝ → ℝ := fun z ↦
      Real.exp (-c * β * boostEnergy (perpMass c m y) z) / boostEnergy (perpMass c m y) z
    have hRest_eq :
        (∫ z : ℝ, fRest (WithLp.toLp 2 (Fin.cons z y))) = ∫ z : ℝ, g z := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      simp only [fRest, g, energy_cons_eq_boostEnergy]
    rw [hRest_eq, integral_boost_oneDim ha hγ hv hγv g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [fRot, g]
    rw [smul_eq_mul]
    rw [Fin.cons_zero, exp_neg_aligned_cons hc hm hU0 (norm_nonneg U.2) hUcsq y,
      energy_cons_eq_boostEnergy]
    have hEz : boostEnergy (perpMass c m y) (boostFwd (U.1 / c) (‖U.2‖ / c) (perpMass c m y) x) ≠
        0 := (boostEnergy_pos ha _).ne'
    field_simp [hEz]
  rw [hrot, hrot_prod]
  simp_rw [hslice]
  rw [← hrest_prod, mTildeIntegral_def]

/-- Lorentz covariance of the first invariant Jüttner moment: for any future-timelike
four-velocity `U` with `U⁰ > 0` and `U^μ U_μ = c²`, the boosted four-momentum integral equals
`(mIntegral c m β / c) • U`. -/
theorem integral_fourMom_smul_exp_neg_lorentzInner_div {c m β : ℝ} {U : FourVec} (hc : 0 < c)
    (hm : 0 < m) (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2) :
    (∫ p : Mom3, (Real.exp (-β * lorentzInner U (fourMom c m p)) / energy c m p) •
        fourMom c m p) =
      (mIntegral c m β / c) • U := by
  let R := alignReflection U.2
  let γ := U.1 / c
  let v := ‖U.2‖ / c
  let Lrot : FourVec →L[ℝ] FourVec :=
    (ContinuousLinearMap.fst ℝ ℝ Mom3).prod
      (R.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ Mom3))
  have hLrot_fourMom : ∀ q : Mom3,
      Lrot (fourMom c m q) = fourMom c m (R q) := by
    intro q
    have hE : energy c m (R q) = energy c m q := by simp only [energy_def, R.norm_map]
    refine Prod.ext ?_ ?_
    · simp [Lrot, fourMom_fst, hE]
    · simp [Lrot, fourMom_snd]
  have hLrot_U : Lrot (U.1, ‖U.2‖ • unitE0) = U := by
    refine Prod.ext (by simp [Lrot]) ?_
    simpa [Lrot] using alignReflection_apply_aligned U.2
  let FRot : Mom3 → FourVec := fun q ↦
    (Real.exp (-β * (U.1 * energy c m q - ‖U.2‖ * q 0)) / energy c m q) • fourMom c m q
  have hFRot_int : Integrable FRot := by
    have h_orig := integrable_fourMom_smul_exp_neg_lorentzInner_div hc hm hβ hU0 hUc
    have hcomp :=
      (R.measurePreserving.integrable_comp_emb R.toMeasurableEquiv.measurableEmbedding).mpr h_orig
    have hcomp2 := Lrot.integrable_comp hcomp
    have hLrot_sq : ∀ x : FourVec, Lrot (Lrot x) = x := by
      intro x
      refine Prod.ext (by simp [Lrot]) ?_
      simp only [Lrot, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.coe_snd']
      exact Submodule.reflection_involutive _ _
    refine hcomp2.congr (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [Function.comp_apply, FRot]
    have hE : energy c m (R q) = energy c m q := by simp only [energy_def, R.norm_map]
    have hlin : lorentzInner U (fourMom c m (R q)) = U.1 * energy c m q - ‖U.2‖ * q 0 :=
      lorentzInner_alignReflection U q
    rw [hlin, hE, map_smul, ← hLrot_fourMom q, hLrot_sq]
  have hrot_int :
      (∫ p : Mom3, (Real.exp (-β * lorentzInner U (fourMom c m p)) / energy c m p) •
          fourMom c m p) =
        Lrot (∫ q : Mom3, FRot q) := by
    rw [← Lrot.integral_comp_comm hFRot_int]
    rw [← R.measurePreserving.integral_comp' (f := R.toMeasurableEquiv)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [FRot]
    rw [LinearIsometryEquiv.coe_toMeasurableEquiv]
    have hE : energy c m (R q) = energy c m q := by simp only [energy_def, R.norm_map]
    have hlin : lorentzInner U (fourMom c m (R q)) = U.1 * energy c m q - ‖U.2‖ * q 0 :=
      lorentzInner_alignReflection U q
    rw [hlin, hE, map_smul, hLrot_fourMom q]
  let FRest : Mom3 → FourVec := fun q ↦
    (Real.exp (-c * β * energy c m q) / energy c m q) • fourMom c m q
  have hFRest_int : Integrable FRest := integrable_fourMom_smul_exp_neg_energy_div hc hm hβ
  let Lboost := axisBoostCLM γ v
  have hLboost_int : Integrable (fun q : Mom3 ↦ Lboost (FRest q)) :=
    Lboost.integrable_comp hFRest_int
  have hFRot_prod := integral_mom3_split hFRot_int
  have hLboost_prod := integral_mom3_split hLboost_int
  have hUcsq : U.1 ^ 2 - ‖U.2‖ ^ 2 = c ^ 2 := by
    rw [← TauCeti.minkowskiNormSq_def]
    exact hUc
  have hγ : 0 < γ := div_pos hU0 hc
  have hv : 0 ≤ v := div_nonneg (norm_nonneg _) hc.le
  have hγv : γ ^ 2 - v ^ 2 = 1 := by
    dsimp [γ, v]
    rw [div_pow, div_pow, ← sub_div, hUcsq, div_self (sq_pos_of_pos hc).ne']
  have hslice : ∀ y : Fin 2 → ℝ,
      (∫ x : ℝ, FRot (WithLp.toLp 2 (Fin.cons x y))) =
        ∫ z : ℝ, Lboost (FRest (WithLp.toLp 2 (Fin.cons z y))) := by
    intro y
    have ha : 0 < perpMass c m y := perpMass_pos hc hm y
    let g : ℝ → FourVec := fun z ↦
      Lboost (FRest (WithLp.toLp 2 (Fin.cons z y)))
    rw [integral_boost_oneDim ha hγ hv hγv g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [FRot, FRest, g, Lboost, γ, v]
    rw [map_smul, smul_smul, axisBoostCLM_fourMom_boostFwd hc hm hγ hv hγv]
    congr 1
    rw [Fin.cons_zero, exp_neg_aligned_cons hc hm hU0 (norm_nonneg U.2) hUcsq y]
    rw [energy_cons_eq_boostEnergy, energy_cons_eq_boostEnergy]
    have hEz : boostEnergy (perpMass c m y) (boostFwd γ v (perpMass c m y) x) ≠ 0 :=
      (boostEnergy_pos ha _).ne'
    dsimp only [γ, v] at hEz
    field_simp [hEz]
  have haligned : (∫ q : Mom3, FRot q) = (mIntegral c m β / c) • (U.1, ‖U.2‖ • unitE0) := by
    calc
      (∫ q : Mom3, FRot q) = ∫ y : Fin 2 → ℝ, ∫ x : ℝ, FRot (WithLp.toLp 2 (Fin.cons x y)) :=
        hFRot_prod
      _ = ∫ y : Fin 2 → ℝ, ∫ z : ℝ, Lboost (FRest (WithLp.toLp 2 (Fin.cons z y))) := by
        simp_rw [hslice]
      _ = ∫ q : Mom3, Lboost (FRest q) := hLboost_prod.symm
      _ = Lboost (∫ q : Mom3, FRest q) := Lboost.integral_comp_comm hFRest_int
      _ = Lboost (mIntegral c m β, (0 : Mom3)) := by
        rw [integral_fourMom_smul_exp_neg_energy_div hc hm hβ]
      _ = Lboost ((mIntegral c m β / c) • (c, (0 : Mom3))) := by
        congr 1
        refine Prod.ext ?_ ?_
        · simp [div_mul_cancel₀ _ hc.ne']
        · simp
      _ = (mIntegral c m β / c) • Lboost (c, (0 : Mom3)) := map_smul _ _ _
      _ = (mIntegral c m β / c) • (U.1, ‖U.2‖ • unitE0) := by
        rw [axisBoostCLM_rest]
        congr 2
        · simp [γ, div_mul_cancel₀ _ hc.ne']
        · simp [v, div_mul_cancel₀ _ hc.ne']
  rw [hrot_int, haligned, map_smul, hLrot_U]

/-- Evaluation of the Lorentz-invariant zeroth Jüttner moment:
`∫ J_i(p) / p_i⁰ dp = M̃_i(β̃) A_i(β̃, μ̃_i)`. -/
theorem integral_juttner_div_energy {c h g m μ β : ℝ} {U : FourVec} (hc : 0 < c) (hm : 0 < m)
    (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2) :
    (∫ p : Mom3, juttner c h g m μ U β p / energy c m p) =
      mTildeIntegral c m β * juttnerCoeff h g μ β := by
  simp_rw [juttner_eq_coeff_mul_exp, mul_div_assoc]
  rw [integral_const_mul, integral_exp_neg_lorentzInner_div hc hm hβ hU0 hUc, mul_comm]

/-- Evaluation of the Jüttner particle four-flow integrand:
`∫ (J_i(p) / p_i⁰) p_i^μ dp = (A_i(β̃, μ̃_i) M_i(β̃) / c) Ũ^μ`. -/
theorem integral_fourMom_smul_juttner_div_energy {c h g m μ β : ℝ} {U : FourVec} (hc : 0 < c)
    (hm : 0 < m) (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2) :
    (∫ p : Mom3, (juttner c h g m μ U β p / energy c m p) • fourMom c m p) =
      (juttnerCoeff h g μ β * mIntegral c m β / c) • U := by
  simp_rw [juttner_eq_coeff_mul_exp, mul_div_assoc, mul_smul]
  rw [integral_smul, integral_fourMom_smul_exp_neg_lorentzInner_div hc hm hβ hU0 hUc,
    smul_smul, ← mul_div_assoc]

end Papers.arxiv_2509_02037
