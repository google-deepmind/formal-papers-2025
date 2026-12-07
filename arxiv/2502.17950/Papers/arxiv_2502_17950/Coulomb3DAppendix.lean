module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Yserentant, "The regularity of
   electronic wave functions in Barron spaces", arXiv:2502.17950,
   https://arxiv.org/abs/2502.17950, DOI: https://doi.org/10.1051/m2an/2026015. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17950.Coulomb3D

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Appendix: Sharp Constant $\kappa(\vartheta) / 2$ in Lemma 2.3

This module formalizes the Appendix (*The best possible constant in Lemma 2.3*,
`paper.tex:1073–1250`) and the sharp constant claims in Section 2 (`paper.tex:483–493`) of
Harry Yserentant, *The regularity of electronic wave functions in Barron spaces*
(`arXiv:2502.17950`, ESAIM: M2AN 60, 2026, 689–699):

* Strict maximality and continuity at `η = 0` of the shifted weighted Coulomb integral
  `η ↦ ∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)` for `ϑ > 1`
  (`integral_coulomb_kernel_weight_lt`, `continuousAt_integral_coulomb_kernel_weight_zero`,
  `appendix_coulomb_kernel_weight_lemma`).
* Exact Tonelli evaluation for real-valued nonnegative functions `f`
  (`coulombKernelOp_weightedL1_eq_of_nonneg`) and the tightened Lemma 2.3 weighted `L¹` bound
  with constant `κ(ϑ) / 2` (`coulombKernelOp_weightedL1_bound_of_integrable_half`,
  `coulombKernelOp_weightedL1_bound_half`).
* Neighborhood lower bound (`exists_ball_integral_coulomb_kernel_weight_ge`), optimality on
  compactly supported nonnegative functions (`coulombKernelOp_weightedL1_ge_of_nonneg_support`),
  and sharpness on Schwartz space `𝓢(Vec3, ℂ)` (`exists_schwartz_coulombKernelOp_weightedL1_ge`,
  `not_coulombKernelOp_weightedL1_bound_lt_half`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17950

open Filter MeasureTheory Metric Module Real Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace SchwartzMap

/-! ### Schwinger-Gaussian Representation of the Shifted Weighted Coulomb Integral -/

private theorem integrable_exp_neg_mul_norm_sq_vec3 {u : ℝ} (hu : 0 < u) :
    Integrable (fun ω : Vec3 ↦ Real.exp (-u * ‖ω‖ ^ 2)) volume := by
  have : Nontrivial Vec3 := Module.nontrivial_of_finrank_pos (by rw [finrank_vec3]; norm_num)
  rw [MeasureTheory.integrable_fun_norm_addHaar (μ := (volume : Measure Vec3))
    (f := fun y : ℝ ↦ Real.exp (-u * y ^ 2))]
  have hs : (-1 : ℝ) < ((Module.finrank ℝ Vec3 - 1 : ℕ) : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ Vec3 - 1)]
  refine IntegrableOn.congr_fun (integrableOn_rpow_mul_exp_neg_mul_sq hu hs)
    (fun y _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, Real.rpow_natCast]

private def gaussianNormSqInt (u : ℝ) : ℝ :=
  ∫ ω : Vec3, Real.exp (-u * ‖ω‖ ^ 2)

private theorem gaussianNormSqInt_pos {u : ℝ} (hu : 0 < u) : 0 < gaussianNormSqInt u := by
  dsimp only [gaussianNormSqInt]
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_neg_mul_norm_sq_vec3 hu)]
  have hsupp : Function.support (fun ω : Vec3 ↦ Real.exp (-u * ‖ω‖ ^ 2)) = univ :=
    Set.eq_univ_iff_forall.mpr fun ω ↦ (Real.exp_pos _).ne'
  rw [hsupp]
  exact (Metric.measure_ball_pos volume (0 : Vec3) one_pos).trans_le (measure_mono (subset_univ _))

private theorem measurable_gaussianNormSqInt_add :
    Measurable (fun p : ℝ × ℝ ↦ gaussianNormSqInt (p.1 + p.2)) := by
  have hsm : StronglyMeasurable
      (fun q : (ℝ × ℝ) × Vec3 ↦ Real.exp (-(q.1.1 + q.1.2) * ‖q.2‖ ^ 2)) :=
    (Real.continuous_exp.comp
      (((continuous_fst.comp continuous_fst).add
        (continuous_snd.comp continuous_fst)).neg.mul
        ((continuous_norm.comp continuous_snd).pow 2))).stronglyMeasurable
  exact hsm.integral_prod_right.measurable

private theorem lintegral_ofReal_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (Real.exp (-t * c)) = ENNReal.ofReal c⁻¹ := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t * c)) (Ioi 0) volume := by
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos hc).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [sub_self, Real.rpow_zero, one_mul]
    ring_nf
  have hval : ∫ t : ℝ in Ioi 0, Real.exp (-t * c) = c⁻¹ := by
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (1 : ℝ)) (r := c) one_pos hc
    rw [Real.Gamma_one, one_div, Real.rpow_one, mul_one, sub_self] at h1
    have hcongr : ∫ t : ℝ in Ioi 0, Real.exp (-t * c) =
        ∫ t : ℝ in Ioi 0, t ^ (0 : ℝ) * Real.exp (-(c * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Real.rpow_zero, one_mul]
      ring_nf
    exact hcongr.trans h1
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), hval]

private theorem lintegral_ofReal_schwinger_weight {ϑ : ℝ} (hϑ : 0 < ϑ) (ω : Vec3) :
    ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) =
      ENNReal.ofReal (Real.Gamma (ϑ / 2))⁻¹ *
        ∫⁻ s : ℝ in Ioi 0,
          ENNReal.ofReal (s ^ (ϑ / 2 - 1) * Real.exp (-s * (1 + ‖ω‖ ^ 2))) := by
  have hr2 : 0 < 1 + ‖ω‖ ^ 2 := by positivity
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (ϑ / 2 - 1) * Real.exp (-s * (1 + ‖ω‖ ^ 2)))
      (Ioi 0) volume := by
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (half_pos hϑ) hr2).congr_fun
      (fun s _ ↦ ?_) measurableSet_Ioi
    ring_nf
  have hval : ∫ s : ℝ in Ioi 0, s ^ (ϑ / 2 - 1) * Real.exp (-s * (1 + ‖ω‖ ^ 2)) =
      Real.Gamma (ϑ / 2) * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) := by
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ϑ / 2) (r := 1 + ‖ω‖ ^ 2)
      (half_pos hϑ) hr2
    have hcongr : ∫ s : ℝ in Ioi 0, s ^ (ϑ / 2 - 1) * Real.exp (-s * (1 + ‖ω‖ ^ 2)) =
        ∫ s : ℝ in Ioi 0, s ^ (ϑ / 2 - 1) * Real.exp (-((1 + ‖ω‖ ^ 2) * s)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      ring_nf
    rw [hcongr, h1, one_div, Real.inv_rpow hr2.le, ← Real.rpow_neg hr2.le, mul_comm]
    congr 2
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s (hs : 0 < s) ↦ by
      positivity)),
    hval, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hϑ)).le)]
  congr 1
  have hΓ : Real.Gamma (ϑ / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hϑ)).ne'
  field_simp [hΓ]

private def schwingerKernelDensity (ϑ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.Gamma (ϑ / 2))⁻¹ * (p.2 ^ (ϑ / 2 - 1) * Real.exp (-p.2)) *
    gaussianNormSqInt (p.1 + p.2)

private theorem schwingerKernelDensity_nonneg {ϑ : ℝ} (hϑ : 1 < ϑ) {p : ℝ × ℝ}
    (hp : p ∈ (Ioi (0 : ℝ)).prod (Ioi (0 : ℝ))) : 0 ≤ schwingerKernelDensity ϑ p := by
  have hp2 : 0 < p.2 := hp.2
  have hΓ : 0 < Real.Gamma (ϑ / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG : 0 ≤ gaussianNormSqInt (p.1 + p.2) :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  dsimp only [schwingerKernelDensity]
  positivity

private theorem schwingerKernelDensity_pos {ϑ : ℝ} (hϑ : 1 < ϑ) {p : ℝ × ℝ}
    (hp : p ∈ (Ioi (0 : ℝ)).prod (Ioi (0 : ℝ))) : 0 < schwingerKernelDensity ϑ p := by
  have hp1 : 0 < p.1 := hp.1
  have hp2 : 0 < p.2 := hp.2
  have hΓ : 0 < Real.Gamma (ϑ / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG : 0 < gaussianNormSqInt (p.1 + p.2) := gaussianNormSqInt_pos (by linarith)
  dsimp only [schwingerKernelDensity]
  positivity

private theorem measurable_schwingerKernelDensity (ϑ : ℝ) :
    Measurable (schwingerKernelDensity ϑ) := by
  have h1 : Measurable (fun p : ℝ × ℝ ↦ p.2 ^ (ϑ / 2 - 1) * Real.exp (-p.2)) :=
    (measurable_snd.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_snd.neg)
  exact (measurable_const.mul h1).mul measurable_gaussianNormSqInt_add

private theorem lintegral_gaussian_complete_square {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (η : Vec3) :
    ∫⁻ ω : Vec3, ENNReal.ofReal (Real.exp (-t * ‖ω - η‖ ^ 2 - s * ‖ω‖ ^ 2)) =
      ENNReal.ofReal
        (gaussianNormSqInt (t + s) * Real.exp (-(t * s / (t + s)) * ‖η‖ ^ 2)) := by
  have hts : 0 < t + s := by linarith
  let c : Vec3 := (t / (t + s)) • η
  have hsq : ∀ ω : Vec3,
      -t * ‖ω - η‖ ^ 2 - s * ‖ω‖ ^ 2 =
        -(t * s / (t + s)) * ‖η‖ ^ 2 + -(t + s) * ‖ω - c‖ ^ 2 := by
    intro ω
    have h1 : ‖ω - η‖ ^ 2 = ‖ω‖ ^ 2 - 2 * ⟪ω, η⟫ + ‖η‖ ^ 2 := norm_sub_sq_real ω η
    have h2 : ‖ω - c‖ ^ 2 = ‖ω‖ ^ 2 - 2 * ⟪ω, c⟫ + ‖c‖ ^ 2 := norm_sub_sq_real ω c
    have hc_inn : ⟪ω, c⟫ = (t / (t + s)) * ⟪ω, η⟫ := inner_smul_right ω η (t / (t + s))
    have hc_norm : ‖c‖ ^ 2 = (t / (t + s)) ^ 2 * ‖η‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    rw [h1, h2, hc_inn, hc_norm]
    field_simp [hts.ne']
    ring
  have hsplit : ∀ ω : Vec3,
      ENNReal.ofReal (Real.exp (-t * ‖ω - η‖ ^ 2 - s * ‖ω‖ ^ 2)) =
        ENNReal.ofReal (Real.exp (-(t * s / (t + s)) * ‖η‖ ^ 2)) *
          ENNReal.ofReal (Real.exp (-(t + s) * ‖ω - c‖ ^ 2)) := fun ω ↦ by
    rw [hsq ω, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [hsplit]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_sub_right_eq_self
      (fun ω : Vec3 ↦ ENNReal.ofReal (Real.exp (-(t + s) * ‖ω‖ ^ 2))) c,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_norm_sq_vec3 hts)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  rfl

private theorem lintegral_coulomb_kernel_weight_eq_schwinger {ϑ : ℝ} (hϑ : 1 < ϑ) (η : Vec3) :
    ENNReal.ofReal (∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) =
      ∫⁻ p : ℝ × ℝ in (Ioi 0).prod (Ioi 0),
        ENNReal.ofReal
          (schwingerKernelDensity ϑ p * Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * ‖η‖ ^ 2)) := by
  obtain ⟨hint, _⟩ := integral_coulomb_kernel_weight_le hϑ η
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
  have hsing : ∀ᵐ ω : Vec3 ∂volume, ω ≠ η := by
    rw [ae_iff]
    simp [measure_singleton]
  have hprod_meas : Measurable
      (fun q : Vec3 × (ℝ × ℝ) ↦
        ENNReal.ofReal
          (q.2.2 ^ (ϑ / 2 - 1) * Real.exp (-q.2.2) *
            Real.exp (-q.2.1 * ‖q.1 - η‖ ^ 2 - q.2.2 * ‖q.1‖ ^ 2))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : Measurable (fun q : Vec3 × (ℝ × ℝ) ↦ q.2.2 ^ (ϑ / 2 - 1) * Real.exp (-q.2.2)) :=
      ((measurable_snd.comp measurable_snd).pow_const _).mul
        (Real.continuous_exp.measurable.comp (measurable_snd.comp measurable_snd).neg)
    have h2 : Measurable (fun q : Vec3 × (ℝ × ℝ) ↦
        Real.exp (-q.2.1 * ‖q.1 - η‖ ^ 2 - q.2.2 * ‖q.1‖ ^ 2)) := by
      refine Real.continuous_exp.measurable.comp ?_
      have hn1 : Measurable (fun q : Vec3 × (ℝ × ℝ) ↦ ‖q.1 - η‖ ^ 2) :=
        ((continuous_norm.comp (continuous_fst.sub continuous_const)).measurable.pow_const 2)
      have hn2 : Measurable (fun q : Vec3 × (ℝ × ℝ) ↦ ‖q.1‖ ^ 2) :=
        ((continuous_norm.comp continuous_fst).measurable.pow_const 2)
      exact ((measurable_fst.comp measurable_snd).neg.mul hn1).sub
        ((measurable_snd.comp measurable_snd).mul hn2)
    exact h1.mul h2
  have hae_eq : ∀ᵐ ω : Vec3 ∂volume,
      ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) =
        ENNReal.ofReal (Real.Gamma (ϑ / 2))⁻¹ *
          ∫⁻ p : ℝ × ℝ in (Ioi 0).prod (Ioi 0),
            ENNReal.ofReal
              (p.2 ^ (ϑ / 2 - 1) * Real.exp (-p.2) *
                Real.exp (-p.1 * ‖ω - η‖ ^ 2 - p.2 * ‖ω‖ ^ 2)) := by
    filter_upwards [hsing] with ω hω
    have hpos : 0 < ‖ω - η‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hω))
    rw [ENNReal.ofReal_mul (by positivity), ← lintegral_ofReal_exp_neg_mul_Ioi hpos,
      lintegral_ofReal_schwinger_weight (by linarith) ω,
      ← mul_assoc, mul_comm (∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-t * ‖ω - η‖ ^ 2)))
        (ENNReal.ofReal (Real.Gamma (ϑ / 2))⁻¹),
      mul_assoc]
    congr 1
    have hF_meas : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t * ‖ω - η‖ ^ 2)))
        (volume.restrict (Ioi 0)) :=
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_id.neg.mul measurable_const))).aemeasurable
    have hG_meas : AEMeasurable
        (fun s : ℝ ↦ ENNReal.ofReal (s ^ (ϑ / 2 - 1) * Real.exp (-s * (1 + ‖ω‖ ^ 2))))
        (volume.restrict (Ioi 0)) :=
      (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul
        (Real.continuous_exp.measurable.comp
          (measurable_id.neg.mul measurable_const)))).aemeasurable
    rw [← MeasureTheory.lintegral_prod_mul hF_meas hG_meas, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
    change ∫⁻ p : ℝ × ℝ in (Ioi 0).prod (Ioi 0),
        ENNReal.ofReal (Real.exp (-p.1 * ‖ω - η‖ ^ 2)) *
          ENNReal.ofReal (p.2 ^ (ϑ / 2 - 1) * Real.exp (-p.2 * (1 + ‖ω‖ ^ 2))) = _
    refine lintegral_congr fun p ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp (-p.1 * ‖ω - η‖ ^ 2))]
    congr 1
    rw [mul_assoc (p.2 ^ (ϑ / 2 - 1)), ← Real.exp_add,
      mul_assoc (p.2 ^ (ϑ / 2 - 1)), ← Real.exp_add]
    congr 2
    ring
  rw [lintegral_congr_ae hae_eq,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap hprod_meas.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ((ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
    (Eventually.of_forall fun p hp ↦ ?_))
  have hp1 : 0 < p.1 := hp.1
  have hp2 : 0 < p.2 := hp.2
  have hinner : ∀ ω : Vec3,
      ENNReal.ofReal
        (p.2 ^ (ϑ / 2 - 1) * Real.exp (-p.2) *
          Real.exp (-p.1 * ‖ω - η‖ ^ 2 - p.2 * ‖ω‖ ^ 2)) =
        ENNReal.ofReal (p.2 ^ (ϑ / 2 - 1) * Real.exp (-p.2)) *
          ENNReal.ofReal (Real.exp (-p.1 * ‖ω - η‖ ^ 2 - p.2 * ‖ω‖ ^ 2)) := fun ω ↦
    ENNReal.ofReal_mul (by positivity)
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_gaussian_complete_square hp1 hp2 η,
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)]
  congr 1
  dsimp only [schwingerKernelDensity]
  ring

private theorem integrableOn_schwingerKernelDensity {ϑ : ℝ} (hϑ : 1 < ϑ) :
    IntegrableOn (schwingerKernelDensity ϑ) ((Ioi 0).prod (Ioi 0)) volume := by
  have hlin := lintegral_coulomb_kernel_weight_eq_schwinger hϑ 0
  have h0 : ∫⁻ p : ℝ × ℝ in (Ioi 0).prod (Ioi 0), ENNReal.ofReal (schwingerKernelDensity ϑ p) =
      ENNReal.ofReal (∫ ω : Vec3, (‖ω - 0‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) := by
    rw [hlin]
    refine lintegral_congr fun p ↦ ?_
    simp [Real.exp_zero]
  refine ⟨(measurable_schwingerKernelDensity ϑ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hae : ∀ᵐ p : ℝ × ℝ ∂volume.restrict ((Ioi 0).prod (Ioi 0)),
      ‖schwingerKernelDensity ϑ p‖ₑ = ENNReal.ofReal (schwingerKernelDensity ϑ p) := by
    refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
      (Eventually.of_forall fun p hp ↦ ?_)
    rw [Real.eNorm_eq_ofReal (schwingerKernelDensity_nonneg hϑ hp)]
  rw [lintegral_congr_ae hae, h0]
  exact ENNReal.ofReal_lt_top

private theorem integral_coulomb_kernel_weight_eq_schwinger {ϑ : ℝ} (hϑ : 1 < ϑ) (η : Vec3) :
    IntegrableOn
        (fun p : ℝ × ℝ ↦
          schwingerKernelDensity ϑ p * Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * ‖η‖ ^ 2))
        ((Ioi 0).prod (Ioi 0)) volume ∧
      ∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) =
        ∫ p : ℝ × ℝ in (Ioi 0).prod (Ioi 0),
          schwingerKernelDensity ϑ p * Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * ‖η‖ ^ 2) := by
  have hdom := integrableOn_schwingerKernelDensity hϑ
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦
        schwingerKernelDensity ϑ p * Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * ‖η‖ ^ 2))
      (volume.restrict ((Ioi 0).prod (Ioi 0))) := by
    refine ((measurable_schwingerKernelDensity ϑ).mul ?_).aestronglyMeasurable
    exact Real.continuous_exp.measurable.comp
      ((((measurable_fst.mul measurable_snd).div (measurable_fst.add measurable_snd)).neg.mul
        measurable_const))
  have hint : IntegrableOn
      (fun p : ℝ × ℝ ↦
        schwingerKernelDensity ϑ p * Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * ‖η‖ ^ 2))
      ((Ioi 0).prod (Ioi 0)) volume := by
    refine hdom.mono' hmeas ((ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
      (Eventually.of_forall fun p hp ↦ ?_))
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    have hnonneg : 0 ≤ schwingerKernelDensity ϑ p := schwingerKernelDensity_nonneg hϑ hp
    have hexp_le : Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * ‖η‖ ^ 2) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hdiv : 0 ≤ p.1 * p.2 / (p.1 + p.2) := div_nonneg (mul_nonneg hp1.le hp2.le) (by linarith)
      nlinarith [sq_nonneg ‖η‖]
    rw [Real.norm_of_nonneg (mul_nonneg hnonneg (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hnonneg hexp_le
  have heq_ofReal :
      ENNReal.ofReal (∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) =
        ENNReal.ofReal
          (∫ p : ℝ × ℝ in (Ioi 0).prod (Ioi 0),
            schwingerKernelDensity ϑ p * Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * ‖η‖ ^ 2)) := by
    rw [lintegral_coulomb_kernel_weight_eq_schwinger hϑ η,
      ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
          (Eventually.of_forall fun p hp ↦
            mul_nonneg (schwingerKernelDensity_nonneg hϑ hp) (Real.exp_pos _).le))]
  have hlhs_nn : 0 ≤ ∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) :=
    integral_nonneg fun _ ↦ by positivity
  have hrhs_nn :
      0 ≤ ∫ p : ℝ × ℝ in (Ioi 0).prod (Ioi 0),
        schwingerKernelDensity ϑ p * Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * ‖η‖ ^ 2) :=
    setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp ↦
      mul_nonneg (schwingerKernelDensity_nonneg hϑ hp) (Real.exp_pos _).le
  exact ⟨hint, (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp heq_ofReal⟩

/-! ### Appendix Unnumbered Lemma (`paper.tex:1088–1100`) -/

/-- Strict maximality at the origin (`paper.tex:1088–1096`): for `1 < ϑ` and every `η ≠ 0` in
`Vec3`,
`∫ ω, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) < ∫ ω, (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)`. -/
theorem integral_coulomb_kernel_weight_lt {ϑ : ℝ} (hϑ : 1 < ϑ) {η : Vec3} (hη : η ≠ 0) :
    ∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) <
      ∫ ω : Vec3, (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) := by
  obtain ⟨hint_η, heq_η⟩ := integral_coulomb_kernel_weight_eq_schwinger hϑ η
  obtain ⟨hint_0, heq_0⟩ := integral_coulomb_kernel_weight_eq_schwinger hϑ 0
  have heq_0' : ∫ ω : Vec3, (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) =
      ∫ p : ℝ × ℝ in (Ioi 0).prod (Ioi 0), schwingerKernelDensity ϑ p := by
    have hcongr : ∀ ω : Vec3,
        (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) =
          (‖ω - 0‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) := fun ω ↦ by simp
    simp_rw [hcongr]
    rw [heq_0]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ ↦ ?_
    simp
  rw [heq_η, heq_0']
  have hint_diff : IntegrableOn
      (fun p : ℝ × ℝ ↦
        schwingerKernelDensity ϑ p -
          schwingerKernelDensity ϑ p * Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * ‖η‖ ^ 2))
      ((Ioi 0).prod (Ioi 0)) volume :=
    (integrableOn_schwingerKernelDensity hϑ).sub hint_η
  have hpos_ae : ∀ᵐ p : ℝ × ℝ ∂volume.restrict ((Ioi 0).prod (Ioi 0)),
      0 ≤ schwingerKernelDensity ϑ p -
        schwingerKernelDensity ϑ p * Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * ‖η‖ ^ 2) := by
    refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
      (Eventually.of_forall fun p hp ↦ ?_)
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    have hnn : 0 ≤ schwingerKernelDensity ϑ p := schwingerKernelDensity_nonneg hϑ hp
    have hexp_le : Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * ‖η‖ ^ 2) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hdiv : 0 ≤ p.1 * p.2 / (p.1 + p.2) := div_nonneg (mul_nonneg hp1.le hp2.le) (by linarith)
      nlinarith [sq_nonneg ‖η‖]
    nlinarith
  have hdiff_pos : 0 < ∫ p : ℝ × ℝ in (Ioi 0).prod (Ioi 0),
      schwingerKernelDensity ϑ p -
        schwingerKernelDensity ϑ p * Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * ‖η‖ ^ 2) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hpos_ae hint_diff]
    have hsupp : ((Ioi (0 : ℝ)).prod (Ioi (0 : ℝ))) ⊆
        Function.support (fun p : ℝ × ℝ ↦
          schwingerKernelDensity ϑ p -
            schwingerKernelDensity ϑ p * Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * ‖η‖ ^ 2)) ∩
          ((Ioi 0).prod (Ioi 0)) := by
      intro p hp
      refine ⟨?_, hp⟩
      have hp1 : 0 < p.1 := hp.1
      have hp2 : 0 < p.2 := hp.2
      have hη_pos : 0 < ‖η‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hη)
      have hexp_lt : Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * ‖η‖ ^ 2) < 1 := by
        refine Real.exp_lt_one_iff.mpr ?_
        have hdiv : 0 < p.1 * p.2 / (p.1 + p.2) := div_pos (mul_pos hp1 hp2) (by linarith)
        nlinarith
      have hsd : 0 < schwingerKernelDensity ϑ p := schwingerKernelDensity_pos hϑ hp
      exact ne_of_gt (by nlinarith)
    have hvol_pos : 0 < (volume : Measure (ℝ × ℝ)) ((Ioi (0 : ℝ)).prod (Ioi (0 : ℝ))) := by
      change 0 < (volume : Measure (ℝ × ℝ)) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioi, ENNReal.top_mul_top]
      simp
    exact lt_of_lt_of_le hvol_pos (measure_mono hsupp)
  rw [integral_sub (integrableOn_schwingerKernelDensity hϑ) hint_η] at hdiff_pos
  linarith

/-- Sharp global upper bound at the origin (`paper.tex:1098–1099`): for `1 < ϑ` and every
`η : Vec3`,
`∫ ω, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) ≤ ∫ ω, (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)`. -/
theorem integral_coulomb_kernel_weight_le_origin {ϑ : ℝ} (hϑ : 1 < ϑ) (η : Vec3) :
    ∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) ≤
      ∫ ω : Vec3, (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) := by
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  · exact (integral_coulomb_kernel_weight_lt hϑ hη).le

/-- Sharp constant bound `π ^ 2 * kappa ϑ` for the shifted 3D Coulomb kernel integral
(`paper.tex:1088–1100, 1222–1228`): for `1 < ϑ` and every `η : Vec3`,
`∫ ω, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) ≤ π ^ 2 * kappa ϑ`. -/
theorem integral_coulomb_kernel_weight_le_pi_sq_kappa {ϑ : ℝ} (hϑ : 1 < ϑ) (η : Vec3) :
    ∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) ≤ π ^ 2 * kappa ϑ :=
  (integral_coulomb_kernel_weight_le_origin hϑ η).trans
    (integral_inv_norm_sq_mul_weight hϑ).2.le

/-- Continuity everywhere (hence at `η = 0`, `paper.tex:1097–1099`) of
`η ↦ ∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)` for `1 < ϑ`. -/
theorem continuous_integral_coulomb_kernel_weight {ϑ : ℝ} (hϑ : 1 < ϑ) :
    Continuous (fun η : Vec3 ↦ ∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) := by
  have heq : (fun η : Vec3 ↦ ∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) =
      fun η : Vec3 ↦ ∫ p : ℝ × ℝ in (Ioi 0).prod (Ioi 0),
        schwingerKernelDensity ϑ p * Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * ‖η‖ ^ 2) :=
    funext fun η ↦ (integral_coulomb_kernel_weight_eq_schwinger hϑ η).2
  rw [heq]
  refine MeasureTheory.continuous_of_dominated
    (bound := schwingerKernelDensity ϑ)
    (fun η ↦ (integral_coulomb_kernel_weight_eq_schwinger hϑ η).1.aestronglyMeasurable)
    (fun η ↦ (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
      (Eventually.of_forall fun p hp ↦ ?_))
    (integrableOn_schwingerKernelDensity hϑ)
    (Eventually.of_forall fun p ↦
      continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))))
  have hp1 : 0 < p.1 := hp.1
  have hp2 : 0 < p.2 := hp.2
  have hnn : 0 ≤ schwingerKernelDensity ϑ p := schwingerKernelDensity_nonneg hϑ hp
  have hexp_le : Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * ‖η‖ ^ 2) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hdiv : 0 ≤ p.1 * p.2 / (p.1 + p.2) := div_nonneg (mul_nonneg hp1.le hp2.le) (by linarith)
    nlinarith [sq_nonneg ‖η‖]
  rw [Real.norm_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right hnn hexp_le

/-- Continuity at `η = 0` (`paper.tex:1097–1099`) of
`η ↦ ∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)` for `1 < ϑ`. -/
theorem continuousAt_integral_coulomb_kernel_weight_zero {ϑ : ℝ} (hϑ : 1 < ϑ) :
    ContinuousAt (fun η : Vec3 ↦ ∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) 0 :=
  (continuous_integral_coulomb_kernel_weight hϑ).continuousAt

/-- Combined statement of the unnumbered Appendix Lemma (`paper.tex:1088–1100`): for `ϑ > 1`,
`I(η) := ∫ ω, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)` satisfies `I(η) < I(0)` for every
`η ≠ 0`, is continuous at `η = 0`, and attains its global maximum at `η = 0`. -/
theorem appendix_coulomb_kernel_weight_lemma {ϑ : ℝ} (hϑ : 1 < ϑ) :
    let I : Vec3 → ℝ := fun η ↦ ∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)
    (∀ η : Vec3, η ≠ 0 → I η < I 0) ∧ ContinuousAt I 0 ∧ IsMaxOn I univ 0 := by
  refine ⟨fun η hη ↦ ?_, continuousAt_integral_coulomb_kernel_weight_zero hϑ, fun η _ ↦ ?_⟩
  · simpa using integral_coulomb_kernel_weight_lt hϑ hη
  · simpa using integral_coulomb_kernel_weight_le_origin hϑ η

/-! ### Tightened Lemma 2.3 with Constant `κ(ϑ) / 2` (`paper.tex:490–493, 1208–1231`) -/

/-- Sharpened Tonelli `lintegral` bound for `coulombKernelOp`: for `1 < ϑ` and any
`AEStronglyMeasurable` function `f : Vec3 → ℂ`,
`∫⁻ ω, ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖coulombKernelOp f ω‖ₑ` is at most
`ofReal (kappa ϑ / 2) * ∫⁻ η, ‖f η‖ₑ`. -/
theorem lintegral_weight_mul_enorm_coulombKernelOp_le_half {ϑ : ℝ} (hϑ : 1 < ϑ) {f : Vec3 → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ ω : Vec3, ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖coulombKernelOp f ω‖ₑ ≤
      ENNReal.ofReal (kappa ϑ / 2) * ∫⁻ η : Vec3, ‖f η‖ₑ := by
  have henorm_ofReal : ∀ {r : ℝ}, 0 ≤ r → ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := fun {r} hr ↦ by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]
  have hpt : ∀ ω : Vec3,
      ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖coulombKernelOp f ω‖ₑ ≤
        ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
          ∫⁻ η : Vec3,
            ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ₑ := by
    intro ω
    rw [coulombKernelOp_def, eNorm_mul, henorm_ofReal (by positivity)]
    calc ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) *
          (ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
            ‖∫ η : Vec3, (((‖ω - η‖ ^ 2)⁻¹ : ℝ) : ℂ) * f η‖ₑ)
        ≤ ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) *
            (ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
              ∫⁻ η : Vec3, ‖(((‖ω - η‖ ^ 2)⁻¹ : ℝ) : ℂ) * f η‖ₑ) := by
          gcongr
          exact eNorm_integral_le_lintegral_eNorm _
      _ = ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
            (ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) *
              ∫⁻ η : Vec3, ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹) * ‖f η‖ₑ) := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2))), mul_assoc]
          congr 2
          refine lintegral_congr fun η ↦ ?_
          rw [eNorm_mul, henorm_ofReal (by positivity)]
      _ = ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
            ∫⁻ η : Vec3,
              ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ₑ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun η ↦ ?_
          rw [← mul_assoc, ENNReal.ofReal_mul (by positivity),
            mul_comm (ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)))]
  have hmeas_prod : AEMeasurable
      (fun p : Vec3 × Vec3 ↦
        ENNReal.ofReal ((‖p.1 - p.2‖ ^ 2)⁻¹ * (1 + ‖p.1‖ ^ 2) ^ (-ϑ / 2)) * ‖f p.2‖ₑ)
      (volume.prod volume) := by
    have hker : Measurable (fun p : Vec3 × Vec3 ↦
        ENNReal.ofReal ((‖p.1 - p.2‖ ^ 2)⁻¹ * (1 + ‖p.1‖ ^ 2) ^ (-ϑ / 2))) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have h1 : Measurable (fun p : Vec3 × Vec3 ↦ (‖p.1 - p.2‖ ^ 2)⁻¹) :=
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const 2).inv
      have h2 : Measurable (fun p : Vec3 × Vec3 ↦ (1 + ‖p.1‖ ^ 2) ^ (-ϑ / 2)) :=
        Measurable.pow_const
          (measurable_const.add ((continuous_norm.comp continuous_fst).measurable.pow_const 2)) _
      exact h1.mul h2
    exact hker.aemeasurable.mul
      (hf.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  calc ∫⁻ ω : Vec3, ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖coulombKernelOp f ω‖ₑ
      ≤ ∫⁻ ω : Vec3, ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
          ∫⁻ η : Vec3,
            ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ₑ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
          ∫⁻ ω : Vec3, ∫⁻ η : Vec3,
            ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
          ∫⁻ η : Vec3, ∫⁻ ω : Vec3,
            ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ₑ := by
        rw [lintegral_lintegral_swap hmeas_prod]
    _ = ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
          ∫⁻ η : Vec3,
            (∫⁻ ω : Vec3, ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2))) *
              ‖f η‖ₑ := by
        congr 1
        refine lintegral_congr fun η ↦ ?_
        exact lintegral_mul_const'' _ (by
          refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
          have h1 : Measurable (fun ω : Vec3 ↦ (‖ω - η‖ ^ 2)⁻¹) :=
            ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const 2).inv
          have h2 : Measurable (fun ω : Vec3 ↦ (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) :=
            (measurable_const.add (continuous_norm.measurable.pow_const 2)).pow_const _
          exact h1.mul h2)
    _ ≤ ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
          ∫⁻ η : Vec3, ENNReal.ofReal (π ^ 2 * kappa ϑ) * ‖f η‖ₑ := by
        gcongr with η
        obtain ⟨hint, _⟩ := integral_coulomb_kernel_weight_le hϑ η
        rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
        exact ENNReal.ofReal_le_ofReal (integral_coulomb_kernel_weight_le_pi_sq_kappa hϑ η)
    _ = ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
          (ENNReal.ofReal (π ^ 2 * kappa ϑ) * ∫⁻ η : Vec3, ‖f η‖ₑ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (kappa ϑ / 2) * ∫⁻ η : Vec3, ‖f η‖ₑ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hpi2 : (2 * π ^ 2 : ℝ) ≠ 0 := by positivity
        field_simp [hpi2]

/-- Tightened Lemma 2.3 weighted `L¹` bound for `coulombKernelOp` on any integrable function
`f : Vec3 → ℂ` (`paper.tex:1229–1231`):
`∫ ω, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖ ≤ (kappa ϑ / 2) * ∫ ω, ‖f ω‖`. -/
theorem coulombKernelOp_weightedL1_bound_of_integrable_half {ϑ : ℝ} (hϑ : 1 < ϑ) {f : Vec3 → ℂ}
    (hf : Integrable f volume) :
    Integrable (fun ω : Vec3 ↦ (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖) volume ∧
      ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖ ≤
        (kappa ϑ / 2) * ∫ ω : Vec3, ‖f ω‖ := by
  obtain ⟨hint, _⟩ := coulombKernelOp_weightedL1_bound_of_integrable hϑ hf
  have hlin := lintegral_weight_mul_enorm_coulombKernelOp_le_half hϑ hf.aestronglyMeasurable
  have hnonneg_rhs : 0 ≤ (kappa ϑ / 2) * ∫ ω : Vec3, ‖f ω‖ :=
    mul_nonneg (by linarith [kappa_pos hϑ]) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hle : ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖ ≤
      (kappa ϑ / 2) * ∫ ω : Vec3, ‖f ω‖ := by
    rw [← ENNReal.ofReal_le_ofReal_iff hnonneg_rhs,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity),
      ENNReal.ofReal_mul (by linarith [kappa_pos hϑ]),
      ofReal_integral_eq_lintegral_ofReal hf.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    calc ∫⁻ ω : Vec3, ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖)
        = ∫⁻ ω : Vec3,
            ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖coulombKernelOp f ω‖ₑ := by
          refine lintegral_congr fun ω ↦ ?_
          rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
      _ ≤ ENNReal.ofReal (kappa ϑ / 2) * ∫⁻ η : Vec3, ‖f η‖ₑ := hlin
      _ = ENNReal.ofReal (kappa ϑ / 2) * ∫⁻ η : Vec3, ENNReal.ofReal ‖f η‖ := by
          congr 1
          refine lintegral_congr fun η ↦ (ofReal_norm (f η)).symm
  exact ⟨hint, hle⟩

/-- Tightened Lemma 2.3 weighted `L¹` bound for `coulombKernelOp` on Schwartz functions
`f : 𝓢(Vec3, ℂ)` (`paper.tex:490–493, 1229–1231`):
`∫ ω, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖ ≤ (kappa ϑ / 2) * ∫ ω, ‖f ω‖`. -/
theorem coulombKernelOp_weightedL1_bound_half {ϑ : ℝ} (hϑ : 1 < ϑ) (f : 𝓢(Vec3, ℂ)) :
    Integrable (fun ω : Vec3 ↦ (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖) volume ∧
      ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖ ≤
        (kappa ϑ / 2) * ∫ ω : Vec3, ‖f ω‖ :=
  coulombKernelOp_weightedL1_bound_of_integrable_half hϑ f.integrable

/-! ### Exact Tonelli Equality for Nonnegative Functions (`paper.tex:449–450, 1219–1250`) -/

/-- Exact Tonelli identity for real-valued, nonnegative integrable functions
(`paper.tex:449–450, 1219–1221`): when `∀ η, 0 ≤ (f η).re ∧ (f η).im = 0`,
`∫ ω, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖ =
  (2 * π ^ 2)⁻¹ * ∫ η, (∫ ω, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖`. -/
theorem coulombKernelOp_weightedL1_eq_of_nonneg {ϑ : ℝ} (hϑ : 1 < ϑ) {f : Vec3 → ℂ}
    (hf : Integrable f volume) (hf_nn : ∀ η : Vec3, 0 ≤ (f η).re ∧ (f η).im = 0) :
    ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖ =
      (2 * π ^ 2)⁻¹ *
        ∫ η : Vec3,
          (∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ := by
  have hf_eq_re : ∀ η : Vec3, f η = ((f η).re : ℂ) := fun η ↦
    Complex.ext rfl (by simp [(hf_nn η).2])
  have hf_norm_eq : ∀ η : Vec3, ‖f η‖ = (f η).re := fun η ↦ by
    rw [hf_eq_re η, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (hf_nn η).1]
  have hmeas_prod : AEMeasurable
      (fun p : Vec3 × Vec3 ↦
        ENNReal.ofReal ((‖p.1 - p.2‖ ^ 2)⁻¹ * (1 + ‖p.1‖ ^ 2) ^ (-ϑ / 2)) * ‖f p.2‖ₑ)
      (volume.prod volume) := by
    have hker : Measurable (fun p : Vec3 × Vec3 ↦
        ENNReal.ofReal ((‖p.1 - p.2‖ ^ 2)⁻¹ * (1 + ‖p.1‖ ^ 2) ^ (-ϑ / 2))) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have h1 : Measurable (fun p : Vec3 × Vec3 ↦ (‖p.1 - p.2‖ ^ 2)⁻¹) :=
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const 2).inv
      have h2 : Measurable (fun p : Vec3 × Vec3 ↦ (1 + ‖p.1‖ ^ 2) ^ (-ϑ / 2)) :=
        Measurable.pow_const
          (measurable_const.add ((continuous_norm.comp continuous_fst).measurable.pow_const 2)) _
      exact h1.mul h2
    exact hker.aemeasurable.mul
      (hf.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hker_f : AEMeasurable
      (fun p : Vec3 × Vec3 ↦ ENNReal.ofReal ((‖p.1 - p.2‖ ^ 2)⁻¹) * ‖f p.2‖ₑ)
      (volume.prod volume) :=
    (ENNReal.measurable_ofReal.comp
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const
        2).inv).aemeasurable.mul
      (hf.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have houter_fin :
      ∫⁻ ω : Vec3, ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) *
        ∫⁻ η : Vec3, ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹) * ‖f η‖ₑ < ⊤ := by
    have heq :
        ∫⁻ ω : Vec3, ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) *
          ∫⁻ η : Vec3, ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹) * ‖f η‖ₑ =
        ∫⁻ η : Vec3,
          (∫⁻ ω : Vec3, ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2))) *
            ‖f η‖ₑ := by
      have h1 : ∀ ω : Vec3,
          ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) *
            ∫⁻ η : Vec3, ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹) * ‖f η‖ₑ =
          ∫⁻ η : Vec3,
            ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ₑ := by
        intro ω
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun η ↦ ?_
        rw [← mul_assoc, ENNReal.ofReal_mul (by positivity),
          mul_comm (ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)))]
      simp_rw [h1]
      rw [lintegral_lintegral_swap hmeas_prod]
      refine lintegral_congr fun η ↦ ?_
      exact lintegral_mul_const'' _ (by
        refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
        have h1' : Measurable (fun ω : Vec3 ↦ (‖ω - η‖ ^ 2)⁻¹) :=
          ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const 2).inv
        have h2' : Measurable (fun ω : Vec3 ↦ (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) :=
          (measurable_const.add (continuous_norm.measurable.pow_const 2)).pow_const _
        exact h1'.mul h2')
    rw [heq]
    calc ∫⁻ η : Vec3,
          (∫⁻ ω : Vec3, ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2))) *
            ‖f η‖ₑ
        ≤ ∫⁻ η : Vec3, ENNReal.ofReal (π ^ 2 * kappa ϑ) * ‖f η‖ₑ := by
          gcongr with η
          obtain ⟨hint_η, _⟩ := integral_coulomb_kernel_weight_le hϑ η
          rw [← ofReal_integral_eq_lintegral_ofReal hint_η
            (Eventually.of_forall fun _ ↦ by positivity)]
          exact ENNReal.ofReal_le_ofReal (integral_coulomb_kernel_weight_le_pi_sq_kappa hϑ η)
      _ = ENNReal.ofReal (π ^ 2 * kappa ϑ) * ∫⁻ η : Vec3, ‖f η‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2
  have hae_fin : ∀ᵐ ω : Vec3 ∂volume,
      ∫⁻ η : Vec3, ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹) * ‖f η‖ₑ < ⊤ := by
    have hw_meas : AEMeasurable (fun ω : Vec3 ↦ ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)))
        volume :=
      (ENNReal.measurable_ofReal.comp
        ((measurable_const.add (continuous_norm.measurable.pow_const 2)).pow_const _)).aemeasurable
    have hmeas_outer : AEMeasurable
        (fun ω : Vec3 ↦
          ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) *
            ∫⁻ η : Vec3, ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹) * ‖f η‖ₑ) volume :=
      hw_meas.mul hker_f.lintegral_prod_right'
    have hae := ae_lt_top' hmeas_outer houter_fin.ne
    filter_upwards [hae] with ω hω
    have hw_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact lt_top_iff_ne_top.mpr fun htop ↦ by
      rw [htop, ENNReal.mul_top hw_pos.ne'] at hω
      exact lt_irrefl ⊤ hω
  have hae_enorm_eq : ∀ᵐ ω : Vec3 ∂volume,
      ‖coulombKernelOp f ω‖ₑ =
        ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
          ∫⁻ η : Vec3, ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹) * ‖f η‖ₑ := by
    filter_upwards [hae_fin] with ω hω_fin
    have hg_meas : AEStronglyMeasurable (fun η : Vec3 ↦ (‖ω - η‖ ^ 2)⁻¹ * (f η).re) volume := by
      have hk : Measurable (fun η : Vec3 ↦ (‖ω - η‖ ^ 2)⁻¹) :=
        ((continuous_norm.comp (continuous_const.sub continuous_id)).measurable.pow_const 2).inv
      exact hk.aestronglyMeasurable.mul hf.aestronglyMeasurable.re
    have hg_int : Integrable (fun η : Vec3 ↦ (‖ω - η‖ ^ 2)⁻¹ * (f η).re) volume := by
      refine ⟨hg_meas, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hae_g : ∀ᵐ η : Vec3 ∂volume,
          ‖(‖ω - η‖ ^ 2)⁻¹ * (f η).re‖ₑ = ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹) * ‖f η‖ₑ :=
        Eventually.of_forall fun η ↦ by
          rw [Real.eNorm_eq_ofReal (mul_nonneg (by positivity) (hf_nn η).1),
            ENNReal.ofReal_mul (by positivity), ← hf_norm_eq η, ofReal_norm]
      rw [lintegral_congr_ae hae_g]
      exact hω_fin
    have hint_c :
        ∫ η : Vec3, (((‖ω - η‖ ^ 2)⁻¹ : ℝ) : ℂ) * f η =
          ((∫ η : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (f η).re : ℝ) : ℂ) := by
      have hcongr : ∀ η : Vec3,
          (((‖ω - η‖ ^ 2)⁻¹ : ℝ) : ℂ) * f η =
            (((‖ω - η‖ ^ 2)⁻¹ * (f η).re : ℝ) : ℂ) := fun η ↦ by
        rw [Complex.ofReal_mul, ← hf_eq_re η]
      simp_rw [hcongr]
      exact integral_ofReal
    rw [coulombKernelOp_def, hint_c, eNorm_mul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun η ↦ mul_nonneg (by positivity) (hf_nn η).1),
      ofReal_integral_eq_lintegral_ofReal hg_int
        (Eventually.of_forall fun η ↦ mul_nonneg (by positivity) (hf_nn η).1)]
    congr 1
    refine lintegral_congr fun η ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity), ← hf_norm_eq η, ofReal_norm]
  have hae_lhs_eq : ∀ᵐ ω : Vec3 ∂volume,
      ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖coulombKernelOp f ω‖ₑ =
        ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
          ∫⁻ η : Vec3,
            ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ₑ := by
    filter_upwards [hae_enorm_eq] with ω hω
    rw [hω, ← mul_assoc, mul_comm (ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2))), mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun η ↦ ?_
    rw [← mul_assoc, ENNReal.ofReal_mul (by positivity),
      mul_comm (ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)))]
  have hlhs_int := (coulombKernelOp_weightedL1_bound_of_integrable hϑ hf).1
  have hrhs_meas : AEStronglyMeasurable
      (fun η : Vec3 ↦
        (∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖) volume :=
    (continuous_integral_coulomb_kernel_weight hϑ).aestronglyMeasurable.mul
      hf.norm.aestronglyMeasurable
  have hrhs_int : Integrable
      (fun η : Vec3 ↦
        (∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖) volume := by
    refine (hf.norm.const_mul (π ^ 2 * kappa ϑ)).mono' hrhs_meas
      (Eventually.of_forall fun η ↦ ?_)
    have hnn_int : 0 ≤ ∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) :=
      integral_nonneg fun _ ↦ by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hnn_int (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (integral_coulomb_kernel_weight_le_pi_sq_kappa hϑ η)
      (norm_nonneg _)
  have heq_ofReal :
      ENNReal.ofReal (∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖) =
        ENNReal.ofReal
          ((2 * π ^ 2)⁻¹ *
            ∫ η : Vec3,
              (∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hlhs_int (Eventually.of_forall fun _ ↦ by positivity),
      ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hrhs_int
        (Eventually.of_forall fun η ↦
          mul_nonneg (integral_nonneg fun _ ↦ by positivity) (norm_nonneg _))]
    calc ∫⁻ ω : Vec3, ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖)
        = ∫⁻ ω : Vec3, ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖coulombKernelOp f ω‖ₑ := by
          refine lintegral_congr fun ω ↦ ?_
          rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
      _ = ∫⁻ ω : Vec3, ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
            ∫⁻ η : Vec3,
              ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ₑ :=
          lintegral_congr_ae hae_lhs_eq
      _ = ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
            ∫⁻ ω : Vec3, ∫⁻ η : Vec3,
              ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
            ∫⁻ η : Vec3, ∫⁻ ω : Vec3,
              ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ₑ := by
          rw [lintegral_lintegral_swap hmeas_prod]
      _ = ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
            ∫⁻ η : Vec3,
              ENNReal.ofReal
                ((∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖) := by
          congr 1
          refine lintegral_congr fun η ↦ ?_
          obtain ⟨hint_η, _⟩ := integral_coulomb_kernel_weight_le hϑ η
          rw [lintegral_mul_const'' _ (by
            refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
            have h1' : Measurable (fun ω : Vec3 ↦ (‖ω - η‖ ^ 2)⁻¹) :=
              ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const
                2).inv
            have h2' : Measurable (fun ω : Vec3 ↦ (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) :=
              (measurable_const.add (continuous_norm.measurable.pow_const 2)).pow_const _
            exact h1'.mul h2'),
            ← ofReal_integral_eq_lintegral_ofReal hint_η
              (Eventually.of_forall fun _ ↦ by positivity),
            ENNReal.ofReal_mul (integral_nonneg fun _ ↦ by positivity), ofReal_norm]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ by positivity)
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦
      mul_nonneg (integral_nonneg fun _ ↦ by positivity) (norm_nonneg _)))).mp heq_ofReal

/-- Neighborhood lower bound from continuity at `η = 0` (`paper.tex:1231–1240`): for `1 < ϑ`
and `0 < ε`, there exists `δ > 0` such that for all `η ∈ Metric.ball (0 : Vec3) δ`,
`(1 - ε) * ∫ ω, (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) ≤
  ∫ ω, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)`. -/
theorem exists_ball_integral_coulomb_kernel_weight_ge {ϑ ε : ℝ} (hϑ : 1 < ϑ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η ∈ Metric.ball (0 : Vec3) δ,
      (1 - ε) * (∫ ω : Vec3, (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) ≤
        ∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) := by
  let I : Vec3 → ℝ := fun η ↦ ∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)
  have hI0_eq : I 0 = ∫ ω : Vec3, (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) := by
    dsimp only [I]
    simp
  have hI0_pos : 0 < I 0 := by
    rw [hI0_eq, (integral_inv_norm_sq_mul_weight hϑ).2]
    exact mul_pos (sq_pos_of_pos pi_pos) (kappa_pos hϑ)
  have hlt : (1 - ε) * I 0 < I 0 := by nlinarith
  have hcont := continuousAt_integral_coulomb_kernel_weight_zero hϑ
  have hev : ∀ᶠ η in 𝓝 (0 : Vec3), (1 - ε) * I 0 < I η :=
    hcont.eventually (Ioi_mem_nhds hlt)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun η hη ↦ ?_⟩
  rw [← hI0_eq]
  exact (hδ (Metric.mem_ball.mp hη)).le

/-- Lower bound for localized nonnegative functions (`paper.tex:1240–1250`): for `1 < ϑ` and
`0 < ε`, there exists `δ > 0` such that every real-valued nonnegative integrable function `f`
vanishing outside `Metric.ball (0 : Vec3) δ` satisfies
`(1 - ε) * (kappa ϑ / 2) * ∫ ω, ‖f ω‖ ≤ ∫ ω, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖`. -/
theorem coulombKernelOp_weightedL1_ge_of_nonneg_support {ϑ ε : ℝ} (hϑ : 1 < ϑ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ f : Vec3 → ℂ, Integrable f volume → (∀ ω : Vec3, 0 ≤ (f ω).re ∧ (f ω).im = 0) →
        (∀ ω : Vec3, ω ∉ Metric.ball (0 : Vec3) δ → f ω = 0) →
        (1 - ε) * (kappa ϑ / 2) * ∫ ω : Vec3, ‖f ω‖ ≤
          ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_ball_integral_coulomb_kernel_weight_ge hϑ hε
  refine ⟨δ, hδ_pos, fun f hf hf_nn hf_supp ↦ ?_⟩
  rw [coulombKernelOp_weightedL1_eq_of_nonneg hϑ hf hf_nn]
  have hrhs_int : Integrable
      (fun η : Vec3 ↦
        (∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖) volume := by
    refine (hf.norm.const_mul (π ^ 2 * kappa ϑ)).mono'
      ((continuous_integral_coulomb_kernel_weight hϑ).aestronglyMeasurable.mul
        hf.norm.aestronglyMeasurable)
      (Eventually.of_forall fun η ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun _ ↦ by positivity) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (integral_coulomb_kernel_weight_le_pi_sq_kappa hϑ η)
      (norm_nonneg _)
  have hle_pt : ∀ η : Vec3,
      (1 - ε) * (π ^ 2 * kappa ϑ) * ‖f η‖ ≤
        (∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ := by
    intro η
    by_cases hη : η ∈ Metric.ball (0 : Vec3) δ
    · have h1 := hδ η hη
      rw [(integral_inv_norm_sq_mul_weight hϑ).2] at h1
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · rw [hf_supp η hη, norm_zero, mul_zero, mul_zero]
  have hint_mono := integral_mono (hf.norm.const_mul ((1 - ε) * (π ^ 2 * kappa ϑ))) hrhs_int hle_pt
  rw [integral_const_mul] at hint_mono
  calc (1 - ε) * (kappa ϑ / 2) * ∫ η : Vec3, ‖f η‖
      = (2 * π ^ 2)⁻¹ * (((1 - ε) * (π ^ 2 * kappa ϑ)) * ∫ η : Vec3, ‖f η‖) := by
        have hpi2 : (2 * π ^ 2 : ℝ) ≠ 0 := by positivity
        field_simp [hpi2]
    _ ≤ (2 * π ^ 2)⁻¹ *
          ∫ η : Vec3,
            (∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ :=
        mul_le_mul_of_nonneg_left hint_mono (by positivity)

/-- Schwartz-space sharpness witness (`paper.tex:483–493, 1240–1250`): for `1 < ϑ` and `0 < ε`,
there exists a nonzero real-valued nonnegative Schwartz function `f : 𝓢(Vec3, ℂ)` achieving
`(1 - ε) * (kappa ϑ / 2) * ∫ ω, ‖f ω‖ ≤ ∫ ω, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖`. -/
theorem exists_schwartz_coulombKernelOp_weightedL1_ge {ϑ ε : ℝ} (hϑ : 1 < ϑ) (hε : 0 < ε) :
    ∃ f : 𝓢(Vec3, ℂ),
      (∀ ω : Vec3, 0 ≤ (f ω).re ∧ (f ω).im = 0) ∧
      0 < ∫ ω : Vec3, ‖f ω‖ ∧
      (1 - ε) * (kappa ϑ / 2) * ∫ ω : Vec3, ‖f ω‖ ≤
        ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖ := by
  obtain ⟨δ, hδ_pos, hge⟩ := coulombKernelOp_weightedL1_ge_of_nonneg_support hϑ hε
  let b : ContDiffBump (0 : Vec3) := ⟨δ / 2, δ, by linarith, by linarith⟩
  let g : Vec3 → ℂ := fun ω ↦ (b ω : ℂ)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hg_supp : Function.support g ⊆ Metric.ball 0 δ := by
    intro ω hω
    by_contra hnot
    have hzero : b ω = 0 := b.zero_of_le_dist (by simpa [Metric.mem_ball] using hnot)
    exact hω (by simp [g, hzero])
  have hg_cs : HasCompactSupport g := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let f : 𝓢(Vec3, ℂ) := hg_cs.toSchwartzMap hg_cd
  have hf_nn : ∀ ω : Vec3, 0 ≤ (f ω).re ∧ (f ω).im = 0 := fun ω ↦ by
    change 0 ≤ (g ω).re ∧ (g ω).im = 0
    simp [g, b.nonneg]
  have hf_supp : ∀ ω : Vec3, ω ∉ Metric.ball 0 δ → (f : Vec3 → ℂ) ω = 0 := fun ω hω ↦ by
    by_contra hne
    exact hω (hg_supp hne)
  have hf_int_pos : 0 < ∫ ω : Vec3, ‖f ω‖ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ norm_nonneg _) f.integrable.norm]
    have hsub : Metric.ball (0 : Vec3) (δ / 2) ⊆ Function.support (fun ω : Vec3 ↦ ‖f ω‖) := by
      intro ω hω
      have hb1 : b ω = 1 :=
        b.one_of_mem_closedBall (Metric.ball_subset_closedBall (by simpa [b] using hω))
      change ‖g ω‖ ≠ 0
      simp [g, hb1]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 (by linarith)) (measure_mono hsub)
  exact ⟨f, hf_nn, hf_int_pos, hge f f.integrable hf_nn hf_supp⟩

/-- Best-possible constant theorem (`paper.tex:490–493, 1078–1086`): for `1 < ϑ`, no constant
`c < kappa ϑ / 2` can satisfy the weighted `L¹` estimate
`∫ ω, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖ ≤ c * ∫ ω, ‖f ω‖` for all
`f : 𝓢(Vec3, ℂ)`. -/
theorem not_coulombKernelOp_weightedL1_bound_lt_half {ϑ c : ℝ} (hϑ : 1 < ϑ)
    (hc : c < kappa ϑ / 2) :
    ¬ ∀ f : 𝓢(Vec3, ℂ),
      ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖ ≤ c * ∫ ω : Vec3, ‖f ω‖ := by
  intro hall
  have hκ_pos : 0 < kappa ϑ / 2 := by linarith [kappa_pos hϑ]
  let ε : ℝ := (kappa ϑ / 2 - c) / (2 * (kappa ϑ / 2))
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨f, _, hf_pos, hf_ge⟩ := exists_schwartz_coulombKernelOp_weightedL1_ge hϑ hε_pos
  have hle := hall f
  have hmid : (1 - ε) * (kappa ϑ / 2) = (kappa ϑ / 2 + c) / 2 := by
    have hκ0 : kappa ϑ ≠ 0 := (kappa_pos hϑ).ne'
    dsimp only [ε]
    field_simp [hκ0]
    ring
  have hlt_c : c < (1 - ε) * (kappa ϑ / 2) := by
    rw [hmid]
    linarith
  have hlt_prod : c * ∫ ω : Vec3, ‖f ω‖ < (1 - ε) * (kappa ϑ / 2) * ∫ ω : Vec3, ‖f ω‖ :=
    mul_lt_mul_of_pos_right hlt_c hf_pos
  linarith

end Papers.arxiv_2502_17950
