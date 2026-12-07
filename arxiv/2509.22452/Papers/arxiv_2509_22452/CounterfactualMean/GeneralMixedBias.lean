module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rotnitzky, Ezequiel Smucler, James
   M. Robins, "A note on the relation between one-step, outcome regression and IPW-type
   estimators of parameters with the mixed bias property", arXiv:2509.22452,
   https://arxiv.org/abs/2509.22452v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22452.CounterfactualMean.GeneralOverlapModel

import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# General DQM Derivative and Overlap Helpers for `counterfactualMeanParam`

This module proves pathwise differentiability of `counterfactualMeanParam` on general measurable
covariate spaces `(ℒ : Type*) [MeasurableSpace ℒ]` along DQM submodels in `cfOverlapModel ℒ C δ`
(`0 ≤ δ`) with influence function `MeasureTheory.aipwScore`, and provides shared boundedness and
measurability helpers for downstream decomposition proofs.

## Main declarations

- `Papers.arxiv_2509_22452.tendsto_integral_sub_div_of_hasDQMScoreAt`: general DQM pathwise
  derivative for bounded measurable observables `f : 𝒳 → ℝ`.
- `Papers.arxiv_2509_22452.covarSigma_le_ambient_gmb`,
  `Papers.arxiv_2509_22452.measurable_trtInd_gmb`,
  `Papers.arxiv_2509_22452.norm_trtInd_le_one_gmb`,
  `Papers.arxiv_2509_22452.integrable_trtInd_gmb`,
  `Papers.arxiv_2509_22452.integrable_of_bound_gmb`,
  `Papers.arxiv_2509_22452.memLp_of_bound_gmb`,
  `Papers.arxiv_2509_22452.cfOverlapModel_nonneg_bound`,
  `Papers.arxiv_2509_22452.integrable_outcome_of_cfOverlapModel`,
  `Papers.arxiv_2509_22452.abs_cfOutcomeReg_ae_le`,
  `Papers.arxiv_2509_22452.abs_cfCondOutcomeReg_ae_le`: shared overlap and measurability
  helpers.
- `Papers.arxiv_2509_22452.memLp_aipwScore_cfOverlapModel`,
  `Papers.arxiv_2509_22452.tendsto_counterfactualMeanParam_of_hasDQMScoreAt`: DQM pathwise
  derivative of `counterfactualMeanParam` on `cfOverlapModel ℒ C δ` via Hellinger $L^2$ stability
  and `MeasureTheory.aipw_vonMisesRemainder_eq`.
-/

public section

namespace Papers.arxiv_2509_22452

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace

/-! ### 1. General DQM pathwise derivative for bounded measurable observables -/

section BoundedObservableDQM

/-- Pathwise derivative along any DQM submodel of the expectation functional `Q ↦ ∫ x, f x ∂Q`
for a bounded measurable observable `f : 𝒳 → ℝ`. -/
theorem tendsto_integral_sub_div_of_hasDQMScoreAt {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Measure 𝒳} [IsProbabilityMeasure P] {f : 𝒳 → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) {P_path : ℝ → Measure 𝒳} {g : Lp ℝ 2 P}
    (hg : HasDQMScoreAt P_path P g) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (∫ x, f x ∂(P_path t) - ∫ x, f x ∂P))
      (𝓝[≠] 0) (𝓝 (∫ x, f x * g x ∂P)) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hf_lp : MemLp f 2 P := MemLp.of_bound hf_meas.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
  have hcan := MeasureTheory.isCanonicalGradientAt_meanFunctional1 hf_meas ⟨C, hC⟩ hf_lp
  have h_proj :=
    (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous).tendsto
      _).comp (hcan.2 P_path g ⟨hg.2.1.mono fun _ ht ↦ ht, hg⟩)
  have h0 : ⟪hf_lp.toLp f - (MeasureTheory.zeroMeanL2 P).starProjection (hf_lp.toLp f), g⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hg.mem_zeroMeanL2
      (Submodule.sub_starProjection_mem_orthogonal _)
  have h_inner : ⟪(MeasureTheory.zeroMeanL2 P).starProjection (hf_lp.toLp f), g⟫_ℝ =
      ∫ x, f x * g x ∂P := by
    have h1 : ⟪(MeasureTheory.zeroMeanL2 P).starProjection (hf_lp.toLp f), g⟫_ℝ =
        ⟪hf_lp.toLp f, g⟫_ℝ := (sub_eq_zero.mp (by rwa [inner_sub_left] at h0)).symm
    rw [h1, L2.inner_def]
    refine integral_congr_ae (hf_lp.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, RCLike.conj_to_real, hx, mul_comm]
  rw [← h_inner]
  refine h_proj.congr fun t ↦ ?_
  change (t⁻¹ • (MeasureTheory.meanFunctional1 f (P_path t) -
    MeasureTheory.meanFunctional1 f P)).ofLp 0 = _
  simp [MeasureTheory.meanFunctional1_apply, smul_eq_mul]

end BoundedObservableDQM

/-! ### 2. Overlap bounds, Hellinger stability, and DQM derivative of `counterfactualMeanParam` -/

section OverlapDQMDerivative

private def clampR (a b x : ℝ) : ℝ := max a (min b x)

private lemma measurable_clampR {𝒳 : Type*} [MeasurableSpace 𝒳] (a b : ℝ) {f : 𝒳 → ℝ}
    (hf : Measurable f) : Measurable (fun x ↦ clampR a b (f x)) :=
  measurable_const.max (measurable_const.min hf)

private lemma clampR_bounds {a b x : ℝ} (hab : a ≤ b) : a ≤ clampR a b x ∧ clampR a b x ≤ b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampR_abs_le {C x : ℝ} (hC : 0 ≤ C) : |clampR (-C) C x| ≤ C :=
  abs_le.mpr (clampR_bounds (by linarith))

private lemma clampR_eq_self {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) : clampR a b x = x := by
  dsimp [clampR]; rw [min_eq_right hb, max_eq_right ha]

/-- The covariate sub-$\sigma$-algebra on `ℒ × Bool × ℝ` is coarser than the product
$\sigma$-algebra. -/
theorem covarSigma_le_ambient_gmb (ℒ : Type*) [MeasurableSpace ℒ] :
    MeasureTheory.covarSigma ℒ ≤ (inferInstance : MeasurableSpace (ℒ × Bool × ℝ)) :=
  MeasureTheory.covarSigma_le_covarTrtSigma.trans MeasureTheory.covarTrtSigma_le

/-- Measurability of the binary treatment indicator `MeasureTheory.trtInd` on `ℒ × Bool × ℝ`. -/
theorem measurable_trtInd_gmb (ℒ : Type*) [MeasurableSpace ℒ] :
    Measurable (MeasureTheory.trtInd (𝒲 := ℒ)) := by
  change Measurable fun o : ℒ × Bool × ℝ ↦ if o.2.1 then (1 : ℝ) else 0
  exact Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
    measurable_const measurable_const

/-- Pointwise norm bound `‖MeasureTheory.trtInd o‖ ≤ 1` for the binary treatment indicator. -/
theorem norm_trtInd_le_one_gmb {ℒ : Type*} (o : ℒ × Bool × ℝ) :
    ‖MeasureTheory.trtInd o‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (MeasureTheory.trtInd_nonneg o)]; exact MeasureTheory.trtInd_le_one o

/-- Integrability of `MeasureTheory.trtInd` under any finite measure on `ℒ × Bool × ℝ`. -/
theorem integrable_trtInd_gmb {ℒ : Type*} [MeasurableSpace ℒ]
    (P : Measure (ℒ × Bool × ℝ)) [IsFiniteMeasure P] :
    Integrable (MeasureTheory.trtInd (𝒲 := ℒ)) P :=
  (integrable_const (1 : ℝ)).mono' (measurable_trtInd_gmb ℒ).aestronglyMeasurable
    (ae_of_all _ norm_trtInd_le_one_gmb)

/-- Integrability of a bounded measurable real-valued function under a finite measure. -/
theorem integrable_of_bound_gmb {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    [IsFiniteMeasure P] {f : 𝒳 → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f P :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hB x)

/-- Square-integrability (`MemLp f 2 P`) of a bounded measurable real-valued function under a
finite measure. -/
theorem memLp_of_bound_gmb {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    [IsFiniteMeasure P] {f : 𝒳 → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    MemLp f 2 P :=
  MemLp.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hB x)

private lemma cfPropensity_ae_bounds {ℒ : Type*} [MeasurableSpace ℒ]
    (P : Measure (ℒ × Bool × ℝ)) [IsProbabilityMeasure P] :
    ∀ᵐ o ∂P, 0 ≤ cfPropensity P o.1 ∧ cfPropensity P o.1 ≤ 1 := by
  have h0 := condExp_nonneg (m := MeasureTheory.covarSigma ℒ) (μ := P)
    (ae_of_all _ MeasureTheory.trtInd_nonneg)
  have h1 := condExp_mono (integrable_trtInd_gmb P) (integrable_const (1 : ℝ))
    (ae_of_all _ MeasureTheory.trtInd_le_one) (m := MeasureTheory.covarSigma ℒ)
  rw [condExp_const (covarSigma_le_ambient_gmb ℒ) (1 : ℝ)] at h1
  filter_upwards [h0, h1] with o ho0 ho1; rw [cfPropensity_comp_fst]; exact ⟨ho0, ho1⟩

/-- Nonnegativity of the outcome bound `C` whenever `cfOverlapModel ℒ C δ` is inhabited. -/
theorem cfOverlapModel_nonneg_bound {ℒ : Type*} [MeasurableSpace ℒ] {C δ : ℝ}
    {P : Measure (ℒ × Bool × ℝ)} (hP : P ∈ cfOverlapModel ℒ C δ) : 0 ≤ C := by
  have : IsProbabilityMeasure P := hP.1
  have ⟨_, ho⟩ := hP.2.1.exists; exact (abs_nonneg _).trans ho

/-- Integrability of the outcome coordinate `o.2.2` under any law `P ∈ cfOverlapModel ℒ C δ`. -/
theorem integrable_outcome_of_cfOverlapModel {ℒ : Type*} [MeasurableSpace ℒ] {C δ : ℝ}
    {P : Measure (ℒ × Bool × ℝ)} (hP : P ∈ cfOverlapModel ℒ C δ) :
    Integrable (fun o : ℒ × Bool × ℝ ↦ o.2.2) P := by
  have : IsProbabilityMeasure P := hP.1
  exact (integrable_const C).mono' (measurable_snd.comp measurable_snd).aestronglyMeasurable
    (hP.2.1.mono fun _ ho ↦ by rwa [Real.norm_eq_abs])

/-- Almost-everywhere outcome bound `|cfOutcomeReg P o.1| ≤ C` for `P ∈ cfOverlapModel ℒ C δ`
(`0 ≤ δ`). -/
theorem abs_cfOutcomeReg_ae_le {ℒ : Type*} [MeasurableSpace ℒ] {C δ : ℝ} (hδ : 0 ≤ δ)
    {P : Measure (ℒ × Bool × ℝ)} (hP : P ∈ cfOverlapModel ℒ C δ) :
    ∀ᵐ o ∂P, |cfOutcomeReg P o.1| ≤ C := by
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨_, hY_bd, δ', hδ_lt, hδ'_ae⟩ := hP
  have hδ'_pos : 0 < δ' := hδ.trans_lt hδ_lt
  have hprod_int : Integrable (fun o : ℒ × Bool × ℝ ↦ MeasureTheory.trtInd o * o.2.2) P :=
    (integrable_outcome_of_cfOverlapModel ⟨inferInstance, hY_bd, δ', hδ_lt, hδ'_ae⟩).bdd_mul
      (measurable_trtInd_gmb ℒ).aestronglyMeasurable (ae_of_all _ norm_trtInd_le_one_gmb)
  have hce_hi := (condExp_mono (m := MeasureTheory.covarSigma ℒ) hprod_int
    ((integrable_trtInd_gmb P).smul C)
    (hY_bd.mono fun o ho ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_comm C]
                              exact mul_le_mul_of_nonneg_left (abs_le.mp ho).2
                                (MeasureTheory.trtInd_nonneg o))).trans
    (condExp_smul (μ := P) C (MeasureTheory.trtInd (𝒲 := ℒ)) (MeasureTheory.covarSigma ℒ)).le
  have hce_lo := (condExp_smul (μ := P) (-C) (MeasureTheory.trtInd (𝒲 := ℒ))
    (MeasureTheory.covarSigma ℒ)).symm.le.trans (condExp_mono (m := MeasureTheory.covarSigma ℒ)
    ((integrable_trtInd_gmb P).smul (-C))
    hprod_int (hY_bd.mono fun o ho ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_comm (-C)]
                                        exact mul_le_mul_of_nonneg_left (abs_le.mp ho).1
                                          (MeasureTheory.trtInd_nonneg o)))
  filter_upwards [hce_lo, hce_hi, hδ'_ae] with o ho_lo ho_hi ho_π
  have hπ_pos : 0 < cfPropensity P o.1 := hδ'_pos.trans_le ho_π
  rw [Pi.smul_apply, smul_eq_mul, ← cfPropensity_comp_fst,
    ← cfPropensity_mul_cfOutcomeReg_comp_fst hπ_pos.ne'] at ho_lo ho_hi
  exact abs_le.mpr ⟨le_of_mul_le_mul_left (by linarith) hπ_pos,
    le_of_mul_le_mul_left (by linarith) hπ_pos⟩

/-- Almost-everywhere bound `|cfCondOutcomeReg P (cfSubvector o)| ≤ C` for
`P ∈ cfOverlapModel ℒ C δ`. -/
theorem abs_cfCondOutcomeReg_ae_le {ℒ : Type*} [MeasurableSpace ℒ] {C δ : ℝ}
    {P : Measure (ℒ × Bool × ℝ)} (hP : P ∈ cfOverlapModel ℒ C δ) :
    ∀ᵐ o ∂P, |cfCondOutcomeReg P (cfSubvector o)| ≤ C := by
  have : IsProbabilityMeasure P := hP.1
  have hY_int := integrable_outcome_of_cfOverlapModel hP
  have hce_hi := condExp_mono (m := MeasureTheory.covarTrtSigma ℒ) hY_int (integrable_const C)
    (hP.2.1.mono fun _ ho ↦ (abs_le.mp ho).2)
  have hce_lo := condExp_mono (m := MeasureTheory.covarTrtSigma ℒ) (integrable_const (-C)) hY_int
    (hP.2.1.mono fun _ ho ↦ (abs_le.mp ho).1)
  rw [condExp_const MeasureTheory.covarTrtSigma_le C] at hce_hi
  rw [condExp_const MeasureTheory.covarTrtSigma_le (-C)] at hce_lo
  filter_upwards [hce_lo, hce_hi] with o ho_lo ho_hi
  rw [cfCondOutcomeReg_comp_subvector]; exact abs_le.mpr ⟨ho_lo, ho_hi⟩

/-- Square-integrability of the true AIPW score at any law `P ∈ cfOverlapModel ℒ C δ` (`0 ≤ δ`).
-/
theorem memLp_aipwScore_cfOverlapModel {ℒ : Type*} [MeasurableSpace ℒ] {C δ : ℝ} (hδ : 0 ≤ δ)
    {P : Measure (ℒ × Bool × ℝ)} (hP : P ∈ cfOverlapModel ℒ C δ) :
    MemLp (MeasureTheory.aipwScore (cfPropensity P) (cfOutcomeReg P)
      (counterfactualMeanParam P)) 2 P := by
  have : IsProbabilityMeasure P := hP.1
  have hC : 0 ≤ C := cfOverlapModel_nonneg_bound hP
  obtain ⟨_, hY_bd, δ', hδ_lt, hδ'_ae⟩ := hP
  have hY2 : MemLp (fun z : ℒ × Bool × ℝ ↦ z.2.2) 2 P :=
    MemLp.of_bound (measurable_snd.comp measurable_snd).aestronglyMeasurable C
      (hY_bd.mono fun _ ho ↦ by rwa [Real.norm_eq_abs])
  have hμ2 : MemLp (fun z : ℒ × Bool × ℝ ↦ cfOutcomeReg P z.1) 2 P :=
    MemLp.of_bound ((measurable_cfOutcomeReg P).comp measurable_fst).aestronglyMeasurable C
      ((abs_cfOutcomeReg_ae_le hδ ⟨inferInstance, hY_bd, δ', hδ_lt, hδ'_ae⟩).mono
        fun _ ho ↦ by rwa [Real.norm_eq_abs])
  simpa only [counterfactualMeanParam_def] using MeasureTheory.memLp_aipwScore_true
    (measurable_cfPropensity P) hY2 hμ2 (hδ.trans_lt hδ_lt) hδ'_ae

private noncomputable def hellingerSq {𝒳 : Type*} [MeasurableSpace 𝒳] (P Q : Measure 𝒳) : ℝ :=
  MeasureTheory.dqmRemainderSq P Q 0 (0 : Lp ℝ 2 P)

private lemma hellingerSq_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] (P Q : Measure 𝒳) :
    0 ≤ hellingerSq P Q :=
  MeasureTheory.dqmRemainderSq_nonneg P Q 0 0

private lemma hellingerSq_le_of_dqm {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P Q : Measure 𝒳) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (t : ℝ) (g : Lp ℝ 2 P) :
    hellingerSq P Q ≤
      2 * MeasureTheory.dqmRemainderSq P Q t g + (t ^ 2 / 2) * ∫ x, g x ^ 2 ∂P := by
  let μ := P + Q
  have hPμ : P ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hr_int := MeasureTheory.integrable_dqmIntegrand P Q t g
  have hgP_int : Integrable (fun x ↦ (P.rnDeriv μ x).toReal * g x ^ 2) μ :=
    (integrable_toReal_rnDeriv_mul_iff hPμ).mpr (Lp.memLp g).integrable_sq
  have hint := integral_mono (MeasureTheory.integrable_dqmIntegrand P Q 0 0)
    ((hr_int.const_mul 2).add (hgP_int.const_mul (t ^ 2 / 2))) fun x ↦ by
      set q := √((Q.rnDeriv μ x).toReal); set p := √((P.rnDeriv μ x).toReal)
      have hp2 : (P.rnDeriv μ x).toReal = p ^ 2 := (Real.sq_sqrt ENNReal.toReal_nonneg).symm
      dsimp only [Pi.add_apply]
      change (q - p - 0 / 2 * (0 : Lp ℝ 2 P) x * p) ^ 2 ≤
        2 * (q - p - t / 2 * g x * p) ^ 2 + t ^ 2 / 2 * ((P.rnDeriv μ x).toReal * g x ^ 2)
      rw [zero_div, zero_mul, zero_mul, sub_zero, hp2,
        show t ^ 2 / 2 * (p ^ 2 * g x ^ 2) = 2 * ((t / 2) * g x * p) ^ 2 by ring]
      nlinarith [sq_nonneg (q - p - 2 * ((t / 2) * g x * p))]
  have hint' : hellingerSq P Q ≤
      ∫ x, (2 * (√((Q.rnDeriv (P + Q) x).toReal) - √((P.rnDeriv (P + Q) x).toReal) -
        (t / 2) * g x * √((P.rnDeriv (P + Q) x).toReal)) ^ 2 +
        (t ^ 2 / 2) * ((P.rnDeriv μ x).toReal * g x ^ 2)) ∂μ := hint
  rwa [integral_add (hr_int.const_mul 2) (hgP_int.const_mul (t ^ 2 / 2)),
    integral_const_mul, integral_const_mul, integral_toReal_rnDeriv_mul hPμ] at hint'

private lemma sq_integral_mul_le {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    {f g : 𝒳 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have h_eq : ∫ x, f x * g x ∂μ = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [RCLike.inner_apply, RCLike.conj_to_real, h1, h2, mul_comm]
  have hns : ∀ {u : 𝒳 → ℝ} (hu : MemLp u 2 μ), ‖hu.toLp u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := fun hu ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hu.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, RCLike.conj_to_real, hx]; ring
  have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)) 2
  rwa [← h_eq, sq_abs, mul_pow, hns hf, hns hg] at hcs

private lemma sq_integral_mul_le_hellinger {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P Q : Measure 𝒳) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {h U : 𝒳 → ℝ} (hh_meas : Measurable h) (hU_meas : Measurable U)
    {M B : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ x, |h x| ≤ M) (hU_bd : ∀ x, |U x| ≤ B)
    (h_orth : ∫ x, h x * U x ∂P = 0) :
    (∫ x, h x * U x ∂Q) ^ 2 ≤
      B ^ 2 * hellingerSq P Q * (8 * ∫ x, h x ^ 2 ∂Q + 2 * M ^ 2 * hellingerSq P Q) := by
  let μ := P + Q
  have hPμ : P ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQμ : Q ≪ μ := by
    change Q ≪ P + Q; rw [add_comm P Q]; exact Measure.AbsolutelyContinuous.rfl.add_right P
  let q : 𝒳 → ℝ := fun x ↦ √((Q.rnDeriv μ x).toReal)
  let p : 𝒳 → ℝ := fun x ↦ √((P.rnDeriv μ x).toReal)
  have hq_meas :=
    Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv Q μ).ennreal_toReal
  have hp_meas :=
    Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv P μ).ennreal_toReal
  let u_fn : 𝒳 → ℝ := fun x ↦ q x - p x
  let v_fn : 𝒳 → ℝ := fun x ↦ (q x + p x) * h x * U x
  have hu_sq_int : Integrable (fun x ↦ u_fn x ^ 2) μ :=
    (MeasureTheory.integrable_dqmIntegrand P Q 0 0).congr (ae_of_all _ fun x ↦ by
      simp [u_fn, q, p, μ])
  have hu_lp : MemLp u_fn 2 μ :=
    (memLp_two_iff_integrable_sq (hq_meas.sub hp_meas).aestronglyMeasurable).mpr hu_sq_int
  have hh2_int_Q := integrable_of_bound_gmb (P := Q) (hh_meas.pow_const 2) fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg _),
      ← sq_abs (h x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hh_bd x) 2
  have hv_dom_int : Integrable (fun x ↦ B ^ 2 *
      (8 * ((Q.rnDeriv μ x).toReal * h x ^ 2) + 2 * M ^ 2 * u_fn x ^ 2)) μ :=
    (((integrable_toReal_rnDeriv_mul_iff hQμ).mpr hh2_int_Q).const_mul 8 |>.add
      (hu_sq_int.const_mul (2 * M ^ 2))).const_mul (B ^ 2)
  have hv_sq_le : ∀ x : 𝒳, v_fn x ^ 2 ≤
      B ^ 2 * (8 * ((Q.rnDeriv μ x).toReal * h x ^ 2) + 2 * M ^ 2 * u_fn x ^ 2) := fun x ↦ by
    have hq2 : (Q.rnDeriv μ x).toReal = q x ^ 2 := (Real.sq_sqrt ENNReal.toReal_nonneg).symm
    have hU2 : U x ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (U x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hU_bd x) 2
    have hh2 : h x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (h x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hh_bd x) 2
    have hqp : (q x + p x) ^ 2 ≤ 8 * q x ^ 2 + 2 * u_fn x ^ 2 := by
      dsimp [u_fn]; nlinarith [sq_nonneg (3 * q x - p x)]
    calc v_fn x ^ 2 = ((q x + p x) ^ 2 * h x ^ 2) * U x ^ 2 := by dsimp [v_fn]; ring
      _ ≤ ((q x + p x) ^ 2 * h x ^ 2) * B ^ 2 :=
          mul_le_mul_of_nonneg_left hU2 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ ≤ B ^ 2 * ((8 * q x ^ 2 + 2 * u_fn x ^ 2) * h x ^ 2) := by
          rw [mul_comm _ (B ^ 2)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqp (sq_nonneg _))
            (sq_nonneg B)
      _ ≤ B ^ 2 * (8 * ((Q.rnDeriv μ x).toReal * h x ^ 2) + 2 * M ^ 2 * u_fn x ^ 2) := by
          rw [hq2]; exact mul_le_mul_of_nonneg_left
            (by nlinarith [mul_le_mul_of_nonneg_right hh2 (sq_nonneg (u_fn x))]) (sq_nonneg B)
  have hv_sq_int : Integrable (fun x ↦ v_fn x ^ 2) μ :=
    hv_dom_int.mono' ((((hq_meas.add hp_meas).mul hh_meas).mul hU_meas).pow_const
      2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hv_sq_le x)
  have hv_lp : MemLp v_fn 2 μ :=
    (memLp_two_iff_integrable_sq
      (((hq_meas.add hp_meas).mul hh_meas).mul hU_meas).aestronglyMeasurable).mpr hv_sq_int
  have hhU_bd : ∀ x, |h x * U x| ≤ M * B := fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (hh_bd x) (hU_bd x) (abs_nonneg _) hM
  have h_eq : ∫ x, h x * U x ∂Q = ∫ x, u_fn x * v_fn x ∂μ := by
    have hQ_rn : Integrable (fun x ↦ (Q.rnDeriv μ x).toReal * (h x * U x)) μ :=
      (integrable_toReal_rnDeriv_mul_iff hQμ).mpr
        (integrable_of_bound_gmb (hh_meas.mul hU_meas) hhU_bd)
    have hP_rn : Integrable (fun x ↦ (P.rnDeriv μ x).toReal * (h x * U x)) μ :=
      (integrable_toReal_rnDeriv_mul_iff hPμ).mpr
        (integrable_of_bound_gmb (hh_meas.mul hU_meas) hhU_bd)
    rw [show ∫ x, h x * U x ∂Q = ∫ x, h x * U x ∂Q - ∫ x, h x * U x ∂P by rw [h_orth, sub_zero],
      ← integral_toReal_rnDeriv_mul hQμ, ← integral_toReal_rnDeriv_mul hPμ,
      ← integral_sub hQ_rn hP_rn]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    calc (Q.rnDeriv μ x).toReal * (h x * U x) - (P.rnDeriv μ x).toReal * (h x * U x)
        = (q x ^ 2 - p x ^ 2) * (h x * U x) := by
          rw [Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]; ring
      _ = u_fn x * v_fn x := by dsimp [u_fn, v_fn]; ring
  have h_u_eq : ∫ x, u_fn x ^ 2 ∂μ = hellingerSq P Q :=
    integral_congr_ae (ae_of_all _ fun x ↦ by simp [u_fn, q, p, μ])
  have h_v_le : ∫ x, v_fn x ^ 2 ∂μ ≤ B ^ 2 * (8 * ∫ x, h x ^ 2 ∂Q + 2 * M ^ 2 * hellingerSq P Q) :=
    (integral_mono hv_sq_int hv_dom_int hv_sq_le).trans_eq (by
      rw [integral_const_mul, integral_add
        (((integrable_toReal_rnDeriv_mul_iff hQμ).mpr hh2_int_Q).const_mul 8)
        (hu_sq_int.const_mul (2 * M ^ 2)), integral_const_mul, integral_const_mul,
        integral_toReal_rnDeriv_mul hQμ, h_u_eq])
  rw [h_eq]
  calc (∫ x, u_fn x * v_fn x ∂μ) ^ 2 ≤ (∫ x, u_fn x ^ 2 ∂μ) * (∫ x, v_fn x ^ 2 ∂μ) :=
        sq_integral_mul_le μ hu_lp hv_lp
    _ ≤ hellingerSq P Q * (B ^ 2 * (8 * ∫ x, h x ^ 2 ∂Q + 2 * M ^ 2 * hellingerSq P Q)) := by
        rw [h_u_eq]; exact mul_le_mul_of_nonneg_left h_v_le (hellingerSq_nonneg P Q)
    _ = B ^ 2 * hellingerSq P Q * (8 * ∫ x, h x ^ 2 ∂Q + 2 * M ^ 2 * hellingerSq P Q) := by ring

private lemma integral_covar_mul_trtInd_sub {ℒ : Type*} [MeasurableSpace ℒ]
    (R : Measure (ℒ × Bool × ℝ)) [IsProbabilityMeasure R] {h μ₀ : ℒ → ℝ}
    (hh_meas : Measurable h) (hμ₀_meas : Measurable μ₀) {Mh Mμ : ℝ}
    (hh_bd : ∀ l, |h l| ≤ Mh) (hμ₀_bd : ∀ l, |μ₀ l| ≤ Mμ) :
    ∫ o, h o.1 * (MeasureTheory.trtInd o - μ₀ o.1) ∂R =
      ∫ o, h o.1 * (cfPropensity R o.1 - μ₀ o.1) ∂R := by
  have hh_sm : StronglyMeasurable[MeasureTheory.covarSigma ℒ] (fun o : ℒ × Bool × ℝ ↦ h o.1) :=
    (hh_meas.comp (comap_measurable Prod.fst)).stronglyMeasurable
  have hμ₀_int := integrable_of_bound_gmb (P := R) (hμ₀_meas.comp measurable_fst)
    fun o ↦ hμ₀_bd o.1
  have hU_int := (integrable_trtInd_gmb R).sub hμ₀_int
  have hhU_int := hU_int.bdd_mul (hh_sm.mono (covarSigma_le_ambient_gmb ℒ)).aestronglyMeasurable
    (ae_of_all _ fun o ↦ by rw [Real.norm_eq_abs]; exact hh_bd o.1)
  have hce_U : R[fun o : ℒ × Bool × ℝ ↦ MeasureTheory.trtInd o - μ₀ o.1 |
      MeasureTheory.covarSigma ℒ] =ᵐ[R] fun o ↦ cfPropensity R o.1 - μ₀ o.1 := by
    have h1 : R[fun o' : ℒ × Bool × ℝ ↦ MeasureTheory.trtInd o' - μ₀ o'.1 |
        MeasureTheory.covarSigma ℒ] =ᵐ[R]
        R[MeasureTheory.trtInd | MeasureTheory.covarSigma ℒ] -
          R[fun o' ↦ μ₀ o'.1 | MeasureTheory.covarSigma ℒ] :=
      condExp_sub (integrable_trtInd_gmb R) hμ₀_int (MeasureTheory.covarSigma ℒ)
    have h2 : R[fun o' ↦ μ₀ o'.1 | MeasureTheory.covarSigma ℒ] = fun o' ↦ μ₀ o'.1 :=
      condExp_of_stronglyMeasurable (covarSigma_le_ambient_gmb ℒ)
        (hμ₀_meas.comp (comap_measurable Prod.fst)).stronglyMeasurable hμ₀_int
    filter_upwards [h1] with o ho
    rw [ho, Pi.sub_apply, h2, cfPropensity_comp_fst]
  have hce : R[fun o' : ℒ × Bool × ℝ ↦ h o'.1 * (MeasureTheory.trtInd o' - μ₀ o'.1) |
      MeasureTheory.covarSigma ℒ] =ᵐ[R]
      fun o' ↦ h o'.1 * R[fun o'' ↦ MeasureTheory.trtInd o'' - μ₀ o''.1 |
        MeasureTheory.covarSigma ℒ] o' :=
    condExp_mul_of_stronglyMeasurable_left hh_sm hhU_int hU_int
  rw [← integral_condExp (covarSigma_le_ambient_gmb ℒ)]
  refine integral_congr_ae ?_
  filter_upwards [hce, hce_U] with o h1 h2
  rw [h1, h2]

private lemma integral_covar_mul_trtInd_outcome_sub {ℒ : Type*} [MeasurableSpace ℒ] {C δ : ℝ}
    (hδ : 0 ≤ δ) {R : Measure (ℒ × Bool × ℝ)} (hR : R ∈ cfOverlapModel ℒ C δ)
    {h μ₀ : ℒ → ℝ} (hh_meas : Measurable h) (hμ₀_meas : Measurable μ₀)
    {Mh Mμ : ℝ} (hh_bd : ∀ l, |h l| ≤ Mh) (hμ₀_bd : ∀ l, |μ₀ l| ≤ Mμ) :
    ∫ o, h o.1 * (MeasureTheory.trtInd o * (clampR (-C) C o.2.2 - μ₀ o.1)) ∂R =
      ∫ o, h o.1 * cfPropensity R o.1 * (cfOutcomeReg R o.1 - μ₀ o.1) ∂R := by
  have : IsProbabilityMeasure R := hR.1
  obtain ⟨_, hY_bd, δ', hδ_lt, hδ'_ae⟩ := hR
  have hY_eq : (fun o : ℒ × Bool × ℝ ↦ clampR (-C) C o.2.2) =ᵐ[R] fun o ↦ o.2.2 :=
    hY_bd.mono fun o ho ↦ clampR_eq_self (abs_le.mp ho).1 (abs_le.mp ho).2
  have hprod_int : Integrable (fun o : ℒ × Bool × ℝ ↦ MeasureTheory.trtInd o * o.2.2) R :=
    (integrable_outcome_of_cfOverlapModel ⟨inferInstance, hY_bd, δ', hδ_lt, hδ'_ae⟩).bdd_mul
      (measurable_trtInd_gmb ℒ).aestronglyMeasurable (ae_of_all _ norm_trtInd_le_one_gmb)
  have hh_sm : StronglyMeasurable[MeasureTheory.covarSigma ℒ] (fun o : ℒ × Bool × ℝ ↦ h o.1) :=
    (hh_meas.comp (comap_measurable Prod.fst)).stronglyMeasurable
  have hhμ_sm : StronglyMeasurable[MeasureTheory.covarSigma ℒ]
      (fun o : ℒ × Bool × ℝ ↦ h o.1 * μ₀ o.1) :=
    ((hh_meas.mul hμ₀_meas).comp (comap_measurable Prod.fst)).stronglyMeasurable
  have ht1_int := hprod_int.bdd_mul (hh_sm.mono (covarSigma_le_ambient_gmb ℒ)).aestronglyMeasurable
    (ae_of_all _ fun o ↦ by rw [Real.norm_eq_abs]; exact hh_bd o.1)
  have ht2_int := (integrable_trtInd_gmb R).bdd_mul
    (hhμ_sm.mono (covarSigma_le_ambient_gmb ℒ)).aestronglyMeasurable
    (ae_of_all _ fun o ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hh_bd o.1) (hμ₀_bd o.1) (abs_nonneg _) ((abs_nonneg _).trans (hh_bd o.1)))
  have hce1 : R[fun o ↦ h o.1 * (MeasureTheory.trtInd o * o.2.2) | MeasureTheory.covarSigma ℒ] =ᵐ[R]
      fun o ↦ h o.1 * R[fun o' ↦ MeasureTheory.trtInd o' * o'.2.2 | MeasureTheory.covarSigma ℒ] o :=
    condExp_mul_of_stronglyMeasurable_left hh_sm ht1_int hprod_int
  have hce2 : R[fun o ↦ h o.1 * μ₀ o.1 * MeasureTheory.trtInd o | MeasureTheory.covarSigma ℒ] =ᵐ[R]
      fun o ↦ (h o.1 * μ₀ o.1) * R[MeasureTheory.trtInd | MeasureTheory.covarSigma ℒ] o :=
    condExp_mul_of_stronglyMeasurable_left hhμ_sm ht2_int (integrable_trtInd_gmb R)
  have h_split : (fun o : ℒ × Bool × ℝ ↦
      h o.1 * (MeasureTheory.trtInd o * (clampR (-C) C o.2.2 - μ₀ o.1))) =ᵐ[R]
      fun o ↦ h o.1 * (MeasureTheory.trtInd o * o.2.2) -
        h o.1 * μ₀ o.1 * MeasureTheory.trtInd o :=
    hY_eq.mono fun o ho ↦ by dsimp only at ho ⊢; rw [ho]; ring
  rw [integral_congr_ae h_split, integral_sub ht1_int ht2_int,
    ← integral_condExp (covarSigma_le_ambient_gmb ℒ) (f := fun o ↦ h o.1 * _),
    ← integral_condExp (covarSigma_le_ambient_gmb ℒ) (f := fun o ↦ _ * MeasureTheory.trtInd o),
    integral_congr_ae hce1, integral_congr_ae hce2,
    ← integral_sub (integrable_condExp.congr hce1) (integrable_condExp.congr hce2)]
  refine integral_congr_ae (hδ'_ae.mono fun o ho_π ↦ ?_)
  have hmul := cfPropensity_mul_cfOutcomeReg_comp_fst (hδ.trans_lt hδ_lt |>.trans_le ho_π).ne'
  dsimp only
  rw [← hmul, ← cfPropensity_comp_fst]; ring

private lemma propensity_l2_sq_le_hellinger {ℒ : Type*} [MeasurableSpace ℒ] {C δ : ℝ} (hδ : 0 ≤ δ)
    {P Q : Measure (ℒ × Bool × ℝ)} (hP : P ∈ cfOverlapModel ℒ C δ)
    (hQ : Q ∈ cfOverlapModel ℒ C δ) {δ' : ℝ} (hδ' : δ < δ')
    (hδ'_ae : ∀ᵐ o ∂P, δ' ≤ cfPropensity P o.1) :
    ∫ o, (clampR 0 1 (cfPropensity Q o.1) - clampR δ' 1 (cfPropensity P o.1)) ^ 2 ∂Q ≤
      9 * hellingerSq P Q := by
  have : IsProbabilityMeasure P := hP.1; have : IsProbabilityMeasure Q := hQ.1
  have hδ'_pos : 0 < δ' := hδ.trans_lt hδ'
  have hδ'_le1 : δ' ≤ 1 := by
    have ⟨_, ho1, ho2⟩ := (hδ'_ae.and (cfPropensity_ae_bounds P)).exists; exact ho1.trans ho2.2
  let πP_cl : ℒ → ℝ := fun l ↦ clampR δ' 1 (cfPropensity P l)
  let πQ_cl : ℒ → ℝ := fun l ↦ clampR 0 1 (cfPropensity Q l)
  have hπP_meas : Measurable πP_cl := measurable_clampR δ' 1 (measurable_cfPropensity P)
  have hπQ_meas : Measurable πQ_cl := measurable_clampR 0 1 (measurable_cfPropensity Q)
  have hπP_bd : ∀ l, |πP_cl l| ≤ 1 := fun l ↦ abs_le.mpr
    ⟨by linarith [(clampR_bounds hδ'_le1 (x := cfPropensity P l)).1],
     (clampR_bounds hδ'_le1).2⟩
  have hh_bd : ∀ o : ℒ × Bool × ℝ, |πQ_cl o.1 - πP_cl o.1| ≤ 1 := fun o ↦ abs_le.mpr
    ⟨by linarith [(clampR_bounds zero_le_one (x := cfPropensity Q o.1)).1,
                  (clampR_bounds hδ'_le1 (x := cfPropensity P o.1)).2],
     by linarith [(clampR_bounds zero_le_one (x := cfPropensity Q o.1)).2,
                  (clampR_bounds hδ'_le1 (x := cfPropensity P o.1)).1]⟩
  have hU_bd : ∀ o : ℒ × Bool × ℝ, |MeasureTheory.trtInd o - πP_cl o.1| ≤ 1 := fun o ↦ abs_le.mpr
    ⟨by linarith [MeasureTheory.trtInd_nonneg o, (clampR_bounds hδ'_le1 (x :=
      cfPropensity P o.1)).2],
     by linarith [MeasureTheory.trtInd_le_one o, (clampR_bounds hδ'_le1 (x :=
       cfPropensity P o.1)).1]⟩
  have h_orth : ∫ o, (πQ_cl o.1 - πP_cl o.1) * (MeasureTheory.trtInd o - πP_cl o.1) ∂P = 0 := by
    have hsub := integral_covar_mul_trtInd_sub P (hπQ_meas.sub hπP_meas) hπP_meas
      (fun l ↦ hh_bd (l, true, 0)) hπP_bd
    simp only [Pi.sub_apply] at hsub
    rw [hsub]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hδ'_ae, cfPropensity_ae_bounds P] with o ho1 ho2
    simp only [Pi.zero_apply]
    rw [show cfPropensity P o.1 =
      πP_cl o.1 from (clampR_eq_self ho1 ho2.2).symm, sub_self, mul_zero]
  have h_lhs_eq : ∫ o, (πQ_cl o.1 - πP_cl o.1) * (MeasureTheory.trtInd o - πP_cl o.1) ∂Q =
      ∫ o, (πQ_cl o.1 - πP_cl o.1) ^ 2 ∂Q := by
    have hsub := integral_covar_mul_trtInd_sub Q (hπQ_meas.sub hπP_meas) hπP_meas
      (fun l ↦ hh_bd (l, true, 0)) hπP_bd
    simp only [Pi.sub_apply] at hsub
    rw [hsub]
    refine integral_congr_ae (cfPropensity_ae_bounds Q |>.mono fun o ho ↦ ?_)
    dsimp only
    rw [show cfPropensity Q o.1 = πQ_cl o.1 from (clampR_eq_self ho.1 ho.2).symm]; ring
  have hsq := sq_integral_mul_le_hellinger P Q ((hπQ_meas.sub hπP_meas).comp measurable_fst)
    ((measurable_trtInd_gmb ℒ).sub (hπP_meas.comp measurable_fst)) zero_le_one hh_bd hU_bd h_orth
  simp only [Function.comp_apply, Pi.sub_apply] at hsq
  rw [h_lhs_eq, one_pow, one_mul, mul_one] at hsq
  set I := ∫ o, (πQ_cl o.1 - πP_cl o.1) ^ 2 ∂Q
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  by_contra hgt; push Not at hgt; nlinarith [hellingerSq_nonneg P Q]

private lemma outcomeReg_l2_sq_le_hellinger {ℒ : Type*} [MeasurableSpace ℒ] {C δ : ℝ} (hδ : 0 ≤ δ)
    {P Q : Measure (ℒ × Bool × ℝ)} (hP : P ∈ cfOverlapModel ℒ C δ)
    (hQ : Q ∈ cfOverlapModel ℒ C δ) {δ' : ℝ} (hδ' : δ < δ')
    (hδ'_ae : ∀ᵐ o ∂P, δ' ≤ cfPropensity P o.1) :
    ∫ o, (clampR (-C) C (cfOutcomeReg Q o.1) - clampR (-C) C (cfOutcomeReg P o.1)) ^ 2 ∂Q ≤
      400 * (C / δ') ^ 2 * hellingerSq P Q := by
  have : IsProbabilityMeasure P := hP.1; have : IsProbabilityMeasure Q := hQ.1
  have hC : 0 ≤ C := cfOverlapModel_nonneg_bound hP
  have hδ'_pos : 0 < δ' := hδ.trans_lt hδ'
  have hδ'_le1 : δ' ≤ 1 := by
    have ⟨_, ho1, ho2⟩ := (hδ'_ae.and (cfPropensity_ae_bounds P)).exists; exact ho1.trans ho2.2
  let μP_cl : ℒ → ℝ := fun l ↦ clampR (-C) C (cfOutcomeReg P l)
  let μQ_cl : ℒ → ℝ := fun l ↦ clampR (-C) C (cfOutcomeReg Q l)
  let h : ℒ × Bool × ℝ → ℝ := fun o ↦ μQ_cl o.1 - μP_cl o.1
  let U : ℒ × Bool × ℝ → ℝ := fun o ↦ MeasureTheory.trtInd o * (clampR (-C) C o.2.2 - μP_cl o.1)
  have hμP_meas := measurable_clampR (-C) C (measurable_cfOutcomeReg P)
  have hμQ_meas := measurable_clampR (-C) C (measurable_cfOutcomeReg Q)
  have hh_bd : ∀ o, |h o| ≤ 2 * C := fun o ↦ by
    calc |μQ_cl o.1 - μP_cl o.1| ≤ |μQ_cl o.1| + |μP_cl o.1| := abs_sub _ _
      _ ≤ 2 * C := by linarith [clampR_abs_le hC (x := cfOutcomeReg Q o.1),
                                clampR_abs_le hC (x := cfOutcomeReg P o.1)]
  have hU_bd : ∀ o, |U o| ≤ 2 * C := fun o ↦ by
    rw [abs_mul, abs_of_nonneg (MeasureTheory.trtInd_nonneg o)]
    calc MeasureTheory.trtInd o * |clampR (-C) C o.2.2 - μP_cl o.1|
        ≤ 1 * (|clampR (-C) C o.2.2| + |μP_cl o.1|) :=
          mul_le_mul (MeasureTheory.trtInd_le_one o) (abs_sub _ _) (abs_nonneg _) zero_le_one
      _ ≤ 2 * C := by linarith [clampR_abs_le hC (x := o.2.2),
                                clampR_abs_le hC (x := cfOutcomeReg P o.1)]
  have h_orth : ∫ o, h o * U o ∂P = 0 := by
    have hsub := integral_covar_mul_trtInd_outcome_sub hδ hP (hμQ_meas.sub hμP_meas) hμP_meas
      (fun l ↦ hh_bd (l, true, 0)) (fun l ↦ clampR_abs_le hC)
    simp only [Pi.sub_apply] at hsub
    change ∫ o, h o * U o ∂P = _ at hsub
    rw [hsub]
    refine integral_eq_zero_of_ae (abs_cfOutcomeReg_ae_le hδ hP |>.mono fun o ho ↦ ?_)
    have heq : clampR (-C) C (cfOutcomeReg P o.1) = cfOutcomeReg P o.1 :=
      clampR_eq_self (abs_le.mp ho).1 (abs_le.mp ho).2
    simp only [Pi.zero_apply]
    rw [heq, sub_self, mul_zero]
  have hQ_eq : ∫ o, h o * U o ∂Q = ∫ o, h o ^ 2 * cfPropensity Q o.1 ∂Q := by
    have hsub := integral_covar_mul_trtInd_outcome_sub hδ hQ (hμQ_meas.sub hμP_meas) hμP_meas
      (fun l ↦ hh_bd (l, true, 0)) (fun l ↦ clampR_abs_le hC)
    simp only [Pi.sub_apply] at hsub
    change ∫ o, h o * U o ∂Q = _ at hsub
    rw [hsub]
    refine integral_congr_ae (abs_cfOutcomeReg_ae_le hδ hQ |>.mono fun o ho ↦ ?_)
    have heq : clampR (-C) C (cfOutcomeReg Q o.1) = cfOutcomeReg Q o.1 :=
      clampR_eq_self (abs_le.mp ho).1 (abs_le.mp ho).2
    dsimp only [h, μQ_cl, μP_cl]
    rw [heq]; ring
  let G : Set (ℒ × Bool × ℝ) := {o | δ' / 2 ≤ cfPropensity Q o.1}
  have hG : MeasurableSet G :=
    measurableSet_le measurable_const ((measurable_cfPropensity Q).comp measurable_fst)
  have hQ_Gc : Q.real Gᶜ ≤ (4 / δ' ^ 2) * (9 * hellingerSq P Q) := by
    have h_ind_le : Gᶜ.indicator (fun _ ↦ (δ' / 2) ^ 2) ≤ᵐ[Q]
        fun o ↦ (clampR 0 1 (cfPropensity Q o.1) - clampR δ' 1 (cfPropensity P o.1)) ^ 2 := by
      filter_upwards [cfPropensity_ae_bounds Q] with o ho
      by_cases hoG : o ∈ Gᶜ
      · have hdiff : δ' / 2 ≤ clampR δ' 1 (cfPropensity P o.1) -
            clampR 0 1 (cfPropensity Q o.1) := by
          have := not_le.mp (show ¬(δ' / 2 ≤ cfPropensity Q o.1) from hoG)
          rw [clampR_eq_self ho.1 ho.2]
          linarith [(clampR_bounds hδ'_le1 (x := cfPropensity P o.1)).1]
        rw [Set.indicator_of_mem hoG]
        calc (δ' / 2) ^ 2 ≤ (clampR δ' 1 (cfPropensity P o.1) -
              clampR 0 1 (cfPropensity Q o.1)) ^ 2 := pow_le_pow_left₀ (by positivity) hdiff 2
          _ = _ := by ring
      · rw [Set.indicator_of_notMem hoG]; positivity
    have hint := integral_mono_ae ((integrable_const _).indicator hG.compl)
      (integrable_of_bound_gmb (P := Q) (((measurable_clampR 0 1 (measurable_cfPropensity Q)).comp
        measurable_fst |>.sub ((measurable_clampR δ' 1 (measurable_cfPropensity P)).comp
        measurable_fst)).pow_const 2) fun o ↦ by
          dsimp only [Pi.pow_apply, Pi.sub_apply, Function.comp_apply]
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h1 : |clampR 0 1 (cfPropensity Q o.1) - clampR δ' 1 (cfPropensity P o.1)| ≤ 1 :=
            abs_le.mpr ⟨by linarith [(clampR_bounds zero_le_one (x := cfPropensity Q o.1)).1,
                                     (clampR_bounds hδ'_le1 (x := cfPropensity P o.1)).2],
                        by linarith [(clampR_bounds zero_le_one (x := cfPropensity Q o.1)).2,
                                     (clampR_bounds hδ'_le1 (x := cfPropensity P o.1)).1]⟩
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2) h_ind_le
    rw [integral_indicator hG.compl, setIntegral_const, smul_eq_mul] at hint
    have h1 := hint.trans (propensity_l2_sq_le_hellinger hδ hP hQ hδ' hδ'_ae)
    calc Q.real Gᶜ = (4 / δ' ^ 2) * ((δ' / 2) ^ 2 * Q.real Gᶜ) := by
          field_simp [hδ'_pos.ne']; norm_num
      _ ≤ (4 / δ' ^ 2) * (9 * hellingerSq P Q) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hh2_int : Integrable (fun o ↦ h o ^ 2) Q :=
    integrable_of_bound_gmb (P := Q) ((hμQ_meas.sub hμP_meas).comp measurable_fst |>.pow_const 2)
    fun o ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (h o)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hh_bd o) 2
  let J := ∫ o in G, h o ^ 2 ∂Q; let K := 144 * (C / δ') ^ 2 * hellingerSq P Q
  have hJ_nn : 0 ≤ J := setIntegral_nonneg hG fun _ _ ↦ sq_nonneg _
  have hGc_int : ∫ o in Gᶜ, h o ^ 2 ∂Q ≤ K := by
    have h1 := setIntegral_mono_on hh2_int.integrableOn integrableOn_const hG.compl
      fun o _ ↦ show h o ^ 2 ≤ (2 * C) ^ 2 by
        rw [← sq_abs (h o)]; exact pow_le_pow_left₀ (abs_nonneg _) (hh_bd o) 2
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    calc ∫ o in Gᶜ, h o ^ 2 ∂Q ≤ (2 * C) ^ 2 * Q.real Gᶜ := h1
      _ ≤ (2 * C) ^ 2 * ((4 / δ' ^ 2) * (9 * hellingerSq P Q)) :=
        mul_le_mul_of_nonneg_left hQ_Gc (by positivity)
      _ = K := by dsimp [K]; field_simp [hδ'_pos.ne']; ring
  have hI_le : ∫ o, h o ^ 2 ∂Q ≤ J + K := by linarith [integral_add_compl hG hh2_int]
  have h_prod_int : Integrable (fun o ↦ h o ^ 2 * cfPropensity Q o.1) Q :=
    (hh2_int.bdd_mul ((measurable_cfPropensity Q).comp measurable_fst).aestronglyMeasurable
      (cfPropensity_ae_bounds Q |>.mono fun o ho ↦ by
        dsimp only [Function.comp_apply]
        rw [Real.norm_of_nonneg ho.1]; exact ho.2)).congr
      (ae_of_all _ fun o ↦ mul_comm _ _)
  have hJ_le : (δ' / 2) * J ≤ ∫ o, h o * U o ∂Q := by
    rw [hQ_eq, ← integral_add_compl hG h_prod_int]
    have h1 : (δ' / 2) * J ≤ ∫ o in G, h o ^ 2 * cfPropensity Q o.1 ∂Q := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hh2_int.integrableOn.const_mul _) h_prod_int.integrableOn hG
        fun o hoG ↦ by change δ' / 2 ≤ cfPropensity Q o.1 at hoG; nlinarith [sq_nonneg (h o)]
    have h2 : 0 ≤ ∫ o in Gᶜ, h o ^ 2 * cfPropensity Q o.1 ∂Q :=
      setIntegral_nonneg_ae hG.compl (cfPropensity_ae_bounds Q |>.mono fun o ho _ ↦
        mul_nonneg (sq_nonneg _) ho.1)
    linarith
  have hsq : (∫ o, h o * U o ∂Q) ^ 2 ≤
      (2 * C) ^ 2 * hellingerSq P Q * (8 * ∫ o, h o ^ 2 ∂Q + 2 * (2 * C) ^ 2 * hellingerSq P Q) :=
    sq_integral_mul_le_hellinger P Q ((hμQ_meas.sub hμP_meas).comp measurable_fst)
      ((measurable_trtInd_gmb ℒ).mul ((measurable_clampR (-C) C
        (measurable_snd.comp measurable_snd)).sub (hμP_meas.comp measurable_fst)))
      (by positivity) hh_bd hU_bd h_orth
  let A := (C / δ') ^ 2 * hellingerSq P Q
  have hA_nn : 0 ≤ A := mul_nonneg (by positivity) (hellingerSq_nonneg P Q)
  have hC_le_A : C ^ 2 * hellingerSq P Q ≤ A := mul_le_mul_of_nonneg_right
    ((div_pow C δ' 2).symm ▸ (le_div_iff₀ (pow_pos hδ'_pos 2)).mpr (by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ'_pos.le hδ'_le1 2) (sq_nonneg C)
      linarith)) (hellingerSq_nonneg P Q)
  have hJ_sq_A : J ^ 2 ≤ 128 * A * J + 18560 * A ^ 2 := by
    have hJ_sq : ((δ' / 2) * J) ^ 2 ≤
        (2 * C) ^ 2 * hellingerSq P Q * (8 * (J + K) + 2 * (2 * C) ^ 2 * hellingerSq P Q) :=
      (pow_le_pow_left₀ (by positivity) hJ_le 2).trans (hsq.trans (mul_le_mul_of_nonneg_left
        (by linarith) (mul_nonneg (by positivity) (hellingerSq_nonneg P Q))))
    have hmul := mul_le_mul_of_nonneg_left hJ_sq (by positivity : 0 ≤ 4 / δ' ^ 2)
    rw [show (4 / δ' ^ 2) * ((δ' / 2) * J) ^ 2 = J ^ 2 by field_simp [hδ'_pos.ne']; ring,
      ← mul_assoc, show (4 / δ' ^ 2) * ((2 * C) ^ 2 * hellingerSq P Q) = 16 * A by
        dsimp [A]; field_simp [hδ'_pos.ne']; ring,
      show K = 144 * A by dsimp [K, A]; ring] at hmul
    have h8 : 2 * (2 * C) ^ 2 * hellingerSq P Q ≤ 8 * A := by
      have : (2 * C) ^ 2 * hellingerSq P Q = 4 * (C ^ 2 * hellingerSq P Q) := by ring
      linarith [hC_le_A]
    nlinarith
  have hJ_le_A : J ≤ 256 * A := by
    by_contra hgt; push Not at hgt
    have h1 : 256 * A * J < J ^ 2 := by nlinarith
    have h2 : 18560 * A ^ 2 < 128 * A * J := by nlinarith
    linarith
  calc ∫ o, h o ^ 2 ∂Q ≤ J + K := hI_le
    _ ≤ 256 * A + 144 * A := by linarith [hJ_le_A, show K = 144 * A by dsimp [K, A]; ring]
    _ = 400 * (C / δ') ^ 2 * hellingerSq P Q := by dsimp [A]; ring

/-- General DQM pathwise derivative of `counterfactualMeanParam` on `cfOverlapModel ℒ C δ`
(`0 ≤ δ`) with influence function `MeasureTheory.aipwScore`. -/
theorem tendsto_counterfactualMeanParam_of_hasDQMScoreAt {ℒ : Type*} [MeasurableSpace ℒ]
    {C δ : ℝ} (hδ : 0 ≤ δ) {P : Measure (ℒ × Bool × ℝ)} (hP : P ∈ cfOverlapModel ℒ C δ)
    [IsProbabilityMeasure P] {P_path : ℝ → Measure (ℒ × Bool × ℝ)} {g : Lp ℝ 2 P}
    (h_mem : ∀ᶠ t in 𝓝 0, P_path t ∈ cfOverlapModel ℒ C δ) (hg : HasDQMScoreAt P_path P g)
    (hφ_memLp : MemLp (MeasureTheory.aipwScore (cfPropensity P) (cfOutcomeReg P)
      (counterfactualMeanParam P)) 2 P := memLp_aipwScore_cfOverlapModel hδ hP) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (counterfactualMeanParam (P_path t) - counterfactualMeanParam P))
      (𝓝[≠] 0)
      (𝓝 ⟪hφ_memLp.toLp (MeasureTheory.aipwScore (cfPropensity P) (cfOutcomeReg P)
        (counterfactualMeanParam P)), g⟫_ℝ) := by
  have hC : 0 ≤ C := cfOverlapModel_nonneg_bound hP
  obtain ⟨_, hY_bd, δ', hδ_lt, hδ'_ae⟩ := hP
  have hδ'_pos : 0 < δ' := hδ.trans_lt hδ_lt
  have hδ'_le1 : δ' ≤ 1 := by
    have ⟨_, ho1, ho2⟩ := (hδ'_ae.and (cfPropensity_ae_bounds P)).exists; exact ho1.trans ho2.2
  let π_cl : ℒ → ℝ := fun l ↦ clampR δ' 1 (cfPropensity P l)
  let μ_cl : ℒ → ℝ := fun l ↦ clampR (-C) C (cfOutcomeReg P l)
  let Y_cl : ℒ × Bool × ℝ → ℝ := fun o ↦ clampR (-C) C o.2.2
  have hπ_meas : Measurable π_cl := measurable_clampR δ' 1 (measurable_cfPropensity P)
  have hμ_meas : Measurable μ_cl := measurable_clampR (-C) C (measurable_cfOutcomeReg P)
  have hY_meas : Measurable Y_cl := measurable_clampR (-C) C (measurable_snd.comp measurable_snd)
  let φ_cl : ℒ × Bool × ℝ → ℝ := fun o ↦
    MeasureTheory.trtInd o / π_cl o.1 * (Y_cl o - μ_cl o.1) + μ_cl o.1 - counterfactualMeanParam P
  have hφ_meas : Measurable φ_cl :=
    (((measurable_trtInd_gmb ℒ).div (hπ_meas.comp measurable_fst)).mul
      (hY_meas.sub (hμ_meas.comp measurable_fst))).add
      (hμ_meas.comp measurable_fst) |>.sub measurable_const
  have hφ_bdd : ∀ o, |φ_cl o| ≤ δ'⁻¹ * (2 * C) + C + |counterfactualMeanParam P| := fun o ↦ by
    have hπ_lo : δ' ≤ π_cl o.1 := (clampR_bounds hδ'_le1).1
    have h1 : |MeasureTheory.trtInd o / π_cl o.1| ≤ δ'⁻¹ := by
      rw [abs_div, abs_of_nonneg (MeasureTheory.trtInd_nonneg o),
        abs_of_pos (hδ'_pos.trans_le hπ_lo), ← one_div]
      exact div_le_div₀ zero_le_one (MeasureTheory.trtInd_le_one o) hδ'_pos hπ_lo
    have h2 : |Y_cl o - μ_cl o.1| ≤ 2 * C := by
      calc |Y_cl o - μ_cl o.1| ≤ |Y_cl o| + |μ_cl o.1| := abs_sub _ _
        _ ≤ 2 * C := by linarith [clampR_abs_le hC (x := o.2.2), clampR_abs_le hC (x :=
          cfOutcomeReg P o.1)]
    dsimp [φ_cl]
    linarith [abs_sub (MeasureTheory.trtInd o / π_cl o.1 * (Y_cl o - μ_cl o.1) + μ_cl o.1)
      (counterfactualMeanParam P),
      abs_add_le (MeasureTheory.trtInd o / π_cl o.1 * (Y_cl o - μ_cl o.1)) (μ_cl o.1),
      show |MeasureTheory.trtInd o / π_cl o.1 * (Y_cl o - μ_cl o.1)| ≤ δ'⁻¹ * (2 * C) from by
        rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity),
      clampR_abs_le hC (x := cfOutcomeReg P o.1)]
  have hφ_ae : φ_cl =ᵐ[P]
      MeasureTheory.aipwScore (cfPropensity P) (cfOutcomeReg P) (counterfactualMeanParam P) := by
    filter_upwards [hδ'_ae, cfPropensity_ae_bounds P,
      abs_cfOutcomeReg_ae_le hδ ⟨inferInstance, hY_bd, δ', hδ_lt, hδ'_ae⟩, hY_bd] with
      o hπ1 hπ2 hμ hY
    simp only [φ_cl, MeasureTheory.aipwScore_apply, π_cl, μ_cl, Y_cl,
      clampR_eq_self hπ1 hπ2.2, clampR_eq_self (abs_le.mp hμ).1 (abs_le.mp hμ).2,
      clampR_eq_self (abs_le.mp hY).1 (abs_le.mp hY).2]
  have hφ_int0 : ∫ o, φ_cl o ∂P = 0 := by
    rw [integral_congr_ae hφ_ae, counterfactualMeanParam_def]
    exact MeasureTheory.integral_aipwScore_true_eq_zero
      (integrable_outcome_of_cfOverlapModel ⟨inferInstance, hY_bd, δ', hδ_lt, hδ'_ae⟩)
      (measurable_cfPropensity P) (measurable_cfOutcomeReg P)
      ((integrable_const C).mono' ((measurable_cfOutcomeReg P).comp
        measurable_fst).aestronglyMeasurable
        ((abs_cfOutcomeReg_ae_le hδ ⟨inferInstance, hY_bd, δ', hδ_lt, hδ'_ae⟩).mono
          fun _ ho ↦ by rwa [Real.norm_eq_abs]))
      (ae_of_all _ fun o ↦ (cfPropensity_comp_fst P o).symm)
      (hδ'_ae.mono fun o ho ↦ (cfPropensity_mul_cfOutcomeReg_comp_fst
        (hδ'_pos.trans_le ho).ne').symm)
      hδ'_pos hδ'_ae
  have h_inner_eq : ∫ o, φ_cl o * g o ∂P =
      ⟪hφ_memLp.toLp (MeasureTheory.aipwScore (cfPropensity P) (cfOutcomeReg P)
        (counterfactualMeanParam P)), g⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hφ_ae, hφ_memLp.coeFn_toLp] with o ho1 ho2
    rw [RCLike.inner_apply, RCLike.conj_to_real, ho2, ho1, mul_comm]
  have h_main := tendsto_integral_sub_div_of_hasDQMScoreAt hφ_meas ⟨_, hφ_bdd⟩ hg
  rw [h_inner_eq] at h_main
  let R : ℝ → ℝ := fun t ↦ ∫ o,
    ((π_cl o.1 - cfPropensity (P_path t) o.1) / π_cl o.1) *
      (μ_cl o.1 - cfOutcomeReg (P_path t) o.1) ∂(P_path t)
  have hR_le : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |R t| ≤ (60 * C / δ' ^ 2) * hellingerSq P (P_path t) := by
    filter_upwards [nhdsWithin_le_nhds h_mem] with t ht_mem
    have : IsProbabilityMeasure (P_path t) := ht_mem.1
    let Q := P_path t
    let πQ_cl : ℒ → ℝ := fun l ↦ clampR 0 1 (cfPropensity Q l)
    let μQ_cl : ℒ → ℝ := fun l ↦ clampR (-C) C (cfOutcomeReg Q l)
    let u_fn : ℒ × Bool × ℝ → ℝ := fun o ↦ (π_cl o.1 - πQ_cl o.1) / π_cl o.1
    let v_fn : ℒ × Bool × ℝ → ℝ := fun o ↦ μ_cl o.1 - μQ_cl o.1
    have hu_bd : ∀ o, |u_fn o| ≤ δ'⁻¹ := fun o ↦ by
      have hπ_lo : δ' ≤ π_cl o.1 := (clampR_bounds hδ'_le1).1
      rw [show u_fn o = (π_cl o.1 - πQ_cl o.1) / π_cl o.1 from rfl, abs_div,
        abs_of_pos (hδ'_pos.trans_le hπ_lo)]
      exact (div_le_iff₀ (hδ'_pos.trans_le hπ_lo)).mpr (by
        calc |π_cl o.1 - πQ_cl o.1| ≤ 1 := abs_le.mpr ⟨by linarith
                [(clampR_bounds zero_le_one (x := cfPropensity Q o.1)).2, hπ_lo],
              by linarith [(clampR_bounds zero_le_one (x := cfPropensity Q o.1)).1,
                (clampR_bounds hδ'_le1 (x := cfPropensity P o.1)).2]⟩
          _ = δ'⁻¹ * δ' := (inv_mul_cancel₀ hδ'_pos.ne').symm
          _ ≤ δ'⁻¹ * π_cl o.1 := mul_le_mul_of_nonneg_left hπ_lo (by positivity))
    have hv_bd : ∀ o, |v_fn o| ≤ 2 * C := fun o ↦ by
      calc |μ_cl o.1 - μQ_cl o.1| ≤ |μ_cl o.1| + |μQ_cl o.1| := abs_sub _ _
        _ ≤ 2 * C := by linarith [clampR_abs_le hC (x := cfOutcomeReg P o.1),
                                  clampR_abs_le hC (x := cfOutcomeReg Q o.1)]
    have hu_lp : MemLp u_fn 2 Q := memLp_of_bound_gmb (P := Q) (((hπ_meas.comp measurable_fst).sub
      ((measurable_clampR 0 1 (measurable_cfPropensity Q)).comp measurable_fst)).div
      (hπ_meas.comp measurable_fst)) hu_bd
    have hv_lp : MemLp v_fn 2 Q := memLp_of_bound_gmb (P := Q) ((hμ_meas.comp measurable_fst).sub
      ((measurable_clampR (-C) C (measurable_cfOutcomeReg Q)).comp measurable_fst)) hv_bd
    have hR_eq : R t = ∫ o, u_fn o * v_fn o ∂Q := integral_congr_ae (by
      filter_upwards [cfPropensity_ae_bounds Q, abs_cfOutcomeReg_ae_le hδ ht_mem] with o h1 h2
      dsimp only [u_fn, v_fn, πQ_cl, μQ_cl, Q]
      rw [clampR_eq_self h1.1 h1.2, clampR_eq_self (abs_le.mp h2).1 (abs_le.mp h2).2])
    have hu_int_le : ∫ o, u_fn o ^ 2 ∂Q ≤ δ'⁻¹ ^ 2 * (9 * hellingerSq P Q) := by
      have h_sub_int : Integrable (fun o ↦ (πQ_cl o.1 - π_cl o.1) ^ 2) Q :=
        integrable_of_bound_gmb (P := Q) ((((measurable_clampR 0 1 (measurable_cfPropensity Q)).comp
        measurable_fst).sub (hπ_meas.comp measurable_fst)).pow_const 2) fun o ↦ by
          have h1 : |πQ_cl o.1 - π_cl o.1| ≤ 1 := abs_le.mpr
            ⟨by linarith [(clampR_bounds zero_le_one (x := cfPropensity Q o.1)).1,
                          (clampR_bounds hδ'_le1 (x := cfPropensity P o.1)).2],
             by linarith [(clampR_bounds zero_le_one (x := cfPropensity Q o.1)).2,
                          (clampR_bounds hδ'_le1 (x := cfPropensity P o.1)).1]⟩
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      refine (integral_mono hu_lp.integrable_sq (h_sub_int.const_mul _) fun o ↦ ?_).trans
        (by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            (propensity_l2_sq_le_hellinger hδ ⟨inferInstance, hY_bd, δ', hδ_lt, hδ'_ae⟩ ht_mem
              hδ_lt hδ'_ae) (sq_nonneg _))
      have hπ_lo : δ' ≤ π_cl o.1 := (clampR_bounds hδ'_le1).1
      have hinv : (π_cl o.1)⁻¹ ^ 2 ≤ δ'⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (hδ'_pos.trans_le hπ_lo).le) (inv_anti₀ hδ'_pos hπ_lo) 2
      calc u_fn o ^ 2 = (π_cl o.1)⁻¹ ^ 2 * (πQ_cl o.1 - π_cl o.1) ^ 2 := by
            dsimp [u_fn]; rw [div_eq_inv_mul, mul_pow]; ring
        _ ≤ δ'⁻¹ ^ 2 * (πQ_cl o.1 - π_cl o.1) ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
    have hv_int_le : ∫ o, v_fn o ^ 2 ∂Q ≤ 400 * (C / δ') ^ 2 * hellingerSq P Q := by
      rw [show (fun o ↦ v_fn o ^ 2) = fun o ↦ (μQ_cl o.1 - μ_cl o.1) ^ 2 from by
        ext o; dsimp [v_fn]; ring]
      exact outcomeReg_l2_sq_le_hellinger hδ ⟨inferInstance, hY_bd, δ', hδ_lt, hδ'_ae⟩ ht_mem
        hδ_lt hδ'_ae
    have hcs := (sq_integral_mul_le Q hu_lp hv_lp).trans
      (mul_le_mul hu_int_le hv_int_le (integral_nonneg fun _ ↦ sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hellingerSq_nonneg P Q))))
    rw [← hR_eq] at hcs
    have hsq_eq : (δ'⁻¹ ^ 2 * (9 * hellingerSq P Q)) * (400 * (C / δ') ^ 2 * hellingerSq P Q) =
        ((60 * C / δ' ^ 2) * hellingerSq P Q) ^ 2 := by field_simp [hδ'_pos.ne']; ring
    rw [hsq_eq] at hcs
    exact abs_le.mpr (abs_le_of_sq_le_sq' hcs (mul_nonneg (by positivity) (hellingerSq_nonneg P Q)))
  have h_rem_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * R t) (𝓝[≠] 0) (𝓝 0) := by
    let B₀ : ℝ := 1 + (1 / 2) * ∫ o, g o ^ 2 ∂P
    have h_bdd_h : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ ^ 2 * hellingerSq P (P_path t) ≤ B₀ := by
      filter_upwards [nhdsWithin_le_nhds hg.2.1,
        hg.2.2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        self_mem_nhdsWithin] with t ht_prob ht_rem ht_ne
      have : IsProbabilityMeasure (P_path t) := ht_prob
      have hmul := mul_le_mul_of_nonneg_left (hellingerSq_le_of_dqm P (P_path t) t g)
        (sq_nonneg t⁻¹)
      have h_t2 : t⁻¹ ^ 2 * (t ^ 2 / 2 * ∫ o, g o ^ 2 ∂P) = (1 / 2) * ∫ o, g o ^ 2 ∂P := by
        have ht0 : t ≠ 0 := ht_ne; field_simp [ht0]
      rw [mul_add, ← mul_assoc, mul_comm (t⁻¹ ^ 2) 2, mul_assoc, h_t2] at hmul
      dsimp only [B₀]; linarith
    have h_abs_lim : Tendsto (fun t : ℝ ↦ (60 * C / δ' ^ 2 * B₀) * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have ht : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using ht.const_mul (60 * C / δ' ^ 2 * B₀)
    refine squeeze_zero_norm' ?_ h_abs_lim
    filter_upwards [hR_le, h_bdd_h, self_mem_nhdsWithin] with t hRt h_bd ht_ne
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    have h1 := mul_le_mul_of_nonneg_left hRt (inv_nonneg.mpr (abs_nonneg t))
    have ht0 : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
    have h_sq_inv : t⁻¹ ^ 2 = |t|⁻¹ ^ 2 := by rw [inv_pow, inv_pow, sq_abs]
    have h_eq : |t|⁻¹ * ((60 * C / δ' ^ 2) * hellingerSq P (P_path t)) =
        (60 * C / δ' ^ 2) * |t| * (t⁻¹ ^ 2 * hellingerSq P (P_path t)) := by
      rw [h_sq_inv]; field_simp [ht0]
    have h2 : (60 * C / δ' ^ 2) * |t| * (t⁻¹ ^ 2 * hellingerSq P (P_path t)) ≤
        (60 * C / δ' ^ 2 * B₀) * |t| := by
      have := mul_le_mul_of_nonneg_left h_bd (mul_nonneg (by positivity : 0 ≤ 60 * C / δ' ^ 2)
        (abs_nonneg t))
      linarith
    linarith
  have h_diff_eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      t⁻¹ * (counterfactualMeanParam (P_path t) - counterfactualMeanParam P) =
        t⁻¹ * (∫ o, φ_cl o ∂(P_path t) - ∫ o, φ_cl o ∂P) - t⁻¹ * R t := by
    filter_upwards [nhdsWithin_le_nhds h_mem, self_mem_nhdsWithin] with t ht_mem _
    have : IsProbabilityMeasure (P_path t) := ht_mem.1
    obtain ⟨_, hYt_bd, δ'_t, hδ'_t_lt, hδ'_t_ae⟩ := ht_mem
    have ht_ov : P_path t ∈ cfOverlapModel ℒ C δ :=
      ⟨inferInstance, hYt_bd, δ'_t, hδ'_t_lt, hδ'_t_ae⟩
    have hμt_int : Integrable (fun o : ℒ × Bool × ℝ ↦ cfOutcomeReg (P_path t) o.1) (P_path t) :=
      (integrable_const C).mono'
        ((measurable_cfOutcomeReg (P_path t)).comp measurable_fst).aestronglyMeasurable
        ((abs_cfOutcomeReg_ae_le hδ ht_ov).mono fun _ ho ↦ by rwa [Real.norm_eq_abs])
    have hμ_int := integrable_of_bound_gmb (P := P_path t) (hμ_meas.comp measurable_fst) fun o ↦
      clampR_abs_le hC (x := cfOutcomeReg P o.1)
    have h_vM := MeasureTheory.aipw_vonMisesRemainder_eq
      (integrable_outcome_of_cfOverlapModel ht_ov) hμt_int
      (ae_of_all _ fun o ↦ (cfPropensity_comp_fst (P_path t) o).symm)
      (hδ'_t_ae.mono fun o ho ↦
        (cfPropensity_mul_cfOutcomeReg_comp_fst (hδ.trans_lt hδ'_t_lt |>.trans_le ho).ne').symm)
      hπ_meas hμ_meas hμ_int hδ'_pos (ae_of_all _ fun o ↦ (clampR_bounds hδ'_le1).1)
    have h_aipw_eq : (fun o ↦ MeasureTheory.aipwScore π_cl μ_cl
        (∫ o', μ_cl o'.1 ∂(P_path t)) o) =ᵐ[P_path t]
        fun o ↦ φ_cl o + (counterfactualMeanParam P - ∫ o', μ_cl o'.1 ∂(P_path t)) :=
      hYt_bd.mono fun o ho ↦ by
        simp only [MeasureTheory.aipwScore_apply, φ_cl, Y_cl,
          clampR_eq_self (abs_le.mp ho).1 (abs_le.mp ho).2]; ring
    rw [integral_congr_ae h_aipw_eq,
      integral_add (integrable_of_bound_gmb (P := P_path t) hφ_meas hφ_bdd) (integrable_const _),
      integral_const, probReal_univ, one_smul] at h_vM
    change (∫ o, μ_cl o.1 ∂(P_path t)) - counterfactualMeanParam (P_path t) +
        (∫ o, φ_cl o ∂(P_path t) + (counterfactualMeanParam P - ∫ o, μ_cl o.1 ∂(P_path t))) =
      R t at h_vM
    rw [hφ_int0, sub_zero]
    have hsub : counterfactualMeanParam (P_path t) - counterfactualMeanParam P =
        (∫ o, φ_cl o ∂(P_path t)) - R t := by linarith
    rw [hsub, mul_sub]
  simpa using (h_main.sub h_rem_lim).congr' (h_diff_eq.mono fun _ h ↦ h.symm)

end OverlapDQMDerivative

end Papers.arxiv_2509_22452
