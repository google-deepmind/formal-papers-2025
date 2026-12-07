module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gol'dshtein, Yaroslav Kopylov,
   Roman Panenko, "Some Poincaré--Sobolev inequalities for differential forms",
   arXiv:2507.05851v2, https://arxiv.org/abs/2507.05851. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.FormSobolev.Pointwise
public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare

import PaperLib.Analysis.Sobolev.FormSobolev.Mollification
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Radial Homotopy Operator on Balls and Intervals

Formalization of Section 2 (`GKP2025.tex`, L409–651) of Gol'dshtein, Kopylov, and Panenko, *Some
Poincaré--Sobolev inequalities for differential forms* (`arXiv:2507.05851v2`): pointwise radial
homotopy `S`, Theorem 2.1 (`GKP2025.tex:427`) with repaired scaling and counterexamples,
Theorem 2.2 (`GKP2025.tex:489`), and Remark 1 (`GKP2025.tex:626`) with counterexamples, repaired
`n < p < ∞` operator + right-inverse property, and exact `n = 1` bound.
-/

public section
noncomputable section
namespace Papers.arxiv_2507_05851

open ContinuousLinearMap Filter FormSobolev MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Pointwise Radial Homotopy Operator -/

section Pointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise radial Poincaré homotopy operator `S` centred at `0` (Eq. (3), `GKP2025.tex:247`):
`(Sω)(x) = ∫₀¹ t^k ι_x (ω(tx)) dt`. -/
@[expose, nolint defsWithUnderscore]
def radialHomotopyRaw (k : ℕ) (ω : E → ⋀[ℝ]^(k + 1) E) (x : E) : ⋀[ℝ]^k E :=
  ∫ t in (0 : ℝ)..1, t ^ k • interiorContract x k (ω (t • x))

theorem radialHomotopyRaw_eq_setIntegral_Ioo (k : ℕ) (ω : E → ⋀[ℝ]^(k + 1) E) (x : E) :
    radialHomotopyRaw k ω x =
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ k • interiorContract x k (ω (t • x)) := by
  rw [radialHomotopyRaw, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

@[simp] theorem radialHomotopyRaw_zero (k : ℕ) (x : E) :
    radialHomotopyRaw k (0 : E → ⋀[ℝ]^(k + 1) E) x = 0 := by simp [radialHomotopyRaw]

@[simp] theorem radialHomotopyRaw_self (k : ℕ) (ω : E → ⋀[ℝ]^(k + 1) E) :
    radialHomotopyRaw k ω 0 = 0 := by
  have h0 : interiorContract (0 : E) k = 0 :=
    LinearMap.ext fun _ ↦ (alternatingFormEquiv E k).injective (by simp)
  simp [radialHomotopyRaw, h0]

theorem radialHomotopyRaw_smul (k : ℕ) (c : ℝ) (ω : E → ⋀[ℝ]^(k + 1) E) (x : E) :
    radialHomotopyRaw k (c • ω) x = c • radialHomotopyRaw k ω x := by
  simp only [radialHomotopyRaw, Pi.smul_apply, map_smul, smul_comm _ c,
    intervalIntegral.integral_smul]

/-- `radialHomotopyRaw` agrees with `TauCeti.poincareHomotopy 0` under `alternatingFormEquiv`. -/
theorem radialHomotopyRaw_eq_poincareHomotopy (k : ℕ) (ω : E → ⋀[ℝ]^(k + 1) E) (x : E) :
    alternatingFormEquiv E k (radialHomotopyRaw k ω x) =
      TauCeti.poincareHomotopy 0 (alternatingFormEquiv E (k + 1) ∘ ω) x := by
  let e := (alternatingFormEquiv E k).toContinuousLinearEquiv
  change e (radialHomotopyRaw k ω x) = _
  rw [radialHomotopyRaw, TauCeti.poincareHomotopy_apply]
  simp only [intervalIntegral.integral_of_le zero_le_one, ← e.integral_comp_comm]
  congr 1; ext t
  simp [e, AffineMap.lineMap_apply_module']
private lemma enorm_radialIntegrand_le (k : ℕ) (ω : E → ⋀[ℝ]^(k + 1) E) (x : E) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖t ^ k • interiorContract x k (ω (t • x))‖ₑ ≤
      ‖x‖ₑ * (ENNReal.ofReal (t ^ k) * ‖ω (t • x)‖ₑ) := by
  rw [eNorm_smul, Real.eNorm_eq_ofReal (pow_nonneg ht k)]
  have hc : ‖interiorContract x k (ω (t • x))‖ₑ ≤ ‖x‖ₑ * ‖ω (t • x)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg x)]
    exact ENNReal.ofReal_le_ofReal (norm_interiorContract_le x k (ω (t • x)))
  exact (mul_le_mul_of_nonneg_left hc bot_le).trans_eq (by ring)
private lemma lintegral_enorm_radialIntegrand_le (k : ℕ) (ω : E → ⋀[ℝ]^(k + 1) E) (x : E) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ‖t ^ k • interiorContract x k (ω (t • x))‖ₑ ≤
      ‖x‖ₑ * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ k) * ‖ω (t • x)‖ₑ := by
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]
  exact setLIntegral_mono_ae' measurableSet_Ioo
    (ae_of_all _ fun _ ht ↦ enorm_radialIntegrand_le k ω x ht.1.le)

/-- Unconditional pointwise extended-norm bound for `radialHomotopyRaw`. -/
theorem enorm_radialHomotopyRaw_le (k : ℕ) (ω : E → ⋀[ℝ]^(k + 1) E) (x : E) :
    ‖radialHomotopyRaw k ω x‖ₑ ≤
      ‖x‖ₑ * ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ k) * ‖ω (t • x)‖ₑ := by
  rw [radialHomotopyRaw_eq_setIntegral_Ioo]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_enorm_radialIntegrand_le k ω x)

/-- Pointwise norm bound `‖(Sω)(x)‖ ≤ ‖x‖ ∫₀¹ t^k ‖ω(tx)‖ dt` under radial norm integrability. -/
theorem norm_radialHomotopyRaw_le (k : ℕ) (ω : E → ⋀[ℝ]^(k + 1) E) (x : E)
    (hω : IntegrableOn (fun t : ℝ ↦ t ^ k * ‖ω (t • x)‖) (Set.Ioo 0 1) volume) :
    ‖radialHomotopyRaw k ω x‖ ≤ ‖x‖ * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ k * ‖ω (t • x)‖ := by
  have he := enorm_radialHomotopyRaw_le k ω x
  have hnn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ t ^ k * ‖ω (t • x)‖ := fun _ ht ↦
    mul_nonneg (pow_nonneg ht.1.le k) (norm_nonneg _)
  rw [show ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ k) * ‖ω (t • x)‖ₑ =
      ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, t ^ k * ‖ω (t • x)‖) from by
        rw [ofReal_integral_eq_lintegral_ofReal hω
          (ae_restrict_of_forall_mem measurableSet_Ioo hnn)]
        exact setLIntegral_congr_fun measurableSet_Ioo fun _ ht ↦ by
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (pow_nonneg ht.1.le k)],
    ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg x)] at he
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (norm_nonneg x) (setIntegral_nonneg measurableSet_Ioo hnn))).mp he

end Pointwise

/-! ### Measure-Theoretic and Operator-Building Infrastructure -/

section Infrastructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private lemma continuous_interiorContract (k : ℕ) :
    Continuous (fun p : E × ⋀[ℝ]^(k + 1) E ↦ interiorContract p.1 k p.2) := by
  let e₁ := (alternatingFormEquiv E (k + 1)).toContinuousLinearEquiv
  let e₀ := (alternatingFormEquiv E k).toContinuousLinearEquiv
  let L := (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ)
    (n := k)).toContinuousLinearMap
  rw [show (fun p : E × ⋀[ℝ]^(k + 1) E ↦ interiorContract p.1 k p.2) =
    fun p ↦ e₀.symm (L (e₁ p.2) p.1) from funext fun _ ↦
      (alternatingFormEquiv E k).injective (by simp [e₀, e₁, L])]
  exact e₀.symm.continuous.comp
    (L.continuous₂.comp ((e₁.continuous.comp continuous_snd).prodMk continuous_fst))

variable [MeasurableSpace E] [BorelSpace E]
private lemma setLIntegral_ball_comp_smul (f : E → ℝ≥0∞) {t r : ℝ} (ht : 0 < t) :
    ∫⁻ x in ball (0 : E) r, f (t • x) =
      ENNReal.ofReal (t ^ (-(Module.finrank ℝ E : ℝ))) * ∫⁻ v in ball (0 : E) (t * r), f v := by
  have he := measurableEmbedding_const_smul₀ (α := E) ht.ne'
  have hpre : (fun x : E ↦ t • x) ⁻¹' ball (0 : E) (t * r) = ball (0 : E) r := by
    ext x; simp only [mem_preimage, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_lt_mul_iff_right₀ ht
  rw [← hpre, ← he.lintegral_map, ← he.restrict_map, Measure.map_addHaar_smul volume ht.ne',
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  congr 1; rw [abs_of_pos (inv_pos.mpr (pow_pos ht _)), ← Real.rpow_natCast, ← Real.rpow_neg ht.le]
private lemma quasiMeasurePreserving_smul_ball {r : ℝ} (hr : 0 < r) :
    QuasiMeasurePreserving (fun p : E × ℝ ↦ p.2 • p.1)
      ((volume.restrict (ball (0 : E) r)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      (volume.restrict (ball (0 : E) r)) := by
  have hmeas : Measurable (fun p : E × ℝ ↦ p.2 • p.1) := by fun_prop
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm (hmeas hs)]
  refine (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans lintegral_zero
  change volume.restrict (ball (0 : E) r) ((fun x : E ↦ t • x) ⁻¹' s) = 0
  rw [← lintegral_indicator_one ((measurable_const_smul t) hs),
    show (fun x : E ↦ ((fun y : E ↦ t • y) ⁻¹' s).indicator (1 : E → ℝ≥0∞) x) =
      fun x : E ↦ s.indicator (1 : E → ℝ≥0∞) (t • x) from
        funext fun x ↦ by by_cases hx : t • x ∈ s <;> simp [hx],
    setLIntegral_ball_comp_smul _ ht.1,
    le_antisymm (((lintegral_mono_set (ball_subset_ball (by nlinarith [ht.2, hr]))).trans_eq
      (lintegral_indicator_one hs)).trans_eq hs0) bot_le, mul_zero]
private lemma aestronglyMeasurable_radialIntegrand {r : ℝ} (hr : 0 < r) {k : ℕ}
    {ω : E → ⋀[ℝ]^(k + 1) E} (hω : AEStronglyMeasurable ω (volume.restrict (ball (0 : E) r))) :
    AEStronglyMeasurable (fun p : E × ℝ ↦ p.2 ^ k • interiorContract p.1 k (ω (p.2 • p.1)))
      ((volume.restrict (ball (0 : E) r)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
  (by fun_prop : Measurable fun p : E × ℝ ↦ p.2 ^ k).aestronglyMeasurable.smul
    ((continuous_interiorContract k).comp_aestronglyMeasurable
      (continuous_fst.aestronglyMeasurable.prodMk
        (hω.comp_quasiMeasurePreserving (quasiMeasurePreserving_smul_ball hr))))
private lemma aestronglyMeasurable_radialHomotopyRaw {r : ℝ} (hr : 0 < r) {k : ℕ}
    {ω : E → ⋀[ℝ]^(k + 1) E} (hω : AEStronglyMeasurable ω (volume.restrict (ball (0 : E) r))) :
    AEStronglyMeasurable (radialHomotopyRaw k ω) (volume.restrict (ball (0 : E) r)) := by
  rw [show radialHomotopyRaw k ω =
    fun x ↦ ∫ t in Set.Ioo (0 : ℝ) 1, t ^ k • interiorContract x k (ω (t • x)) from
      funext (radialHomotopyRaw_eq_setIntegral_Ioo k ω)]
  exact (aestronglyMeasurable_radialIntegrand hr hω).integral_prod_right'
private lemma lintegral_Ioo_rpow_le {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Set.Ioo (0 : ℝ) 1))) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ t in Set.Ioo (0 : ℝ) 1, f t) ^ p ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, f t ^ p := by
  rcases hp.eq_or_lt with rfl | hp1; · simp
  · have hp0 : 0 < p := zero_lt_one.trans hp1
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (.conjExponent hp1) hf (g := fun _ ↦ (1 : ℝ≥0∞)) aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one, Measure.restrict_apply_univ,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at h
    exact (ENNReal.rpow_le_rpow h hp0.le).trans_eq
      (by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one])
private lemma setLIntegral_Ioo_rpow {α r : ℝ} (hr : 0 < r) (hα : -1 < α) :
    ∫⁻ t in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ α) = ENNReal.ofReal (r ^ (α + 1) / (α + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegral.integrableOn_Ioo_rpow_iff hr).mpr hα)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht ↦ Real.rpow_nonneg ht.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), sub_zero]
private lemma ae_lt_top_of_eLpNorm_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ≥0∞} (hF : AEMeasurable F μ) {q : ℝ≥0∞} (hq : 1 ≤ q) (hlt : eLpNorm F q μ < ∞) :
    ∀ᵐ x ∂μ, F x < ∞ := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [eLpNorm_exponent_top hF.aestronglyMeasurable] at hlt
    exact (ae_le_eLpNormEssSup (f := F) (μ := μ)).mono fun _ hx ↦
      (by simpa using hx : F _ ≤ eLpNormEssSup F μ).trans_lt hlt
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hF.aestronglyMeasurable] at hlt
    exact (ae_lt_top' (hF.pow_const q.toReal)
      ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq_pos)).mp hlt).ne).mono
        fun _ hx ↦ (ENNReal.rpow_lt_top_iff_of_pos hq_pos).mp (by simpa using hx)
private lemma ae_integrable_radial_of_lintegral_lt_top {r : ℝ} (hr : 0 < r) {k : ℕ} {q : ℝ}
    (hq : 0 < q) {ω : E → ⋀[ℝ]^(k + 1) E}
    (hω : AEStronglyMeasurable ω (volume.restrict (ball 0 r)))
    (hlin : ∫⁻ x in ball (0 : E) r,
      (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ k) * ‖ω (t • x)‖ₑ) ^ q < ∞) :
    ∀ᵐ x ∂volume.restrict (ball 0 r),
      IntegrableOn (fun t : ℝ ↦ t ^ k • interiorContract x k (ω (t • x))) (Set.Ioo 0 1) volume := by
  have hprod_m : AEMeasurable (fun p : E × ℝ ↦ ENNReal.ofReal (p.2 ^ k) * ‖ω (p.2 • p.1)‖ₑ)
      ((volume.restrict (ball (0 : E) r)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
    ((by fun_prop : Measurable fun p : E × ℝ ↦ ENNReal.ofReal (p.2 ^ k)).aemeasurable).mul
      (hω.comp_quasiMeasurePreserving (quasiMeasurePreserving_smul_ball hr)).eNorm
  filter_upwards [(ae_lt_top' ((hprod_m.lintegral_prod_right').pow_const q) hlin.ne).mono
      fun _ hx ↦ (ENNReal.rpow_lt_top_iff_of_pos hq).mp hx,
    (aestronglyMeasurable_radialIntegrand (k := k) hr hω).prodMk_left] with x hxfin hxmeas
  exact ⟨hxmeas, (lintegral_enorm_radialIntegrand_le k ω x).trans_lt
    (ENNReal.mul_lt_top (eNorm_lt_top (x := x)) hxfin)⟩
private lemma isFiniteMeasure_ball (r : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : E) r)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
private lemma volume_real_ball_pos {r : ℝ} (hr : 0 < r) : 0 < volume.real (ball (0 : E) r) :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hr⟩).ne'
    measure_ball_lt_top.ne
private lemma norm_one_eq_integral_norm {F : Type*} [NormedAddCommGroup F] {r : ℝ}
    {f : Lp F 1 (volume.restrict (ball (0 : E) r))} {g : E → F}
    (hg : AEStronglyMeasurable g (volume.restrict (ball (0 : E) r)))
    (hfg : (f : E → F) =ᵐ[volume.restrict (ball (0 : E) r)] g) :
    ‖f‖ = ∫ x in ball (0 : E) r, ‖g x‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae hfg, eLpNorm_one_eq_lintegral_eNorm hg,
    ← integral_norm_eq_lintegral_eNorm hg]
private lemma ofReal_rpow_div_one_div {r a q : ℝ} (hr : 0 < r) (ha : 0 < a) (hq : 0 < q) :
    ENNReal.ofReal (r ^ q / a) ^ (1 / q) = ENNReal.ofReal (r / a ^ (1 / q)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg (Real.rpow_nonneg hr.le q) ha.le) (by positivity),
    Real.div_rpow (Real.rpow_nonneg hr.le q) ha.le, ← Real.rpow_mul hr.le,
    mul_one_div_cancel hq.ne', Real.rpow_one]
private def mkRadialHomotopyCLM {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) {k : ℕ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hdata : ∀ ω : FormLp E (ball 0 r) (k + 1) p,
      eLpNorm (radialHomotopyRaw k ω) q (volume.restrict (ball 0 r)) ≤
        ENNReal.ofReal C * eLpNorm (ω : E → ⋀[ℝ]^(k + 1) E) p (volume.restrict (ball 0 r)) ∧
      ∀ᵐ x ∂volume.restrict (ball 0 r),
        IntegrableOn (fun t : ℝ ↦ t ^ k • interiorContract x k (ω (t • x))) (Ioo 0 1) volume) :
    { T : FormLp E (ball 0 r) (k + 1) p →L[ℝ] FormLp E (ball 0 r) k q //
      (∀ ω, ((T ω : FormLp E (ball 0 r) k q) : E → ⋀[ℝ]^k E) =ᵐ[volume.restrict (ball 0 r)]
        radialHomotopyRaw k ω) ∧ (∀ ω, ‖T ω‖ ≤ C * ‖ω‖) } := by
  have hmem (ω : FormLp E (ball 0 r) (k + 1) p) :
      MemLp (radialHomotopyRaw k ω) q (volume.restrict (ball 0 r)) :=
    (hdata ω).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top ω))
  let Tlin : FormLp E (ball 0 r) (k + 1) p →ₗ[ℝ] FormLp E (ball 0 r) k q :=
    { toFun := fun ω ↦ (hmem ω).toLp _
      map_add' := fun ω₁ ω₂ ↦ Lp.ext <| by
        filter_upwards [(hmem (ω₁ + ω₂)).coeFn_toLp, (hmem ω₁).coeFn_toLp, (hmem ω₂).coeFn_toLp,
          Lp.coeFn_add ((hmem ω₁).toLp _) ((hmem ω₂).toLp _), (hdata ω₁).2, (hdata ω₂).2,
          Measure.ae_ae_of_ae_prod (QuasiMeasurePreserving.ae
            (quasiMeasurePreserving_smul_ball (E := E) hr) (Lp.coeFn_add ω₁ ω₂))]
          with x hx12 hx1 hx2 hadd hi1 hi2 hray
        simp only [hx12, hadd, Pi.add_apply, hx1, hx2, radialHomotopyRaw_eq_setIntegral_Ioo]
        rw [← integral_add hi1 hi2]; exact integral_congr_ae (hray.mono fun _ ht ↦ by
          dsimp only; rw [ht, Pi.add_apply, map_add, smul_add])
      map_smul' := fun c ω ↦ Lp.ext <| by
        filter_upwards [(hmem (c • ω)).coeFn_toLp, (hmem ω).coeFn_toLp,
          Lp.coeFn_smul c ((hmem ω).toLp _), Measure.ae_ae_of_ae_prod (QuasiMeasurePreserving.ae
            (quasiMeasurePreserving_smul_ball (E := E) hr) (Lp.coeFn_smul c ω))]
          with x hxc hx hsmul hray
        simp only [hxc, RingHom.id_apply, hsmul, Pi.smul_apply, hx,
          radialHomotopyRaw_eq_setIntegral_Ioo]
        rw [← integral_smul]; exact integral_congr_ae (hray.mono fun _ ht ↦ by
          dsimp only; rw [ht, Pi.smul_apply, map_smul, smul_comm _ c]) }
  have hnorm (ω : FormLp E (ball 0 r) (k + 1) p) : ‖Tlin ω‖ ≤ C * ‖ω‖ := by
    change ‖(hmem ω).toLp _‖ ≤ C * ‖ω‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hmem ω).coeFn_toLp]
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top ω)) (hdata ω).1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hto
  exact ⟨Tlin.mkContinuous C hnorm, fun ω ↦ (hmem ω).coeFn_toLp, hnorm⟩
private lemma tendsto_formCurrent_of_tendsto_eLpNorm
    {j l' : ℕ} (hjl : finrank ℝ E = j + l') (o' : Orientation ℝ E (Fin (j + l'))) {V : Opens E}
    (hV_lt : volume (V : Set E) < ∞) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (ψ : 𝓓(V, E [⋀^Fin l']→L[ℝ] ℝ)) (α : ℝ → E → ⋀[ℝ]^j E) (α₀ : E → ⋀[ℝ]^j E)
    (hα_loc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), LocallyIntegrableOn (α ε) V volume)
    (hα₀_loc : LocallyIntegrableOn α₀ V volume)
    (hlim : Tendsto (fun ε ↦ eLpNorm (α ε - α₀) p (volume.restrict (V : Set E))) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ o'.formCurrent V (alternatingFormEquiv E j ∘ α ε) ψ) (𝓝[>] 0)
      (𝓝 (o'.formCurrent V (alternatingFormEquiv E j ∘ α₀) ψ)) := by
  let b : OrthonormalBasis (Fin (j + l')) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hjl)
  let W : ⋀[ℝ]^j E →L[ℝ] (E [⋀^Fin l']→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.wedgeApplyCLM (⇑b.toBasis)).flip.comp
      (alternatingFormEquiv E j).toContinuousLinearMap
  obtain ⟨Mψ, hMψ⟩ := ψ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    ψ.continuous.continuousOn
  let M : ℝ := max Mψ 0; let μV := volume.restrict (V : Set E)
  let Cp : ℝ := ((volume (V : Set E)) ^ (1 - 1 / p.toReal)).toReal
  have hp1' : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hCp_nt : (volume (V : Set E)) ^ (1 - 1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hp1' (by linarith))) hV_lt.ne
  have hW_le (v : ⋀[ℝ]^j E) (x : E) : ‖W v (ψ x)‖ ≤ ‖W‖ * M * ‖v‖ := by
    have hψx : ‖ψ x‖ ≤ M := by
      by_cases hx : x ∈ tsupport (ψ : E → _)
      · exact (hMψ x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
    exact (W.le_opNorm₂ v (ψ x)).trans
      ((mul_le_mul_of_nonneg_left hψx (by positivity)).trans_eq (by ring))
  have hhaar {β : E → ⋀[ℝ]^j E} (hβ : LocallyIntegrableOn β V volume) :
      LocallyIntegrableOn (alternatingFormEquiv E j ∘ β) V b.toBasis.addHaar := by
    rw [b.addHaar_eq_volume]
    exact (alternatingFormEquiv E j).toContinuousLinearMap.locallyIntegrableOn_comp hβ
  have hint_f {β : E → ⋀[ℝ]^j E} (hβ : LocallyIntegrableOn β V volume) :
      Integrable (fun x ↦ W (β x) (ψ x)) volume := by
    have hKψ := ψ.hasCompactSupport.isCompact
    have hβ_int := hβ.integrableOn_compact_subset ψ.tsupport_subset hKψ
    refine ((integrable_indicator_iff hKψ.measurableSet).mpr
      (hβ_int.norm.const_mul (‖W‖ * M))).mono' ((W.continuous₂.comp_aestronglyMeasurable₂
        ((aestronglyMeasurable_indicator_iff hKψ.measurableSet).mpr hβ_int.aestronglyMeasurable)
        ψ.continuous.aestronglyMeasurable).congr (ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ tsupport (ψ : E → _) <;> simp [hx, image_eq_zero_of_notMem_tsupport]))
      (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ tsupport (ψ : E → _)
        · rw [indicator_of_mem hx]; exact hW_le (β x) x
        · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, map_zero, norm_zero])
  rw [← tendsto_sub_nhds_zero_iff]
  have hlim_mul : Tendsto (fun ε ↦ (‖(o'.signBasis b.toBasis : ℝ)‖ * (‖W‖ * M * Cp)) *
      (eLpNorm (α ε - α₀) p μV).toReal) (𝓝[>] 0) (𝓝 0) := by
    dsimp only [μV]; simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim).const_mul
        (‖(o'.signBasis b.toBasis : ℝ)‖ * (‖W‖ * M * Cp))
  refine squeeze_zero_norm' ?_ hlim_mul
  filter_upwards [hα_loc, hlim.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with ε hlocε hfinε
  rw [Real.norm_eq_abs, Orientation.formCurrent_apply_eq_signBasis_mul o' V b.toBasis (hhaar hlocε),
    Orientation.formCurrent_apply_eq_signBasis_mul o' V b.toBasis (hhaar hα₀_loc),
    b.addHaar_eq_volume, ← mul_sub, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp_rw [Function.comp_apply, show ∀ (β : E → ⋀[ℝ]^j E) (x : E),
    ContinuousAlternatingMap.wedge (alternatingFormEquiv E j (β x)) (ψ x) b.toBasis =
      W (β x) (ψ x) from fun _ _ ↦ by simp [W]]
  rw [← integral_sub (hint_f hlocε) (hint_f hα₀_loc),
    show (fun x ↦ W (α ε x) (ψ x) - W (α₀ x) (ψ x)) =
      (V : Set E).indicator (fun x ↦ W ((α ε - α₀) x) (ψ x)) from funext fun x ↦ by
        by_cases hx : x ∈ (V : Set E)
        · rw [indicator_of_mem hx, Pi.sub_apply, map_sub, sub_apply]
        · rw [indicator_of_notMem hx,
            image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset hm),
            map_zero, map_zero, sub_self],
    integral_indicator V.isOpen.measurableSet, ← Real.norm_eq_abs]
  have hdiff_m := hlocε.aestronglyMeasurable.sub hα₀_loc.aestronglyMeasurable
  have hL1_le : eLpNorm (α ε - α₀) 1 μV ≤
      eLpNorm (α ε - α₀) p μV * (volume (V : Set E)) ^ (1 - 1 / p.toReal) := by
    simpa [μV, Measure.restrict_apply_univ] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μV) hp1 hdiff_m
  calc ‖∫ x in (V : Set E), W ((α ε - α₀) x) (ψ x)‖
      ≤ ‖W‖ * M * ∫ x in (V : Set E), ‖(α ε - α₀) x‖ := by
        rw [← integral_const_mul]; exact (norm_integral_le_integral_norm _).trans (integral_mono_ae
          (((hint_f hlocε).sub (hint_f hα₀_loc)).integrableOn.congr_fun
            (fun _ _ ↦ by simp [Pi.sub_apply]) V.isOpen.measurableSet).norm
          ((memLp_one_iff_integrable.mp (hL1_le.trans_lt
            (ENNReal.mul_lt_top hfinε hCp_nt.lt_top))).norm.const_mul (‖W‖ * M))
          (ae_of_all _ fun x ↦ hW_le _ x))
    _ ≤ ‖W‖ * M * Cp * (eLpNorm (α ε - α₀) p μV).toReal := by
        rw [mul_assoc (‖W‖ * M)]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (le_max_right _ _))
        have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hfinε.ne hCp_nt) hL1_le
        rwa [eLpNorm_one_eq_lintegral_eNorm hdiff_m,
          ← integral_norm_eq_lintegral_eNorm hdiff_m, ENNReal.toReal_mul, mul_comm] at hto
private lemma hasDistributionalExtDerivOn_radialHomotopy_of_closed
    {n : ℕ} (hdim : finrank ℝ E = n) (o : Orientation ℝ E (Fin n)) {r C : ℝ} (hr : 0 < r)
    {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hbound : ∀ r' : ℝ, 0 < r' → r' ≤ r → ∀ α : E → ⋀[ℝ]^(m + 1) E,
      AEStronglyMeasurable α (volume.restrict (ball 0 r')) →
      eLpNorm (radialHomotopyRaw m α) p (volume.restrict (ball 0 r')) ≤
        ENNReal.ofReal C * eLpNorm α p (volume.restrict (ball 0 r')))
    {ω : FormLp E (ball 0 r) (m + 1) p}
    (hω_closed : ω ∈ ClosedFormLp E o ⟨ball 0 r, isOpen_ball⟩ (m + 1) p)
    (hω_ray : ∀ᵐ x ∂volume.restrict (ball 0 r),
      IntegrableOn (fun t : ℝ ↦ t ^ m • interiorContract x m (ω (t • x))) (Ioo 0 1) volume)
    {Sω : FormLp E (ball 0 r) m p}
    (hSω : (Sω : E → ⋀[ℝ]^m E) =ᵐ[volume.restrict (ball 0 r)] radialHomotopyRaw m ω) :
    HasDistributionalExtDerivOn o ⟨ball 0 r, isOpen_ball⟩ Sω ω := by
  let Ω : Opens E := ⟨ball 0 r, isOpen_ball⟩; have hp1 : 1 ≤ p := Fact.out
  have _ := isFiniteMeasure_ball (E := E) r
  have hSω_loc := IntegrableOn.locallyIntegrableOn ((Lp.memLp Sω).integrable hp1)
  have hω_loc := IntegrableOn.locallyIntegrableOn ((Lp.memLp ω).integrable hp1)
  refine ⟨hSω_loc, hω_loc, fun l hl ↦ ?_, fun hn ↦ ae_of_all _ fun _ ↦
    exteriorPower_eq_zero_of_finrank_lt (by rw [hdim]; exact hn) _⟩; dsimp only
  let o₁ : Orientation ℝ E (Fin (m + (l + 1))) := Orientation.reindex ℝ E (finCongr (by omega)) o
  let o₂ : Orientation ℝ E (Fin (m + 1 + l)) := Orientation.reindex ℝ E (finCongr (by omega)) o₁
  ext ζ; simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul]
  let K : Set E := tsupport (ζ : E → E [⋀^Fin l]→L[ℝ] ℝ)
  obtain ⟨r', hr'_pos, hr'_lt, hK_ball⟩ : ∃ r', 0 < r' ∧ r' < r ∧ K ⊆ ball (0 : E) r' := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨r / 2, half_pos hr, half_lt_self hr, by simp [hKe]⟩
    · obtain ⟨x₀, hx₀K, hx₀max⟩ :=
        ζ.hasCompactSupport.isCompact.exists_isMaxOn hKne continuous_norm.continuousOn
      have hx₀_lt : ‖x₀‖ < r := by simpa [mem_ball_zero_iff] using ζ.tsupport_subset hx₀K
      exact ⟨(‖x₀‖ + r) / 2, by linarith [norm_nonneg x₀], by linarith, fun x hx ↦ by
        simpa [mem_ball_zero_iff] using (by linarith [show ‖x‖ ≤ ‖x₀‖ from hx₀max hx] : ‖x‖ < _)⟩
  let V : Opens E := ⟨ball 0 r', isOpen_ball⟩
  have hV_sub : (V : Set E) ⊆ Ω := ball_subset_ball hr'_lt.le
  let ζV : 𝓓(V, E [⋀^Fin l]→L[ℝ] ℝ) := ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, hK_ball⟩
  let ωExt : E → ⋀[ℝ]^(m + 1) E := (ball (0 : E) r).indicator (ω : E → ⋀[ℝ]^(m + 1) E)
  let ωε : ℝ → E → ⋀[ℝ]^(m + 1) E := fun ε ↦ mollifyForm ε ωExt
  have hωExt_memLp : MemLp ωExt p volume := by
    rw [memLp_iff, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    exact Lp.eLpNorm_lt_top ω
  have hωExt_loc : LocallyIntegrable ωExt volume :=
    ((integrable_indicator_iff measurableSet_ball).mpr
      ((Lp.memLp ω).integrable hp1)).locallyIntegrable
  have hωExt_ae : ωExt =ᵐ[volume.restrict (Ω : Set E)] (ω : E → ⋀[ℝ]^(m + 1) E) :=
    (ae_restrict_mem measurableSet_ball).mono fun _ hx ↦ indicator_of_mem hx _
  have hstar : StarConvex ℝ (0 : E) (V : Set E) :=
    (convex_ball (0 : E) r').starConvex (mem_ball_self hr'_pos)
  have hωε_smooth (ε : ℝ) :
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (alternatingFormEquiv E (m + 1) ∘ ωε ε) (V : Set E) :=
    ((alternatingFormEquiv E (m + 1)).toContinuousLinearMap.contDiff.comp
      (contDiff_mollifyForm ε hωExt_loc)).contDiffOn (s := (V : Set E))
  have hS_smooth (ε : ℝ) : ContDiffOn ℝ 1 (radialHomotopyRaw m (ωε ε)) (V : Set E) :=
    ((alternatingFormEquiv E m).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      ((hstar.contDiffOn_poincareHomotopy V.isOpen (hωε_smooth ε)).of_le (by simp))).congr
      fun x _ ↦ by
        change radialHomotopyRaw m (ωε ε) x = (alternatingFormEquiv E m).symm
          (poincareHomotopy 0 (alternatingFormEquiv E (m + 1) ∘ ωε ε) x)
        rw [← radialHomotopyRaw_eq_poincareHomotopy, LinearEquiv.symm_apply_apply]
  have hpoincare : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      o₁.formCurrent V (alternatingFormEquiv E m ∘ radialHomotopyRaw m (ωε ε))
          (TestFunction.extDerivCLM ζV) =
        (-1 : ℝ) ^ (m + 1) * o₂.formCurrent V (alternatingFormEquiv E (m + 1) ∘ ωε ε) ζV := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hr'_lt)] with ε ⟨hε_pos, hε_lt⟩
    have hVΩ : ∀ x ∈ (V : Set E), closedBall x ε ⊆ (Ω : Set E) := fun x hx y hy ↦ by
      rw [mem_closedBall, dist_eq_norm] at hy; change x ∈ ball 0 r' at hx; change y ∈ ball 0 r
      rw [mem_ball_zero_iff] at hx ⊢
      have := norm_add_le (y - x) x; rw [sub_add_cancel] at this; linarith
    have h_ext : ∀ y ∈ (V : Set E),
        extDeriv (alternatingFormEquiv E m ∘ radialHomotopyRaw m (ωε ε)) y =
          alternatingFormEquiv E (m + 1) (ωε ε y) := fun y hy ↦ by
      rw [show alternatingFormEquiv E m ∘ radialHomotopyRaw m (ωε ε) =
          poincareHomotopy 0 (alternatingFormEquiv E (m + 1) ∘ ωε ε) from
            funext (radialHomotopyRaw_eq_poincareHomotopy m (ωε ε)),
        hstar.extDeriv_poincareHomotopy V.isOpen ((hωε_smooth ε).of_le (by simp)) (fun z hz ↦ by
          have hcomm := extDeriv_mollifyForm_eq_mollifyForm_distExtDeriv hdim
            (hω_closed.congr_ae hωExt_ae.symm (ae_eq_refl _)) hωExt_loc
            locallyIntegrable_zero hε_pos hVΩ hz
          rw [mollifyForm_zero] at hcomm
          simpa using congrArg (alternatingFormEquiv E (m + 2)) hcomm) hy]
      rfl
    have hdist_V' := (hasDistributionalExtDerivOn_of_contDiffOn hdim o V (hS_smooth ε)).congr_ae
      (η' := ωε ε) (ae_eq_refl _) ((ae_restrict_mem V.isOpen.measurableSet).mono fun x hx ↦ by
        dsimp only; rw [h_ext x hx]; exact LinearEquiv.symm_apply_apply _ _)
    simpa only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul] using
      congrArg (fun L ↦ L ζV) (hdist_V'.2.2.1 l hl)
  have hω_Lp_lim : Tendsto (fun ε ↦ eLpNorm (ωε ε - (ω : E → ⋀[ℝ]^(m + 1) E)) p
      (volume.restrict (V : Set E))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_mollifyForm_sub hp1 hp_top hωExt_memLp) (fun _ ↦ bot_le) fun ε ↦ by
        have hdiff_ae : (ωε ε - (ω : E → ⋀[ℝ]^(m + 1) E)) =ᵐ[volume.restrict (V : Set E)]
            (ωε ε - ωExt) :=
          (ae_restrict_of_ae_restrict_of_subset hV_sub hωExt_ae).mono fun _ hx ↦ by
            simp only [Pi.sub_apply]; rw [hx]
        rw [eLpNorm_congr_ae hdiff_ae]
        exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hS_Lp_lim : Tendsto (fun ε ↦ eLpNorm (radialHomotopyRaw m (ωε ε) - (Sω : E → ⋀[ℝ]^m E)) p
      (volume.restrict (V : Set E))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [mul_zero] using (ENNReal.Tendsto.const_mul hω_Lp_lim
        (Or.inr ENNReal.ofReal_ne_top) : Tendsto (fun ε ↦ ENNReal.ofReal C *
          eLpNorm (ωε ε - (ω : E → ⋀[ℝ]^(m + 1) E)) p (volume.restrict (V : Set E)))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal C * 0)))) (fun _ ↦ bot_le) fun ε ↦ by
      have _ := (contDiff_mollifyForm ε hωExt_loc).continuous
      have _ := continuous_interiorContract (E := E) m
      rw [eLpNorm_congr_ae (show (radialHomotopyRaw m (ωε ε) - (Sω : E → ⋀[ℝ]^m E)) =ᵐ[
          volume.restrict (V : Set E)] radialHomotopyRaw m (ωε ε - (ω : E → ⋀[ℝ]^(m + 1) E)) by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hV_sub hSω,
          ae_restrict_of_ae_restrict_of_subset hV_sub hω_ray] with x hxS hxray
        simp only [Pi.sub_apply, hxS, radialHomotopyRaw_eq_setIntegral_Ioo]
        rw [← integral_sub ((by fun_prop : Continuous fun t : ℝ ↦
            t ^ m • interiorContract x m (ωε ε (t • x))).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self) hxray]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [map_sub, smul_sub]))]
      exact hbound r' hr'_pos hr'_lt.le _
        ((contDiff_mollifyForm ε hωExt_loc).continuous.aestronglyMeasurable.sub
          ((Lp.aestronglyMeasurable ω).mono_measure (Measure.restrict_mono hV_sub le_rfl)))
  have hcur_eq {j l' : ℕ} (hjl : finrank ℝ E = j + l') (o' : Orientation ℝ E (Fin (j + l')))
      (α : E → ⋀[ℝ]^j E) (hα : LocallyIntegrableOn α Ω volume) (ψV : 𝓓(V, E [⋀^Fin l']→L[ℝ] ℝ))
      (ψΩ : 𝓓(Ω, E [⋀^Fin l']→L[ℝ] ℝ)) (hψ : (ψV : E → _) = (ψΩ : E → _)) :
      o'.formCurrent V (alternatingFormEquiv E j ∘ α) ψV =
        o'.formCurrent Ω (alternatingFormEquiv E j ∘ α) ψΩ := by
    let b : OrthonormalBasis (Fin (j + l')) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hjl)
    have hαΩ : LocallyIntegrableOn (alternatingFormEquiv E j ∘ α) Ω b.toBasis.addHaar := by
      rw [b.addHaar_eq_volume]
      exact (alternatingFormEquiv E j).toContinuousLinearMap.locallyIntegrableOn_comp hα
    rw [Orientation.formCurrent_apply_eq_signBasis_mul o' V b.toBasis (hαΩ.mono_set hV_sub),
      Orientation.formCurrent_apply_eq_signBasis_mul o' Ω b.toBasis hαΩ, hψ]
  rw [← hcur_eq (by rw [hdim]; omega) o₁ Sω hSω_loc (TestFunction.extDerivCLM ζV)
      (TestFunction.extDerivCLM ζ) (by ext x v; simp [TestFunction.extDerivCLM_apply, ζV]),
    ← hcur_eq (by rw [hdim]; omega) o₂ ω hω_loc ζV ζ rfl]
  exact tendsto_nhds_unique (tendsto_formCurrent_of_tendsto_eLpNorm (by rw [hdim]; omega) o₁
      measure_ball_lt_top hp1 hp_top (TestFunction.extDerivCLM ζV)
      (fun ε ↦ radialHomotopyRaw m (ωε ε)) Sω
      (Eventually.of_forall fun ε ↦
        (hS_smooth ε).continuousOn.locallyIntegrableOn V.isOpen.measurableSet)
      (hSω_loc.mono_set hV_sub) hS_Lp_lim)
    (((tendsto_formCurrent_of_tendsto_eLpNorm (by rw [hdim]; omega) o₂ measure_ball_lt_top hp1
      hp_top ζV ωε ω (Eventually.of_forall fun ε ↦
        (contDiff_mollifyForm ε hωExt_loc).continuous.locallyIntegrable.locallyIntegrableOn _)
      (hω_loc.mono_set hV_sub) hω_Lp_lim).const_mul ((-1 : ℝ) ^ (m + 1))).congr'
        (hpoincare.mono fun _ h ↦ h.symm))
private lemma eLpNorm_radialHomotopyRaw_le_of_lintegral {r C : ℝ} (hr : 0 < r) {k : ℕ}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {ω : E → ⋀[ℝ]^(k + 1) E}
    (hω : AEStronglyMeasurable ω (volume.restrict (ball 0 r)))
    (hlin : (∫⁻ x in ball (0 : E) r,
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ k) * ‖ω (t • x)‖ₑ) ^ p.toReal) ^
        (1 / p.toReal) ≤
      ENNReal.ofReal C * (∫⁻ v in ball (0 : E) r, ‖ω v‖ₑ ^ p.toReal) ^ (1 / p.toReal)) :
    eLpNorm (radialHomotopyRaw k ω) p (volume.restrict (ball 0 r)) ≤
      ENNReal.ofReal (r * C) * eLpNorm ω p (volume.restrict (ball 0 r)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top; set q : ℝ := p.toReal
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (aestronglyMeasurable_radialHomotopyRaw hr
      hω), eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hω]
  calc (∫⁻ x in ball (0 : E) r, ‖radialHomotopyRaw k ω x‖ₑ ^ q) ^ (1 / q)
      ≤ (∫⁻ x in ball (0 : E) r,
          (ENNReal.ofReal r * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ k) * ‖ω (t • x)‖ₑ) ^ q) ^
          (1 / q) :=
        ENNReal.rpow_le_rpow (setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun x hx ↦
          ENNReal.rpow_le_rpow ((enorm_radialHomotopyRaw_le k ω x).trans (by
            gcongr; rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hx).le))
            hp_pos.le)) (by positivity)
    _ = ENNReal.ofReal r * (∫⁻ x in ball (0 : E) r,
          (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ k) * ‖ω (t • x)‖ₑ) ^ q) ^ (1 / q) := by
        rw [show ∫⁻ x in ball (0 : E) r, (ENNReal.ofReal r *
              ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ k) * ‖ω (t • x)‖ₑ) ^ q =
            ENNReal.ofReal r ^ q * ∫⁻ x in ball (0 : E) r,
              (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ k) * ‖ω (t • x)‖ₑ) ^ q from by
            rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le
              ENNReal.ofReal_ne_top)]
            exact lintegral_congr fun _ ↦ ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (r * C) * (∫⁻ v in ball (0 : E) r, ‖ω v‖ₑ ^ q) ^ (1 / q) :=
        (mul_le_mul_of_nonneg_left hlin bot_le).trans_eq
          (by rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le])

end Infrastructure

/-! ### Explicit `1`-Form Contraction Helpers (for Counterexamples) -/

section OneFormHelpers

private def unitZeroForm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ⋀[ℝ]^0 E := exteriorPower.ιMulti ℝ 0 (0 : Fin 0 → E)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private lemma norm_unitZeroForm : ‖unitZeroForm E‖ = 1 := by
  rw [norm_exteriorPower_zero_eq_abs, unitZeroForm, alternatingFormEquiv_ιMulti_apply]; simp
private lemma norm_ιMulti_one (v : E) : ‖exteriorPower.ιMulti ℝ 1 (fun _ : Fin 1 ↦ v)‖ = ‖v‖ := by
  have hsq : ‖exteriorPower.ιMulti ℝ 1 (fun _ : Fin 1 ↦ v)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← alternatingFormEquiv_apply,
      alternatingFormEquiv_ιMulti_apply]; simp
  nlinarith [norm_nonneg (exteriorPower.ιMulti ℝ 1 (fun _ : Fin 1 ↦ v)), norm_nonneg v]
private lemma interiorContract_ιMulti_one (x v : E) :
    interiorContract x 0 (exteriorPower.ιMulti ℝ 1 (fun _ : Fin 1 ↦ v)) =
      ⟪v, x⟫_ℝ • unitZeroForm E := by
  apply (alternatingFormEquiv E 0).injective; ext u
  obtain rfl : u = (0 : Fin 0 → E) := Subsingleton.elim _ _
  simp only [Nat.reduceAdd, alternatingFormEquiv_interiorContract, Matrix.zero_empty,
    ContinuousAlternatingMap.curryLeft_apply_apply, alternatingFormEquiv_apply, map_smul,
    ContinuousAlternatingMap.coe_smul, Pi.smul_apply, smul_eq_mul, unitZeroForm]
  rw [exteriorPower.inner_ιMulti_ιMulti, exteriorPower.inner_ιMulti_ιMulti]
  simp [Matrix.det_fin_zero]
private lemma memLp_of_continuous_ball {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace E] [BorelSpace E] {f : E → F} (hf : Continuous f) (r : ℝ) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (ball (0 : E) r)) := by
  have _ := isFiniteMeasure_ball (E := E) r
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ hC x (ball_subset_closedBall hx))
private lemma radialHomotopyRaw_ae_const_single {n : ℕ} (i : Fin n) {r : ℝ} (hr : 0 < r)
    {ω : EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^1 (EuclideanSpace ℝ (Fin n))}
    (hω : ω =ᵐ[volume.restrict (ball 0 r)]
      fun _ ↦ exteriorPower.ιMulti ℝ 1 (fun _ : Fin 1 ↦ EuclideanSpace.single i (1 : ℝ))) :
    radialHomotopyRaw 0 ω =ᵐ[volume.restrict (ball 0 r)]
      fun x ↦ (x i) • unitZeroForm (EuclideanSpace ℝ (Fin n)) := by
  filter_upwards [Measure.ae_ae_of_ae_prod (QuasiMeasurePreserving.ae
    (quasiMeasurePreserving_smul_ball (E := EuclideanSpace ℝ (Fin n)) hr) hω)] with x hray
  rw [radialHomotopyRaw_eq_setIntegral_Ioo]; simp_rw [pow_zero, one_smul]
  rw [integral_congr_ae (g := fun _ ↦ (x i) • unitZeroForm (EuclideanSpace ℝ (Fin n)))
      (hray.mono fun _ ht ↦ by
        dsimp only; rw [ht, interiorContract_ιMulti_one, EuclideanSpace.inner_single_left]; simp),
    setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    ENNReal.toReal_one, one_smul]
private lemma norm_sq_const_single_L2 {n : ℕ} (i : Fin n) {r : ℝ} (hr : 0 < r)
    (hmem : MemLp (fun _ : EuclideanSpace ℝ (Fin n) ↦
      exteriorPower.ιMulti ℝ 1 (fun _ : Fin 1 ↦ EuclideanSpace.single i (1 : ℝ)))
      2 (volume.restrict (ball 0 r))) :
    ‖hmem.toLp _‖ ^ 2 = volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r) := by
  have hvol_ne : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ 0 :=
    (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hr⟩).ne'
  rw [Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp,
    eLpNorm_const _ (by norm_num) (by simpa [Measure.restrict_apply_univ] using hvol_ne),
    Measure.restrict_apply_univ, ← ofReal_norm, norm_ιMulti_one,
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i, ENNReal.ofReal_one, one_mul,
    ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt ENNReal.toReal_nonneg]; rfl
end OneFormHelpers

/-! ### Theorem 2.1 (`GKP2025.tex:427`): One-Dimensional Interval Estimates and Counterexamples -/

section TheoremInterval
private def euclideanFin1Equiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0; invFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' x := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]; rfl
private lemma euclideanFin1Equiv_preimage_Ioo (r : ℝ) :
    euclideanFin1Equiv ⁻¹' Ioo (-r) r = ball (0 : EuclideanSpace ℝ (Fin 1)) r := by
  ext x; simp only [mem_preimage, mem_Ioo, mem_ball_zero_iff]
  rw [← euclideanFin1Equiv.norm_map x, Real.norm_eq_abs, abs_lt]
private lemma volume_fin1_Ioo (a b : ℝ) :
    volume (euclideanFin1Equiv ⁻¹' Ioo a b) = ENNReal.ofReal (b - a) := by
  rw [euclideanFin1Equiv.measurePreserving.measure_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo]
private lemma volume_ball_fin1 (r : ℝ) :
    volume (ball (0 : EuclideanSpace ℝ (Fin 1)) r) = ENNReal.ofReal (2 * r) := by
  rw [← euclideanFin1Equiv_preimage_Ioo, volume_fin1_Ioo]; congr 1; ring
private lemma lintegral_Ioo_mul_abs_eq (h : ℝ → ℝ≥0∞) {u : ℝ} (hu : u ≠ 0) :
    ENNReal.ofReal |u| * ∫⁻ t in Ioo (0 : ℝ) 1, h (u * t) =
      ∫⁻ s in Ioo (min 0 u) (max 0 u), h s := by
  have he := measurableEmbedding_const_smul₀ (α := ℝ) hu
  have hpre : (fun t : ℝ ↦ u • t) ⁻¹' Ioo (min 0 u) (max 0 u) = Ioo (0 : ℝ) 1 := by
    ext t; simp only [mem_preimage, mem_Ioo, smul_eq_mul]
    rcases lt_or_gt_of_ne hu with h | h
    · rw [min_eq_right h.le, max_eq_left h.le]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
    · rw [min_eq_left h.le, max_eq_right h.le]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  have hmap := he.lintegral_map (μ := volume.restrict (Ioo (0 : ℝ) 1)) (f := h)
  rw [← hpre, ← he.restrict_map, Measure.map_addHaar_smul (volume : Measure ℝ) hu,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, hpre] at hmap
  simp only [finrank_self, pow_one, abs_inv] at hmap
  change ENNReal.ofReal |u| * ∫⁻ t in Ioo (0 : ℝ) 1, h (u • t) = _
  rw [← hmap, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg u),
    mul_inv_cancel₀ (abs_ne_zero.mpr hu), ENNReal.ofReal_one, one_mul]
private lemma enorm_radial_le_lconvolution_fin1 {r : ℝ}
    (ω : EuclideanSpace ℝ (Fin 1) → ⋀[ℝ]^1 (EuclideanSpace ℝ (Fin 1)))
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) r) :
    ‖x‖ₑ * ∫⁻ t in Ioo (0 : ℝ) 1, ‖ω (t • x)‖ₑ ≤
      (((ball (0 : EuclideanSpace ℝ (Fin 1)) r).indicator (fun z ↦ ‖ω z‖ₑ)) ⋆ₗ[volume]
        ((ball (0 : EuclideanSpace ℝ (Fin 1)) r).indicator
          (1 : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞))) x := by
  set u : ℝ := euclideanFin1Equiv x
  have hu_mem : u ∈ Ioo (-r) r := by rwa [← euclideanFin1Equiv_preimage_Ioo] at hx
  rcases eq_or_ne u 0 with hu0 | hu_ne
  · simp [show x = 0 from euclideanFin1Equiv.injective (by simpa [u] using hu0)]
  let h : ℝ → ℝ≥0∞ := fun s ↦ ‖ω (euclideanFin1Equiv.symm s)‖ₑ
  calc ‖x‖ₑ * ∫⁻ t in Ioo (0 : ℝ) 1, ‖ω (t • x)‖ₑ
      = ENNReal.ofReal |u| * ∫⁻ t in Ioo (0 : ℝ) 1, h (u * t) := by
        rw [← ofReal_norm, ← euclideanFin1Equiv.norm_map x, Real.norm_eq_abs]; congr 1
        exact lintegral_congr fun _ ↦ congrArg (‖ω ·‖ₑ)
          (euclideanFin1Equiv.injective (by simp [u, mul_comm]))
    _ = ∫⁻ s in Ioo (min 0 u) (max 0 u), h s := lintegral_Ioo_mul_abs_eq h hu_ne
    _ ≤ ∫⁻ s : ℝ, (Ioo (-r) r).indicator h s * (Ioo (-r) r).indicator (1 : ℝ → ℝ≥0∞) (u - s) := by
        rw [← lintegral_indicator measurableSet_Ioo]; refine lintegral_mono fun s ↦ ?_
        by_cases hs : s ∈ Ioo (min 0 u) (max 0 u)
        · have hboth : s ∈ Ioo (-r) r ∧ u - s ∈ Ioo (-r) r := by
            simp only [mem_Ioo] at hu_mem hs
            rcases lt_or_gt_of_ne hu_ne with hneg | hpos
            · rw [min_eq_right hneg.le, max_eq_left hneg.le] at hs
              exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
            · rw [min_eq_left hpos.le, max_eq_right hpos.le] at hs
              exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          simp [hs, hboth.1, hboth.2]
        · simp [hs]
    _ = (((ball (0 : EuclideanSpace ℝ (Fin 1)) r).indicator (fun z ↦ ‖ω z‖ₑ)) ⋆ₗ[volume]
          ((ball (0 : EuclideanSpace ℝ (Fin 1)) r).indicator
            (1 : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞))) x := by
        rw [lconvolution_def, ← euclideanFin1Equiv.measurePreserving.lintegral_comp_emb
          euclideanFin1Equiv.toHomeomorph.measurableEmbedding]
        refine lintegral_congr fun z ↦ ?_
        have h1 : euclideanFin1Equiv z ∈ Ioo (-r) r ↔ z ∈ ball 0 r := by
          rw [← euclideanFin1Equiv_preimage_Ioo]; rfl
        have h2 : u - euclideanFin1Equiv z ∈ Ioo (-r) r ↔ -z + x ∈ ball 0 r := by
          rw [← euclideanFin1Equiv_preimage_Ioo]
          change u - euclideanFin1Equiv z ∈ Ioo (-r) r ↔ euclideanFin1Equiv (-z + x) ∈ Ioo (-r) r
          simp [u, neg_add_eq_sub]
        by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) r <;>
          by_cases hzx : -z + x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) r <;>
          simp [h, hz, hzx, h1, h2]
private lemma radial_interval_estimate_and_ae_int {r : ℝ} (hr : 0 < r) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (ω : FormLp (EuclideanSpace ℝ (Fin 1)) (ball 0 r) 1 p) :
    eLpNorm (radialHomotopyRaw 0 ω) q (volume.restrict (ball 0 r)) ≤
      ENNReal.ofReal ((2 * r) ^ (1 + (q⁻¹).toReal - (p⁻¹).toReal)) *
        eLpNorm (ω : EuclideanSpace ℝ (Fin 1) → ⋀[ℝ]^1 (EuclideanSpace ℝ (Fin 1))) p
          (volume.restrict (ball 0 r)) ∧
    ∀ᵐ x ∂volume.restrict (ball 0 r),
      IntegrableOn (fun t : ℝ ↦ t ^ 0 • interiorContract x 0 (ω (t • x))) (Ioo 0 1) volume := by
  let B : Set (EuclideanSpace ℝ (Fin 1)) := ball 0 r
  let fExt : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := B.indicator fun z ↦ ‖ω z‖ₑ
  let g : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := B.indicator 1
  have hf_m : AEMeasurable fExt volume :=
    (aemeasurable_indicator_iff measurableSet_ball).mpr (Lp.aestronglyMeasurable ω).eNorm
  have hg_m : AEMeasurable g volume :=
    (aemeasurable_indicator_iff measurableSet_ball).mpr aemeasurable_const
  have hf_norm : eLpNorm fExt p volume =
      eLpNorm (ω : EuclideanSpace ℝ (Fin 1) → _) p (volume.restrict B) := by
    rw [show fExt = fun z ↦ ‖B.indicator (ω : EuclideanSpace ℝ (Fin 1) → _) z‖ₑ from
        funext fun z ↦ by by_cases hz : z ∈ B <;> simp [fExt, hz],
      eLpNorm_eNorm _ ((aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
        (Lp.aestronglyMeasurable ω)),
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
  have hS_meas := aestronglyMeasurable_radialHomotopyRaw hr (Lp.aestronglyMeasurable ω)
  have hpt : ∀ᵐ x ∂volume.restrict B, ‖radialHomotopyRaw 0 ω x‖ₑ ≤ ‖(fExt ⋆ₗ[volume] g) x‖ₑ :=
    (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
      rw [eNorm_eq_self]
      exact (enorm_radialHomotopyRaw_le 0 ω x).trans (by
        simpa using enorm_radial_le_lconvolution_fin1 ω hx)
  have hg_norm_le (l : ℝ≥0∞) (hl : 1 ≤ l) :
      eLpNorm g l volume ≤ ENNReal.ofReal ((2 * r) ^ (l⁻¹).toReal) := by
    rcases eq_or_ne l ∞ with rfl | hl_top
    · simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, ENNReal.ofReal_one]
      rw [eLpNorm_exponent_top hg_m.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ B <;> simp [g, hx])
    · have hl0 : l ≠ 0 := (zero_lt_one.trans_le hl).ne'
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hl0 hl_top hg_m.aestronglyMeasurable,
        show (fun x ↦ ‖g x‖ₑ ^ l.toReal) = B.indicator 1 from funext fun x ↦ by
          by_cases hx : x ∈ B; · simp [g, hx]
          · simp [g, hx, ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hl0 hl_top)],
        lintegral_indicator_one measurableSet_ball, volume_ball_fin1,
        ENNReal.ofReal_rpow_of_pos (by positivity), one_div, ENNReal.toReal_inv]
  have hcase_le (q' : ℝ≥0∞) (hpq' : p ≤ q') :
      eLpNorm (radialHomotopyRaw 0 ω) q' (volume.restrict B) ≤
        ENNReal.ofReal ((2 * r) ^ (1 + (q'⁻¹).toReal - (p⁻¹).toReal)) *
          eLpNorm (ω : EuclideanSpace ℝ (Fin 1) → _) p (volume.restrict B) := by
    let l : ℝ≥0∞ := (1 + q'⁻¹ - p⁻¹)⁻¹
    have hp1 : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
    have hq'nt : q'⁻¹ ≠ ∞ :=
      ((ENNReal.inv_le_one.mpr (hp.trans hpq')).trans_lt ENNReal.one_lt_top).ne
    have hl : 1 ≤ l := inv_one.symm.trans_le (ENNReal.inv_le_inv.mpr
      (tsub_le_iff_right.mpr (add_le_add le_rfl (ENNReal.inv_le_inv.mpr hpq'))))
    have hsum : p⁻¹ + l⁻¹ = 1 + q'⁻¹ := by
      simp only [l, inv_inv]; exact add_tsub_cancel_of_le (hp1.trans le_self_add)
    have htoReal : (l⁻¹).toReal = 1 + (q'⁻¹).toReal - (p⁻¹).toReal := by
      simp only [l, inv_inv]
      rw [ENNReal.toReal_sub_of_le (hp1.trans le_self_add)
          (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hq'nt⟩),
        ENNReal.toReal_add ENNReal.one_ne_top hq'nt, ENNReal.toReal_one]
    refine (((eLpNorm_mono_eNorm_ae hS_meas hpt).trans
        (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans
      (eLpNorm_lconvolution_le hp hl hsum hf_m hg_m)).trans ?_
    rw [hf_norm, mul_comm, ← htoReal]; gcongr; exact hg_norm_le l hl
  refine ⟨?_, ?_⟩
  · rcases le_total p q with hpq | hqp; · exact hcase_le q hpq
    · have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B) hqp hS_meas
      rw [Measure.restrict_apply_univ, volume_ball_fin1] at hholder
      have hdiag := hcase_le p le_rfl; simp only [add_sub_cancel_right, Real.rpow_one] at hdiag
      have hdiff : 1 / q.toReal - 1 / p.toReal = (q⁻¹).toReal - (p⁻¹).toReal := by
        rw [one_div, one_div, ENNReal.toReal_inv, ENNReal.toReal_inv]
      refine ((by simpa [hdiff] using hholder :
        eLpNorm (radialHomotopyRaw 0 ω) q (volume.restrict B) ≤ _).trans
          (mul_le_mul_of_nonneg_right hdiag bot_le)).trans_eq ?_
      rw [show (2 : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal (2 * r) by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat],
        mul_right_comm, ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * r),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r)]
      congr 2; rw [mul_comm, ← Real.rpow_add_one (by positivity : (2 * r) ≠ 0),
        ENNReal.toReal_inv, ENNReal.toReal_inv]; congr 1; ring
  · have hconv_lt : eLpNorm (fExt ⋆ₗ[volume] g) p volume < ∞ :=
      ((eLpNorm_lconvolution_le hp le_rfl (by rw [inv_one, add_comm]) hf_m hg_m).trans
        (by rw [hf_norm]; gcongr; exact hg_norm_le 1 le_rfl)).trans_lt
        (ENNReal.mul_lt_top (Lp.eLpNorm_lt_top ω) ENNReal.ofReal_lt_top)
    filter_upwards [ae_restrict_of_ae (ae_lt_top_of_eLpNorm_lt_top
        (aemeasurable_lconvolution hf_m hg_m) hp hconv_lt), ae_restrict_mem measurableSet_ball,
      (aestronglyMeasurable_radialIntegrand (k := 0) hr (Lp.aestronglyMeasurable ω)).prodMk_left]
      with x hxfin hxB hxmeas
    refine ⟨hxmeas, (lintegral_enorm_radialIntegrand_le 0 ω x).trans_lt ?_⟩
    simp only [pow_zero, ENNReal.ofReal_one, one_mul]
    exact (enorm_radial_le_lconvolution_fin1 ω hxB).trans_lt hxfin
private def radialHomotopyIntervalOp (r : ℝ) (hr : 0 < r) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :=
  mkRadialHomotopyCLM hr (Real.rpow_nonneg (by positivity : 0 ≤ 2 * r) _)
    (fun ω ↦ radial_interval_estimate_and_ae_int hr (p := p) (q := q) Fact.out ω)

/-- **Theorem 2.1 (`GKP2025.tex:427`), operator construction**: bounded linear radial homotopy
operator `S : L^p((-r, r), ⋀^1) →L[ℝ] L^q((-r, r), ⋀^0)` for all `1 ≤ p, q ≤ ∞`. -/
@[nolint defsWithUnderscore]
def radialHomotopyIntervalLp (r : ℝ) (hr : 0 < r) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    FormLp (EuclideanSpace ℝ (Fin 1)) (ball 0 r) 1 p →L[ℝ]
      FormLp (EuclideanSpace ℝ (Fin 1)) (ball 0 r) 0 q := (radialHomotopyIntervalOp r hr p q).1

theorem coeFn_radialHomotopyIntervalLp (r : ℝ) (hr : 0 < r) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (ω : FormLp (EuclideanSpace ℝ (Fin 1)) (ball 0 r) 1 p) :
    ((radialHomotopyIntervalLp r hr p q ω :
        FormLp (EuclideanSpace ℝ (Fin 1)) (ball 0 r) 0 q) :
        EuclideanSpace ℝ (Fin 1) → ⋀[ℝ]^0 (EuclideanSpace ℝ (Fin 1))) =ᵐ[
      volume.restrict (ball 0 r)] radialHomotopyRaw 0 ω := (radialHomotopyIntervalOp r hr p q).2.1 ω

/-- **Repaired Theorem 2.1 (`GKP2025.tex:427`)**: sharp `L^p → L^q` norm estimate on `(-r, r)` for
all `1 ≤ p, q ≤ ∞`: `‖Sω‖_{L^q} ≤ (2 r) ^ (1 + 1/q - 1/p) ‖ω‖_{L^p}`. -/
theorem norm_radialHomotopyIntervalLp_le (r : ℝ) (hr : 0 < r) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (ω : FormLp (EuclideanSpace ℝ (Fin 1)) (ball 0 r) 1 p) :
    ‖radialHomotopyIntervalLp r hr p q ω‖ ≤
      (2 * r) ^ (1 + (q⁻¹).toReal - (p⁻¹).toReal) * ‖ω‖ := (radialHomotopyIntervalOp r hr p q).2.2 ω

/-- **Theorem 2.1 (`GKP2025.tex:427`), diagonal case `p = q`**:
`‖Sω‖_{L^p(-r, r)} ≤ 2 r ‖ω‖_{L^p(-r, r)}` for every `1 ≤ p ≤ ∞`. -/
theorem norm_radialHomotopyIntervalLp_same_le (r : ℝ) (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ω : FormLp (EuclideanSpace ℝ (Fin 1)) (ball 0 r) 1 p) :
    ‖radialHomotopyIntervalLp r hr p p ω‖ ≤ (2 * r) * ‖ω‖ := by
  simpa using norm_radialHomotopyIntervalLp_le r hr p p ω

/-- Counterexample to the literal `2 r` constant in Theorem 2.1 (`GKP2025.tex:427`) for large `r`
and `q < p`: at `r = 10, p = 2, q = 1`, `ω = dx` satisfies `‖Sω‖_{L^1} = 100 > 20 √20`. -/
theorem counterexample_interv_large_r :
    ∃ ω : FormLp (EuclideanSpace ℝ (Fin 1)) (ball 0 (10 : ℝ)) 1 2,
      2 * (10 : ℝ) * ‖ω‖ < ‖radialHomotopyIntervalLp 10 (by norm_num) 2 1 ω‖ := by
  let E₁ := EuclideanSpace ℝ (Fin 1); have _ := isFiniteMeasure_ball (E := E₁) 10
  let α : ⋀[ℝ]^1 E₁ := exteriorPower.ιMulti ℝ 1 (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (1 : ℝ))
  have hmem : MemLp (fun _ : E₁ ↦ α) 2 (volume.restrict (ball (0 : E₁) 10)) := memLp_const α
  let ω : FormLp E₁ (ball 0 10) 1 2 := hmem.toLp _; refine ⟨ω, ?_⟩
  have hω_sq : ‖ω‖ ^ 2 = 20 := by
    rw [norm_sq_const_single_L2 (0 : Fin 1) (by norm_num : (0 : ℝ) < 10) hmem, Measure.real,
      volume_ball_fin1, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hS_norm : ‖radialHomotopyIntervalLp 10 (by norm_num) 2 1 ω‖ = 100 := by
    rw [norm_one_eq_integral_norm
        (euclideanFin1Equiv.continuous.smul continuous_const).aestronglyMeasurable
        ((coeFn_radialHomotopyIntervalLp 10 (by norm_num) 2 1 ω).trans
          (radialHomotopyRaw_ae_const_single (0 : Fin 1) (by norm_num) hmem.coeFn_toLp)),
      setIntegral_congr_fun measurableSet_ball fun x _ ↦ by
        rw [Pi.smul_apply', norm_smul, euclideanFin1Equiv.norm_map, norm_unitZeroForm, mul_one,
          ← Real.rpow_one ‖x‖]]
    have h := integral_norm_rpow_ball (E := E₁) (mu := volume) (s := 1) (by simp [E₁])
      (by norm_num : (0 : ℝ) ≤ 10)
    rw [show finrank ℝ E₁ = 1 by simp [E₁], Measure.real, volume_ball_fin1,
      ENNReal.toReal_ofReal (by norm_num)] at h; rw [h]; norm_num
  rw [hS_norm]; nlinarith [norm_nonneg ω]

/-- Counterexample to the literal `2 r` constant in Theorem 2.1 (`GKP2025.tex:427`) for small `r`
and `p < q`: at `r = 1/16, p = 1, q = 2`, `ω = 1_{(0, 1/64)} dx` satisfies
`‖Sω‖_{L^2} ≥ √3 / 512 > 1 / 512 = 2 r ‖ω‖_{L^1}`. -/
theorem counterexample_interv_small_r :
    ∃ ω : FormLp (EuclideanSpace ℝ (Fin 1)) (ball 0 (1 / 16 : ℝ)) 1 1,
      2 * (1 / 16 : ℝ) * ‖ω‖ < ‖radialHomotopyIntervalLp (1 / 16) (by norm_num) 1 2 ω‖ := by
  let E₁ := EuclideanSpace ℝ (Fin 1); have _ := isFiniteMeasure_ball (E := E₁) (1 / 16)
  let pre (a b : ℝ) : Set E₁ := euclideanFin1Equiv ⁻¹' Ioo a b
  have hpre_m (a b : ℝ) : MeasurableSet (pre a b) :=
    measurableSet_Ioo.preimage euclideanFin1Equiv.continuous.measurable
  have hpre_sub {a b : ℝ} (ha : -1 / 16 ≤ a) (hb : b ≤ 1 / 16) :
      pre a b ⊆ ball (0 : E₁) (1 / 16) := fun _ hx ↦ by
    rw [← euclideanFin1Equiv_preimage_Ioo]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let A : Set E₁ := pre 0 (1 / 64); let J : Set E₁ := pre (1 / 64) (1 / 16)
  let α : ⋀[ℝ]^1 E₁ := exteriorPower.ιMulti ℝ 1 (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (1 : ℝ))
  have hα : ‖α‖ = 1 := (norm_ιMulti_one _).trans ((EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0)
  let f : E₁ → ⋀[ℝ]^1 E₁ := A.indicator (fun _ ↦ α)
  have hf_mem : MemLp f 1 (volume.restrict (ball (0 : E₁) (1 / 16))) :=
    (memLp_const α).indicator (hpre_m _ _).nullMeasurableSet
  let ω : FormLp E₁ (ball 0 (1 / 16)) 1 1 := hf_mem.toLp _; refine ⟨ω, ?_⟩
  have hω_norm : ‖ω‖ = 1 / 64 := by
    rw [Lp.norm_def, eLpNorm_congr_ae hf_mem.coeFn_toLp,
      eLpNorm_one_eq_lintegral_eNorm hf_mem.aestronglyMeasurable,
      show (fun x : E₁ ↦ ‖f x‖ₑ) = A.indicator 1 from funext fun x ↦ by
        by_cases hx : x ∈ A <;> simp [f, hx, ← ofReal_norm, hα],
      lintegral_indicator_one (hpre_m _ _), Measure.restrict_apply (hpre_m _ _),
      inter_eq_left.mpr (hpre_sub (by norm_num) (by norm_num)), volume_fin1_Ioo, sub_zero,
      ENNReal.toReal_ofReal (by norm_num)]
  let Sω := radialHomotopyIntervalLp (1 / 16) (by norm_num) 1 2 ω
  have hJ_sub : J ⊆ ball (0 : E₁) (1 / 16) := hpre_sub (by norm_num) le_rfl
  have hS_on_J : ∀ᵐ x ∂volume.restrict J, ‖(Sω : E₁ → ⋀[ℝ]^0 E₁) x‖ₑ = ENNReal.ofReal (1 / 64) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJ_sub
        (coeFn_radialHomotopyIntervalLp (1 / 16) (by norm_num) 1 2 ω),
      ae_restrict_of_ae_restrict_of_subset hJ_sub (Measure.ae_ae_of_ae_prod
        (QuasiMeasurePreserving.ae (quasiMeasurePreserving_smul_ball (E := E₁)
          (by norm_num : (0 : ℝ) < 1 / 16)) hf_mem.coeFn_toLp)), ae_restrict_mem (hpre_m _ _)]
      with x hxS hray hxJ
    have hu_pos : (0 : ℝ) < euclideanFin1Equiv x := by linarith [hxJ.1]
    have hval : radialHomotopyRaw 0 ω x = (1 / 64 : ℝ) • unitZeroForm E₁ := by
      rw [radialHomotopyRaw_eq_setIntegral_Ioo,
        show ∫ t in Ioo (0 : ℝ) 1, t ^ 0 • interiorContract x 0 (ω (t • x)) =
          ∫ t in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) ((1 / 64 : ℝ) / euclideanFin1Equiv x)).indicator
              (fun _ ↦ euclideanFin1Equiv x • unitZeroForm E₁) t from integral_congr_ae <| by
          filter_upwards [hray, ae_restrict_mem measurableSet_Ioo] with t ht _
          rw [pow_zero, one_smul, ht]
          have hiff : t • x ∈ A ↔ t ∈ Ioo (0 : ℝ) ((1 / 64 : ℝ) / euclideanFin1Equiv x) := by
            change t * euclideanFin1Equiv x ∈ Ioo (0 : ℝ) (1 / 64) ↔ _
            simp only [mem_Ioo, lt_div_iff₀ hu_pos, mul_pos_iff_of_pos_right hu_pos]
          dsimp only [f]
          by_cases htm : t ∈ Ioo (0 : ℝ) ((1 / 64 : ℝ) / euclideanFin1Equiv x)
          · rw [indicator_of_mem htm, indicator_of_mem (hiff.mpr htm),
              interiorContract_ιMulti_one, EuclideanSpace.inner_single_left]; simp; rfl
          · rw [indicator_of_notMem htm, indicator_of_notMem (mt hiff.mp htm), map_zero],
        setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_right ((div_lt_one hu_pos).mpr hxJ.1).le),
        setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (by positivity), smul_smul]; congr 1; field_simp [hu_pos.ne']
    rw [hxS, hval, ← ofReal_norm, norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitZeroForm,
      mul_one]
  have hS_lower : Real.sqrt 3 / 512 ≤ ‖Sω‖ := by
    have hto := ENNReal.toReal_mono (Lp.eLpNorm_ne_top Sω) <|
      (show ENNReal.ofReal (Real.sqrt 3 / 512) ≤
          eLpNorm (Sω : E₁ → ⋀[ℝ]^0 E₁) 2 (volume.restrict J) by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
          ((Lp.aestronglyMeasurable Sω).mono_measure (Measure.restrict_mono hJ_sub le_rfl)),
          lintegral_congr_ae (hS_on_J.mono fun _ hx ↦ by rw [hx]), setLIntegral_const,
          volume_fin1_Ioo, ENNReal.toReal_ofNat,
          ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 64),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.sqrt_eq_rpow, show (1 / 64 : ℝ) ^ (2 : ℝ) * (1 / 16 - 1 / 64) =
            (Real.sqrt 3 / 512) ^ 2 from by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num,
          Real.sqrt_sq (by positivity)]).trans
        (eLpNorm_mono_measure _ (Measure.restrict_mono hJ_sub le_rfl))
    rwa [ENNReal.toReal_ofReal (by positivity), ← Lp.norm_def] at hto
  dsimp only [Sω] at hS_lower; rw [hω_norm]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

end TheoremInterval

/-! ### Theorem 2.2 (`GKP2025.tex:489`): Higher-Degree Forms on Open Balls in `ℝ^n` -/

section TheoremBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private lemma radial_ball_lintegral_le {r : ℝ} (hr : 0 < r) {m : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) (hp : 0 < p.toReal * (m : ℝ) - (finrank ℝ E : ℝ) + 1)
    {ω : E → ⋀[ℝ]^(m + 1) E} (hω : AEStronglyMeasurable ω (volume.restrict (ball 0 r))) :
    ∫⁻ x in ball (0 : E) r, (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ m) * ‖ω (t • x)‖ₑ) ^
        p.toReal ≤
      ENNReal.ofReal (1 / (p.toReal * (m : ℝ) - (finrank ℝ E : ℝ) + 1)) *
        ∫⁻ v in ball (0 : E) r, ‖ω v‖ₑ ^ p.toReal := by
  have hp_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_ge1
  set n : ℕ := finrank ℝ E; set q : ℝ := p.toReal
  have hprod_m : AEMeasurable (fun p : E × ℝ ↦ ENNReal.ofReal (p.2 ^ m) * ‖ω (p.2 • p.1)‖ₑ)
      ((volume.restrict (ball (0 : E) r)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    ((by fun_prop : Measurable fun p : E × ℝ ↦ ENNReal.ofReal (p.2 ^ m)).aemeasurable).mul
      (hω.comp_quasiMeasurePreserving (quasiMeasurePreserving_smul_ball hr)).eNorm
  calc ∫⁻ x in ball (0 : E) r, (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ m) * ‖ω (t • x)‖ₑ) ^ q
      ≤ ∫⁻ x in ball (0 : E) r, ∫⁻ t in Ioo (0 : ℝ) 1,
          (ENNReal.ofReal (t ^ m) * ‖ω (t • x)‖ₑ) ^ q :=
        lintegral_mono_ae (hprod_m.aestronglyMeasurable.prodMk_left.mono fun _ hx ↦
          lintegral_Ioo_rpow_le hx.aemeasurable hp_ge1)
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x in ball (0 : E) r,
          (ENNReal.ofReal (t ^ m) * ‖ω (t • x)‖ₑ) ^ q :=
        lintegral_lintegral_swap (hprod_m.pow_const q)
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (t ^ (q * (m : ℝ) - (n : ℝ))) * ∫⁻ v in ball (0 : E) r, ‖ω v‖ₑ ^ q := by
        refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t ht ↦ ?_)
        rw [show ∫⁻ x in ball (0 : E) r, (ENNReal.ofReal (t ^ m) * ‖ω (t • x)‖ₑ) ^ q =
            ENNReal.ofReal ((t ^ m) ^ q) * ∫⁻ x in ball (0 : E) r, ‖ω (t • x)‖ₑ ^ q from by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact lintegral_congr fun _ ↦ by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
                  ENNReal.ofReal_rpow_of_nonneg (pow_nonneg ht.1.le m) hp_pos.le],
          setLIntegral_ball_comp_smul (fun v ↦ ‖ω v‖ₑ ^ q) ht.1, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg ht.1.le m) q),
          show (t ^ m) ^ q * t ^ (-(n : ℝ)) = t ^ (q * (m : ℝ) - (n : ℝ)) from by
            rw [← Real.rpow_natCast t m, ← Real.rpow_mul ht.1.le, ← Real.rpow_add ht.1]
            congr 1; ring]
        exact mul_le_mul_of_nonneg_left
          (lintegral_mono_set (ball_subset_ball (by nlinarith [ht.2, hr]))) bot_le
    _ = ENNReal.ofReal (1 / (q * (m : ℝ) - (n : ℝ) + 1)) * ∫⁻ v in ball (0 : E) r, ‖ω v‖ₑ ^ q := by
        rw [lintegral_mul_const'' _ (by fun_prop : Measurable fun t : ℝ ↦
          ENNReal.ofReal (t ^ (q * (m : ℝ) - (n : ℝ)))).aemeasurable,
          setLIntegral_Ioo_rpow zero_lt_one (by linarith), Real.one_rpow]
private lemma eLpNorm_radialHomotopyRaw_ball_le {r : ℝ} (hr : 0 < r) {m : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) (hp : 0 < p.toReal * (m : ℝ) - (finrank ℝ E : ℝ) + 1)
    {ω : E → ⋀[ℝ]^(m + 1) E} (hω : AEStronglyMeasurable ω (volume.restrict (ball 0 r))) :
    eLpNorm (radialHomotopyRaw m ω) p (volume.restrict (ball 0 r)) ≤
      ENNReal.ofReal (r / (p.toReal * (m : ℝ) - (finrank ℝ E : ℝ) + 1) ^ (1 / p.toReal)) *
        eLpNorm ω p (volume.restrict (ball 0 r)) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
  have hlin := ENNReal.rpow_le_rpow (radial_ball_lintegral_le hr hp1 hp_top hp hω)
    (by positivity : 0 ≤ 1 / p.toReal)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (one_div_pos.mpr hp),
    Real.div_rpow zero_le_one hp.le, Real.one_rpow] at hlin
  simpa only [mul_one_div] using eLpNorm_radialHomotopyRaw_le_of_lintegral hr hp1 hp_top hω hlin
private lemma ae_integrable_radial_ball {r : ℝ} (hr : 0 < r) {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp : 0 < p.toReal * (m : ℝ) - (finrank ℝ E : ℝ) + 1)
    (ω : FormLp E (ball 0 r) (m + 1) p) :
    ∀ᵐ x ∂volume.restrict (ball 0 r),
      IntegrableOn (fun t : ℝ ↦ t ^ m • interiorContract x m (ω (t • x))) (Ioo 0 1) volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hω_lt := Lp.eLpNorm_lt_top ω
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable ω),
    ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp_pos)] at hω_lt
  exact ae_integrable_radial_of_lintegral_lt_top hr hp_pos (Lp.aestronglyMeasurable ω)
    ((radial_ball_lintegral_le hr Fact.out hp_top hp (Lp.aestronglyMeasurable ω)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω_lt))
private def radialHomotopyBallOp (r : ℝ) (hr : 0 < r) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp : 0 < p.toReal * (m : ℝ) - (finrank ℝ E : ℝ) + 1) :=
  mkRadialHomotopyCLM hr (div_nonneg hr.le (Real.rpow_nonneg hp.le _))
    (fun ω ↦ ⟨eLpNorm_radialHomotopyRaw_ball_le hr Fact.out hp_top hp (Lp.aestronglyMeasurable ω),
      ae_integrable_radial_ball hr hp_top hp ω⟩)

/-- **Theorem 2.2 (`GKP2025.tex:489`), operator construction**: for `r > 0`, `1 ≤ p < ∞`, and
`p.toReal * m - n + 1 > 0`, `S : FormLp E (ball 0 r) (m + 1) p →L[ℝ] FormLp E (ball 0 r) m p`. -/
@[nolint defsWithUnderscore]
def radialHomotopyBallLp (r : ℝ) (hr : 0 < r) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hp : 0 < p.toReal * (m : ℝ) - (Module.finrank ℝ E : ℝ) + 1) :
    FormLp E (ball 0 r) (m + 1) p →L[ℝ] FormLp E (ball 0 r) m p :=
  (radialHomotopyBallOp r hr m p hp_top hp).1

theorem coeFn_radialHomotopyBallLp (r : ℝ) (hr : 0 < r) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp : 0 < p.toReal * (m : ℝ) - (Module.finrank ℝ E : ℝ) + 1)
    (ω : FormLp E (ball 0 r) (m + 1) p) :
    ((radialHomotopyBallLp r hr m p hp_top hp ω : FormLp E (ball 0 r) m p) : E → ⋀[ℝ]^m E) =ᵐ[
      volume.restrict (ball 0 r)] radialHomotopyRaw m ω :=
  (radialHomotopyBallOp r hr m p hp_top hp).2.1 ω

/-- **Theorem 2.2 (`GKP2025.tex:489`), sharp bound**:
`‖Sω‖_{L^p(B(r))} ≤ (r / (p m - n + 1)^(1/p)) ‖ω‖_{L^p(B(r))}`. -/
theorem norm_radialHomotopyBallLp_le_sharp (r : ℝ) (hr : 0 < r) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp : 0 < p.toReal * (m : ℝ) - (Module.finrank ℝ E : ℝ) + 1)
    (ω : FormLp E (ball 0 r) (m + 1) p) :
    ‖radialHomotopyBallLp r hr m p hp_top hp ω‖ ≤
      (r / (p.toReal * (m : ℝ) - (Module.finrank ℝ E : ℝ) + 1) ^ (1 / p.toReal)) * ‖ω‖ :=
  (radialHomotopyBallOp r hr m p hp_top hp).2.2 ω

/-- **Theorem 2.2 (`GKP2025.tex:489`), paper bound**:
`‖Sω‖_{L^p(B(r))} ≤ (r √(n choose (m + 1)) / (p m - n + 1)^(1/p)) ‖ω‖_{L^p(B(r))}`. -/
theorem norm_radialHomotopyBallLp_le (r : ℝ) (hr : 0 < r) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp : 0 < p.toReal * (m : ℝ) - (Module.finrank ℝ E : ℝ) + 1)
    (ω : FormLp E (ball 0 r) (m + 1) p) :
    ‖radialHomotopyBallLp r hr m p hp_top hp ω‖ ≤
      (r * Real.sqrt ((Module.finrank ℝ E).choose (m + 1)) /
        (p.toReal * (m : ℝ) - (Module.finrank ℝ E : ℝ) + 1) ^ (1 / p.toReal)) * ‖ω‖ := by
  rcases lt_or_ge (finrank ℝ E) (m + 1) with hlt | hle
  · have hω0 : ω = 0 := Lp.ext <| (Lp.coeFn_zero _ _ _).mono fun x hx ↦ by
      rw [hx, Pi.zero_apply]; exact exteriorPower_eq_zero_of_finrank_lt hlt (ω x)
    subst hω0; simp
  · have hr1 : r ≤ r * Real.sqrt ((finrank ℝ E).choose (m + 1)) := le_mul_of_one_le_right hr.le <|
      by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.choose_pos hle)
    exact (norm_radialHomotopyBallLp_le_sharp r hr m p hp_top hp ω).trans (by gcongr)

/-- **Distributional right-inverse property for Theorem 2.2**: for every closed `(m + 1)`-form
`ω ∈ Z^{m+1}_p(B(r))`, `d(Sω) = ω` distributionally on `B(r)`. -/
theorem hasDistributionalExtDerivOn_radialHomotopyBallLp {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) (r : ℝ) (hr : 0 < r) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp : 0 < p.toReal * (m : ℝ) - (Module.finrank ℝ E : ℝ) + 1)
    {ω : FormLp E (ball 0 r) (m + 1) p}
    (hω : ω ∈ ClosedFormLp E o ⟨ball 0 r, isOpen_ball⟩ (m + 1) p) :
    HasDistributionalExtDerivOn o ⟨ball 0 r, isOpen_ball⟩
      (radialHomotopyBallLp r hr m p hp_top hp ω) ω :=
  hasDistributionalExtDerivOn_radialHomotopy_of_closed hdim
    (C := r / (p.toReal * (m : ℝ) - (finrank ℝ E : ℝ) + 1) ^ (1 / p.toReal)) o hr hp_top
    (fun _ hr' hr'_le _ hα ↦
      (eLpNorm_radialHomotopyRaw_ball_le hr' Fact.out hp_top hp hα).trans (by gcongr))
    hω (ae_integrable_radial_ball hr hp_top hp ω) (coeFn_radialHomotopyBallLp r hr m p hp_top hp ω)

/-- **Theorem 2.2 (`GKP2025.tex:489`), degree-`k` (`k ≥ 2`) formulation**:
`S : FormLp E (ball 0 r) k p →L[ℝ] FormLp E (ball 0 r) (k - 1) p` for `p > (n - 1) / (k - 1)`. -/
@[expose, nolint defsWithUnderscore]
def radialHomotopyBallLpOfTwoLe (r : ℝ) (hr : 0 < r) {k : ℕ} (hk : 2 ≤ k) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hp : ((Module.finrank ℝ E : ℝ) - 1) / ((k : ℝ) - 1) < p.toReal) :
    FormLp E (ball 0 r) k p →L[ℝ] FormLp E (ball 0 r) (k - 1) p :=
  match k, hk, hp with
  | m + 1, _, hp => radialHomotopyBallLp r hr m p hp_top (by
      have hm : (0 : ℝ) < (m : ℝ) := by positivity [show 1 ≤ m by omega]
      rw [show (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) by push_cast; ring, div_lt_iff₀ hm] at hp
      linarith)

/-- **Theorem 2.2 (`GKP2025.tex:489`), verbatim bound in degree `k ≥ 2`**:
`‖Sω‖_{L^p(B(r))} ≤ (r √(n choose k) / (p (k - 1) - n + 1)^(1/p)) ‖ω‖_{L^p(B(r))}`. -/
theorem norm_radialHomotopyBallLpOfTwoLe_le (r : ℝ) (hr : 0 < r) {k : ℕ} (hk : 2 ≤ k)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hp : ((Module.finrank ℝ E : ℝ) - 1) / ((k : ℝ) - 1) < p.toReal)
    (ω : FormLp E (ball 0 r) k p) :
    ‖radialHomotopyBallLpOfTwoLe r hr hk p hp_top hp ω‖ ≤
      (r * Real.sqrt ((Module.finrank ℝ E).choose k) /
        (p.toReal * ((k : ℝ) - 1) - (Module.finrank ℝ E : ℝ) + 1) ^ (1 / p.toReal)) * ‖ω‖ := by
  match k, hk, hp, ω with
  | m + 1, _, hp, ω => simpa only [radialHomotopyBallLpOfTwoLe,
      show (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) by push_cast; ring] using
      norm_radialHomotopyBallLp_le r hr m p hp_top _ ω

end TheoremBall

/-! ### Remark 1: One-Forms on Open Balls, Repaired Bounds, and Counterexamples -/

section RemarkOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private lemma radial_oneForm_minkowski_le {r : ℝ} (hr : 0 < r) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_top : p ≠ ∞) (hp : (finrank ℝ E : ℝ) < p.toReal) {ω : E → ⋀[ℝ]^1 E}
    (hω : AEStronglyMeasurable ω (volume.restrict (ball 0 r))) :
    (∫⁻ x in ball (0 : E) r, (∫⁻ t in Ioo (0 : ℝ) 1, ‖ω (t • x)‖ₑ) ^ p.toReal) ^ (1 / p.toReal) ≤
      ENNReal.ofReal (p.toReal / (p.toReal - (finrank ℝ E : ℝ))) *
        (∫⁻ v in ball (0 : E) r, ‖ω v‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_ge1
  set n : ℕ := finrank ℝ E; set q : ℝ := p.toReal; have hnq : (n : ℝ) < q := hp
  calc (∫⁻ x in ball (0 : E) r, (∫⁻ t in Ioo (0 : ℝ) 1, ‖ω (t • x)‖ₑ) ^ q) ^ (1 / q)
      ≤ ∫⁻ t in Ioo (0 : ℝ) 1, (∫⁻ x in ball (0 : E) r, ‖ω (t • x)‖ₑ ^ q) ^ (1 / q) :=
        lintegral_Lp_lintegral_le (f := fun x t ↦ ‖ω (t • x)‖ₑ)
          (hω.comp_quasiMeasurePreserving (quasiMeasurePreserving_smul_ball hr)).eNorm hp_ge1
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (t ^ (-(n : ℝ) / q)) * (∫⁻ v in ball (0 : E) r, ‖ω v‖ₑ ^ q) ^ (1 / q) := by
        refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t ht ↦ ?_)
        rw [setLIntegral_ball_comp_smul (fun v ↦ ‖ω v‖ₑ ^ q) ht.1,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht.1.le _) (by positivity),
          ← Real.rpow_mul ht.1.le, mul_one_div]
        exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow
          (lintegral_mono_set (ball_subset_ball (by nlinarith [ht.2, hr]))) (by positivity)) bot_le
    _ = ENNReal.ofReal (q / (q - (n : ℝ))) * (∫⁻ v in ball (0 : E) r, ‖ω v‖ₑ ^ q) ^ (1 / q) := by
        rw [lintegral_mul_const'' _ (by fun_prop : Measurable fun t : ℝ ↦
            ENNReal.ofReal (t ^ (-(n : ℝ) / q))).aemeasurable,
          setLIntegral_Ioo_rpow zero_lt_one (by rw [lt_div_iff₀ hp_pos]; linarith), Real.one_rpow]
        congr 2; rw [one_div, inv_eq_iff_eq_inv, inv_div]; field_simp [hp_pos.ne']; ring
private lemma eLpNorm_radialHomotopyRaw_oneForm_le {r : ℝ} (hr : 0 < r) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_top : p ≠ ∞) (hp : (finrank ℝ E : ℝ) < p.toReal) {ω : E → ⋀[ℝ]^1 E}
    (hω : AEStronglyMeasurable ω (volume.restrict (ball 0 r))) :
    eLpNorm (radialHomotopyRaw 0 ω) p (volume.restrict (ball 0 r)) ≤
      ENNReal.ofReal (p.toReal * r / (p.toReal - (finrank ℝ E : ℝ))) *
        eLpNorm ω p (volume.restrict (ball 0 r)) := by
  refine (eLpNorm_radialHomotopyRaw_le_of_lintegral
      (C := p.toReal / (p.toReal - (finrank ℝ E : ℝ))) hr hp1 hp_top hω ?_).trans_eq
    (by congr 2; ring)
  simpa only [pow_zero, ENNReal.ofReal_one, one_mul] using
    radial_oneForm_minkowski_le hr hp1 hp_top hp hω
private lemma ae_integrable_radial_oneForm {r : ℝ} (hr : 0 < r) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp : (finrank ℝ E : ℝ) < p.toReal) (ω : FormLp E (ball 0 r) 1 p) :
    ∀ᵐ x ∂volume.restrict (ball 0 r),
      IntegrableOn (fun t : ℝ ↦ t ^ 0 • interiorContract x 0 (ω (t • x))) (Ioo 0 1) volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hω_lt := Lp.eLpNorm_lt_top ω
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable ω)] at hω_lt
  refine ae_integrable_radial_of_lintegral_lt_top hr hp_pos (Lp.aestronglyMeasurable ω) ?_
  simp only [pow_zero, ENNReal.ofReal_one, one_mul]
  exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp_pos)).mp
    ((radial_oneForm_minkowski_le hr Fact.out hp_top hp (Lp.aestronglyMeasurable ω)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω_lt))
private def radialHomotopyBallOneFormOp (r : ℝ) (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp : (finrank ℝ E : ℝ) < p.toReal) :=
  mkRadialHomotopyCLM hr (div_nonneg (mul_nonneg ENNReal.toReal_nonneg hr.le) (by linarith))
    (fun ω ↦ ⟨eLpNorm_radialHomotopyRaw_oneForm_le hr Fact.out hp_top hp
      (Lp.aestronglyMeasurable ω), ae_integrable_radial_oneForm hr hp_top hp ω⟩)

/-- **Repaired Remark 1 (operator construction)**: for `r > 0` and `n < p < ∞`,
`S : FormLp E (ball 0 r) 1 p →L[ℝ] FormLp E (ball 0 r) 0 p`. -/
@[nolint defsWithUnderscore]
def radialHomotopyBallOneFormLp (r : ℝ) (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hp : (Module.finrank ℝ E : ℝ) < p.toReal) :
    FormLp E (ball 0 r) 1 p →L[ℝ] FormLp E (ball 0 r) 0 p :=
  (radialHomotopyBallOneFormOp r hr p hp_top hp).1

theorem coeFn_radialHomotopyBallOneFormLp (r : ℝ) (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp : (Module.finrank ℝ E : ℝ) < p.toReal) (ω : FormLp E (ball 0 r) 1 p) :
    ((radialHomotopyBallOneFormLp r hr p hp_top hp ω : FormLp E (ball 0 r) 0 p) : E → ⋀[ℝ]^0 E)
      =ᵐ[volume.restrict (ball 0 r)] radialHomotopyRaw 0 ω :=
  (radialHomotopyBallOneFormOp r hr p hp_top hp).2.1 ω

/-- **Repaired Remark 1 (norm bound)**: for `n < p < ∞`,
`‖Sω‖_{L^p(B(r))} ≤ (p r / (p - n)) ‖ω‖_{L^p(B(r))}`. -/
theorem norm_radialHomotopyBallOneFormLp_le (r : ℝ) (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp : (Module.finrank ℝ E : ℝ) < p.toReal) (ω : FormLp E (ball 0 r) 1 p) :
    ‖radialHomotopyBallOneFormLp r hr p hp_top hp ω‖ ≤
      (p.toReal * r / (p.toReal - (Module.finrank ℝ E : ℝ))) * ‖ω‖ :=
  (radialHomotopyBallOneFormOp r hr p hp_top hp).2.2 ω

/-- **Distributional right-inverse property for Repaired Remark 1**: for every closed `1`-form
`ω ∈ Z^1_p(B(r))` with `n < p < ∞`, `d(Sω) = ω` distributionally on `B(r)`. -/
theorem hasDistributionalExtDerivOn_radialHomotopyBallOneFormLp {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (o : Orientation ℝ E (Fin n)) (r : ℝ) (hr : 0 < r) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp : (Module.finrank ℝ E : ℝ) < p.toReal)
    {ω : FormLp E (ball 0 r) 1 p} (hω : ω ∈ ClosedFormLp E o ⟨ball 0 r, isOpen_ball⟩ 1 p) :
    HasDistributionalExtDerivOn o ⟨ball 0 r, isOpen_ball⟩
      (radialHomotopyBallOneFormLp r hr p hp_top hp ω) ω :=
  hasDistributionalExtDerivOn_radialHomotopy_of_closed hdim
    (C := p.toReal * r / (p.toReal - (finrank ℝ E : ℝ))) o hr hp_top
    (fun _ hr' hr'_le _ hα ↦ (eLpNorm_radialHomotopyRaw_oneForm_le hr' Fact.out hp_top hp hα).trans
      (by
        have hsub : 0 < p.toReal - (finrank ℝ E : ℝ) := by linarith
        gcongr))
    hω (ae_integrable_radial_oneForm hr hp_top hp ω)
    (coeFn_radialHomotopyBallOneFormLp r hr p hp_top hp ω)
private lemma radial_dim1_lintegral_le {r q : ℝ} (hr : 0 < r) (hq1 : 1 ≤ q)
    {ω : EuclideanSpace ℝ (Fin 1) → ⋀[ℝ]^1 (EuclideanSpace ℝ (Fin 1))}
    (hω : AEStronglyMeasurable ω (volume.restrict (ball 0 r))) :
    ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin 1)) r, ‖radialHomotopyRaw 0 ω x‖ₑ ^ q ≤
      ENNReal.ofReal (r ^ q / q) * ∫⁻ v in ball (0 : EuclideanSpace ℝ (Fin 1)) r, ‖ω v‖ₑ ^ q := by
  have hq : 0 < q := zero_lt_one.trans_le hq1
  let h : ℝ → ℝ≥0∞ := fun s ↦ ‖ω (euclideanFin1Equiv.symm s)‖ₑ
  let Φ : ℝ → ℝ≥0∞ :=
    fun u ↦ ENNReal.ofReal (|u| ^ (q - 1)) * ∫⁻ s in Ioo (min 0 u) (max 0 u), h s ^ q
  have hpt : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 1)) r),
      ‖radialHomotopyRaw 0 ω x‖ₑ ^ q ≤ Φ (euclideanFin1Equiv x) := by
    filter_upwards [(hω.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_smul_ball hr)).eNorm.aestronglyMeasurable.prodMk_left] with x hx
    set u : ℝ := euclideanFin1Equiv x
    rcases eq_or_ne u 0 with hu0 | hu_ne
    · simp [show x = 0 from euclideanFin1Equiv.injective (by simpa [u] using hu0),
        ENNReal.zero_rpow_of_pos hq]
    have hnorm : ‖x‖ₑ = ENNReal.ofReal |u| := by
      rw [← ofReal_norm, ← euclideanFin1Equiv.norm_map x, Real.norm_eq_abs]
    have hcomp (t : ℝ) : ‖ω (t • x)‖ₑ = h (u * t) :=
      congrArg (‖ω ·‖ₑ) (euclideanFin1Equiv.injective (by simp [u, mul_comm]))
    refine ((ENNReal.rpow_le_rpow (by simpa [hnorm] using enorm_radialHomotopyRaw_le 0 ω x)
      hq.le).trans_eq (by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hu_ne),
          show |u| ^ q = |u| ^ (q - 1) * |u| by
            rw [← Real.rpow_add_one (abs_ne_zero.mpr hu_ne), sub_add_cancel],
          ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg u) _), mul_assoc])).trans ?_
    dsimp only [Φ]; rw [← lintegral_Ioo_mul_abs_eq (fun s ↦ h s ^ q) hu_ne]
    gcongr; simp_rw [← hcomp]; exact lintegral_Ioo_rpow_le hx.aemeasurable hq1
  have hIoo_ae : (Ioo (-r) 0 ∪ Ioo 0 r : Set ℝ) =ᵐ[volume] Ioo (-r) r := by
    rw [show Ioo (-r) 0 ∪ Ioo 0 r = Ioo (-r) r \ {0} by
      ext s; simp only [mem_union, mem_Ioo, Set.mem_sdiff, mem_singleton_iff]
      exact ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> exact ⟨⟨by linarith, by linarith⟩, by linarith⟩,
        fun ⟨⟨h1, h2⟩, h0⟩ ↦ (lt_or_gt_of_ne h0).imp (⟨h1, ·⟩) (⟨·, h2⟩)⟩]
    exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 0))
  have hpos : ∫⁻ u in Ioo 0 r, Φ u ≤ ENNReal.ofReal (r ^ q / q) * ∫⁻ s in Ioo 0 r, h s ^ q :=
    (setLIntegral_mono_ae' (g := fun u ↦ (∫⁻ s in Ioo 0 r, h s ^ q) * ENNReal.ofReal (u ^ (q - 1)))
      measurableSet_Ioo (ae_of_all _ fun u hu ↦ by
        dsimp only [Φ]; rw [abs_of_pos hu.1, min_eq_left hu.1.le, max_eq_right hu.1.le, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (lintegral_mono_set (Ioo_subset_Ioo_right hu.2.le)) bot_le)).trans_eq (by
      rw [lintegral_const_mul _ (by fun_prop : Measurable fun u : ℝ ↦
        ENNReal.ofReal (u ^ (q - 1))), setLIntegral_Ioo_rpow hr (by linarith), sub_add_cancel,
        mul_comm])
  have hneg : ∫⁻ u in Ioo (-r) 0, Φ u ≤
      ENNReal.ofReal (r ^ q / q) * ∫⁻ s in Ioo (-r) 0, h s ^ q := by
    have hm := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun u : ℝ ↦ ENNReal.ofReal (u ^ (q - 1))) (Ioo 0 r)
    rw [show (fun u : ℝ ↦ -u) ⁻¹' Ioo 0 r = Ioo (-r) 0 by ext; simp] at hm
    exact (setLIntegral_mono_ae'
      (g := fun u ↦ (∫⁻ s in Ioo (-r) 0, h s ^ q) * ENNReal.ofReal ((-u) ^ (q - 1)))
      measurableSet_Ioo (ae_of_all _ fun u hu ↦ by
        dsimp only [Φ]; rw [abs_of_neg hu.2, min_eq_right hu.2.le, max_eq_left hu.2.le, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (lintegral_mono_set (Ioo_subset_Ioo_left hu.1.le)) bot_le)).trans_eq (by
      rw [lintegral_const_mul _ (by fun_prop : Measurable fun u : ℝ ↦
        ENNReal.ofReal ((-u) ^ (q - 1))), hm, setLIntegral_Ioo_rpow hr (by linarith),
        sub_add_cancel, mul_comm])
  have hdisj : Disjoint (Ioo (-r) 0) (Ioo 0 r) :=
    disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  calc ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin 1)) r, ‖radialHomotopyRaw 0 ω x‖ₑ ^ q
      ≤ (∫⁻ u in Ioo (-r) 0, Φ u) + (∫⁻ u in Ioo 0 r, Φ u) := (lintegral_mono_ae hpt).trans_eq (by
        rw [← euclideanFin1Equiv_preimage_Ioo,
          euclideanFin1Equiv.measurePreserving.setLIntegral_comp_preimage_emb
            euclideanFin1Equiv.toHomeomorph.measurableEmbedding Φ (Ioo (-r) r),
          ← setLIntegral_congr hIoo_ae, lintegral_union measurableSet_Ioo hdisj])
    _ ≤ ENNReal.ofReal (r ^ q / q) * ∫⁻ s in Ioo (-r) r, h s ^ q := (add_le_add hneg hpos).trans_eq
        (by rw [← mul_add, ← lintegral_union measurableSet_Ioo hdisj, setLIntegral_congr hIoo_ae])
    _ = ENNReal.ofReal (r ^ q / q) * ∫⁻ v in ball 0 r, ‖ω v‖ₑ ^ q := by
        congr 1; rw [← euclideanFin1Equiv.measurePreserving.setLIntegral_comp_preimage_emb
          euclideanFin1Equiv.toHomeomorph.measurableEmbedding (fun s : ℝ ↦ h s ^ q) (Ioo (-r) r),
          euclideanFin1Equiv_preimage_Ioo]; simp [h]

/-- **Exact `n = 1` case of Remark 1**: for `r > 0` and `1 ≤ p < ∞`,
`‖Sω‖_{L^p(-r, r)} ≤ (r / p^(1/p)) ‖ω‖_{L^p(-r, r)}`. -/
theorem norm_radialHomotopyBallOneForm_dim1_le (r : ℝ) (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (ω : FormLp (EuclideanSpace ℝ (Fin 1)) (ball 0 r) 1 p) :
    ‖radialHomotopyIntervalLp r hr p p ω‖ ≤ (r / p.toReal ^ (1 / p.toReal)) * ‖ω‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_ge1; set q : ℝ := p.toReal
  rw [Lp.norm_def, Lp.norm_def]
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top ω))
    (show eLpNorm (radialHomotopyIntervalLp r hr p p ω : EuclideanSpace ℝ (Fin 1) → _) p
        (volume.restrict (ball 0 r)) ≤ ENNReal.ofReal (r / q ^ (1 / q)) *
          eLpNorm (ω : EuclideanSpace ℝ (Fin 1) → _) p (volume.restrict (ball 0 r)) from by
      rw [eLpNorm_congr_ae (coeFn_radialHomotopyIntervalLp r hr p p ω),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
          (aestronglyMeasurable_radialHomotopyRaw hr (Lp.aestronglyMeasurable ω)),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable ω)]
      exact (ENNReal.rpow_le_rpow (radial_dim1_lintegral_le hr hp_ge1 (Lp.aestronglyMeasurable ω))
        (by positivity)).trans_eq (by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ofReal_rpow_div_one_div hr hp_pos hp_pos]))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto

/-- **Counterexample to Remark 1 (constant `1`-form `dx₁` at `n = 2, p = 2, r = 1/4`)**:
`‖S(dx₁)‖_{L^2(B(1/4))} = (1/8) ‖dx₁‖_{L^2(B(1/4))}`, strictly exceeding Remark 1's bound
`(1/4)^(3/2) √2 / √3 · ‖dx₁‖_{L^2(B(1/4))} = (1/8) √(2/3) ‖dx₁‖_{L^2(B(1/4))}`. -/
theorem counterexample_remark1_const_oneForm :
    ∃ (ω : FormLp (EuclideanSpace ℝ (Fin 2)) (ball 0 (1 / 4 : ℝ)) 1 2)
      (Sω : FormLp (EuclideanSpace ℝ (Fin 2)) (ball 0 (1 / 4 : ℝ)) 0 2),
      (Sω : EuclideanSpace ℝ (Fin 2) → ⋀[ℝ]^0 (EuclideanSpace ℝ (Fin 2))) =ᵐ[
        volume.restrict (ball 0 (1 / 4 : ℝ))] radialHomotopyRaw 0 ω ∧
      ‖Sω‖ = (1 / 8 : ℝ) * ‖ω‖ ∧
      ((1 / 4 : ℝ) ^ (1 + ((2 : ℝ) - 1) / 2) * Real.sqrt 2 /
        ((2 : ℝ) + 2 - 1) ^ (1 / 2 : ℝ)) * ‖ω‖ < ‖Sω‖ := by
  let E₂ := EuclideanSpace ℝ (Fin 2); have _ := isFiniteMeasure_ball (E := E₂) (1 / 4)
  let α : ⋀[ℝ]^1 E₂ := exteriorPower.ιMulti ℝ 1 (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (1 : ℝ))
  have hmem_ω : MemLp (fun _ : E₂ ↦ α) 2 (volume.restrict (ball (0 : E₂) (1 / 4))) := memLp_const α
  let ω : FormLp E₂ (ball 0 (1 / 4)) 1 2 := hmem_ω.toLp _
  have hmem_S := memLp_of_continuous_ball (E := E₂)
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).smul
      (continuous_const : Continuous fun _ : E₂ ↦ unitZeroForm E₂)) (1 / 4) 2
  let Sω : FormLp E₂ (ball 0 (1 / 4)) 0 2 := hmem_S.toLp _
  have hvol_pos := volume_real_ball_pos (E := E₂) (by norm_num : (0 : ℝ) < 1 / 4)
  have hω_sq := norm_sq_const_single_L2 (0 : Fin 2) (by norm_num) hmem_ω
  have hint_c (i : Fin 2) : IntegrableOn (fun x : E₂ ↦ (x i) ^ 2) (ball 0 (1 / 4)) volume :=
    memLp_one_iff_integrable.mp
      (memLp_of_continuous_ball ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).pow 2) (1 / 4) 1)
  have hcoord_val : ∫ x in ball (0 : E₂) (1 / 4), (x 0) ^ 2 =
      (1 / 64 : ℝ) * volume.real (ball (0 : E₂) (1 / 4)) := by
    let swap : E₂ ≃ₗᵢ[ℝ] E₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)
    have hcoord_eq := (swap.measurePreserving.setIntegral_preimage_emb
      swap.toHomeomorph.measurableEmbedding (fun x : E₂ ↦ (x 0) ^ 2) (ball (0 : E₂) (1 / 4))).symm
    rw [show swap ⁻¹' ball (0 : E₂) (1 / 4) = ball (0 : E₂) (1 / 4) by ext x; simp] at hcoord_eq
    simp_rw [show ∀ x : E₂, (swap x).ofLp 0 = x.ofLp 1 from fun _ ↦ rfl] at hcoord_eq
    have hnorm_sq := integral_norm_sub_sq_ball (E := E₂) (mu := volume) (R := 1 / 4) 0
    rw [show finrank ℝ E₂ = 2 by simp [E₂]] at hnorm_sq
    simp only [sub_zero, Nat.cast_ofNat] at hnorm_sq
    have hsum : (∫ x in ball (0 : E₂) (1 / 4), (x 0) ^ 2) +
        (∫ x in ball (0 : E₂) (1 / 4), (x 1) ^ 2) = ∫ x in ball (0 : E₂) (1 / 4), ‖x‖ ^ 2 := by
      rw [← integral_add (hint_c 0) (hint_c 1)]
      exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    linarith
  have hS_sq : ‖Sω‖ ^ 2 = (1 / 64 : ℝ) * volume.real (ball (0 : E₂) (1 / 4)) := by
    rw [Lp.norm_def, eLpNorm_congr_ae hmem_S.coeFn_toLp,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hmem_S.aestronglyMeasurable,
      ENNReal.toReal_ofNat, show ∫⁻ x in ball (0 : E₂) (1 / 4),
        ‖((fun f : E₂ ↦ f 0) • fun _ : E₂ ↦ unitZeroForm E₂) x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x in ball (0 : E₂) (1 / 4), (x 0) ^ 2) from by
          rw [ofReal_integral_eq_lintegral_ofReal (hint_c 0) (ae_of_all _ fun x ↦ sq_nonneg (x 0))]
          exact lintegral_congr fun x ↦ by
            rw [Pi.smul_apply', ← ofReal_norm, norm_smul, Real.norm_eq_abs, norm_unitZeroForm,
              mul_one, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two,
              sq_abs],
      hcoord_val, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  have hS_eq : ‖Sω‖ = (1 / 8 : ℝ) * ‖ω‖ := by
    have : ‖Sω‖ ^ 2 = ((1 / 8 : ℝ) * ‖ω‖) ^ 2 := by rw [mul_pow, hω_sq, hS_sq]; norm_num
    nlinarith [norm_nonneg Sω, norm_nonneg ω]
  refine ⟨ω, Sω, hmem_S.coeFn_toLp.trans
    (radialHomotopyRaw_ae_const_single (0 : Fin 2) (by norm_num) hmem_ω.coeFn_toLp).symm, hS_eq, ?_⟩
  rw [hS_eq]; refine mul_lt_mul_of_pos_right ?_ (by nlinarith [hω_sq ▸ hvol_pos, norm_nonneg ω])
  rw [show (1 / 4 : ℝ) ^ (1 + ((2 : ℝ) - 1) / 2) = 1 / 8 from by
      rw [show (1 + ((2 : ℝ) - 1) / 2) = (3 / 2 : ℝ) by norm_num,
        show (1 / 4 : ℝ) = ((1 / 2 : ℝ) ^ (2 : ℝ)) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num,
    show ((2 : ℝ) + 2 - 1) ^ (1 / 2 : ℝ) = Real.sqrt 3 from by rw [← Real.sqrt_eq_rpow]; norm_num,
    mul_div_assoc]
  have hlt : Real.sqrt 2 / Real.sqrt 3 < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))).mpr
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  linarith

/-- **Counterexample to Remark 1 (`L^1`-unboundedness at `n = 2, p = 1, r = 1`)**:
for every `C : ℝ`, there exists a smooth (`C^∞`) radial `1`-form `ω` on `ball 0 1 ⊂ ℝ²`
with `C * ‖ω‖_{L^1} < ‖Sω‖_{L^1}`. -/
theorem counterexample_remark1_unbounded_l1 :
    ∀ C : ℝ, ∃ (ω_fn : EuclideanSpace ℝ (Fin 2) → ⋀[ℝ]^1 (EuclideanSpace ℝ (Fin 2)))
      (ω : FormLp (EuclideanSpace ℝ (Fin 2)) (ball 0 (1 : ℝ)) 1 1)
      (Sω : FormLp (EuclideanSpace ℝ (Fin 2)) (ball 0 (1 : ℝ)) 0 1),
      ContDiff ℝ (⊤ : ℕ∞) ω_fn ∧
      (ω : EuclideanSpace ℝ (Fin 2) → ⋀[ℝ]^1 (EuclideanSpace ℝ (Fin 2))) =ᵐ[
        volume.restrict (ball 0 (1 : ℝ))] ω_fn ∧
      (Sω : EuclideanSpace ℝ (Fin 2) → ⋀[ℝ]^0 (EuclideanSpace ℝ (Fin 2))) =ᵐ[
        volume.restrict (ball 0 (1 : ℝ))] radialHomotopyRaw 0 ω ∧
      C * ‖ω‖ < ‖Sω‖ := by
  intro C; let E₂ := EuclideanSpace ℝ (Fin 2); let L : ℝ := max (4 * C) 1
  have hL_ge1 : 1 ≤ L := le_max_right _ _; have hL_ge4C : 4 * C ≤ L := le_max_left _ _
  let ε : ℝ := (2 * Real.exp L)⁻¹
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos (inv_pos.mpr (mul_pos two_pos (Real.exp_pos L)))
  have hupd (a b : E₂) : (fun _ : Fin 1 ↦ b) = Function.update (fun _ : Fin 1 ↦ a) 0 b :=
    funext fun i ↦ by fin_cases i; rfl
  let f_vec : E₂ →ₗ[ℝ] ⋀[ℝ]^1 E₂ :=
    { toFun := fun x ↦ exteriorPower.ιMulti ℝ 1 (fun _ : Fin 1 ↦ x)
      map_add' := fun x y ↦ by
        rw [hupd x (x + y), AlternatingMap.map_update_add, ← hupd x x, ← hupd x y]
      map_smul' := fun c x ↦ by
        rw [hupd x (c • x), AlternatingMap.map_update_smul, ← hupd x x, RingHom.id_apply] }
  let ω_fn : E₂ → ⋀[ℝ]^1 E₂ := fun x ↦ (‖x‖ ^ 2 + ε ^ 2)⁻¹ • f_vec x
  have hω_smooth : ContDiff ℝ (⊤ : ℕ∞) ω_fn :=
    (((contDiff_norm_sq ℝ).add contDiff_const).inv fun _ ↦ by positivity).smul
      f_vec.toContinuousLinearMap.contDiff
  have hmem_ω := memLp_of_continuous_ball hω_smooth.continuous 1 1
  let ω : FormLp E₂ (ball 0 1) 1 1 := hmem_ω.toLp _
  let S_fn : E₂ → ⋀[ℝ]^0 E₂ :=
    fun x ↦ ((1 / 2 : ℝ) * Real.log ((‖x‖ ^ 2 + ε ^ 2) / ε ^ 2)) • unitZeroForm E₂
  have hmem_S : MemLp S_fn 1 (volume.restrict (ball (0 : E₂) 1)) := memLp_of_continuous_ball
    (((continuous_const : Continuous fun _ : E₂ ↦ (1 / 2 : ℝ)).mul (Continuous.log
      (((continuous_norm.pow 2).add continuous_const).div_const _) fun x ↦
        div_ne_zero (by positivity : (0 : ℝ) < ‖x‖ ^ 2 + ε ^ 2).ne' hε2_pos.ne')).smul
      (continuous_const : Continuous fun _ : E₂ ↦ unitZeroForm E₂)) 1 1
  let Sω : FormLp E₂ (ball 0 1) 0 1 := hmem_S.toLp _
  have hS_eval (x : E₂) : radialHomotopyRaw 0 ω_fn x = S_fn x := by
    have hcont_int : Continuous fun t : ℝ ↦ t * ‖x‖ ^ 2 / (t ^ 2 * ‖x‖ ^ 2 + ε ^ 2) :=
      (continuous_id.mul continuous_const).div
        (((continuous_pow 2).mul continuous_const).add continuous_const)
        fun t ↦ (by positivity : (0 : ℝ) < t ^ 2 * ‖x‖ ^ 2 + ε ^ 2).ne'
    have hderiv (t : ℝ) : HasDerivAt
        (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (s ^ 2 * ‖x‖ ^ 2 + ε ^ 2))
        (t * ‖x‖ ^ 2 / (t ^ 2 * ‖x‖ ^ 2 + ε ^ 2)) t :=
      (((((hasDerivAt_pow 2 t).mul_const (‖x‖ ^ 2)).add_const (ε ^ 2)).log
        (by positivity : (0 : ℝ) < t ^ 2 * ‖x‖ ^ 2 + ε ^ 2).ne').const_mul
        (1 / 2 : ℝ)).congr_deriv (by rw [div_eq_mul_inv]; ring)
    rw [radialHomotopyRaw, show (fun t : ℝ ↦ t ^ 0 • interiorContract x 0 (ω_fn (t • x))) =
        fun t : ℝ ↦ (t * ‖x‖ ^ 2 / (t ^ 2 * ‖x‖ ^ 2 + ε ^ 2)) • unitZeroForm E₂ from
          funext fun _ ↦ by
            simp only [pow_zero, ω_fn, f_vec, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
              interiorContract_ιMulti_one, smul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
              real_inner_smul_left, real_inner_self_eq_norm_sq]; congr 1; ring,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hderiv t) (hcont_int.intervalIntegrable 0 1)]
    dsimp only [S_fn]; congr 1
    simp only [one_pow, one_mul, zero_pow two_ne_zero, zero_mul, zero_add, ← mul_sub]
    rw [Real.log_div (by positivity : ‖x‖ ^ 2 + ε ^ 2 ≠ 0) hε2_pos.ne']
  have hS_ae : (Sω : E₂ → ⋀[ℝ]^0 E₂) =ᵐ[volume.restrict (ball 0 1)] radialHomotopyRaw 0 ω := by
    filter_upwards [hmem_S.coeFn_toLp, Measure.ae_ae_of_ae_prod (QuasiMeasurePreserving.ae
      (quasiMeasurePreserving_smul_ball (E := E₂) zero_lt_one) hmem_ω.coeFn_toLp)] with x hxS hray
    rw [hxS, ← hS_eval x, radialHomotopyRaw_eq_setIntegral_Ioo,
      radialHomotopyRaw_eq_setIntegral_Ioo]
    exact integral_congr_ae (hray.mono fun _ ht ↦ by dsimp only; rw [ht])
  have hvol_pos := volume_real_ball_pos (E := E₂) zero_lt_one
  have hω_le : ‖ω‖ ≤ 2 * volume.real (ball (0 : E₂) 1) := by
    rw [norm_one_eq_integral_norm hmem_ω.aestronglyMeasurable hmem_ω.coeFn_toLp,
      show 2 * volume.real (ball (0 : E₂) 1) = ∫ x in ball (0 : E₂) 1, ‖x‖ ^ (-1 : ℝ) from by
        have h := integral_norm_rpow_ball (E := E₂) (mu := volume) (s := -1)
          (by simp [E₂]) zero_le_one
        rw [show finrank ℝ E₂ = 2 by simp [E₂]] at h; rw [h]; norm_num]
    refine integral_mono_ae (memLp_one_iff_integrable.mp hmem_ω).norm
      (integrableOn_norm_rpow_ball (E := E₂) (mu := volume) (s := -1) (by simp [E₂])) ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E₂)))] with x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [ω_fn, f_vec, LinearMap.coe_mk, AddHom.coe_mk, norm_smul, norm_ιMulti_one,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ ‖x‖ ^ 2 + ε ^ 2)), Real.rpow_neg_one]
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hx_pos)
      (by linarith [sq_nonneg ε])) hx_pos.le).trans_eq (by field_simp [hx_pos.ne'])
  have hA_vol : volume.real (ball (0 : E₂) 1 \ closedBall (0 : E₂) (1 / 2)) =
      (3 / 4 : ℝ) * volume.real (ball (0 : E₂) 1) := by
    have hsub := closedBall_subset_ball (x := (0 : E₂)) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [Measure.real, Measure.real, measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet
        measure_closedBall_lt_top.ne, ENNReal.toReal_sub_of_le (measure_mono hsub)
        measure_ball_lt_top.ne, EuclideanSpace.volume_closedBall_fin_two,
      EuclideanSpace.volume_ball_fin_two]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
  have hS_ge : (3 / 4 : ℝ) * volume.real (ball (0 : E₂) 1) * L ≤ ‖Sω‖ := by
    rw [norm_one_eq_integral_norm hmem_S.aestronglyMeasurable hmem_S.coeFn_toLp, ← hA_vol,
      ← smul_eq_mul, ← setIntegral_const L]
    refine (setIntegral_mono_on (integrableOn_const (hs :=
        ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne))
        ((memLp_one_iff_integrable.mp hmem_S).norm.mono_measure
          (Measure.restrict_mono sdiff_subset le_rfl))
        (measurableSet_ball.diff measurableSet_closedBall) fun x hx ↦ ?_).trans
      (setIntegral_mono_set (memLp_one_iff_integrable.mp hmem_S).norm
        (ae_of_all _ fun _ ↦ norm_nonneg _) sdiff_subset.eventuallySubset)
    have hx_gt : (1 / 2 : ℝ) < ‖x‖ := not_le.mp ((mem_closedBall_zero_iff).not.mp hx.2)
    have hlog := Real.log_le_log (by positivity : 0 < (Real.exp L) ^ 2) ((show (Real.exp L) ^ 2 =
        (1 / 4 : ℝ) / ε ^ 2 by simp only [ε, inv_pow, div_inv_eq_mul, mul_pow]; ring).trans_le
      (div_le_div_of_nonneg_right (a := 1 / 4) (b := ‖x‖ ^ 2 + ε ^ 2) (c := ε ^ 2)
        (by nlinarith [sq_nonneg ε]) hε2_pos.le))
    rw [Real.log_pow, Real.log_exp] at hlog; simpa only [S_fn, norm_smul, Real.norm_of_nonneg
      (by linarith : 0 ≤ (1 / 2 : ℝ) * Real.log ((‖x‖ ^ 2 + ε ^ 2) / ε ^ 2)), norm_unitZeroForm,
      mul_one] using (by linarith : L ≤ (1 / 2 : ℝ) * Real.log ((‖x‖ ^ 2 + ε ^ 2) / ε ^ 2))
  refine ⟨ω_fn, ω, Sω, hω_smooth, hmem_ω.coeFn_toLp, hS_ae, ?_⟩
  rcases le_or_gt C 0 with hC | hC
  · exact (mul_nonpos_of_nonpos_of_nonneg hC (norm_nonneg ω)).trans_lt
      ((by positivity : 0 < (3 / 4 : ℝ) * volume.real (ball (0 : E₂) 1) * L).trans_le hS_ge)
  · nlinarith [hω_le, hL_ge4C, hvol_pos]

end RemarkOne

end Papers.arxiv_2507_05851
