module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v2), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Moments.ComplexMGF
public import Papers.arxiv_2510_01211.Distributions

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Process.Adapted
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.CharFun
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Moments.ComplexMGF

/-!
# Exponential Tempered Stable Option Pricing Framework

Formalization of Section 4.1 (`sections/4_option_pricing_ts.tex`, lines 14–102) of Agazzotti and
Aguilar (`arXiv:2510.01211v2`) under standard Lean axioms: Esscher tilting and Assumption 2
(`tsCompensator`, `mgf_tsMeasure`, `complexMGF_tsMeasure`, `integrable_and_integral_exp_tsMeasure`,
`mem_interior_integrableExpSet_tsMeasure_one_iff`), asset dynamics, martingale characterization,
digital/European payoffs, and Eq. (4.6). Appendix D (change of numéraire and Gil–Peláez
inversion) lives in `Papers.arxiv_2510_01211.GilPelaez`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

local instance instSigmaFiniteTsPlusLevyMeasurePricing (α β lam : ℝ) :
    SigmaFinite (tsPlusLevyMeasure α β lam) :=
  sigmaFinite_tsPlusLevyMeasure α β lam

/-! ### Part 1: Tempered stable parameters, Esscher tilting, and moment strip -/

/-- Positive-jump scale parameter $a_+ = -\alpha_+ \Gamma(-\beta_+)$. -/
def tsScalePos (αPos βPos : ℝ) : ℝ := -αPos * Real.Gamma (-βPos)
theorem tsScalePos_def (αPos βPos : ℝ) :
    tsScalePos αPos βPos = -αPos * Real.Gamma (-βPos) := by delta tsScalePos; rfl

/-- Negative-jump scale parameter $a_- = -\alpha_- \Gamma(-\beta_-)$. -/
def tsScaleNeg (αNeg βNeg : ℝ) : ℝ := -αNeg * Real.Gamma (-βNeg)
theorem tsScaleNeg_def (αNeg βNeg : ℝ) :
    tsScaleNeg αNeg βNeg = -αNeg * Real.Gamma (-βNeg) := by delta tsScaleNeg; rfl

/-- Total tempering rate $\underline{\lambda} = \lambda_+ + \lambda_-$. -/
def tsLamSum (lamPos lamNeg : ℝ) : ℝ := lamPos + lamNeg
theorem tsLamSum_def (lamPos lamNeg : ℝ) : tsLamSum lamPos lamNeg = lamPos + lamNeg := by
  delta tsLamSum; rfl

/-- Combined tempering shift $\gamma = a_+ \lambda_+^{\beta_+} + a_- \lambda_-^{\beta_-}$. -/
def tsGammaParam (αPos βPos lamPos αNeg βNeg lamNeg : ℝ) : ℝ :=
  tsScalePos αPos βPos * lamPos ^ βPos + tsScaleNeg αNeg βNeg * lamNeg ^ βNeg
theorem tsGammaParam_def (αPos βPos lamPos αNeg βNeg lamNeg : ℝ) :
    tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg =
      tsScalePos αPos βPos * lamPos ^ βPos + tsScaleNeg αNeg βNeg * lamNeg ^ βNeg := by
  delta tsGammaParam; rfl

/-- Assumption 2: $\lambda_+ > 1$. -/
def IsMartingaleAdmissibleLamPos (lamPos : ℝ) : Prop := 1 < lamPos
@[simp, grind =] theorem isMartingaleAdmissibleLamPos_iff {lamPos : ℝ} :
    IsMartingaleAdmissibleLamPos lamPos ↔ 1 < lamPos := Iff.rfl

/-- Martingale drift compensator $\zeta$. -/
def tsCompensator (αPos βPos lamPos αNeg βNeg lamNeg : ℝ) : ℝ :=
  tsScalePos αPos βPos * ((lamPos - 1) ^ βPos - lamPos ^ βPos) +
    tsScaleNeg αNeg βNeg * ((lamNeg + 1) ^ βNeg - lamNeg ^ βNeg)
theorem tsCompensator_def (αPos βPos lamPos αNeg βNeg lamNeg : ℝ) :
    tsCompensator αPos βPos lamPos αNeg βNeg lamNeg =
      tsScalePos αPos βPos * ((lamPos - 1) ^ βPos - lamPos ^ βPos) +
        tsScaleNeg αNeg βNeg * ((lamNeg + 1) ^ βNeg - lamNeg ^ βNeg) := by
  delta tsCompensator; rfl

theorem tsScalePos_pos {αPos βPos : ℝ} (hαPos : 0 < αPos) (hβPos0 : 0 < βPos)
    (hβPos1 : βPos < 1) : 0 < tsScalePos αPos βPos := by
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hβPos0.ne')
  have hpos : 0 < Real.Gamma (-βPos + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [tsScalePos_def]; rw [hrec] at hpos; nlinarith

theorem tsScaleNeg_pos {αNeg βNeg : ℝ} (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg)
    (hβNeg1 : βNeg < 1) : 0 < tsScaleNeg αNeg βNeg := tsScalePos_pos hαNeg hβNeg0 hβNeg1

theorem tsLamSum_pos {lamPos lamNeg : ℝ} (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    0 < tsLamSum lamPos lamNeg := by rw [tsLamSum_def]; exact add_pos hlamPos hlamNeg

theorem tsGammaParam_pos {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    0 < tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg := by
  rw [tsGammaParam_def]
  exact add_pos (mul_pos (tsScalePos_pos hαPos hβPos0 hβPos1) (Real.rpow_pos_of_pos hlamPos _))
    (mul_pos (tsScaleNeg_pos hαNeg hβNeg0 hβNeg1) (Real.rpow_pos_of_pos hlamNeg _))

@[simp, grind =] theorem tsScalePos_mul_left (αPos t βPos : ℝ) :
    tsScalePos (αPos * t) βPos = t * tsScalePos αPos βPos := by simp [tsScalePos_def]; ring
@[simp, grind =] theorem tsScaleNeg_mul_left (αNeg t βNeg : ℝ) :
    tsScaleNeg (αNeg * t) βNeg = t * tsScaleNeg αNeg βNeg := by simp [tsScaleNeg_def]; ring
@[simp, grind =] theorem tsGammaParam_mul_time (αPos βPos lamPos αNeg βNeg lamNeg t : ℝ) :
    tsGammaParam (αPos * t) βPos lamPos (αNeg * t) βNeg lamNeg =
      t * tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg := by simp [tsGammaParam_def]; ring
@[simp, grind =] theorem tsCompensator_mul_time (αPos βPos lamPos αNeg βNeg lamNeg t : ℝ) :
    tsCompensator (αPos * t) βPos lamPos (αNeg * t) βNeg lamNeg =
      t * tsCompensator αPos βPos lamPos αNeg βNeg lamNeg := by simp [tsCompensator_def]; ring

/-- Esscher exponential-tilting identity for `tsDensity` on $-\lambda_- < \theta < \lambda_+$. -/
theorem exp_mul_tsDensity_eq_of_mem_Ioo {αPos βPos lamPos αNeg βNeg lamNeg θ : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hθ_low : -lamNeg < θ) (hθ_high : θ < lamPos) (x : ℝ) :
    Real.exp (θ * x) * tsDensity αPos βPos lamPos αNeg βNeg lamNeg x =
      Real.exp (-(tsScalePos αPos βPos * ((lamPos - θ) ^ βPos - lamPos ^ βPos) +
          tsScaleNeg αNeg βNeg * ((lamNeg + θ) ^ βNeg - lamNeg ^ βNeg))) *
        tsDensity αPos βPos (lamPos - θ) αNeg βNeg (lamNeg + θ) x := by
  rw [tsDensity_eq_integral_Ioi hαPos hβPos0.le hβPos1 hlamPos hαNeg hβNeg0.le hβNeg1 hlamNeg x,
    tsDensity_eq_integral_Ioi hαPos hβPos0.le hβPos1 (by linarith) hαNeg hβNeg0.le hβNeg1
      (by linarith) x, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  have h1 := exp_neg_mul_tsPlusDensity_eq hαPos hβPos0 hβPos1 hlamPos (q := -θ) (by linarith)
    (x + y)
  have h2 := exp_neg_mul_tsPlusDensity_eq hαNeg hβNeg0 hβNeg1 hlamNeg (q := θ) hθ_low y
  rw [show lamPos + -θ = lamPos - θ by ring] at h1
  rw [show Real.exp (θ * x) * (tsPlusDensity αPos βPos lamPos (x + y) *
      tsPlusDensity αNeg βNeg lamNeg y) =
    (Real.exp (-((-θ) * (x + y))) * tsPlusDensity αPos βPos lamPos (x + y)) *
      (Real.exp (-(θ * y)) * tsPlusDensity αNeg βNeg lamNeg y) by
    rw [← mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring, h1, h2]
  simp only [tsScalePos_def, tsScaleNeg_def]; rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring

/-- Unit-exponent Esscher tilting of `tsDensity` under Assumption 2 ($\lambda_+ > 1$). -/
theorem exp_mul_tsDensity_eq {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (x : ℝ) :
    Real.exp x * tsDensity αPos βPos lamPos αNeg βNeg lamNeg x =
      Real.exp (-tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) *
        tsDensity αPos βPos (lamPos - 1) αNeg βNeg (lamNeg + 1) x := by
  simpa [one_mul, tsCompensator_def] using exp_mul_tsDensity_eq_of_mem_Ioo hαPos hβPos0 hβPos1
    (zero_lt_one.trans hlamPos) hαNeg hβNeg0 hβNeg1 hlamNeg (θ := 1) (by linarith) hlamPos x

private lemma ae_nonneg_tsPlusMeasure {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hlam : 0 < lam) : ∀ᵐ x ∂tsPlusMeasure α β lam, 0 ≤ x :=
  ae_iff.mpr <| measure_mono_null (fun _ ↦ not_le.mp) (tsPlusMeasure_Iio_zero hα hβ0 hβ1 hlam)

/-- Integration against `tsMeasure` as Lebesgue integration weighted by `tsDensity`. -/
theorem integral_withDensity_tsDensity {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ x, g x ∂tsMeasure αPos βPos lamPos αNeg βNeg lamNeg =
      ∫ x, tsDensity αPos βPos lamPos αNeg βNeg lamNeg x • g x := by
  rw [tsMeasure_eq_withDensity hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [ENNReal.toReal_ofReal (tsDensity_nonneg hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1
    hlamNeg x)]

private lemma integrable_exp_mul_tsPlusMeasure {α β lam θ : ℝ}
    (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 < lam) (hθ : θ < lam) :
    Integrable (fun x : ℝ ↦ Real.exp (θ * x)) (tsPlusMeasure α β lam) := by
  have := isProbabilityMeasure_tsPlusMeasure hα hβ0 hβ1 hlam
  rcases le_or_gt θ 0 with hθ0 | hθ_pos
  · exact Integrable.of_bound (by fun_prop) 1 ((ae_nonneg_tsPlusMeasure hα hβ0 hβ1 hlam).mono
      fun x hx ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]; nlinarith)
  · rcases eq_or_lt_of_le hβ0 with rfl | hβpos
    · rw [tsPlusMeasure_zero_beta hα hlam]
      exact TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hα hlam hθ
    · rw [tsPlusMeasure_eq_withDensity hα hβ0 hβ1 hlam, integrable_withDensity_iff
        (measurable_tsPlusDensity α β lam).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine ((integrable_tsPlusDensity hα hβ0 hβ1 (sub_pos.mpr hθ)).const_mul
        (Real.exp (α * Real.Gamma (-β) * ((lam - θ) ^ β - lam ^ β)))).congr
        (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (tsPlusDensity_nonneg hα hβ0 hβ1 hlam x),
        show Real.exp (θ * x) = Real.exp (-((-θ) * x)) by congr 1; ring,
        exp_neg_mul_tsPlusDensity_eq hα hβpos hβ1 hlam (q := -θ) (by linarith) x,
        show lam + -θ = lam - θ by ring]

private lemma integral_exp_mul_tsPlusMeasure {α β lam θ : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hlam : 0 < lam) (hθ : θ < lam) :
    ∫ x, Real.exp (θ * x) ∂tsPlusMeasure α β lam =
      Real.exp (-(tsScalePos α β * ((lam - θ) ^ β - lam ^ β))) := by
  rw [tsPlusMeasure_eq_withDensity hα hβ0.le hβ1 hlam, integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx ↦ by
      simp [tsPlusDensity_eq_zero_of_nonpos hα hβ0 hβ1 hlam (not_lt.mp hx)]]
  rw [setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [ENNReal.toReal_ofReal (tsPlusDensity_nonneg hα hβ0.le hβ1 hlam x), smul_eq_mul, mul_comm,
        show Real.exp (θ * x) = Real.exp (-((-θ) * x)) by congr 1; ring],
    integral_Ioi_exp_neg_mul_tsPlusDensity hα hβ0 hβ1 hlam (by linarith)]
  congr 1; simp only [tsScalePos_def]; ring_nf

/-- Exponential integrability of `x ↦ Real.exp (θ * x)` under `tsMeasure` for
$0 \le \beta_\pm < 1$ and $\theta \in (-\lambda_-, \lambda_+)$. -/
theorem integrable_exp_mul_tsMeasure {αPos βPos lamPos αNeg βNeg lamNeg θ : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hθ_low : -lamNeg < θ) (hθ_high : θ < lamPos) :
    Integrable (fun x : ℝ ↦ Real.exp (θ * x)) (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) := by
  have := isProbabilityMeasure_tsPlusMeasure hαPos hβPos0 hβPos1 hlamPos
  have := isProbabilityMeasure_tsMinusMeasure hαNeg hβNeg0 hβNeg1 hlamNeg
  have h1 := integrable_exp_mul_tsPlusMeasure hαPos hβPos0 hβPos1 hlamPos hθ_high
  have h2 : Integrable (fun y : ℝ ↦ Real.exp (θ * y)) (tsMinusMeasure αNeg βNeg lamNeg) := by
    rw [tsMinusMeasure_def, integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
    exact (integrable_exp_mul_tsPlusMeasure hαNeg hβNeg0 hβNeg1 hlamNeg (θ := -θ)
      (by linarith)).congr (ae_of_all _ fun y ↦ by dsimp; congr 1; ring)
  rw [tsMeasure_def, Measure.conv, integrable_map_measure (by fun_prop) measurable_add.aemeasurable]
  exact (h1.mul_prod h2).congr (ae_of_all _ fun p ↦ by dsimp; rw [← Real.exp_add]; congr 1; ring)

/-- Every double-sided tempered stable distribution has finite first moment (`Integrable id`). -/
theorem integrable_id_tsMeasure {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    Integrable id (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) := by
  let δ : ℝ := min lamPos lamNeg / 2
  have hδ : 0 < δ := half_pos (lt_min hlamPos hlamNeg)
  have hδp : δ < lamPos := (half_lt_self (lt_min hlamPos hlamNeg)).trans_le (min_le_left _ _)
  have hδn : δ < lamNeg := (half_lt_self (lt_min hlamPos hlamNeg)).trans_le (min_le_right _ _)
  have hp := integrable_exp_mul_tsMeasure hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg
    (by linarith) hδp
  have hm := integrable_exp_mul_tsMeasure hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg
    (θ := -δ) (by linarith) (by linarith)
  refine ((hp.add hm).const_mul δ⁻¹).mono' aemeasurable_id.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [id_eq, Pi.add_apply]; rw [Real.norm_eq_abs]; refine (le_inv_mul_iff₀ hδ).mpr ?_
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.add_one_le_exp (δ * x), Real.exp_pos (-δ * x)]
  · rw [abs_of_neg hx]; linarith [Real.add_one_le_exp (-δ * x), Real.exp_pos (δ * x)]

/-- Moment-generating function of `tsMeasure` on $(-\lambda_-, \lambda_+)$
for $0 < \beta_\pm < 1$. -/
theorem mgf_tsMeasure {αPos βPos lamPos αNeg βNeg lamNeg θ : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hθ_low : -lamNeg < θ) (hθ_high : θ < lamPos) :
    mgf id (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) θ =
      Real.exp (-(tsScalePos αPos βPos * ((lamPos - θ) ^ βPos - lamPos ^ βPos) +
          tsScaleNeg αNeg βNeg * ((lamNeg + θ) ^ βNeg - lamNeg ^ βNeg))) := by
  have : IsProbabilityMeasure (tsMeasure αPos βPos (lamPos - θ) αNeg βNeg (lamNeg + θ)) :=
    isProbabilityMeasure_tsMeasure hαPos hβPos0.le hβPos1 (sub_pos.mpr hθ_high) hαNeg hβNeg0.le
      hβNeg1 (by linarith)
  rw [mgf, integral_withDensity_tsDensity hαPos hβPos0.le hβPos1 hlamPos
      hαNeg hβNeg0.le hβNeg1 hlamNeg]
  simp_rw [fun x : ℝ ↦ show tsDensity αPos βPos lamPos αNeg βNeg lamNeg x • Real.exp (θ * id x) =
      Real.exp (-(tsScalePos αPos βPos * ((lamPos - θ) ^ βPos - lamPos ^ βPos) +
          tsScaleNeg αNeg βNeg * ((lamNeg + θ) ^ βNeg - lamNeg ^ βNeg))) *
        tsDensity αPos βPos (lamPos - θ) αNeg βNeg (lamNeg + θ) x by
    rw [id_eq, smul_eq_mul, mul_comm, exp_mul_tsDensity_eq_of_mem_Ioo hαPos hβPos0 hβPos1 hlamPos
      hαNeg hβNeg0 hβNeg1 hlamNeg hθ_low hθ_high x]]
  rw [integral_const_mul,
    show ∫ x, tsDensity αPos βPos (lamPos - θ) αNeg βNeg (lamNeg + θ) x = 1 by
      simpa using (integral_withDensity_tsDensity hαPos hβPos0.le hβPos1 (sub_pos.mpr hθ_high)
        hαNeg hβNeg0.le hβNeg1 (by linarith : 0 < lamNeg + θ) (fun _ : ℝ ↦ (1 : ℝ))).symm,
    mul_one]

/-- Closed-form `complexMGF` of `tsMeasure` on $-\lambda_- < \mathrm{Re}\,z < \lambda_+$. -/
theorem complexMGF_tsMeasure {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    {z : ℂ} (hz_low : -lamNeg < z.re) (hz_high : z.re < lamPos) :
    complexMGF id (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) z =
      Complex.exp ((αPos : ℂ) * Complex.Gamma (-(βPos : ℂ)) *
          (((lamPos : ℂ) - z) ^ (βPos : ℂ) - (lamPos : ℂ) ^ (βPos : ℂ)) +
        (αNeg : ℂ) * Complex.Gamma (-(βNeg : ℂ)) *
          (((lamNeg : ℂ) + z) ^ (βNeg : ℂ) - (lamNeg : ℂ) ^ (βNeg : ℂ))) := by
  let θ := z.re; let u := z.im
  have hz_eq : (θ : ℂ) + Complex.I * (u : ℂ) = z := by
    simpa [θ, u, mul_comm] using Complex.re_add_im z
  have hlp : 0 < lamPos - θ := by dsimp [θ]; linarith
  have hln : 0 < lamNeg + θ := by dsimp [θ]; linarith
  let C : ℝ := Real.exp (-(tsScalePos αPos βPos * ((lamPos - θ) ^ βPos - lamPos ^ βPos) +
    tsScaleNeg αNeg βNeg * ((lamNeg + θ) ^ βNeg - lamNeg ^ βNeg)))
  have hrew : complexMGF id (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) z =
      (C : ℂ) * charFun (tsMeasure αPos βPos (lamPos - θ) αNeg βNeg (lamNeg + θ)) u := by
    rw [complexMGF, charFun_apply_real,
      integral_withDensity_tsDensity hαPos hβPos0.le hβPos1 hlamPos
        hαNeg hβNeg0.le hβNeg1 hlamNeg,
      integral_withDensity_tsDensity hαPos hβPos0.le hβPos1 hlp hαNeg hβNeg0.le hβNeg1 hln,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [id_eq]
    rw [Complex.real_smul, Complex.real_smul, show Complex.exp (z * (x : ℂ)) =
        (Real.exp (θ * x) : ℂ) * Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← hz_eq]; congr 1; push_cast; ring]
    have ht := congrArg Complex.ofReal (exp_mul_tsDensity_eq_of_mem_Ioo hαPos hβPos0 hβPos1
      hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg hz_low hz_high x)
    simp only [Complex.ofReal_mul] at ht
    rw [← mul_assoc, mul_comm (tsDensity _ _ _ _ _ _ x : ℂ), ht]; ring
  rw [hrew, charFun_tsMeasure hαPos hβPos0 hβPos1 hlp hαNeg hβNeg0 hβNeg1 hln u]
  dsimp only [C]; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
  rw [show ((lamPos - θ : ℝ) : ℂ) - Complex.I * (u : ℂ) = (lamPos : ℂ) - z by
      rw [← hz_eq]; push_cast; ring,
    show ((lamNeg + θ : ℝ) : ℂ) + Complex.I * (u : ℂ) = (lamNeg : ℂ) + z by
      rw [← hz_eq]; push_cast; ring,
    ← Complex.ofReal_cpow hlp.le, ← Complex.ofReal_cpow hlamPos.le,
    ← Complex.ofReal_cpow hln.le, ← Complex.ofReal_cpow hlamNeg.le]
  simp only [tsScalePos_def, tsScaleNeg_def, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_neg, ← Complex.Gamma_ofReal (-βPos),
    ← Complex.Gamma_ofReal (-βNeg)]; ring

/-- Evaluation of `complexMGF` at $z = 1$ under Assumption 2 ($\lambda_+ > 1$). -/
theorem complexMGF_tsMeasure_one {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    complexMGF id (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) 1 =
      Complex.exp (-((tsCompensator αPos βPos lamPos αNeg βNeg lamNeg : ℝ) : ℂ)) := by
  have h := mgf_tsMeasure hαPos hβPos0 hβPos1 (zero_lt_one.trans hlamPos) hαNeg hβNeg0 hβNeg1
    hlamNeg (θ := 1) (by linarith) hlamPos
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, complexMGF_ofReal, h, Complex.ofReal_exp]
  congr 1; simp only [tsCompensator_def]; push_cast; ring

private lemma tendsto_one_sub_inv_add_two :
    Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))

private lemma integrable_and_integral_exp_tsPlusMeasure_of_one_le {α β lam : ℝ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam1 : 1 ≤ lam) :
    Integrable Real.exp (tsPlusMeasure α β lam) ∧
      ∫ x, Real.exp x ∂tsPlusMeasure α β lam =
        Real.exp (-(tsScalePos α β * ((lam - 1) ^ β - lam ^ β))) := by
  rcases lt_or_eq_of_le hlam1 with hlt | rfl
  · exact ⟨by simpa [one_mul] using
          integrable_exp_mul_tsPlusMeasure hα hβ0.le hβ1 (zero_lt_one.trans hlt) (θ := 1) hlt,
      by simpa [one_mul] using
          integral_exp_mul_tsPlusMeasure hα hβ0 hβ1 (zero_lt_one.trans hlt) (θ := 1) hlt⟩
  · have hnn := ae_nonneg_tsPlusMeasure hα hβ0.le hβ1 one_pos
    let θ (n : ℕ) : ℝ := 1 - ((n : ℝ) + 2)⁻¹
    have hθ_lt (n : ℕ) : θ n < 1 := sub_lt_self 1 (by positivity)
    have hθ_mono : Monotone θ := fun m n hmn ↦ sub_le_sub_left
      (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)) 1
    let g (n : ℕ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (θ n * max x 0))
    have hg_mono : Monotone g := fun m n hmn x ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (hθ_mono hmn) (le_max_right x 0)))
    have hl_n (n : ℕ) : ∫⁻ x, g n x ∂tsPlusMeasure α β 1 =
        ENNReal.ofReal (Real.exp (tsScalePos α β * (1 - (1 - θ n) ^ β))) := by
      have hcongr : ∫⁻ x, g n x ∂tsPlusMeasure α β 1 =
          ∫⁻ x, ENNReal.ofReal (Real.exp (θ n * x)) ∂tsPlusMeasure α β 1 :=
        lintegral_congr_ae (hnn.mono fun x hx ↦ by simp only [g, max_eq_left hx])
      rw [hcongr,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_tsPlusMeasure hα hβ0.le hβ1
          one_pos (hθ_lt n)) (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
        integral_exp_mul_tsPlusMeasure hα hβ0 hβ1 one_pos (hθ_lt n), Real.one_rpow]; congr 2; ring
    have hrpow : Tendsto (fun n ↦ (1 - θ n) ^ β) atTop (𝓝 0) := by
      rw [← Real.zero_rpow hβ0.ne']
      exact (Real.continuousAt_rpow_const 0 β (Or.inr hβ0.le)).tendsto.comp
        (by simpa [θ] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_sub_inv_add_two)
    have hl_lim : ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂tsPlusMeasure α β 1 =
        ENNReal.ofReal (Real.exp (tsScalePos α β)) := by
      have hsup : (fun x ↦ ENNReal.ofReal (Real.exp x)) =ᵐ[tsPlusMeasure α β 1]
          fun x ↦ ⨆ n, g n x := hnn.mono fun x hx ↦ by
        dsimp only
        calc ENNReal.ofReal (Real.exp x)
            = ENNReal.ofReal (Real.exp (1 * max x 0)) := by rw [one_mul, max_eq_left hx]
          _ = ⨆ n, g n x := (iSup_eq_of_tendsto (fun m n hmn ↦ hg_mono hmn x)
              ((ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
                (tendsto_one_sub_inv_add_two.mul_const (max x 0))))).symm
      rw [lintegral_congr_ae hsup, lintegral_iSup (fun n ↦ by fun_prop) hg_mono]
      simp_rw [hl_n]
      exact iSup_eq_of_tendsto (fun m n hmn ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.rpow_le_rpow (by linarith [hθ_lt n])
            (by linarith [hθ_mono hmn]) hβ0.le) 1) (tsScalePos_pos hα hβ0 hβ1).le)))
        ((ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
          (by simpa [mul_one] using
            ((tendsto_const_nhds (x := (1 : ℝ))).sub hrpow).const_mul (tsScalePos α β))))
    refine ⟨⟨by fun_prop, by
        simp [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.exp_nonneg _), hl_lim]⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _) (by fun_prop),
      hl_lim, ENNReal.toReal_ofReal (Real.exp_nonneg _), sub_self, Real.zero_rpow hβ0.ne',
      Real.one_rpow]; congr 1; ring

/-- Exponential moment $\int_{\mathbb{R}} e^x\,\mathrm{d}\mu_{\mathrm{TS}}(x) = e^{-\zeta}$
for $0 < \beta_\pm < 1$ and $\lambda_+ \ge 1$. -/
theorem integrable_and_integral_exp_tsMeasure {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos1 : 1 ≤ lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    Integrable Real.exp (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) ∧
      ∫ x, Real.exp x ∂tsMeasure αPos βPos lamPos αNeg βNeg lamNeg =
        Real.exp (-tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) := by
  have :=
    isProbabilityMeasure_tsPlusMeasure hαPos hβPos0.le hβPos1 (zero_lt_one.trans_le hlamPos1)
  have := isProbabilityMeasure_tsMinusMeasure hαNeg hβNeg0.le hβNeg1 hlamNeg
  obtain ⟨h1_int, h1_val⟩ :=
    integrable_and_integral_exp_tsPlusMeasure_of_one_le hαPos hβPos0 hβPos1 hlamPos1
  have h2_int : Integrable Real.exp (tsMinusMeasure αNeg βNeg lamNeg) := by
    rw [tsMinusMeasure_def, integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
    exact (integrable_exp_mul_tsPlusMeasure hαNeg hβNeg0.le hβNeg1 hlamNeg
      (θ := -1) (by linarith)).congr (ae_of_all _ fun y ↦ by dsimp; congr 1; ring)
  have h2_val : ∫ y, Real.exp y ∂tsMinusMeasure αNeg βNeg lamNeg =
      Real.exp (-(tsScaleNeg αNeg βNeg * ((lamNeg + 1) ^ βNeg - lamNeg ^ βNeg))) := by
    rw [tsMinusMeasure_def, integral_map measurable_neg.aemeasurable (by fun_prop)]
    simpa [sub_neg_eq_add, neg_mul, one_mul, tsScaleNeg_def, tsScalePos_def] using
      integral_exp_mul_tsPlusMeasure hαNeg hβNeg0 hβNeg1 hlamNeg (θ := -1) (by linarith)
  refine ⟨?_, ?_⟩
  · rw [tsMeasure_def, Measure.conv,
      integrable_map_measure (by fun_prop) measurable_add.aemeasurable]
    exact (h1_int.mul_prod h2_int).congr (ae_of_all _ fun p ↦ (Real.exp_add p.1 p.2).symm)
  · rw [tsMeasure_def, Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop),
      show (fun p : ℝ × ℝ ↦ Real.exp (p.1 + p.2)) = fun p ↦ Real.exp p.1 * Real.exp p.2 by
        ext p; exact Real.exp_add p.1 p.2, integral_prod_mul, h1_val, h2_val, ← Real.exp_add]
    congr 1; simp only [tsCompensator_def]; ring

theorem neg_log_integral_exp_tsMeasure {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos1 : 1 ≤ lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    -Real.log (∫ x, Real.exp x ∂tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) =
      tsCompensator αPos βPos lamPos αNeg βNeg lamNeg := by
  rw [(integrable_and_integral_exp_tsMeasure hαPos hβPos0 hβPos1 hlamPos1 hαNeg hβNeg0 hβNeg1
    hlamNeg).2, Real.log_exp, neg_neg]

/-- Divergence of $\int_0^\infty e^{c x}\,\mathrm{d}\mu_{\mathrm{TS}_+}(x) = \infty$ whenever
$c > \lambda$ across all $0 \le \beta < 1$. -/
theorem not_integrable_exp_mul_tsPlusMeasure_of_gt {α β lam c : ℝ}
    (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 < lam) (hc : lam < c) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (c * x)) (tsPlusMeasure α β lam) := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · rw [tsPlusMeasure_zero_beta hα hlam]
    exact TauCeti.Probability.not_integrable_exp_mul_id_gammaMeasure hα hlam hc.le
  intro hint
  have := isProbabilityMeasure_tsPlusMeasure hα hβ0 hβ1 hlam
  have hnn := ae_nonneg_tsPlusMeasure hα hβ0 hβ1 hlam
  let δ := (c - lam) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hint_xlam : Integrable (fun x : ℝ ↦ x * Real.exp (lam * x)) (tsPlusMeasure α β lam) := by
    refine (hint.const_mul δ⁻¹).mono' (by fun_prop) (hnn.mono fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hx (Real.exp_nonneg _))]
    have h1 : x * Real.exp (lam * x) ≤ δ⁻¹ * Real.exp ((lam + δ) * x) := by
      rw [show (lam + δ) * x = δ * x + lam * x by ring, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hδ).mpr (by
        linarith [Real.add_one_le_exp (δ * x)])) (Real.exp_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by dsimp [δ]; linarith) hx)) (inv_nonneg.mpr hδ.le))
  have hint_lam : Integrable (fun x : ℝ ↦ Real.exp (lam * x)) (tsPlusMeasure α β lam) :=
    hint.mono' (by fun_prop) (hnn.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc.le hx))
  have hval_lam : ∫ x, Real.exp (lam * x) ∂tsPlusMeasure α β lam =
      Real.exp (tsScalePos α β * lam ^ β) := by
    let θ (n : ℕ) := lam * (1 - ((n : ℝ) + 2)⁻¹)
    have hθ_lt (n : ℕ) : θ n < lam := mul_lt_of_lt_one_right hlam (sub_lt_self 1 (by positivity))
    have hθ_lim : Tendsto θ atTop (𝓝 lam) := by
      simpa [θ, mul_one] using tendsto_one_sub_inv_add_two.const_mul lam
    have hdom := tendsto_integral_of_dominated_convergence (F := fun n x ↦ Real.exp (θ n * x))
      (fun x ↦ Real.exp (c * x)) (fun _ ↦ by fun_prop) hint (fun n ↦ hnn.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((hθ_lt n).le.trans hc.le) hx))
      (ae_of_all _ fun x ↦ show Tendsto (fun n ↦ Real.exp (θ n * x)) atTop
        (𝓝 (Real.exp (lam * x))) from
        (Real.continuous_exp.tendsto _).comp (hθ_lim.mul_const x))
    have hrpow : Tendsto (fun n ↦ (lam - θ n) ^ β) atTop (𝓝 0) := by
      rw [← Real.zero_rpow hβpos.ne']
      exact (Real.continuousAt_rpow_const 0 β (Or.inr hβpos.le)).tendsto.comp
        (by simpa using (tendsto_const_nhds (x := lam)).sub hθ_lim)
    have hrhs : Tendsto (fun n ↦ Real.exp (tsScalePos α β * (lam ^ β - (lam - θ n) ^ β)))
        atTop (𝓝 (Real.exp (tsScalePos α β * lam ^ β))) := by
      have harg : Tendsto (fun n : ℕ ↦ tsScalePos α β * (lam ^ β - (lam - θ n) ^ β))
          atTop (𝓝 (tsScalePos α β * lam ^ β)) := by
        simpa [sub_zero] using ((tendsto_const_nhds (x := lam ^ β)).sub hrpow).const_mul
          (tsScalePos α β)
      exact (Real.continuous_exp.tendsto _).comp harg
    exact tendsto_nhds_unique hdom (hrhs.congr fun n ↦ by
      rw [integral_exp_mul_tsPlusMeasure hα hβpos hβ1 hlam (hθ_lt n)]; congr 3; ring)
  let K := ∫ x, x * Real.exp (lam * x) ∂tsPlusMeasure α β lam
  have hK_bound {ε : ℝ} (hε0 : 0 < ε) (hεlam : ε < lam) : tsScalePos α β ≤ K * ε ^ (1 - β) := by
    have hint_eps := integrable_exp_mul_tsPlusMeasure hα hβ0 hβ1 hlam (θ := lam - ε) (by linarith)
    have hmvt : (∫ x, Real.exp (lam * x) ∂tsPlusMeasure α β lam) -
        (∫ x, Real.exp ((lam - ε) * x) ∂tsPlusMeasure α β lam) ≤ ε * K := by
      rw [← integral_sub hint_lam hint_eps, show ε * K =
          ∫ x, ε * (x * Real.exp (lam * x)) ∂tsPlusMeasure α β lam from
          (integral_const_mul _ _).symm]
      refine integral_mono_ae (hint_lam.sub hint_eps) (hint_xlam.const_mul ε) (hnn.mono fun x hx ↦
        by dsimp only; rw [show Real.exp ((lam - ε) * x) =
            Real.exp (lam * x) * Real.exp (-(ε * x)) by rw [← Real.exp_add]; congr 1; ring]
           nlinarith [Real.add_one_le_exp (-(ε * x)), Real.exp_pos (lam * x)])
    rw [hval_lam, show ∫ x, Real.exp ((lam - ε) * x) ∂tsPlusMeasure α β lam =
        Real.exp (tsScalePos α β * (lam ^ β - ε ^ β)) by
      rw [integral_exp_mul_tsPlusMeasure hα hβpos hβ1 hlam (by linarith)]; congr 2; ring_nf] at hmvt
    have ha_pos := tsScalePos_pos hα hβpos hβ1
    have he1 : 1 ≤ Real.exp (tsScalePos α β * (lam ^ β - ε ^ β)) := Real.one_le_exp
      (mul_nonneg ha_pos.le (sub_nonneg.mpr (Real.rpow_le_rpow hε0.le hεlam.le hβ0)))
    have hlow : tsScalePos α β * ε ^ β ≤ Real.exp (tsScalePos α β * lam ^ β) -
        Real.exp (tsScalePos α β * (lam ^ β - ε ^ β)) := by
      rw [show Real.exp (tsScalePos α β * lam ^ β) - Real.exp (tsScalePos α β * (lam ^ β - ε ^ β))
        = Real.exp (tsScalePos α β * (lam ^ β - ε ^ β)) *
          (Real.exp (tsScalePos α β * ε ^ β) - 1) by
        rw [show tsScalePos α β * lam ^ β =
          tsScalePos α β * (lam ^ β - ε ^ β) + tsScalePos α β * ε ^ β by ring, Real.exp_add]
        ring]
      nlinarith [Real.add_one_le_exp (tsScalePos α β * ε ^ β),
        mul_nonneg ha_pos.le (Real.rpow_nonneg hε0.le β)]
    have hmul := mul_le_mul_of_nonneg_right (hlow.trans hmvt) (Real.rpow_nonneg hε0.le (-β))
    rwa [mul_assoc, ← Real.rpow_add hε0, add_neg_cancel, Real.rpow_zero, mul_one, mul_comm ε K,
      mul_assoc, show ε * ε ^ (-β) = ε ^ (1 - β) by
        nth_rw 1 [← Real.rpow_one ε]; rw [← Real.rpow_add hε0, sub_eq_add_neg]] at hmul
  have htend0 : Tendsto (fun n : ℕ ↦ K * (lam / ((n : ℝ) + 2)) ^ (1 - β)) atTop (𝓝 0) := by
    rw [← mul_zero K, ← Real.zero_rpow (by linarith : (1 - β) ≠ 0)]
    exact ((Real.continuousAt_rpow_const 0 (1 - β) (Or.inr (by linarith))).tendsto.comp (by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).const_mul
        lam)).const_mul K
  obtain ⟨n, hn⟩ := (htend0.eventually (gt_mem_nhds (tsScalePos_pos hα hβpos hβ1))).exists
  linarith [hK_bound (show 0 < lam / ((n : ℝ) + 2) by positivity) (div_lt_self hlam (by linarith))]

private lemma integrable_exp_mul_tsPlusMeasure_of_tsMeasure
    {αPos βPos lamPos αNeg βNeg lamNeg c : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hint : Integrable (fun x : ℝ ↦ Real.exp (c * x))
      (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg)) :
    Integrable (fun x : ℝ ↦ Real.exp (c * x)) (tsPlusMeasure αPos βPos lamPos) := by
  have := isProbabilityMeasure_tsPlusMeasure hαPos hβPos0 hβPos1 hlamPos
  have := isProbabilityMeasure_tsMinusMeasure hαNeg hβNeg0 hβNeg1 hlamNeg
  rw [tsMeasure_def, Measure.conv,
    integrable_map_measure (by fun_prop) measurable_add.aemeasurable] at hint
  have hfin : (∫⁻ p : ℝ × ℝ, ‖Real.exp (c * (p.1 + p.2))‖ₑ
      ∂(tsPlusMeasure αPos βPos lamPos).prod (tsMinusMeasure αNeg βNeg lamNeg)) < ∞ := hint.2
  rw [show (fun p : ℝ × ℝ ↦ ‖Real.exp (c * (p.1 + p.2))‖ₑ) =
      fun p ↦ ‖Real.exp (c * p.1)‖ₑ * ‖Real.exp (c * p.2)‖ₑ by
    ext p; rw [mul_add, Real.exp_add, eNorm_mul],
    lintegral_prod_mul (by fun_prop : Measurable fun x : ℝ ↦ ‖Real.exp (c * x)‖ₑ).aemeasurable
      (by fun_prop : Measurable fun y : ℝ ↦ ‖Real.exp (c * y)‖ₑ).aemeasurable] at hfin
  have h2_ne_zero : (∫⁻ y, ‖Real.exp (c * y)‖ₑ ∂tsMinusMeasure αNeg βNeg lamNeg) ≠ 0 := by
    intro h0
    have hae := (lintegral_eq_zero_iff (f := fun y : ℝ ↦ ‖Real.exp (c * y)‖ₑ)
      (by fun_prop)).mp h0
    obtain ⟨y, hy⟩ := hae.exists
    exact (Real.exp_pos (c * y)).ne' (by simp [eNorm_eq_zero] at hy)
  refine ⟨by fun_prop, ?_⟩; by_contra htop
  rw [HasFiniteIntegral, not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_mul h2_ne_zero] at hfin; exact lt_irrefl _ hfin

/-- Divergence of $\int_{\mathbb{R}} e^{c x}\,\mathrm{d}\mu_{\mathrm{TS}}(x) = \infty$ whenever
$c > \lambda_+$ across all $0 \le \beta_\pm < 1$. -/
theorem not_integrable_exp_mul_tsMeasure_of_gt {αPos βPos lamPos αNeg βNeg lamNeg c : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hc : lamPos < c) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (c * x))
      (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) := fun hint ↦
  not_integrable_exp_mul_tsPlusMeasure_of_gt hαPos hβPos0 hβPos1 hlamPos hc
    (integrable_exp_mul_tsPlusMeasure_of_tsMeasure hαPos hβPos0 hβPos1 hlamPos
      hαNeg hβNeg0 hβNeg1 hlamNeg hint)

/-- Divergence of $\int_{\mathbb{R}} e^x\,\mathrm{d}\mu_{\mathrm{TS}}(x)$ when
$0 < \lambda_+ < 1$. -/
theorem not_integrable_exp_tsMeasure_of_lt_one {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos0 : 0 < lamPos)
    (hlamPos1 : lamPos < 1) (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1)
    (hlamNeg : 0 < lamNeg) :
    ¬ Integrable Real.exp (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) := by
  simpa [one_mul] using not_integrable_exp_mul_tsMeasure_of_gt hαPos hβPos0 hβPos1 hlamPos0
    hαNeg hβNeg0 hβNeg1 hlamNeg hlamPos1

/-- In the bilateral gamma boundary $\beta_+ = 0$, $\int_{\mathbb{R}}
e^x\,\mathrm{d}\mu_{\mathrm{TS}}(x)$ diverges for all $0 < \lambda_+ \le 1$. -/
theorem not_integrable_exp_tsMeasure_zero_beta_of_le_one {αPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hlamPos0 : 0 < lamPos) (hlamPos1 : lamPos ≤ 1)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    ¬ Integrable Real.exp (tsMeasure αPos 0 lamPos αNeg βNeg lamNeg) := fun hint ↦ by
  have h1 := integrable_exp_mul_tsPlusMeasure_of_tsMeasure hαPos le_rfl zero_lt_one hlamPos0
    hαNeg hβNeg0 hβNeg1 hlamNeg (c := 1) (by simpa [one_mul] using hint)
  rw [tsPlusMeasure_zero_beta hαPos hlamPos0] at h1
  exact TauCeti.Probability.not_integrable_exp_mul_id_gammaMeasure hαPos hlamPos0 hlamPos1
    (by simpa [one_mul] using h1)

/-- Exact characterization of Assumption 2:
$1 \in \mathrm{int}(\{c : \mathbb{E}[e^{c X_1}] < \infty\}) \iff \lambda_+ > 1$. -/
theorem mem_interior_integrableExpSet_tsMeasure_one_iff {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    (1 : ℝ) ∈ interior (integrableExpSet id (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg)) ↔
      1 < lamPos := by
  refine ⟨fun hmem ↦ ?_, fun hgt ↦ mem_interior.mpr ⟨Ioo (-lamNeg) lamPos, fun _ hθ ↦
    integrable_exp_mul_tsMeasure hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg
      hθ.1 hθ.2, isOpen_Ioo, ⟨by linarith, hgt⟩⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem)
  by_contra hle; push Not at hle
  exact not_integrable_exp_mul_tsMeasure_of_gt hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1
    hlamNeg (c := 1 + ε / 2) (by linarith) (hball (by
      rw [Metric.mem_ball, Real.dist_eq, show 1 + ε / 2 - 1 = ε / 2 by ring,
        abs_of_pos (half_pos hε)]; linarith))

/-! ### Part 2: Exponential Lévy asset dynamics, martingale property, payoffs, and Eq. (4.6) -/

/-- Canonical tempered-stable product Poisson measure on $\Omega_{\mathrm{TS}}$. -/
def tsProductLaw (αPos βPos lamPos αNeg βNeg lamNeg : ℝ) :
    Measure (Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) :=
  (((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (tsPlusLevyMeasure αPos βPos lamPos)).poissonLaw).prod
    (((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (tsPlusLevyMeasure αNeg βNeg lamNeg)).poissonLaw)

theorem tsProductLaw_def (αPos βPos lamPos αNeg βNeg lamNeg : ℝ) :
    tsProductLaw αPos βPos lamPos αNeg βNeg lamNeg =
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (tsPlusLevyMeasure αPos βPos lamPos)).poissonLaw).prod
        (((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (tsPlusLevyMeasure αNeg βNeg lamNeg)).poissonLaw) := by
  delta tsProductLaw; rfl

/-- Natural filtration $(\mathcal{F}_t)_{t \ge 0}$ generated by `tsProcess`. -/
def tsNaturalFiltration (αPos βPos lamPos αNeg βNeg lamNeg : ℝ)
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Measure (ℝ × ℝ) × Measure (ℝ × ℝ))) :=
  Filtration.natural (fun t : ℝ≥0 ↦ tsProcess αPos βPos lamPos αNeg βNeg lamNeg (t : ℝ))
    fun t ↦ ((isLevyProcess_tsProcess hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg)
      |>.measurable_eval t.2).stronglyMeasurable

theorem stronglyAdapted_tsProcess {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    StronglyAdapted (tsNaturalFiltration αPos βPos lamPos αNeg βNeg lamNeg hαPos hβPos0 hβPos1
        hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg)
      (fun t : ℝ≥0 ↦ tsProcess αPos βPos lamPos αNeg βNeg lamNeg (t : ℝ)) := by
  dsimp only [tsNaturalFiltration]; exact Filtration.stronglyAdapted_natural _

/-- Exponential tempered stable asset price $S_t = S_0 e^{(r - q + \zeta) t + X_t}$. -/
def tsAssetPrice (S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg t : ℝ)
    (p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) : ℝ :=
  S₀ * Real.exp ((r - q + ζ) * t + tsProcess αPos βPos lamPos αNeg βNeg lamNeg t p)

theorem tsAssetPrice_def (S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg t : ℝ)
    (p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) :
    tsAssetPrice S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg t p =
      S₀ * Real.exp ((r - q + ζ) * t + tsProcess αPos βPos lamPos αNeg βNeg lamNeg t p) := by
  delta tsAssetPrice; rfl

/-- Discounted asset price process $\widetilde{S}_t = e^{-(r - q) t} S_t$. -/
def tsDiscountedPrice (S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg t : ℝ)
    (p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) : ℝ :=
  Real.exp (-(r - q) * t) * tsAssetPrice S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg t p

theorem tsDiscountedPrice_def (S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg t : ℝ)
    (p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) :
    tsDiscountedPrice S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg t p =
      Real.exp (-(r - q) * t) *
        tsAssetPrice S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg t p := by
  delta tsDiscountedPrice; rfl

@[simp, grind =] theorem tsDiscountedPrice_eq (S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg t : ℝ)
    (p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) :
    tsDiscountedPrice S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg t p =
      S₀ * Real.exp (ζ * t + tsProcess αPos βPos lamPos αNeg βNeg lamNeg t p) := by
  rw [tsDiscountedPrice_def, tsAssetPrice_def, ← mul_assoc, mul_comm (Real.exp _), mul_assoc,
    ← Real.exp_add]; congr 2; ring

private lemma hasLaw_tsProcess_eval {αPos βPos lamPos αNeg βNeg lamNeg t : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (ht : 0 < t) :
    HasLaw (tsProcess αPos βPos lamPos αNeg βNeg lamNeg t)
      (tsMeasure (αPos * t) βPos lamPos (αNeg * t) βNeg lamNeg)
      (tsProductLaw αPos βPos lamPos αNeg βNeg lamNeg) := by
  have hlevy := isLevyProcess_tsProcess hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg
  have hsub := hasLaw_tsProcess_sub hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg
    le_rfl ht
  rw [sub_zero] at hsub
  exact hsub.congr (ae_of_all _ fun p ↦ by simp [hlevy.zero_apply p])

/-- Expectation of the discounted asset price at $t > 0$. -/
theorem integral_tsDiscountedPrice {S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg t : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos1 : 1 ≤ lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (ht : 0 < t) :
    ∫ p, tsDiscountedPrice S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg t p
        ∂tsProductLaw αPos βPos lamPos αNeg βNeg lamNeg =
      S₀ * Real.exp ((ζ - tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) * t) := by
  have hlaw := hasLaw_tsProcess_eval hαPos hβPos0.le hβPos1 (zero_lt_one.trans_le hlamPos1)
    hαNeg hβNeg0.le hβNeg1 hlamNeg ht
  have hexp := integrable_and_integral_exp_tsMeasure (mul_pos hαPos ht) hβPos0 hβPos1 hlamPos1
    (mul_pos hαNeg ht) hβNeg0 hβNeg1 hlamNeg
  rw [show (fun p ↦ tsDiscountedPrice S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg t p) =
      (fun x ↦ S₀ * Real.exp (ζ * t) * Real.exp x) ∘
        tsProcess αPos βPos lamPos αNeg βNeg lamNeg t by
      ext p; simp only [comp_apply, tsDiscountedPrice_eq, Real.exp_add]; ring,
    hlaw.integral_comp (by fun_prop), integral_const_mul, hexp.2, tsCompensator_mul_time,
    mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Martingale characterization of the discounted asset price $(e^{-(r - q) t} S_t)_{t \ge 0}$
under the natural filtration $(\mathcal{F}_t)_{t \ge 0}$. -/
theorem martingale_tsDiscountedPrice_iff {S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hS₀ : S₀ ≠ 0) (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1)
    (hlamPos1 : 1 ≤ lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1)
    (hlamNeg : 0 < lamNeg) :
    Martingale
        (fun t : ℝ≥0 ↦ tsDiscountedPrice S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg (t : ℝ))
        (tsNaturalFiltration αPos βPos lamPos αNeg βNeg lamNeg hαPos hβPos0.le hβPos1
          (zero_lt_one.trans_le hlamPos1) hαNeg hβNeg0.le hβNeg1 hlamNeg)
        (tsProductLaw αPos βPos lamPos αNeg βNeg lamNeg) ↔
      ζ = tsCompensator αPos βPos lamPos αNeg βNeg lamNeg := by
  have hlamPos : 0 < lamPos := zero_lt_one.trans_le hlamPos1
  let P := tsProductLaw αPos βPos lamPos αNeg βNeg lamNeg
  let ℱ := tsNaturalFiltration αPos βPos lamPos αNeg βNeg lamNeg hαPos hβPos0.le hβPos1
    hlamPos hαNeg hβNeg0.le hβNeg1 hlamNeg
  let X := tsProcess αPos βPos lamPos αNeg βNeg lamNeg
  have hlevy := isLevyProcess_tsProcess hαPos hβPos0.le hβPos1 hlamPos hαNeg hβNeg0.le hβNeg1
    hlamNeg
  have hprob : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (tsProductLaw αPos βPos lamPos αNeg βNeg lamNeg)
    rw [tsProductLaw_def]; exact hlevy.isProbabilityMeasure
  have hadap_X := stronglyAdapted_tsProcess hαPos hβPos0.le hβPos1 hlamPos hαNeg hβNeg0.le hβNeg1
    hlamNeg
  constructor
  · intro hmart
    have h0_eq :
        ∫ p, tsDiscountedPrice S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg 0 p ∂P = S₀ := by
      simp [tsDiscountedPrice_eq, hlevy.zero_apply]
    have hset : ∫ p, tsDiscountedPrice S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg (1 : ℝ≥0) p ∂P =
        ∫ p, tsDiscountedPrice S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg (0 : ℝ≥0) p ∂P := by
      simpa using (hmart.setIntegral_eq (zero_le_one : (0 : ℝ≥0) ≤ 1)
        (MeasurableSet.univ : MeasurableSet[ℱ 0] _)).symm
    rw [NNReal.coe_one, NNReal.coe_zero,
      integral_tsDiscountedPrice hαPos hβPos0 hβPos1 hlamPos1 hαNeg hβNeg0 hβNeg1 hlamNeg one_pos,
      h0_eq] at hset
    have hexp1 : Real.exp ((ζ - tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) * 1) = 1 :=
      mul_left_cancel₀ hS₀ (by simpa using hset)
    rw [Real.exp_eq_one_iff] at hexp1; linarith
  · rintro rfl
    let c := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let Y (t : ℝ≥0) (p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) : ℝ :=
      tsDiscountedPrice S₀ r q c αPos βPos lamPos αNeg βNeg lamNeg (t : ℝ) p
    have hadap_Y : StronglyAdapted ℱ Y := fun t ↦ by
      have hmY : Measurable[ℱ t] (Y t) := by
        rw [show Y t = fun p ↦ S₀ * Real.exp (c * (t : ℝ) + X (t : ℝ) p) by
          ext p; exact tsDiscountedPrice_eq _ _ _ _ _ _ _ _ _ _ _ p]
        exact measurable_const.mul ((measurable_const.add (hadap_X t).measurable).exp)
      exact hmY.stronglyMeasurable
    have hY_int (u : ℝ≥0) : Integrable (Y u) P := by
      rcases eq_or_lt_of_le u.2 with hu0 | hupos
      · obtain rfl : u = 0 := NNReal.coe_eq_zero.mp hu0.symm
        exact (integrable_const S₀).congr (ae_of_all _ fun p ↦ by
          simp [Y, tsDiscountedPrice_eq, hlevy.zero_apply])
      · have hexp := (integrable_and_integral_exp_tsMeasure (mul_pos hαPos hupos) hβPos0 hβPos1
          hlamPos1 (mul_pos hαNeg hupos) hβNeg0 hβNeg1 hlamNeg).1
        rw [show Y u = (fun x ↦ S₀ * Real.exp (c * (u : ℝ)) * Real.exp x) ∘ X (u : ℝ) by
          ext p; simp [Y, tsDiscountedPrice_eq, Real.exp_add]; ring]
        exact (hasLaw_tsProcess_eval hαPos hβPos0.le hβPos1 hlamPos hαNeg hβNeg0.le hβNeg1
          hlamNeg hupos).integrable_comp (hexp.const_mul _)
    refine ⟨hadap_Y, fun s t hst ↦ ?_⟩
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact .of_eq (condExp_of_stronglyMeasurable (ℱ.le s) (hadap_Y s) (hY_int s))
    · have hts : (0 : ℝ) < (t : ℝ) - (s : ℝ) := sub_pos.mpr hlt
      let inc (p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) : ℝ :=
        Real.exp (c * ((t : ℝ) - (s : ℝ)) + (X (t : ℝ) p - X (s : ℝ) p))
      have hY_mul : Y t = Y s * inc := by
        ext p; simp only [Y, Pi.mul_apply, tsDiscountedPrice_eq, inc]
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hind_inc : IndepFun (fun ω (u : Iic s) ↦ X (u : ℝ) ω)
          (fun ω ↦ X (t : ℝ) ω - X (s : ℝ) ω) P :=
        hlevy.hasIndepIncrements.indepFun_past_sub (fun u ↦ hlevy.measurable_eval u.2)
          (ae_of_all _ fun ω ↦ hlevy.zero_apply ω) hlt.le
      have hinc_indep : Indep (MeasurableSpace.comap inc inferInstance) (ℱ s) P := by
        have hcomp_ind := (hind_inc.comp (φ := id) (ψ := fun x : ℝ ↦
            Real.exp (c * ((t : ℝ) - (s : ℝ)) + x)) measurable_id (by fun_prop)).symm
        rw [IndepFun_iff_Indep] at hcomp_ind
        have hm2 : ℱ s = MeasurableSpace.comap (id ∘ fun ω (u : Iic s) ↦ X (u : ℝ) ω)
            inferInstance := by
          change tsNaturalFiltration αPos βPos lamPos αNeg βNeg lamNeg hαPos hβPos0.le hβPos1
            hlamPos hαNeg hβNeg0.le hβNeg1 hlamNeg s = _
          dsimp only [tsNaturalFiltration]; exact Filtration.natural_eq_comap _ _ s
        exact indep_of_indep_of_le hcomp_ind (fun A ⟨B, hB, hAB⟩ ↦ ⟨B, hB, hAB⟩) hm2.le
      have hinc_law := hasLaw_tsProcess_sub hαPos hβPos0.le hβPos1 hlamPos hαNeg hβNeg0.le hβNeg1
        hlamNeg s.2 hlt
      have hexp_dt := integrable_and_integral_exp_tsMeasure (mul_pos hαPos hts) hβPos0 hβPos1
        hlamPos1 (mul_pos hαNeg hts) hβNeg0 hβNeg1 hlamNeg
      have hinc_rw : inc = (fun x ↦ Real.exp (c * ((t : ℝ) - (s : ℝ))) * Real.exp x) ∘
          (fun ω ↦ X (t : ℝ) ω - X (s : ℝ) ω) := by ext ω; simp [inc, Real.exp_add]
      have hinc_exp : ∫ ω, inc ω ∂P = 1 := by
        rw [show inc = fun ω ↦ Real.exp (c * ((t : ℝ) - (s : ℝ))) *
              Real.exp (X (t : ℝ) ω - X (s : ℝ) ω) by ext ω; simp [inc, Real.exp_add],
          integral_const_mul,
          show ∫ ω, Real.exp (X (t : ℝ) ω - X (s : ℝ) ω) ∂P = ∫ x, Real.exp x ∂tsMeasure
              (αPos * ((t : ℝ) - (s : ℝ))) βPos lamPos (αNeg * ((t : ℝ) - (s : ℝ))) βNeg lamNeg
            from hinc_law.integral_comp Real.continuous_exp.aestronglyMeasurable,
          hexp_dt.2, show c * ((t : ℝ) - (s : ℝ)) = ((t : ℝ) - (s : ℝ)) * c by ring,
          ← tsCompensator_mul_time, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (hadap_Y s)
        (hY_mul ▸ hY_int t) (hinc_rw ▸ hinc_law.integrable_comp (hexp_dt.1.const_mul _))
      have hind_ce : P[inc | ℱ s] =ᵐ[P] fun _ ↦ ∫ ω, inc ω ∂P :=
        condExp_indep_eq ((measurable_const.add ((hlevy.measurable_eval t.2).sub
          (hlevy.measurable_eval s.2))).exp).comap_le (ℱ.le s)
          (comap_measurable inc).stronglyMeasurable hinc_indep
      filter_upwards [hpull, hind_ce] with p hp hce
      change P[Y t | ℱ s] p = Y s p; rw [hY_mul, hp, Pi.mul_apply, hce, hinc_exp, mul_one]

/-- Failure of the martingale property whenever $0 < \lambda_+ < 1$. -/
theorem not_martingale_tsDiscountedPrice_of_lt_one
    {S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hS₀ : S₀ ≠ 0) (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1)
    (hlamPos0 : 0 < lamPos) (hlamPos1 : lamPos < 1) (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg)
    (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    ¬ Martingale
        (fun t : ℝ≥0 ↦ tsDiscountedPrice S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg (t : ℝ))
        (tsNaturalFiltration αPos βPos lamPos αNeg βNeg lamNeg hαPos hβPos0 hβPos1
          hlamPos0 hαNeg hβNeg0 hβNeg1 hlamNeg)
        (tsProductLaw αPos βPos lamPos αNeg βNeg lamNeg) := by
  intro hmart
  have hlaw :=
    hasLaw_tsProcess_eval hαPos hβPos0 hβPos1 hlamPos0 hαNeg hβNeg0 hβNeg1 hlamNeg one_pos
  have hc : S₀ * Real.exp (ζ * 1) ≠ 0 := mul_ne_zero hS₀ (Real.exp_ne_zero _)
  have hint : Integrable Real.exp (tsMeasure (αPos * 1) βPos lamPos (αNeg * 1) βNeg lamNeg) := by
    rw [← hlaw.map_eq, integrable_map_measure (by fun_prop) hlaw.aemeasurable]
    exact ((hmart.integrable 1).const_mul (S₀ * Real.exp (ζ * 1))⁻¹).congr (ae_of_all _ fun p ↦ by
      change (S₀ * Real.exp (ζ * 1))⁻¹ *
          tsDiscountedPrice S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg (1 : ℝ≥0) p =
        Real.exp (tsProcess αPos βPos lamPos αNeg βNeg lamNeg 1 p)
      simp only [tsDiscountedPrice_eq, NNReal.coe_one, Real.exp_add]; field_simp [hc])
  simp only [mul_one] at hint
  exact not_integrable_exp_tsMeasure_of_lt_one hαPos hβPos0 hβPos1 hlamPos0 hlamPos1 hαNeg hβNeg0
    hβNeg1 hlamNeg hint

/-- Cash-or-nothing (CN) call payoff $\mathbbm{1}_{\{S > K\}}$. -/
def cnCallPayoff (K S : ℝ) : ℝ := if K < S then 1 else 0
theorem cnCallPayoff_def (K S : ℝ) : cnCallPayoff K S = if K < S then 1 else 0 := by
  delta cnCallPayoff; rfl

/-- Asset-or-nothing (AN) call payoff $S \mathbbm{1}_{\{S > K\}}$. -/
def anCallPayoff (K S : ℝ) : ℝ := if K < S then S else 0
theorem anCallPayoff_def (K S : ℝ) : anCallPayoff K S = if K < S then S else 0 := by
  delta anCallPayoff; rfl

/-- European call payoff $(S - K)\mathbbm{1}_{\{S > K\}}$. -/
def eurCallPayoff (K S : ℝ) : ℝ := if K < S then S - K else 0
theorem eurCallPayoff_def (K S : ℝ) : eurCallPayoff K S = if K < S then S - K else 0 := by
  delta eurCallPayoff; rfl

@[simp, grind =] theorem eurCallPayoff_eq_max (K S : ℝ) : eurCallPayoff K S = max (S - K) 0 := by
  rw [eurCallPayoff_def]; split_ifs with h
  · exact (max_eq_left (sub_pos.mpr h).le).symm
  · exact (max_eq_right (sub_nonpos.mpr (not_lt.mp h))).symm

/-- Payoff decomposition $\mathcal{P}_{\mathrm{EUR}}(S) = \mathcal{P}_{\mathrm{AN}}(S) -
K\,\mathcal{P}_{\mathrm{CN}}(S)$. -/
theorem eurCallPayoff_eq_an_sub_cn (K S : ℝ) :
    eurCallPayoff K S = anCallPayoff K S - K * cnCallPayoff K S := by
  simp only [eurCallPayoff_def, anCallPayoff_def, cnCallPayoff_def]; split_ifs <;> ring

/-- Log-forward moneyness $k = \ln(S_0 / K) + (r - q + \zeta) T$. -/
def logForwardMoneyness (S₀ K r q ζ T : ℝ) : ℝ := Real.log (S₀ / K) + (r - q + ζ) * T
theorem logForwardMoneyness_def (S₀ K r q ζ T : ℝ) :
    logForwardMoneyness S₀ K r q ζ T = Real.log (S₀ / K) + (r - q + ζ) * T := by
  delta logForwardMoneyness; rfl

/-- Model-independent spot log-moneyness $k_0 = \ln(S_0 / K) + (r - q) T$ (Remark 5). -/
def spotLogMoneyness (S₀ K r q T : ℝ) : ℝ := Real.log (S₀ / K) + (r - q) * T
theorem spotLogMoneyness_def (S₀ K r q T : ℝ) :
    spotLogMoneyness S₀ K r q T = Real.log (S₀ / K) + (r - q) * T := by
  delta spotLogMoneyness; rfl

/-- Remark 5: $k = k_0 + \zeta T$. -/
@[simp, grind =] theorem logForwardMoneyness_eq_spot_add (S₀ K r q ζ T : ℝ) :
    logForwardMoneyness S₀ K r q ζ T = spotLogMoneyness S₀ K r q T + ζ * T := by
  simp only [logForwardMoneyness_def, spotLogMoneyness_def]; ring

private lemma spot_exp_gt_strike_iff {S₀ K r q ζ T x : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) :
    K < S₀ * Real.exp ((r - q + ζ) * T + x) ↔ -logForwardMoneyness S₀ K r q ζ T < x := by
  rw [← div_lt_iff₀' hS₀, ← Real.log_lt_log_iff (div_pos hK hS₀) (Real.exp_pos _), Real.log_exp,
    Real.log_div hK.ne' hS₀.ne', logForwardMoneyness_def, Real.log_div hS₀.ne' hK.ne']
  constructor <;> intro h <;> linarith

/-- Time-$0$ cash-or-nothing call price $C_{\mathrm{CN}}$. -/
def tsCNPrice (S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ) : ℝ :=
  Real.exp (-r * T) * ∫ x, cnCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))
    ∂tsMeasure (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg
theorem tsCNPrice_def (S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ) :
    tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      Real.exp (-r * T) * ∫ x, cnCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))
        ∂tsMeasure (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg := by
  delta tsCNPrice; rfl

/-- Time-$0$ asset-or-nothing call price $C_{\mathrm{AN}}$. -/
def tsANPrice (S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ) : ℝ :=
  Real.exp (-r * T) * ∫ x, anCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))
    ∂tsMeasure (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg
theorem tsANPrice_def (S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ) :
    tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      Real.exp (-r * T) * ∫ x, anCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))
        ∂tsMeasure (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg := by
  delta tsANPrice; rfl

/-- Time-$0$ European call price $C_{\mathrm{EUR}}$. -/
def tsEURPrice (S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ) : ℝ :=
  Real.exp (-r * T) * ∫ x, eurCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))
    ∂tsMeasure (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg
theorem tsEURPrice_def (S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ) :
    tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      Real.exp (-r * T) * ∫ x, eurCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))
        ∂tsMeasure (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg := by
  delta tsEURPrice; rfl

private lemma integral_comp_tsProcess {f : ℝ → ℝ} (hf : Measurable f)
    {αPos βPos lamPos αNeg βNeg lamNeg T : ℝ} (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos)
    (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg)
    (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (hT : 0 < T) :
    ∫ x, f x ∂tsMeasure (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg =
      ∫ p, f (tsProcess αPos βPos lamPos αNeg βNeg lamNeg T p)
        ∂tsProductLaw αPos βPos lamPos αNeg βNeg lamNeg :=
  ((hasLaw_tsProcess_eval hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1
    hlamNeg hT).integral_comp hf.aestronglyMeasurable).symm

theorem tsCNPrice_eq_integral_tsProcess {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) :
    tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      Real.exp (-r * T) *
        ∫ p, cnCallPayoff K (tsAssetPrice S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg T p)
          ∂tsProductLaw αPos βPos lamPos αNeg βNeg lamNeg := by
  have hm : Measurable (fun x : ℝ ↦ cnCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))) := by
    simp only [cnCallPayoff_def]
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
      measurable_const
  rw [tsCNPrice_def, integral_comp_tsProcess hm hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1
    hlamNeg hT]; rfl

theorem tsANPrice_eq_integral_tsProcess {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) :
    tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      Real.exp (-r * T) *
        ∫ p, anCallPayoff K (tsAssetPrice S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg T p)
          ∂tsProductLaw αPos βPos lamPos αNeg βNeg lamNeg := by
  have hm : Measurable (fun x : ℝ ↦ anCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))) := by
    simp only [anCallPayoff_def]
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop)
      measurable_const
  rw [tsANPrice_def, integral_comp_tsProcess hm hαPos hβPos0 hβPos1 (zero_lt_one.trans hlamPos)
    hαNeg hβNeg0 hβNeg1 hlamNeg hT]; rfl

theorem tsEURPrice_eq_integral_tsProcess {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) :
    tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      Real.exp (-r * T) *
        ∫ p, eurCallPayoff K (tsAssetPrice S₀ r q ζ αPos βPos lamPos αNeg βNeg lamNeg T p)
          ∂tsProductLaw αPos βPos lamPos αNeg βNeg lamNeg := by
  have hm : Measurable (fun x : ℝ ↦ eurCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))) := by
    simp only [eurCallPayoff_def]
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop)
      measurable_const
  rw [tsEURPrice_def, integral_comp_tsProcess hm hαPos hβPos0 hβPos1 (zero_lt_one.trans hlamPos)
    hαNeg hβNeg0 hβNeg1 hlamNeg hT]; rfl

/-- European call price decomposition $C_{\mathrm{EUR}} = C_{\mathrm{AN}} - K\,C_{\mathrm{CN}}$. -/
theorem tsEURPrice_eq_tsANPrice_sub {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos1 : 1 ≤ lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) :
    tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T -
        K * tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T := by
  have : IsProbabilityMeasure (tsMeasure (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg) :=
    isProbabilityMeasure_tsMeasure (mul_pos hαPos hT) hβPos0.le hβPos1
      (zero_lt_one.trans_le hlamPos1) (mul_pos hαNeg hT) hβNeg0.le hβNeg1 hlamNeg
  have hcn_int : Integrable (fun x : ℝ ↦
      cnCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x)))
      (tsMeasure (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg) :=
    Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      measurable_const measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        simp only [cnCallPayoff_def, Real.norm_eq_abs]; split_ifs <;> norm_num)
  have han_int : Integrable (fun x : ℝ ↦
      anCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x)))
      (tsMeasure (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg) := by
    have hexp := (integrable_and_integral_exp_tsMeasure (mul_pos hαPos hT) hβPos0 hβPos1 hlamPos1
      (mul_pos hαNeg hT) hβNeg0 hβNeg1 hlamNeg).1
    refine (hexp.const_mul (|S₀| * Real.exp ((r - q + ζ) * T))).mono'
      (Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
        (by fun_prop) measurable_const).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    simp only [anCallPayoff_def, Real.norm_eq_abs]; split_ifs
    · rw [Real.exp_add, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.exp_pos _)]; ring_nf; rfl
    · rw [abs_zero]; positivity
  rw [tsEURPrice_def, tsANPrice_def, tsCNPrice_def,
    show (fun x ↦ eurCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))) =
      fun x ↦ anCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x)) -
        K * cnCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x)) by
      ext x; exact eurCallPayoff_eq_an_sub_cn K _,
    integral_sub han_int (hcn_int.const_mul K), integral_const_mul]; ring

/-- Equation (4.6a):
$C_{\mathrm{CN}} = e^{-r T} \int_{-k}^\infty f_{X_T}(x)\,\mathrm{d}x$. -/
theorem tsCNPrice_eq_integral_Ioi {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1)
    (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1)
    (hlamNeg : 0 < lamNeg) (hT : 0 < T) :
    tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      Real.exp (-r * T) * ∫ x in Set.Ioi (-logForwardMoneyness S₀ K r q ζ T),
        tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg x := by
  let k := logForwardMoneyness S₀ K r q ζ T
  rw [tsCNPrice_def, integral_withDensity_tsDensity (mul_pos hαPos hT) hβPos0 hβPos1 hlamPos
    (mul_pos hαNeg hT) hβNeg0 hβNeg1 hlamNeg, ← integral_indicator measurableSet_Ioi]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, cnCallPayoff_def]
  by_cases hx : -k < x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((spot_exp_gt_strike_iff hS₀ hK).mpr hx) h,
      mul_one, indicator_of_mem hx]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ((spot_exp_gt_strike_iff hS₀ hK).not.mpr hx),
      mul_zero, indicator_of_notMem hx]

private lemma tsANPrice_eq_integral_Ioi_aux {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1)
    (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1)
    (hlamNeg : 0 < lamNeg) (hT : 0 < T) :
    tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      K * Real.exp (logForwardMoneyness S₀ K r q ζ T - r * T) *
        ∫ x in Set.Ioi (-logForwardMoneyness S₀ K r q ζ T),
          Real.exp x * tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg x := by
  let k := logForwardMoneyness S₀ K r q ζ T
  have hKexp : K * Real.exp (k - r * T) =
      Real.exp (-r * T) * (S₀ * Real.exp ((r - q + ζ) * T)) := by
    dsimp [k, logForwardMoneyness]
    rw [show Real.log (S₀ / K) + (r - q + ζ) * T - r * T =
      Real.log (S₀ / K) + ((r - q + ζ) * T + (-r * T)) by ring, Real.exp_add,
      Real.exp_log (div_pos hS₀ hK), Real.exp_add]; field_simp [hK.ne']
  rw [tsANPrice_def, hKexp, mul_assoc, integral_withDensity_tsDensity (mul_pos hαPos hT) hβPos0
    hβPos1 hlamPos (mul_pos hαNeg hT) hβNeg0 hβNeg1 hlamNeg]
  congr 1; rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, anCallPayoff_def]
  by_cases hx : -k < x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((spot_exp_gt_strike_iff hS₀ hK).mpr hx) h,
      indicator_of_mem hx, Real.exp_add]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ((spot_exp_gt_strike_iff hS₀ hK).not.mpr hx),
      indicator_of_notMem hx, mul_zero]

/-- Equation (4.6b):
$C_{\mathrm{AN}} = K e^{k - r T} \int_{-k}^\infty e^x f_{X_T}(x)\,\mathrm{d}x$
under Assumption 2 ($\lambda_+ > 1$). -/
theorem tsANPrice_eq_integral_Ioi {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1)
    (hlamPos : 1 < lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1)
    (hlamNeg : 0 < lamNeg) (hT : 0 < T) :
    tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      K * Real.exp (logForwardMoneyness S₀ K r q ζ T - r * T) *
        ∫ x in Set.Ioi (-logForwardMoneyness S₀ K r q ζ T),
          Real.exp x * tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg x :=
  tsANPrice_eq_integral_Ioi_aux hS₀ hK hαPos hβPos0 hβPos1 (zero_lt_one.trans hlamPos) hαNeg
    hβNeg0 hβNeg1 hlamNeg hT

/-- Boundary version of Eq. (4.6b) covering $\lambda_+ \ge 1$ when $0 < \beta_+ < 1$. -/
theorem tsANPrice_eq_integral_Ioi_of_pos_beta {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1)
    (hlamPos1 : 1 ≤ lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1)
    (hlamNeg : 0 < lamNeg) (hT : 0 < T) :
    tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      K * Real.exp (logForwardMoneyness S₀ K r q ζ T - r * T) *
        ∫ x in Set.Ioi (-logForwardMoneyness S₀ K r q ζ T),
          Real.exp x * tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg x :=
  tsANPrice_eq_integral_Ioi_aux hS₀ hK hαPos hβPos0.le hβPos1 (zero_lt_one.trans_le hlamPos1) hαNeg
    hβNeg0 hβNeg1 hlamNeg hT

/-- Equivalent spot-price form of Eq. (4.6b) under Assumption 2 ($\lambda_+ > 1$):
$C_{\mathrm{AN}} = S_0 e^{(\zeta - q) T} \int_{-k}^\infty e^x f_{X_T}(x)\,\mathrm{d}x$. -/
theorem tsANPrice_eq_spot_integral_Ioi {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1)
    (hlamPos : 1 < lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1)
    (hlamNeg : 0 < lamNeg) (hT : 0 < T) :
    tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      S₀ * Real.exp ((ζ - q) * T) *
        ∫ x in Set.Ioi (-logForwardMoneyness S₀ K r q ζ T),
          Real.exp x * tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg x := by
  rw [tsANPrice_eq_integral_Ioi_aux hS₀ hK hαPos hβPos0 hβPos1 (zero_lt_one.trans hlamPos) hαNeg
    hβNeg0 hβNeg1 hlamNeg hT]
  congr 1; rw [logForwardMoneyness_def, show Real.log (S₀ / K) + (r - q + ζ) * T - r * T =
    Real.log (S₀ / K) + (ζ - q) * T by ring, Real.exp_add, Real.exp_log (div_pos hS₀ hK)]
  field_simp [hK.ne']

/-- Boundary spot-price form of Eq. (4.6b) covering $\lambda_+ \ge 1$ when $0 < \beta_+ < 1$. -/
theorem tsANPrice_eq_spot_integral_Ioi_of_pos_beta
    {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1)
    (hlamPos1 : 1 ≤ lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1)
    (hlamNeg : 0 < lamNeg) (hT : 0 < T) :
    tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      S₀ * Real.exp ((ζ - q) * T) *
        ∫ x in Set.Ioi (-logForwardMoneyness S₀ K r q ζ T),
          Real.exp x * tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg x := by
  rw [tsANPrice_eq_integral_Ioi_aux hS₀ hK hαPos hβPos0.le hβPos1 (zero_lt_one.trans_le hlamPos1)
    hαNeg hβNeg0 hβNeg1 hlamNeg hT]
  congr 1; rw [logForwardMoneyness_def, show Real.log (S₀ / K) + (r - q + ζ) * T - r * T =
    Real.log (S₀ / K) + (ζ - q) * T by ring, Real.exp_add, Real.exp_log (div_pos hS₀ hK)]
  field_simp [hK.ne']

end Papers.arxiv_2510_01211
