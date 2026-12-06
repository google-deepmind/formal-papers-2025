module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan T. Barron, "A Power Transform",
   arXiv:2502.10647 (v1), https://arxiv.org/abs/2502.10647. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10647.Defs
public import PaperLib.Analysis.Convolution.ChenMangasarian.CanonicalKernels
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Probability Distributions from Barron's Power Transform (`arXiv:2502.10647v1`)

Formalizes Section 4 (`sec:prob`, L196-219) and the `x_max` tail cutoff (Section 9, L445) of
Jonathan T. Barron's *A Power Transform*: non-integrability (`λ < -1`), integrability and unit
normalization (`λ ≥ -1`), open/compact support (`λ > 1`), closed forms (`λ ∈ {+∞, 0, -1/2, -1}`),
the `c → 0⁺` Dirac-delta collapse of `P(·, -1/2, c)` and Laplace limit of `smoothLaplacePDFReal`,
Student's t comparison, and the JAX `x_max` identity.

## Formalization notes

* `not_tendsto_powerProbDensity_neg_half_eq_laplacePDFReal` refutes the literal reading of
  `main.tex:209` for the single-parameter density `P(x, -1/2, c)`: as `c → 0⁺`, `P(0, -1/2, c) → +∞`
  (`tendsto_powerProbDensity_neg_half_zero`), `P(x, -1/2, c) → 0` for `x ≠ 0`
  (`tendsto_powerProbDensity_neg_half_ne_zero`), and `P(·, -1/2, c)` converges weakly to a Dirac
  delta at `0` (`tendsto_integral_powerProbDensity_neg_half_mul`). Separating the Laplace scale
  `b > 0` from the smoothing parameter `c > 0` by normalizing `exp (-(c * ρ(x, -1/2, c)) / b)`
  gives the true normalized PDF `smoothLaplacePDFReal`, which integrates to `1`, specializes to
  `P(x, -1/2, c)` at `b = c`, and converges to `laplacePDFReal 0 b x` as `c → 0⁺`
  (`tendsto_smoothLaplace_eq_laplacePDFReal`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_10647

open Real Set MeasureTheory Filter
open scoped Topology NNReal

/-! ### 1. Basic Properties and Normalization of `powerUnnormDensity` and `powerProbDensity` -/

/-- The unnormalized density `powerUnnormDensity` is everywhere nonnegative. -/
theorem powerUnnormDensity_nonneg (x : ℝ) (lam : EReal) (c : ℝ) :
    0 ≤ powerUnnormDensity x lam c := by
  rw [powerUnnormDensity_def]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]

/-- The unnormalized density `powerUnnormDensity` is even in `x`. -/
theorem powerUnnormDensity_even (x : ℝ) (lam : EReal) (c : ℝ) :
    powerUnnormDensity (-x) lam c = powerUnnormDensity x lam c := by
  have hsq : (2⁻¹ : ℝ) * (-x / c) ^ 2 = (2⁻¹ : ℝ) * (x / c) ^ 2 := by ring
  by_cases h : MemDomain ((2⁻¹ : ℝ) * (x / c) ^ 2) lam
  · rw [powerUnnormDensity_of_mem (hsq ▸ h), powerUnnormDensity_of_mem h, powerLoss_apply,
      powerLoss_apply, show (1 / 2 : ℝ) * (-x / c) ^ 2 = (1 / 2 : ℝ) * (x / c) ^ 2 by ring]
  · rw [powerUnnormDensity_of_not_mem (hsq ▸ h), powerUnnormDensity_of_not_mem h]

/-- Rescaling identity for the unnormalized density. -/
theorem powerUnnormDensity_rescale (x : ℝ) (lam : EReal) (c : ℝ) :
    powerUnnormDensity x lam c = powerUnnormDensity (x / c) lam 1 := by
  by_cases h : MemDomain ((2⁻¹ : ℝ) * (x / c) ^ 2) lam
  · rw [powerUnnormDensity_of_mem h, powerUnnormDensity_of_mem (by rwa [div_one]),
      powerLoss_apply, powerLoss_apply, div_one]
  · rw [powerUnnormDensity_of_not_mem h, powerUnnormDensity_of_not_mem (by rwa [div_one])]

private lemma neg_one_coe : (-1 : EReal) = ((-1 : ℝ) : EReal) := by simp
private lemma one_coe : (1 : EReal) = ((1 : ℝ) : EReal) := EReal.coe_one.symm
private lemma neg_one_le_one : (-1 : EReal) ≤ (1 : EReal) := by
  rw [neg_one_coe, one_coe, EReal.coe_le_coe_iff]; norm_num
private lemma one_lt_top : (1 : EReal) < ⊤ := one_coe ▸ EReal.coe_lt_top 1

private lemma toReal_gt_one {lam : EReal} (hgt : (1 : EReal) < lam) (htop : lam ≠ ⊤) :
    (lam.toReal : EReal) = lam ∧ 1 < lam.toReal := by
  have hcoe := EReal.coe_toReal htop (fun h ↦ absurd hgt (not_lt_of_ge (h ▸ bot_le)))
  exact ⟨hcoe, EReal.coe_lt_coe_iff.mp (by rwa [hcoe, ← one_coe])⟩

private lemma memDomain_of_le_one {u : ℝ} (hu : 0 ≤ u) {lam : EReal} (hlam : lam ≤ 1) :
    MemDomain u lam := by
  induction lam using EReal.rec with
  | bot => exact memDomain_bot u
  | top => exact absurd hlam (not_le_of_gt one_lt_top)
  | coe l =>
    have hl : l ≤ 1 := EReal.coe_le_coe_iff.mp (one_coe ▸ hlam)
    rcases lt_trichotomy l 0 with hl0 | rfl | hl0
    · by_cases hl1 : l = -1
      · subst hl1; rw [← neg_one_coe, memDomain_neg_one]; linarith
      · have hd : u / l ≤ 0 := div_nonpos_of_nonneg_of_nonpos hu hl0.le
        rw [memDomain_coe_neg_ne_neg_one hl0 hl1]; linarith
    · exact (EReal.coe_zero ▸ memDomain_zero u : MemDomain u ((0 : ℝ) : EReal))
    · by_cases hl1 : l = 1
      · subst hl1; exact one_coe ▸ memDomain_one u
      · rw [memDomain_coe_pos_ne_one hl0 hl1]
        linarith [mul_nonneg (div_nonneg (sub_nonneg.mpr hl) hl0.le) hu]

/-- When `λ < -1`, `powerUnnormDensity · λ c` is bounded below by a positive constant, hence not
integrable on `ℝ`. -/
theorem not_integrable_powerUnnormDensity_of_lt_neg_one {lam : EReal} (hlam : lam < (-1 : EReal))
    (c : ℝ) : ¬ Integrable (fun x ↦ powerUnnormDensity x lam c) := by
  have hle1 : lam ≤ 1 := hlam.le.trans neg_one_le_one
  have hbound : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, C ≤ powerUnnormDensity x lam c := by
    induction lam using EReal.rec with
    | bot =>
      refine ⟨Real.exp (-1), Real.exp_pos _, fun x ↦ ?_⟩
      rw [powerUnnormDensity_of_mem (memDomain_of_le_one (by positivity) hle1), powerLoss_apply,
        powerTransform_bot]
      exact Real.exp_le_exp.mpr (by linarith [Real.exp_pos (-((1 / 2 : ℝ) * (x / c) ^ 2))])
    | top => exact absurd hlam (not_lt_of_ge (neg_one_le_one.trans one_lt_top.le))
    | coe l =>
      have hl : l < -1 := EReal.coe_lt_coe_iff.mp (neg_one_coe ▸ hlam)
      have hl0 : l < 0 := (by linarith); have hlp1 : l + 1 < 0 := by linarith
      refine ⟨Real.exp (-(l / (l + 1))), Real.exp_pos _, fun x ↦ ?_⟩
      rw [powerUnnormDensity_of_mem (memDomain_of_le_one (by positivity) hle1), powerLoss_apply,
        powerTransform_coe_neg_ne_neg_one hl0 hl.ne]
      have hd : (1 / 2 : ℝ) * (x / c) ^ 2 / l ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (by positivity) hl0.le
      have hr0 : 0 < (1 - (1 / 2 : ℝ) * (x / c) ^ 2 / l) ^ (l + 1) :=
        Real.rpow_pos_of_pos (by linarith) _
      exact Real.exp_le_exp.mpr (by nlinarith [div_pos_of_neg_of_neg hl0 hlp1])
  rcases hbound with ⟨C, hC0, hC⟩; intro hint
  have hc := hint.mono' aestronglyMeasurable_const (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_pos hC0]; exact hC x)
  have hlt := (((integrable_const_iff (c := C)).mp hc).resolve_left hC0.ne').measure_univ_lt_top
  simp at hlt

private lemma one_add_rpow_le_one_add_mul {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) :
    (1 + t) ^ p ≤ 1 + p * t := by
  have h := Real.geom_mean_le_arith_mean2_weighted hp0 (sub_nonneg.mpr hp1)
    (by positivity : 0 ≤ 1 + t) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one] at h; linarith

private lemma log_one_add_le_powerTransform {u : ℝ} (hu : 0 ≤ u) {lam : EReal}
    (hlo : (-1 : EReal) ≤ lam) (hhi : lam ≤ 1) :
    Real.log (1 + u) ≤ powerTransform u lam := by
  have hlog : Real.log (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
  induction lam using EReal.rec with
  | bot => exact absurd hlo (not_le_of_gt (neg_one_coe ▸ EReal.bot_lt_coe (-1)))
  | top => exact absurd hhi (not_le_of_gt one_lt_top)
  | coe l =>
    have hl_lo : -1 ≤ l := EReal.coe_le_coe_iff.mp (neg_one_coe ▸ hlo)
    have hl_hi : l ≤ 1 := EReal.coe_le_coe_iff.mp (one_coe ▸ hhi)
    rcases lt_trichotomy l 0 with hl0 | rfl | hl0
    · by_cases hl1 : l = -1
      · subst hl1; rw [← neg_one_coe, powerTransform_neg_one]
      · have hlp1 : 0 < l + 1 := lt_of_le_of_ne (by linarith) (fun h ↦ hl1 (by linarith))
        rw [powerTransform_coe_neg_ne_neg_one hl0 hl1]
        let F : ℝ → ℝ := fun t ↦ -(l / (l + 1)) * ((1 - t / l) ^ (l + 1) - 1) - Real.log (1 + t)
        have hpos : ∀ t ∈ Ici (0 : ℝ), 0 < 1 - t / l := fun t ht ↦ by
          have hd := div_nonpos_of_nonneg_of_nonpos (mem_Ici.mp ht) hl0.le; linarith
        have hcont : ContinuousOn F (Ici 0) :=
          (continuousOn_const.mul ((ContinuousOn.rpow_const (continuous_const.sub
            (continuous_id.div_const l)).continuousOn (fun _ _ ↦ Or.inr hlp1.le)).sub
            continuousOn_const)).sub (ContinuousOn.log (continuous_const.add
            continuous_id).continuousOn fun t ht ↦ by linarith [mem_Ici.mp ht])
        have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F ((1 - t / l) ^ l - (1 + t)⁻¹) t :=
          fun t ht ↦ by
            have ht0 := mem_Ioi.mp ht
            convert (((((((hasDerivAt_id' t).div_const l).const_sub 1).rpow_const
              (Or.inl (hpos t ht0.le).ne')).sub_const 1).const_mul (-(l / (l + 1)))).sub
              (by simpa using ((hasDerivAt_id' t).const_add 1).log (by linarith))) using 1
            rw [show l + 1 - 1 = l by ring]; field_simp [hl0.ne, hlp1.ne]
        have hdiff : DifferentiableOn ℝ F (interior (Ici 0)) := by
          rw [interior_Ici]
          exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
        have hnonneg : ∀ t ∈ interior (Ici 0), 0 ≤ deriv F t := by
          rw [interior_Ici]; intro t ht; have ht0 := mem_Ioi.mp ht
          rw [(hderiv t ht).deriv, show (1 - t / l) ^ l = ((1 - t / l) ^ (-l))⁻¹ by
            rw [← Real.rpow_neg (hpos t ht0.le).le, neg_neg]]
          have hpow := one_add_rpow_le_one_add_mul (by linarith : 0 ≤ -l) (by linarith : -l ≤ 1)
            (div_nonneg ht0.le (by linarith : 0 ≤ -l))
          rw [show 1 + t / (-l) = 1 - t / l by ring,
            show (-l) * (t / (-l)) = t by field_simp [hl0.ne]] at hpow
          linarith [inv_anti₀ (Real.rpow_pos_of_pos (hpos t ht0.le) (-l)) hpow]
        have hle := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hnonneg
          (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
        rw [show F 0 = 0 by simp [F]] at hle; dsimp only [F] at hle; linarith
    · rw [EReal.coe_zero, powerTransform_zero_param]; exact hlog
    · by_cases hl1 : l = 1
      · subst hl1; rw [← one_coe, powerTransform_one]; linarith [Real.add_one_le_exp u]
      · have hp0 : 0 < 1 - l := sub_pos.mpr (lt_of_le_of_ne hl_hi hl1)
        rw [powerTransform_coe_pos_ne_one hl0 hl1]
        set y : ℝ := (1 - l) / l * u; set X : ℝ := (1 + y) ^ (1 / (1 - l)) - 1
        have hy : 0 ≤ y := mul_nonneg (div_nonneg hp0.le hl0.le) hu
        have hX0 : 0 ≤ X := sub_nonneg.mpr (Real.one_le_rpow (by linarith) (by positivity))
        have hpow_eq : (1 + X) ^ (1 - l) = 1 + y := by
          rw [show 1 + X = (1 + y) ^ (1 / (1 - l)) by dsimp [X]; ring,
            ← Real.rpow_mul (by positivity)]; simp [hp0.ne']
        have hineq := one_add_rpow_le_one_add_mul hp0.le (by linarith) hX0
        have hmul := mul_le_mul_of_nonneg_left (by linarith : y ≤ (1 - l) * X)
          (div_pos hl0 hp0).le
        rw [show l / (1 - l) * y = u by dsimp [y]; field_simp [hl0.ne', hp0.ne'],
          show l / (1 - l) * ((1 - l) * X) = l * X by field_simp [hp0.ne']] at hmul
        exact hlog.trans hmul

private lemma powerUnnormDensity_neg_one_eq (x c : ℝ) :
    powerUnnormDensity x (-1 : EReal) c = (1 + (2⁻¹ : ℝ) * (x / c) ^ 2)⁻¹ := by
  rw [powerUnnormDensity_of_mem (memDomain_of_le_one (by positivity) neg_one_le_one),
    powerLoss_apply, one_div, powerTransform_neg_one, Real.exp_neg, Real.exp_log (by positivity)]

private lemma powerUnnormDensity_neg_one_eq_cauchy {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    powerUnnormDensity x (-1 : EReal) c = (|c| * π * √2) *
      ProbabilityTheory.cauchyPDFReal 0 (⟨|c| * √2, by positivity⟩ : ℝ≥0) x := by
  let γ : ℝ≥0 := ⟨|c| * √2, by positivity⟩
  change _ = (|c| * π * √2) * ProbabilityTheory.cauchyPDFReal 0 γ x
  rw [powerUnnormDensity_neg_one_eq, ProbabilityTheory.cauchyPDFReal_def', sub_zero]
  simp only [NNReal.coe_inv, show (γ : ℝ) = |c| * √2 from rfl,
    show (x / (|c| * √2)) ^ 2 = 2⁻¹ * (x / c) ^ 2 by
      rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt zero_le_two]; ring]
  field_simp [(mul_pos (abs_pos.mpr hc) (Real.sqrt_pos.mpr two_pos)).ne', Real.pi_ne_zero]

private lemma measurable_powerUnnormDensity (lam : EReal) (c : ℝ) :
    Measurable (fun x : ℝ ↦ powerUnnormDensity x lam c) := by
  have hu : Measurable (fun x : ℝ ↦ (1 / 2 : ℝ) * (x / c) ^ 2) := by fun_prop
  have hm_f : Measurable (fun u : ℝ ↦ powerTransform u lam) := by
    simp_rw [powerTransform_def]; split_ifs <;> fun_prop
  have hm_d : MeasurableSet {u : ℝ | MemDomain u lam} := by
    simp only [memDomain_def]; split_ifs <;>
      first | exact MeasurableSet.univ | exact measurableSet_lt (by fun_prop) (by fun_prop)
  simp_rw [powerUnnormDensity_def, powerLoss_apply]
  exact Measurable.ite (hm_d.preimage hu) (hm_f.comp hu).neg.exp measurable_const

/-! ### 2. Support Radius and Integrability -/

/-- Support radius of the normalized power-transform distribution for `λ > 1`. -/
@[nolint defsWithUnderscore]
def probSupportRadius (lam : EReal) (c : ℝ) : ℝ :=
  if lam = ⊤ then |c| * √2 else |c| * √(2 * lam.toReal / (lam.toReal - 1))

/-- Definitional unfolding of `probSupportRadius`. -/
theorem probSupportRadius_def (lam : EReal) (c : ℝ) : probSupportRadius lam c =
    if lam = ⊤ then |c| * √2 else |c| * √(2 * lam.toReal / (lam.toReal - 1)) := by rfl

/-- Evaluation of `probSupportRadius` at `λ = +∞`. -/
@[simp] theorem probSupportRadius_top (c : ℝ) : probSupportRadius ⊤ c = |c| * √2 := by
  simp [probSupportRadius_def]

/-- Evaluation of `probSupportRadius` at a finite parameter `l : ℝ`. -/
@[simp] theorem probSupportRadius_coe (l c : ℝ) :
    probSupportRadius (l : EReal) c = |c| * √(2 * l / (l - 1)) := by
  simp [probSupportRadius_def, EReal.coe_ne_top l]

/-- Positivity of `probSupportRadius` when `λ > 1` and `c ≠ 0`. -/
theorem probSupportRadius_pos {lam : EReal} (hlam : (1 : EReal) < lam) {c : ℝ} (hc : c ≠ 0) :
    0 < probSupportRadius lam c := by
  by_cases htop : lam = ⊤
  · subst htop; rw [probSupportRadius_top]
    exact mul_pos (abs_pos.mpr hc) (Real.sqrt_pos.mpr two_pos)
  · obtain ⟨hcoe, hl⟩ := toReal_gt_one hlam htop; rw [← hcoe, probSupportRadius_coe]
    exact mul_pos (abs_pos.mpr hc) (Real.sqrt_pos.mpr (div_pos (by linarith) (sub_pos.mpr hl)))

private lemma sq_div_lt_iff_abs_lt {x c r : ℝ} (hc : c ≠ 0) (hr : 0 ≤ r) :
    (x / c) ^ 2 < r ↔ |x| < |c| * √r := by
  have hsq : (|c| * √r) ^ 2 = r * c ^ 2 := by rw [mul_pow, sq_abs, Real.sq_sqrt hr, mul_comm]
  rw [div_pow, div_lt_iff₀ (sq_pos_of_ne_zero hc), ← hsq, sq_lt_sq,
    abs_of_nonneg (by positivity : 0 ≤ |c| * √r)]

private lemma memDomain_half_sq_div_iff_of_one_lt {lam : EReal} (hlam : (1 : EReal) < lam)
    {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    MemDomain ((2⁻¹ : ℝ) * (x / c) ^ 2) lam ↔
      x ∈ Ioo (-probSupportRadius lam c) (probSupportRadius lam c) := by
  rw [mem_Ioo, ← abs_lt]
  by_cases htop : lam = ⊤
  · subst htop; rw [memDomain_top, probSupportRadius_top, ← sq_div_lt_iff_abs_lt hc zero_le_two]
    constructor <;> intro h <;> linarith
  · obtain ⟨hcoe, hl⟩ := toReal_gt_one hlam htop
    set l : ℝ := lam.toReal; have hlm1 : 0 < l - 1 := sub_pos.mpr hl
    rw [← hcoe, memDomain_coe_pos_ne_one (by linarith) hl.ne', probSupportRadius_coe,
      ← sq_div_lt_iff_abs_lt hc (div_nonneg (by linarith) hlm1.le),
      show 1 + (1 - l) / l * (2⁻¹ * (x / c) ^ 2) =
        (l - 1) / (2 * l) * (2 * l / (l - 1) - (x / c) ^ 2) by
        field_simp [(by linarith : l ≠ 0), hlm1.ne']; ring]
    have hpos : 0 < (l - 1) / (2 * l) := div_pos hlm1 (by linarith)
    exact ⟨fun h ↦ by linarith [pos_of_mul_pos_right h hpos.le],
      fun h ↦ mul_pos hpos (sub_pos.mpr h)⟩

/-- For `λ ≥ -1` and `c ≠ 0`, `powerUnnormDensity · λ c` is integrable on `ℝ`. -/
theorem integrable_powerUnnormDensity {lam : EReal} (hlam : (-1 : EReal) ≤ lam) {c : ℝ}
    (hc : c ≠ 0) : Integrable (fun x ↦ powerUnnormDensity x lam c) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ powerUnnormDensity x lam c) volume :=
    (measurable_powerUnnormDensity lam c).aestronglyMeasurable
  by_cases hgt : (1 : EReal) < lam
  · have hind : Integrable ((Icc (-probSupportRadius lam c) (probSupportRadius lam c)).indicator
        (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    refine hind.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (powerUnnormDensity_nonneg x lam c)]
    by_cases hx : MemDomain ((2⁻¹ : ℝ) * (x / c) ^ 2) lam
    · rw [indicator_of_mem (Ioo_subset_Icc_self
        ((memDomain_half_sq_div_iff_of_one_lt hgt hc x).mp hx)),
        powerUnnormDensity_of_mem hx, powerLoss_apply, Real.exp_le_one_iff, neg_nonpos]
      by_cases htop : lam = ⊤
      · subst htop; rw [memDomain_top] at hx; rw [powerTransform_top]
        exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith [sq_nonneg (x / c)]))
      · obtain ⟨hcoe, hl⟩ := toReal_gt_one hgt htop; set l : ℝ := lam.toReal
        rw [← hcoe, powerTransform_coe_pos_ne_one (by linarith) hl.ne', one_div]
        rw [← hcoe, memDomain_coe_pos_ne_one (by linarith) hl.ne'] at hx
        have h1ml : 1 - l ≤ 0 := by linarith
        have := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h1ml (by linarith))
          (by positivity : 0 ≤ (2⁻¹ : ℝ) * (x / c) ^ 2)
        have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx (by linarith)
          (div_nonpos_of_nonneg_of_nonpos zero_le_one h1ml)
        exact mul_nonneg (by linarith) (sub_nonneg.mpr h1)
    · rw [powerUnnormDensity_of_not_mem hx]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · have hle1 : lam ≤ 1 := not_lt.mp hgt
    have hcauchy : Integrable (fun x : ℝ ↦ powerUnnormDensity x (-1 : EReal) c) := by
      simp_rw [powerUnnormDensity_neg_one_eq_cauchy hc]
      exact (ProbabilityTheory.integrable_cauchyPDFReal 0).const_mul _
    refine hcauchy.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (powerUnnormDensity_nonneg x lam c),
      powerUnnormDensity_of_mem (memDomain_of_le_one (by positivity) hle1),
      powerUnnormDensity_neg_one_eq, powerLoss_apply,
      ← Real.exp_log (by positivity : 0 < 1 + (2⁻¹ : ℝ) * (x / c) ^ 2), ← Real.exp_neg, ← one_div]
    exact Real.exp_le_exp.mpr
      (neg_le_neg (log_one_add_le_powerTransform (by positivity) hlam hle1))

/-- Strict positivity of the partition function `Z(λ)` for `λ ≥ -1`. -/
theorem powerNormConst_pos {lam : EReal} (hlam : (-1 : EReal) ≤ lam) :
    0 < powerNormConst lam := by
  rw [powerNormConst_def, integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x ↦ powerUnnormDensity_nonneg x lam 1)
    (integrable_powerUnnormDensity hlam one_ne_zero)]
  have hsub : Ioo (-1 : ℝ) 1 ⊆ Function.support (fun x ↦ powerUnnormDensity x lam 1) := by
    intro x hx
    have hmem : MemDomain ((2⁻¹ : ℝ) * (x / 1) ^ 2) lam := by
      by_cases hgt : (1 : EReal) < lam
      · rw [memDomain_half_sq_div_iff_of_one_lt hgt one_ne_zero, mem_Ioo]
        have h1R : 1 ≤ probSupportRadius lam 1 := by
          by_cases htop : lam = ⊤
          · subst htop; rw [probSupportRadius_top, abs_one, one_mul]
            exact Real.one_le_sqrt.mpr (by norm_num)
          · obtain ⟨hcoe, hl⟩ := toReal_gt_one hgt htop
            rw [← hcoe, probSupportRadius_coe, abs_one, one_mul]
            exact Real.one_le_sqrt.mpr (by rw [le_div_iff₀ (sub_pos.mpr hl)]; linarith)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · exact memDomain_of_le_one (by positivity) (not_lt.mp hgt)
    rw [Function.mem_support, powerUnnormDensity_of_mem hmem]; exact (Real.exp_pos _).ne'
  exact lt_of_lt_of_le (isOpen_Ioo.measure_pos volume ⟨0, by norm_num⟩) (measure_mono hsub)

/-- Nonnegativity of `powerProbDensity x λ c` for `0 ≤ c`. -/
theorem powerProbDensity_nonneg (x : ℝ) (lam : EReal) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ powerProbDensity x lam c :=
  powerProbDensity_apply x lam c ▸ div_nonneg (powerUnnormDensity_nonneg x lam c) (mul_nonneg hc
    (powerNormConst_def lam ▸ integral_nonneg fun y ↦ powerUnnormDensity_nonneg y lam 1))

/-- Evenness of `powerProbDensity` in `x`. -/
theorem powerProbDensity_even (x : ℝ) (lam : EReal) (c : ℝ) :
    powerProbDensity (-x) lam c = powerProbDensity x lam c := by
  simp only [powerProbDensity_apply, powerUnnormDensity_even]

/-- Integrability of `powerProbDensity · λ c` for `λ ≥ -1`. -/
theorem integrable_powerProbDensity {lam : EReal} (hlam : (-1 : EReal) ≤ lam) (c : ℝ) :
    Integrable (fun x ↦ powerProbDensity x lam c) := by
  by_cases hc : c = 0
  · subst hc; simp only [powerProbDensity_apply, zero_mul, div_zero]; exact integrable_zero ..
  · simp_rw [powerProbDensity_apply]; exact (integrable_powerUnnormDensity hlam hc).div_const _

/-- Unit normalization: `∫ x, P(x, λ, c) = 1` for `λ ≥ -1` and `0 < c`. -/
theorem integral_powerProbDensity_eq_one {lam : EReal} (hlam : (-1 : EReal) ≤ lam)
    {c : ℝ} (hc : 0 < c) : ∫ x : ℝ, powerProbDensity x lam c = 1 := by
  have hden : c * powerNormConst lam ≠ 0 := (mul_pos hc (powerNormConst_pos hlam)).ne'
  rw [show (fun x : ℝ ↦ powerProbDensity x lam c) =
      fun x : ℝ ↦ powerUnnormDensity (x / c) lam 1 / (c * powerNormConst lam) by
      ext x; rw [powerProbDensity_apply, powerUnnormDensity_rescale],
    integral_div, Measure.integral_comp_div (fun y ↦ powerUnnormDensity y lam 1) c,
    smul_eq_mul, abs_of_pos hc, ← powerNormConst_def, div_self hden]

/-- Support of `P(·, λ, c)` is `(-probSupportRadius λ c, probSupportRadius λ c)` for `λ > 1`. -/
theorem support_powerProbDensity_of_one_lt {lam : EReal} (hlam : (1 : EReal) < lam)
    {c : ℝ} (hc : c ≠ 0) :
    Function.support (fun x ↦ powerProbDensity x lam c) =
      Ioo (-probSupportRadius lam c) (probSupportRadius lam c) := by
  have hden : c * powerNormConst lam ≠ 0 :=
    mul_ne_zero hc (powerNormConst_pos (neg_one_le_one.trans hlam.le)).ne'
  ext x; rw [Function.mem_support, powerProbDensity_apply, div_ne_zero_iff, and_iff_left hden,
    ← memDomain_half_sq_div_iff_of_one_lt hlam hc x]
  exact ⟨fun hne ↦ by by_contra hx; exact hne (powerUnnormDensity_of_not_mem hx),
    fun hx ↦ by rw [powerUnnormDensity_of_mem hx]; exact (Real.exp_pos _).ne'⟩

/-- When `λ > 1`, `x ↦ P(x, λ, c)` has compact support. -/
theorem hasCompactSupport_powerProbDensity_of_one_lt {lam : EReal} (hlam : (1 : EReal) < lam)
    (c : ℝ) : HasCompactSupport (fun x ↦ powerProbDensity x lam c) := by
  by_cases hc : c = 0
  · subst hc; simp_rw [powerProbDensity_apply, zero_mul, div_zero]; exact HasCompactSupport.zero
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -probSupportRadius lam c) (b := probSupportRadius lam c)) ?_
    rw [support_powerProbDensity_of_one_lt hlam hc]; exact Ioo_subset_Icc_self

/-! ### 3. Special Probability Distributions (`λ = +∞, 0, -1/2, -1`) -/

private lemma powerUnnormDensity_top_eq (x c : ℝ) :
    powerUnnormDensity x ⊤ c = max 0 (1 - 1 / 2 * (x / c) ^ 2) := by
  by_cases hx : (1 / 2 : ℝ) * (x / c) ^ 2 < 1
  · rw [powerUnnormDensity_of_mem (by rwa [memDomain_top, ← one_div]), powerLoss_apply,
      powerTransform_top, neg_neg, Real.exp_log (sub_pos.mpr hx), max_eq_right (by linarith)]
  · rw [powerUnnormDensity_of_not_mem (by rwa [memDomain_top, ← one_div]),
      max_eq_left (sub_nonpos.mpr (not_lt.mp hx))]

/-- Partition function for the Epanechnikov case `λ = +∞`: `Z(+∞) = 4 √2 / 3`. -/
theorem powerNormConst_top : powerNormConst ⊤ = 4 * √2 / 3 := by
  rw [powerNormConst_def]
  have hind : (fun x : ℝ ↦ powerUnnormDensity x ⊤ 1) =
      (Icc (-√2) √2).indicator (fun x : ℝ ↦ 1 - x ^ 2 / 2) := by
    ext x; rw [powerUnnormDensity_top_eq, div_one]
    by_cases hx : x ∈ Icc (-√2) √2
    · rw [indicator_of_mem hx,
        max_eq_right (by nlinarith [hx.1, hx.2, Real.sq_sqrt zero_le_two])]; ring
    · rw [indicator_of_notMem hx, max_eq_left]
      rcases not_and_or.mp hx with h | h <;>
        nlinarith [not_le.mp h, Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg 2]),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ x - x ^ 3 / 6) (fun x _ ↦ by
      convert (hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 3 x).div_const 6) using 1; ring)
      (Continuous.intervalIntegrable (by fun_prop) (-√2) √2),
    show (-√2) ^ 3 = -(√2 ^ 3) by ring,
    show √2 ^ 3 = 2 * √2 by rw [pow_succ, Real.sq_sqrt zero_le_two]]; ring

/-- Closed-form Epanechnikov density `P(x, +∞, c)` for `0 < c`. -/
theorem powerProbDensity_top {c : ℝ} (hc : 0 < c) (x : ℝ) :
    powerProbDensity x ⊤ c = 3 / (4 * c * √2) * max 0 (1 - 1 / 2 * (x / c) ^ 2) := by
  rw [powerProbDensity_apply, powerUnnormDensity_top_eq, powerNormConst_top]
  field_simp [hc.ne', (Real.sqrt_pos.mpr two_pos).ne']

/-- Identification of `powerProbDensity · +∞ c` with `MeasureTheory.epanechnikovKernel`. -/
theorem powerProbDensity_top_eq_epanechnikovKernel {c : ℝ} (hc : 0 < c) (x : ℝ) :
    powerProbDensity x ⊤ c = (c * √2)⁻¹ * MeasureTheory.epanechnikovKernel (x / (c * √2)) := by
  rw [powerProbDensity_top hc, MeasureTheory.epanechnikovKernel_apply,
    ← show |x / (c * √2)| ^ 2 = 1 / 2 * (x / c) ^ 2 by
      rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring]
  split_ifs with hx
  · rw [max_eq_right (sub_nonneg.mpr (by nlinarith [abs_nonneg (x / (c * √2))])), sq_abs]; ring
  · rw [max_eq_left (sub_nonpos.mpr (by nlinarith [not_le.mp hx, abs_nonneg (x / (c * √2))])),
      mul_zero, mul_zero]

/-- Partition function for the Normal case `λ = 0`: `Z(0) = √(2 π)`. -/
theorem powerNormConst_zero : powerNormConst (0 : EReal) = √(2 * π) := by
  rw [powerNormConst_def, show (fun x : ℝ ↦ powerUnnormDensity x (0 : EReal) 1) =
    fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) by
    ext x; rw [powerUnnormDensity_of_mem (memDomain_of_le_one (by positivity) (by norm_num)),
      powerLoss_apply, powerTransform_zero_param, div_one, neg_mul],
    integral_gaussian (1 / 2 : ℝ), mul_comm 2 π]; norm_num [div_eq_mul_inv]

/-- Closed-form Normal density `P(x, 0, c)` for `0 < c`. -/
theorem powerProbDensity_zero {c : ℝ} (hc : 0 < c) (x : ℝ) :
    powerProbDensity x (0 : EReal) c =
      (c * √(2 * π))⁻¹ * Real.exp (-(1 / 2) * (x / c) ^ 2) := by
  rw [powerProbDensity_apply, powerUnnormDensity_of_mem
    (memDomain_of_le_one (by positivity) (by norm_num)), powerLoss_apply,
    powerTransform_zero_param, powerNormConst_zero]
  field_simp [hc.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne']

/-- Identification of `powerProbDensity · 0 c` with `ProbabilityTheory.gaussianPDFReal`. -/
theorem powerProbDensity_zero_eq_gaussianPDFReal {c : ℝ} (hc : 0 < c) (x : ℝ) :
    powerProbDensity x (0 : EReal) c =
      ProbabilityTheory.gaussianPDFReal 0 (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) x := by
  let v : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩; change _ = ProbabilityTheory.gaussianPDFReal 0 v x
  rw [powerProbDensity_zero hc, ProbabilityTheory.gaussianPDFReal_def]; dsimp only
  rw [show (v : ℝ) = c ^ 2 from rfl, sub_zero, Real.sqrt_mul (by positivity : 0 ≤ 2 * π),
    Real.sqrt_sq hc.le, mul_comm √(2 * π) c]; congr 2; ring

private lemma powerUnnormDensity_neg_half_eq (x c : ℝ) :
    powerUnnormDensity x ((-1 / 2 : ℝ) : EReal) c =
      Real.exp 1 * Real.exp (-√(1 + (x / c) ^ 2)) := by
  rw [powerUnnormDensity_of_mem (memDomain_of_le_one (by positivity)
      (one_coe ▸ EReal.coe_le_coe_iff.mpr (by norm_num))), powerLoss_apply,
    powerTransform_coe_neg_ne_neg_one (by norm_num) (by norm_num),
    show -((-1 / 2 : ℝ) / (-1 / 2 + 1)) = 1 by norm_num, one_mul,
    show 1 - 1 / 2 * (x / c) ^ 2 / (-1 / 2 : ℝ) = 1 + (x / c) ^ 2 by ring,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, neg_sub, sub_eq_add_neg,
    Real.exp_add]

/-- Partition function for the Smooth Laplace case `λ = -1/2`: `Z(-1/2) = 2 e K₁(1)`. -/
theorem powerNormConst_neg_half :
    powerNormConst ((-1 / 2 : ℝ) : EReal) = 2 * Real.exp 1 * Real.besselK 1 1 := by
  rw [powerNormConst_def]; simp_rw [powerUnnormDensity_neg_half_eq, div_one, integral_const_mul]
  have hint : ∫ x : ℝ, Real.exp (-√(1 + x ^ 2)) = 2 * Real.besselK 1 1 := by
    rw [← setIntegral_univ, ← image_univ.trans Real.sinh_surjective.range_eq,
      integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ (fun t _ ↦
      (Real.hasDerivAt_sinh t).hasDerivWithinAt) Real.sinh_strictMono.injective.injOn,
      setIntegral_univ, show (fun t : ℝ ↦ |Real.cosh t| • Real.exp (-√(1 + Real.sinh t ^ 2))) =
        fun t : ℝ ↦ Real.exp (-1 * Real.cosh |t|) * Real.cosh (1 * |t|) by
        ext t; rw [smul_eq_mul, abs_of_pos (Real.cosh_pos t),
          show 1 + Real.sinh t ^ 2 = Real.cosh t ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq t],
          Real.sqrt_sq (Real.cosh_pos t).le, neg_one_mul, one_mul]
        rcases le_or_gt 0 t with ht | ht <;>
          [rw [abs_of_nonneg ht, mul_comm]; rw [abs_of_neg ht, Real.cosh_neg, mul_comm]],
      integral_comp_abs (f := fun t : ℝ ↦ Real.exp (-1 * Real.cosh t) * Real.cosh (1 * t)),
      ← Real.besselK_def]
  rw [hint]; ring

/-- Closed-form Smooth Laplace density `P(x, -1/2, c)` for `0 < c`. -/
theorem powerProbDensity_neg_half {c : ℝ} (hc : 0 < c) (x : ℝ) :
    powerProbDensity x ((-1 / 2 : ℝ) : EReal) c =
      (2 * c * Real.besselK 1 1)⁻¹ * Real.exp (-√(1 + (x / c) ^ 2)) := by
  rw [powerProbDensity_apply, powerUnnormDensity_neg_half_eq, powerNormConst_neg_half]
  field_simp [hc.ne', (Real.besselK_pos 1 zero_lt_one).ne', (Real.exp_pos 1).ne']

/-- Scale-rescaled Charbonnier loss `c * ρ(x, -1/2, c) = √(x² + c²) - c` for `0 < c`. -/
theorem mul_powerLoss_neg_half {c : ℝ} (hc : 0 < c) (x : ℝ) :
    c * powerLoss x ((-1 / 2 : ℝ) : EReal) c = √(x ^ 2 + c ^ 2) - c := by
  rw [powerLoss_apply, powerTransform_coe_neg_ne_neg_one (by norm_num) (by norm_num),
    show -((-1 / 2 : ℝ) / (-1 / 2 + 1)) = 1 by norm_num, one_mul,
    show 1 - (1 / 2 : ℝ) * (x / c) ^ 2 / (-1 / 2 : ℝ) = (x ^ 2 + c ^ 2) / c ^ 2 by
      field_simp [hc.ne']; ring,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity),
    Real.sqrt_sq hc.le]; field_simp [hc.ne']

/-- Smooth Laplace exponent limit: `√(x² + c²) - c → |x|` as `c → 0⁺`. -/
theorem tendsto_smoothLaplace_exponent (x : ℝ) :
    Tendsto (fun c : ℝ ↦ √(x ^ 2 + c ^ 2) - c) (𝓝[>] 0) (𝓝 |x|) := by
  simpa [Real.sqrt_sq_eq_abs] using ((by fun_prop :
    Continuous fun c : ℝ ↦ √(x ^ 2 + c ^ 2) - c).tendsto 0).mono_left nhdsWithin_le_nhds

/-- As `c → 0⁺`, `c * ρ(x, -1/2, c) → |x|`. -/
theorem tendsto_mul_powerLoss_neg_half (x : ℝ) :
    Tendsto (fun c : ℝ ↦ c * powerLoss x ((-1 / 2 : ℝ) : EReal) c) (𝓝[>] 0) (𝓝 |x|) :=
  (tendsto_smoothLaplace_exponent x).congr' (by
    filter_upwards [self_mem_nhdsWithin] with c hc; exact (mul_powerLoss_neg_half hc x).symm)

/-- At `x = 0`, the single-parameter Smooth Laplace density `P(0, -1/2, c)` blows up to `+∞`
as `c → 0⁺`. -/
theorem tendsto_powerProbDensity_neg_half_zero :
    Tendsto (fun c : ℝ ↦ powerProbDensity 0 ((-1 / 2 : ℝ) : EReal) c) (𝓝[>] 0) atTop := by
  have hconst : 0 < (2 * Real.besselK 1 1)⁻¹ * Real.exp (-1) :=
    mul_pos (inv_pos.mpr (mul_pos two_pos (Real.besselK_pos 1 zero_lt_one))) (Real.exp_pos (-1))
  refine (Tendsto.const_mul_atTop hconst tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [powerProbDensity_neg_half hc, zero_div, zero_pow two_ne_zero, add_zero, Real.sqrt_one]
  ring

/-- For `x ≠ 0`, `P(x, -1/2, c) → 0` as `c → 0⁺`. -/
theorem tendsto_powerProbDensity_neg_half_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun c : ℝ ↦ powerProbDensity x ((-1 / 2 : ℝ) : EReal) c) (𝓝[>] 0) (𝓝 0) := by
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have htop : Tendsto (fun c : ℝ ↦ |x| * c⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hxpos tendsto_inv_nhdsGT_zero
  have hlim : Tendsto (fun t : ℝ ↦ t ^ (1 : ℝ) * Real.exp (-(1 : ℝ) * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 one_pos
  have hprod : Tendsto (fun c : ℝ ↦ (2 * Real.besselK 1 1 * |x|)⁻¹ *
      ((|x| * c⁻¹) * Real.exp (-(|x| * c⁻¹)))) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.rpow_one, neg_one_mul, mul_zero] using
      (hlim.comp htop).const_mul (2 * Real.besselK 1 1 * |x|)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact powerProbDensity_nonneg x _ hc.le
  · filter_upwards [self_mem_nhdsWithin] with c hc
    rw [powerProbDensity_neg_half hc]
    have hsqrt : |x| * c⁻¹ ≤ √(1 + (x / c) ^ 2) := by
      rw [← Real.sqrt_sq (mul_nonneg (abs_nonneg x) (inv_nonneg.mpr hc.le))]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, sq_abs, div_eq_mul_inv, mul_pow]
      linarith
    have hexp : Real.exp (-√(1 + (x / c) ^ 2)) ≤ Real.exp (-(|x| * c⁻¹)) :=
      Real.exp_le_exp.mpr (neg_le_neg hsqrt)
    have hbK : 0 < 2 * Real.besselK 1 1 := mul_pos two_pos (Real.besselK_pos 1 zero_lt_one)
    have hnonneg : 0 ≤ (2 * c * Real.besselK 1 1)⁻¹ :=
      inv_nonneg.mpr (mul_pos (mul_pos two_pos hc) (Real.besselK_pos 1 zero_lt_one)).le
    calc
      (2 * c * Real.besselK 1 1)⁻¹ * Real.exp (-√(1 + (x / c) ^ 2))
        ≤ (2 * c * Real.besselK 1 1)⁻¹ * Real.exp (-(|x| * c⁻¹)) :=
          mul_le_mul_of_nonneg_left hexp hnonneg
      _ = (2 * Real.besselK 1 1 * |x|)⁻¹ * ((|x| * c⁻¹) * Real.exp (-(|x| * c⁻¹))) := by
          field_simp [hc.ne', hbK.ne', hxpos.ne']

/-- Counterexample (`main.tex:209`): the single-parameter Smooth Laplace density `P(x, -1/2, c)`
does not converge to any Laplace density `laplacePDFReal 0 b` as `c → 0⁺`. -/
theorem not_tendsto_powerProbDensity_neg_half_eq_laplacePDFReal :
    ¬ ∃ b : ℝ, 0 < b ∧ ∀ x : ℝ,
      Tendsto (fun c : ℝ ↦ powerProbDensity x ((-1 / 2 : ℝ) : EReal) c)
        (𝓝[>] 0) (𝓝 (TauCeti.Probability.laplacePDFReal 0 b x)) := by
  rintro ⟨b, _, h⟩
  have h1 := tendsto_powerProbDensity_neg_half_zero.eventually_gt_atTop
    (TauCeti.Probability.laplacePDFReal 0 b 0 + 1)
  have h2 := (h 0).eventually (gt_mem_nhds (lt_add_one (TauCeti.Probability.laplacePDFReal 0 b 0)))
  obtain ⟨c, hc1, hc2⟩ := (h1.and h2).exists
  linarith

/-- As `c → 0⁺`, `P(·, -1/2, c)` collapses weakly to a Dirac point mass at `0`: for every
bounded continuous function `φ`, `∫ x, P(x, -1/2, c) * φ x → φ 0`. -/
theorem tendsto_integral_powerProbDensity_neg_half_mul {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hbd : ∃ M : ℝ, ∀ x : ℝ, |φ x| ≤ M) :
    Tendsto (fun c : ℝ ↦ ∫ x : ℝ, powerProbDensity x ((-1 / 2 : ℝ) : EReal) c * φ x)
      (𝓝[>] 0) (𝓝 (φ 0)) := by
  obtain ⟨M, hM⟩ := hbd
  have hle : (-1 : EReal) ≤ ((-1 / 2 : ℝ) : EReal) := by
    rw [neg_one_coe, EReal.coe_le_coe_iff]; norm_num
  have hint1 : Integrable (fun u : ℝ ↦ powerProbDensity u ((-1 / 2 : ℝ) : EReal) 1) :=
    integrable_powerProbDensity hle 1
  have hdom : Integrable (fun u : ℝ ↦ M * powerProbDensity u ((-1 / 2 : ℝ) : EReal) 1) :=
    hint1.const_mul M
  have hlim : Tendsto (fun c : ℝ ↦ ∫ u : ℝ,
      powerProbDensity u ((-1 / 2 : ℝ) : EReal) 1 * φ (c * u))
      (𝓝[>] 0) (𝓝 (∫ u : ℝ, powerProbDensity u ((-1 / 2 : ℝ) : EReal) 1 * φ 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ M * powerProbDensity u ((-1 / 2 : ℝ) : EReal) 1)
      (Eventually.of_forall fun c ↦ hint1.aestronglyMeasurable.mul
        (hφ.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun c ↦ Eventually.of_forall fun u ↦ ?_) hdom
      (Eventually.of_forall fun u ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (powerProbDensity_nonneg u _ zero_le_one), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM (c * u)) (powerProbDensity_nonneg u _ zero_le_one)
    · have hcu : Tendsto (fun c : ℝ ↦ c * u) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_mul] using
          ((continuous_id.tendsto (0 : ℝ)).mul_const u).mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.mul ((hφ.tendsto 0).comp hcu)
  have hval : ∫ u : ℝ, powerProbDensity u ((-1 / 2 : ℝ) : EReal) 1 * φ 0 = φ 0 := by
    rw [integral_mul_const, integral_powerProbDensity_eq_one hle zero_lt_one, one_mul]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hfun : (fun x : ℝ ↦ powerProbDensity x ((-1 / 2 : ℝ) : EReal) c * φ x) =
      fun x : ℝ ↦ c⁻¹ * (powerProbDensity (x / c) ((-1 / 2 : ℝ) : EReal) 1 * φ (c * (x / c))) := by
    ext x
    rw [mul_div_cancel₀ x hc.ne', powerProbDensity_neg_half hc,
      powerProbDensity_neg_half zero_lt_one, div_one, mul_one]
    ring
  rw [hfun, integral_const_mul,
    Measure.integral_comp_div
      (fun u : ℝ ↦ powerProbDensity u ((-1 / 2 : ℝ) : EReal) 1 * φ (c * u)) c,
    smul_eq_mul, abs_of_pos hc, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- Normalized two-parameter Smooth Laplace probability density with Laplace scale `b` and
smoothing parameter `c`, obtained by normalizing `exp (-(c * ρ(x, -1/2, c)) / b)`
(Section 4, L206–209). -/
@[nolint defsWithUnderscore]
def smoothLaplacePDFReal (x b c : ℝ) : ℝ :=
  (∫ u : ℝ, Real.exp (-(c * powerLoss u ((-1 / 2 : ℝ) : EReal) c) / b))⁻¹ *
    Real.exp (-(c * powerLoss x ((-1 / 2 : ℝ) : EReal) c) / b)

/-- Definitional unfolding of `smoothLaplacePDFReal`. -/
theorem smoothLaplacePDFReal_def (x b c : ℝ) :
    smoothLaplacePDFReal x b c =
      (∫ u : ℝ, Real.exp (-(c * powerLoss u ((-1 / 2 : ℝ) : EReal) c) / b))⁻¹ *
        Real.exp (-(c * powerLoss x ((-1 / 2 : ℝ) : EReal) c) / b) := by
  rfl

/-- Nonnegativity of `smoothLaplacePDFReal`. -/
theorem smoothLaplacePDFReal_nonneg (x b c : ℝ) : 0 ≤ smoothLaplacePDFReal x b c :=
  mul_nonneg (inv_nonneg.mpr (integral_nonneg fun _ ↦ (Real.exp_pos _).le)) (Real.exp_pos _).le

/-- Evenness of `smoothLaplacePDFReal` in `x`. -/
theorem smoothLaplacePDFReal_even (x b c : ℝ) :
    smoothLaplacePDFReal (-x) b c = smoothLaplacePDFReal x b c := by
  simp only [smoothLaplacePDFReal_def, neg_div, powerLoss_apply, neg_sq]

/-- Normalizing integral `∫ x, exp (-√(x² + c²) / b) = 2 * c * K₁(c / b)` for `b, c > 0`. -/
theorem integral_exp_neg_sqrt_sq_add_sq_div {b c : ℝ} (_hb : 0 < b) (hc : 0 < c) :
    ∫ x : ℝ, Real.exp (-√(x ^ 2 + c ^ 2) / b) = 2 * c * Real.besselK 1 (c / b) := by
  have hbij : Function.Bijective (fun t : ℝ ↦ c * Real.sinh t) :=
    ⟨fun x y h ↦ Real.sinh_injective (mul_left_cancel₀ hc.ne' h), fun y ↦
      let ⟨t, ht⟩ := Real.sinh_surjective (y / c)
      ⟨t, by dsimp; rw [ht, mul_div_cancel₀ y hc.ne']⟩⟩
  rw [← setIntegral_univ, ← image_univ.trans hbij.surjective.range_eq,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ (fun t _ ↦
      ((Real.hasDerivAt_sinh t).const_mul c).hasDerivWithinAt) hbij.injective.injOn,
    setIntegral_univ]
  have hintegrand : (fun t : ℝ ↦ |c * Real.cosh t| •
      Real.exp (-√((c * Real.sinh t) ^ 2 + c ^ 2) / b)) =
      fun t : ℝ ↦ c * (Real.exp (-(c / b) * Real.cosh |t|) * Real.cosh (1 * |t|)) := by
    ext t
    have hch : (c * Real.sinh t) ^ 2 + c ^ 2 = (c * Real.cosh t) ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq t; nlinarith
    rw [smul_eq_mul, abs_of_pos (mul_pos hc (Real.cosh_pos t)), hch,
      Real.sqrt_sq (mul_pos hc (Real.cosh_pos t)).le, one_mul, Real.cosh_abs]
    ring_nf
  rw [hintegrand, integral_const_mul,
    integral_comp_abs (f := fun t : ℝ ↦ Real.exp (-(c / b) * Real.cosh t) * Real.cosh (1 * t)),
    ← Real.besselK_def]
  ring

/-- Normalizing integral of `exp (-(c * ρ(x, -1/2, c)) / b)` for `b, c > 0`. -/
theorem integral_exp_neg_mul_powerLoss_neg_half {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∫ x : ℝ, Real.exp (-(c * powerLoss x ((-1 / 2 : ℝ) : EReal) c) / b) =
      2 * c * Real.exp (c / b) * Real.besselK 1 (c / b) := by
  have hfun : (fun x : ℝ ↦ Real.exp (-(c * powerLoss x ((-1 / 2 : ℝ) : EReal) c) / b)) =
      fun x : ℝ ↦ Real.exp (c / b) * Real.exp (-√(x ^ 2 + c ^ 2) / b) := by
    ext x
    rw [mul_powerLoss_neg_half hc, neg_sub, sub_div, ← Real.exp_add]
    congr 1; ring
  rw [hfun, integral_const_mul, integral_exp_neg_sqrt_sq_add_sq_div hb hc]
  ring

/-- Closed-form Bessel representation of `smoothLaplacePDFReal` for `b, c > 0`. -/
theorem smoothLaplacePDFReal_eq_besselK {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (x : ℝ) :
    smoothLaplacePDFReal x b c =
      (2 * c * Real.besselK 1 (c / b))⁻¹ * Real.exp (-√(x ^ 2 + c ^ 2) / b) := by
  rw [smoothLaplacePDFReal_def, integral_exp_neg_mul_powerLoss_neg_half hb hc,
    mul_powerLoss_neg_half hc, neg_sub, sub_div, show c / b - √(x ^ 2 + c ^ 2) / b =
      c / b + (-√(x ^ 2 + c ^ 2) / b) by ring, Real.exp_add]
  have hbK : Real.besselK 1 (c / b) ≠ 0 := (Real.besselK_pos 1 (div_pos hc hb)).ne'
  field_simp [hc.ne', hbK, (Real.exp_pos (c / b)).ne']

/-- Specialization `b = c` recovers the single-parameter Smooth Laplace PDF `P(x, -1/2, c)`. -/
theorem smoothLaplacePDFReal_diag {c : ℝ} (hc : 0 < c) (x : ℝ) :
    smoothLaplacePDFReal x c c = powerProbDensity x ((-1 / 2 : ℝ) : EReal) c := by
  rw [smoothLaplacePDFReal_eq_besselK hc hc, powerProbDensity_neg_half hc, div_self hc.ne',
    neg_div, show √(x ^ 2 + c ^ 2) / c = √(1 + (x / c) ^ 2) by
      rw [← Real.sqrt_sq hc.le, ← Real.sqrt_div (by positivity), Real.sqrt_sq hc.le]
      congr 1; field_simp [hc.ne']; ring]

private lemma integrable_exp_neg_abs_div {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ Real.exp (-|x| / b)) := by
  have hlap : Integrable (fun x : ℝ ↦ (2 * b) * TauCeti.Probability.laplacePDFReal 0 b x) :=
    (TauCeti.Probability.integrable_laplacePDFReal (μ := 0) (b := b)).const_mul (2 * b)
  refine hlap.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.laplacePDFReal_of_pos hb, sub_zero,
    ← mul_assoc, mul_inv_cancel₀ (mul_pos two_pos hb).ne', one_mul]

/-- Integrability of `smoothLaplacePDFReal · b c` for `b, c > 0`. -/
theorem integrable_smoothLaplacePDFReal {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ smoothLaplacePDFReal x b c) := by
  simp_rw [smoothLaplacePDFReal_eq_besselK hb hc]
  refine Integrable.const_mul
    ((integrable_exp_neg_abs_div hb).mono' ?_ (Eventually.of_forall fun x ↦ ?_)) _
  · exact (by fun_prop :
      Continuous fun x : ℝ ↦ Real.exp (-√(x ^ 2 + c ^ 2) / b)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ?_) hb.le)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])

/-- Unit normalization: `∫ x, smoothLaplacePDFReal x b c = 1` for `b, c > 0`. -/
theorem integral_smoothLaplacePDFReal_eq_one {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∫ x : ℝ, smoothLaplacePDFReal x b c = 1 := by
  simp_rw [smoothLaplacePDFReal_def]
  rw [integral_const_mul, integral_exp_neg_mul_powerLoss_neg_half hb hc]
  have hpos : 0 < 2 * c * Real.exp (c / b) * Real.besselK 1 (c / b) :=
    mul_pos (mul_pos (mul_pos two_pos hc) (Real.exp_pos _)) (Real.besselK_pos 1 (div_pos hc hb))
  exact inv_mul_cancel₀ hpos.ne'

private lemma integral_exp_neg_abs_div {b : ℝ} (hb : 0 < b) :
    ∫ u : ℝ, Real.exp (-|u| / b) = 2 * b := by
  have ht : Tendsto (fun u : ℝ ↦ -b * Real.exp (-b⁻¹ * u)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ Real.exp (-b⁻¹ * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (inv_pos.mpr hb))
        tendsto_id)
    simpa using h0.const_mul (-b)
  have hint : IntegrableOn (fun u : ℝ ↦ Real.exp (-b⁻¹ * u)) (Ioi 0) := by
    refine (integrable_exp_neg_abs_div hb).integrableOn.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    dsimp only; rw [abs_of_pos hu]; ring_nf
  have hIoi : ∫ u in Ioi (0 : ℝ), Real.exp (-b⁻¹ * u) = b := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun u : ℝ ↦ -b * Real.exp (-b⁻¹ * u)) (f' := fun u : ℝ ↦ Real.exp (-b⁻¹ * u))
      (fun u _ ↦ (((hasDerivAt_id u).const_mul (-b⁻¹)).exp.const_mul (-b)).congr_deriv (by
        simp only [id_eq]; field_simp [hb.ne']))
      hint ht
    simpa using h
  have hfun : (fun u : ℝ ↦ Real.exp (-|u| / b)) = fun u : ℝ ↦ Real.exp (-b⁻¹ * |u|) := by
    ext u; congr 1; ring
  rw [hfun, integral_comp_abs (f := fun u : ℝ ↦ Real.exp (-b⁻¹ * u)), hIoi]

/-- Partition-integral limit as `c → 0⁺`: `∫ u, exp (-(c * ρ(u, -1/2, c)) / b) → 2 * b`. -/
theorem tendsto_integral_exp_neg_smoothLaplace_exponent {b : ℝ} (hb : 0 < b) :
    Tendsto (fun c : ℝ ↦ ∫ u : ℝ, Real.exp (-(c * powerLoss u ((-1 / 2 : ℝ) : EReal) c) / b))
      (𝓝[>] 0) (𝓝 (2 * b)) := by
  have hdom : Integrable (fun u : ℝ ↦ Real.exp (1 / b) * Real.exp (-|u| / b)) :=
    (integrable_exp_neg_abs_div hb).const_mul (Real.exp (1 / b))
  have hlim : Tendsto (fun c : ℝ ↦ ∫ u : ℝ, Real.exp (-(√(u ^ 2 + c ^ 2) - c) / b))
      (𝓝[>] 0) (𝓝 (∫ u : ℝ, Real.exp (-|u| / b))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ Real.exp (1 / b) * Real.exp (-|u| / b))
      (Eventually.of_forall fun c ↦
        (by fun_prop : Continuous fun u : ℝ ↦
          Real.exp (-(√(u ^ 2 + c ^ 2) - c) / b)).aestronglyMeasurable)
      ?_ hdom (Eventually.of_forall fun u ↦ ?_)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with c hc
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hu : |u| ≤ √(u ^ 2 + c ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
      have hnum : -(√(u ^ 2 + c ^ 2) - c) ≤ 1 - |u| := by linarith [hc.2]
      calc
        -(√(u ^ 2 + c ^ 2) - c) / b ≤ (1 - |u|) / b := div_le_div_of_nonneg_right hnum hb.le
        _ = 1 / b + -|u| / b := by ring
    · exact (Real.continuous_exp.tendsto _).comp
        ((tendsto_smoothLaplace_exponent u).neg.div_const b)
  rw [integral_exp_neg_abs_div hb] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  congr 1; ext u; rw [mul_powerLoss_neg_half hc u]

/-- Smooth Laplace density limit: for `b > 0`, `smoothLaplacePDFReal x b c → (2 b)⁻¹ exp (-|x| / b)`
as `c → 0⁺`. -/
theorem tendsto_smoothLaplace_density {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Tendsto (fun c : ℝ ↦ smoothLaplacePDFReal x b c)
      (𝓝[>] 0) (𝓝 ((2 * b)⁻¹ * Real.exp (-|x| / b))) := by
  have hinv : Tendsto (fun c : ℝ ↦
      (∫ u : ℝ, Real.exp (-(c * powerLoss u ((-1 / 2 : ℝ) : EReal) c) / b))⁻¹)
      (𝓝[>] 0) (𝓝 ((2 * b)⁻¹)) :=
    (tendsto_integral_exp_neg_smoothLaplace_exponent hb).inv₀ (mul_pos two_pos hb).ne'
  have hexp : Tendsto (fun c : ℝ ↦ Real.exp (-(c * powerLoss x ((-1 / 2 : ℝ) : EReal) c) / b))
      (𝓝[>] 0) (𝓝 (Real.exp (-|x| / b))) :=
    (Real.continuous_exp.tendsto _).comp ((tendsto_mul_powerLoss_neg_half x).neg.div_const b)
  exact hinv.mul hexp

/-- For `b > 0`, the normalized two-parameter Smooth Laplace PDF `smoothLaplacePDFReal x b c`
converges to `TauCeti.Probability.laplacePDFReal 0 b x` as `c → 0⁺`. -/
theorem tendsto_smoothLaplace_eq_laplacePDFReal {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Tendsto (fun c : ℝ ↦ smoothLaplacePDFReal x b c)
      (𝓝[>] 0) (𝓝 (TauCeti.Probability.laplacePDFReal 0 b x)) := by
  rw [TauCeti.Probability.laplacePDFReal_of_pos hb, sub_zero]
  exact tendsto_smoothLaplace_density hb x

/-- Partition function for the Cauchy case `λ = -1`: `Z(-1) = π √2`. -/
theorem powerNormConst_neg_one : powerNormConst (-1 : EReal) = π * √2 := by
  rw [powerNormConst_def]
  simp_rw [powerUnnormDensity_neg_one_eq_cauchy one_ne_zero, abs_one, one_mul, integral_const_mul]
  rw [ProbabilityTheory.integral_cauchyPDFReal_eq_one 0 (γ := (⟨√2, by positivity⟩ : ℝ≥0))
    (ne_of_apply_ne NNReal.toReal (Real.sqrt_pos.mpr two_pos).ne'), mul_one]

/-- Closed-form Cauchy density `P(x, -1, c)` for `0 < c`. -/
theorem powerProbDensity_neg_one {c : ℝ} (hc : 0 < c) (x : ℝ) :
    powerProbDensity x (-1 : EReal) c = (c * π * √2 * (1 + (1 / 2) * (x / c) ^ 2))⁻¹ := by
  rw [powerProbDensity_apply, powerUnnormDensity_neg_one_eq, powerNormConst_neg_one, one_div]
  field_simp [hc.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr two_pos).ne',
    (by positivity : 1 + 2⁻¹ * (x / c) ^ 2 ≠ 0)]

/-- Identification of `powerProbDensity · (-1) c` with `ProbabilityTheory.cauchyPDFReal`. -/
theorem powerProbDensity_neg_one_eq_cauchyPDFReal {c : ℝ} (hc : 0 < c) (x : ℝ) :
    powerProbDensity x (-1 : EReal) c =
      ProbabilityTheory.cauchyPDFReal 0 (⟨c * √2, by positivity⟩ : ℝ≥0) x := by
  let γ : ℝ≥0 := ⟨c * √2, by positivity⟩; change _ = ProbabilityTheory.cauchyPDFReal 0 γ x
  rw [powerProbDensity_neg_one hc, ProbabilityTheory.cauchyPDFReal_def', sub_zero]
  simp only [NNReal.coe_inv, show (γ : ℝ) = c * √2 from rfl,
    show (x / (c * √2)) ^ 2 = (1 / 2 : ℝ) * (x / c) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring, mul_inv_rev]; ring

/-! ### 4. Comparison with Student's t-Distribution and JAX `x_max` -/

/-- Exact Student's t match at `λ = -1`: `P(x, -1, c)` equals a rescaled `studentTPDFReal 1`. -/
theorem powerProbDensity_neg_one_eq_studentTPDFReal {c : ℝ} (hc : 0 < c) (x : ℝ) :
    powerProbDensity x (-1 : EReal) c =
      TauCeti.Probability.studentTPDFReal 1 (x / (c * √2)) / (c * √2) := by
  let γ : ℝ≥0 := ⟨c * √2, by positivity⟩
  rw [powerProbDensity_neg_one_eq_cauchyPDFReal hc, TauCeti.Probability.studentTPDFReal_one]
  change ProbabilityTheory.cauchyPDFReal 0 γ x = _
  rw [ProbabilityTheory.cauchyPDFReal_def', ProbabilityTheory.cauchyPDFReal_def']
  simp only [NNReal.coe_inv, NNReal.coe_one, show (γ : ℝ) = c * √2 from rfl,
    sub_zero, div_one]; ring

/-- No compactly supported member (`λ > 1`) equals any rescaled Student's t-distribution. -/
theorem powerProbDensity_ne_studentTPDFReal_of_one_lt {lam : EReal} (hlam : (1 : EReal) < lam)
    {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ (ν s : ℝ), 0 < ν ∧ 0 < s ∧
      ∀ x : ℝ, powerProbDensity x lam c = TauCeti.Probability.studentTPDFReal ν (x / s) / s := by
  rintro ⟨ν, s, hν, hs, h⟩; let R : ℝ := probSupportRadius lam c
  have hvanish : powerProbDensity R lam c = 0 := by
    by_contra hne; have hmem : R ∈ Function.support (fun x ↦ powerProbDensity x lam c) := hne
    rw [support_powerProbDensity_of_one_lt hlam hc, mem_Ioo] at hmem; exact lt_irrefl R hmem.2
  linarith [h R, div_pos (TauCeti.Probability.studentTPDFReal_pos hν (R / s)) hs]

/-- The Epanechnikov distribution (`λ = +∞`) is not a rescaled Student's t-distribution. -/
theorem powerProbDensity_top_ne_studentTPDFReal :
    ¬ ∃ (ν s : ℝ), 0 < ν ∧ 0 < s ∧
      ∀ x : ℝ, powerProbDensity x ⊤ 1 = TauCeti.Probability.studentTPDFReal ν (x / s) / s :=
  powerProbDensity_ne_studentTPDFReal_of_one_lt one_lt_top one_ne_zero

/-- The Smooth Laplace distribution (`λ = -1/2`) is not a rescaled Student's t-distribution. -/
theorem powerProbDensity_neg_half_ne_studentTPDFReal :
    ¬ ∃ (ν s : ℝ), 0 < ν ∧ 0 < s ∧
      ∀ x : ℝ, powerProbDensity x ((-1 / 2 : ℝ) : EReal) 1 =
        TauCeti.Probability.studentTPDFReal ν (x / s) / s := by
  rintro ⟨ν, s, hν, hs, h⟩
  set C₀ : ℝ := (2 * Real.besselK 1 1)⁻¹
  set C₁ : ℝ := Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2)) / s
  set a : ℝ := ν * s ^ 2; set C₂ : ℝ := C₁ * (1 + 1 / a) ^ (-((ν + 1) / 2))
  have hC₀ : 0 < C₀ := inv_pos.mpr (mul_pos two_pos (Real.besselK_pos 1 zero_lt_one))
  have hC₁ : 0 < C₁ := div_pos (TauCeti.Probability.studentT_const_pos hν) hs
  have ha : 0 < a := mul_pos hν (sq_pos_of_ne_zero hs.ne')
  have hC₂ : 0 < C₂ := mul_pos hC₁ (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨x, hx1, hx_lt⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (ν + 1) 1 one_pos).eventually
      (gt_mem_nhds (div_pos hC₂ hC₀)))).exists
  have hx0 : 0 < x := (by linarith); have hEq := h x
  rw [powerProbDensity_neg_half zero_lt_one, mul_one, div_one,
    TauCeti.Probability.studentTPDFReal_of_pos hν, show (x / s) ^ 2 / ν = x ^ 2 / a by
      dsimp [a]; field_simp [hs.ne', hν.ne'],
    ← show C₁ * (1 + x ^ 2 / a) ^ (-((ν + 1) / 2)) = Real.Gamma ((ν + 1) / 2) /
      (√(ν * π) * Real.Gamma (ν / 2)) * (1 + x ^ 2 / a) ^ (-((ν + 1) / 2)) / s by
      dsimp [C₁]; ring] at hEq
  have hlhs : C₀ * Real.exp (-√(1 + x ^ 2)) ≤ C₀ * Real.exp (-1 * x) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [Real.le_sqrt_of_sq_le (by linarith : x ^ 2 ≤ 1 + x ^ 2)])) hC₀.le
  have hrhs : C₂ * x ^ (-(ν + 1)) ≤ C₁ * (1 + x ^ 2 / a) ^ (-((ν + 1) / 2)) := by
    have h' := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + x ^ 2 / a)
      (by nlinarith [(one_le_pow₀ hx1 : 1 ≤ x ^ 2), show (1 + 1 / a) * x ^ 2 =
        x ^ 2 + x ^ 2 / a by ring] : 1 + x ^ 2 / a ≤ (1 + 1 / a) * x ^ 2)
      (by linarith : -((ν + 1) / 2) ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity), show (x ^ 2) ^ (-((ν + 1) / 2)) =
      x ^ (-(ν + 1)) by rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]; congr 1; ring]
      at h'
    rw [show C₂ * x ^ (-(ν + 1)) = C₁ * ((1 + 1 / a) ^ (-((ν + 1) / 2)) * x ^ (-(ν + 1))) by
      dsimp [C₂]; ring]
    exact mul_le_mul_of_nonneg_left h' hC₁.le
  have hr := mul_le_mul_of_nonneg_left (hrhs.trans (hEq.symm.le.trans hlhs))
    (Real.rpow_nonneg hx0.le (ν + 1))
  rw [show x ^ (ν + 1) * (C₂ * x ^ (-(ν + 1))) = C₂ * (x ^ (ν + 1) * x ^ (-(ν + 1))) by ring,
    ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero, mul_one] at hr
  linarith [show x ^ (ν + 1) * (C₀ * Real.exp (-1 * x)) =
    C₀ * (x ^ (ν + 1) * Real.exp (-1 * x)) by ring, (lt_div_iff₀' hC₀).mp hx_lt]

private lemma powerTransform_self_inverse {y : ℝ} {lam : EReal} (hdom : MemNonnegDom y (-lam)) :
    0 ≤ powerTransform y (-lam) ∧
      MemDomain (powerTransform y (-lam)) lam ∧
      powerTransform (powerTransform y (-lam)) lam = y := by
  rw [memNonnegDom_iff] at hdom; rcases hdom with ⟨hy0, hy_lt⟩
  induction lam using EReal.rec with
  | bot =>
    rw [EReal.neg_bot, nonnegUpperBound_top, ← EReal.coe_one, EReal.coe_lt_coe_iff] at hy_lt
    have h1y : 0 < 1 - y := sub_pos.mpr hy_lt
    rw [EReal.neg_bot, powerTransform_top, powerTransform_bot]
    exact ⟨neg_nonneg.mpr (Real.log_nonpos h1y.le (by linarith)), memDomain_bot _,
      by rw [neg_neg, Real.exp_log h1y]; ring⟩
  | top =>
    rw [EReal.neg_top, powerTransform_bot, powerTransform_top, memDomain_top]
    exact ⟨by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy0)],
      by linarith [Real.exp_pos (-y)], by rw [sub_sub_cancel, Real.log_exp]; ring⟩
  | coe l =>
    rw [← EReal.coe_neg] at hy_lt ⊢
    rcases lt_trichotomy l 0 with hl0 | rfl | hl0
    · by_cases hl1 : l = -1
      · subst hl1; rw [show (-(-1 : ℝ)) = 1 by norm_num, ← one_coe, ← neg_one_coe,
          powerTransform_one, powerTransform_neg_one, memDomain_neg_one]
        exact ⟨by linarith [Real.one_le_exp hy0], by linarith [Real.exp_pos y],
          by rw [add_sub_cancel, Real.log_exp]⟩
      · have hnl0 : 0 < -l := (by linarith); have hnl1 : -l ≠ 1 := fun h ↦ hl1 (by linarith)
        have hlp1 : l + 1 ≠ 0 := fun h ↦ hl1 (by linarith)
        set B : ℝ := 1 + (1 - (-l)) / (-l) * y
        have hB : 0 < B ∧ 1 ≤ B ^ (1 / (1 - (-l))) := by
          by_cases hlt : l < -1
          · rw [nonnegUpperBound_of_one_lt_coe (by linarith), EReal.coe_lt_coe_iff] at hy_lt
            have hB0 : 0 < B := by
              rw [show B = (-l - 1) / (-l) * ((-l) / (-l - 1) - y) by
                dsimp [B]; field_simp [hl0.ne, hnl0.ne', hlp1]; ring]
              exact mul_pos (div_pos (by linarith) hnl0) (sub_pos.mpr hy_lt)
            have := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
              (by linarith : 1 - (-l) ≤ 0) hnl0.le) hy0
            exact ⟨hB0, Real.one_le_rpow_of_pos_of_le_one_of_nonpos hB0 (by dsimp [B]; linarith)
              (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith : 1 - (-l) ≤ 0))⟩
          · have hnum : 0 ≤ 1 - (-l) := by linarith
            have := mul_nonneg (div_nonneg hnum hnl0.le) hy0
            exact ⟨by dsimp [B]; linarith,
              Real.one_le_rpow (by dsimp [B]; linarith) (div_nonneg zero_le_one hnum)⟩
        rw [powerTransform_coe_pos_ne_one hnl0 hnl1]
        set z : ℝ := (-l) * (B ^ (1 / (1 - (-l))) - 1)
        have hz_eq : 1 - z / l = B ^ (1 / (1 - (-l))) := by
          rw [show 1 - z / l = 1 + z / (-l) by ring]
          dsimp [z]; rw [mul_div_cancel_left₀ _ hnl0.ne']; ring
        refine ⟨mul_nonneg hnl0.le (sub_nonneg.mpr hB.2),
          (memDomain_coe_neg_ne_neg_one hl0 hl1 _).mpr (hz_eq ▸ Real.rpow_pos_of_pos hB.1 _), ?_⟩
        rw [powerTransform_coe_neg_ne_neg_one hl0 hl1, hz_eq, ← Real.rpow_mul hB.1.le,
          show 1 / (1 - (-l)) * (l + 1) = 1 by field_simp [hlp1]; ring, Real.rpow_one,
          show B - 1 = (l + 1) / (-l) * y by dsimp [B]; ring]
        field_simp [hl0.ne, hnl0.ne', hlp1]
    · simpa using hy0
    · by_cases hl1 : l = 1
      · subst hl1; rw [← one_coe, ← neg_one_coe, powerTransform_neg_one, powerTransform_one]
        exact ⟨Real.log_nonneg (by linarith), memDomain_one _,
          by rw [Real.exp_log (by linarith)]; ring⟩
      · have hnl0 : -l < 0 := (by linarith); have hnl1 : -l ≠ -1 := fun h ↦ hl1 (by linarith)
        have hnlp1 : -l + 1 ≠ 0 := fun h ↦ hl1 (by linarith)
        have hbase : 1 ≤ 1 - y / (-l) := by linarith [div_nonpos_of_nonneg_of_nonpos hy0 hnl0.le]
        rw [powerTransform_coe_neg_ne_neg_one hnl0 hnl1]
        set z : ℝ := -((-l) / (-l + 1)) * ((1 - y / (-l)) ^ (-l + 1) - 1)
        have hz0 : 0 ≤ z := by
          dsimp [z]; rcases lt_or_gt_of_ne hl1 with hlt | hgt
          · exact mul_nonneg (neg_pos.mpr (div_neg_of_neg_of_pos hnl0 (by linarith))).le
              (sub_nonneg.mpr (Real.one_le_rpow hbase (by linarith)))
          · exact mul_nonneg_of_nonpos_of_nonpos (neg_neg_of_pos (div_pos_of_neg_of_neg hnl0
              (by linarith))).le (sub_nonpos.mpr (Real.rpow_le_one_of_one_le_of_nonpos hbase
              (by linarith)))
        have hz_eq : 1 + (1 - l) / l * z = (1 - y / (-l)) ^ (-l + 1) := by
          have hc : (1 - l) / l * -((-l) / (-l + 1)) = 1 := by field_simp [hl0.ne', hnlp1]; ring
          dsimp [z]; rw [← mul_assoc, hc, one_mul]; ring
        refine ⟨hz0, (memDomain_coe_pos_ne_one hl0 hl1 _).mpr
          (hz_eq ▸ Real.rpow_pos_of_pos (by linarith) _), ?_⟩
        rw [powerTransform_coe_pos_ne_one hl0 hl1, hz_eq, ← Real.rpow_mul (by linarith),
          show (-l + 1) * (1 / (1 - l)) = 1 by field_simp [sub_ne_zero.mpr (Ne.symm hl1)]; ring,
          Real.rpow_one]; field_simp [hl0.ne']; ring

/-- Evaluating `exp (-ρ(x_max, λ, 1))` at the JAX tail cutoff recovers `eps ^ 2`. -/
theorem exp_neg_powerLoss_jax_xMax {eps : ℝ} (heps0 : 0 < eps) {lam : EReal}
    (hdom : MemNonnegDom (-Real.log (eps ^ 2)) (-lam)) :
    Real.exp (-powerLoss (√(2 * powerTransform (-Real.log (eps ^ 2)) (-lam))) lam 1) =
      eps ^ 2 := by
  obtain ⟨hz0, _, hinv⟩ := powerTransform_self_inverse hdom
  rw [powerLoss_apply, show (1 / 2 : ℝ) * (√(2 * powerTransform (-Real.log (eps ^ 2))
      (-lam)) / 1) ^ 2 = powerTransform (-Real.log (eps ^ 2)) (-lam) by
    rw [div_one, Real.sq_sqrt (by positivity)]; ring, hinv, neg_neg,
    Real.exp_log (sq_pos_of_pos heps0)]

/-- Unnormalized density at the JAX tail cutoff `x_max` for `λ ≥ -1` equals `eps ^ 2`. -/
theorem powerUnnormDensity_jax_xMax {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1)
    {lam : EReal} (hlam : (-1 : EReal) ≤ lam) :
    powerUnnormDensity (√(2 * powerTransform (-Real.log (eps ^ 2)) (-lam))) lam 1 =
      eps ^ 2 := by
  have hdom : MemNonnegDom (-Real.log (eps ^ 2)) (-lam) := by
    rw [memNonnegDom_iff, nonnegUpperBound_of_le_one
      (by rwa [← neg_neg (1 : EReal), EReal.neg_le_neg_iff])]
    exact ⟨neg_nonneg.mpr (Real.log_nonpos (sq_pos_of_pos heps0).le (by nlinarith)),
      EReal.coe_lt_top _⟩
  obtain ⟨hz0, hmem, _⟩ := powerTransform_self_inverse hdom
  rw [powerUnnormDensity_of_mem (by rwa [show (2⁻¹ : ℝ) * (√(2 * powerTransform
    (-Real.log (eps ^ 2)) (-lam)) / 1) ^ 2 = powerTransform (-Real.log (eps ^ 2)) (-lam) by
    rw [div_one, Real.sq_sqrt (by positivity)]; ring]), exp_neg_powerLoss_jax_xMax heps0 hdom]

/-- Section 9 (`L447-452`) warped quadrature grid identity: `f(·, 1)` maps `[0, f(x_max, -1)]`
bijectively onto `[0, x_max]` via `t ↦ exp t - 1` with inverse `x ↦ log(1 + x)` for `0 ≤ x_max`,
and the half-line integral doubles `∫_{0}^∞ exp(-ρ(x, λ, 1)) dx` to `Z(λ)` by evenness. -/
theorem simpson_warp_grid_and_half_integral {lam : EReal} (hlam : (-1 : EReal) ≤ lam)
    {xMax : ℝ} (hxMax : 0 ≤ xMax) :
    powerTransform (powerTransform xMax (-1 : EReal)) (1 : EReal) = xMax ∧
      powerTransform xMax (-1 : EReal) = Real.log (1 + xMax) ∧
      powerNormConst lam = 2 * ∫ x in Ioi (0 : ℝ), powerUnnormDensity x lam 1 := by
  have hinv : powerTransform (powerTransform xMax (-1 : EReal)) (1 : EReal) = xMax := by
    rw [powerTransform_neg_one, powerTransform_one, Real.exp_log (by linarith)]; ring
  have hlog : powerTransform xMax (-1 : EReal) = Real.log (1 + xMax) := powerTransform_neg_one xMax
  have hint : Integrable (fun x : ℝ ↦ powerUnnormDensity x lam 1) :=
    integrable_powerUnnormDensity hlam one_ne_zero
  have heven : ∀ x : ℝ, powerUnnormDensity (-x) lam 1 = powerUnnormDensity x lam 1 :=
    fun x ↦ powerUnnormDensity_even x lam 1
  have hsplit : (∫ x : ℝ, powerUnnormDensity x lam 1) =
      (∫ x in Iic (0 : ℝ), powerUnnormDensity x lam 1) +
        (∫ x in Ioi (0 : ℝ), powerUnnormDensity x lam 1) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact setIntegral_union (Iic_disjoint_Ioi (a := (0 : ℝ)) (b := 0) le_rfl)
      measurableSet_Ioi hint.integrableOn hint.integrableOn
  have hleft : (∫ x in Iic (0 : ℝ), powerUnnormDensity x lam 1) =
      ∫ x in Ioi (0 : ℝ), powerUnnormDensity x lam 1 := by
    have heq : (∫ x in Iic (0 : ℝ), powerUnnormDensity x lam 1) =
        ∫ x in Ici (0 : ℝ), powerUnnormDensity x lam 1 := by
      have himg : (-fun x : ℝ ↦ x) '' Ici (0 : ℝ) = Iic (0 : ℝ) := by
        ext x; simp [mem_Iic]
      have hint_img := integral_image_eq_integral_abs_deriv_smul (s := Ici (0 : ℝ))
        measurableSet_Ici (fun t _ ↦ (hasDerivAt_id' t).neg.hasDerivWithinAt)
        neg_injective.injOn (fun x ↦ powerUnnormDensity x lam 1)
      rw [himg] at hint_img
      rw [hint_img]
      simp [heven]
    rw [heq]
    exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
  refine ⟨hinv, hlog, ?_⟩
  rw [powerNormConst_def, hsplit, hleft, two_mul]

end Papers.arxiv_2502_10647
