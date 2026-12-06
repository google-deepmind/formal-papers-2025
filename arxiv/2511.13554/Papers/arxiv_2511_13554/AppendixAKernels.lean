module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2511_13554.KernelsBase

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Appendix A Kernel and Resolvent Table

Exact integrated kernels and Volterra resolvent identities for the five kernel families in
Appendix A of Abi Jaber, Attal, and Sotnikov (`arXiv:2511.13554`):
exponential (`expKernel`), fractional power-law (`fracKernel`), Gamma (`gammaKernel`),
Mittag-Leffler (`mittagLefflerKernel`), and tempered Mittag-Leffler (`temperedMittagLefflerKernel`).

## Main declarations

* `Papers.«arxiv-2511.13554».expKernel`, `Papers.«arxiv-2511.13554».fracKernel`,
  `Papers.«arxiv-2511.13554».gammaKernel`, `Papers.«arxiv-2511.13554».mittagLefflerKernel`,
  `Papers.«arxiv-2511.13554».temperedMittagLefflerKernel`
* `Papers.«arxiv-2511.13554».kernelConv_rpow_mittagLeffler_sub` and all five
  `isVolterraResolventOn_*` theorems.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_13554

/-! ### 2. Appendix A Kernel and Resolvent Table -/

section AppendixATable

/-- Row 1 (Exponential kernel): `K(t) = c * exp (-b * t)`. -/
@[nolint defsWithUnderscore]
def expKernel (b c t : ℝ) : ℝ := c * Real.exp (-b * t)

/-- Row 2 (Fractional / power-law kernel): `K(t) = c * t ^ (α - 1) / Γ(α)`. -/
@[nolint defsWithUnderscore]
def fracKernel (c α t : ℝ) : ℝ := c * t ^ (α - 1) / Real.Gamma α

/-- Row 3 (Gamma kernel): `K(t) = c * exp (-b * t) * t ^ (α - 1) / Γ(α)`. -/
@[nolint defsWithUnderscore]
def gammaKernel (b c α t : ℝ) : ℝ := c * Real.exp (-b * t) * t ^ (α - 1) / Real.Gamma α

/-- Row 4 (Mittag-Leffler kernel): `K(t) = c * t ^ (α - 1) * E_{α, α}(c * t ^ α)`. -/
@[nolint defsWithUnderscore]
def mittagLefflerKernel (c α t : ℝ) : ℝ :=
  c * t ^ (α - 1) * Real.mittagLeffler α α (c * t ^ α)

/-- Row 5 (Tempered Mittag-Leffler kernel):
`K(t) = c * exp (-b * t) * t ^ (α - 1) * E_{α, α}(c * t ^ α)`. -/
@[nolint defsWithUnderscore]
def temperedMittagLefflerKernel (b c α t : ℝ) : ℝ :=
  c * Real.exp (-b * t) * t ^ (α - 1) * Real.mittagLeffler α α (c * t ^ α)

theorem expKernel_def (b c t : ℝ) : expKernel b c t = c * Real.exp (-b * t) := by
  unfold expKernel; rfl
theorem fracKernel_def (c α t : ℝ) : fracKernel c α t = c * t ^ (α - 1) / Real.Gamma α := by
  unfold fracKernel; rfl
theorem gammaKernel_def (b c α t : ℝ) :
    gammaKernel b c α t = c * Real.exp (-b * t) * t ^ (α - 1) / Real.Gamma α := by
  unfold gammaKernel; rfl
theorem mittagLefflerKernel_def (c α t : ℝ) :
    mittagLefflerKernel c α t = c * t ^ (α - 1) * Real.mittagLeffler α α (c * t ^ α) := by
  unfold mittagLefflerKernel; rfl
theorem temperedMittagLefflerKernel_def (b c α t : ℝ) :
    temperedMittagLefflerKernel b c α t =
      c * Real.exp (-b * t) * t ^ (α - 1) * Real.mittagLeffler α α (c * t ^ α) := by
  unfold temperedMittagLefflerKernel; rfl

private lemma integrableOn_rpow_sub_one {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Ioc 0 T) := by
  have hi : IntervalIntegrable (fun s : ℝ ↦ s ^ (α - 1)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hi

private lemma integrableOn_temperedML {b c α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    IntegrableOn (temperedMittagLefflerKernel b c α) (Ioc 0 T) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ c * Real.exp (-b * s) *
      Real.mittagLeffler α α (c * s ^ α)) (Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).mul
      ((Real.contDiff_mittagLeffler hα α).continuous.comp_continuousOn
        (ContinuousOn.mul continuousOn_const
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le)))
  exact IntegrableOn.congr_fun
    ((integrableOn_rpow_sub_one hα hT).continuousOn_mul_of_subset
      hcont isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self)
    (fun s _ ↦ by dsimp only [temperedMittagLefflerKernel]; ring) measurableSet_Ioc

theorem integrableOn_expKernel (b c T : ℝ) : IntegrableOn (expKernel b c) (Ioc 0 T) :=
  (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem integrableOn_fracKernel {c α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    IntegrableOn (fracKernel c α) (Ioc 0 T) :=
  IntegrableOn.congr_fun ((integrableOn_rpow_sub_one hα hT).const_mul (c / Real.Gamma α))
    (fun s _ ↦ by simp only [fracKernel]; ring) measurableSet_Ioc

theorem integrableOn_gammaKernel {b c α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    IntegrableOn (gammaKernel b c α) (Ioc 0 T) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ c * Real.exp (-b * s) / Real.Gamma α) (Icc 0 T) :=
    Continuous.continuousOn (by fun_prop)
  exact IntegrableOn.congr_fun
    ((integrableOn_rpow_sub_one hα hT).continuousOn_mul_of_subset
      hcont isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self)
    (fun s _ ↦ by simp only [gammaKernel]; ring) measurableSet_Ioc

theorem integrableOn_mittagLefflerKernel {c α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    IntegrableOn (mittagLefflerKernel c α) (Ioc 0 T) :=
  IntegrableOn.congr_fun (integrableOn_temperedML (b := 0) (c := c) hα hT)
    (fun s _ ↦ by simp [mittagLefflerKernel, temperedMittagLefflerKernel]) measurableSet_Ioc

theorem integrableOn_temperedMittagLefflerKernel {b c α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    IntegrableOn (temperedMittagLefflerKernel b c α) (Ioc 0 T) :=
  integrableOn_temperedML hα hT

/-- Row 1 integrated kernel (`b ≠ 0`): `∫₀ᵗ c exp(-b s) ds = (c / b) (1 - exp(-b t))`. -/
theorem integratedKernel_expKernel_ne {b : ℝ} (hb : b ≠ 0) (c t : ℝ) :
    integratedKernel (expKernel b c) t = c / b * (1 - Real.exp (-b * t)) := by
  rw [integratedKernel_def]
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun x ↦ -(c / b) * Real.exp (-b * x))
      (expKernel b c s) s := fun s _ ↦ by
    have h1 := ((hasDerivAt_id s).const_mul (-b)).exp.const_mul (-(c / b))
    refine h1.congr_deriv ?_; simp only [expKernel, id_eq]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 t)]
  simp only [mul_zero, Real.exp_zero]; ring

/-- Row 1 integrated kernel (`b = 0` removable singularity): `∫₀ᵗ c ds = c * t`. -/
theorem integratedKernel_expKernel_zero (c t : ℝ) :
    integratedKernel (expKernel 0 c) t = c * t := by
  simp [integratedKernel_def, expKernel]; ring

/-- Row 1 resolvent identity: `expKernel (b - c) c` is the Volterra resolvent of `expKernel b c`
for all `b, c, t : ℝ`. -/
theorem kernelConv_expKernel_resolvent (b c t : ℝ) :
    kernelConv (expKernel (b - c) c) (expKernel b c) t =
      expKernel (b - c) c t - expKernel b c t := by
  rw [kernelConv_def]
  have hcongr : ∫ s in (0 : ℝ)..t, expKernel (b - c) c (t - s) * expKernel b c s =
      c * Real.exp (-(b - c) * t) * ∫ s in (0 : ℝ)..t, expKernel c c s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [expKernel]
    have hexp : Real.exp (-(b - c) * (t - s)) * Real.exp (-b * s) =
        Real.exp (-(b - c) * t) * Real.exp (-c * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc c * Real.exp (-(b - c) * (t - s)) * (c * Real.exp (-b * s))
      _ = c * c * (Real.exp (-(b - c) * (t - s)) * Real.exp (-b * s)) := by ring
      _ = c * c * (Real.exp (-(b - c) * t) * Real.exp (-c * s)) := by rw [hexp]
      _ = c * Real.exp (-(b - c) * t) * (c * Real.exp (-c * s)) := by ring
  rw [hcongr]
  by_cases hc : c = 0
  · simp [hc, expKernel]
  · rw [show (∫ s in (0 : ℝ)..t, expKernel c c s) = integratedKernel (expKernel c c) t from
        (integratedKernel_def (expKernel c c) t).symm,
      integratedKernel_expKernel_ne hc]
    simp only [expKernel, div_self hc, one_mul]
    have hmul : Real.exp (-(b - c) * t) * Real.exp (-c * t) = Real.exp (-b * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc c * Real.exp (-(b - c) * t) * (1 - Real.exp (-c * t))
      _ = c * Real.exp (-(b - c) * t) - c * (Real.exp (-(b - c) * t) * Real.exp (-c * t)) := by
          ring
      _ = c * Real.exp (-(b - c) * t) - c * Real.exp (-b * t) := by rw [hmul]

/-- Row 2 integrated kernel: `∫₀ᵗ c s^(α - 1) / Γ(α) ds = c t^α / Γ(α + 1)`. -/
theorem integratedKernel_fracKernel {c α t : ℝ} (hα : 0 < α) (_ht : 0 ≤ t) :
    integratedKernel (fracKernel c α) t = c * t ^ α / Real.Gamma (α + 1) := by
  rw [integratedKernel_def]
  simp only [fracKernel, div_eq_mul_inv, mul_assoc]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    integral_rpow (Or.inl (by linarith))]
  rw [Real.zero_rpow (by linarith), sub_zero, sub_add_cancel, Real.Gamma_add_one hα.ne']
  ring

/-- Row 3 integrated kernel (`b > 0`): `∫₀ᵗ gammaKernel b c α s ds = c / b^α * P(α, b t)`. -/
theorem integratedKernel_gammaKernel {b c α t : ℝ} (_hα : 0 < α) (hb : 0 < b) (ht : 0 ≤ t) :
    integratedKernel (gammaKernel b c α) t = c / b ^ α * TauCeti.regularizedGamma α (b * t) := by
  rw [integratedKernel_def]
  have hcomp : ∫ u in (0 : ℝ)..b * t, u ^ (α - 1) * Real.exp (-u) =
      b * ∫ s in (0 : ℝ)..t, (b * s) ^ (α - 1) * Real.exp (-(b * s)) := by
    have h := intervalIntegral.integral_comp_mul_left
      (fun u ↦ u ^ (α - 1) * Real.exp (-u)) hb.ne' (a := 0) (b := t)
    simp only [smul_eq_mul, mul_zero] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  have hpow : ∫ s in (0 : ℝ)..t, (b * s) ^ (α - 1) * Real.exp (-(b * s)) =
      b ^ (α - 1) * ∫ s in (0 : ℝ)..t, Real.exp (-b * s) * s ^ (α - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rw [Real.mul_rpow hb.le hs.1, neg_mul]; ring
  rw [TauCeti.regularizedGamma_eq_div,
    TauCeti.lowerIncompleteGamma_eq_integral (mul_nonneg hb.le ht), hcomp, hpow]
  have hbα : b ^ α ≠ 0 := (Real.rpow_pos_of_pos hb α).ne'
  have hmulb : b * b ^ (α - 1) = b ^ α := by
    conv_lhs => lhs; rw [← Real.rpow_one b]
    rw [← Real.rpow_add hb, add_sub_cancel]
  have hrhs : c / b ^ α * (b * (b ^ (α - 1) *
      ∫ s in (0 : ℝ)..t, Real.exp (-b * s) * s ^ (α - 1)) / Real.Gamma α) =
      c / Real.Gamma α * ∫ s in (0 : ℝ)..t, Real.exp (-b * s) * s ^ (α - 1) := by
    rw [show c / b ^ α * (b * (b ^ (α - 1) *
        ∫ s in (0 : ℝ)..t, Real.exp (-b * s) * s ^ (α - 1)) / Real.Gamma α) =
        (c / b ^ α * (b * b ^ (α - 1))) / Real.Gamma α *
          ∫ s in (0 : ℝ)..t, Real.exp (-b * s) * s ^ (α - 1) by ring, hmulb,
      show c / b ^ α * b ^ α = c from div_mul_cancel₀ _ hbα]
  rw [hrhs, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [gammaKernel]; ring

/-- Row 4 integrated kernel: `∫₀ᵗ c s^(α - 1) E_{α,α}(c s^α) ds = c t^α E_{α,α+1}(c t^α)`. -/
theorem integratedKernel_mittagLefflerKernel {c α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    integratedKernel (mittagLefflerKernel c α) t =
      c * t ^ α * Real.mittagLeffler α (α + 1) (c * t ^ α) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow hα.ne']
  · let F : ℝ → ℝ := fun s ↦ c * s ^ α * Real.mittagLeffler α (α + 1) (c * s ^ α)
    have hF_cont : ContinuousOn F (Icc 0 t) := by
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le)) ?_
      exact (Real.contDiff_mittagLeffler hα (α + 1)).continuous.comp_continuousOn
        (ContinuousOn.mul continuousOn_const
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le))
    have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt F (mittagLefflerKernel c α s) s := fun s hs ↦ by
      have hd := (Real.hasDerivAt_rpow_mul_prabhakar hα (α + 1) 1 c hs.1).const_mul c
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · simp only [F, Real.prabhakar_one_gamma, add_sub_cancel_right]; ring
      · simp only [mittagLefflerKernel, Real.prabhakar_one_gamma, add_sub_cancel_right,
          show α + 1 - 2 = α - 1 by ring]; ring
    have h_int : IntervalIntegrable (mittagLefflerKernel c α) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
        (integrableOn_mittagLefflerKernel hα ht)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv h_int
    simpa [integratedKernel_def, F, Real.zero_rpow hα.ne'] using hftc

private lemma summable_rpow_div_Gamma {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ R ^ n / Real.Gamma (α * n + β) := by
  have h0 := Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα) (β : ℂ) hR
  have hfun : (fun n : ℕ ↦ R ^ n / ‖Complex.Gamma ((α : ℂ) * (n : ℂ) + (β : ℂ))‖) =
      fun n : ℕ ↦ R ^ n / Real.Gamma (α * (n : ℝ) + β) := funext fun n ↦ by
    have hpos : 0 < α * (n : ℝ) + β := by positivity
    have hcast : (α : ℂ) * (n : ℂ) + (β : ℂ) = ((α * (n : ℝ) + β : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.Gamma_pos_of_pos hpos)]
  exact hfun ▸ h0

/-- Row 5 integrated kernel (`b > 0`):
`∫₀ᵗ c e^(-b s) s^(α - 1) E_{α,α}(c s^α) ds = ∑' n, (c / b^α)^(n+1) P(α(n+1), b t)`. -/
theorem integratedKernel_temperedMittagLefflerKernel {b c α t : ℝ} (hα : 0 < α) (hb : 0 < b)
    (ht : 0 ≤ t) :
    integratedKernel (temperedMittagLefflerKernel b c α) t =
      ∑' n : ℕ, (c / b ^ α) ^ (n + 1) * TauCeti.regularizedGamma (α * ((n : ℝ) + 1)) (b * t) := by
  rw [integratedKernel_def, intervalIntegral.integral_of_le ht]
  let f (n : ℕ) (s : ℝ) : ℝ := gammaKernel b (c ^ (n + 1)) (α * ((n : ℝ) + 1)) s
  have hf_int (n : ℕ) : IntegrableOn (f n) (Ioc 0 t) :=
    integrableOn_gammaKernel (mul_pos hα (by positivity)) ht
  have hf_norm (n : ℕ) : ∫ s in Ioc 0 t, ‖f n s‖ ≤
      (|c| * t ^ α) ^ (n + 1) / Real.Gamma (α * ((n : ℝ) + 1) + 1) := by
    have hnn : ∀ s ∈ Ioc 0 t, ‖f n s‖ ≤
        |c| ^ (n + 1) / Real.Gamma (α * ((n : ℝ) + 1)) * s ^ (α * ((n : ℝ) + 1) - 1) :=
      fun s hs ↦ by
        have hΓ := Real.Gamma_pos_of_pos (mul_pos hα (by positivity : (0 : ℝ) < (n : ℝ) + 1))
        have hexp : Real.exp (-b * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hb])
        have hsp := Real.rpow_nonneg hs.1.le (α * ((n : ℝ) + 1) - 1)
        simp only [f, gammaKernel, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
          abs_of_pos (Real.exp_pos _), abs_of_pos hΓ, abs_of_nonneg hsp]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp (pow_nonneg (abs_nonneg c) _)) hsp) hΓ.le).trans_eq
          (by ring)
    have hrhs : ∫ s in Ioc 0 t, |c| ^ (n + 1) / Real.Gamma (α * ((n : ℝ) + 1)) *
          s ^ (α * ((n : ℝ) + 1) - 1) =
        (|c| * t ^ α) ^ (n + 1) / Real.Gamma (α * ((n : ℝ) + 1) + 1) := by
      have h2 := integratedKernel_fracKernel (c := |c| ^ (n + 1))
        (α := α * ((n : ℝ) + 1)) (mul_pos hα (by positivity)) ht
      simp only [integratedKernel_def, fracKernel, intervalIntegral.integral_of_le ht] at h2
      rw [show (∫ s in Ioc 0 t, |c| ^ (n + 1) / Real.Gamma (α * ((n : ℝ) + 1)) *
          s ^ (α * ((n : ℝ) + 1) - 1)) = ∫ s in Ioc 0 t,
          |c| ^ (n + 1) * s ^ (α * ((n : ℝ) + 1) - 1) / Real.Gamma (α * ((n : ℝ) + 1)) from
          setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring, h2, mul_pow,
        ← Real.rpow_natCast (t ^ α) (n + 1), ← Real.rpow_mul ht]; congr 2; push_cast; ring
    exact hrhs ▸ setIntegral_mono_on (hf_int n).norm
      ((integrableOn_rpow_sub_one (mul_pos hα (by positivity)) ht).const_mul _)
      measurableSet_Ioc hnn
  have hsum_bd : Summable fun n : ℕ ↦ (|c| * t ^ α) ^ (n + 1) /
      Real.Gamma (α * ((n : ℝ) + 1) + 1) := by
    have h1 := ((summable_rpow_div_Gamma hα (by positivity : 0 < α + 1)
      (mul_nonneg (abs_nonneg c) (Real.rpow_nonneg ht α))).mul_left (|c| * t ^ α))
    have hfun : (fun n : ℕ ↦ (|c| * t ^ α) *
        ((|c| * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + (α + 1)))) =
        fun n : ℕ ↦ (|c| * t ^ α) ^ (n + 1) / Real.Gamma (α * ((n : ℝ) + 1) + 1) := by
      funext n; rw [pow_succ', mul_div_assoc']; congr 2; ring
    exact hfun ▸ h1
  have h_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      HasSum (fun n ↦ f n s) (temperedMittagLefflerKernel b c α s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    refine ((Real.hasSum_mittagLeffler hα α (c * s ^ α)).mul_left
      (c * Real.exp (-b * s) * s ^ (α - 1))).congr_fun fun n ↦ ?_
    have hmul : (c * s ^ α) ^ n = c ^ n * s ^ (α * (n : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (s ^ α) n, ← Real.rpow_mul hs.1.le]
    have hpow : s ^ (α - 1) * s ^ (α * (n : ℝ)) = s ^ (α * ((n : ℝ) + 1) - 1) := by
      rw [← Real.rpow_add hs.1]; congr 1; ring
    simp only [f, gammaKernel]; rw [hmul, pow_succ', ← hpow,
      show α * (n : ℝ) + α = α * ((n : ℝ) + 1) by ring]; ring
  have hres := hasSum_integral_of_summable_integral_norm hf_int
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hf_norm hsum_bd)
  rw [integral_congr_ae (h_ae.mono fun _ hs ↦ hs.tsum_eq)] at hres
  refine hres.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
  have hterm := integratedKernel_gammaKernel (c := c ^ (n + 1))
    (α := α * ((n : ℝ) + 1)) (mul_pos hα (by positivity)) hb ht
  simp only [integratedKernel_def, intervalIntegral.integral_of_le ht] at hterm
  have hbpow : b ^ (α * ((n : ℝ) + 1)) = (b ^ α) ^ (n + 1) := by
    rw [← Real.rpow_natCast (b ^ α) (n + 1), ← Real.rpow_mul hb.le]; congr 1; push_cast; ring
  rw [hterm, hbpow, ← div_pow]

private lemma integral_sub_rpow_mul_rpow {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ (p - 1) * s ^ (q - 1) =
      t ^ (p + q - 1) * (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) := by
  have h1 : ((∫ s in (0 : ℝ)..t, (t - s) ^ (p - 1) * s ^ (q - 1) : ℝ) : ℂ) =
      ∫ s in (0 : ℝ)..t, (s : ℂ) ^ ((q : ℂ) - 1) * ((t : ℂ) - s) ^ ((p : ℂ) - 1) := by
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_of_le ht.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hc1 : (((t - s) ^ (p - 1) : ℝ) : ℂ) = ((t : ℂ) - s) ^ ((p : ℂ) - 1) := by
      rw [Complex.ofReal_cpow (sub_pos.mpr hs.2).le]; push_cast; rfl
    have hc2 : ((s ^ (q - 1) : ℝ) : ℂ) = (s : ℂ) ^ ((q : ℂ) - 1) := by
      rw [Complex.ofReal_cpow hs.1.le]; push_cast; rfl
    rw [Complex.ofReal_mul, hc1, hc2, mul_comm]
  have hΓqp := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (q : ℂ)) (t := (p : ℂ))
    (by simpa using hq) (by simpa using hp)
  have hΓne : Complex.Gamma ((q : ℂ) + (p : ℂ)) ≠ 0 := by
    rw [show (q : ℂ) + (p : ℂ) = ((p + q : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (add_pos hp hq)).ne'
  have hβ_eq : Complex.betaIntegral (q : ℂ) (p : ℂ) =
      Complex.Gamma (q : ℂ) * Complex.Gamma (p : ℂ) / Complex.Gamma ((q : ℂ) + (p : ℂ)) :=
    (eq_div_iff hΓne).mpr (by linear_combination hΓqp.symm)
  rw [Complex.betaIntegral_scaled (q : ℂ) (p : ℂ) ht, hβ_eq] at h1
  apply Complex.ofReal_injective; rw [h1]
  have hpow : (((t ^ (p + q - 1) : ℝ) : ℂ)) = (t : ℂ) ^ ((q : ℂ) + (p : ℂ) - 1) := by
    rw [Complex.ofReal_cpow ht.le]; push_cast; ring_nf
  have hΓeq : ((Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) : ℝ) : ℂ) =
      Complex.Gamma (q : ℂ) * Complex.Gamma (p : ℂ) / Complex.Gamma ((q : ℂ) + (p : ℂ)) := by
    rw [show (q : ℂ) + (p : ℂ) = ((p + q : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.Gamma_ofReal]; ring
  rw [Complex.ofReal_mul, hpow, hΓeq]

private lemma sum_antidiagonal_mul_sub (w₁ w₂ : ℝ) (k : ℕ) :
    (w₁ - w₂) * ∑ kl ∈ Finset.antidiagonal k, w₁ ^ kl.1 * w₂ ^ kl.2 =
      w₁ ^ (k + 1) - w₂ ^ (k + 1) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m n ↦ w₁ ^ m * w₂ ^ n), Finset.mul_sum]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show ∑ m ∈ Finset.range (k + 1),
        (w₁ - w₂) * (w₁ ^ m * w₂ ^ (k + 1 - m)) =
        w₂ * ∑ m ∈ Finset.range (k + 1), (w₁ - w₂) * (w₁ ^ m * w₂ ^ (k - m)) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Nat.sub_add_comm (Nat.le_of_lt_succ (Finset.mem_range.mp hm)), pow_succ]; ring,
      ih, Nat.sub_self, pow_zero, mul_one]; ring

private lemma integrableOn_sub_rpow_mul_rpow {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) :
    IntegrableOn (fun s ↦ (t - s) ^ (p - 1) * s ^ (q - 1)) (Ioo 0 t) := by
  have h_sub : IntegrableOn (fun s ↦ (t - s) ^ (p - 1)) (Ioc 0 t) := by
    have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
      (by linarith : -1 < p - 1)).comp_sub_left t
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
      (by simpa only [sub_self, sub_zero] using hi.symm)
  have h_s := integrableOn_rpow_sub_one hq ht.le
  have hsub_c : ContinuousOn (fun s ↦ (t - s) ^ (p - 1)) (Icc 0 (t / 2)) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ Or.inl (by linarith [hs.2, ht])
  have hs_c : ContinuousOn (fun s ↦ s ^ (q - 1)) (Icc (t / 2) t) :=
    ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (by linarith [hs.1, ht])
  have h1 := (h_s.mono_set (Ioc_subset_Ioc_right
    (by linarith : t / 2 ≤ t))).continuousOn_mul_of_subset
    hsub_c isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have h2 := IntegrableOn.congr_fun
    ((h_sub.mono_set (Ioc_subset_Ioc_left (by linarith : 0 ≤ t / 2))).continuousOn_mul_of_subset
      hs_c isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self)
    (fun _ _ ↦ mul_comm _ _) measurableSet_Ioc
  have hIoc : Ioc 0 t = Ioc 0 (t / 2) ∪ Ioc (t / 2) t :=
    (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
  exact (h1.union h2).mono_set (hIoc ▸ Ioo_subset_Ioc_self)

/-- Master Beta–Mittag-Leffler convolution identity: for `α > 0`, `t > 0`, and all `w₁, w₂ : ℝ`,
`(w₁ - w₂) * kernelConv f(w₁) f(w₂) t = f(w₁) t - f(w₂) t` where
`f(w)(s) = s^(α - 1) * E_{α, α}(w * s^α)`. -/
theorem kernelConv_rpow_mittagLeffler_sub {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (w₁ w₂ : ℝ) :
    (w₁ - w₂) * kernelConv (fun s ↦ s ^ (α - 1) * Real.mittagLeffler α α (w₁ * s ^ α))
        (fun s ↦ s ^ (α - 1) * Real.mittagLeffler α α (w₂ * s ^ α)) t =
      t ^ (α - 1) * (Real.mittagLeffler α α (w₁ * t ^ α) -
        Real.mittagLeffler α α (w₂ * t ^ α)) := by
  let term (u₁ u₂ : ℝ) (kl : ℕ × ℕ) (s : ℝ) : ℝ :=
    (u₁ ^ kl.1 * u₂ ^ kl.2 / (Real.Gamma (α * kl.1 + α) * Real.Gamma (α * kl.2 + α))) *
      ((t - s) ^ (α * ((kl.1 : ℝ) + 1) - 1) * s ^ (α * ((kl.2 : ℝ) + 1) - 1))
  let F : ℕ → ℝ → ℝ := fun k s ↦ ∑ kl ∈ Finset.antidiagonal k, term w₁ w₂ kl s
  have hterm_int (kl : ℕ × ℕ) (u₁ u₂ : ℝ) : IntegrableOn (term u₁ u₂ kl) (Ioo 0 t) :=
    (integrableOn_sub_rpow_mul_rpow (mul_pos hα (by positivity))
      (mul_pos hα (by positivity)) ht).const_mul _
  have hF_int (k : ℕ) : IntegrableOn (F k) (Ioo 0 t) :=
    integrable_finsetSum _ fun kl _ ↦ hterm_int kl w₁ w₂
  have hterm_eval (k : ℕ) (u₁ u₂ : ℝ) {kl : ℕ × ℕ} (hkl : kl ∈ Finset.antidiagonal k) :
      ∫ s in Ioo 0 t, term u₁ u₂ kl s =
        u₁ ^ kl.1 * u₂ ^ kl.2 * (t ^ (α * ((k : ℝ) + 2) - 1) / Real.Gamma (α * ((k : ℝ) + 2))) := by
    have hk : kl.1 + kl.2 = k := Finset.mem_antidiagonal.mp hkl
    have hpq : α * ((kl.1 : ℝ) + 1) + α * ((kl.2 : ℝ) + 1) = α * ((k : ℝ) + 2) := by
      have hcast : (kl.1 : ℝ) + (kl.2 : ℝ) = (k : ℝ) := by exact_mod_cast hk
      linear_combination α * hcast
    have hβ := integral_sub_rpow_mul_rpow (mul_pos hα (by positivity : (0 : ℝ) < kl.1 + 1))
      (mul_pos hα (by positivity : (0 : ℝ) < kl.2 + 1)) ht
    rw [intervalIntegral.integral_of_le ht.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hβ
    rw [integral_const_mul, hβ, hpq, show α * ((kl.1 : ℝ) + 1) = α * (kl.1 : ℝ) + α by ring,
      show α * ((kl.2 : ℝ) + 1) = α * (kl.2 : ℝ) + α by ring]
    field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < α * (kl.1 : ℝ) + α)).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0 < α * (kl.2 : ℝ) + α)).ne']
  have hF_eval (k : ℕ) : ∫ s in Ioo 0 t, F k s =
      (∑ kl ∈ Finset.antidiagonal k, w₁ ^ kl.1 * w₂ ^ kl.2) *
        (t ^ (α * ((k : ℝ) + 2) - 1) / Real.Gamma (α * ((k : ℝ) + 2))) := by
    rw [integral_finsetSum _ fun kl _ ↦ hterm_int kl w₁ w₂,
      Finset.sum_congr rfl fun kl hkl ↦ hterm_eval k w₁ w₂ hkl, ← Finset.sum_mul]
  have hF_norm (k : ℕ) : ∫ s in Ioo 0 t, ‖F k s‖ ≤
      (|w₁| + |w₂|) ^ k * (t ^ (α * ((k : ℝ) + 2) - 1) / Real.Gamma (α * ((k : ℝ) + 2))) := by
    let G : ℝ → ℝ := fun s ↦ ∑ kl ∈ Finset.antidiagonal k, term |w₁| |w₂| kl s
    have hle : ∀ s ∈ Ioo 0 t, ‖F k s‖ ≤ G s := fun s hs ↦ (norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun kl _ ↦ by
        simp only [term, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
          abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _),
          abs_of_nonneg (Real.rpow_nonneg hs.1.le _),
          abs_of_pos (Real.Gamma_pos_of_pos (by positivity : 0 < α * (kl.1 : ℝ) + α)),
          abs_of_pos (Real.Gamma_pos_of_pos (by positivity : 0 < α * (kl.2 : ℝ) + α))]
        exact le_rfl
    have hG_eval : ∫ s in Ioo 0 t, G s ≤
        (|w₁| + |w₂|) ^ k * (t ^ (α * ((k : ℝ) + 2) - 1) / Real.Gamma (α * ((k : ℝ) + 2))) := by
      rw [integral_finsetSum _ fun kl _ ↦ hterm_int kl |w₁| |w₂|,
        Finset.sum_congr rfl fun kl hkl ↦ hterm_eval k |w₁| |w₂| hkl, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.rpow_nonneg ht.le _)
        (Real.Gamma_pos_of_pos (by positivity)).le)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m n ↦ |w₁| ^ m * |w₂| ^ n), add_pow]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hc : (1 : ℝ) ≤ (k.choose m : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      calc |w₁| ^ m * |w₂| ^ (k - m) = |w₁| ^ m * |w₂| ^ (k - m) * 1 := (mul_one _).symm
        _ ≤ |w₁| ^ m * |w₂| ^ (k - m) * (k.choose m : ℝ) := by gcongr
    exact (setIntegral_mono_on (hF_int k).norm
      (integrable_finsetSum _ fun kl _ ↦ hterm_int kl |w₁| |w₂|)
      measurableSet_Ioo hle).trans hG_eval
  have hsum_bd : Summable fun k : ℕ ↦
      (|w₁| + |w₂|) ^ k * (t ^ (α * ((k : ℝ) + 2) - 1) / Real.Gamma (α * ((k : ℝ) + 2))) := by
    have h0 := (summable_rpow_div_Gamma hα (by positivity : 0 < 2 * α)
      (mul_nonneg (add_nonneg (abs_nonneg w₁) (abs_nonneg w₂))
        (Real.rpow_nonneg ht.le α))).mul_left (t ^ (2 * α - 1))
    have hfun : (fun k : ℕ ↦ t ^ (2 * α - 1) *
        (((|w₁| + |w₂|) * t ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 2 * α))) =
        fun k : ℕ ↦ (|w₁| + |w₂|) ^ k *
          (t ^ (α * ((k : ℝ) + 2) - 1) / Real.Gamma (α * ((k : ℝ) + 2))) := by
      funext k
      have hpow : t ^ (2 * α - 1) * (t ^ α) ^ k = t ^ (α * ((k : ℝ) + 2) - 1) := by
        rw [← Real.rpow_natCast (t ^ α) k, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]; congr 1; ring
      rw [mul_pow, show t ^ (2 * α - 1) * ((|w₁| + |w₂|) ^ k * (t ^ α) ^ k /
          Real.Gamma (α * (k : ℝ) + 2 * α)) = (|w₁| + |w₂|) ^ k *
          ((t ^ (2 * α - 1) * (t ^ α) ^ k) / Real.Gamma (α * (k : ℝ) + 2 * α)) by ring,
        hpow, show α * (k : ℝ) + 2 * α = α * ((k : ℝ) + 2) by ring]
    exact hfun ▸ h0
  have h_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 t), HasSum (fun k ↦ F k s)
      ((t - s) ^ (α - 1) * Real.mittagLeffler α α (w₁ * (t - s) ^ α) *
        (s ^ (α - 1) * Real.mittagLeffler α α (w₂ * s ^ α))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_n {u x : ℝ} (hx : 0 ≤ x) : Summable fun m : ℕ ↦
        ‖(u * x ^ α) ^ m / Real.Gamma (α * m + α)‖ := by
      have hf : (fun m : ℕ ↦ (|u| * x ^ α) ^ m / Real.Gamma (α * (m : ℝ) + α)) =
          fun m : ℕ ↦ ‖(u * x ^ α) ^ m / Real.Gamma (α * m + α)‖ := funext fun m ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx α),
          abs_of_pos (Real.Gamma_pos_of_pos (by positivity : 0 < α * (m : ℝ) + α))]
      exact hf ▸ summable_rpow_div_Gamma hα hα (mul_nonneg (abs_nonneg u) (Real.rpow_nonneg hx α))
    have hs1 := hs_n (u := w₁) (sub_pos.mpr hs.2).le; have hs2 := hs_n (u := w₂) hs.1.le
    have hml : HasSum (fun k : ℕ ↦ ∑ kl ∈ Finset.antidiagonal k,
        ((w₁ * (t - s) ^ α) ^ kl.1 / Real.Gamma (α * kl.1 + α)) *
          ((w₂ * s ^ α) ^ kl.2 / Real.Gamma (α * kl.2 + α)))
        (Real.mittagLeffler α α (w₁ * (t - s) ^ α) * Real.mittagLeffler α α (w₂ * s ^ α)) := by
      rw [← (Real.hasSum_mittagLeffler hα α (w₁ * (t - s) ^ α)).tsum_eq,
        ← (Real.hasSum_mittagLeffler hα α (w₂ * s ^ α)).tsum_eq,
        tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2]
      exact (summable_sum_mul_antidiagonal_of_summable_mul
        (summable_mul_of_summable_norm hs1 hs2)).hasSum
    rw [show (t - s) ^ (α - 1) * Real.mittagLeffler α α (w₁ * (t - s) ^ α) *
          (s ^ (α - 1) * Real.mittagLeffler α α (w₂ * s ^ α)) =
        (t - s) ^ (α - 1) * s ^ (α - 1) *
          (Real.mittagLeffler α α (w₁ * (t - s) ^ α) * Real.mittagLeffler α α (w₂ * s ^ α))
        by ring]
    refine (hml.mul_left ((t - s) ^ (α - 1) * s ^ (α - 1))).congr_fun fun k ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun kl _ ↦ ?_
    have hts := sub_pos.mpr hs.2
    have h1p : (t - s) ^ (α - 1) * ((t - s) ^ α) ^ kl.1 = (t - s) ^ (α * ((kl.1 : ℝ) + 1) - 1) := by
      rw [← Real.rpow_natCast ((t - s) ^ α) kl.1, ← Real.rpow_mul hts.le, ← Real.rpow_add hts]
      congr 1; ring
    have h2p : s ^ (α - 1) * (s ^ α) ^ kl.2 = s ^ (α * ((kl.2 : ℝ) + 1) - 1) := by
      rw [← Real.rpow_natCast (s ^ α) kl.2, ← Real.rpow_mul hs.1.le, ← Real.rpow_add hs.1]
      congr 1; ring
    simp only [term]; rw [mul_pow, mul_pow, ← h1p, ← h2p]; ring
  have hint := hasSum_integral_of_summable_integral_norm hF_int
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm hsum_bd)
  rw [integral_congr_ae (h_ae.mono fun _ hs ↦ hs.tsum_eq)] at hint
  rw [kernelConv_def, intervalIntegral.integral_of_le ht.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have h_sub_sum (w : ℝ) : HasSum (fun k : ℕ ↦
      w ^ (k + 1) * (t ^ (α * ((k : ℝ) + 2) - 1) / Real.Gamma (α * ((k : ℝ) + 2))))
      (t ^ (α - 1) * (Real.mittagLeffler α α (w * t ^ α) - (Real.Gamma α)⁻¹)) := by
    have hshift := ((hasSum_nat_add_iff' 1).mpr
      (Real.hasSum_mittagLeffler hα α (w * t ^ α))).mul_left (t ^ (α - 1))
    simp only [Finset.sum_range_one, Nat.cast_zero, pow_zero, mul_zero, zero_add, one_div] at hshift
    refine hshift.congr_fun fun k ↦ ?_
    have hp : t ^ (α - 1) * (t ^ α) ^ (k + 1) = t ^ (α * ((k : ℝ) + 2) - 1) := by
      rw [← Real.rpow_natCast (t ^ α) (k + 1), ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      congr 1; push_cast; ring
    push_cast; rw [mul_pow, show α * ((k : ℝ) + 1) + α = α * ((k : ℝ) + 2) by ring, ← hp]; ring
  have hmul_sum := (hint.mul_left (w₁ - w₂)).congr_fun fun k ↦ by
    rw [hF_eval k, ← mul_assoc, sum_antidiagonal_mul_sub, sub_mul]
  linear_combination hmul_sum.unique ((h_sub_sum w₁).sub (h_sub_sum w₂))

/-- Row 2 resolvent identity (`b = 0` Mittag-Leffler resolvent of fractional kernel). -/
theorem kernelConv_fracKernel_resolvent {c α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    kernelConv (mittagLefflerKernel c α) (fracKernel c α) t =
      mittagLefflerKernel c α t - fracKernel c α t := by
  have hml0 : (fun s ↦ s ^ (α - 1) * Real.mittagLeffler α α (0 * s ^ α)) =
      fun s ↦ s ^ (α - 1) / Real.Gamma α :=
    funext fun s ↦ by simp [Real.mittagLeffler_zero, div_eq_mul_inv]
  have hcongr : kernelConv (mittagLefflerKernel c α) (fracKernel c α) t =
      c * ((c - 0) * kernelConv (fun s ↦ s ^ (α - 1) * Real.mittagLeffler α α (c * s ^ α))
        (fun s ↦ s ^ (α - 1) * Real.mittagLeffler α α (0 * s ^ α)) t) := by
    rw [hml0, kernelConv_def, kernelConv_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      simp only [mittagLefflerKernel, fracKernel]; ring
  rw [hcongr, kernelConv_rpow_mittagLeffler_sub hα ht c 0]
  simp only [zero_mul, Real.mittagLeffler_zero, mittagLefflerKernel, fracKernel]; ring

/-- Row 4 resolvent identity (`b = 0` Mittag-Leffler resolvent of Mittag-Leffler kernel). -/
theorem kernelConv_mittagLefflerKernel_resolvent {c α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    kernelConv (fun s ↦ c * s ^ (α - 1) * Real.mittagLeffler α α (2 * c * s ^ α))
        (mittagLefflerKernel c α) t =
      (c * t ^ (α - 1) * Real.mittagLeffler α α (2 * c * t ^ α)) -
        mittagLefflerKernel c α t := by
  have hcongr : kernelConv (fun s ↦ c * s ^ (α - 1) * Real.mittagLeffler α α (2 * c * s ^ α))
      (mittagLefflerKernel c α) t =
      c * ((2 * c - c) * kernelConv
        (fun s ↦ s ^ (α - 1) * Real.mittagLeffler α α (2 * c * s ^ α))
        (fun s ↦ s ^ (α - 1) * Real.mittagLeffler α α (c * s ^ α)) t) := by
    rw [kernelConv_def, kernelConv_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp only [mittagLefflerKernel]; ring
  rw [hcongr, kernelConv_rpow_mittagLeffler_sub hα ht (2 * c) c]
  simp only [mittagLefflerKernel]; ring

private lemma kernelConv_exp_mul (b : ℝ) (R K : ℝ → ℝ) (t : ℝ) :
    kernelConv (fun s ↦ Real.exp (-b * s) * R s) (fun s ↦ Real.exp (-b * s) * K s) t =
      Real.exp (-b * t) * kernelConv R K t := by
  rw [kernelConv_def, kernelConv_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hexp : Real.exp (-b * (t - s)) * Real.exp (-b * s) = Real.exp (-b * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show Real.exp (-b * (t - s)) * R (t - s) * (Real.exp (-b * s) * K s) =
    (Real.exp (-b * (t - s)) * Real.exp (-b * s)) * (R (t - s) * K s) by ring, hexp]

/-- Row 3 resolvent identity: tempered Mittag-Leffler resolvent of the Gamma kernel. -/
theorem kernelConv_gammaKernel_resolvent {b c α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    kernelConv (temperedMittagLefflerKernel b c α) (gammaKernel b c α) t =
      temperedMittagLefflerKernel b c α t - gammaKernel b c α t := by
  have h1 : temperedMittagLefflerKernel b c α = fun s ↦ Real.exp (-b * s) *
      mittagLefflerKernel c α s := funext fun s ↦ by
    simp [temperedMittagLefflerKernel, mittagLefflerKernel]; ring
  have h2 : gammaKernel b c α = fun s ↦ Real.exp (-b * s) * fracKernel c α s := funext fun s ↦ by
    simp [gammaKernel, fracKernel]; ring
  rw [h1, h2, kernelConv_exp_mul, kernelConv_fracKernel_resolvent hα ht]; ring

/-- Row 5 resolvent identity: tempered Mittag-Leffler resolvent of tempered Mittag-Leffler. -/
theorem kernelConv_temperedMittagLefflerKernel_resolvent {b c α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    kernelConv (fun s ↦ c * Real.exp (-b * s) * s ^ (α - 1) *
          Real.mittagLeffler α α (2 * c * s ^ α))
        (temperedMittagLefflerKernel b c α) t =
      (c * Real.exp (-b * t) * t ^ (α - 1) * Real.mittagLeffler α α (2 * c * t ^ α)) -
        temperedMittagLefflerKernel b c α t := by
  have h1 : (fun s ↦ c * Real.exp (-b * s) * s ^ (α - 1) *
        Real.mittagLeffler α α (2 * c * s ^ α)) =
      fun s ↦ Real.exp (-b * s) * (c * s ^ (α - 1) * Real.mittagLeffler α α (2 * c * s ^ α)) :=
    funext fun s ↦ by ring
  have h2 : temperedMittagLefflerKernel b c α = fun s ↦ Real.exp (-b * s) *
      mittagLefflerKernel c α s := funext fun s ↦ by
    simp [temperedMittagLefflerKernel, mittagLefflerKernel]; ring
  rw [h1, h2, kernelConv_exp_mul, kernelConv_mittagLefflerKernel_resolvent hα ht]
  simp only [mittagLefflerKernel]; ring

theorem isVolterraResolventOn_expKernel (b c T : ℝ) :
    IsVolterraResolventOn T (expKernel b c) (expKernel (b - c) c) :=
  ⟨integrableOn_expKernel b c T, integrableOn_expKernel (b - c) c T,
    ae_of_all _ fun t ↦ kernelConv_expKernel_resolvent b c t⟩

theorem isVolterraResolventOn_fracKernel {c α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    IsVolterraResolventOn T (fracKernel c α) (mittagLefflerKernel c α) :=
  ⟨integrableOn_fracKernel hα hT, integrableOn_mittagLefflerKernel hα hT,
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ kernelConv_fracKernel_resolvent hα ht.1⟩

theorem isVolterraResolventOn_gammaKernel {b c α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    IsVolterraResolventOn T (gammaKernel b c α) (temperedMittagLefflerKernel b c α) :=
  ⟨integrableOn_gammaKernel hα hT, integrableOn_temperedMittagLefflerKernel hα hT,
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ kernelConv_gammaKernel_resolvent hα ht.1⟩

theorem isVolterraResolventOn_mittagLefflerKernel {c α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    IsVolterraResolventOn T (mittagLefflerKernel c α)
      (fun s ↦ c * s ^ (α - 1) * Real.mittagLeffler α α (2 * c * s ^ α)) :=
  ⟨integrableOn_mittagLefflerKernel hα hT, IntegrableOn.congr_fun
    ((integrableOn_mittagLefflerKernel (c := 2 * c) hα hT).const_mul (1 / 2 : ℝ))
    (fun s _ ↦ by simp only [mittagLefflerKernel]; ring) measurableSet_Ioc,
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
      kernelConv_mittagLefflerKernel_resolvent hα ht.1⟩

theorem isVolterraResolventOn_temperedMittagLefflerKernel {b c α T : ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) :
    IsVolterraResolventOn T (temperedMittagLefflerKernel b c α)
      (fun s ↦ c * Real.exp (-b * s) * s ^ (α - 1) * Real.mittagLeffler α α (2 * c * s ^ α)) :=
  ⟨integrableOn_temperedMittagLefflerKernel hα hT, IntegrableOn.congr_fun
    ((integrableOn_temperedMittagLefflerKernel (b := b) (c := 2 * c) hα hT).const_mul (1 / 2 : ℝ))
    (fun s _ ↦ by simp only [temperedMittagLefflerKernel]; ring) measurableSet_Ioc,
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
      kernelConv_temperedMittagLefflerKernel_resolvent hα ht.1⟩

end AppendixATable

end Papers.arxiv_2511_13554
