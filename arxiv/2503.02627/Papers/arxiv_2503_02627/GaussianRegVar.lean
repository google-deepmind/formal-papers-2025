module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02627.GaussianRegVarCumulants

import PaperLib.Probability.Moments.MultivariateCumulant.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Regularly Varying Perturbation Characteristic Functions and Central Limit Theorems

Formalizes the central limit theorems under regularly varying perturbation characteristic
functions and the counterexample
for the variance factor (`Papers/arxiv_2503_02627/README.md`) from Gabriel Mastrilli,
*Asymptotic fluctuations of smooth linear statistics of independently perturbed lattices*,
`arXiv:2503.02627v1`, using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_02627.tendstoInDistribution_nonStat_regVar_sub_dim`: central limit theorem
  in the subcritical regime $\alpha < d$.
- `Papers.arxiv_2503_02627.tendstoInDistribution_nonStat_regVar_eq_dim_top`: central limit
  theorem in the critical divergent regime $\alpha = d$ with $L(u) \to \infty$ as $u \to 0^+$.
- `Papers.arxiv_2503_02627.not_tendsto_zero_of_hasCharFunRadialAsymptotic_two`: impossibility of
  $L(u) \to 0$ as $u \to 0^+$ when $\alpha = 2$.
- `Papers.arxiv_2503_02627.tendstoInDistribution_nonStat_regVar_dim_two_finite_limit`: central
  limit theorem in dimension $d = 2$ with $\alpha = 2$ and finite limit $\lim_{u \to 0^+} L(u)$.
- `Papers.arxiv_2503_02627.thm_tcl_var_unbounded_2_gen`: unified regularly varying central limit
  theorem across dimensions $d \ge 1$.
- `Papers.arxiv_2503_02627.thm_tcl_var_unbounded_2`: central limit theorem in dimension $d = 2$
  for regularly varying perturbation characteristic functions (Theorem 3.4,
  with verified factor-$2$ limiting variance).
- `Papers.arxiv_2503_02627.not_thm_tcl_var_unbounded_2_factor_one`: counterexample showing the
  factor-$1$ variance formula fails in Theorem 3.4.

## Source correspondence

- `main.tex`:
  - Section 3.2.3, Theorem 3.4:
    `tendstoInDistribution_nonStat_regVar_sub_dim`,
    `tendstoInDistribution_nonStat_regVar_eq_dim_top`,
    `not_tendsto_zero_of_hasCharFunRadialAsymptotic_two`,
    `tendstoInDistribution_nonStat_regVar_dim_two_finite_limit`,
    `thm_tcl_var_unbounded_2_gen`, `thm_tcl_var_unbounded_2`,
    `not_thm_tcl_var_unbounded_2_factor_one`.
-/

public section

namespace Papers.arxiv_2503_02627

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap
  Topology

/-! ### 1. Shared Rescaling, Moment, and Variance Helpers -/

private lemma aemeasurable_rescaled_nonStatLinearStat {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (s : ℝ → ℝ) (r : ℝ) :
    AEMeasurable (fun ω ↦ s r * (nonStatLinearStat f ξ r ω - r ^ d * ∫ x, f x)) P :=
  ((aemeasurable_nonStatLinearStat hd f hξ_indep hξ_id r).sub_const _).const_mul _

private lemma integrable_pow_rescaled_nonStatLinearStat {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {s : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Integrable (fun ω ↦ (s r * (nonStatLinearStat f ξ r ω - r ^ d * ∫ x, f x)) ^ k) P := by
  have heq : (fun ω ↦ (s r * (nonStatLinearStat f ξ r ω - r ^ d * ∫ x, f x)) ^ k) =
      fun ω ↦ s r ^ k * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
        (-(r ^ d * ∫ x, f x)) ^ (k - j) * nonStatLinearStat f ξ r ω ^ j := funext fun ω ↦ by
    rw [mul_pow, sub_eq_add_neg, add_pow]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact (integrable_finsetSum _ fun j _ ↦
    (integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr j).const_mul _).const_mul _

private lemma tendsto_mean_rescaled_regVar_zero {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α : ℝ} (hαd : α ≤ (d : ℝ)) {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α L) :
    Tendsto (fun r : ℝ ↦ ∫ ω, L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ ((α - (d : ℝ)) / 2) *
        (nonStatLinearStat f ξ r ω - r ^ d * ∫ x, f x) ∂P)
      atTop (𝓝 0) := by
  rcases cor_expec_var_mean f hξ_indep hξ_id zero_lt_one with ⟨C₁, _, hC₁⟩
  have hslow := tendsto_rpow_neg_div_slowlyVarying_inv hd (hξ_id 0).aemeasurable_snd hL hφ
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hslow_sqrt : Tendsto (fun r : ℝ ↦ (r ^ (-(1 / 2 : ℝ)) / L r⁻¹) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.comp
      hslow
    rw [Real.zero_rpow (by norm_num)] at hc; exact hc
  have hupper := (hslow_sqrt.mul (tendsto_rpow_neg_atTop (by linarith :
    0 < 3 / 4 - (α - (d : ℝ)) / 2))).const_mul C₁
  rw [mul_zero, mul_zero] at hupper
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_inv_atTop_nhdsGT_zero.eventually hL.eventually_pos] with r hr1 hLr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hint1 : Integrable (nonStatLinearStat f ξ r) P := by
    simpa only [pow_one] using integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr_pos 1
  rw [integral_const_mul, integral_sub hint1 (integrable_const _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hLr.le _) (Real.rpow_nonneg hr_pos.le _))]
  refine (mul_le_mul_of_nonneg_left (hC₁ hr_pos)
    (mul_nonneg (Real.rpow_nonneg hLr.le _) (Real.rpow_nonneg hr_pos.le _))).trans_eq ?_
  rw [Real.div_rpow (Real.rpow_nonneg hr_pos.le _) hLr.le (1 / 2 : ℝ), ← Real.rpow_mul hr_pos.le,
    div_eq_mul_inv (r ^ _), ← Real.rpow_neg hLr.le]
  have hrpow : r ^ ((α - (d : ℝ)) / 2) * r ^ (-1 : ℝ) =
      r ^ (-(1 / 2 : ℝ) * (1 / 2 : ℝ)) * r ^ (-(3 / 4 - (α - (d : ℝ)) / 2)) := by
    rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 1; ring
  calc L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ ((α - (d : ℝ)) / 2) * (C₁ * r ^ (-1 : ℝ))
      = C₁ * (L r⁻¹ ^ (-(1 / 2 : ℝ)) * (r ^ ((α - (d : ℝ)) / 2) * r ^ (-1 : ℝ))) := by ring
    _ = C₁ * (r ^ (-(1 / 2 : ℝ) * (1 / 2 : ℝ)) * L r⁻¹ ^ (-(1 / 2 : ℝ)) *
          r ^ (-(3 / 4 - (α - (d : ℝ)) / 2))) := by rw [hrpow]; ring

private lemma tendsto_second_moment_rescaled_regVar {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α : ℝ} (hα : α ∈ Ioc 0 2) (hαd : α ≤ (d : ℝ))
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α L) :
    Tendsto (fun r : ℝ ↦ ∫ ω, (L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ ((α - (d : ℝ)) / 2) *
        (nonStatLinearStat f ξ r ω - r ^ d * ∫ x, f x)) ^ 2 ∂P)
      atTop (𝓝 (2 * ∫ x : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α)) := by
  let s : ℝ → ℝ := fun r ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ ((α - (d : ℝ)) / 2)
  let Y : ℝ → Ω → ℝ := fun r ω ↦ s r * (nonStatLinearStat f ξ r ω - r ^ d * ∫ x, f x)
  have hm2 := (tendsto_mean_rescaled_regVar_zero hd f hξ_indep hξ_id hαd hL hφ).pow 2
  rw [zero_pow two_ne_zero] at hm2
  have hsum := ((prop_var_of_hasCharFunRadialAsymptotic hd f hξ_indep hξ_id hα hL hφ).const_mul 2
    ).add hm2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_inv_atTop_nhdsGT_zero.eventually hL.eventually_pos] with r hr hLr
  have h1 : Integrable (nonStatLinearStat f ξ r) P := by
    simpa only [pow_one] using integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr 1
  have hYm : MemLp (Y r) 2 P :=
    (memLp_two_iff_integrable_sq (aemeasurable_rescaled_nonStatLinearStat hd f hξ_indep hξ_id s
      r).aestronglyMeasurable).mpr (integrable_pow_rescaled_nonStatLinearStat f hξ_indep hξ_id hr 2)
  have hv_eq := variance_eq_sub hYm
  have hv_scale : variance (Y r) P = s r ^ 2 * variance (nonStatLinearStat f ξ r) P := by
    dsimp only [Y]; rw [variance_const_mul, variance_sub_const h1.aestronglyMeasurable]
  have hs2 : s r ^ 2 = 2 * (r ^ (α - (d : ℝ)) / (2 * L r⁻¹)) := by
    dsimp only [s]
    rw [mul_pow, ← Real.rpow_natCast (L r⁻¹ ^ _), ← Real.rpow_mul hLr.le,
      ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr.le]
    norm_num; rw [Real.rpow_neg_one]; field_simp [hLr.ne']
  change 2 * ((r ^ (α - (d : ℝ)) / (2 * L r⁻¹)) * variance (nonStatLinearStat f ξ r) P) +
      (∫ ω, Y r ω ∂P) ^ 2 = ∫ ω, Y r ω ^ 2 ∂P
  rw [← mul_assoc, ← hs2, ← hv_scale, hv_eq]
  change (∫ ω, Y r ω ^ 2 ∂P) - (∫ ω, Y r ω ∂P) ^ 2 + (∫ ω, Y r ω ∂P) ^ 2 = ∫ ω, Y r ω ^ 2 ∂P
  ring

/-! ### 2. Subcritical and Critical Divergent Regimes -/

/-- Central limit theorem under regularly varying characteristic function in the subcritical
regime $\alpha < d$. -/
theorem tendstoInDistribution_nonStat_regVar_sub_dim {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α : ℝ} (hα : α ∈ Ioc 0 2) (hαd : α < (d : ℝ))
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α L)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨2 * ∫ x : EuclideanSpace ℝ (Fin d),
      ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α, mul_nonneg zero_le_two (integral_nonneg fun _ ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))⟩) P') :
    TendstoInDistribution
      (fun r ω ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ ((α - (d : ℝ)) / 2) *
        (nonStatLinearStat f ξ r ω - r ^ d * ∫ x, f x))
      atTop Z (fun _ ↦ P) P' := by
  let s : ℝ → ℝ := fun r ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ ((α - (d : ℝ)) / 2)
  let v : ℝ≥0 := ⟨2 * ∫ x : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α,
    mul_nonneg zero_le_two (integral_nonneg fun _ ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))⟩
  refine tendstoInDistribution_gaussianReal_of_eventually_cumulants v
    (aemeasurable_rescaled_nonStatLinearStat hd f hξ_indep hξ_id s) hZ
    (fun k ↦ (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦
      integrable_pow_rescaled_nonStatLinearStat f hξ_indep hξ_id (s := s) hr k)
    (tendsto_mean_rescaled_regVar_zero hd f hξ_indep hξ_id hαd.le hL hφ)
    (tendsto_second_moment_rescaled_regVar hd f hξ_indep hξ_id hα hαd.le hL hφ)
    ⟨Nat.floor (4 * (d : ℝ) / ((d : ℝ) - α)) + 3, fun m hm ↦ ?_⟩
  let ε : ℝ := ((d : ℝ) - α) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hslow := tendsto_rpow_neg_div_slowlyVarying_inv hd (hξ_id 0).aemeasurable_snd hL hφ hε_pos
  have hslow_sqrt : Tendsto (fun r : ℝ ↦ (r ^ (-ε) / L r⁻¹) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.comp
      hslow
    rw [Real.zero_rpow (by norm_num)] at hc; exact hc
  have hm_gt : 4 * (d : ℝ) / ((d : ℝ) - α) < (m : ℝ) := (Nat.lt_floor_add_one _).trans_le
    (by exact_mod_cast (by omega : Nat.floor (4 * (d : ℝ) / ((d : ℝ) - α)) + 1 ≤ m))
  have hexp_pos : 0 < (m : ℝ) * ε / 2 - (d : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hm_gt (by positivity : 0 < ((d : ℝ) - α) / 4)
    have h2 : 4 * (d : ℝ) / ((d : ℝ) - α) * (((d : ℝ) - α) / 4) = (d : ℝ) := by
      have hne : (d : ℝ) - α ≠ 0 := by linarith
      field_simp [hne]
    linarith [show (m : ℝ) * (((d : ℝ) - α) / 4) = (m : ℝ) * ε / 2 by dsimp only [ε]; ring]
  rcases abs_diagCumulant_nonStatLinearStat_le (by omega : 1 ≤ m) f hξ_indep hξ_id with
    ⟨c_m, _, hc_m⟩
  have hzero := ((hslow_sqrt.pow m).mul (tendsto_rpow_neg_atTop hexp_pos)).const_mul c_m
  rw [zero_pow (by omega : m ≠ 0), zero_mul, mul_zero] at hzero
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_inv_atTop_nhdsGT_zero.eventually hL.eventually_pos] with r hr1 hLr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hs_nn : 0 ≤ s r := mul_nonneg (Real.rpow_nonneg hLr.le _) (Real.rpow_nonneg hr_pos.le _)
  rw [PaperLib.ProbabilityTheory.diagCumulant_const_mul,
    diagCumulant_sub_const (by omega : 2 ≤ m)
      (fun k _ ↦ integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr_pos k),
    Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hs_nn]
  refine (mul_le_mul_of_nonneg_left (hc_m hr1) (pow_nonneg hs_nn m)).trans_eq ?_
  have hs_rew : s r = (r ^ (-ε) / L r⁻¹) ^ (1 / 2 : ℝ) * r ^ (-(ε / 2)) := by
    dsimp only [s]
    rw [Real.div_rpow (Real.rpow_nonneg hr_pos.le _) hLr.le (1 / 2 : ℝ),
      ← Real.rpow_mul hr_pos.le, div_eq_mul_inv (r ^ _), ← Real.rpow_neg hLr.le]
    have hrpow : r ^ (-ε * (1 / 2 : ℝ)) * r ^ (-(ε / 2)) = r ^ ((α - (d : ℝ)) / 2) := by
      rw [← Real.rpow_add hr_pos]; congr 1; dsimp only [ε]; ring
    rw [← hrpow]; ring
  rw [hs_rew, mul_pow, ← Real.rpow_natCast (r ^ (-(ε / 2))), ← Real.rpow_mul hr_pos.le]
  have hr_m : r ^ (-(ε / 2) * (m : ℝ)) * r ^ d = r ^ (-((m : ℝ) * ε / 2 - (d : ℝ))) := by
    rw [← Real.rpow_natCast r d, ← Real.rpow_add hr_pos]; congr 1; ring
  rw [show ((r ^ (-ε) / L r⁻¹) ^ (1 / 2 : ℝ)) ^ m * r ^ (-(ε / 2) * (m : ℝ)) * (c_m * r ^ d) =
      c_m * (((r ^ (-ε) / L r⁻¹) ^ (1 / 2 : ℝ)) ^ m * (r ^ (-(ε / 2) * (m : ℝ)) * r ^ d))
    from by ring, hr_m]

/-- Central limit theorem in the critical regime $\alpha = d$ with $L(u) \to \infty$ as
$u \to 0^+$ (Section 3.2.3, Eq. (25)). -/
theorem tendstoInDistribution_nonStat_regVar_eq_dim_top {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α : ℝ} (hα : α ∈ Ioc 0 2) (hαd : α = (d : ℝ))
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α L)
    (hL_top : Tendsto L (𝓝[>] 0) atTop)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨2 * ∫ x : EuclideanSpace ℝ (Fin d),
      ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α, mul_nonneg zero_le_two (integral_nonneg fun _ ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))⟩) P') :
    TendstoInDistribution
      (fun r ω ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ ((α - (d : ℝ)) / 2) *
        (nonStatLinearStat f ξ r ω - r ^ d * ∫ x, f x))
      atTop Z (fun _ ↦ P) P' := by
  subst hαd
  let s : ℝ → ℝ := fun r ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ (((d : ℝ) - (d : ℝ)) / 2)
  have hfun_eq (r : ℝ) : (fun ω ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ (((d : ℝ) - (d : ℝ)) / 2) *
      (nonStatLinearStat f ξ r ω - r ^ d * ∫ x, f x)) =
      fun ω ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) * (nonStatLinearStat f ξ r ω - r ^ d * ∫ x, f x) := by
    ext ω; simp [sub_self, zero_div, Real.rpow_zero, mul_one]
  let v : ℝ≥0 := ⟨2 * ∫ x : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (d : ℝ),
    mul_nonneg zero_le_two (integral_nonneg fun _ ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))⟩
  refine tendstoInDistribution_gaussianReal_of_eventually_cumulants v
    (aemeasurable_rescaled_nonStatLinearStat hd f hξ_indep hξ_id s) hZ
    (fun k ↦ (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦
      integrable_pow_rescaled_nonStatLinearStat f hξ_indep hξ_id (s := s) hr k)
    (tendsto_mean_rescaled_regVar_zero hd f hξ_indep hξ_id le_rfl hL hφ)
    (tendsto_second_moment_rescaled_regVar hd f hξ_indep hξ_id hα le_rfl hL hφ)
    ⟨3, fun m hm ↦ ?_⟩
  simp_rw [hfun_eq]
  exact tendsto_diagCumulant_regVar_eq_dim_zero hd hm f hξ_indep hξ_id hα rfl hL hφ hL_top

/-! ### 3. Impossibility of $L(0^+) = 0$ at $\alpha = 2$ and Dimension-2 Finite-Limit Case -/

/-- When $\alpha = 2$, `HasCharFunRadialAsymptotic (perturbationCharFun X P) 2 L` prohibits
$\lim_{u \to 0^+} L(u) = 0$. -/
theorem not_tendsto_zero_of_hasCharFunRadialAsymptotic_two {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun X P) 2 L) :
    ¬ Tendsto L (𝓝[>] 0) (𝓝 0) := by
  intro hL0
  let X' := hX.mk X
  have hX'_meas : Measurable X' := hX.measurable_mk
  have hX_ae := hX.ae_eq_mk
  have hφ_eq : ∀ k, perturbationCharFun X P k = perturbationCharFun X' P k := fun k ↦ by
    rw [perturbationCharFun_def, perturbationCharFun_def]
    exact integral_congr_ae (hX_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
  let ν : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  have hν_pos : ∀ n : ℕ, 0 < ν n := fun _ ↦ inv_pos.mpr (by positivity)
  have hν_lim0 : Tendsto ν atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hν_gt0 : Tendsto ν atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hν_lim0, Eventually.of_forall hν_pos⟩
  have hsin_slope : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[≠] 0) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
    rw [Real.cos_zero] at h; exact h.congr fun _ ↦ by simp [div_eq_inv_mul]
  have h_coord_zero : ∀ j : Fin d, ∀ᵐ ω ∂P, X' ω j = 0 := fun j ↦ by
    let e_j : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
    have hej_norm : ‖e_j‖ = 1 := by simp [e_j]
    have hej_ne : e_j ≠ 0 := fun h ↦ by simp [h] at hej_norm
    let k : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ ν n • e_j
    have hk_ne : ∀ n, k n ≠ 0 := fun n ↦ smul_ne_zero (hν_pos n).ne' hej_ne
    have hk_norm : ∀ n, ‖k n‖ = ν n := fun n ↦ by
      simp [k, norm_smul, Real.norm_of_nonneg (hν_pos n).le, hej_norm]
    have hk_lim : Tendsto k atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [zero_smul] using hν_lim0.smul_const e_j, Eventually.of_forall hk_ne⟩
    have hratio : Tendsto (fun n : ℕ ↦
        (1 - (perturbationCharFun X P (k n)).re) / (L (ν n) * ν n ^ 2)) atTop (𝓝 1) := by
      have hre := (Complex.continuous_re.tendsto 1).comp
        ((hasCharFunRadialAsymptotic_iff.mp hφ).comp hk_lim)
      rw [Complex.one_re] at hre
      refine hre.congr fun n ↦ ?_; dsimp only [Function.comp_apply]
      rw [hk_norm n, Real.rpow_two, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
    have hnum_zero : Tendsto (fun n : ℕ ↦
        (1 - (perturbationCharFun X P (k n)).re) / ν n ^ 2) atTop (𝓝 0) := by
      have hprod := hratio.mul (hL0.comp hν_gt0); rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [hν_gt0.eventually hL.eventually_pos] with n hLn
      dsimp only [Function.comp_apply]; field_simp [hLn.ne', (hν_pos n).ne']
    let F : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
      ENNReal.ofReal (Real.sin (Real.pi * ν n * X' ω j) ^ 2 / ν n ^ 2)
    have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦ (ENNReal.continuous_ofReal.comp
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
        Real.sin (Real.pi * ν n * v j) ^ 2 / ν n ^ 2)).measurable.comp hX'_meas
    have hF_int_lim : Tendsto (fun n : ℕ ↦ ∫⁻ ω, F n ω ∂P) atTop (𝓝 0) := by
      have h_eq : ∀ n : ℕ, ∫⁻ ω, F n ω ∂P =
          ENNReal.ofReal ((1 - (perturbationCharFun X P (k n)).re) / (2 * ν n ^ 2)) := fun n ↦ by
        have hint : Integrable (fun ω ↦ Real.sin (Real.pi * ν n * X' ω j) ^ 2 / ν n ^ 2) P :=
          Integrable.of_bound (((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
            Real.sin (Real.pi * ν n * v j) ^ 2 / ν n ^ 2).measurable.comp
              hX'_meas).aestronglyMeasurable) ((ν n ^ 2)⁻¹) (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)), div_eq_mul_inv]
            exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _)) (Real.sin_sq_le_one _))
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))]
        congr 1
        have hre := one_sub_re_charFun_map_eq_two_mul_integral_sin_sq (P := P)
          hX'_meas.aemeasurable ((2 * Real.pi) • k n)
        rw [← perturbationCharFun_eq_charFun hX'_meas.aemeasurable, ← hφ_eq] at hre
        have hsin_eq : (fun ω ↦ Real.sin (⟪X' ω, (2 * Real.pi) • k n⟫ / 2) ^ 2) =
            fun ω ↦ Real.sin (Real.pi * ν n * X' ω j) ^ 2 := funext fun ω ↦ by
          dsimp only [k, e_j]
          rw [inner_smul_right, inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
            starRingEnd_apply, star_trivial]
          congr 2; ring
        rw [hsin_eq] at hre
        have hsin_int : (∫ ω, Real.sin (Real.pi * ν n * X' ω j) ^ 2 ∂P) =
            (1 - (perturbationCharFun X P (k n)).re) / 2 := by linarith [hre]
        rw [show (fun ω ↦ Real.sin (Real.pi * ν n * X' ω j) ^ 2 / ν n ^ 2) =
            fun ω ↦ Real.sin (Real.pi * ν n * X' ω j) ^ 2 * (ν n ^ 2)⁻¹ from
          funext fun ω ↦ div_eq_mul_inv _ _, integral_mul_const, hsin_int, ← div_eq_mul_inv,
          div_div]
      simp_rw [h_eq]
      have hdiv := hnum_zero.div_const 2; rw [zero_div] at hdiv
      have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp hdiv; rw [ENNReal.ofReal_zero] at h0
      exact h0.congr fun n ↦ by dsimp only [Function.comp_apply]; congr 1; ring
    have hF_pt : ∀ ω, liminf (fun n ↦ F n ω) atTop = ENNReal.ofReal ((Real.pi * X' ω j) ^ 2) := by
      intro ω; refine Tendsto.liminf_eq ((ENNReal.continuous_ofReal.tendsto _).comp ?_)
      by_cases hx : X' ω j = 0
      · simp [hx]
      · have harg : Tendsto (fun n ↦ ν n * (Real.pi * X' ω j)) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨by simpa using hν_lim0.mul_const _,
            Eventually.of_forall fun n ↦ mul_ne_zero (hν_pos n).ne'
              (mul_ne_zero Real.pi_ne_zero hx)⟩
        have hq := (tendsto_const_nhds (x := Real.pi * X' ω j)).mul (hsin_slope.comp harg)
        rw [mul_one] at hq
        refine (hq.pow 2).congr fun n ↦ ?_; dsimp only [Function.comp_apply]
        have hx0 : Real.pi * X' ω j ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
        rw [show Real.pi * ν n * X' ω j = ν n * (Real.pi * X' ω j) by ring]
        field_simp [(hν_pos n).ne', hx0]
    have h_fatou := MeasureTheory.lintegral_liminf_le (μ := P) hF_meas (u := atTop)
    simp_rw [hF_pt] at h_fatou; rw [hF_int_lim.liminf_eq, nonpos_iff_eq_zero] at h_fatou
    have h_meas_lim : Measurable (fun ω ↦ ENNReal.ofReal ((Real.pi * X' ω j) ^ 2)) :=
      (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
        (Real.pi * v j) ^ 2)).measurable.comp hX'_meas
    filter_upwards [(lintegral_eq_zero_iff h_meas_lim).mp h_fatou] with ω hω
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hω)
      (sq_nonneg _)))).resolve_left Real.pi_ne_zero
  have hX_zero : X =ᵐ[P] 0 := by
    filter_upwards [hX_ae, ae_all_iff.mpr h_coord_zero] with ω hω h_all
    rw [hω]; exact PiLp.ext h_all
  have hφ_one : ∀ k : EuclideanSpace ℝ (Fin d), perturbationCharFun X P k = 1 := fun k ↦ by
    rw [perturbationCharFun_def]
    have h1 : (∫ ω, Complex.exp (2 * Real.pi * Complex.I * ⟪k, X ω⟫) ∂P) =
        ∫ _ω : Ω, (1 : ℂ) ∂P := integral_congr_ae (hX_zero.mono fun ω hω ↦ by simp [hω])
    rw [h1, integral_const, probReal_univ, one_smul]
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have hn : ‖e₀‖ = 1 := by simp [e₀]
    simp [h] at hn
  let k₀ : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ ν n • e₀
  have hk₀_lim : Tendsto k₀ atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [zero_smul] using hν_lim0.smul_const e₀,
      Eventually.of_forall fun n ↦ smul_ne_zero (hν_pos n).ne' he₀_ne⟩
  have h1 := (hasCharFunRadialAsymptotic_iff.mp hφ).comp hk₀_lim
  have h0 : Tendsto (fun n ↦
      (1 - perturbationCharFun X P (k₀ n)) / ((L ‖k₀ n‖ * ‖k₀ n‖ ^ (2 : ℝ) : ℝ) : ℂ))
      atTop (𝓝 0) := by simp_rw [hφ_one, sub_self, zero_div]; exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

private lemma tendsto_variance_regVar_dim_two_finite
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) 2 L)
    {c : ℝ} (hc : Tendsto L (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun r : ℝ ↦ variance (nonStatLinearStat f ξ r) P) atTop
      (𝓝 (2 * c * ∫ x : EuclideanSpace ℝ (Fin 2),
        ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (2 : ℝ))) := by
  have hvp := prop_var_of_hasCharFunRadialAsymptotic (by decide : 1 ≤ 2) f hξ_indep hξ_id
    (α := 2) (by norm_num) hL hφ
  have hprod : Tendsto (fun r : ℝ ↦ variance (nonStatLinearStat f ξ r) P) atTop
      (𝓝 ((∫ x : EuclideanSpace ℝ (Fin 2),
        ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (2 : ℝ)) * (2 * c))) := by
    refine (hvp.mul ((hc.comp tendsto_inv_atTop_nhdsGT_zero).const_mul 2)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      tendsto_inv_atTop_nhdsGT_zero.eventually hL.eventually_pos] with r _ hLr
    dsimp only [Function.comp_apply]
    have h1 : r ^ ((2 : ℝ) - ((2 : ℕ) : ℝ)) = 1 := by simp
    rw [h1]; field_simp [hLr.ne']
  rw [mul_comm] at hprod; exact hprod

private lemma bddOn_nonneg_variance_of_regVar_dim_two_finite
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) 2 L)
    {c : ℝ} (hc : Tendsto L (𝓝[>] 0) (𝓝 c)) :
    ∃ C ≥ 0, ∀ r : ℝ, 0 ≤ r → variance (nonStatLinearStat f ξ r) P ≤ C := by
  let M : ℝ := SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 4 0 f
  have hf_le (u : EuclideanSpace ℝ (Fin 2)) : f u ^ 2 ≤ M ^ 2 * (1 + ‖u‖ ^ 4)⁻¹ := by
    have h1 : |f u| * (1 + ‖u‖ ^ 4) ≤ M := by
      have h0 := SchwartzMap.le_seminorm ℝ 0 0 f u
      have h4 := SchwartzMap.le_seminorm ℝ 4 0 f u
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, one_mul] at h0 h4
      dsimp only [M]; linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _)
      ((le_mul_inv_iff₀ (by positivity : 0 < 1 + ‖u‖ ^ 4)).mpr h1) 2
    rw [sq_abs, mul_pow, sq ((1 + ‖u‖ ^ 4)⁻¹)] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))) (sq_nonneg M))
  rcases uniform_tsum_inv_one_add_norm_pow_two_mul (d := 2) with ⟨B, _, hB⟩
  have hsmall {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
      variance (nonStatLinearStat f ξ r) P ≤ M ^ 2 * B := by
    rcases diagCumulant_nonStatLinearStat_eq_tsum_singleSite (by decide : 1 ≤ 2) f hξ_indep hξ_id
      hr with ⟨hs, heq⟩
    rw [← diagCumulant_two_nonStatLinearStat f hξ_indep hξ_id hr, heq]
    let maj : (Fin 2 → ℤ) → Ω → ℝ := fun x ω ↦ M ^ 2 * (1 + ‖intLatticeVec x + ξ 0 ω‖ ^ 4)⁻¹
    have hmaj (x : Fin 2 → ℤ) : Integrable (maj x) P := Integrable.of_bound
      ((continuous_const.mul ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦
        1 + ‖intLatticeVec x + v‖ ^ 4).inv₀ fun _ ↦ by positivity)).aestronglyMeasurable
          |>.comp_aemeasurable (hξ_id 0).aemeasurable_snd) (M ^ 2) (Eventually.of_forall fun ω ↦ by
        dsimp only [maj]; rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (sq_nonneg M)
          (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))))
    have hpt (x : Fin 2 → ℤ) (ω : Ω) : f (r⁻¹ • (intLatticeVec x + ξ 0 ω)) ^ 2 ≤ maj x ω :=
      (hf_le _).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by
        have hn : ‖intLatticeVec x + ξ 0 ω‖ ≤ ‖r⁻¹ • (intLatticeVec x + ξ 0 ω)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
          exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hr).mpr hr1)
        linarith [pow_le_pow_left₀ (norm_nonneg _) hn 4])) (sq_nonneg M))
    refine le_of_tendsto hs.hasSum (Eventually.of_forall fun F ↦ (Finset.sum_le_sum fun x _ ↦ ?_
      ).trans ((integral_finsetSum F fun x _ ↦ hmaj x).symm.trans_le ((integral_mono
        (integrable_finsetSum F fun x _ ↦ hmaj x) (integrable_const (M ^ 2 * B)) fun ω ↦ by
          dsimp only [maj]; rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (((hB (ξ 0 ω)).1.sum_le_tsum F
            fun _ _ ↦ by positivity).trans (hB (ξ 0 ω)).2) (sq_nonneg M)).trans_eq (by simp))))
    rw [diagCumulant_two]
    exact (sub_le_self _ (sq_nonneg _)).trans (integral_mono ((hmaj x).mono'
      ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦ f (r⁻¹ • (intLatticeVec x + v))
        ^ 2).aestronglyMeasurable.comp_aemeasurable (hξ_id 0).aemeasurable_snd)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x ω))
      (hmaj x) (hpt x))
  let I_lim : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (2 : ℝ)
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp
    (tendsto_variance_regVar_dim_two_finite f hξ_indep hξ_id hL hφ hc) 1 one_pos
  rcases cor_expec_var_variance (d := 2) f hξ_indep hξ_id zero_lt_one with ⟨C_var, _, hCv⟩
  let R₀ : ℝ := max R 1
  let C_mid : ℝ := R₀ ^ 2 * (∫ x : EuclideanSpace ℝ (Fin 2), ‖fourierPaperReal f x‖ ^ 2) + C_var
  refine ⟨max (M ^ 2 * B) (max C_mid (2 * c * I_lim + 1)), by positivity, fun r hr0 ↦ ?_⟩
  rcases eq_or_lt_of_le hr0 with rfl | hr
  · rw [nonStatLinearStat_zero_eq f ξ (by decide), variance_zero]; positivity
  · by_cases hr1 : r ≤ 1
    · exact (hsmall hr hr1).trans (le_max_left _ _)
    · by_cases hrR : r ≤ R₀
      · rcases integrable_fourier_sq_mul_one_sub_charFun f (hξ_id 0).aemeasurable_snd r with
          ⟨hbd, _, hle⟩
        have h1 := (abs_le.mp (hCv hr)).2
        have h2 := mul_le_mul (pow_le_pow_left₀ hr.le hrR 2) hle
          (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hbd x).1) (sq_nonneg R₀)
        have h3 : r ^ (-1 : ℝ) ≤ 1 :=
          Real.rpow_neg_one r ▸ inv_le_one_of_one_le₀ (le_of_not_ge hr1)
        exact (by dsimp only [C_mid]; nlinarith : variance (nonStatLinearStat f ξ r) P ≤ C_mid
          ).trans ((le_max_left _ _).trans (le_max_right _ _))
      · have hdist := Real.dist_eq _ _ ▸ hR r ((le_max_left R 1).trans (le_of_not_ge hrR))
        exact (by linarith [(abs_lt.mp hdist).2] :
          variance (nonStatLinearStat f ξ r) P ≤ 2 * c * I_lim + 1).trans
          ((le_max_right _ _).trans (le_max_right _ _))

private lemma bddAbove_variance_of_regVar_dim_two_finite
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) 2 L)
    {c : ℝ} (hc : Tendsto L (𝓝[>] 0) (𝓝 c)) :
    BddAbove (range fun r : ℝ ↦ variance (nonStatLinearStat f ξ r) P) := by
  obtain ⟨C_pos, _, hC_pos⟩ :=
    bddOn_nonneg_variance_of_regVar_dim_two_finite f hξ_indep hξ_id hL hφ hc
  let ξ_neg : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2) := fun x ω ↦ -ξ (-x) ω
  have hφ_neg : HasCharFunRadialAsymptotic (perturbationCharFun (ξ_neg 0) P) 2 L := by
    rw [hasCharFunRadialAsymptotic_iff]
    have hneg0 : Tendsto (fun k : EuclideanSpace ℝ (Fin 2) ↦ -k) (𝓝 0) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0 : EuclideanSpace ℝ (Fin 2))
    have hneg_lim : Tendsto (fun k : EuclideanSpace ℝ (Fin 2) ↦ -k) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hneg0.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun _ hk ↦ neg_ne_zero.mpr hk⟩
    refine ((hasCharFunRadialAsymptotic_iff.mp hφ).comp hneg_lim).congr fun k ↦ ?_
    dsimp only [Function.comp_apply, ξ_neg]
    rw [neg_zero, perturbationCharFun_def, perturbationCharFun_def]
    have heq : (∫ ω, Complex.exp (2 * Real.pi * Complex.I * ⟪k, -ξ 0 ω⟫) ∂P) =
        ∫ ω, Complex.exp (2 * Real.pi * Complex.I * ⟪-k, ξ 0 ω⟫) ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [inner_neg_right, inner_neg_left])
    rw [heq, norm_neg]
  have hξ_neg_id : ∀ x, IdentDistrib (ξ_neg x) (ξ_neg 0) P P := fun x ↦ by
    simpa [ξ_neg] using identDistrib_neg_reindexed hξ_id x
  obtain ⟨C_neg, _, hC_neg⟩ := bddOn_nonneg_variance_of_regVar_dim_two_finite f
    (iIndepFun_neg_reindexed hξ_indep) hξ_neg_id hL hφ_neg hc
  refine ⟨max C_pos C_neg, ?_⟩
  rintro _ ⟨r, rfl⟩
  rcases le_total 0 r with hr | hr
  · exact (hC_pos r hr).trans (le_max_left _ _)
  · rw [show (fun r ↦ variance (nonStatLinearStat f ξ r) P) r =
        variance (nonStatLinearStat f ξ r) P from rfl,
      show nonStatLinearStat f ξ r = nonStatLinearStat f ξ_neg (-r) from
        funext fun ω ↦ nonStatLinearStat_neg_eq f ξ ω]
    exact (hC_neg (-r) (neg_nonneg.mpr hr)).trans (le_max_right _ _)

/-- Central limit theorem in dimension $d = 2$ at the critical exponent $\alpha = 2$ when
$L(u) \to c \in [0, \infty)$ as $u \to 0^+$. -/
theorem tendstoInDistribution_nonStat_regVar_dim_two_finite_limit
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) 2 L)
    (hL_fin : ∃ c : ℝ, Tendsto L (𝓝[>] 0) (𝓝 c))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨2 * ∫ x : EuclideanSpace ℝ (Fin 2),
      ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (2 : ℝ), mul_nonneg zero_le_two (integral_nonneg fun _ ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))⟩) P') :
    TendstoInDistribution
      (fun r ω ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) * (nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x))
      atTop Z (fun _ ↦ P) P' := by
  let v : ℝ≥0 := ⟨2 * ∫ x : EuclideanSpace ℝ (Fin 2), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (2 : ℝ),
    mul_nonneg zero_le_two (integral_nonneg fun _ ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))⟩
  let Y : ℝ → Ω → ℝ := fun r ω ↦
    L r⁻¹ ^ (-(1 / 2 : ℝ)) * (nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x)
  have hY_meas : ∀ r, AEMeasurable (Y r) P := fun r ↦
    aemeasurable_rescaled_nonStatLinearStat (by decide : 1 ≤ 2) f hξ_indep hξ_id
      (fun r ↦ L r⁻¹ ^ (-(1 / 2 : ℝ))) r
  by_cases hf : ∃ x₀ : EuclideanSpace ℝ (Fin 2), f x₀ ≠ 0
  · obtain ⟨c, hc⟩ := hL_fin
    have hc_pos : 0 < c := lt_of_le_of_ne
      (ge_of_tendsto hc (hL.eventually_pos.mono fun _ hu ↦ hu.le))
      (Ne.symm fun hc0 : c = 0 ↦ not_tendsto_zero_of_hasCharFunRadialAsymptotic_two
        (by decide : 1 ≤ 2) (hξ_id 0).aemeasurable_snd hL hφ (hc0 ▸ hc))
    have hF_ne : ∃ x₀ : EuclideanSpace ℝ (Fin 2), fourierPaperReal f x₀ ≠ 0 := by
      by_contra! hzero
      have hpos := integral_norm_sq_fourierPaperReal_mul_rpow_pos (by decide : 1 ≤ 2) f hf two_pos
      simp_rw [hzero, norm_zero, zero_pow two_ne_zero, zero_mul, integral_zero] at hpos
      exact lt_irrefl 0 hpos
    have hξ_L2 : Integrable (fun ω ↦ ‖ξ 0 ω‖ ^ 2) P :=
      (prop_var_bounded f hF_ne hξ_indep hξ_id).mp
        (bddAbove_variance_of_regVar_dim_two_finite f hξ_indep hξ_id hL hφ hc)
    have hξ₀_m := (hξ_id 0).aemeasurable_snd
    let ξ₀ := hξ₀_m.mk (ξ 0)
    have hξ₀_meas : Measurable ξ₀ := hξ₀_m.measurable_mk
    have hξ₀_id : IdentDistrib ξ₀ (ξ 0) P P :=
      ⟨hξ₀_meas.aemeasurable, hξ₀_m, Measure.map_congr hξ₀_m.ae_eq_mk.symm⟩
    let ξ₁ : Ω × Ω → EuclideanSpace ℝ (Fin 2) := fun p ↦ ξ₀ p.1
    let ξ₂ : Ω × Ω → EuclideanSpace ℝ (Fin 2) := fun p ↦ ξ₀ p.2
    have hξ₁ : IdentDistrib ξ₁ (ξ 0) (P.prod P) P :=
      (⟨measurable_fst.aemeasurable, aemeasurable_id, by simp⟩ :
        IdentDistrib Prod.fst id (P.prod P) P).comp hξ₀_meas |>.trans hξ₀_id
    have hξ₂ : IdentDistrib ξ₂ (ξ 0) (P.prod P) P :=
      (⟨measurable_snd.aemeasurable, aemeasurable_id, by simp⟩ :
        IdentDistrib Prod.snd id (P.prod P) P).comp hξ₀_meas |>.trans hξ₀_id
    have hind₁₂ : ξ₁ ⟂ᵢ[P.prod P] ξ₂ := indepFun_prod hξ₀_meas hξ₀_meas
    let I_lim : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (2 : ℝ)
    let v_bdd_r : ℝ := 2 * Real.pi ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2),
      ‖fourierPaperReal f x‖ ^ 2 * ∫ ω', ⟪ξ₁ ω' - ξ₂ ω', x⟫ ^ 2 ∂(P.prod P)
    let v_bdd : ℝ≥0 := ⟨v_bdd_r, mul_nonneg (by positivity) (integral_nonneg fun _ ↦
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))⟩
    have hvar_bdd := tendsto_variance_nonStatLinearStat_dim_two f hξ_indep hξ_id hξ_L2 hξ₁ hξ₂
      hind₁₂
    have hL_inv : Tendsto (fun r : ℝ ↦ L r⁻¹) atTop (𝓝 c) :=
      hc.comp tendsto_inv_atTop_nhdsGT_zero
    have hv_eq : v_bdd_r = 2 * c * I_lim := tendsto_nhds_unique hvar_bdd
      (tendsto_variance_regVar_dim_two_finite f hξ_indep hξ_id hL hφ hc)
    have htid_scaled := (thm_tcl_var_bouded f hξ_indep hξ_id hξ_L2 hξ₁ hξ₂ hind₁₂
      (P'' := gaussianReal 0 v_bdd) (Z := id) HasLaw.id).continuous_comp
      (g := fun t : ℝ ↦ c ^ (-(1 / 2 : ℝ)) * t) (continuous_const_mul _)
    have hlaw_scaled : HasLaw (fun t : ℝ ↦ c ^ (-(1 / 2 : ℝ)) * t) (gaussianReal 0 v)
        (gaussianReal 0 v_bdd) := by
      have h := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 v_bdd))
        (c ^ (-(1 / 2 : ℝ)))
      have hv_scaled : NNReal.mk ((c ^ (-(1 / 2 : ℝ))) ^ 2) (sq_nonneg _) * v_bdd = v := by
        ext; change (c ^ (-(1 / 2 : ℝ))) ^ 2 * v_bdd_r = 2 * I_lim
        rw [hv_eq, ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc_pos.le]
        norm_num; rw [Real.rpow_neg_one]; field_simp [hc_pos.ne']
      rw [mul_zero, hv_scaled] at h; exact h
    let X_lim : ℝ → Ω → ℝ := fun r ω ↦
      c ^ (-(1 / 2 : ℝ)) * (nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x)
    have hX_tid : TendstoInDistribution X_lim atTop Z (fun _ ↦ P) P' := by
      refine ⟨htid_scaled.forall_aemeasurable, hZ.aemeasurable, ?_⟩
      have hprob_eq : (⟨(gaussianReal 0 v_bdd).map (fun x : ℝ ↦ c ^ (-(1 / 2 : ℝ)) * id x),
          inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Z, inferInstance⟩ :=
        ProbabilityMeasure.toMeasure_injective (hlaw_scaled.map_eq.trans hZ.map_eq.symm)
      simpa only [X_lim, Function.comp_def, hprob_eq] using htid_scaled.tendsto
    have h2 (r : ℝ) (hr : 0 < r) :
        Integrable (fun ω ↦ (nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x) ^ 2) P :=
      integrable_pow_rescaled_nonStatLinearStat f hξ_indep hξ_id hr (s := fun _ ↦ 1) 2 |>.congr
        (Eventually.of_forall fun ω ↦ by simp)
    have hmean_diff : Tendsto (fun r : ℝ ↦
        ∫ ω, (nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x) ∂P) atTop (𝓝 0) := by
      rcases cor_expec_var_mean (d := 2) f hξ_indep hξ_id zero_lt_one with ⟨Cm, _, hCm⟩
      refine squeeze_zero_norm' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
        (by simpa using tendsto_inv_atTop_zero.const_mul Cm)
      have h1 : Integrable (nonStatLinearStat f ξ r) P := by
        simpa only [pow_one] using integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr 1
      rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul, Real.norm_eq_abs]; simpa [Real.rpow_neg_one] using hCm hr
    have hm2_diff : Tendsto (fun r : ℝ ↦
        ∫ ω, (nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x) ^ 2 ∂P) atTop (𝓝 v_bdd_r) := by
      have hm2 := hmean_diff.pow 2; rw [zero_pow two_ne_zero] at hm2
      have hadd := hvar_bdd.add hm2; rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have h1 : Integrable (nonStatLinearStat f ξ r) P := by
        simpa only [pow_one] using integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr 1
      have hm : MemLp (fun ω ↦ nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x) 2 P :=
        (memLp_two_iff_integrable_sq ((aemeasurable_nonStatLinearStat (by decide : 1 ≤ 2) f
          hξ_indep hξ_id r).sub_const _).aestronglyMeasurable).mpr (h2 r hr)
      have hv := (variance_sub_const h1.aestronglyMeasurable (r ^ 2 * ∫ x, f x)).symm
      rw [variance_eq_sub hm] at hv
      change variance (nonStatLinearStat f ξ r) P =
        (∫ ω, (nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x) ^ 2 ∂P) -
          (∫ ω, (nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x) ∂P) ^ 2 at hv
      linarith
    have hcoeff : Tendsto (fun r : ℝ ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) - c ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      have hc_cont := (Real.continuousAt_rpow_const c (-(1 / 2 : ℝ))
        (Or.inl hc_pos.ne')).tendsto.comp hL_inv
      simpa [sub_self] using hc_cont.sub_const (c ^ (-(1 / 2 : ℝ)))
    have hinm : TendstoInMeasure P (Y - X_lim) atTop 0 := by
      rw [tendstoInMeasure_iff_measureReal_norm]
      intro ε hε
      have hlim_l2 := (((hcoeff.pow 2).mul hm2_diff).div_const (ε ^ 2))
      rw [zero_pow two_ne_zero, zero_mul, zero_div] at hlim_l2
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim_l2
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      simp only [Pi.zero_apply]
      have hdiff_eq : (fun ω ↦ ‖(Y - X_lim) r ω - 0‖ ^ 2) = fun ω ↦
          (L r⁻¹ ^ (-(1 / 2 : ℝ)) - c ^ (-(1 / 2 : ℝ))) ^ 2 *
            (nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x) ^ 2 := funext fun ω ↦ by
        dsimp only [Pi.sub_apply, Y, X_lim]
        rw [sub_zero, Real.norm_eq_abs, sq_abs, ← sub_mul, mul_pow]
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hdiff_eq ▸ (h2 r hr).const_mul _) (ε ^ 2)
      have hset_eq : {ω | ε ≤ ‖(Y - X_lim) r ω - 0‖} =
          {ω | ε ^ 2 ≤ ‖(Y - X_lim) r ω - 0‖ ^ 2} := by
        ext ω; simp only [mem_ofPred_eq]
        exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 2,
          fun h ↦ le_of_sq_le_sq (by simpa [sq_abs] using h) (norm_nonneg _)⟩
      refine (le_div_iff₀' (sq_pos_of_pos hε)).mpr ?_
      rw [hset_eq]; exact hmarkov.trans_eq (by rw [hdiff_eq, integral_const_mul])
    exact tendstoInDistribution_of_tendstoInMeasure_sub Y Z hX_tid hinm hY_meas
  · push Not at hf
    have hf0 : f = 0 := by ext x; exact hf x
    subst hf0
    have hfp : ∀ x : EuclideanSpace ℝ (Fin 2),
        fourierPaperReal (⇑(0 : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))) x = 0 := fun x ↦ by
      rw [fourierPaperReal_def, fourierPaper_def]; simp
    have hv0 : v = 0 := Subtype.ext (by
      simp_rw [v, hfp, norm_zero, zero_pow two_ne_zero, zero_mul, integral_zero, mul_zero]; simp)
    have hlaw_dirac : P'.map Z = Measure.dirac 0 := by
      rw [hZ.map_eq]; change gaussianReal 0 v = Measure.dirac 0; rw [hv0, gaussianReal_zero_var]
    refine ⟨hY_meas, hZ.aemeasurable, ?_⟩
    have hconst : (fun r : ℝ ↦ (⟨P.map (Y r),
        (Measure.isProbabilityMeasure_map_iff (hY_meas r)).mpr inferInstance⟩ :
          ProbabilityMeasure ℝ)) =
        fun _ ↦ ⟨P'.map Z, (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr
          inferInstance⟩ := funext fun r ↦ ProbabilityMeasure.toMeasure_injective (by
      change P.map (Y r) = P'.map Z
      rw [hlaw_dirac, show Y r = fun _ ↦ (0 : ℝ) from funext fun ω ↦ by
        simp [Y, nonStatLinearStat_def], Measure.map_const, measure_univ, one_smul])
    rw [hconst]; exact tendsto_const_nhds

/-! ### 4. Unified Regularly Varying CLT and Factor-1 Counterexample -/

/-- Unified central limit theorem under regularly varying characteristic functions covering
$\alpha < d$, $\alpha = d$ with $L(u) \to \infty$, and $d = \alpha = 2$ with finite limit
$\lim_{u \to 0^+} L(u)$. -/
theorem thm_tcl_var_unbounded_2_gen {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α : ℝ} (hα : α ∈ Ioc 0 2)
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α L)
    (h_case : α < (d : ℝ) ∨ (α = (d : ℝ) ∧ Tendsto L (𝓝[>] 0) atTop) ∨
      (d = 2 ∧ α = 2 ∧ ∃ c : ℝ, Tendsto L (𝓝[>] 0) (𝓝 c)))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨2 * ∫ x : EuclideanSpace ℝ (Fin d),
      ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α, mul_nonneg zero_le_two (integral_nonneg fun _ ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))⟩) P') :
    TendstoInDistribution
      (fun r ω ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ ((α - (d : ℝ)) / 2) *
        (nonStatLinearStat f ξ r ω - r ^ d * ∫ x, f x))
      atTop Z (fun _ ↦ P) P' := by
  rcases h_case with hαd | ⟨hαd, hL_top⟩ | ⟨rfl, rfl, hL_fin⟩
  · exact tendstoInDistribution_nonStat_regVar_sub_dim hd f hξ_indep hξ_id hα hαd hL hφ hZ
  · exact tendstoInDistribution_nonStat_regVar_eq_dim_top hd f hξ_indep hξ_id hα hαd hL hφ hL_top hZ
  · simpa [Real.rpow_zero, mul_one] using
      tendstoInDistribution_nonStat_regVar_dim_two_finite_limit f hξ_indep hξ_id hL hφ hL_fin hZ

/-- Central limit theorem in dimension $d = 2$ for regularly varying perturbation characteristic
functions (Theorem 3.4, with verified factor-$2$ limiting variance).
See `Papers/arxiv_2503_02627/README.md` (`## Formalization Notes`). -/
theorem thm_tcl_var_unbounded_2 (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α : ℝ} (hα : α ∈ Ioc 0 2)
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hL_lim : Tendsto L (𝓝[>] 0) atTop ∨ ∃ c : ℝ, Tendsto L (𝓝[>] 0) (𝓝 c))
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α L)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨2 * ∫ x : EuclideanSpace ℝ (Fin 2),
      ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α, mul_nonneg zero_le_two (integral_nonneg fun _ ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))⟩) P') :
    TendstoInDistribution
      (fun r ω ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ ((α - 2) / 2) *
        (nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x))
      atTop Z (fun _ ↦ P) P' := by
  exact thm_tcl_var_unbounded_2_gen (by decide : 1 ≤ 2) f hξ_indep hξ_id hα hL hφ (by
    rcases lt_or_eq_of_le hα.2 with hlt | rfl
    · exact Or.inl (by norm_num; exact hlt)
    · rcases hL_lim with htop | hfin
      · exact Or.inr (Or.inl ⟨by norm_num, htop⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, hfin⟩)) hZ

/-- Counterexample showing that the factor-$1$ limiting variance in
Theorem 3.4 fails for $f(x) = \exp(-\|x\|^2)$ and i.i.d. standard Gaussian
perturbations $\xi_x \sim \mathcal{N}(0, I_2)$ (where $1 - \varphi(k) \sim 2\pi^2 \|k\|^2$, so
$L \equiv 2\pi^2$ and $\alpha = 2$), because the true limiting variance carries the factor $2$
(`thm_tcl_var_unbounded_2`). See `Papers/arxiv_2503_02627/README.md` (`## Formalization Notes`). -/
theorem not_thm_tcl_var_unbounded_2_factor_one :
    ∃ (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)) (α : ℝ) (L : ℝ → ℝ) (Z : Ω' → ℝ),
      iIndepFun ξ P ∧ (∀ x, IdentDistrib (ξ x) (ξ 0) P P) ∧
      α ∈ Ioc (0 : ℝ) 2 ∧ IsSlowlyVaryingAtZero L ∧
      (Tendsto L (𝓝[>] 0) atTop ∨ ∃ c : ℝ, Tendsto L (𝓝[>] 0) (𝓝 c)) ∧
      HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α L ∧
      HasLaw Z (gaussianReal 0 ⟨∫ x : EuclideanSpace ℝ (Fin 2),
        ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α, integral_nonneg fun _ ↦
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)⟩) P' ∧
      ¬ TendstoInDistribution
        (fun r ω ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) * r ^ ((α - 2) / 2) *
          (nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x))
        atTop Z (fun _ ↦ P) P' := by
  let f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM
    (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (1 : ℂ)) (by norm_num))
  let Ω := (Fin 2 → ℤ) → (Fin 2 → ℝ)
  let μ₀ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let P : Measure Ω := Measure.infinitePi fun _ : Fin 2 → ℤ ↦ μ₀
  let emb : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
  have hemb_meas : Measurable emb := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable
  let ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2) := fun x ω ↦ emb (ω x)
  have hev (y : Fin 2 → ℤ) : IdentDistrib (· y) id P μ₀ := ⟨(measurable_pi_apply y).aemeasurable,
    aemeasurable_id, by simpa using Measure.infinitePi_map_eval (fun _ : Fin 2 → ℤ ↦ μ₀) y⟩
  have hξ_id (x : Fin 2 → ℤ) : IdentDistrib (ξ x) (ξ 0) P P :=
    ((hev x).comp hemb_meas).trans ((hev 0).comp hemb_meas).symm
  let L : ℝ → ℝ := fun _ ↦ 2 * Real.pi ^ 2
  have hL_sv : IsSlowlyVaryingAtZero L := isSlowlyVaryingAtZero_const (by positivity)
  have hφ_eq (k : EuclideanSpace ℝ (Fin 2)) :
      perturbationCharFun (ξ 0) P k = Complex.exp (-((2 * Real.pi ^ 2 * ‖k‖ ^ 2 : ℝ) : ℂ)) := by
    have hmap : P.map (ξ 0) = μ₀.map emb := by
      change P.map (emb ∘ (· (0 : Fin 2 → ℤ))) = μ₀.map emb
      rw [← Measure.map_map hemb_meas (measurable_pi_apply _), Measure.infinitePi_map_eval]
    have hint_map :
        (∫ ω, Complex.exp (2 * Real.pi * Complex.I * ⟪k, ξ 0 ω⟫) ∂P) =
        ∫ v : Fin 2 → ℝ, Complex.exp (2 * Real.pi * Complex.I * ⟪k, emb v⟫) ∂μ₀ := by
      have h1 : (∫ ω, Complex.exp (2 * Real.pi * Complex.I * ⟪k, ξ 0 ω⟫) ∂P) =
          ∫ u : EuclideanSpace ℝ (Fin 2), Complex.exp (2 * Real.pi * Complex.I * ⟪k, u⟫)
            ∂(P.map (ξ 0)) := by rw [integral_map (hξ_id 0).aemeasurable_snd (by fun_prop)]
      rw [h1, hmap, integral_map hemb_meas.aemeasurable (by fun_prop)]
    rw [perturbationCharFun_def, hint_map]
    have hprod :
        (fun v : Fin 2 → ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ⟪k, emb v⟫)) =
        fun v ↦ ∏ j : Fin 2, Complex.exp (Complex.I * ((2 * Real.pi * k j : ℝ) : ℂ) *
          (v j : ℂ)) := funext fun v ↦ by
      have hinner : ⟪k, emb v⟫ = ∑ j : Fin 2, k j * v j := by
        rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [emb, WithLp.equiv_symm_apply]; simp [mul_comm]
      rw [hinner, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_; congr 1; push_cast; ring
    rw [hprod]; dsimp only [μ₀]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun j (t : ℝ) ↦ Complex.exp (Complex.I * ((2 * Real.pi * k j : ℝ) : ℂ) * (t : ℂ)))]
    have hfac (j : Fin 2) :
        (∫ t : ℝ, Complex.exp (Complex.I * ((2 * Real.pi * k j : ℝ) : ℂ) * (t : ℂ))
          ∂gaussianReal 0 1) = Complex.exp (-((2 * Real.pi ^ 2 * k j ^ 2 : ℝ) : ℂ)) := by
      have hcf := charFun_gaussianReal (μ := 0) (v := 1) (2 * Real.pi * k j)
      rw [charFun_apply_real] at hcf
      rw [show (fun t : ℝ ↦ Complex.exp (Complex.I * ((2 * Real.pi * k j : ℝ) : ℂ) * (t : ℂ))) =
          fun t : ℝ ↦ Complex.exp (((2 * Real.pi * k j : ℝ) : ℂ) * (t : ℂ) * Complex.I) from
        funext fun t ↦ by ring_nf, hcf]
      congr 1; simp only [Complex.ofReal_zero, mul_zero, NNReal.coe_one]; push_cast; ring
    simp_rw [hfac, ← Complex.exp_sum]
    congr 1; rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; push_cast; ring
  have hφ_asym : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) 2 L := by
    rw [hasCharFunRadialAsymptotic_iff]
    have hderiv : HasDerivAt (fun z : ℂ ↦ 1 - Complex.exp (-z)) 1 0 := by
      have h1 := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_neg (0 : ℂ)).cexp
      rw [neg_zero, Complex.exp_zero, mul_neg_one, sub_neg_eq_add, zero_add] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hof0 : Tendsto (fun u : ℝ ↦ (u : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.tendsto 0
    have hslope : Tendsto (fun u : ℝ ↦ (1 - Complex.exp (-(u : ℂ))) / (u : ℂ)) (𝓝[>] 0) (𝓝 1) :=
      ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv).comp (tendsto_nhdsWithin_iff.mpr
        ⟨hof0.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun _ (hu : 0 < _) ↦
          Complex.ofReal_ne_zero.mpr hu.ne'⟩)).congr fun _ ↦ by simp [div_eq_inv_mul]
    have hu0 : Tendsto (fun k : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi ^ 2 * ‖k‖ ^ (2 : ℝ))
        (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun k : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi ^ 2 * ‖k‖ ^ (2 : ℝ)) :=
        continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num))
      simpa [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)] using hc.tendsto 0
    have hu_lim : Tendsto (fun k : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi ^ 2 * ‖k‖ ^ (2 : ℝ))
        (𝓝[≠] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hu0.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hk ↦
        mul_pos (by positivity) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hk) 2)⟩
    refine (hslope.comp hu_lim).congr fun k ↦ ?_; dsimp only [Function.comp_apply, L]
    rw [hφ_eq k, Real.rpow_two]
  let I_lim : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (2 : ℝ)
  have hI_nn : 0 ≤ I_lim :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  let v₁ : ℝ≥0 := ⟨I_lim, hI_nn⟩
  let v₂ : ℝ≥0 := ⟨2 * I_lim, mul_nonneg zero_le_two hI_nn⟩
  refine ⟨f, Ω, inferInstance, P, inferInstance, ℝ, inferInstance, gaussianReal 0 v₁,
    inferInstance, ξ, 2, L, id, iIndepFun_infinitePi fun _ ↦ hemb_meas, hξ_id, by norm_num,
    hL_sv, Or.inr ⟨2 * Real.pi ^ 2, tendsto_const_nhds⟩, hφ_asym, HasLaw.id, fun hfalse ↦ ?_⟩
  have htrue := thm_tcl_var_unbounded_2 f (iIndepFun_infinitePi fun _ ↦ hemb_meas) hξ_id
    (α := 2) (by norm_num) hL_sv (Or.inr ⟨2 * Real.pi ^ 2, tendsto_const_nhds⟩) hφ_asym
    (P' := gaussianReal 0 v₂) (Z := id) HasLaw.id
  have heq := tendstoInDistribution_unique _ htrue hfalse
  rw [Measure.map_id, Measure.map_id, gaussianReal_ext_iff] at heq
  have hI_pos : 0 < I_lim := integral_norm_sq_fourierPaperReal_mul_rpow_pos (by decide : 1 ≤ 2) f
    ⟨0, by simp [f, SchwartzMap.gaussian_apply]⟩ two_pos
  have heq_r : 2 * I_lim = I_lim := congrArg NNReal.toReal heq.2
  linarith

end Papers.arxiv_2503_02627
