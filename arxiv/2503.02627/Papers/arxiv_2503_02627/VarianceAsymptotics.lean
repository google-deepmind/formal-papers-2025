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

public import Papers.arxiv_2503_02627.Appendix
public import Papers.arxiv_2503_02627.Cumulants

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Moments.Variance

/-!
# Variance Asymptotics of Smooth Linear Statistics Under Regularly Varying Perturbations

This module formalizes Proposition `prop_var` of Gabriel Mastrilli,
*Asymptotic fluctuations of smooth linear statistics of independently perturbed lattices*,
`arXiv:2503.02627v1`, establishing the asymptotic scaling of $\mathrm{Var}[T_r^0]$ when the
perturbation characteristic-function modulus deficit satisfies
$1 - |\varphi(k)|^2 \sim L(\|k\|)\|k\|^\alpha$ as $\|k\| \to 0$ with $\alpha \in (0, 2]$ and $L$
slowly varying at $0^+$.

## Main declarations

- `Papers.arxiv_2503_02627.integral_norm_sq_fourierPaperReal_mul_rpow_pos`: strict positivity of
  $\int_{\mathbb{R}^d} |\mathcal{F}[f](x)|^2 \|x\|^\alpha\,\mathrm{d}x$ for non-null Schwartz
  test functions.
- `Papers.arxiv_2503_02627.prop_var`, `Papers.arxiv_2503_02627.prop_var_isEquivalent`,
  `Papers.arxiv_2503_02627.prop_var_tendsto_div_one`,
  `Papers.arxiv_2503_02627.prop_var_of_hasCharFunRadialAsymptotic`: asymptotic scaling of
  $\mathrm{Var}[T_r^0]$ under regularly varying characteristic-function modulus deficits.

## Source correspondence

- `main.tex`:
  - Proposition 2.2: `prop_var`, `prop_var_isEquivalent`, `prop_var_tendsto_div_one`,
    `prop_var_of_hasCharFunRadialAsymptotic`.
- `Papers/arxiv_2503_02627/Cumulants.lean`: builds on `cor_expec_var_variance` and
  `integrable_norm_sq_fourierPaperReal`.
-/

public section

namespace Papers.arxiv_2503_02627

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap
  Topology

/-! ### 1. Internal Schwartz and Characteristic-Function Helpers -/

private noncomputable def fourierSchwartz {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.fourierTransformCLM ℂ (toComplexSchwartz f)

private theorem norm_fourierPaperReal_eq_fourierSchwartz {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fourierPaperReal f x‖ = ‖fourierSchwartz f x‖ := by
  dsimp only [fourierSchwartz]
  rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe, norm_fourierPaperReal]
  have hcoe : (toComplexSchwartz f : EuclideanSpace ℝ (Fin d) → ℂ) = fun z ↦ (f z : ℂ) :=
    funext fun z ↦ toComplexSchwartz_apply f z
  rw [hcoe]

private theorem continuous_norm_fourierPaperReal_schwartz {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖fourierPaperReal f x‖) :=
  (fourierSchwartz f).continuous.norm.congr fun x ↦
    (norm_fourierPaperReal_eq_fourierSchwartz f x).symm

private theorem continuous_perturbationCharFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEMeasurable X P) : Continuous (perturbationCharFun X P) := by
  have heq : perturbationCharFun X P = fun t ↦ charFun (P.map X) ((2 * Real.pi) • t) :=
    funext (perturbationCharFun_eq_charFun hX)
  rw [heq]; exact continuous_charFun.comp (continuous_const_smul (2 * Real.pi))

private theorem tendsto_norm_nhdsNE_zero (d : ℕ) :
    Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (𝓝[≠] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
    (by simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin d))),
    eventually_mem_nhdsWithin.mono fun _ hy ↦ norm_pos_iff.mpr hy⟩

private theorem one_sub_norm_sq_perturbationCharFun_nonneg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) [IsProbabilityMeasure P]
    (t : EuclideanSpace ℝ (Fin d)) : 0 ≤ 1 - ‖perturbationCharFun X P t‖ ^ 2 := by
  have hle1 : ‖perturbationCharFun X P t‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_perturbationCharFun_le X P t) 2
  linarith

/-! ### 2. Weighted Fourier Integrability and Positivity -/

private theorem integrable_norm_sq_fourierPaperReal_mul_rpow {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {p : ℝ} (hp : -(d : ℝ) < p) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ p) volume := by
  let F_sch := fourierSchwartz f
  have hF_cont := continuous_norm_fourierPaperReal_schwartz f
  have hasm : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ p) volume :=
    ((hF_cont.pow 2).measurable.mul (continuous_norm.measurable.pow_const p)).aestronglyMeasurable
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
  refine IntegrableOn.union ?_ ?_
  · let S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 F_sch
    have hdim1 : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace, Fintype.card_fin]; exact hd
    have hlt_dim : -p < (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) := by
      rw [finrank_euclideanSpace, Fintype.card_fin]; linarith
    refine integrableOn_ball_of_norm_le_rpow (C := S₀ ^ 2) (α := -p) hdim1 hlt_dim
      (Eventually.of_forall fun x ↦ ?_) hasm
    have hle : ‖F_sch x‖ ≤ S₀ := by simpa [S₀] using SchwartzMap.le_seminorm ℝ 0 0 F_sch x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg x) p)),
      neg_neg, norm_fourierPaperReal_eq_fourierSchwartz]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2)
      (Real.rpow_nonneg (norm_nonneg x) p)
  · let K : ℕ := ⌈max p 0⌉₊
    have hpK : p ≤ (K : ℝ) := (le_max_left p 0).trans (Nat.le_ceil _)
    let S_K : ℝ := SchwartzMap.seminorm ℝ K 0 F_sch
    refine (F_sch.integrable.norm.mul_const S_K).integrableOn.mono' hasm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hx1 : 1 ≤ ‖x‖ := by
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx; exact hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg x) p)),
      norm_fourierPaperReal_eq_fourierSchwartz]
    have hleK : ‖x‖ ^ K * ‖F_sch x‖ ≤ S_K := by
      simpa [S_K] using SchwartzMap.le_seminorm ℝ K 0 F_sch x
    calc ‖F_sch x‖ ^ 2 * ‖x‖ ^ p
        ≤ ‖F_sch x‖ ^ 2 * ‖x‖ ^ (K : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hpK) (sq_nonneg _)
      _ = ‖F_sch x‖ * (‖x‖ ^ K * ‖F_sch x‖) := by rw [Real.rpow_natCast]; ring
      _ ≤ ‖F_sch x‖ * S_K := mul_le_mul_of_nonneg_left hleK (norm_nonneg _)

/-- Strict positivity of $\int_{\mathbb{R}^d} |\mathcal{F}[f](x)|^2 \|x\|^\alpha\,\mathrm{d}x$ for
$d \ge 1$, $\alpha > 0$, and non-null Schwartz $f$. -/
theorem integral_norm_sq_fourierPaperReal_mul_rpow_pos {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hf : ∃ x₀, f x₀ ≠ 0) {α : ℝ} (hα : 0 < α) :
    0 < ∫ x : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α := by
  rcases hf with ⟨x₀, hx₀⟩
  have hint_f2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ f x ^ 2) volume := by
    let S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 f
    exact (f.integrable.norm.const_mul S₀).mono' (f.continuous.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm]
        have hx_le : |f x| ≤ S₀ := by
          simpa [S₀, Real.norm_eq_abs] using SchwartzMap.le_seminorm ℝ 0 0 f x
        calc f x * f x ≤ |f x| * |f x| := by rw [← sq, ← sq, sq_abs]
          _ ≤ S₀ * |f x| := mul_le_mul_of_nonneg_right hx_le (abs_nonneg _)
          _ = S₀ * ‖f x‖ := by rw [Real.norm_eq_abs])
  have hf2_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin d), f x ^ 2 := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint_f2]
    exact (f.continuous.pow 2).isOpen_support.measure_pos volume ⟨x₀, pow_ne_zero 2 hx₀⟩
  have hF_exists : ∃ k₀ : EuclideanSpace ℝ (Fin d), 0 < ‖fourierPaperReal f k₀‖ := by
    by_contra! hzero
    have heq0 : ∀ k, ‖fourierPaperReal f k‖ ^ 2 = 0 := fun k ↦ by
      rw [le_antisymm (hzero k) (norm_nonneg _), zero_pow two_ne_zero]
    have hint0 : ∫ k : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f k‖ ^ 2 = 0 := by
      simp_rw [heq0]; exact integral_zero _ _
    rw [integral_norm_sq_fourierPaperReal] at hint0; linarith
  rcases hF_exists with ⟨k₀, hk₀_pos⟩
  have hF_cont := continuous_norm_fourierPaperReal_schwartz f
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hF_cont.continuousAt
    (‖fourierPaperReal f k₀‖ / 2) (half_pos hk₀_pos)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let k₁ : EuclideanSpace ℝ (Fin d) := if k₀ = 0 then (ρ / 2) • e₀ else k₀
  have hk₁_ne : k₁ ≠ 0 := by
    dsimp only [k₁]; split_ifs with h0
    · intro hsmul; have hn := congrArg norm hsmul
      rw [norm_smul, he₀_norm, mul_one, norm_zero, Real.norm_of_nonneg (half_pos hρ_pos).le] at hn
      linarith
    · exact h0
  have hk₁_dist : dist k₁ k₀ < ρ := by
    dsimp only [k₁]; split_ifs with h0
    · rw [h0, dist_zero_right, norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg (half_pos hρ_pos).le]
      exact half_lt_self hρ_pos
    · rw [dist_self]; exact hρ_pos
  have hk₁_F_pos : 0 < ‖fourierPaperReal f k₁‖ := by
    have hd_lt := hρ hk₁_dist; rw [Real.dist_eq] at hd_lt; linarith [(abs_lt.mp hd_lt).1]
  have hg_cont : Continuous
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α) :=
    (hF_cont.pow 2).mul (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le)
  have hg_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α) volume :=
    integrable_norm_sq_fourierPaperReal_mul_rpow hd f (by linarith [Nat.cast_nonneg (α := ℝ) d])
  rw [integral_pos_iff_support_of_nonneg
    (fun x ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg x) α)) hg_int]
  refine hg_cont.isOpen_support.measure_pos volume ⟨k₁, ?_⟩
  exact (mul_pos (pow_pos hk₁_F_pos 2) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hk₁_ne) α)).ne'

/-! ### 3. Variance Asymptotics Under Regularly Varying CharFns -/

private theorem prop_var_measurable {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α : ℝ} (hα : α ∈ Ioc 0 2) {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hL_meas : Measurable L)
    (hφ : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 - ‖perturbationCharFun (ξ 0) P x‖ ^ 2) / (L ‖x‖ * ‖x‖ ^ α)) (𝓝[≠] 0) (𝓝 1)) :
    Tendsto (fun r : ℝ ↦ (r ^ (α - (d : ℝ)) / L r⁻¹) * variance (nonStatLinearStat f ξ r) P)
      atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α)) := by
  let φ := perturbationCharFun (ξ 0) P
  let I_lim : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α
  have hL_inv_tendsto : ∀ {γ : ℝ}, 0 < γ → Tendsto (fun r : ℝ ↦ r ^ (-γ) / L r⁻¹) atTop (𝓝 0) :=
    fun {γ} hγ ↦
      ((isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp
        hL).inv.tendsto_rpow_neg_mul_nhds_zero (hL_meas.comp measurable_inv).inv hγ).congr
        fun r ↦ div_eq_mul_inv (r ^ (-γ)) (L r⁻¹)
  rcases cor_expec_var_variance f hξ_indep hξ_id (by linarith [hα.1] : 0 < α + 1) with
    ⟨C_var, hC_var0, hC_var⟩
  let J : ℝ → ℝ := fun r ↦ ∫ x : EuclideanSpace ℝ (Fin d),
    ‖fourierPaperReal f x‖ ^ 2 * ((r ^ α / L r⁻¹) * (1 - ‖φ (r⁻¹ • x)‖ ^ 2))
  have hrem_zero : Tendsto (fun r : ℝ ↦
      (r ^ (α - (d : ℝ)) / L r⁻¹) * variance (nonStatLinearStat f ξ r) P - J r) atTop (𝓝 0) := by
    have hub : Tendsto (fun r : ℝ ↦ C_var * (r ^ (-(1 : ℝ)) / L r⁻¹)) atTop (𝓝 0) := by
      simpa using (hL_inv_tendsto zero_lt_one).const_mul C_var
    refine squeeze_zero_norm' ?_ hub
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      tendsto_inv_atTop_nhdsGT_zero.eventually hL.eventually_pos] with r hr1 hLr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hJ_eq : J r = (r ^ (α - (d : ℝ)) / L r⁻¹) *
        (r ^ d * ∫ x, ‖fourierPaperReal f x‖ ^ 2 * (1 - ‖φ (r⁻¹ • x)‖ ^ 2)) := by
      dsimp only [J]
      rw [show (∫ x : EuclideanSpace ℝ (Fin d),
          ‖fourierPaperReal f x‖ ^ 2 * ((r ^ α / L r⁻¹) * (1 - ‖φ (r⁻¹ • x)‖ ^ 2))) =
        (r ^ α / L r⁻¹) * ∫ x, ‖fourierPaperReal f x‖ ^ 2 * (1 - ‖φ (r⁻¹ • x)‖ ^ 2) by
        rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring),
        ← mul_assoc]
      congr 1
      rw [← Real.rpow_natCast r d, div_mul_eq_mul_div, ← Real.rpow_add hr_pos, sub_add_cancel]
    rw [hJ_eq, ← mul_sub, Real.norm_eq_abs, abs_mul,
      abs_of_pos (div_pos (Real.rpow_pos_of_pos hr_pos _) hLr)]
    calc (r ^ (α - (d : ℝ)) / L r⁻¹) *
          |variance (nonStatLinearStat f ξ r) P -
            r ^ d * ∫ x, ‖fourierPaperReal f x‖ ^ 2 * (1 - ‖φ (r⁻¹ • x)‖ ^ 2)|
        ≤ (r ^ (α - (d : ℝ)) / L r⁻¹) * (C_var * r ^ (-(α + 1))) :=
          mul_le_mul_of_nonneg_left (hC_var hr_pos)
            (div_nonneg (Real.rpow_nonneg hr_pos.le _) hLr.le)
      _ = C_var * (r ^ (-(d : ℝ) - 1) / L r⁻¹) := by
          have hrpow : r ^ (α - (d : ℝ)) * r ^ (-(α + 1)) = r ^ (-(d : ℝ) - 1) := by
            rw [← Real.rpow_add hr_pos]; congr 1; ring
          rw [mul_comm C_var, ← mul_assoc, div_mul_eq_mul_div, hrpow, mul_comm]
      _ ≤ C_var * (r ^ (-(1 : ℝ)) / L r⁻¹) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hr1
              (by linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd])) hLr.le) hC_var0
  suffices hJ_lim : Tendsto J atTop (𝓝 I_lim) by
    have hsum := hrem_zero.add hJ_lim; rw [zero_add] at hsum
    exact hsum.congr fun r ↦ sub_add_cancel _ _
  obtain ⟨b, hb_pos, C_L, hCL_pos, q, hq_pos, r₀, hr₀_pos, h_slwy⟩ :=
    prop_slwy_max_euclidean d hL hL_meas
  have hF_cont := continuous_norm_fourierPaperReal_schwartz f
  let w_α : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α
  let w_max : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α * max (‖x‖ ^ q) (‖x‖ ^ (-(1 / 2 : ℝ)))
  have hw_α_meas : Measurable w_α :=
    (hF_cont.pow 2).measurable.mul (continuous_norm.measurable.pow_const α)
  have hw_α_int : Integrable w_α volume :=
    integrable_norm_sq_fourierPaperReal_mul_rpow hd f
      (by linarith [hα.1, Nat.cast_nonneg (α := ℝ) d])
  have hw_max_int : Integrable w_max volume := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h1 := integrable_norm_sq_fourierPaperReal_mul_rpow hd f (p := α + q)
      (by linarith [hα.1, hq_pos])
    have h2 := integrable_norm_sq_fourierPaperReal_mul_rpow hd f (p := α - 1 / 2)
      (by linarith [hα.1])
    refine (h1.add h2).mono' ((hw_α_meas.mul ((continuous_norm.measurable.pow_const q).max
      (continuous_norm.measurable.pow_const (-(1 / 2 : ℝ))))).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have hw_nn : 0 ≤ w_max x := mul_nonneg (mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (norm_nonneg x) α)) (le_max_of_le_left (Real.rpow_nonneg (norm_nonneg x) q))
    rw [Real.norm_of_nonneg hw_nn]
    by_cases hx : x = 0
    · subst hx; dsimp only [w_max, Pi.add_apply]; simp only [norm_zero]
      rw [Real.zero_rpow hα.1.ne', mul_zero, zero_mul]
      exact add_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg le_rfl _))
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg le_rfl _))
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmax_le : max (‖x‖ ^ q) (‖x‖ ^ (-(1 / 2 : ℝ))) ≤ ‖x‖ ^ q + ‖x‖ ^ (-(1 / 2 : ℝ)) :=
        max_le (le_add_of_nonneg_right (Real.rpow_pos_of_pos hx_pos _).le)
          (le_add_of_nonneg_left (Real.rpow_pos_of_pos hx_pos _).le)
      calc w_max x ≤ ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α * (‖x‖ ^ q + ‖x‖ ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hmax_le (by positivity)
        _ = ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (α + q) +
              ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (α - 1 / 2) := by
            rw [mul_add, mul_assoc, mul_assoc, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos,
              sub_eq_add_neg]
  have hw_3_int := integrable_norm_sq_fourierPaperReal_mul_rpow hd f
    (p := 3) (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hw_α1_int := integrable_norm_sq_fourierPaperReal_mul_rpow hd f
    (p := α + 1) (by linarith [hα.1, Nat.cast_nonneg (α := ℝ) d])
  have hw_0_int := integrable_norm_sq_fourierPaperReal f
  let C' : ℝ := ∫ x, w_max x
  rw [Metric.tendsto_atTop]; intro ε_goal hε_goal
  let ε : ℝ := ε_goal / (4 * (C_L * C' + 1))
  have hε_pos : 0 < ε := div_pos hε_goal (by positivity)
  have hε_prod : ε * C_L * C' < ε_goal / 4 := by
    have hC'_nn : 0 ≤ C' := integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (norm_nonneg x) α)) (le_max_of_le_left (Real.rpow_nonneg (norm_nonneg x) q))
    have heq : ε * (C_L * C' + 1) = ε_goal / 4 := by
      dsimp only [ε]; field_simp [(by positivity : C_L * C' + 1 ≠ 0)]
    nlinarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (((tendsto_norm_nhdsNE_zero d).eventually hL.eventually_pos).and
      (hφ.eventually (Metric.ball_mem_nhds 1 hε_pos))))
  let δ : ℝ := min (δ₀ / 2) b
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) hb_pos
  have hδ_le_b : δ ≤ b := min_le_right _ _
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  let B_fun : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r x ↦
    if x ≠ 0 ∧ ‖x‖ ≤ δ * r then w_α x * |L (‖x‖ / r) / L r⁻¹ - 1| else 0
  have hB_asm : ∀ r : ℝ, AEStronglyMeasurable (B_fun r) volume := fun r ↦ by
    have hm_set : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | x ≠ 0 ∧ ‖x‖ ≤ δ * r} :=
      (measurableSet_singleton _).compl.inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hm_body : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        w_α x * |L (‖x‖ / r) / L r⁻¹ - 1|) :=
      hw_α_meas.mul (continuous_abs.measurable.comp
        (((hL_meas.comp (continuous_norm.measurable.div_const r)).div_const (L r⁻¹)).sub
          measurable_const))
    have heq_ind : B_fun r = {x : EuclideanSpace ℝ (Fin d) | x ≠ 0 ∧ ‖x‖ ≤ δ * r}.indicator
        (fun x ↦ w_α x * |L (‖x‖ / r) / L r⁻¹ - 1|) := by
      ext x; by_cases hx : x ≠ 0 ∧ ‖x‖ ≤ δ * r <;> simp [B_fun, Set.indicator, hx]
    rw [heq_ind]; exact (hm_body.indicator hm_set).aestronglyMeasurable
  have hB_bound : ∀ {r : ℝ}, r₀ ≤ r → ∀ x : EuclideanSpace ℝ (Fin d),
      ‖B_fun r x‖ ≤ C_L * w_max x + w_α x := by
    intro r hr x; dsimp only [B_fun]; split_ifs with hx
    · have hr_pos : 0 < r := hr₀_pos.trans_le hr
      have hLr_pos := (h_slwy r hr).1
      have hLx_le := (h_slwy r hr).2 x hx.1
        (hx.2.trans (mul_le_mul_of_nonneg_right hδ_le_b hr_pos.le))
      simp only [one_div] at hLr_pos hLx_le
      have hdiv_le : L (‖x‖ / r) / L r⁻¹ ≤ C_L * max (‖x‖ ^ q) (‖x‖ ^ (-(1 / 2 : ℝ))) :=
        (div_le_iff₀ hLr_pos).mpr (by simpa [neg_div] using hLx_le)
      have hw_α_nn : 0 ≤ w_α x := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg x) α)
      rw [Real.norm_of_nonneg (mul_nonneg hw_α_nn (abs_nonneg _))]
      have hy_ne : r⁻¹ • x ≠ 0 := smul_ne_zero (inv_pos.mpr hr_pos).ne' hx.1
      have hy_norm : ‖r⁻¹ • x‖ = ‖x‖ / r := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr_pos).le, div_eq_inv_mul]
      have hLx_pos : 0 < L (‖x‖ / r) := by
        have h := (hδ₀ (by
          rw [dist_zero_right, hy_norm]
          exact ((div_le_iff₀ hr_pos).mpr hx.2).trans_lt hδ_lt_δ₀) hy_ne).1
        rwa [hy_norm] at h
      have habs_self : |L (‖x‖ / r) / L r⁻¹ - 1| ≤ L (‖x‖ / r) / L r⁻¹ + 1 := by
        have h := abs_sub (L (‖x‖ / r) / L r⁻¹) (1 : ℝ)
        rwa [abs_of_pos (div_pos hLx_pos hLr_pos), abs_one] at h
      calc w_α x * |L (‖x‖ / r) / L r⁻¹ - 1|
          ≤ w_α x * (C_L * max (‖x‖ ^ q) (‖x‖ ^ (-(1 / 2 : ℝ))) + 1) :=
            mul_le_mul_of_nonneg_left (habs_self.trans (by linarith)) hw_α_nn
        _ = C_L * w_max x + w_α x := by dsimp only [w_α, w_max]; ring
    · rw [norm_zero]; positivity
  have hB_tendsto : Tendsto (fun r : ℝ ↦ ∫ x, B_fun r x) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _x : EuclideanSpace ℝ (Fin d), (0 : ℝ) from (integral_zero _ _).symm]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ C_L * w_max x + w_α x)
      (Eventually.of_forall hB_asm)
      ((eventually_ge_atTop r₀).mono fun r hr ↦ Eventually.of_forall (hB_bound hr))
      ((hw_max_int.const_mul C_L).add hw_α_int) (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x = 0
    · subst hx; rw [show (fun r : ℝ ↦ B_fun r 0) = fun _ ↦ 0 from by ext r; simp [B_fun]]
      exact tendsto_const_nhds
    · have hratio : Tendsto (fun r : ℝ ↦ L (‖x‖ / r) / L r⁻¹) atTop (𝓝 1) :=
        ((hL.tendsto_div (norm_pos_iff.mpr hx)).comp tendsto_inv_atTop_nhdsGT_zero).congr
          fun r ↦ by simp [div_eq_mul_inv]
      have hlim0 : Tendsto (fun r : ℝ ↦ w_α x * |L (‖x‖ / r) / L r⁻¹ - 1|) atTop (𝓝 0) := by
        simpa [sub_self, abs_zero, mul_zero] using
          ((hratio.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs).const_mul (w_α x)
      refine hlim0.congr' ?_
      filter_upwards [eventually_ge_atTop (‖x‖ / δ)] with r hr_ge
      have hxr : ‖x‖ ≤ δ * r := by
        have h1 := mul_le_mul_of_nonneg_left hr_ge hδ_pos.le
        rwa [mul_div_cancel₀ _ hδ_pos.ne'] at h1
      simp [B_fun, hx, hxr]
  have hD1_tendsto : Tendsto (fun r : ℝ ↦ ((r ^ (α - 3) / L r⁻¹) * δ ^ (-(3 : ℝ))) *
      ∫ x : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (3 : ℝ)) atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun r : ℝ ↦ r ^ (α - 3) / L r⁻¹) atTop (𝓝 0) := by
      rw [show (fun r : ℝ ↦ r ^ (α - 3) / L r⁻¹) = fun r ↦ r ^ (-(3 - α)) / L r⁻¹ by
        ext r; rw [show α - 3 = -(3 - α) by ring]]
      exact hL_inv_tendsto (by linarith [hα.2])
    simpa using (hpow_lim.mul_const (δ ^ (-(3 : ℝ)))).mul_const _
  have hD2_tendsto : Tendsto (fun r : ℝ ↦ (δ * r)⁻¹ *
      ∫ x : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (α + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.const_mul δ⁻¹).congr
      fun r ↦ (mul_inv δ r).symm).mul_const _
  obtain ⟨R_B, hR_B⟩ := Metric.tendsto_atTop.mp hB_tendsto (ε_goal / 4) (by positivity)
  obtain ⟨R_D1, hR_D1⟩ := Metric.tendsto_atTop.mp hD1_tendsto (ε_goal / 8) (by positivity)
  obtain ⟨R_D2, hR_D2⟩ := Metric.tendsto_atTop.mp hD2_tendsto (ε_goal / 8) (by positivity)
  refine ⟨max (max r₀ 1) (max R_B (max R_D1 R_D2)), fun r hr ↦ ?_⟩
  have hr_r₀ : r₀ ≤ r := ((le_max_left r₀ 1).trans (le_max_left _ _)).trans hr
  have hr1 : 1 ≤ r := ((le_max_right r₀ 1).trans (le_max_left _ _)).trans hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hr_RB : R_B ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hr_RD1 : R_D1 ≤ r :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hr
  have hr_RD2 : R_D2 ≤ r :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hr
  have hLr_pos : 0 < L r⁻¹ := by simpa [one_div] using (h_slwy r hr_r₀).1
  have hφ_cont := continuous_perturbationCharFun P (hξ_id 0).aemeasurable_snd
  have hint_Jr : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierPaperReal f x‖ ^ 2 * ((r ^ α / L r⁻¹) * (1 - ‖φ (r⁻¹ • x)‖ ^ 2))) volume := by
    refine (hw_0_int.mul_const (r ^ α / L r⁻¹)).mono'
      (hw_0_int.1.mul ((continuous_const.mul (continuous_const.sub
        ((hφ_cont.comp (continuous_const_smul r⁻¹)).norm.pow 2)))).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have hnn := one_sub_norm_sq_perturbationCharFun_nonneg (ξ 0) P (r⁻¹ • x)
    have hle1 : 1 - ‖φ (r⁻¹ • x)‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖φ (r⁻¹ • x)‖]
    have hfac : 0 ≤ r ^ α / L r⁻¹ := div_nonneg (Real.rpow_pos_of_pos hr_pos α).le hLr_pos.le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hfac hnn))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hfac hle1) (sq_nonneg _)
  let maj_D1 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ((r ^ (α - 3) / L r⁻¹) * δ ^ (-(3 : ℝ))) * (‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (3 : ℝ))
  let maj_D2 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (δ * r)⁻¹ * (‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (α + 1))
  let maj : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ε * C_L * w_max x + B_fun r x + maj_D1 x + maj_D2 x
  have hB_int : Integrable (B_fun r) volume :=
    ((hw_max_int.const_mul C_L).add hw_α_int).mono'
      (hB_asm r) (Eventually.of_forall (hB_bound hr_r₀))
  have hmaj_int : Integrable maj volume :=
    (((hw_max_int.const_mul (ε * C_L)).add hB_int).add
      (hw_3_int.const_mul _)).add (hw_α1_int.const_mul _)
  have hpt_bound : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖‖fourierPaperReal f x‖ ^ 2 * ((r ^ α / L r⁻¹) * (1 - ‖φ (r⁻¹ • x)‖ ^ 2)) - w_α x‖ ≤
        maj x := by
    intro x; rw [Real.norm_eq_abs]
    have hB_nn : 0 ≤ B_fun r x := by
      dsimp only [B_fun]; split_ifs
      · exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg x) α))
          (abs_nonneg _)
      · exact le_rfl
    have hD1_nn : 0 ≤ maj_D1 x := by dsimp only [maj_D1]; positivity
    have hD2_nn : 0 ≤ maj_D2 x := by dsimp only [maj_D2]; positivity
    have hw_max_nn : 0 ≤ w_max x := mul_nonneg (mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (norm_nonneg x) α)) (le_max_of_le_left (Real.rpow_nonneg (norm_nonneg x) q))
    by_cases hx_ball : ‖x‖ ≤ δ * r
    · by_cases hx0 : x = 0
      · subst hx0
        simp only [smul_zero, φ, perturbationCharFun_zero, norm_one, one_pow, sub_self, mul_zero,
          w_α, norm_zero, Real.zero_rpow hα.1.ne', abs_zero]
        dsimp only [maj]; linarith [mul_nonneg (mul_nonneg hε_pos.le hCL_pos.le) hw_max_nn]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let y : EuclideanSpace ℝ (Fin d) := r⁻¹ • x
        have hy_ne : y ≠ 0 := smul_ne_zero (inv_pos.mpr hr_pos).ne' hx0
        have hy_norm : ‖y‖ = ‖x‖ / r := by
          dsimp only [y]
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr_pos).le, div_eq_inv_mul]
        obtain ⟨hLy_pos, hφ_near⟩ := hδ₀ (by
          rw [dist_zero_right, hy_norm]
          exact ((div_le_iff₀ hr_pos).mpr hx_ball).trans_lt hδ_lt_δ₀) hy_ne
        rw [Real.dist_eq] at hφ_near
        have hdenom_pos : 0 < L ‖y‖ * ‖y‖ ^ α :=
          mul_pos hLy_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy_ne) α)
        rw [div_sub_one hdenom_pos.ne', abs_div, abs_of_pos hdenom_pos,
          div_lt_iff₀ hdenom_pos] at hφ_near
        have hscale_y : (r ^ α / L r⁻¹) * (L ‖y‖ * ‖y‖ ^ α) = ‖x‖ ^ α * (L (‖x‖ / r) / L r⁻¹) := by
          rw [hy_norm, Real.div_rpow hx_pos.le hr_pos.le]
          field_simp [(Real.rpow_pos_of_pos hr_pos α).ne', hLr_pos.ne']
        have hLx_le := (h_slwy r hr_r₀).2 x hx0
          (hx_ball.trans (mul_le_mul_of_nonneg_right hδ_le_b hr_pos.le))
        simp only [one_div] at hLx_le
        have hratio_le : L (‖x‖ / r) / L r⁻¹ ≤ C_L * max (‖x‖ ^ q) (‖x‖ ^ (-(1 / 2 : ℝ))) :=
          (div_le_iff₀ hLr_pos).mpr (by simpa [neg_div] using hLx_le)
        have htri_pt : |(r ^ α / L r⁻¹) * (1 - ‖φ y‖ ^ 2) - ‖x‖ ^ α| ≤
            ε * C_L * (‖x‖ ^ α * max (‖x‖ ^ q) (‖x‖ ^ (-(1 / 2 : ℝ)))) +
              ‖x‖ ^ α * |L (‖x‖ / r) / L r⁻¹ - 1| := by
          rw [show (r ^ α / L r⁻¹) * (1 - ‖φ y‖ ^ 2) - ‖x‖ ^ α =
              (r ^ α / L r⁻¹) * ((1 - ‖φ y‖ ^ 2) - L ‖y‖ * ‖y‖ ^ α) +
                ‖x‖ ^ α * (L (‖x‖ / r) / L r⁻¹ - 1) by linarith [hscale_y]]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos (div_pos (Real.rpow_pos_of_pos hr_pos α) hLr_pos)]
            calc (r ^ α / L r⁻¹) * |1 - ‖φ y‖ ^ 2 - L ‖y‖ * ‖y‖ ^ α|
                ≤ (r ^ α / L r⁻¹) * (ε * (L ‖y‖ * ‖y‖ ^ α)) := by gcongr
              _ = ε * (‖x‖ ^ α * (L (‖x‖ / r) / L r⁻¹)) := by
                  rw [← mul_assoc, mul_comm _ ε, mul_assoc, hscale_y]
              _ ≤ ε * C_L * (‖x‖ ^ α * max (‖x‖ ^ q) (‖x‖ ^ (-(1 / 2 : ℝ)))) := by
                  have h1 := mul_le_mul_of_nonneg_left hratio_le (Real.rpow_pos_of_pos hx_pos α).le
                  have h2 := mul_le_mul_of_nonneg_left h1 hε_pos.le; linarith
          · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos α)]
        have hB_eq : B_fun r x = w_α x * |L (‖x‖ / r) / L r⁻¹ - 1| := by simp [B_fun, hx0, hx_ball]
        rw [show ‖fourierPaperReal f x‖ ^ 2 * ((r ^ α / L r⁻¹) * (1 - ‖φ y‖ ^ 2)) - w_α x =
            ‖fourierPaperReal f x‖ ^ 2 * ((r ^ α / L r⁻¹) * (1 - ‖φ y‖ ^ 2) - ‖x‖ ^ α) by
            dsimp only [w_α]; ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
        calc ‖fourierPaperReal f x‖ ^ 2 * |(r ^ α / L r⁻¹) * (1 - ‖φ y‖ ^ 2) - ‖x‖ ^ α|
            ≤ ‖fourierPaperReal f x‖ ^ 2 *
                (ε * C_L * (‖x‖ ^ α * max (‖x‖ ^ q) (‖x‖ ^ (-(1 / 2 : ℝ)))) +
                  ‖x‖ ^ α * |L (‖x‖ / r) / L r⁻¹ - 1|) :=
              mul_le_mul_of_nonneg_left htri_pt (sq_nonneg _)
          _ = ε * C_L * w_max x + B_fun r x := by rw [hB_eq]; dsimp only [w_max, w_α]; ring
          _ ≤ maj x := by dsimp only [maj]; linarith
    · have hx_gt : δ * r < ‖x‖ := lt_of_not_ge hx_ball
      have hδr_pos : 0 < δ * r := mul_pos hδ_pos hr_pos
      have hx_pos : 0 < ‖x‖ := hδr_pos.trans hx_gt
      have hfac_nn : 0 ≤ r ^ α / L r⁻¹ := div_nonneg (Real.rpow_pos_of_pos hr_pos α).le hLr_pos.le
      have hcrud : |‖fourierPaperReal f x‖ ^ 2 *
            ((r ^ α / L r⁻¹) * (1 - ‖φ (r⁻¹ • x)‖ ^ 2)) - w_α x| ≤
          ‖fourierPaperReal f x‖ ^ 2 * (r ^ α / L r⁻¹) + w_α x := by
        have hnn := one_sub_norm_sq_perturbationCharFun_nonneg (ξ 0) P (r⁻¹ • x)
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hfac_nn hnn))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right hfac_nn (by linarith [sq_nonneg ‖φ (r⁻¹ • x)‖])) (sq_nonneg _)
        · rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos hx_pos α).le)]
      have h1_le_D1 : ‖fourierPaperReal f x‖ ^ 2 * (r ^ α / L r⁻¹) ≤ maj_D1 x := by
        have hcube : 1 ≤ (δ * r) ^ (-(3 : ℝ)) * ‖x‖ ^ (3 : ℝ) := by
          rw [Real.rpow_neg hδr_pos.le]
          exact (one_le_inv_mul₀ (Real.rpow_pos_of_pos hδr_pos 3)).mpr
            (Real.rpow_le_rpow hδr_pos.le hx_gt.le (by norm_num))
        have hr_id : (r ^ α / L r⁻¹) * (δ * r) ^ (-(3 : ℝ)) =
            (r ^ (α - 3) / L r⁻¹) * δ ^ (-(3 : ℝ)) := by
          rw [Real.mul_rpow hδ_pos.le hr_pos.le]
          have hr_sub : r ^ α * r ^ (-(3 : ℝ)) = r ^ (α - 3) := by
            rw [← Real.rpow_add hr_pos, sub_eq_add_neg]
          calc (r ^ α / L r⁻¹) * (δ ^ (-(3 : ℝ)) * r ^ (-(3 : ℝ)))
              = ((r ^ α * r ^ (-(3 : ℝ))) / L r⁻¹) * δ ^ (-(3 : ℝ)) := by ring
            _ = (r ^ (α - 3) / L r⁻¹) * δ ^ (-(3 : ℝ)) := by rw [hr_sub]
        calc ‖fourierPaperReal f x‖ ^ 2 * (r ^ α / L r⁻¹)
            ≤ ‖fourierPaperReal f x‖ ^ 2 * (r ^ α / L r⁻¹) *
                ((δ * r) ^ (-(3 : ℝ)) * ‖x‖ ^ (3 : ℝ)) :=
              le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hfac_nn) hcube
          _ = ((r ^ α / L r⁻¹) * (δ * r) ^ (-(3 : ℝ))) *
                (‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (3 : ℝ)) := by ring
          _ = maj_D1 x := by dsimp only [maj_D1]; rw [hr_id]
      have h2_le_D2 : w_α x ≤ maj_D2 x := by
        calc w_α x ≤ w_α x * ((δ * r)⁻¹ * ‖x‖) :=
              le_mul_of_one_le_right (by positivity) ((one_le_inv_mul₀ hδr_pos).mpr hx_gt.le)
          _ = (δ * r)⁻¹ * (‖fourierPaperReal f x‖ ^ 2 * (‖x‖ ^ α * ‖x‖ ^ (1 : ℝ))) := by
              dsimp only [w_α]; rw [Real.rpow_one]; ring
          _ = maj_D2 x := by dsimp only [maj_D2]; rw [← Real.rpow_add hx_pos]
      calc |‖fourierPaperReal f x‖ ^ 2 * ((r ^ α / L r⁻¹) * (1 - ‖φ (r⁻¹ • x)‖ ^ 2)) - w_α x|
          ≤ maj_D1 x + maj_D2 x := hcrud.trans (add_le_add h1_le_D1 h2_le_D2)
        _ ≤ maj x := by
            dsimp only [maj]; linarith [mul_nonneg (mul_nonneg hε_pos.le hCL_pos.le) hw_max_nn]
  have hint_diff : |J r - I_lim| ≤ ∫ x, maj x := by
    dsimp only [J, I_lim]; rw [← integral_sub hint_Jr hw_α_int, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (hint_Jr.sub hw_α_int).norm hmaj_int hpt_bound)
  have hmaj_split : ∫ x, maj x = ε * C_L * C' + (∫ x, B_fun r x) +
      (((r ^ (α - 3) / L r⁻¹) * δ ^ (-(3 : ℝ))) *
        ∫ x, ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (3 : ℝ)) +
      ((δ * r)⁻¹ * ∫ x, ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (α + 1)) := by
    have h0B : Integrable (fun x ↦ ε * C_L * w_max x + B_fun r x) volume :=
      (hw_max_int.const_mul (ε * C_L)).add hB_int
    have hD1_int : Integrable maj_D1 volume := hw_3_int.const_mul _
    have hD2_int : Integrable maj_D2 volume := hw_α1_int.const_mul _
    have h0B3 : Integrable (fun x ↦ ε * C_L * w_max x + B_fun r x + maj_D1 x) volume :=
      h0B.add hD1_int
    dsimp only [maj]
    rw [integral_add h0B3 hD2_int, integral_add h0B hD1_int,
      integral_add (hw_max_int.const_mul (ε * C_L)) hB_int]
    dsimp only [maj_D1, maj_D2, C']
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have hB_lt : ∫ x, B_fun r x < ε_goal / 4 := by
    have hd_B := hR_B r hr_RB; rw [Real.dist_eq, sub_zero] at hd_B
    exact (le_abs_self _).trans_lt hd_B
  have hD1_lt : ((r ^ (α - 3) / L r⁻¹) * δ ^ (-(3 : ℝ))) *
      (∫ x, ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (3 : ℝ)) < ε_goal / 8 := by
    have hd_D1 := hR_D1 r hr_RD1; rw [Real.dist_eq, sub_zero] at hd_D1
    exact (le_abs_self _).trans_lt hd_D1
  have hD2_lt : (δ * r)⁻¹ * (∫ x, ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ (α + 1)) < ε_goal / 8 := by
    have hd_D2 := hR_D2 r hr_RD2; rw [Real.dist_eq, sub_zero] at hd_D2
    exact (le_abs_self _).trans_lt hd_D2
  rw [Real.dist_eq]; linarith

/-- Asymptotic scaling of $\mathrm{Var}[T_r^0]$ when $1 - |\varphi(x)|^2 \sim L(\|x\|)\|x\|^\alpha$
as $\|x\| \to 0$. -/
theorem prop_var {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α : ℝ} (hα : α ∈ Ioc 0 2) {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 - ‖perturbationCharFun (ξ 0) P x‖ ^ 2) / (L ‖x‖ * ‖x‖ ^ α)) (𝓝[≠] 0) (𝓝 1)) :
    Tendsto (fun r : ℝ ↦ (r ^ (α - (d : ℝ)) / L r⁻¹) * variance (nonStatLinearStat f ξ r) P)
      atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α)) := by
  let φ := perturbationCharFun (ξ 0) P
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by intro h; simp [h] at he₀_norm
  have hφ_cont := continuous_perturbationCharFun P (hξ_id 0).aemeasurable_snd
  let L₁ : ℝ → ℝ := fun u ↦ if 0 < u then (1 - ‖φ (u • e₀)‖ ^ 2) / u ^ α else 1
  have hL₁_meas : Measurable L₁ := by
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (continuous_const.sub (((hφ_cont.comp (continuous_id.smul continuous_const)).norm).pow 2)
      ).measurable.div (measurable_id.pow_const α)
  have hray : Tendsto (fun u : ℝ ↦ u • e₀) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds (by
      have h0 : Tendsto (fun u : ℝ ↦ u • e₀) (𝓝 0) (𝓝 ((0 : ℝ) • e₀)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rwa [zero_smul] at h0),
      eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ smul_ne_zero hu.ne' he₀_ne⟩
  have hratio_zero : Tendsto (fun u : ℝ ↦ L₁ u / L u) (𝓝[>] 0) (𝓝 1) := by
    refine (hφ.comp hray).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with u (hu : 0 < u)
    dsimp only [Function.comp_apply, L₁, φ]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg hu.le, div_div, mul_comm (u ^ α) (L u)]
  have hL₁_sv : IsSlowlyVaryingAtZero L₁ := by
    rw [isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv]
    have hL_inv := isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hL
    exact hL_inv.of_isEquivalent ((isEquivalent_iff_tendsto_one hL_inv.eventually_ne_zero).mpr
      (hratio_zero.comp tendsto_inv_atTop_nhdsGT_zero))
  have hφ₁ : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 - ‖perturbationCharFun (ξ 0) P x‖ ^ 2) / (L₁ ‖x‖ * ‖x‖ ^ α)) (𝓝[≠] 0) (𝓝 1) := by
    have hinv_ratio : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ L ‖x‖ / L₁ ‖x‖)
        (𝓝[≠] 0) (𝓝 1) := by
      have h := (hratio_zero.comp (tendsto_norm_nhdsNE_zero d)).inv₀ one_ne_zero
      rw [inv_one] at h; exact h.congr fun x ↦ inv_div (L₁ ‖x‖) (L ‖x‖)
    have hprod := hφ.mul hinv_ratio; rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [(tendsto_norm_nhdsNE_zero d).eventually hL.eventually_pos,
      (tendsto_norm_nhdsNE_zero d).eventually hL₁_sv.eventually_pos,
      eventually_mem_nhdsWithin] with x hLx hL₁x hx
    have hxa_ne : ‖x‖ ^ α ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) α).ne'
    field_simp [hLx.ne', hL₁x.ne', hxa_ne]
  have hlim₁ := prop_var_measurable hd f hξ_indep hξ_id hα hL₁_sv hL₁_meas hφ₁
  have hfinal := (hratio_zero.comp tendsto_inv_atTop_nhdsGT_zero).mul hlim₁
  rw [one_mul] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually hL.eventually_pos,
    tendsto_inv_atTop_nhdsGT_zero.eventually hL₁_sv.eventually_pos] with r hLr hL₁r
  dsimp only [Function.comp_apply]
  field_simp [hLr.ne', hL₁r.ne']

/-- Asymptotic equivalence formulation of `prop_var`:
$\mathrm{Var}[T_r^0] \sim L(1/r) r^{d - \alpha} \int_{\mathbb{R}^d} |\mathcal{F}[f](x)|^2
\|x\|^\alpha\,\mathrm{d}x$ as $r \to \infty$. -/
theorem prop_var_isEquivalent {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α : ℝ} (hα : α ∈ Ioc 0 2) {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 - ‖perturbationCharFun (ξ 0) P x‖ ^ 2) / (L ‖x‖ * ‖x‖ ^ α)) (𝓝[≠] 0) (𝓝 1)) :
    (fun r : ℝ ↦ variance (nonStatLinearStat f ξ r) P) ~[atTop]
      (fun r : ℝ ↦ L r⁻¹ * r ^ ((d : ℝ) - α) *
        ∫ x : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α) := by
  by_cases hf : ∃ x₀, f x₀ ≠ 0
  · let I_lim : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α
    have hI_pos : 0 < I_lim := integral_norm_sq_fourierPaperReal_mul_rpow_pos hd f hf hα.1
    have hlim := (prop_var hd f hξ_indep hξ_id hα hL hφ).div_const I_lim
    rw [div_self hI_pos.ne'] at hlim
    refine (isEquivalent_iff_tendsto_one ?_).mpr (hlim.congr' ?_)
    · filter_upwards [eventually_gt_atTop (0 : ℝ),
        tendsto_inv_atTop_nhdsGT_zero.eventually hL.eventually_pos] with r hr hLr
      exact (mul_pos (mul_pos hLr (Real.rpow_pos_of_pos hr _)) hI_pos).ne'
    · filter_upwards [eventually_gt_atTop (0 : ℝ),
        tendsto_inv_atTop_nhdsGT_zero.eventually hL.eventually_pos] with r hr hLr
      dsimp only [I_lim, Pi.div_apply]
      have hpow_ne : r ^ ((d : ℝ) - α) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      rw [show r ^ (α - (d : ℝ)) = (r ^ ((d : ℝ) - α))⁻¹ by rw [← Real.rpow_neg hr.le, neg_sub]]
      field_simp [hLr.ne', hpow_ne, hI_pos.ne']
  · push Not at hf
    have hf0 : f = 0 := by ext x; exact hf x
    subst hf0
    have hstat0 : ∀ r : ℝ, nonStatLinearStat (0 : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) ξ r = 0 :=
      fun r ↦ by ext ω; simp [nonStatLinearStat_def]
    have hfp0 : ∀ x : EuclideanSpace ℝ (Fin d),
        fourierPaperReal (⇑(0 : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))) x = 0 := fun x ↦ by
      rw [fourierPaperReal_def, fourierPaper_def]; simp
    have hI0 : (∫ x : EuclideanSpace ℝ (Fin d),
        ‖fourierPaperReal (⇑(0 : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))) x‖ ^ 2 * ‖x‖ ^ α) = 0 := by
      simp_rw [hfp0, norm_zero, zero_pow two_ne_zero, zero_mul]; exact integral_zero _ _
    simp_rw [hstat0, hI0]; simp only [variance_zero, mul_zero]; exact IsEquivalent.refl

/-- Ratio convergence $\mathrm{Var}[T_r^0] / (L(1/r) r^{d - \alpha} \int |\mathcal{F}[f](x)|^2
\|x\|^\alpha\,\mathrm{d}x) \to 1$ when $f$ is non-null. -/
theorem prop_var_tendsto_div_one {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hf : ∃ x₀, f x₀ ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α : ℝ} (hα : α ∈ Ioc 0 2) {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 - ‖perturbationCharFun (ξ 0) P x‖ ^ 2) / (L ‖x‖ * ‖x‖ ^ α)) (𝓝[≠] 0) (𝓝 1)) :
    Tendsto (fun r : ℝ ↦ variance (nonStatLinearStat f ξ r) P /
      (L r⁻¹ * r ^ ((d : ℝ) - α) *
        ∫ x : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α))
      atTop (𝓝 1) := by
  have hI_pos := integral_norm_sq_fourierPaperReal_mul_rpow_pos hd f hf hα.1
  refine (isEquivalent_iff_tendsto_one ?_).mp
    (prop_var_isEquivalent hd f hξ_indep hξ_id hα hL hφ)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_inv_atTop_nhdsGT_zero.eventually hL.eventually_pos] with r hr hLr
  exact (mul_pos (mul_pos hLr (Real.rpow_pos_of_pos hr _)) hI_pos).ne'

/-- Specialization of `prop_var` to `HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α L`
via $1 - \|\varphi(x)\|^2 \sim 2 L(\|x\|)\|x\|^\alpha$. -/
theorem prop_var_of_hasCharFunRadialAsymptotic {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α : ℝ} (hα : α ∈ Ioc 0 2) {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α L) :
    Tendsto (fun r : ℝ ↦
        (r ^ (α - (d : ℝ)) / (2 * L r⁻¹)) * variance (nonStatLinearStat f ξ r) P)
      atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ α)) := by
  have hφ_cont := continuous_perturbationCharFun P (hξ_id 0).aemeasurable_snd
  have hφ_lim1 : Tendsto (perturbationCharFun (ξ 0) P) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa [perturbationCharFun_zero] using hφ_cont.tendsto 0)
  have hsq := hφ.norm_sq hL hφ_lim1
  rw [hasCharFunRadialAsymptotic_iff] at hsq
  have hre : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 - ‖perturbationCharFun (ξ 0) P x‖ ^ 2) / ((2 * L ‖x‖) * ‖x‖ ^ α)) (𝓝[≠] 0) (𝓝 1) := by
    have h1 := (Complex.continuous_re.tendsto 1).comp hsq
    rw [Complex.one_re] at h1
    refine h1.congr fun x ↦ ?_
    dsimp only [Function.comp_apply]
    have hnum : (1 : ℂ) - ((‖perturbationCharFun (ξ 0) P x‖ ^ 2 : ℝ) : ℂ) =
        (((1 - ‖perturbationCharFun (ξ 0) P x‖ ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
    rw [hnum, ← Complex.ofReal_div, Complex.ofReal_re]
  exact prop_var hd f hξ_indep hξ_id hα (isSlowlyVaryingAtZero_const_mul hL two_pos) hre

end Papers.arxiv_2503_02627
