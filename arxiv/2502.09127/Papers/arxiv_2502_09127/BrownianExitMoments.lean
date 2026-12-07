module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvam Pal, Leonardo Dagdug, Dibakar Ghosh,
   Denis Boyer, Arnab Pal, "Universal criterion for selective outcomes under stochastic
   resetting", arXiv:2502.09127 (v2), https://arxiv.org/abs/2502.09127, DOI:
   https://doi.org/10.1103/p3yc-kmt1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2502_09127.BrownianExitBasics
public import Papers.arxiv_2502_09127.BrownianExitLaw
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.BrownianMotion.StrongMarkov
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2502_09127.DiffusionObservables
public import Papers.arxiv_2502_09127.FokkerPlanckExit
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.BrownianMotion.RunningMaximum
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.StoppingApproximation


/-!
# Moments of Two-Sided Brownian Exit Times

Exact unconditional and conditional first and second moments and third-moment integrability
(`Eqs. (C5)`--`(C6)`) for one-dimensional Brownian diffusion in an absorbing interval `[0, l]`
(`arXiv:2502.09127v2`, Appendix C).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2502_09127

open scoped Papers.arxiv_2502_09127

/-! ## 3. Exit-Time Moments, Coefficients of Variation, and Wiener Witness -/

section MomentsAndWitness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private def truncExp (k : ℕ) (s x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (k : ℝ) * (x - t) ^ (k - 1) * Real.exp (-s * t)

private lemma truncExp_nonneg (k : ℕ) {s x : ℝ} (hx : 0 ≤ x) : 0 ≤ truncExp k s x := by
  rw [truncExp]
  exact intervalIntegral.integral_nonneg hx fun _ ht ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (sub_nonneg.mpr ht.2) _))
      (Real.exp_pos _).le

private lemma truncExp_anti (k : ℕ) {s₁ s₂ x : ℝ} (hs₁₂ : s₁ ≤ s₂) (hx : 0 ≤ x) :
    truncExp k s₂ x ≤ truncExp k s₁ x := by
  rw [truncExp]; rw [truncExp]
  refine intervalIntegral.integral_mono_on hx
    (Continuous.intervalIntegrable
      (by fun_prop : Continuous fun t : ℝ ↦ (k : ℝ) * (x - t) ^ (k - 1) * Real.exp (-s₂ * t)) 0 x)
    (Continuous.intervalIntegrable
      (by fun_prop : Continuous fun t : ℝ ↦ (k : ℝ) * (x - t) ^ (k - 1) * Real.exp (-s₁ * t)) 0 x)
    fun _ ht ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.1]))
      (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (sub_nonneg.mpr ht.2) _))

private lemma tendsto_truncExp {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ truncExp k ((n : ℝ) + 1)⁻¹ x) atTop (𝓝 (x ^ k)) := by
  have hseq_pos : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun n ↦ by positivity
  simp_rw [truncExp]
  have hlim : Tendsto
      (fun n : ℕ ↦ ∫ t in (0 : ℝ)..x, (k : ℝ) * (x - t) ^ (k - 1) *
        Real.exp (-((n : ℝ) + 1)⁻¹ * t))
      atTop (𝓝 (∫ t in (0 : ℝ)..x, (k : ℝ) * (x - t) ^ (k - 1))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ (k : ℝ) * (x - t) ^ (k - 1))
      (Eventually.of_forall fun n ↦ (Continuous.aestronglyMeasurable
        (by fun_prop : Continuous fun t : ℝ ↦
          (k : ℝ) * (x - t) ^ (k - 1) * Real.exp (-((n : ℝ) + 1)⁻¹ * t))))
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun t ht ↦ ?_)
      (Continuous.intervalIntegrable
        (by fun_prop : Continuous fun t : ℝ ↦ (k : ℝ) * (x - t) ^ (k - 1)) 0 x)
      (Eventually.of_forall fun t _ ↦ ?_)
    · rw [uIoc_of_le hx] at ht
      have hnn : 0 ≤ (k : ℝ) * (x - t) ^ (k - 1) :=
        mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (sub_nonneg.mpr ht.2) _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right hnn (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hseq_pos n).le) ht.1.le))
    · have h1 : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹ * t) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).neg.mul_const t
      simpa using ((continuous_exp.tendsto 0).comp h1).const_mul ((k : ℝ) * (x - t) ^ (k - 1))
  have hval : (∫ t in (0 : ℝ)..x, (k : ℝ) * (x - t) ^ (k - 1)) = x ^ k := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun u ↦ -(x - u) ^ k) ((k : ℝ) * (x - t) ^ (k - 1)) t := fun t _ ↦ by
      have hsub : HasDerivAt (fun u ↦ x - u) (-1) t := (hasDerivAt_id t).const_sub x
      convert (hsub.pow k).neg using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable
        (by fun_prop : Continuous fun t : ℝ ↦ (k : ℝ) * (x - t) ^ (k - 1)) 0 x)]
    simp [zero_pow (by omega : k ≠ 0)]
  exact hval ▸ hlim

private lemma truncExp_one {s : ℝ} (hs : 0 < s) (x : ℝ) :
    truncExp 1 s x = (1 - Real.exp (-s * x)) / s := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun u ↦ -Real.exp (-s * u) / s)
        ((1 : ℝ) * (x - t) ^ (1 - 1) * Real.exp (-s * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u ↦ Real.exp (-s * u)) (-s * Real.exp (-s * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-s)).exp
    convert h1.neg.div_const s using 1
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one]; field_simp [hs.ne']
  rw [truncExp]
  simp only [Nat.cast_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable
      (by fun_prop : Continuous fun t : ℝ ↦
        (1 : ℝ) * (x - t) ^ (1 - 1) * Real.exp (-s * t)) 0 x)]
  simp only [mul_zero, Real.exp_zero]; ring

private lemma truncExp_two {s : ℝ} (hs : 0 < s) (x : ℝ) :
    truncExp 2 s x = (s * x - (1 - Real.exp (-s * x))) / (s ^ 2 / 2) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun u ↦ -2 * (x - u) * Real.exp (-s * u) / s + 2 * Real.exp (-s * u) / s ^ 2)
        ((2 : ℝ) * (x - t) ^ (2 - 1) * Real.exp (-s * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u ↦ -2 * (x - u)) 2 t := by
      simpa using ((hasDerivAt_id t).const_sub x).const_mul (-2)
    have h2 : HasDerivAt (fun u ↦ Real.exp (-s * u)) (-s * Real.exp (-s * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-s)).exp
    convert ((h1.mul h2).div_const s).add ((h2.const_mul 2).div_const (s ^ 2)) using 1
    simp only [Nat.reduceSub, pow_one]; field_simp [hs.ne']; ring
  rw [truncExp]
  simp only [Nat.cast_ofNat]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable
      (by fun_prop : Continuous fun t : ℝ ↦
        (2 : ℝ) * (x - t) ^ (2 - 1) * Real.exp (-s * t)) 0 x)]
  simp only [sub_self, mul_zero, zero_mul, zero_div, zero_add, Real.exp_zero, mul_one]
  field_simp [hs.ne']; ring

private lemma truncExp_three {s : ℝ} (hs : 0 < s) (x : ℝ) :
    truncExp 3 s x = (s ^ 2 / 2 * x ^ 2 - s * x + (1 - Real.exp (-s * x))) / (s ^ 3 / 6) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun u ↦ -3 * (x - u) ^ 2 * Real.exp (-s * u) / s +
        6 * (x - u) * Real.exp (-s * u) / s ^ 2 - 6 * Real.exp (-s * u) / s ^ 3)
        ((3 : ℝ) * (x - t) ^ (3 - 1) * Real.exp (-s * t)) t := fun t _ ↦ by
    have hsub : HasDerivAt (fun u ↦ x - u) (-1) t := (hasDerivAt_id t).const_sub x
    have h1 : HasDerivAt (fun u ↦ -3 * (x - u) ^ 2) (6 * (x - t)) t := by
      convert (hsub.pow 2).const_mul (-3) using 1; ring
    have h2 : HasDerivAt (fun u ↦ Real.exp (-s * u)) (-s * Real.exp (-s * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-s)).exp
    have h3 : HasDerivAt (fun u ↦ 6 * (x - u)) (-6) t := by simpa using hsub.const_mul 6
    convert (((h1.mul h2).div_const s).add ((h3.mul h2).div_const (s ^ 2))).sub
      ((h2.const_mul 6).div_const (s ^ 3)) using 1
    simp only [Nat.reduceSub]; field_simp [hs.ne']; ring
  rw [truncExp]
  simp only [Nat.cast_ofNat]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable
      (by fun_prop : Continuous fun t : ℝ ↦
        (3 : ℝ) * (x - t) ^ (3 - 1) * Real.exp (-s * t)) 0 x)]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, zero_div, zero_add, sub_zero, Real.exp_zero, mul_one]
  field_simp [hs.ne']; ring

private def invSuccSeq (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private lemma invSuccSeq_pos (n : ℕ) : 0 < invSuccSeq n := by dsimp [invSuccSeq]; positivity

private lemma invSuccSeq_anti : Antitone invSuccSeq := fun _ _ hnm ↦ by
  dsimp [invSuccSeq]; exact inv_anti₀ (by positivity) (by gcongr)

private lemma tendsto_invSuccSeq : Tendsto invSuccSeq atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    (Eventually.of_forall fun n ↦ mem_Ioi.mpr (invSuccSeq_pos n))

private lemma tendsto_lintegral_ofReal_of_monotone {μ : Measure Ω}
    {g : Ω → ℝ} {φ : ℕ → Ω → ℝ} (hφ_meas : ∀ n, Measurable (φ n)) (hφ_nn : ∀ n ω, 0 ≤ φ n ω)
    (hφ_mono : ∀ ω, Monotone (fun n ↦ φ n ω))
    (hφ_lim : ∀ ω, Tendsto (fun n ↦ φ n ω) atTop (𝓝 (g ω)))
    (hφ_int : ∀ n, Integrable (φ n) μ) :
    Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, φ n ω ∂μ)) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (g ω) ∂μ)) := by
  have h1 := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (fun n ↦ (ENNReal.continuous_ofReal.measurable.comp (hφ_meas n)).aemeasurable)
    (Eventually.of_forall fun ω _ _ hnm ↦ ENNReal.ofReal_le_ofReal (hφ_mono ω hnm))
    (Eventually.of_forall fun ω ↦ (ENNReal.continuous_ofReal.tendsto (g ω)).comp (hφ_lim ω))
  exact h1.congr fun n ↦
    (ofReal_integral_eq_lintegral_ofReal (hφ_int n) (Eventually.of_forall (hφ_nn n))).symm

private lemma integrable_and_integral_of_monotone_tendsto {μ : Measure Ω}
    {g : Ω → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ ω, 0 ≤ g ω)
    {φ : ℕ → Ω → ℝ} (hφ_meas : ∀ n, Measurable (φ n)) (hφ_nn : ∀ n ω, 0 ≤ φ n ω)
    (hφ_mono : ∀ ω, Monotone (fun n ↦ φ n ω))
    (hφ_lim : ∀ ω, Tendsto (fun n ↦ φ n ω) atTop (𝓝 (g ω)))
    (hφ_int : ∀ n, Integrable (φ n) μ)
    {M : ℝ} (hM_lim : Tendsto (fun n ↦ ∫ ω, φ n ω ∂μ) atTop (𝓝 M)) :
    Integrable g μ ∧ ∫ ω, g ω ∂μ = M := by
  have hlin : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ = ENNReal.ofReal M :=
    tendsto_nhds_unique (tendsto_lintegral_ofReal_of_monotone hφ_meas hφ_nn hφ_mono hφ_lim hφ_int)
      ((ENNReal.continuous_ofReal.tendsto M).comp hM_lim)
  have hint : Integrable g μ :=
    (integrable_toReal_of_lintegral_ne_top
      (ENNReal.continuous_ofReal.measurable.comp hg_meas).aemeasurable
      (hlin ▸ ENNReal.ofReal_ne_top)).congr
      (Eventually.of_forall fun ω ↦ ENNReal.toReal_ofReal (hg_nn ω))
  have hM_nn : 0 ≤ M :=
    ge_of_tendsto hM_lim (Eventually.of_forall fun n ↦ integral_nonneg (hφ_nn n))
  have hof : ENNReal.ofReal (∫ ω, g ω ∂μ) = ENNReal.ofReal M := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hg_nn), hlin]
  have heq := congrArg ENNReal.toReal hof
  rw [ENNReal.toReal_ofReal (integral_nonneg hg_nn), ENNReal.toReal_ofReal hM_nn] at heq
  exact ⟨hint, heq⟩

private lemma moments_one_two_of_laplace (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T_exit : Ω → ℝ≥0} (hT : Measurable T_exit)
    {L : ℝ → ℝ} (hL_eq : ∀ {s : ℝ}, 0 < s → ∫ ω, Real.exp (-s * (T_exit ω : ℝ)) ∂μ = L s)
    {M₁ M₂ : ℝ}
    (hM₁_lim : Tendsto (fun s ↦ (1 - L s) / s) (𝓝[>] 0) (𝓝 M₁))
    (hM₂_lim : Tendsto (fun s ↦ (s * M₁ - (1 - L s)) / (s ^ 2 / 2)) (𝓝[>] 0) (𝓝 M₂)) :
    Integrable (fun ω ↦ (T_exit ω : ℝ)) μ ∧ ∫ ω, (T_exit ω : ℝ) ∂μ = M₁ ∧
    Integrable (fun ω ↦ (T_exit ω : ℝ) ^ 2) μ ∧ ∫ ω, (T_exit ω : ℝ) ^ 2 ∂μ = M₂ := by
  let g : Ω → ℝ := fun ω ↦ (T_exit ω : ℝ)
  have hg_meas : Measurable g := NNReal.continuous_coe.measurable.comp hT
  have hφ₁_lim : Tendsto (fun n ↦ ∫ ω, truncExp 1 (invSuccSeq n) (g ω) ∂μ) atTop (𝓝 M₁) := by
    refine (hM₁_lim.comp tendsto_invSuccSeq).congr' (Eventually.of_forall fun n ↦ ?_)
    have hexp_int := integrable_exp_neg_mul_nnreal (μ := μ) hT (invSuccSeq_pos n).le
    have hnum : (∫ ω, (1 - Real.exp (-invSuccSeq n * g ω)) ∂μ) = 1 - L (invSuccSeq n) := by
      rw [integral_sub (integrable_const 1) hexp_int, integral_const, probReal_univ, one_smul,
        hL_eq (invSuccSeq_pos n)]
    simp_rw [truncExp_one (invSuccSeq_pos n)]
    rw [Function.comp_apply, integral_div, hnum]
  obtain ⟨hg_int, hM₁_eq⟩ := integrable_and_integral_of_monotone_tendsto
    hg_meas (fun ω ↦ (T_exit ω).coe_nonneg)
    (fun n ↦ by
      simp_rw [truncExp_one (invSuccSeq_pos n)]
      exact (measurable_const.sub (measurable_exp_neg_mul_nnreal hT _)).div_const _)
    (fun n ω ↦ truncExp_nonneg 1 (T_exit ω).coe_nonneg)
    (fun ω n m hnm ↦ truncExp_anti 1 (invSuccSeq_anti hnm) (T_exit ω).coe_nonneg)
    (fun ω ↦ by simpa only [pow_one, invSuccSeq] using
      tendsto_truncExp (by omega : 1 ≤ 1) (T_exit ω).coe_nonneg)
    (fun n ↦ by
      simp_rw [truncExp_one (invSuccSeq_pos n)]
      exact ((integrable_const 1).sub
        (integrable_exp_neg_mul_nnreal hT (invSuccSeq_pos n).le)).div_const _)
    hφ₁_lim
  have hφ₂_lim : Tendsto (fun n ↦ ∫ ω, truncExp 2 (invSuccSeq n) (g ω) ∂μ) atTop (𝓝 M₂) := by
    refine (hM₂_lim.comp tendsto_invSuccSeq).congr' (Eventually.of_forall fun n ↦ ?_)
    have hexp_int : Integrable (fun ω ↦ Real.exp (-invSuccSeq n * g ω)) μ :=
      integrable_exp_neg_mul_nnreal (μ := μ) hT (invSuccSeq_pos n).le
    have hnum :
        (∫ ω, (invSuccSeq n * g ω - (1 - Real.exp (-invSuccSeq n * g ω))) ∂μ) =
        invSuccSeq n * M₁ - (1 - L (invSuccSeq n)) := by
      have hsub1 : (∫ ω, (invSuccSeq n * g ω - (1 - Real.exp (-invSuccSeq n * g ω))) ∂μ) =
          (∫ ω, invSuccSeq n * g ω ∂μ) - (∫ ω, (1 - Real.exp (-invSuccSeq n * g ω)) ∂μ) :=
        integral_sub (hg_int.const_mul _) ((integrable_const 1).sub hexp_int)
      have hsub2 : (∫ ω, (1 - Real.exp (-invSuccSeq n * g ω)) ∂μ) =
          (∫ _ : Ω, (1 : ℝ) ∂μ) - (∫ ω, Real.exp (-invSuccSeq n * g ω) ∂μ) :=
        integral_sub (integrable_const 1) hexp_int
      rw [hsub1, hsub2, integral_const_mul, integral_const, probReal_univ, one_smul, hM₁_eq]
      dsimp only [g]
      rw [hL_eq (invSuccSeq_pos n)]
    simp_rw [truncExp_two (invSuccSeq_pos n)]
    rw [Function.comp_apply, integral_div, hnum]
  obtain ⟨hg2_int, hM₂_eq⟩ := integrable_and_integral_of_monotone_tendsto
    (hg_meas.pow_const 2) (fun ω ↦ sq_nonneg _)
    (fun n ↦ by
      simp_rw [truncExp_two (invSuccSeq_pos n)]
      exact ((hg_meas.const_mul _).sub
        (measurable_const.sub (measurable_exp_neg_mul_nnreal hT _))).div_const _)
    (fun n ω ↦ truncExp_nonneg 2 (T_exit ω).coe_nonneg)
    (fun ω n m hnm ↦ truncExp_anti 2 (invSuccSeq_anti hnm) (T_exit ω).coe_nonneg)
    (fun ω ↦ by simpa only [invSuccSeq] using
      tendsto_truncExp (by omega : 1 ≤ 2) (T_exit ω).coe_nonneg)
    (fun n ↦ by
      simp_rw [truncExp_two (invSuccSeq_pos n)]
      exact ((hg_int.const_mul _).sub
        ((integrable_const 1).sub
          (integrable_exp_neg_mul_nnreal hT (invSuccSeq_pos n).le))).div_const _)
    hφ₂_lim
  exact ⟨hg_int, hM₁_eq, hg2_int, hM₂_eq⟩

private lemma uncond_moments_one_two (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ)) P ∧
    (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ∂P) = diffUncondMean D l (x₀ / l) ∧
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2) P ∧
    (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2 ∂P) =
      diffUncondSecondMoment D l (x₀ / l) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hu : x₀ / l ∈ Set.Ioo 0 1 := ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩
  exact moments_one_two_of_laplace P
    (measurable_intervalExitTimeNNReal D l x₀ (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont)
    (fun hs ↦ integral_exp_neg_mul_intervalExitTime hW hcont h0 hD hx₀ hs)
    (by simpa [diffUncondMean_apply] using tendsto_one_sub_fpUncondLaplace_div hD hl_pos hu)
    (by simpa [diffUncondMean_apply, diffUncondSecondMoment_apply] using
      tendsto_fpUncondLaplace_secondMoment_quot hD hl_pos hu)

/-- First moment integrability for the two-sided Brownian exit time. -/
theorem integrable_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ)) P :=
  (uncond_moments_one_two hW hcont h0 hD hx₀).1

/-- Exact unconditional mean first-passage time (`Eq. (C6)`):
`∫ τ dP = diffUncondMean D l (x₀ / l)`. -/
theorem integral_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ∂P) = diffUncondMean D l (x₀ / l) :=
  (uncond_moments_one_two hW hcont h0 hD hx₀).2.1

/-- Second moment integrability for the two-sided Brownian exit time. -/
theorem integrable_sq_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2) P :=
  (uncond_moments_one_two hW hcont h0 hD hx₀).2.2.1

/-- Exact unconditional second moment of the first-passage time (`Eq. (C6)`):
`∫ τ^2 dP = diffUncondSecondMoment D l (x₀ / l)`. -/
theorem integral_sq_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2 ∂P) =
      diffUncondSecondMoment D l (x₀ / l) :=
  (uncond_moments_one_two hW hcont h0 hD hx₀).2.2.2

private lemma abs_sinh_sub_poly5_le_local {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 7 := by
  have hb1 := Real.exp_bound hx (n := 7) (by norm_num)
  have hb2 := Real.exp_bound (by simpa [abs_neg] using hx : |-x| ≤ 1) (n := 7) (by norm_num)
  have hsum1 : ∑ m ∈ Finset.range 7, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hsum2 : ∑ m ∈ Finset.range 7, (-x) ^ m / (m.factorial : ℝ) =
      1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hsum1] at hb1; rw [hsum2, abs_neg] at hb2
  have hconst : |x| ^ 7 * (((7 : ℕ).succ : ℝ) / (((7 : ℕ).factorial : ℝ) * (7 : ℕ))) ≤
      |x| ^ 7 := mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial])
  have hdiff : Real.sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120) =
      (1 / 2) * ((Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 +
          x ^ 5 / 120 + x ^ 6 / 720)) -
        (Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 -
          x ^ 5 / 120 + x ^ 6 / 720))) := by rw [Real.sinh_eq]; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri := abs_sub
    (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720))
    (Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720))
  linarith

private lemma sinh_combo_poly_id (u α c₂ c₄ : ℝ)
    (hc₂ : c₂ = u * (1 - u) / 2) (hc₄ : c₄ = u * (1 - 2 * u ^ 2 + u ^ 3) / 24) :
    (u * α + (u * α) ^ 3 / 6 + (u * α) ^ 5 / 120) +
      ((1 - u) * α + ((1 - u) * α) ^ 3 / 6 + ((1 - u) * α) ^ 5 / 120) -
      (α + α ^ 3 / 6 + α ^ 5 / 120) * (1 - c₂ * α ^ 2 + c₄ * α ^ 4) =
      α ^ 7 * (c₂ / 120 - c₄ / 6) - α ^ 9 * (c₄ / 120) := by
  subst hc₂ hc₄; ring

private lemma self_le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have h1 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hx 3
  have hpos : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (1 - x)]
  have hpos1 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have hprod : (1 : ℝ) ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by
    calc (1 : ℝ) ≤ 1 + x ^ 4 / 4 := le_add_of_nonneg_right (by positivity)
      _ = (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by ring
  have hinv : (1 - x + x ^ 2 / 2)⁻¹ ≤ 1 + x + x ^ 2 / 2 :=
    (inv_le_comm₀ hpos hpos1).mpr ((inv_le_iff_one_le_mul₀ hpos1).mpr hprod)
  have h2 : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ hpos (hinv.trans h1)
  have hdiv : (2 * x) / 2 ≤ (Real.exp x - Real.exp (-x)) / 2 :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  rw [Real.sinh_eq]
  linarith

private lemma uncond_laplace_taylor_bound {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo 0 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ D / l ^ 2) :
    |s ^ 2 / 2 * diffUncondSecondMoment D l u - s * diffUncondMean D l u +
      (1 - fpUncondLaplace D l u s)| ≤ 6 * (l ^ 6 / D ^ 3) * s ^ 3 := by
  rcases hu with ⟨hu0, hu1⟩
  set α : ℝ := l * Real.sqrt (s / D)
  have hα_pos : 0 < α := mul_pos hl (Real.sqrt_pos.mpr (div_pos hs0 hD))
  have hα_sq : α ^ 2 = l ^ 2 * s / D := by
    dsimp [α]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hα2_le : α ^ 2 ≤ 1 := by
    rw [hα_sq, div_le_one hD, mul_comm]; exact (le_div_iff₀ (sq_pos_of_pos hl)).mp hs1
  have hα_le : α ≤ 1 := by nlinarith
  let P₅ : ℝ → ℝ := fun x ↦ x + x ^ 3 / 6 + x ^ 5 / 120
  let R : ℝ → ℝ := fun x ↦ Real.sinh x - P₅ x
  have hR0 : |R α| ≤ α ^ 7 := by
    have h := abs_sinh_sub_poly5_le_local (by rw [abs_of_pos hα_pos]; exact hα_le)
    rwa [abs_of_pos hα_pos] at h
  have hRu : |R (u * α)| ≤ (u * α) ^ 7 := by
    have h := abs_sinh_sub_poly5_le_local (by rw [abs_of_pos (mul_pos hu0 hα_pos)]; nlinarith)
    rwa [abs_of_pos (mul_pos hu0 hα_pos)] at h
  have hR1u : |R ((1 - u) * α)| ≤ ((1 - u) * α) ^ 7 := by
    have h := abs_sinh_sub_poly5_le_local
      (by rw [abs_of_pos (mul_pos (sub_pos.mpr hu1) hα_pos)]; nlinarith)
    rwa [abs_of_pos (mul_pos (sub_pos.mpr hu1) hα_pos)] at h
  set c₂ : ℝ := u * (1 - u) / 2
  set c₄ : ℝ := u * (1 - 2 * u ^ 2 + u ^ 3) / 24
  have hsinh_id : Real.sinh (u * α) + Real.sinh ((1 - u) * α) -
      Real.sinh α * (1 - c₂ * α ^ 2 + c₄ * α ^ 4) =
      R (u * α) + R ((1 - u) * α) - R α * (1 - c₂ * α ^ 2 + c₄ * α ^ 4) +
        α ^ 7 * (c₂ / 120 - c₄ / 6) - α ^ 9 * (c₄ / 120) := by
    have hp := sinh_combo_poly_id u α c₂ c₄ rfl rfl
    dsimp [R, P₅]; linear_combination hp
  have hc₂_nn : 0 ≤ c₂ := by dsimp [c₂]; nlinarith
  have hc₂_le : c₂ ≤ 1 := by dsimp [c₂]; nlinarith
  have hpoly_nn : 0 ≤ 1 - 2 * u ^ 2 + u ^ 3 := by
    rw [show 1 - 2 * u ^ 2 + u ^ 3 = (1 - u) * (1 + u - u ^ 2) by ring]
    have : 0 ≤ 1 + u - u ^ 2 := by nlinarith
    positivity
  have hc₄_nn : 0 ≤ c₄ := by dsimp [c₄]; positivity
  have hc₄_le : c₄ ≤ 1 := by
    dsimp [c₄]
    have h1 : 1 - 2 * u ^ 2 + u ^ 3 ≤ 2 := by
      have hu3 : u ^ 3 ≤ 1 := pow_le_one₀ hu0.le hu1.le
      nlinarith [sq_nonneg u]
    have h2 : u * (1 - 2 * u ^ 2 + u ^ 3) ≤ 1 * 2 :=
      mul_le_mul hu1.le h1 hpoly_nn zero_le_one
    linarith
  have hα4_nn : 0 ≤ α ^ 4 := pow_nonneg hα_pos.le 4
  have hα4_le : α ^ 4 ≤ 1 := by
    calc α ^ 4 = (α ^ 2) ^ 2 := by ring
      _ ≤ 1 ^ 2 := by gcongr
      _ = 1 := by norm_num
  have hc₂α2 : c₂ * α ^ 2 ≤ 1 := by
    calc c₂ * α ^ 2 ≤ 1 * 1 := mul_le_mul hc₂_le hα2_le (sq_nonneg α) zero_le_one
      _ = 1 := by norm_num
  have hc₄α4 : c₄ * α ^ 4 ≤ 1 := by
    calc c₄ * α ^ 4 ≤ 1 * 1 := mul_le_mul hc₄_le hα4_le hα4_nn zero_le_one
      _ = 1 := by norm_num
  have hc₂α2_nn : 0 ≤ c₂ * α ^ 2 := mul_nonneg hc₂_nn (sq_nonneg α)
  have hc₄α4_nn : 0 ≤ c₄ * α ^ 4 := mul_nonneg hc₄_nn hα4_nn
  have hquad_abs : |1 - c₂ * α ^ 2 + c₄ * α ^ 4| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  have hc_diff : |c₂ / 120 - c₄ / 6| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hc₄_div : |c₄ / 120| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hα9 : α ^ 9 ≤ α ^ 7 := by
    calc α ^ 9 = α ^ 7 * α ^ 2 := by ring
      _ ≤ α ^ 7 * 1 := by gcongr
      _ = α ^ 7 := by ring
  have hu7 : u ^ 7 ≤ 1 := pow_le_one₀ hu0.le hu1.le
  have h1u7 : (1 - u) ^ 7 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hu1.le) (by linarith)
  have tabs5 : ∀ a b c d e : ℝ, |a + b - c + d - e| ≤ |a| + |b| + |c| + |d| + |e| :=
    fun a b c d e ↦ (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le a b) le_rfl)) le_rfl)) le_rfl)
  have hnum_abs : |Real.sinh (u * α) + Real.sinh ((1 - u) * α) -
      Real.sinh α * (1 - c₂ * α ^ 2 + c₄ * α ^ 4)| ≤ 6 * α ^ 7 := by
    rw [hsinh_id]
    calc |R (u * α) + R ((1 - u) * α) - R α * (1 - c₂ * α ^ 2 + c₄ * α ^ 4) +
          α ^ 7 * (c₂ / 120 - c₄ / 6) - α ^ 9 * (c₄ / 120)|
        ≤ |R (u * α)| + |R ((1 - u) * α)| + |R α * (1 - c₂ * α ^ 2 + c₄ * α ^ 4)| +
            |α ^ 7 * (c₂ / 120 - c₄ / 6)| + |α ^ 9 * (c₄ / 120)| := tabs5 _ _ _ _ _
      _ = |R (u * α)| + |R ((1 - u) * α)| + |R α| * |1 - c₂ * α ^ 2 + c₄ * α ^ 4| +
            α ^ 7 * |c₂ / 120 - c₄ / 6| + α ^ 9 * |c₄ / 120| := by
          rw [abs_mul, abs_mul (α ^ 7), abs_mul (α ^ 9), abs_of_pos (pow_pos hα_pos 7),
            abs_of_pos (pow_pos hα_pos 9)]
      _ ≤ u ^ 7 * α ^ 7 + (1 - u) ^ 7 * α ^ 7 + α ^ 7 * 2 + α ^ 7 * 1 + α ^ 9 * 1 := by
          gcongr
          · simpa [mul_pow] using hRu
          · simpa [mul_pow] using hR1u
      _ ≤ 1 * α ^ 7 + 1 * α ^ 7 + α ^ 7 * 2 + α ^ 7 * 1 + α ^ 7 * 1 := by gcongr
      _ = 6 * α ^ 7 := by ring
  have hsinh_ge : α ≤ Real.sinh α := self_le_sinh_of_nonneg hα_pos.le
  have hsinh_pos : 0 < Real.sinh α := lt_of_lt_of_le hα_pos hsinh_ge
  have hexp_eq : s ^ 2 / 2 * diffUncondSecondMoment D l u - s * diffUncondMean D l u +
      (1 - fpUncondLaplace D l u s) =
      -(Real.sinh (u * α) + Real.sinh ((1 - u) * α) -
        Real.sinh α * (1 - c₂ * α ^ 2 + c₄ * α ^ 4)) / Real.sinh α := by
    rw [fpUncondLaplace_apply, diffUncondSecondMoment_apply, diffUncondMean_apply]
    have hc₂_eq : c₂ * α ^ 2 = s * (l ^ 2 / (2 * D) * (u * (1 - u))) := by
      dsimp [c₂]; rw [hα_sq]; field_simp [hD.ne']
    have hc₄_eq : c₄ * α ^ 4 =
        s ^ 2 / 2 * (l ^ 4 / (12 * D ^ 2) * (u * (1 - 2 * u ^ 2 + u ^ 3))) := by
      dsimp [c₄]; rw [show α ^ 4 = (α ^ 2) ^ 2 by ring, hα_sq]; field_simp [hD.ne']; ring
    have ha1 : u * l * Real.sqrt (s / D) = u * α := by dsimp [α]; ring
    have ha2 : (1 - u) * l * Real.sqrt (s / D) = (1 - u) * α := by dsimp [α]; ring
    have hα_def : l * Real.sqrt (s / D) = α := rfl
    rw [ha1, ha2, hα_def, hc₂_eq, hc₄_eq]
    field_simp [hsinh_pos.ne']; ring
  rw [hexp_eq, abs_div, abs_neg, abs_of_pos hsinh_pos]
  calc |Real.sinh (u * α) + Real.sinh ((1 - u) * α) -
        Real.sinh α * (1 - c₂ * α ^ 2 + c₄ * α ^ 4)| / Real.sinh α
      ≤ (6 * α ^ 7) / α := div_le_div₀ (by positivity) hnum_abs hα_pos hsinh_ge
    _ = 6 * (α ^ 2) ^ 3 := by field_simp [hα_pos.ne']
    _ = 6 * (l ^ 6 / D ^ 3) * s ^ 3 := by rw [hα_sq]; field_simp [hD.ne']

/-- Third moment integrability for the two-sided Brownian exit time. -/
theorem integrable_cube_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 3) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hu : x₀ / l ∈ Set.Ioo 0 1 := ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩
  have hT_meas : Measurable (intervalExitTimeNNReal D l x₀ W) :=
    measurable_intervalExitTimeNNReal D l x₀
      (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont
  let g : Ω → ℝ := fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ)
  have hg_meas : Measurable g := NNReal.continuous_coe.measurable.comp hT_meas
  have hg1 : Integrable g P := integrable_intervalExitTimeNNReal hW hcont h0 hD hx₀
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) P :=
    integrable_sq_intervalExitTimeNNReal hW hcont h0 hD hx₀
  have htrunc3_int : ∀ {s : ℝ}, 0 < s → Integrable (fun ω ↦ truncExp 3 s (g ω)) P := fun hs ↦ by
    simp_rw [truncExp_three hs]
    exact (((hg2.const_mul _).sub (hg1.const_mul _)).add
      ((integrable_const 1).sub (integrable_exp_neg_mul_nnreal hT_meas hs.le))).div_const _
  have hint_le_of_le : ∀ {s : ℝ}, 0 < s → s ≤ D / l ^ 2 →
      ∫ ω, truncExp 3 s (g ω) ∂P ≤ 36 * (l ^ 6 / D ^ 3) := by
    intro s hs0 hs1
    have hexp_int := integrable_exp_neg_mul_nnreal (μ := P) hT_meas hs0.le
    have h12 : (∫ ω, (s ^ 2 / 2 * g ω ^ 2 - s * g ω) ∂P) =
        s ^ 2 / 2 * diffUncondSecondMoment D l (x₀ / l) - s * diffUncondMean D l (x₀ / l) := by
      rw [integral_sub (hg2.const_mul _) (hg1.const_mul _), integral_const_mul,
        integral_const_mul]
      dsimp only [g]
      rw [integral_sq_intervalExitTimeNNReal hW hcont h0 hD hx₀,
        integral_intervalExitTimeNNReal hW hcont h0 hD hx₀]
    have h3 : (∫ ω, (1 - Real.exp (-s * g ω)) ∂P) = 1 - fpUncondLaplace D l (x₀ / l) s := by
      have hsub := integral_sub (integrable_const 1) hexp_int
      rw [hsub, integral_const, probReal_univ, one_smul]
      exact congrArg (1 - ·) (integral_exp_neg_mul_intervalExitTime hW hcont h0 hD hx₀ hs0)
    have hf12 : Integrable (fun ω ↦ s ^ 2 / 2 * g ω ^ 2 - s * g ω) P :=
      (hg2.const_mul _).sub (hg1.const_mul _)
    have hf3 : Integrable (fun ω ↦ 1 - Real.exp (-s * g ω)) P :=
      (integrable_const 1).sub hexp_int
    have hint_eq : ∫ ω, truncExp 3 s (g ω) ∂P =
        (s ^ 2 / 2 * diffUncondSecondMoment D l (x₀ / l) - s * diffUncondMean D l (x₀ / l) +
          (1 - fpUncondLaplace D l (x₀ / l) s)) / (s ^ 3 / 6) := by
      simp_rw [truncExp_three hs0]; rw [integral_div, integral_add hf12 hf3, h12, h3]
    rw [hint_eq, div_le_iff₀ (by positivity)]
    linarith [(le_abs_self _).trans (uncond_laplace_taylor_bound hD hl_pos hu hs0 hs1)]
  have hs₀_pos : 0 < D / l ^ 2 := by positivity
  have hC_le : ∀ n : ℕ, ∫ ω, truncExp 3 (invSuccSeq n) (g ω) ∂P ≤ 36 * (l ^ 6 / D ^ 3) := fun n ↦ by
    by_cases hn : invSuccSeq n ≤ D / l ^ 2
    · exact hint_le_of_le (invSuccSeq_pos n) hn
    · exact (integral_mono (htrunc3_int (invSuccSeq_pos n)) (htrunc3_int hs₀_pos) fun ω ↦
        truncExp_anti 3 (le_of_not_ge hn) (intervalExitTimeNNReal D l x₀ W ω).coe_nonneg).trans
        (hint_le_of_le hs₀_pos le_rfl)
  have ht1 := tendsto_lintegral_ofReal_of_monotone
    (fun n ↦ by
      simp_rw [truncExp_three (invSuccSeq_pos n)]
      exact ((((hg_meas.pow_const 2).const_mul _).sub (hg_meas.const_mul _)).add
        (measurable_const.sub (measurable_exp_neg_mul_nnreal hT_meas _))).div_const _)
    (fun n ω ↦ truncExp_nonneg 3 (intervalExitTimeNNReal D l x₀ W ω).coe_nonneg)
    (fun ω n m hnm ↦
      truncExp_anti 3 (invSuccSeq_anti hnm) (intervalExitTimeNNReal D l x₀ W ω).coe_nonneg)
    (fun ω ↦ by simpa only [invSuccSeq] using
      tendsto_truncExp (by omega : 1 ≤ 3) (intervalExitTimeNNReal D l x₀ W ω).coe_nonneg)
    (fun n ↦ htrunc3_int (invSuccSeq_pos n))
  have hle : ∫⁻ ω, ENNReal.ofReal (g ω ^ 3) ∂P ≤ ENNReal.ofReal (36 * (l ^ 6 / D ^ 3)) :=
    le_of_tendsto' ht1 fun n ↦ ENNReal.ofReal_le_ofReal (hC_le n)
  exact (integrable_toReal_of_lintegral_ne_top
    (ENNReal.continuous_ofReal.measurable.comp (hg_meas.pow_const 3)).aemeasurable
    (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne).congr
    (Eventually.of_forall fun ω ↦
      ENNReal.toReal_ofReal (pow_nonneg (intervalExitTimeNNReal D l x₀ W ω).coe_nonneg 3))

private lemma cond_side_moments_one_two (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {D l x₀ : ℝ}
    (σ : ExitSide) (hprob : P.real {ω | intervalExitOutcome D l x₀ W ω = σ} ≠ 0)
    {L : ℝ → ℝ}
    (hL : ∀ {s : ℝ}, 0 < s → ∫ ω, Real.exp (-s * (intervalExitTimeNNReal D l x₀ W ω : ℝ))
      ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = σ}]) = L s)
    {M₁ M₂ : ℝ}
    (h1 : Tendsto (fun s ↦ (1 - L s) / s) (𝓝[>] 0) (𝓝 M₁))
    (h2 : Tendsto (fun s ↦ (s * M₁ - (1 - L s)) / (s ^ 2 / 2)) (𝓝[>] 0) (𝓝 M₂)) :
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ))
      (P[|{ω | intervalExitOutcome D l x₀ W ω = σ}]) ∧
    (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ)
      ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = σ}])) = M₁ ∧
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2)
      (P[|{ω | intervalExitOutcome D l x₀ W ω = σ}]) ∧
    (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2
      ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = σ}])) = M₂ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure (P[|{ω | intervalExitOutcome D l x₀ W ω = σ}]) :=
    cond_isProbabilityMeasure fun hzero ↦
      hprob (by rw [measureReal_def, hzero, ENNReal.toReal_zero])
  exact moments_one_two_of_laplace _ (measurable_intervalExitTimeNNReal D l x₀
    (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont) hL h1 h2

private lemma cond_right_moments_one_two (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ))
      (P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}]) ∧
    (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ)
      ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}])) =
      diffRightMean D l (x₀ / l) ∧
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2)
      (P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}]) ∧
    (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2
      ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}])) =
      diffRightSecondMoment D l (x₀ / l) := by
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hu : x₀ / l ∈ Set.Ioo 0 1 := ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩
  exact cond_side_moments_one_two hW hcont ExitSide.right
    (by
      rw [probReal_intervalExitOutcome_right hW hcont h0 hD hx₀]
      exact (div_pos hx₀.1 hl_pos).ne')
    (fun hs ↦ integral_cond_right_exp_neg_mul_intervalExitTime hW hcont h0 hD hx₀ hs)
    (by simpa [diffRightMean_apply] using tendsto_one_sub_fpRightCondLaplace_div hD hl_pos hu)
    (by simpa [diffRightMean_apply, diffRightSecondMoment_apply] using
      tendsto_fpRightCondLaplace_secondMoment_quot hD hl_pos hu)

private lemma cond_left_moments_one_two (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ))
      (P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.left}]) ∧
    (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ)
      ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.left}])) =
      diffLeftMean D l (x₀ / l) ∧
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2)
      (P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.left}]) ∧
    (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2
      ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.left}])) =
      diffLeftSecondMoment D l (x₀ / l) := by
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hu : x₀ / l ∈ Set.Ioo 0 1 := ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩
  exact cond_side_moments_one_two hW hcont ExitSide.left
    (by rw [probReal_intervalExitOutcome_left hW hcont h0 hD hx₀]
        exact sub_ne_zero.mpr ((div_lt_one hl_pos).mpr hx₀.2).ne')
    (fun hs ↦ integral_cond_left_exp_neg_mul_intervalExitTime hW hcont h0 hD hx₀ hs)
    (by simpa [diffLeftMean_apply] using tendsto_one_sub_fpLeftCondLaplace_div hD hl_pos hu)
    (by simpa [diffLeftMean_apply, diffLeftSecondMoment_apply] using
      tendsto_fpLeftCondLaplace_secondMoment_quot hD hl_pos hu)

private lemma integrable_cond_cube
    {E : Set Ω} (hE : P.real E ≠ 0) {T_exit : Ω → ℝ≥0}
    (h3 : Integrable (fun ω ↦ (T_exit ω : ℝ) ^ 3) P) :
    Integrable (fun ω ↦ (T_exit ω : ℝ) ^ 3) (P[|E]) := by
  have hne : P E ≠ 0 := fun hzero ↦ hE (by rw [measureReal_def, hzero, ENNReal.toReal_zero])
  rw [ProbabilityTheory.cond]
  exact h3.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hne)

/-- Conditional first-moment integrability given exit through `x = l`. -/
theorem integrable_cond_right_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ))
      (P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}]) :=
  (cond_right_moments_one_two hW hcont h0 hD hx₀).1

/-- Conditional second-moment integrability given exit through `x = l`. -/
theorem integrable_sq_cond_right_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2)
      (P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}]) :=
  (cond_right_moments_one_two hW hcont h0 hD hx₀).2.2.1

/-- Conditional third-moment integrability given exit through `x = l`. -/
theorem integrable_cube_cond_right_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 3)
      (P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}]) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact integrable_cond_cube
    (by rw [probReal_intervalExitOutcome_right hW hcont h0 hD hx₀]
        exact (div_pos hx₀.1 (hx₀.1.trans hx₀.2)).ne')
    (integrable_cube_intervalExitTimeNNReal hW hcont h0 hD hx₀)

/-- Conditional first-moment integrability given exit through `x = 0`. -/
theorem integrable_cond_left_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ))
      (P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.left}]) :=
  (cond_left_moments_one_two hW hcont h0 hD hx₀).1

/-- Conditional second-moment integrability given exit through `x = 0`. -/
theorem integrable_sq_cond_left_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2)
      (P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.left}]) :=
  (cond_left_moments_one_two hW hcont h0 hD hx₀).2.2.1

/-- Conditional third-moment integrability given exit through `x = 0`. -/
theorem integrable_cube_cond_left_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 3)
      (P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.left}]) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact integrable_cond_cube
    (by rw [probReal_intervalExitOutcome_left hW hcont h0 hD hx₀]
        exact sub_ne_zero.mpr ((div_lt_one (hx₀.1.trans hx₀.2)).mpr hx₀.2).ne')
    (integrable_cube_intervalExitTimeNNReal hW hcont h0 hD hx₀)

/-- Exact conditional mean first-passage time through `x = l` (`Eq. (C5)`):
`∫ τ d(P[|{outcome = right}]) = diffRightMean D l (x₀ / l)`. -/
theorem integral_cond_right_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ)
      ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}])) =
      diffRightMean D l (x₀ / l) :=
  (cond_right_moments_one_two hW hcont h0 hD hx₀).2.1

/-- Exact conditional second moment through `x = l` (`Eq. (C5)`):
`∫ τ^2 d(P[|{outcome = right}]) = diffRightSecondMoment D l (x₀ / l)`. -/
theorem integral_sq_cond_right_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2
      ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}])) =
      diffRightSecondMoment D l (x₀ / l) :=
  (cond_right_moments_one_two hW hcont h0 hD hx₀).2.2.2

/-- Exact conditional mean first-passage time through `x = 0` (`Eq. (C5)`):
`∫ τ d(P[|{outcome = left}]) = diffLeftMean D l (x₀ / l)`. -/
theorem integral_cond_left_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ)
      ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.left}])) =
      diffLeftMean D l (x₀ / l) :=
  (cond_left_moments_one_two hW hcont h0 hD hx₀).2.1

/-- Exact conditional second moment through `x = 0` (`Eq. (C5)`):
`∫ τ^2 d(P[|{outcome = left}]) = diffLeftSecondMoment D l (x₀ / l)`. -/
theorem integral_sq_cond_left_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2
      ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.left}])) =
      diffLeftSecondMoment D l (x₀ / l) :=
  (cond_left_moments_one_two hW hcont h0 hD hx₀).2.2.2


end MomentsAndWitness

end Papers.arxiv_2502_09127
