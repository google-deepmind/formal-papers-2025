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


public import Papers.arxiv_2502_09127.ResettingObservables
public import Papers.arxiv_2502_09127.ResettingRenewal
public import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Equation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stochastic Resetting Renewal Process and Probability Currents

This module formalizes Section 2.1 (Eqs. `(3)`--`(9)`, and the
survival renewal equation on line 191) of Pal, Dagdug, Ghosh, Boyer, and Pal (`arXiv:2502.09127v2`)
on canonical `Mathlib`, `TauCeti`, and `PaperLib` probability and Laplace-transform carriers.

## Main declarations

* `Papers.«arxiv-2502.09127».uncondSurvival`,
  `Papers.«arxiv-2502.09127».uncondFPTLaplace`,
  `Papers.«arxiv-2502.09127».uncondSurvivalLT`,
  `Papers.«arxiv-2502.09127».exitProb`,
  `Papers.«arxiv-2502.09127».currentLaplace`,
  `Papers.«arxiv-2502.09127».condFPTLaplace`,
  `Papers.«arxiv-2502.09127».exitProbSet`,
  `Papers.«arxiv-2502.09127».currentLaplaceSet`,
  `Papers.«arxiv-2502.09127».condFPTLaplaceSet`:
  multi-outcome and set-conditioned first-passage observables and their Laplace transforms.
* `Papers.«arxiv-2502.09127».resetStepMeasure`,
  `Papers.«arxiv-2502.09127».resetSpaceMeasure`,
  `Papers.«arxiv-2502.09127».resetCycleCount`,
  `Papers.«arxiv-2502.09127».resetExitTime`,
  `Papers.«arxiv-2502.09127».resetExitOutcome`:
  canonical Poisson-resetting renewal process on `ℕ → Ω₀ × ℝ≥0` via `Measure.infinitePi` and
  `TauCeti.Probability.nnrealExpMeasure`.
* `Papers.«arxiv-2502.09127».currentLaplace_reset`,
  `Papers.«arxiv-2502.09127».exitProb_reset`,
  `Papers.«arxiv-2502.09127».exitProb_reset_eq`,
  `Papers.«arxiv-2502.09127».uncondFPTLaplace_reset`,
  `Papers.«arxiv-2502.09127».condFPTLaplace_reset`,
  `Papers.«arxiv-2502.09127».uncondSurvivalLT_reset`,
  `Papers.«arxiv-2502.09127».uncondSurvival_reset_eq`,
  `Papers.«arxiv-2502.09127».currentDensity_renewal_laplace`:
  exact Laplace-domain renewal equations (`Eqs. (3)`, `(4)`, `(9)`) and survival renewal equation.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2502_09127


section ResettingSpace

variable {Ω₀ ι : Type*}

/-- Renewal equation for the survival probability (line 191):
`Q_r(t) = e^{-r t} Q_0(t) + r \int_0^t e^{-r \tau} Q_0(\tau) Q_r(t - \tau) d\tau` for `t ≥ 0`. -/
theorem uncondSurvival_reset_eq [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    uncondSurvival (resetSpaceMeasure P₀ r) (resetExitTime T₀) t =
      Real.exp (-r * t) * uncondSurvival P₀ T₀ t +
        r * ∫ τ in (0 : ℝ)..t, Real.exp (-r * τ) * uncondSurvival P₀ T₀ τ *
          uncondSurvival (resetSpaceMeasure P₀ r) (resetExitTime T₀) (t - τ) := by
  let P_r := resetSpaceMeasure P₀ r
  have : IsProbabilityMeasure P_r := isProbabilityMeasure_resetSpaceMeasure P₀ hr
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hr
  have : IsProbabilityMeasure (resetStepMeasure P₀ r) := isProbabilityMeasure_resetStepMeasure P₀ hr
  have h0m : Measurable (fun ω : ℕ → Ω₀ × ℝ≥0 ↦ ω 0) := measurable_pi_apply 0
  have hR0 : Measurable fun ω : ℕ → Ω₀ × ℝ≥0 ↦ ((ω 0).2 : ℝ) :=
    NNReal.continuous_coe.measurable.comp (measurable_snd.comp h0m)
  let shift : (ℕ → Ω₀ × ℝ≥0) → (Ω₀ × ℝ≥0) × (ℕ → Ω₀ × ℝ≥0) := fun ω ↦ (ω 0, fun n ↦ ω (n + 1))
  have hshift_meas : Measurable shift :=
    h0m.prodMk (Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1))
  let F_lt : Set (ℕ → Ω₀ × ℝ≥0) := {ω | resetCycleCount T₀ ω < ⊤}
  have hF_lt_meas : MeasurableSet F_lt :=
    (show F_lt = (resetCycleCount T₀ ⁻¹' {⊤})ᶜ from by ext ω; simp [F_lt, lt_top_iff_ne_top]) ▸
      (measurable_resetCycleCount hT (MeasurableSet.singleton ⊤)).compl
  have hF_conull : P_r F_ltᶜ = 0 := ae_iff.mp (ae_resetCycleCount_lt_top P₀ hT hr)
  let S_t : Set (ℕ → Ω₀ × ℝ≥0) := {ω | t < (resetExitTime T₀ ω : ℝ)}
  let A : Set (ℕ → Ω₀ × ℝ≥0) := {ω | t < ((ω 0).2 : ℝ) ∧ t < (T₀ (ω 0).1 : ℝ)}
  let B : Set (ℕ → Ω₀ × ℝ≥0) := {ω | ((ω 0).2 : ℝ) ≤ t ∧ (ω 0).2 < T₀ (ω 0).1 ∧
    t < ((ω 0).2 : ℝ) + (resetExitTime T₀ (fun k ↦ ω (k + 1)) : ℝ)}
  have hB_meas : MeasurableSet B := (measurableSet_le hR0 measurable_const).inter
    ((measurableSet_lt (measurable_snd.comp h0m) (hT.comp (measurable_fst.comp h0m))).inter
      (measurableSet_lt measurable_const (hR0.add (NNReal.continuous_coe.measurable.comp
        ((measurable_resetExitTime hT).comp
          (Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)))))))
  have hshift_eq : ∀ {ω}, resetCycleCount T₀ ω < ⊤ → (ω 0).2 < T₀ (ω 0).1 →
      resetExitTime T₀ ω = (ω 0).2 + resetExitTime T₀ (fun k ↦ ω (k + 1)) := by
    intro ω hlt h0lt; obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    cases n with
    | zero => exact absurd ((resetCycleCount_zero_iff T₀ ω).mp hn.symm) (not_le.mpr h0lt)
    | succ m =>
      exact resetExitTime_shift_of_lt h0lt
        (by rw [((resetCycleCount_succ_iff T₀ ω m).mp hn.symm).2]; exact ENat.natCast_lt_top m)
  have h_part : S_t ∩ F_lt = (A ∩ F_lt) ∪ (B ∩ F_lt) := by
    ext ω; simp only [mem_inter_iff, mem_union, S_t, F_lt, A, B, mem_ofPred_eq]; constructor
    · rintro ⟨hSt, hlt⟩; by_cases h0 : T₀ (ω 0).1 ≤ (ω 0).2
      · rw [resetExitTime_of_eq_natCast ((resetCycleCount_zero_iff T₀ ω).mpr h0), Finset.range_zero,
          Finset.sum_empty, zero_add] at hSt
        exact Or.inl ⟨⟨lt_of_lt_of_le hSt (by exact_mod_cast h0), hSt⟩, hlt⟩
      · have h0lt : (ω 0).2 < T₀ (ω 0).1 := lt_of_not_ge h0
        rw [hshift_eq hlt h0lt, NNReal.coe_add] at hSt; by_cases ht2 : t < ((ω 0).2 : ℝ)
        · exact Or.inl ⟨⟨ht2, lt_trans ht2 (by exact_mod_cast h0lt)⟩, hlt⟩
        · exact Or.inr ⟨⟨le_of_not_gt ht2, h0lt, hSt⟩, hlt⟩
    · rintro (⟨⟨ht2, _⟩, hlt⟩ | ⟨⟨_, h0lt, hSt⟩, hlt⟩)
      · refine ⟨?_, hlt⟩; by_cases h0 : T₀ (ω 0).1 ≤ (ω 0).2
        · rwa [resetExitTime_of_eq_natCast ((resetCycleCount_zero_iff T₀ ω).mpr h0),
            Finset.range_zero, Finset.sum_empty, zero_add]
        · rw [hshift_eq hlt (lt_of_not_ge h0), NNReal.coe_add]
          linarith [(resetExitTime T₀ (fun k ↦ ω (k + 1))).coe_nonneg]
      · exact ⟨by rwa [hshift_eq hlt h0lt, NNReal.coe_add], hlt⟩
  have h_meas_eq : P_r S_t = P_r A + P_r B := by
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ hA hB ↦ not_lt.mpr hB.1 hA.1
    rw [← measure_inter_conull hF_conull, h_part,
      measure_union (hAB_disj.mono inter_subset_left inter_subset_left) (hB_meas.inter hF_lt_meas),
      measure_inter_conull hF_conull, measure_inter_conull hF_conull]
  have hA_val : P_r.real A = Real.exp (-r * t) * uncondSurvival P₀ T₀ t := by
    let S₁ : Set Ω₀ := {x | t < (T₀ x : ℝ)}; let S₂ : Set ℝ≥0 := {τ | t < (τ : ℝ)}
    have hS₁ : MeasurableSet S₁ :=
      measurableSet_lt measurable_const (NNReal.continuous_coe.measurable.comp hT)
    have hS₂ : MeasurableSet S₂ :=
      measurableSet_lt measurable_const NNReal.continuous_coe.measurable
    rw [measureReal_def, show A = (fun ω ↦ ω 0) ⁻¹' (S₁ ×ˢ S₂) by ext ω; simp [A, S₁, S₂, and_comm],
      ← Measure.map_apply h0m (hS₁.prod hS₂), map_eval_zero_resetSpace P₀ hr, resetStepMeasure_def,
      Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, mul_comm,
      uncondSurvival_apply]
    congr 1
    have hpre2 : Real.toNNReal ⁻¹' S₂ = Ioi t := by
      ext x; simp only [mem_preimage, mem_ofPred_eq, mem_Ioi, S₂]; by_cases hx : 0 ≤ x
      · rw [Real.coe_toNNReal x hx]
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge hx), NNReal.coe_zero]
        exact ⟨fun h ↦ absurd h (not_lt.mpr ht), fun h ↦ absurd (lt_of_le_of_lt ht h).le hx⟩
    rw [measureReal_def, TauCeti.Probability.nnrealExpMeasure_def,
      Measure.map_apply measurable_real_toNNReal hS₂, hpre2, ← measureReal_def,
      TauCeti.Probability.measureReal_Ioi_expMeasure hr t,
      ite_eq_left_iff.mpr fun h ↦ absurd ht h, neg_mul]
  have hB_val : P_r.real B = r * ∫ τ in (0 : ℝ)..t, Real.exp (-r * τ) * uncondSurvival P₀ T₀ τ *
      uncondSurvival P_r (resetExitTime T₀) (t - τ) := by
    let K : (Ω₀ × ℝ≥0) × (ℕ → Ω₀ × ℝ≥0) → ℝ := fun q ↦
      if (q.1.2 : ℝ) ≤ t ∧ q.1.2 < T₀ q.1.1 ∧
        t < (q.1.2 : ℝ) + (resetExitTime T₀ q.2 : ℝ) then 1 else 0
    have hp₂ : Measurable (fun q : (Ω₀ × ℝ≥0) × (ℕ → Ω₀ × ℝ≥0) ↦ q.1.2) :=
      measurable_snd.comp measurable_fst
    have hK_meas : Measurable K := Measurable.ite
      ((measurableSet_le (NNReal.continuous_coe.measurable.comp hp₂) measurable_const).inter
        ((measurableSet_lt hp₂ (hT.comp (measurable_fst.comp measurable_fst))).inter
          (measurableSet_lt measurable_const ((NNReal.continuous_coe.measurable.comp hp₂).add
            (NNReal.continuous_coe.measurable.comp ((measurable_resetExitTime hT).comp
              measurable_snd)))))) measurable_const measurable_const
    have hK_int : Integrable K ((resetStepMeasure P₀ r).prod P_r) :=
      (integrable_const (1 : ℝ)).mono' hK_meas.aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by dsimp [K]; split_ifs <;> norm_num)
    have h_ind_B : B.indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ K (shift ω) := by
      ext ω; by_cases hω : ω ∈ B
      · rw [indicator_of_mem hω]; dsimp only [K, shift]
        exact (ite_eq_left_iff.mpr fun hn ↦ absurd (show _ from hω) hn).symm
      · rw [indicator_of_notMem hω]; dsimp only [K, shift]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd (show ω ∈ B from h) hω).symm
    have hB_eq_K : P_r.real B = ∫ q, K q ∂((resetStepMeasure P₀ r).prod P_r) := by
      rw [← mul_one (P_r.real B), ← smul_eq_mul, ← integral_indicator_const _ hB_meas, h_ind_B,
        ← integral_map hshift_meas.aemeasurable hK_meas.aestronglyMeasurable,
        map_head_tail_resetSpace P₀ hr]
    have h_inner1 : ∀ p : Ω₀ × ℝ≥0, (∫ ω', K (p, ω') ∂P_r) =
        if (p.2 : ℝ) ≤ t ∧ p.2 < T₀ p.1 then uncondSurvival P_r (resetExitTime T₀) (t - (p.2 : ℝ))
        else 0 := fun p ↦ by
      by_cases hp : (p.2 : ℝ) ≤ t ∧ p.2 < T₀ p.1
      · have h_ind : (fun ω' ↦ K (p, ω')) =
            {ω' | t - (p.2 : ℝ) < (resetExitTime T₀ ω' : ℝ)}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω'; have hiff := (sub_lt_iff_lt_add' (a := t) (b := (p.2 : ℝ))
            (c := (resetExitTime T₀ ω' : ℝ))).symm
          by_cases hlt : t - (p.2 : ℝ) < (resetExitTime T₀ ω' : ℝ)
          · simp [K, hp, hlt, hiff.mpr hlt]
          · simp [K, hp, hlt, hiff.not.mpr hlt]
        have hset : MeasurableSet {ω' : ℕ → Ω₀ × ℝ≥0 | t - (p.2 : ℝ) < (resetExitTime T₀ ω' : ℝ)} :=
          measurableSet_lt measurable_const
            (NNReal.continuous_coe.measurable.comp (measurable_resetExitTime hT))
        rw [h_ind, integral_indicator_const _ hset, smul_eq_mul, mul_one,
          ite_eq_left_iff.mpr fun h ↦ absurd hp h, uncondSurvival_apply]
      · rw [show (fun ω' ↦ K (p, ω')) = fun _ ↦ 0 from
          by ext ω'; dsimp only [K]; exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hp,
          integral_zero]; simp [hp]
    let g : Ω₀ × ℝ≥0 → ℝ := fun p ↦
      if (p.2 : ℝ) ≤ t ∧ p.2 < T₀ p.1 then uncondSurvival P_r (resetExitTime T₀) (t - (p.2 : ℝ))
      else 0
    have hg_int : Integrable g (P₀.prod (TauCeti.Probability.nnrealExpMeasure r)) := by
      rw [← resetStepMeasure_def]
      exact hK_int.integral_prod_left.congr (Eventually.of_forall h_inner1)
    have h_inner2 : ∀ τ : ℝ≥0, (∫ x : Ω₀, g (x, τ) ∂P₀) = if (τ : ℝ) ≤ t then
        uncondSurvival P₀ T₀ (τ : ℝ) * uncondSurvival P_r (resetExitTime T₀) (t - (τ : ℝ))
        else 0 := fun τ ↦ by
      by_cases hτ : (τ : ℝ) ≤ t
      · have h_ind : (fun x ↦ g (x, τ)) = {x | (τ : ℝ) < (T₀ x : ℝ)}.indicator
              (fun _ ↦ uncondSurvival P_r (resetExitTime T₀) (t - (τ : ℝ))) := by
          ext x; by_cases hx : (τ : ℝ) < (T₀ x : ℝ)
          · simp [g, hτ, show τ < T₀ x from hx]
          · simp [g, hτ, show ¬ τ < T₀ x from hx]
        have hset : MeasurableSet {x : Ω₀ | (τ : ℝ) < (T₀ x : ℝ)} :=
          measurableSet_lt measurable_const (NNReal.continuous_coe.measurable.comp hT)
        rw [h_ind, integral_indicator_const _ hset, smul_eq_mul,
          ite_eq_left_iff.mpr fun h ↦ absurd hτ h, uncondSurvival_apply, uncondSurvival_apply]
      · rw [show (fun x ↦ g (x, τ)) = fun _ ↦ 0 from by ext x; simp [g, hτ], integral_zero]
        simp [hτ]
    have hg_meas_τ : Measurable fun τ : ℝ≥0 ↦ if (τ : ℝ) ≤ t then
        uncondSurvival P₀ T₀ (τ : ℝ) * uncondSurvival P_r (resetExitTime T₀) (t - (τ : ℝ)) else 0 :=
      Measurable.ite (measurableSet_le NNReal.continuous_coe.measurable measurable_const)
        (((measurable_uncondSurvival P₀ T₀).comp NNReal.continuous_coe.measurable).mul
          ((measurable_uncondSurvival P_r (resetExitTime T₀)).comp
            (measurable_const.sub NNReal.continuous_coe.measurable))) measurable_const
    rw [hB_eq_K, integral_prod _ hK_int]; simp_rw [h_inner1]
    rw [resetStepMeasure_def, integral_prod_symm _ hg_int]; simp_rw [h_inner2]
    rw [integral_nnrealExpMeasure_eq_integral_Ioi hr hg_meas_τ]
    have hcongr : EqOn (fun τ : ℝ ↦ (r * Real.exp (-(r * τ))) * (if (τ.toNNReal : ℝ) ≤ t then
          uncondSurvival P₀ T₀ (τ.toNNReal : ℝ) *
            uncondSurvival P_r (resetExitTime T₀) (t - (τ.toNNReal : ℝ)) else 0))
        (fun τ : ℝ ↦ r * ((Iic t).indicator (fun τ ↦ Real.exp (-r * τ) * uncondSurvival P₀ T₀ τ *
          uncondSurvival P_r (resetExitTime T₀) (t - τ)) τ)) (Ioi 0) := fun τ hτ ↦ by
      dsimp only; rw [Real.coe_toNNReal τ (mem_Ioi.mp hτ).le]
      by_cases hτt : τ ≤ t <;> simp [hτt, neg_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      setIntegral_indicator measurableSet_Iic, show Ioi (0 : ℝ) ∩ Iic t = Ioc (0 : ℝ) t from rfl,
      ← intervalIntegral.integral_of_le ht]
  rw [uncondSurvival_apply, measureReal_def, h_meas_eq,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def, hA_val, hB_val]

private lemma tendsto_uncondSurvivalLT_add_inv [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (T₀ : Ω₀ → ℝ≥0) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ uncondSurvivalLT P₀ T₀ (r + 1 / ((n : ℝ) + 1))) atTop
      (nhds (uncondSurvivalLT P₀ T₀ r)) := by
  have h_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * t) * uncondSurvival P₀ T₀ t)
      (volume.restrict (Ioi 0)) := fun _ ↦
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (measurable_uncondSurvival P₀ T₀).aestronglyMeasurable
  have hbound : IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t) * 1) (Ioi 0) := by
    simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 hr
  have h_le : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖Real.exp (-(r + 1 / ((n : ℝ) + 1)) * t) * uncondSurvival P₀ T₀ t‖ ≤
        Real.exp (-r * t) * 1 := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (uncondSurvival_nonneg P₀ T₀ t)]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (uncondSurvival_le_one P₀ T₀ t)
      (uncondSurvival_nonneg P₀ T₀ t) (Real.exp_pos _).le
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le; have hinv : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    nlinarith
  have h_lim : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun n : ℕ ↦ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * t) * uncondSurvival P₀ T₀ t)
        atTop (nhds (Real.exp (-r * t) * uncondSurvival P₀ T₀ t)) := by
    filter_upwards with t
    have hadd : Tendsto (fun n : ℕ ↦ -(r + 1 / ((n : ℝ) + 1)) * t) atTop (nhds (-r * t)) := by
      simpa using ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).neg).mul_const t
    exact (Real.continuous_exp.continuousAt.tendsto.comp hadd).mul_const _
  simpa [uncondSurvivalLT_apply, LaplaceTransform.realLaplaceTransform_def] using
    tendsto_integral_of_dominated_convergence _ h_meas hbound h_le h_lim

/-- Survival Laplace transform under resetting:
`\widetilde{Q}_r(s) = \widetilde{Q}_0(r + s) / (1 - r \widetilde{Q}_0(r + s))` for `s ≥ 0`. -/
theorem uncondSurvivalLT_reset [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    uncondSurvivalLT (resetSpaceMeasure P₀ r) (resetExitTime T₀) s =
      uncondSurvivalLT P₀ T₀ (r + s) / (1 - r * uncondSurvivalLT P₀ T₀ (r + s)) := by
  have : IsProbabilityMeasure (resetSpaceMeasure P₀ r) :=
    isProbabilityMeasure_resetSpaceMeasure P₀ hr
  have h_pos : ∀ {u : ℝ}, 0 < u →
      uncondSurvivalLT (resetSpaceMeasure P₀ r) (resetExitTime T₀) u =
        uncondSurvivalLT P₀ T₀ (r + u) / (1 - r * uncondSurvivalLT P₀ T₀ (r + u)) := fun {u} hu ↦ by
    rw [uncondSurvivalLT_eq (resetSpaceMeasure P₀ r) (measurable_resetExitTime hT) hu,
      uncondFPTLaplace_reset P₀ hT hr hu.le,
      uncondFPTLaplace_eq_one_sub_mul_uncondSurvivalLT P₀ hT (add_pos hr hu)]
    have hden := (one_sub_mul_uncondSurvivalLT_pos P₀ hT hr hu.le).ne'
    field_simp [hu.ne', hden]; ring
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · let P_r := resetSpaceMeasure P₀ r; let T_r := resetExitTime T₀
    let Q_r := uncondSurvival P_r T_r; let sSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let fSeq : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ ENNReal.ofReal (Real.exp (-sSeq n * t) * Q_r t)
    have hf_meas : ∀ n, AEMeasurable (fSeq n) (volume.restrict (Ioi 0)) := fun n ↦
      ((Continuous.measurable (by fun_prop : Continuous fun t ↦ Real.exp (-sSeq n * t))).mul
        (measurable_uncondSurvival P_r T_r)).ennreal_ofReal.aemeasurable
    have hf_mono : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), Monotone fun n ↦ fSeq n t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht m n hmn
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
        (uncondSurvival_nonneg P_r T_r t))
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (one_div_le_one_div_of_le (by positivity) (by gcongr))) (mem_Ioi.mp ht).le)
    have hf_lim : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        Tendsto (fun n ↦ fSeq n t) atTop (nhds (ENNReal.ofReal (Q_r t))) := by
      filter_upwards with t
      have h1 : Tendsto (fun n : ℕ ↦ -sSeq n * t) atTop (nhds 0) := by
        simpa [sSeq] using (tendsto_one_div_add_atTop_nhds_zero_nat.neg).mul_const t
      have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-sSeq n * t)) atTop (nhds 1) :=
        Real.exp_zero ▸ Real.continuous_exp.continuousAt.tendsto.comp h1
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa using h2.mul_const (Q_r t))
    have hmct := lintegral_tendsto_of_tendsto_of_monotone hf_meas hf_mono hf_lim
    have hval : ∀ n : ℕ, (∫⁻ t in Ioi (0 : ℝ), fSeq n t) =
        ENNReal.ofReal (uncondSurvivalLT P₀ T₀ (r + sSeq n) /
          (1 - r * uncondSurvivalLT P₀ T₀ (r + sSeq n))) := fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_neg_mul_uncondSurvival P_r T_r (by positivity))
        (Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le
          (uncondSurvival_nonneg P_r T_r t)),
        ← LaplaceTransform.realLaplaceTransform_def, ← uncondSurvivalLT_apply,
        h_pos (by positivity)]
    have hden0 := one_sub_mul_uncondSurvivalLT_pos P₀ hT hr le_rfl
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        uncondSurvivalLT P₀ T₀ (r + sSeq n) / (1 - r * uncondSurvivalLT P₀ T₀ (r + sSeq n))) atTop
        (nhds (uncondSurvivalLT P₀ T₀ r / (1 - r * uncondSurvivalLT P₀ T₀ r))) := by
      have hQ := tendsto_uncondSurvivalLT_add_inv P₀ T₀ hr
      exact hQ.div (tendsto_const_nhds.sub (tendsto_const_nhds.mul hQ)) (by simpa using hden0.ne')
    have h_lint_eq : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Q_r t)) =
        ENNReal.ofReal (uncondSurvivalLT P₀ T₀ r / (1 - r * uncondSurvivalLT P₀ T₀ r)) := by
      simp_rw [hval] at hmct
      exact tendsto_nhds_unique hmct (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_rhs)
    have hQr_int : IntegrableOn Q_r (Ioi 0) := by
      refine ⟨(measurable_uncondSurvival P_r T_r).aestronglyMeasurable, ?_⟩
      change (∫⁻ t in Ioi (0 : ℝ), ‖Q_r t‖ₑ) < ⊤
      rw [lintegral_congr fun t ↦ Real.eNorm_of_nonneg (uncondSurvival_nonneg P_r T_r t), h_lint_eq]
      exact ENNReal.ofReal_lt_top
    have h_final := ofReal_integral_eq_lintegral_ofReal hQr_int
      (Eventually.of_forall fun t ↦ uncondSurvival_nonneg P_r T_r t)
    rw [h_lint_eq] at h_final
    have h_int_eq : (∫ t in Ioi (0 : ℝ), Q_r t) =
        uncondSurvivalLT P₀ T₀ r / (1 - r * uncondSurvivalLT P₀ T₀ r) :=
      (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        uncondSurvival_nonneg P_r T_r _)
          (div_nonneg (uncondSurvivalLT_nonneg P₀ T₀ r) (by simpa using hden0.le))).mp h_final
    simpa [uncondSurvivalLT_apply, LaplaceTransform.realLaplaceTransform_def, Q_r, P_r, T_r,
      add_zero] using h_int_eq
  · exact h_pos hs_pos

end ResettingSpace

section DensityVolterraBridge

open LaplaceTransform

/-- Density-level Volterra Laplace bridge (Eqs. `(3)` and `(4)`): if `J_r^\sigma, J_0^\sigma,
Q_r : ℝ → ℝ` satisfy Eq. `(3)` on `(0, ∞)` with exponential integrability at `r + s` and `s`,
then `\mathcal{L}_{\mathbb{R}}\{J_r^\sigma\}(s) = \mathcal{L}_{\mathbb{R}}\{J_0^\sigma\}(r + s)
(1 + r \mathcal{L}_{\mathbb{R}}\{Q_r\}(s))`. -/
theorem currentDensity_renewal_laplace {J₀ Jᵣ Qᵣ : ℝ → ℝ} {r s : ℝ}
    (hJ₀_meas : AEStronglyMeasurable J₀ (volume.restrict (Ioi 0)))
    (hQᵣ_meas : AEStronglyMeasurable Qᵣ (volume.restrict (Ioi 0)))
    (hJ₀_int : IntegrableOn (fun t ↦ Real.exp (-(r + s) * t) * J₀ t) (Ioi 0))
    (hQᵣ_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * Qᵣ t) (Ioi 0))
    (h_renewal : ∀ t > (0 : ℝ),
      Jᵣ t = Real.exp (-r * t) * J₀ t +
        r * ∫ τ in (0 : ℝ)..t, Real.exp (-r * τ) * J₀ τ * Qᵣ (t - τ)) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * Jᵣ t) (Ioi 0) ∧
      realLaplaceTransform Jᵣ s =
        realLaplaceTransform J₀ (r + s) * (1 + r * realLaplaceTransform Qᵣ s) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * J₀ t
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hJ₀_meas
  have hf_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) :=
    hJ₀_int.congr_fun (fun t _ ↦ by dsimp [f]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring)
      measurableSet_Ioi
  obtain ⟨hconv_int, hconv_eq⟩ :=
    realLaplaceTransform_posConvolution hf_meas hQᵣ_meas hf_int hQᵣ_int
  have h_eqOn : EqOn Jᵣ (f + fun t ↦ r *
      MeasureTheory.posConvolution f Qᵣ (ContinuousLinearMap.mul ℝ ℝ) volume t) (Ioi 0) :=
    fun t ht ↦ by dsimp [Pi.add_apply, f]; rw [h_renewal t (mem_Ioi.mp ht),
      posConvolution_mul_apply_of_pos f Qᵣ (mem_Ioi.mp ht)]
  have hconv_r_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * (r *
      MeasureTheory.posConvolution f Qᵣ (ContinuousLinearMap.mul ℝ ℝ) volume t)) (Ioi 0) :=
    (hconv_int.const_mul r).congr (Eventually.of_forall fun t ↦ by dsimp only; ring)
  have hJr_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * Jᵣ t) (Ioi 0) :=
    (hf_int.add hconv_r_int).congr_fun (fun t ht ↦ by rw [h_eqOn ht]; dsimp [Pi.add_apply]; ring)
      measurableSet_Ioi
  refine ⟨hJr_int, ?_⟩
  rw [realLaplaceTransform_congr h_eqOn s, realLaplaceTransform_add hf_int hconv_r_int,
    realLaplaceTransform_const_mul, hconv_eq,
    show realLaplaceTransform f s = realLaplaceTransform J₀ (r + s) from by
      rw [realLaplaceTransform_def, realLaplaceTransform_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
        by dsimp [f]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]
  ring

/-- Combined density-level Eq. `(4)` via `currentDensity_renewal_laplace`. -/
theorem currentDensity_renewal_laplace_eq {J₀ Jᵣ Q₀ Qᵣ : ℝ → ℝ} {r s : ℝ}
    (hJ₀_meas : AEStronglyMeasurable J₀ (volume.restrict (Ioi 0)))
    (hQᵣ_meas : AEStronglyMeasurable Qᵣ (volume.restrict (Ioi 0)))
    (hJ₀_int : IntegrableOn (fun t ↦ Real.exp (-(r + s) * t) * J₀ t) (Ioi 0))
    (hQᵣ_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * Qᵣ t) (Ioi 0))
    (h_renewal : ∀ t > (0 : ℝ),
      Jᵣ t = Real.exp (-r * t) * J₀ t +
        r * ∫ τ in (0 : ℝ)..t, Real.exp (-r * τ) * J₀ τ * Qᵣ (t - τ))
    (hQ_eq : realLaplaceTransform Qᵣ s =
      realLaplaceTransform Q₀ (r + s) / (1 - r * realLaplaceTransform Q₀ (r + s)))
    (hden : 1 - r * realLaplaceTransform Q₀ (r + s) ≠ 0) :
    realLaplaceTransform Jᵣ s =
      realLaplaceTransform J₀ (r + s) / (1 - r * realLaplaceTransform Q₀ (r + s)) := by
  rw [(currentDensity_renewal_laplace hJ₀_meas hQᵣ_meas hJ₀_int hQᵣ_int h_renewal).2, hQ_eq]
  field_simp [hden]; ring

end DensityVolterraBridge

section Witness

/-- Non-vacuity witness for the canonical resetting process on `Ω₀ = Bool` with asymmetric
first-passage times `T₀(false) = 1`, `T₀(true) = 2`, `P₀ = (1/2) δ_false + (1/2) δ_true`, and
resetting rate `r = 1`, verifying Eq. `(9)` and Eq. `(4)` concretely. -/
theorem exists_resettingProcess_witness :
    ∃ (P₀ : Measure Bool) (_ : IsProbabilityMeasure P₀) (T₀ : Bool → ℝ≥0) (O₀ : Bool → Bool),
      Measurable T₀ ∧ Measurable O₀ ∧
      exitProb P₀ O₀ true = 1 / 2 ∧ exitProb P₀ O₀ false = 1 / 2 ∧
      exitProb (resetSpaceMeasure P₀ 1) (resetExitOutcome T₀ O₀) true =
        Real.exp (-2) / (Real.exp (-1) + Real.exp (-2)) ∧
      currentLaplace (resetSpaceMeasure P₀ 1) (resetExitTime T₀)
          (resetExitOutcome T₀ O₀) true 1 =
        (Real.exp (-4) / 2) / (1 - (2 - Real.exp (-2) - Real.exp (-4)) / 4) := by
  let P₀ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by
    simp only [P₀, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      mem_univ, indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, ENNReal.add_halves]⟩
  have hInt : ∀ f : Bool → ℝ, ∫ b, f b ∂P₀ = (f false + f true) / 2 := fun f ↦ by
    dsimp only [P₀]
    rw [integral_add_measure ((Integrable.of_finite).smul_measure (by simp))
      ((Integrable.of_finite).smul_measure (by simp)), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
      show ((1 / 2 : ℝ≥0∞) : ℝ≥0∞).toReal = 1 / 2 by simp]; ring
  let T₀ : Bool → ℝ≥0 := fun b ↦ if b then 2 else 1; let O₀ : Bool → Bool := id
  refine ⟨P₀, hP₀, T₀, O₀, .of_discrete, measurable_id, ?_, ?_, ?_, ?_⟩
  · rw [exitProb_apply, show {ω : Bool | O₀ ω = true} = {true} by ext b; simp [O₀], measureReal_def]
    simp [P₀]
  · rw [exitProb_apply, show {ω : Bool | O₀ ω = false} = {false} by ext b; simp [O₀],
      measureReal_def]; simp [P₀]
  · have hJtrue : currentLaplace P₀ T₀ O₀ true 1 = Real.exp (-2) / 2 := by
      rw [currentLaplace_apply, show {ω : Bool | O₀ ω = true} = {true} by ext b; simp [O₀],
        ← integral_indicator (MeasurableSet.singleton true), hInt]; simp [T₀]
    have hT1 : uncondFPTLaplace P₀ T₀ 1 = (Real.exp (-1) + Real.exp (-2)) / 2 := by
      rw [uncondFPTLaplace_apply, hInt]; simp [T₀]
    rw [exitProb_reset_eq P₀ .of_discrete measurable_id true one_pos,
      ← currentLaplace_eq_exitProb_mul_condFPTLaplace P₀ .of_discrete O₀ true zero_le_one,
      hJtrue, hT1]
    field_simp [(add_pos (Real.exp_pos (-1)) (Real.exp_pos (-2))).ne']
  · have hJtrue2 : currentLaplace P₀ T₀ O₀ true 2 = Real.exp (-4) / 2 := by
      rw [currentLaplace_apply, show {ω : Bool | O₀ ω = true} = {true} by ext b; simp [O₀],
        ← integral_indicator (MeasurableSet.singleton true), hInt]; simp [T₀]; norm_num
    have hT2 : uncondFPTLaplace P₀ T₀ 2 = (Real.exp (-2) + Real.exp (-4)) / 2 := by
      rw [uncondFPTLaplace_apply, hInt]; simp [T₀]; norm_num
    have hQ2 : uncondSurvivalLT P₀ T₀ (1 + 1) = (2 - Real.exp (-2) - Real.exp (-4)) / 4 := by
      rw [show (1 : ℝ) + 1 = 2 by norm_num, uncondSurvivalLT_eq P₀ .of_discrete two_pos, hT2]; ring
    rw [currentLaplace_reset P₀ .of_discrete measurable_id true one_pos zero_le_one,
      show (1 : ℝ) + 1 = 2 by norm_num, hJtrue2, ← show (1 : ℝ) + 1 = 2 by norm_num, hQ2, one_mul]
    ring

end Witness

end Papers.arxiv_2502_09127
