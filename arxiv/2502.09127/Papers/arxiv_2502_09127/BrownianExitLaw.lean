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
# Two-Sided Brownian Exit Law, Splitting Probabilities, and Moments

Probabilistic foundations of Appendix C (Eqs. `(C2)`--`(C7)`) of Pal, Dagdug, Ghosh, Boyer,
and Pal (`arXiv:2502.09127v2`) for one-dimensional Brownian diffusion `X_t = x₀ + √(2 D) W_t` in
an absorbing interval `[0, l]`:

* `diffusedPath`, `upperExitTime`, `lowerExitTime`, `intervalExitTime`,
  `intervalExitTimeNNReal`, `intervalExitOutcome` and stopping-time / measurability /
  almost-sure finiteness (`prob_intervalExitTime_lt_top`).
* `probReal_intervalExitOutcome_right`, `probReal_intervalExitOutcome_left`: exact splitting
  probabilities `x₀ / l` and `1 - x₀ / l` (Appendix C).
* `integral_exp_neg_mul_intervalExitTime_right`, `integral_exp_neg_mul_intervalExitTime_left`,
  `integral_cond_right_exp_neg_mul_intervalExitTime`,
  `integral_cond_left_exp_neg_mul_intervalExitTime`, `integral_exp_neg_mul_intervalExitTime`:
  current, conditional, and unconditional Laplace transforms (`Eqs. (C2)`--`(C4)`).
* `integrable_*`, `integral_*`, `cv_*`, `cond_*`: moment integrability (up to 3rd order),
  1st/2nd moments, and coefficients of variation (`Eqs. (C5)`--`(C7)`).
* `exists_gluedWiener_intervalExit_witness`: concrete Wiener witness on `stdWienerInfinitePi`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2502_09127

open scoped Papers.arxiv_2502_09127

/-! ## 2. Optional Sampling, Splitting Probabilities, and Laplace Transforms -/

section OptionalSamplingAndLaplace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma ae_intervalExitTime_lt_top (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    ∀ᵐ ω ∂P, intervalExitTime D l x₀ W ω < ⊤ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (mem_ae_iff_prob_eq_one (measurableSet_lt (measurable_intervalExitTime D l x₀
    (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont) measurable_const)).mpr
    (prob_intervalExitTime_lt_top hW hcont h0 hD hx₀)

/-- Measurability of `ω ↦ exp (-s * T_exit ω)` for an `ℝ≥0`-valued random time. -/
theorem measurable_exp_neg_mul_nnreal {T_exit : Ω → ℝ≥0} (hT : Measurable T_exit) (s : ℝ) :
    Measurable (fun ω ↦ Real.exp (-s * (T_exit ω : ℝ))) :=
  (Continuous.measurable (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-s * x))).comp
    (NNReal.continuous_coe.measurable.comp hT)

/-- Integrability of `ω ↦ exp (-s * T_exit ω)` on a finite measure space for `s ≥ 0`. -/
theorem integrable_exp_neg_mul_nnreal {μ : Measure Ω} [IsFiniteMeasure μ]
    {T_exit : Ω → ℝ≥0} (hT : Measurable T_exit) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ Real.exp (-s * (T_exit ω : ℝ))) μ := by
  refine Integrable.of_bound (measurable_exp_neg_mul_nnreal hT s).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (T_exit ω).coe_nonneg

private lemma integral_stoppedValue_min_const [IsProbabilityMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hM_cont : ∀ ω, Continuous (M · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0)
    (bound : Ω → ℝ) (hbound_int : Integrable bound P)
    (hbound_le : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖M t ω‖ ≤ bound ω) :
    AEStronglyMeasurable (stoppedValue M (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0))) P ∧
      ∫ ω, stoppedValue M (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω ∂P = ∫ ω, M T ω ∂P := by
  let σn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (TauCeti.dyadicCeilTime n (τ ω)) (T : WithTop ℝ≥0)
  have hσn_st : ∀ n, IsStoppingTime ℱ (σn n) := fun n ↦
    (hτ.dyadicCeilTime n).min (isStoppingTime_const ℱ T)
  have hσn_cnt : ∀ n, (range (σn n)).Countable := fun n ↦
    (TauCeti.countable_range_dyadicCeilTime τ n).range_min
      ((countable_singleton _).mono range_const_subset)
  have hσn_le : ∀ n ω, σn n ω ≤ T := fun n ω ↦ min_le_right _ _
  have hint_n : ∀ n, Integrable (stoppedValue M (σn n)) P := fun n ↦
    hM.integrable_stoppedValue_of_countable_range (hσn_st n) (hσn_cnt n) (hσn_le n)
  have hexp_n : ∀ n, ∫ ω, stoppedValue M (σn n) ω ∂P = ∫ ω, M T ω ∂P := fun n ↦ by
    rw [integral_congr_ae
      (hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hσn_st n) (hσn_le n)
        (hσn_cnt n)),
      integral_condExp]
  have hdom : ∀ n, ∀ᵐ ω ∂P, ‖stoppedValue M (σn n) ω‖ ≤ bound ω := fun n ↦ by
    filter_upwards [hbound_le] with ω hω
    have hle_T : (σn n ω).untopA ≤ T := by
      cases hval : σn n ω with
      | top => exact False.elim (WithTop.not_top_le_coe T (hval ▸ hσn_le n ω))
      | coe u => simpa using WithTop.coe_le_coe.mp (hval ▸ hσn_le n ω)
    exact hω (σn n ω).untopA hle_T
  have hlim_pt : ∀ ω, Tendsto (fun n ↦ stoppedValue M (σn n) ω)
      atTop (𝓝 (stoppedValue M (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω)) := fun ω ↦ by
    simpa only [stoppedProcess_eq_stoppedValue_apply, min_comm (T : WithTop ℝ≥0), σn] using
      TauCeti.tendsto_stoppedProcess_dyadicCeilTime M τ T ω
        (hM_cont ω).continuousAt.continuousWithinAt
  have haesm := aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hint_n n).aestronglyMeasurable)
    (Eventually.of_forall hlim_pt)
  have hlim_int := tendsto_integral_of_dominated_convergence bound
    (fun n ↦ (hint_n n).aestronglyMeasurable) hbound_int hdom (Eventually.of_forall hlim_pt)
  simp_rw [hexp_n] at hlim_int
  exact ⟨haesm, tendsto_nhds_unique hlim_int tendsto_const_nhds⟩

private lemma exists_sup_expMartingale_bound (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (θ : ℝ) (T : ℝ≥0) :
    ∃ bound : Ω → ℝ, Integrable bound P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, exponentialMartingale θ W t ω ≤ bound ω ∧ 0 ≤ bound ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let supM : Ω → ℝ≥0∞ := fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ W t ω)
  have hlt_top : ∫⁻ ω, supM ω ∂P < ∞ :=
    hW.lintegral_iSup_exponentialMartingale_lt_top
      (Eventually.of_forall fun ω t _ ↦ (hcont ω).continuousAt.continuousWithinAt) θ
  have hmeas_sup : AEMeasurable supM P :=
    aemeasurable_iSup_le_ofReal (fun t ↦ (hW.integrable_exponentialMartingale θ t).aemeasurable)
      (Eventually.of_forall fun ω t _ ↦ by
        simp_rw [exponentialMartingale_def]
        exact ((((hcont ω).continuousAt.continuousWithinAt).const_mul θ).sub
          (((NNReal.continuous_coe.const_mul (θ ^ 2)).div_const 2).continuousWithinAt)).rexp)
  refine ⟨fun ω ↦ (supM ω).toReal, integrable_toReal_of_lintegral_ne_top hmeas_sup hlt_top.ne, ?_⟩
  filter_upwards [(ae_lt_top' hmeas_sup hlt_top.ne).mono fun _ h ↦ h.ne] with ω hfin t ht
  have hmono := ENNReal.toReal_mono hfin
    (le_iSup₂ (f := fun u _ ↦ ENNReal.ofReal (exponentialMartingale θ W u ω)) t ht)
  rw [ENNReal.toReal_ofReal (exponentialMartingale_pos θ W t ω).le] at hmono
  exact ⟨hmono, ENNReal.toReal_nonneg⟩

private lemma stopped_atTop_of_bound [IsProbabilityMeasure P]
    {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} (hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤)
    (C c : ℝ)
    (hstep : ∀ N : ℕ,
      AEStronglyMeasurable (stoppedValue Y (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0))) P ∧
      ∫ ω, stoppedValue Y (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω ∂P = c)
    (hdom : ∀ N : ℕ, ∀ ω,
      ‖stoppedValue Y (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω‖ ≤ C) :
    Integrable (fun ω ↦ Y ((τ ω).untopD 0) ω) P ∧ ∫ ω, Y ((τ ω).untopD 0) ω ∂P = c := by
  let fn : ℕ → Ω → ℝ := fun N ω ↦
    stoppedValue Y (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω
  have hfn_lim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ fn N ω) atTop (𝓝 (Y ((τ ω).untopD 0) ω)) := by
    filter_upwards [hτ_fin] with ω hfin
    cases hτ_val : τ ω with
    | top => exact False.elim (hfin.ne hτ_val)
    | coe u =>
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈(u : ℝ)⌉₊) fun N hN ↦ ?_
      have huN : u ≤ (N : ℝ≥0) :=
        NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (by exact_mod_cast hN))
      have huntopA : (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA = u := by
        rw [hτ_val, min_eq_left (WithTop.coe_le_coe.mpr huN)]; rfl
      exact congrArg (fun t ↦ Y t ω) huntopA
  have haesm := aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ (hstep N).1) hfn_lim
  have hint_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun N ↦ (hstep N).1) (integrable_const C) (fun N ↦ Eventually.of_forall (hdom N)) hfn_lim
  simp_rw [(fun N ↦ (hstep N).2)] at hint_lim
  have hint : Integrable (fun ω ↦ Y ((τ ω).untopD 0) ω) P :=
    Integrable.of_bound haesm C (hfn_lim.mp (Eventually.of_forall fun ω hlim ↦
      le_of_tendsto (continuous_norm.tendsto _ |>.comp hlim)
        (Eventually.of_forall fun N ↦ hdom N ω)))
  exact ⟨hint, tendsto_nhds_unique hint_lim tendsto_const_nhds⟩

private lemma abs_W_le_of_le_intervalExitTime {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l)
    {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0)
    {u : ℝ≥0} (hu : (u : WithTop ℝ≥0) ≤ intervalExitTime D l x₀ W ω) :
    |W u ω| ≤ l / Real.sqrt (2 * D) := by
  have hsqrt_pos : 0 < Real.sqrt (2 * D) := Real.sqrt_pos.mpr (by positivity)
  have hX_le := diffusedPath_le_of_le_intervalExitTime D l x₀ hcont h0 hx₀.2.le hu
  have hX_ge := nonneg_diffusedPath_of_le_intervalExitTime D l x₀ hcont h0 hx₀.1.le hu
  rw [diffusedPath_apply] at hX_le hX_ge
  rw [abs_le]
  exact ⟨by rw [← neg_div, div_le_iff₀ hsqrt_pos]; linarith [hx₀.1, hx₀.2],
    by rw [le_div_iff₀ hsqrt_pos]; linarith [hx₀.1, hx₀.2]⟩

private lemma untopA_min_coe_le {τ : Ω → WithTop ℝ≥0} (N : ℕ) (ω : Ω) :
    ((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA : WithTop ℝ≥0) ≤ τ ω := by
  cases hval : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) with
  | top => exact False.elim (WithTop.not_top_le_coe (N : ℝ≥0) (hval ▸ min_le_right _ _))
  | coe v =>
    have hv : (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA = v := by rw [hval]; rfl
    change (v : WithTop ℝ≥0) ≤ τ ω
    exact hval ▸ min_le_left _ _

private lemma integral_W_stopped (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Integrable (fun ω ↦ W (intervalExitTimeNNReal D l x₀ W ω) ω) P ∧
      ∫ ω, W (intervalExitTimeNNReal D l x₀ W ω) ω ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := intervalExitTime D l x₀ W
  simp_rw [intervalExitTimeNNReal_apply]
  refine stopped_atTop_of_bound (ae_intervalExitTime_lt_top hW hcont h0 hD hx₀)
    (l / Real.sqrt (2 * D)) 0 (fun N ↦ ?_) (fun N ω ↦ ?_)
  · obtain ⟨b1, hb1_int, hb1_le⟩ := exists_sup_expMartingale_bound hW hcont 1 (N : ℝ≥0)
    obtain ⟨bm, hbm_int, hbm_le⟩ := exists_sup_expMartingale_bound hW hcont (-1) (N : ℝ≥0)
    let bound : Ω → ℝ := fun ω ↦ b1 ω + bm ω + (N : ℝ) / 2
    have hbound_le : ∀ᵐ ω ∂P, ∀ t ≤ (N : ℝ≥0), ‖W t ω‖ ≤ bound ω := by
      filter_upwards [hb1_le, hbm_le] with ω h1 hm t ht
      have ht_le : (t : ℝ) ≤ (N : ℝ) := NNReal.coe_le_coe.mpr ht
      have hexp1 : 1 * W t ω - 1 ^ 2 * (t : ℝ) / 2 + 1 ≤ exponentialMartingale 1 W t ω := by
        rw [exponentialMartingale_def]; exact Real.add_one_le_exp _
      have hexpm : (-1) * W t ω - (-1) ^ 2 * (t : ℝ) / 2 + 1 ≤
          exponentialMartingale (-1) W t ω := by
        rw [exponentialMartingale_def]; exact Real.add_one_le_exp _
      have h1' := (h1 t ht).1; have hb1_nn := (h1 t ht).2
      have hm' := (hm t ht).1; have hbm_nn := (hm t ht).2
      dsimp [bound]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hstep := integral_stoppedValue_min_const hW.martingale hcont
      (isStoppingTime_intervalExitTime D l x₀ hW.adapted hcont) (N : ℝ≥0)
      bound ((hb1_int.add hbm_int).add (integrable_const _)) hbound_le
    rwa [hW.toIsPreBrownianReal.integral_eval (N : ℝ≥0)] at hstep
  · change ‖W ((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA) ω‖ ≤ l / Real.sqrt (2 * D)
    rw [Real.norm_eq_abs]
    exact abs_W_le_of_le_intervalExitTime hD hx₀ (hcont ω) (h0 ω) (untopA_min_coe_le N ω)

private lemma integral_exponentialMartingale_stopped (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) (θ : ℝ) :
    Integrable (fun ω ↦ exponentialMartingale θ W (intervalExitTimeNNReal D l x₀ W ω) ω) P ∧
      ∫ ω, exponentialMartingale θ W (intervalExitTimeNNReal D l x₀ W ω) ω ∂P = 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := intervalExitTime D l x₀ W
  have hM_cont : ∀ ω, Continuous (exponentialMartingale θ W · ω) := fun ω ↦ by
    simp_rw [exponentialMartingale_def]
    exact ((continuous_const.mul (hcont ω)).sub
      ((continuous_const.mul NNReal.continuous_coe).div_const 2)).rexp
  let C : ℝ := Real.exp (|θ| * l / Real.sqrt (2 * D))
  simp_rw [intervalExitTimeNNReal_apply]
  refine stopped_atTop_of_bound (ae_intervalExitTime_lt_top hW hcont h0 hD hx₀) C 1
    (fun N ↦ ?_) (fun N ω ↦ ?_)
  · obtain ⟨b, hb_int, hb_le⟩ := exists_sup_expMartingale_bound hW hcont θ (N : ℝ≥0)
    have hstep := integral_stoppedValue_min_const (hW.martingale_exponentialMartingale θ)
      hM_cont (isStoppingTime_intervalExitTime D l x₀ hW.adapted hcont) (N : ℝ≥0) b hb_int
      (hb_le.mono fun ω hω t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (exponentialMartingale_pos θ W t ω)]; exact (hω t ht).1)
    rwa [hW.integral_exponentialMartingale θ (N : ℝ≥0)] at hstep
  · let u : ℝ≥0 := (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA
    have hW_abs := abs_W_le_of_le_intervalExitTime hD hx₀ (hcont ω) (h0 ω) (untopA_min_coe_le N ω)
    change ‖exponentialMartingale θ W u ω‖ ≤ C
    rw [Real.norm_eq_abs, abs_of_pos (exponentialMartingale_pos θ W u ω), exponentialMartingale_def,
      Real.exp_le_exp]
    have h1 : θ * W u ω ≤ |θ| * (l / Real.sqrt (2 * D)) :=
      (le_abs_self _).trans ((abs_mul θ (W u ω)).le.trans
        (mul_le_mul_of_nonneg_left hW_abs (abs_nonneg θ)))
    have h2 : 0 ≤ θ ^ 2 * (u : ℝ) / 2 := by positivity
    linarith [show |θ| * (l / Real.sqrt (2 * D)) = |θ| * l / Real.sqrt (2 * D) by ring]

/-- Exact right-boundary splitting probability `P.real {outcome = right} = x₀ / l`
(Appendix C). -/
theorem probReal_intervalExitOutcome_right (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    P.real {ω | intervalExitOutcome D l x₀ W ω = ExitSide.right} = x₀ / l := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hsqrt_pos : 0 < Real.sqrt (2 * D) := Real.sqrt_pos.mpr (by positivity)
  let E_pos : Set Ω := {ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}
  have hE_pos_meas : MeasurableSet E_pos := measurableSet_intervalExitOutcome_eq D l x₀
    (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont ExitSide.right
  obtain ⟨hint, hint_eq⟩ := integral_W_stopped hW hcont h0 hD hx₀
  let cR : ℝ := (l - x₀) / Real.sqrt (2 * D)
  let cL : ℝ := -x₀ / Real.sqrt (2 * D)
  have hae : (fun ω ↦ W (intervalExitTimeNNReal D l x₀ W ω) ω) =ᵐ[P]
      fun ω ↦ if ω ∈ E_pos then cR else cL := by
    filter_upwards [ae_intervalExitTime_lt_top hW hcont h0 hD hx₀] with ω hfin
    rcases diffusedPath_exit_cases (hcont ω) (h0 ω) hx₀ hfin with ⟨hO, hX⟩ | ⟨hO, hX⟩
    · have hmem : ω ∈ E_pos := hO
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, diffusedPath_apply] at *
      dsimp [cR]; field_simp [hsqrt_pos.ne']; linarith
    · have hnot : ω ∉ E_pos := fun h ↦ absurd (hO.symm.trans h) (by decide)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, diffusedPath_apply] at *
      dsimp [cL]; field_simp [hsqrt_pos.ne']; linarith
  have hint_ite : ∫ ω, (if ω ∈ E_pos then cR else cL) ∂P =
      cR * P.real E_pos + cL * P.real E_posᶜ := by
    rw [← integral_add_compl hE_pos_meas (hint.congr hae),
      setIntegral_congr_fun hE_pos_meas fun _ hω ↦ ite_eq_left_iff.mpr fun h ↦ absurd hω h,
      setIntegral_congr_fun hE_pos_meas.compl fun _ hω ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hω,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_comm cR, mul_comm cL]
  have hlin : cR * P.real E_pos + cL * P.real E_posᶜ = 0 := by
    rw [← hint_ite, ← integral_congr_ae hae, hint_eq]
  have hcalc : P.real E_pos * (l / Real.sqrt (2 * D)) = x₀ / Real.sqrt (2 * D) := by
    dsimp [cR, cL] at hlin
    linear_combination hlin + (x₀ / Real.sqrt (2 * D)) * probReal_add_probReal_compl (μ :=
      P) hE_pos_meas
  rw [eq_div_iff_mul_eq hl_pos.ne',
    eq_div_of_mul_eq (div_ne_zero hl_pos.ne' hsqrt_pos.ne') hcalc]
  field_simp [hl_pos.ne', hsqrt_pos.ne']

/-- Exact left-boundary splitting probability `P.real {outcome = left} = 1 - x₀ / l`
(Appendix C). -/
theorem probReal_intervalExitOutcome_left (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    P.real {ω | intervalExitOutcome D l x₀ W ω = ExitSide.left} = 1 - x₀ / l := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let E_pos : Set Ω := {ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}
  have hE_pos_meas : MeasurableSet E_pos := measurableSet_intervalExitOutcome_eq D l x₀
    (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont ExitSide.right
  have hcompl : {ω | intervalExitOutcome D l x₀ W ω = ExitSide.left} = E_posᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff, E_pos]
    cases intervalExitOutcome D l x₀ W ω <;> decide
  rw [hcompl]
  linarith [probReal_add_probReal_compl hE_pos_meas (μ := P),
    probReal_intervalExitOutcome_right hW hcont h0 hD hx₀]

private lemma current_laplace_values (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ s : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) (hs : 0 < s) :
    (∫ ω in {ω | intervalExitOutcome D l x₀ W ω = ExitSide.right},
      Real.exp (-s * (intervalExitTimeNNReal D l x₀ W ω : ℝ)) ∂P) =
      fpRightCurrentLaplace D l x₀ s ∧
    (∫ ω in {ω | intervalExitOutcome D l x₀ W ω = ExitSide.left},
      Real.exp (-s * (intervalExitTimeNNReal D l x₀ W ω : ℝ)) ∂P) =
      fpLeftCurrentLaplace D l x₀ s := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  let E_pos : Set Ω := {ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}
  let E_neg : Set Ω := {ω | intervalExitOutcome D l x₀ W ω = ExitSide.left}
  have hE_pos_meas : MeasurableSet E_pos := measurableSet_intervalExitOutcome_eq D l x₀
    (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont ExitSide.right
  have hE_neg_eq : E_neg = E_posᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff, E_pos, E_neg]
    cases intervalExitOutcome D l x₀ W ω <;> decide
  let β : ℝ := Real.sqrt (2 * s)
  let α : ℝ := Real.sqrt (s / D)
  have hα_mul : α * Real.sqrt (2 * D) = β := by
    dsimp [α, β]; rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hD.ne']
  have hβ_sq : β ^ 2 / 2 = s := by dsimp [β]; rw [Real.sq_sqrt (by positivity)]; ring
  let J_pos := ∫ ω in E_pos, Real.exp (-s * (intervalExitTimeNNReal D l x₀ W ω : ℝ)) ∂P
  let J_neg := ∫ ω in E_neg, Real.exp (-s * (intervalExitTimeNNReal D l x₀ W ω : ℝ)) ∂P
  have hsys : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      Real.exp (σ * α * (l - x₀)) * J_pos + Real.exp (σ * α * (-x₀)) * J_neg = 1 := by
    intro σ hσ
    obtain ⟨hm_int, hm_eq⟩ := integral_exponentialMartingale_stopped hW hcont h0 hD hx₀ (σ * β)
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hae : (fun ω ↦ exponentialMartingale (σ * β) W (intervalExitTimeNNReal D l x₀ W ω) ω) =ᵐ[P]
        fun ω ↦ if ω ∈ E_pos then
          Real.exp (σ * α * (l - x₀)) * Real.exp (-s * (intervalExitTimeNNReal D l x₀ W ω : ℝ))
        else
          Real.exp (σ * α * (-x₀)) * Real.exp (-s * (intervalExitTimeNNReal D l x₀ W ω : ℝ)) := by
      filter_upwards [ae_intervalExitTime_lt_top hW hcont h0 hD hx₀] with ω hfin
      have harg : (σ * β) * W (intervalExitTimeNNReal D l x₀ W ω) ω -
          (σ * β) ^ 2 * (intervalExitTimeNNReal D l x₀ W ω : ℝ) / 2 =
          σ * α * (diffusedPath D x₀ W (intervalExitTimeNNReal D l x₀ W ω) ω - x₀) +
            (-s * (intervalExitTimeNNReal D l x₀ W ω : ℝ)) := by
        rw [diffusedPath_apply]
        calc (σ * β) * W (intervalExitTimeNNReal D l x₀ W ω) ω -
              (σ * β) ^ 2 * (intervalExitTimeNNReal D l x₀ W ω : ℝ) / 2
            = σ * (α * Real.sqrt (2 * D)) * W (intervalExitTimeNNReal D l x₀ W ω) ω -
                σ ^ 2 * (β ^ 2 / 2) * (intervalExitTimeNNReal D l x₀ W ω : ℝ) := by
              rw [hα_mul]; ring
          _ = σ * α * (x₀ + Real.sqrt (2 * D) * W (intervalExitTimeNNReal D l x₀ W ω) ω - x₀) +
                (-s * (intervalExitTimeNNReal D l x₀ W ω : ℝ)) := by
              rw [hσ2, hβ_sq]; ring
      rw [exponentialMartingale_def, harg, Real.exp_add]
      rcases diffusedPath_exit_cases (hcont ω) (h0 ω) hx₀ hfin with ⟨hO, hX⟩ | ⟨hO, hX⟩
      · have hmem : ω ∈ E_pos := hO
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, hX]
      · have hnot : ω ∉ E_pos := fun h ↦ absurd (hO.symm.trans h) (by decide)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hX, zero_sub]
    let f : Ω → ℝ := fun ω ↦ if ω ∈ E_pos then
      Real.exp (σ * α * (l - x₀)) * Real.exp (-s * (intervalExitTimeNNReal D l x₀ W ω : ℝ))
    else
      Real.exp (σ * α * (-x₀)) * Real.exp (-s * (intervalExitTimeNNReal D l x₀ W ω : ℝ))
    have hR : ∫ ω in E_pos, f ω ∂P = Real.exp (σ * α * (l - x₀)) * J_pos := by
      rw [setIntegral_congr_fun hE_pos_meas fun _ hω ↦ ite_eq_left_iff.mpr fun h ↦ absurd hω h,
        integral_const_mul]
    have hL : ∫ ω in E_posᶜ, f ω ∂P = Real.exp (σ * α * (-x₀)) * J_neg := by
      rw [setIntegral_congr_fun hE_pos_meas.compl
        fun _ hω ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hω, integral_const_mul, ← hE_neg_eq]
    rw [integral_congr_ae hae, ← integral_add_compl hE_pos_meas (hm_int.congr hae), hR, hL] at hm_eq
    exact hm_eq
  have h1 : Real.exp (α * (l - x₀)) * J_pos + Real.exp (-(α * x₀)) * J_neg = 1 := by
    simpa [one_mul, mul_neg] using hsys 1 (Or.inl rfl)
  have h2 : Real.exp (-(α * (l - x₀))) * J_pos + Real.exp (α * x₀) * J_neg = 1 := by
    simpa [neg_mul, mul_neg] using hsys (-1) (Or.inr rfl)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hden_ne : Real.exp (l * α) - Real.exp (-(l * α)) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith [mul_pos hl_pos hα_pos])).ne'
  have solve_eq : ∀ a b u v : ℝ,
      Real.exp a * Real.exp (-a) = 1 → Real.exp a * Real.exp b = Real.exp (l * α) →
      Real.exp (-a) * Real.exp (-b) = Real.exp (-(l * α)) →
      Real.exp b * u + Real.exp (-a) * v = 1 → Real.exp (-b) * u + Real.exp a * v = 1 →
      u = Real.sinh a / Real.sinh (l * α) := by
    intro a b u v ha hbl1 hbl2 e1 e2
    have e12 := congrArg₂ (· - ·) (congrArg (Real.exp a * ·) e1) (congrArg (Real.exp (-a) * ·) e2)
    rw [mul_one, mul_one] at e12
    have hcomb : (Real.exp (l * α) - Real.exp (-(l * α))) * u = Real.exp a - Real.exp (-a) := by
      calc (Real.exp (l * α) - Real.exp (-(l * α))) * u
          = (Real.exp a * Real.exp b - Real.exp (-a) * Real.exp (-b)) * u +
              (Real.exp a * Real.exp (-a) - Real.exp (-a) * Real.exp a) * v := by
            rw [hbl1, hbl2, ha, mul_comm (Real.exp (-a)) (Real.exp a), ha, sub_self, zero_mul,
              add_zero]
        _ = Real.exp a * (Real.exp b * u + Real.exp (-a) * v) -
              Real.exp (-a) * (Real.exp (-b) * u + Real.exp a * v) := by ring
        _ = Real.exp a - Real.exp (-a) := e12
    rw [Real.sinh_eq a, Real.sinh_eq (l * α), div_div_div_cancel_right₀ two_ne_zero,
      eq_div_iff hden_ne]
    linarith
  refine ⟨?_, ?_⟩
  · rw [fpRightCurrentLaplace_apply, show x₀ * α = α * x₀ by ring]
    exact solve_eq (α * x₀) (α * (l - x₀)) J_pos J_neg
      (by rw [← Real.exp_add]; simp) (by rw [← Real.exp_add]; congr 1; ring)
      (by rw [← Real.exp_add]; congr 1; ring) h1 h2
  · rw [fpLeftCurrentLaplace_apply, show (l - x₀) * α = α * (l - x₀) by ring]
    exact solve_eq (α * (l - x₀)) (α * x₀) J_neg J_pos
      (by rw [← Real.exp_add]; simp) (by rw [← Real.exp_add]; congr 1; ring)
      (by rw [← Real.exp_add]; congr 1; ring)
      (by linear_combination h2) (by linear_combination h1)

/-- Exact right-boundary current Laplace transform (`Eq. (C2)`):
`∫_{outcome = right} exp(-s τ) dP = fpRightCurrentLaplace D l x₀ s`. -/
theorem integral_exp_neg_mul_intervalExitTime_right (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ s : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) (hs : 0 < s) :
    (∫ ω in {ω | intervalExitOutcome D l x₀ W ω = ExitSide.right},
      Real.exp (-s * (intervalExitTimeNNReal D l x₀ W ω : ℝ)) ∂P) =
      fpRightCurrentLaplace D l x₀ s :=
  (current_laplace_values hW hcont h0 hD hx₀ hs).1

/-- Exact left-boundary current Laplace transform (`Eq. (C2)`):
`∫_{outcome = left} exp(-s τ) dP = fpLeftCurrentLaplace D l x₀ s`. -/
theorem integral_exp_neg_mul_intervalExitTime_left (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ s : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) (hs : 0 < s) :
    (∫ ω in {ω | intervalExitOutcome D l x₀ W ω = ExitSide.left},
      Real.exp (-s * (intervalExitTimeNNReal D l x₀ W ω : ℝ)) ∂P) =
      fpLeftCurrentLaplace D l x₀ s :=
  (current_laplace_values hW hcont h0 hD hx₀ hs).2

/-- Exact conditional right-exit Laplace transform (`Eq. (C3)`):
`∫ exp(-s τ) d(P[|{outcome = right}]) = fpRightCondLaplace D l (x₀ / l) s`. -/
theorem integral_cond_right_exp_neg_mul_intervalExitTime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ s : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) (hs : 0 < s) :
    (∫ ω, Real.exp (-s * (intervalExitTimeNNReal D l x₀ W ω : ℝ))
      ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}])) =
      fpRightCondLaplace D l (x₀ / l) s := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← measureReal_def, probReal_intervalExitOutcome_right hW hcont h0 hD hx₀,
    integral_exp_neg_mul_intervalExitTime_right hW hcont h0 hD hx₀ hs,
    fpRightCurrentLaplace_apply, fpRightCondLaplace_apply,
    show (x₀ / l) * l = x₀ by field_simp [hl_pos.ne']]
  field_simp [hl_pos.ne', hx₀.1.ne']

/-- Exact conditional left-exit Laplace transform (`Eq. (C3)`):
`∫ exp(-s τ) d(P[|{outcome = left}]) = fpLeftCondLaplace D l (x₀ / l) s`. -/
theorem integral_cond_left_exp_neg_mul_intervalExitTime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ s : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) (hs : 0 < s) :
    (∫ ω, Real.exp (-s * (intervalExitTimeNNReal D l x₀ W ω : ℝ))
      ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.left}])) =
      fpLeftCondLaplace D l (x₀ / l) s := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have h1u : 1 - x₀ / l ≠ 0 := sub_ne_zero.mpr ((div_lt_one hl_pos).mpr hx₀.2).ne'
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← measureReal_def, probReal_intervalExitOutcome_left hW hcont h0 hD hx₀,
    integral_exp_neg_mul_intervalExitTime_left hW hcont h0 hD hx₀ hs,
    fpLeftCurrentLaplace_apply, fpLeftCondLaplace_apply,
    show (1 - x₀ / l) * l = l - x₀ by field_simp [hl_pos.ne']]
  field_simp [h1u]

/-- Exact unconditional exit-time Laplace transform (`Eq. (C4)`):
`∫ exp(-s τ) dP = fpUncondLaplace D l (x₀ / l) s`. -/
theorem integral_exp_neg_mul_intervalExitTime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ s : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) (hs : 0 < s) :
    (∫ ω, Real.exp (-s * (intervalExitTimeNNReal D l x₀ W ω : ℝ)) ∂P) =
      fpUncondLaplace D l (x₀ / l) s := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hW_meas : ∀ t, Measurable (W t) := fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl
  let E_pos : Set Ω := {ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}
  have hE_pos_meas : MeasurableSet E_pos :=
    measurableSet_intervalExitOutcome_eq D l x₀ hW_meas hcont ExitSide.right
  have hE_neg_eq : E_posᶜ = {ω | intervalExitOutcome D l x₀ W ω = ExitSide.left} := by
    ext ω; simp only [mem_compl_iff, mem_ofPred_eq, E_pos]
    cases intervalExitOutcome D l x₀ W ω <;> decide
  rw [← integral_add_compl hE_pos_meas (integrable_exp_neg_mul_nnreal (μ := P)
      (measurable_intervalExitTimeNNReal D l x₀ hW_meas hcont) hs.le), hE_neg_eq,
    integral_exp_neg_mul_intervalExitTime_right hW hcont h0 hD hx₀ hs,
    integral_exp_neg_mul_intervalExitTime_left hW hcont h0 hD hx₀ hs,
    fpUncondLaplace_eq_add_currents, show (x₀ / l) * l = x₀ by field_simp [hl_pos.ne']]

end OptionalSamplingAndLaplace


end Papers.arxiv_2502_09127
