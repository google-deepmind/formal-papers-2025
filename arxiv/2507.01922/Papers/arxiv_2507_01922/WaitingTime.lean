module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathilde Gaillard, Ulysse Herbach,
   "Efficient stochastic simulation of gene regulatory networks using hybrid models of
   transcriptional bursting", arXiv:2507.01922 (v3), https://arxiv.org/abs/2507.01922, DOI:
   https://doi.org/10.1007/978-3-032-01436-8_7. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01922.Simulation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Probability.Independence.InfinitePi

/-!
# Multi-Step Markov Transition, Waiting-Time Survival Law, and Source Discrepancies

This module establishes the $k$-step Markov chain transition identity, the probabilistic
derivation of the first-jump waiting-time survival law (`eq_waiting_time`), and explicit
counterexamples documenting two index typos in Section 5 (`sec_proof`) of Gaillard and Herbach
(`arXiv:2507.01922v3`):

* `integral_chainState_one`, `integral_chainState_eq_pow_transitionOp`,
  `integral_chainState_succ`: $k$-step transition identities
  $\mathbb{E}_{x_0}[f(Y_k, Z_k)] = (P^k f)(x_0)$ and
  $\mathbb{E}_{x_0}[f(Y_{k+1}, Z_{k+1})] = \mathbb{E}_{x_0}[(P f)(Y_k, Z_k)]$
  (`article_simulation.tex`, lines 337, 351–355).
* `noTrueJumpUpTo`, `pdmpState_eq_flow_of_noTrueJumpUpTo`,
  `measure_noTrueJumpUpTo_and_poissonCount`, `measure_noTrueJumpUpTo_eq_waitingTimeSurvival`:
  probabilistic waiting-time survival law
  $\mathbb{P}_{x_0}(T_1^{\mathrm{true}} > t) =
  \exp\bigl(-\int_0^t \sum_{i=1}^n k_{\mathrm{on},i}(\varphi_{\mathrm{P}}(y_0, z_0,
  \tau))\,d\tau\bigr)$
  (`eq_waiting_time`, lines 207–210).
* `erratum_postJump_index_counterexample`, `erratum_interArrival_index_counterexample`:
  explicit counterexamples on the two-gene toggle switch network ($n = 2$) and a one-gene
  network ($n = 1$) disproving the literal pre-jump index $(y_{k-1}, z_{k-1})$ at line 319
  and the unshifted inter-arrival index $U_{k-1}$ at line 354.
-/

public section

namespace Papers.arxiv_2507_01922

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Nat NNReal

noncomputable section

namespace BurstyGeneNetwork

variable {n : ℕ} (net : BurstyGeneNetwork n)

/-! ### Measurability, Measure Pushforward, and Sample-Splitting Helpers -/

private lemma norm_apply_le_norm (f : ZeroAtInftyContinuousMap (GeneState n) ℝ)
    (x : GeneState n) : ‖f x‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF x

private lemma measurable_interArrival (k : ℕ) : Measurable (net.interArrival k) := by
  have h : net.interArrival k = fun ω : SimSample n ↦ ω.1 k / net.rateBoundNNReal :=
    funext fun ω ↦ net.interArrival_def k ω
  rw [h]; exact ((measurable_pi_apply k).comp measurable_fst).div_const _

private lemma measurable_chainState_uncurry (k : ℕ) :
    Measurable (fun p : GeneState n × SimSample n ↦ net.chainState p.1 k p.2) := by
  induction k with
  | zero =>
    have h : (fun p : GeneState n × SimSample n ↦ net.chainState p.1 0 p.2) = Prod.fst :=
      funext fun p ↦ net.chainState_zero p.1 p.2
    rw [h]; exact measurable_fst
  | succ k ih =>
    have h : (fun p : GeneState n × SimSample n ↦ net.chainState p.1 (k + 1) p.2) =
        fun p ↦ net.stepState (net.chainState p.1 k p.2)
          (net.interArrival k p.2, p.2.2.1 k, p.2.2.2 k) :=
      funext fun p ↦ net.chainState_succ p.1 k p.2
    rw [h]
    exact net.measurable_stepState.comp
      (ih.prodMk (((net.measurable_interArrival k).comp measurable_snd).prodMk
        (((measurable_pi_apply k).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
          ((measurable_pi_apply k).comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))))

private lemma measurable_chainState (x₀ : GeneState n) (k : ℕ) :
    Measurable (net.chainState x₀ k) :=
  (net.measurable_chainState_uncurry k).comp (measurable_const.prodMk measurable_id)

private lemma measurable_poissonCount (t : ℝ≥0) : Measurable (net.poissonCount t) := by
  have h : net.poissonCount t =
      ProbabilityTheory.poissonCountingProcess net.rateBoundNNReal t ∘ Prod.fst :=
    funext fun ω ↦ net.poissonCount_def t ω
  rw [h]; exact (ProbabilityTheory.measurable_poissonCountingProcess _ t).comp measurable_fst

private lemma nnrealExpMeasure_one_map_toReal_wt :
    (TauCeti.Probability.nnrealExpMeasure 1).map NNReal.toReal = expMeasure 1 := by
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_map (by fun_prop) measurable_real_toNNReal]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with y hy
  exact Real.coe_toNNReal y hy.le

private lemma integral_nnrealExp_indicator_Iic (t : ℝ≥0) (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    (∫ w : ℝ≥0, (Set.Iic (t : ℝ)).indicator ψ ((w : ℝ) / net.rateBound)
        ∂TauCeti.Probability.nnrealExpMeasure 1) =
      ∫ u in (0 : ℝ)..(t : ℝ), (net.rateBound * Real.exp (-(net.rateBound * u))) * ψ u := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure net.rateBound) :=
    isProbabilityMeasure_expMeasure net.rateBound_pos
  have hφ : Measurable (fun w : ℝ≥0 ↦ (w : ℝ) / net.rateBound) :=
    measurable_subtype_coe.div_const _
  have hmap_exp :
      (TauCeti.Probability.nnrealExpMeasure 1).map (fun w : ℝ≥0 ↦ (w : ℝ) / net.rateBound) =
        expMeasure net.rateBound := by
    have hmp1 : MeasurePreserving NNReal.toReal
        (TauCeti.Probability.nnrealExpMeasure 1) (expMeasure 1) :=
      ⟨measurable_subtype_coe, nnrealExpMeasure_one_map_toReal_wt⟩
    have hmp2 : MeasurePreserving (fun y : ℝ ↦ net.rateBound⁻¹ * y)
        (expMeasure 1) (expMeasure net.rateBound) :=
      ⟨by fun_prop, by
        rw [TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr net.rateBound_pos),
          one_div, inv_inv]⟩
    have h2 : (fun w : ℝ≥0 ↦ (w : ℝ) / net.rateBound) =
        (fun y : ℝ ↦ net.rateBound⁻¹ * y) ∘ NNReal.toReal := by
      funext e; simp [div_eq_mul_inv, mul_comm]
    rw [h2]; exact (hmp2.comp hmp1).map_eq
  rw [← integral_map hφ.aemeasurable
      (hψ.measurable.indicator measurableSet_Iic).aestronglyMeasurable,
    hmap_exp, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi net.rateBound_pos]
  have hset_eq : ∀ s ∈ Ioi (0 : ℝ),
      (net.rateBound * Real.exp (-(net.rateBound * s))) • ((Set.Iic (t : ℝ)).indicator ψ s) =
        (Set.Ioc (0 : ℝ) (t : ℝ)).indicator
          (fun u ↦ (net.rateBound * Real.exp (-(net.rateBound * u))) * ψ u) s := by
    intro s hs; rw [Set.mem_Ioi] at hs
    by_cases hst : s ≤ (t : ℝ)
    · have hm1 : s ∈ Set.Iic (t : ℝ) := hst
      have hm2 : s ∈ Set.Ioc (0 : ℝ) (t : ℝ) := ⟨hs, hst⟩
      simp [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, smul_eq_mul]
    · have hn1 : s ∉ Set.Iic (t : ℝ) := hst
      have hn2 : s ∉ Set.Ioc (0 : ℝ) (t : ℝ) := fun h ↦ hst h.2
      simp [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc (0 : ℝ) (t : ℝ) :=
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self
  rw [setIntegral_congr_fun measurableSet_Ioi hset_eq,
    MeasureTheory.setIntegral_indicator measurableSet_Ioc, hinter,
    ← intervalIntegral.integral_of_le t.coe_nonneg]

private def combSample {n : ℕ} (p : (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) × SimSample n) :
    SimSample n :=
  (Nat.rec p.1.1 (fun k _ ↦ p.2.1 k),
    Nat.rec p.1.2.1 (fun k _ ↦ p.2.2.1 k),
    Nat.rec p.1.2.2 (fun k _ ↦ p.2.2.2 k))

private lemma combSample_head_tail {n : ℕ} (ω : SimSample n) :
    combSample ((ω.1 0, ω.2.1 0, ω.2.2 0), shiftSample ω) = ω := by
  rcases ω with ⟨w, r, ξ⟩
  refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)) <;>
    cases k <;> simp [combSample, shiftSample_def]

private lemma head_tail_combSample {n : ℕ}
    (p : (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) × SimSample n) :
    ((combSample p).1 0, (combSample p).2.1 0, (combSample p).2.2 0) = p.1 ∧
      shiftSample (combSample p) = p.2 := by
  rcases p with ⟨⟨w₀, r₀, ξ₀⟩, ⟨w, r, ξ⟩⟩
  refine ⟨rfl, Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_))⟩ <;>
    simp [combSample, shiftSample_def]

private lemma measurable_combSample {n : ℕ} : Measurable (combSample (n := n)) := by
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · refine measurable_pi_iff.mpr fun k ↦ ?_
    cases k with
    | zero => exact measurable_fst.comp measurable_fst
    | succ k => exact (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  · refine measurable_pi_iff.mpr fun k ↦ ?_
    cases k with
    | zero => exact measurable_fst.comp (measurable_snd.comp measurable_fst)
    | succ k =>
      exact (measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  · refine measurable_pi_iff.mpr fun k ↦ ?_
    cases k with
    | zero => exact measurable_snd.comp (measurable_snd.comp measurable_fst)
    | succ k =>
      exact (measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

private lemma chainState_succ_combSample (x₀ : GeneState n) (k : ℕ)
    (p : (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) × SimSample n) :
    net.chainState x₀ (k + 1) (combSample p) =
      net.chainState (net.stepState x₀ (p.1.1 / net.rateBoundNNReal, p.1.2)) k p.2 := by
  rw [net.chainState_succ_eq_shiftSample]
  have hhead :
      (net.interArrival 0 (combSample p), (combSample p).2.1 0, (combSample p).2.2 0) =
        (p.1.1 / net.rateBoundNNReal, p.1.2) := by
    simp [net.interArrival_def, combSample]
  rw [hhead, (head_tail_combSample p).2]

/-! ### 1. General $k$-Step Embedded Markov Chain Transition Identity -/

/-- Multi-step transition expectation identity (`article_simulation.tex`, lines 337, 351–355):
$\mathbb{E}_{x_0}[f(Y_k, Z_k)] = (P^k f)(x_0)$ for every $k \in \mathbb{N}$. -/
theorem integral_chainState_eq_pow_transitionOp (k : ℕ) (x₀ : GeneState n)
    (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    ∫ ω : SimSample n, f (net.chainState x₀ k ω) ∂simMeasure n =
      ((net.transitionOp ^ k) f) x₀ := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  induction k generalizing x₀ f with
  | zero => simp [chainState_zero]
  | succ k ih =>
    set μStep : Measure (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) :=
      (TauCeti.Probability.nnrealExpMeasure 1).prod (unifUnitLaw.prod (burstStepLaw n))
    let G : (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) × SimSample n → ℝ := fun p ↦
      f (net.chainState (net.stepState x₀ (p.1.1 / net.rateBoundNNReal, p.1.2)) k p.2)
    have hG_meas : Measurable G :=
      (map_continuous f).measurable.comp ((net.measurable_chainState_uncurry k).comp
        ((net.measurable_stepState.comp (measurable_const.prodMk
          (((measurable_fst.div_const _).comp measurable_fst).prodMk
            (measurable_snd.comp measurable_fst)))).prodMk measurable_snd))
    have hG_int : Integrable G (μStep.prod (simMeasure n)) :=
      Integrable.of_bound hG_meas.aestronglyMeasurable ‖f‖
        (ae_of_all _ fun p ↦ norm_apply_le_norm f _)
    have hcomp :
        (fun ω : SimSample n ↦ f (net.chainState x₀ (k + 1) ω)) =
          fun ω : SimSample n ↦ G ((ω.1 0, ω.2.1 0, ω.2.2 0), shiftSample ω) := by
      funext ω; dsimp only [G]; rw [net.chainState_succ_eq_shiftSample]; simp [net.interArrival_def]
    have hmp := measurePreserving_head_shiftSample n
    rw [hcomp, ← integral_map hmp.measurable.aemeasurable hG_meas.aestronglyMeasurable, hmp.map_eq,
      integral_prod G hG_int]
    have hinner : ∀ step : ℝ≥0 × ℝ × (Fin n → ℝ≥0),
        (∫ ω' : SimSample n, G (step, ω') ∂simMeasure n) =
          ((net.transitionOp ^ k) f) (net.stepState x₀ (step.1 / net.rateBoundNNReal, step.2)) :=
      fun step ↦ ih (net.stepState x₀ (step.1 / net.rateBoundNNReal, step.2)) f
    simp_rw [hinner]
    rw [net.integral_stepState_eq_transitionOp x₀ ((net.transitionOp ^ k) f), pow_succ']
    rfl

/-- One-step embedded Markov chain expectation identity:
$\mathbb{E}_{x_0}[f(Y_1, Z_1)] = P f(x_0)$. -/
theorem integral_chainState_one (x₀ : GeneState n)
    (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    ∫ ω : SimSample n, f (net.chainState x₀ 1 ω) ∂simMeasure n = net.transitionOp f x₀ := by
  rw [net.integral_chainState_eq_pow_transitionOp 1 x₀ f, pow_one]

/-- Markov property at step $k + 1$ (`article_simulation.tex`, lines 351–355):
$\mathbb{E}_{x_0}[f(Y_{k+1}, Z_{k+1})] = \mathbb{E}_{x_0}[(P f)(Y_k, Z_k)]$. -/
theorem integral_chainState_succ (k : ℕ) (x₀ : GeneState n)
    (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    ∫ ω : SimSample n, f (net.chainState x₀ (k + 1) ω) ∂simMeasure n =
      ∫ ω : SimSample n, net.transitionOp f (net.chainState x₀ k ω) ∂simMeasure n := by
  rw [net.integral_chainState_eq_pow_transitionOp (k + 1) x₀ f,
    net.integral_chainState_eq_pow_transitionOp k x₀ (net.transitionOp f), pow_succ]
  rfl

/-! ### 2. Probabilistic Waiting-Time Survival Law (`eq_waiting_time`) -/

/-- Event that every Poisson clock candidate jump in `[0, t]` is rejected (phantom),
so no true burst occurs up to time `t` (i.e., $T_1^{\mathrm{true}} > t$). -/
def noTrueJumpUpTo (x₀ : GeneState n) (t : ℝ≥0) (ω : SimSample n) : Prop :=
  ∀ j < net.poissonCount t ω,
    net.thinSelect (net.flow (net.chainState x₀ j ω) (net.interArrival j ω)).2 (ω.2.1 j) = none

theorem noTrueJumpUpTo_def (x₀ : GeneState n) (t : ℝ≥0) (ω : SimSample n) :
    net.noTrueJumpUpTo x₀ t ω =
      ∀ j < net.poissonCount t ω,
        net.thinSelect (net.flow (net.chainState x₀ j ω) (net.interArrival j ω)).2 (ω.2.1 j) =
          none := by
  unfold noTrueJumpUpTo; rfl

@[simp]
theorem noTrueJumpUpTo_zero (x₀ : GeneState n) (ω : SimSample n) :
    net.noTrueJumpUpTo x₀ 0 ω := by
  rw [noTrueJumpUpTo_def]; simp

private lemma measurableSet_noTrueJumpUpTo (x₀ : GeneState n) (t : ℝ≥0) :
    MeasurableSet {ω : SimSample n | net.noTrueJumpUpTo x₀ t ω} := by
  let _ : MeasurableSpace ℕ := ⊤
  let _ : MeasurableSpace (Option (Fin n)) := ⊤
  have heq : {ω : SimSample n | net.noTrueJumpUpTo x₀ t ω} =
      ⋂ j : ℕ, ({ω : SimSample n | net.poissonCount t ω ≤ j} ∪
        {ω : SimSample n |
          net.thinSelect (net.flow (net.chainState x₀ j ω) (net.interArrival j ω)).2
            (ω.2.1 j) = none}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, noTrueJumpUpTo_def]
    refine ⟨fun h j ↦ ?_, fun h j hj ↦ (h j).resolve_left (not_le.mpr hj)⟩
    by_cases hj : j < net.poissonCount t ω
    · exact Or.inr (h j hj)
    · exact Or.inl (not_lt.mp hj)
  rw [heq]
  refine MeasurableSet.iInter fun j ↦
    ((net.measurable_poissonCount t) (by trivial : MeasurableSet[⊤] (Set.Iic j))).union ?_
  exact (net.measurable_thinSelect_comp _
    (continuous_snd.measurable.comp (net.continuous_flow.measurable.comp
      ((net.measurable_chainState x₀ j).prodMk (net.measurable_interArrival j))))
    _ ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)))
    (by trivial : MeasurableSet[⊤] {none})

private lemma arrival_eq_sum_range_wt (k : ℕ) (w : ℕ → ℝ≥0) :
    TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) k w = ∑ j ∈ Finset.range k, w j := by
  induction k with
  | zero => simp
  | succ k ih => simp [TauCeti.Probability.arrival_succ, ih, Finset.sum_range_succ]

private lemma jumpTime_eq_arrival_div_wt (k : ℕ) (ω : SimSample n) :
    net.jumpTime k ω =
      TauCeti.Probability.arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) k ω.1 / net.rateBoundNNReal := by
  rw [arrival_eq_sum_range_wt, net.jumpTime_def]; simp only [net.interArrival_def, Finset.sum_div]

private lemma jumpTime_poissonCount_le (t : ℝ≥0) (ω : SimSample n) :
    net.jumpTime (net.poissonCount t ω) ω ≤ t := by
  set T : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun j w ↦ w j
  set r : ℝ≥0 := net.rateBoundNNReal
  have hcnt_le : net.poissonCount t ω ≤ TauCeti.Probability.renewalCountNat T (r * t) ω.1 := by
    rw [net.poissonCount_def, ProbabilityTheory.poissonCountingProcess_def]; exact Nat.sub_le _ _
  refine (net.jumpTime_mono ω hcnt_le).trans ?_
  by_cases hlim : Tendsto (fun k ↦ TauCeti.Probability.arrival T k ω.1) atTop atTop
  · have harr := TauCeti.Probability.arrival_renewalCountNat_le hlim (r * t)
    change net.jumpTime (TauCeti.Probability.renewalCountNat T (r * t) ω.1) ω ≤ t
    rw [net.jumpTime_eq_arrival_div_wt]
    exact (div_le_iff₀ net.rateBoundNNReal_pos).mpr (by simpa [mul_comm] using harr)
  · rw [TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto T hlim (r * t)]
    change net.jumpTime 0 ω ≤ t; rw [net.jumpTime_zero]; exact bot_le

private lemma chainState_eq_flow_of_thinSelect_none (x₀ : GeneState n) (m : ℕ)
    (ω : SimSample n)
    (h : ∀ j < m,
      net.thinSelect (net.flow (net.chainState x₀ j ω) (net.interArrival j ω)).2 (ω.2.1 j) =
        none) :
    ∀ j ≤ m, net.chainState x₀ j ω = net.flow x₀ (net.jumpTime j ω) := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [net.chainState_succ, net.stepState_of_thinSelect_none _ _ (h j (by omega)),
      ih (by omega), net.flow_add, ← net.jumpTime_succ]

/-- When every candidate jump in `[0, t]` is rejected (`noTrueJumpUpTo`), the continuous-time
PDMP trajectory `pdmpState x₀ t ω` coincides with the deterministic ODE flow `flow x₀ t`. -/
theorem pdmpState_eq_flow_of_noTrueJumpUpTo (x₀ : GeneState n) (t : ℝ≥0) (ω : SimSample n)
    (h : net.noTrueJumpUpTo x₀ t ω) :
    net.pdmpState x₀ t ω = net.flow x₀ t := by
  rw [net.pdmpState_def,
    net.chainState_eq_flow_of_thinSelect_none x₀ (net.poissonCount t ω) ω h _ le_rfl,
    net.flow_add, add_tsub_cancel_of_le (net.jumpTime_poissonCount_le t ω)]

private lemma continuous_rateBound_sub_totalKOn (x₀ : GeneState n) :
    Continuous (fun s : ℝ ↦ net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 s.toNNReal)) := by
  have h : (fun s : ℝ ↦ net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 s.toNNReal)) =
      fun s : ℝ ↦ net.rateBound - net.totalKOn (net.flow x₀ s.toNNReal).2 := by funext s; simp
  rw [h]
  exact continuous_const.sub (net.continuous_totalKOn.comp
    (continuous_snd.comp
      (net.continuous_flow.comp (continuous_const.prodMk continuous_real_toNNReal))))

private lemma integral_sub_totalKOn_shift (x₀ : GeneState n) {u t : ℝ≥0} (hut : u ≤ t) :
    (∫ τ in (0 : ℝ)..((t - u : ℝ≥0) : ℝ),
        (net.rateBound - net.totalKOn (net.flowP (net.flow x₀ u).1 (net.flow x₀ u).2 τ.toNNReal))) =
      ∫ s in (u : ℝ)..(t : ℝ),
        (net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 s.toNNReal)) := by
  let α : ℝ → ℝ := fun s ↦ net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 s.toNNReal)
  have hnonneg : (0 : ℝ) ≤ (t : ℝ) - (u : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hut)
  have hcongr :
      (∫ τ in (0 : ℝ)..((t : ℝ) - (u : ℝ)),
          (net.rateBound -
            net.totalKOn (net.flowP (net.flow x₀ u).1 (net.flow x₀ u).2 τ.toNNReal))) =
        ∫ τ in (0 : ℝ)..((t : ℝ) - (u : ℝ)), α ((u : ℝ) + τ) := by
    rw [intervalIntegral.integral_of_le hnonneg, intervalIntegral.integral_of_le hnonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hadd_nn : u + τ.toNNReal = ((u : ℝ) + τ).toNNReal := by
      ext; rw [NNReal.coe_add, Real.coe_toNNReal τ hτ.1.le,
        Real.coe_toNNReal ((u : ℝ) + τ) (add_nonneg u.coe_nonneg hτ.1.le)]
    dsimp only [α]; rw [flow_fst, flow_snd, net.flowP_add, hadd_nn]
  rw [NNReal.coe_sub hut, hcongr, intervalIntegral.integral_comp_add_left α (u : ℝ)]
  simp only [add_zero, add_sub_cancel, α]

private lemma integral_hazard_pow_div_factorial (x₀ : GeneState n) (t : ℝ≥0) (m : ℕ) :
    (∫ u in (0 : ℝ)..(t : ℝ),
        (net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 u.toNNReal)) *
          ((∫ s in u..(t : ℝ),
              (net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 s.toNNReal))) ^ m / (m ! : ℝ))) =
      (∫ s in (0 : ℝ)..(t : ℝ),
          (net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 s.toNNReal))) ^ (m + 1) /
        ((m + 1 : ℕ) ! : ℝ) := by
  let α : ℝ → ℝ := fun s ↦ net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 s.toNNReal)
  have hα_cont : Continuous α := net.continuous_rateBound_sub_totalKOn x₀
  let F : ℝ → ℝ := fun u ↦ ∫ s in u..(t : ℝ), α s
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (-α u) u := fun u ↦ by
    have hsplit : F = fun x : ℝ ↦ (∫ s in (0 : ℝ)..(t : ℝ), α s) - (∫ s in (0 : ℝ)..x, α s) :=
      funext fun x ↦ (intervalIntegral.integral_interval_sub_left
        (hα_cont.intervalIntegrable 0 (t : ℝ)) (hα_cont.intervalIntegrable 0 x)).symm
    have hR : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, α s) (α u) u :=
      intervalIntegral.integral_hasDerivAt_right (hα_cont.intervalIntegrable 0 u)
        (hα_cont.stronglyMeasurableAtFilter _ _) hα_cont.continuousAt
    rw [hsplit]
    exact ((hasDerivAt_const u (∫ s in (0 : ℝ)..(t : ℝ), α s)).sub hR).congr_deriv (by simp)
  let G : ℝ → ℝ := fun u ↦ -(F u ^ (m + 1) / ((m + 1 : ℕ) ! : ℝ))
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (α u * (F u ^ m / (m ! : ℝ))) u := fun u ↦ by
    refine (((hF_deriv u).pow (m + 1)).div_const (((m + 1 : ℕ) ! : ℝ))).neg.congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm_ne, hm1_ne]; rw [Nat.add_sub_cancel m 1]; ring
  have hF_cont : Continuous F := Differentiable.continuous fun u ↦ ⟨_, hF_deriv u⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hG_deriv u)
    ((hα_cont.mul ((hF_cont.pow m).div_const _)).intervalIntegrable 0 (t : ℝ))]
  have hFt : F (t : ℝ) = 0 := intervalIntegral.integral_same
  have hGt : G (t : ℝ) = 0 := by simp [G, hFt, zero_pow (Nat.succ_ne_zero m)]
  rw [hGt, zero_sub]; simp [G, F, α]

private lemma combSample_mem_noTrueJumpUpTo_iff (m : ℕ) (x₀ : GeneState n) (t : ℝ≥0)
    (step : ℝ≥0 × ℝ × (Fin n → ℝ≥0)) (hstep_pos : 0 < step.1) (ω' : SimSample n)
    (hω' : Tendsto (fun k ↦ net.jumpTime k ω') atTop atTop ∧
      ∀ (s : ℝ≥0) (k : ℕ),
        net.poissonCount s ω' = k ↔ net.jumpTime k ω' ≤ s ∧ s < net.jumpTime (k + 1) ω') :
    (net.poissonCount t (combSample (step, ω')) = m + 1 ∧
        net.noTrueJumpUpTo x₀ t (combSample (step, ω'))) ↔
      (step.1 / net.rateBoundNNReal ≤ t ∧
        net.thinSelect (net.flow x₀ (step.1 / net.rateBoundNNReal)).2 step.2.1 = none) ∧
      (net.poissonCount (t - step.1 / net.rateBoundNNReal) ω' = m ∧
        net.noTrueJumpUpTo (net.flow x₀ (step.1 / net.rateBoundNNReal))
          (t - step.1 / net.rateBoundNNReal) ω') := by
  set lam : ℝ≥0 := net.rateBoundNNReal
  have hlam : 0 < lam := net.rateBoundNNReal_pos
  set u : ℝ≥0 := step.1 / lam
  have hjump_comb : ∀ k : ℕ,
      net.jumpTime (k + 1) (combSample (step, ω')) = u + net.jumpTime k ω' := fun k ↦ by
    rw [net.jumpTime_def, net.jumpTime_def, Finset.sum_range_succ']
    simp only [net.interArrival_def, combSample, lam, u, Nat.rec_zero]; rw [add_comm]
  have hiff_comb :
      net.poissonCount t (combSample (step, ω')) = m + 1 ↔
        net.jumpTime (m + 1) (combSample (step, ω')) ≤ t ∧
          t < net.jumpTime (m + 2) (combSample (step, ω')) := by
    have harr_comb : Tendsto (fun k ↦ net.jumpTime k (combSample (step, ω'))) atTop atTop := by
      rw [← tendsto_add_atTop_iff_nat 1]; simp_rw [hjump_comb]
      exact Filter.tendsto_atTop.mpr fun b ↦
        (Filter.tendsto_atTop.mp hω'.1 b).mono fun k hk ↦ hk.trans le_add_self
    have harr_arr_comb :
        Tendsto (fun k ↦ TauCeti.Probability.arrival (fun j (v : ℕ → ℝ≥0) ↦ v j) k
          (combSample (step, ω')).1) atTop atTop := by
      have heq :
          (fun k ↦ TauCeti.Probability.arrival (fun j (v : ℕ → ℝ≥0) ↦ v j) k
            (combSample (step, ω')).1) =
            fun k ↦ lam * net.jumpTime k (combSample (step, ω')) := by
        funext k
        rw [net.jumpTime_eq_arrival_div_wt]
        exact (mul_div_cancel₀ _ (ne_of_gt net.rateBoundNNReal_pos)).symm
      rw [heq]; exact Tendsto.const_mul_atTop hlam harr_comb
    have hzero_comb : TauCeti.Probability.renewalCountNat (fun j (v : ℕ → ℝ≥0) ↦ v j) 0
        (combSample (step, ω')).1 = 0 := by
      rw [TauCeti.Probability.renewalCountNat_eq_iff harr_arr_comb]
      simp only [arrival_eq_sum_range_wt, Finset.range_zero, Finset.sum_empty, le_rfl, true_and]
      simpa [Finset.sum_range_one, combSample] using hstep_pos
    simp only [net.poissonCount_def, ProbabilityTheory.poissonCountingProcess_def,
      hzero_comb, Nat.sub_zero]
    rw [TauCeti.Probability.renewalCountNat_eq_iff harr_arr_comb,
      net.jumpTime_eq_arrival_div_wt, net.jumpTime_eq_arrival_div_wt]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(div_le_iff₀ hlam).mpr (by simpa [mul_comm] using h1),
        (lt_div_iff₀ hlam).mpr (by simpa [mul_comm] using h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa [mul_comm] using (div_le_iff₀ hlam).mp h1,
        by simpa [mul_comm] using (lt_div_iff₀ hlam).mp h2⟩
  have hcount_iff :
      net.poissonCount t (combSample (step, ω')) = m + 1 ↔
        u ≤ t ∧ net.poissonCount (t - u) ω' = m := by
    rw [hiff_comb, hjump_comb, hjump_comb]
    constructor
    · rintro ⟨h1, h2⟩
      have hu : u ≤ t := le_self_add.trans h1
      refine ⟨hu, (hω'.2 (t - u) m).mpr ⟨NNReal.coe_le_coe.mp ?_, NNReal.coe_lt_coe.mp ?_⟩⟩
      · rw [NNReal.coe_sub hu]; have h1' :=
        NNReal.coe_le_coe.mpr h1; rw [NNReal.coe_add] at h1'; linarith
      · rw [NNReal.coe_sub hu]; have h2' :=
        NNReal.coe_lt_coe.mpr h2; rw [NNReal.coe_add] at h2'; linarith
    · rintro ⟨hu, hm⟩
      obtain ⟨h1, h2⟩ := (hω'.2 (t - u) m).mp hm
      have h1' := NNReal.coe_le_coe.mpr h1; have h2' := NNReal.coe_lt_coe.mpr h2
      rw [NNReal.coe_sub hu] at h1' h2'
      refine ⟨NNReal.coe_le_coe.mp ?_, NNReal.coe_lt_coe.mp ?_⟩
      · rw [NNReal.coe_add]; linarith
      · rw [NNReal.coe_add]; linarith
  constructor
  · rintro ⟨hc, hno⟩
    obtain ⟨hu, hm⟩ := hcount_iff.mp hc
    rw [noTrueJumpUpTo_def, hc] at hno
    have h0 : net.thinSelect (net.flow x₀ u).2 step.2.1 = none := by
      simpa [chainState_zero, interArrival_def, combSample, u, lam] using hno 0 (Nat.zero_lt_succ m)
    refine ⟨⟨hu, h0⟩, hm, ?_⟩
    rw [noTrueJumpUpTo_def, hm]
    intro k hk
    have hk1 := hno (k + 1) (Nat.succ_lt_succ hk)
    rw [net.chainState_succ_combSample, net.stepState_of_thinSelect_none x₀ (u, step.2) h0] at hk1
    have hinter_k : net.interArrival (k + 1) (combSample (step, ω')) = net.interArrival k ω' := by
      simp [interArrival_def, combSample]
    rwa [hinter_k] at hk1
  · rintro ⟨⟨hu, h0⟩, hm, hno'⟩
    have hc : net.poissonCount t (combSample (step, ω')) = m + 1 := hcount_iff.mpr ⟨hu, hm⟩
    refine ⟨hc, ?_⟩
    rw [noTrueJumpUpTo_def, hc]
    intro j hj
    cases j with
    | zero => simpa [chainState_zero, interArrival_def, combSample, u, lam] using h0
    | succ k =>
      rw [noTrueJumpUpTo_def, hm] at hno'
      have hk := hno' k (Nat.lt_of_succ_lt_succ hj)
      rw [net.chainState_succ_combSample, net.stepState_of_thinSelect_none x₀ (u, step.2) h0]
      have hinter_k : net.interArrival (k + 1) (combSample (step, ω')) = net.interArrival k ω' := by
        simp [interArrival_def, combSample]
      rwa [hinter_k]

private lemma measurable_innerHazard (x₀ : GeneState n) (t : ℝ≥0) (m : ℕ) :
    Measurable (fun w : ℝ≥0 ↦
      Real.exp (-net.rateBound * ((t - w / net.rateBoundNNReal : ℝ≥0) : ℝ)) *
        ((∫ τ in (0 : ℝ)..((t - w / net.rateBoundNNReal : ℝ≥0) : ℝ),
            (net.rateBound -
              net.totalKOn (net.flowP (net.flow x₀ (w / net.rateBoundNNReal)).1
                (net.flow x₀ (w / net.rateBoundNNReal)).2 τ.toNNReal))) ^ m / (m ! : ℝ))) := by
  set lam : ℝ≥0 := net.rateBoundNNReal
  have hα_cont := net.continuous_rateBound_sub_totalKOn x₀
  have hprim_cont : Continuous (fun b : ℝ ↦
      ∫ s in (0 : ℝ)..b, (net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 s.toNNReal))) :=
    Differentiable.continuous fun b ↦
      ⟨_, intervalIntegral.integral_hasDerivAt_right (hα_cont.intervalIntegrable 0 b)
        (hα_cont.stronglyMeasurableAtFilter _ _) hα_cont.continuousAt⟩
  have hsub_eq : (fun w : ℝ≥0 ↦ ((t - w / lam : ℝ≥0) : ℝ)) =
      fun w : ℝ≥0 ↦ (((t : ℝ) - (w : ℝ) / (lam : ℝ)).toNNReal : ℝ) := by
    funext w
    by_cases hw : w / lam ≤ t
    · have hle : (w : ℝ) / (lam : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hw
      rw [NNReal.coe_sub hw, Real.coe_toNNReal _ (sub_nonneg.mpr hle)]
      simp [lam]
    · have hlt : (t : ℝ) < (w : ℝ) / (lam : ℝ) := NNReal.coe_lt_coe.mpr (not_le.mp hw)
      rw [tsub_eq_zero_of_le (le_of_not_ge hw), NNReal.coe_zero,
        Real.toNNReal_of_nonpos (sub_nonpos.mpr hlt.le), NNReal.coe_zero]
  have hsub : Measurable (fun w : ℝ≥0 ↦ ((t - w / lam : ℝ≥0) : ℝ)) := by
    rw [hsub_eq]
    exact measurable_subtype_coe.comp
      (measurable_real_toNNReal.comp (measurable_const.sub (measurable_subtype_coe.div_const _)))
  have heq_if : (fun w : ℝ≥0 ↦
      ∫ τ in (0 : ℝ)..((t - w / lam : ℝ≥0) : ℝ),
        (net.rateBound -
          net.totalKOn (net.flowP (net.flow x₀ (w / lam)).1
            (net.flow x₀ (w / lam)).2 τ.toNNReal))) =
      fun w : ℝ≥0 ↦
        if w / lam ≤ t then
          (∫ s in (0 : ℝ)..(t : ℝ),
              (net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 s.toNNReal))) -
            (∫ s in (0 : ℝ)..((w / lam : ℝ≥0) : ℝ),
              (net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 s.toNNReal)))
        else 0 := by
    funext w
    by_cases hw : w / lam ≤ t
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw h), net.integral_sub_totalKOn_shift x₀ hw]
      exact (intervalIntegral.integral_interval_sub_left
        (hα_cont.intervalIntegrable 0 (t : ℝ))
        (hα_cont.intervalIntegrable 0 ((w / lam : ℝ≥0) : ℝ))).symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw), tsub_eq_zero_of_le (le_of_not_ge hw),
        NNReal.coe_zero, intervalIntegral.integral_same]
  have hint_meas : Measurable (fun w : ℝ≥0 ↦
      ∫ τ in (0 : ℝ)..((t - w / lam : ℝ≥0) : ℝ),
        (net.rateBound -
          net.totalKOn (net.flowP (net.flow x₀ (w / lam)).1
            (net.flow x₀ (w / lam)).2 τ.toNNReal))) := by
    rw [heq_if]
    exact Measurable.ite (measurableSet_le (measurable_id.div_const _) measurable_const)
      (measurable_const.sub (hprim_cont.measurable.comp
        (measurable_subtype_coe.comp (measurable_id.div_const _))))
      measurable_const
  exact ((Real.continuous_exp.measurable.comp (measurable_const.mul hsub)).mul
    ((hint_meas.pow_const m).div_const _))

/-- Joint probability that $N(t) = m$ and all $m$ Poisson clock candidate jumps in $[0, t]$ are
rejected (`eq_waiting_time`, lines 207–210):
$\mathbb{P}_{x_0}(N(t) = m, T_1^{\mathrm{true}} > t) =
e^{-\lambda t} \frac{\left(\int_0^t (\lambda - \sum_i k_{\mathrm{on},i}(\varphi_{\mathrm{P}}(x_0,
\tau)))\,d\tau\right)^m}{m!}$. -/
theorem measure_noTrueJumpUpTo_and_poissonCount (m : ℕ) (x₀ : GeneState n) (t : ℝ≥0) :
    (simMeasure n).real
        {ω : SimSample n | net.poissonCount t ω = m ∧ net.noTrueJumpUpTo x₀ t ω} =
      Real.exp (-net.rateBound * (t : ℝ)) *
        ((∫ τ in (0 : ℝ)..(t : ℝ),
            (net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 τ.toNNReal))) ^ m / (m ! : ℝ)) := by
  let _ : MeasurableSpace ℕ := ⊤
  let _ : MeasurableSpace (Option (Fin n)) := ⊤
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure net.rateBound) :=
    isProbabilityMeasure_expMeasure net.rateBound_pos
  induction m generalizing x₀ t with
  | zero =>
    have hset :
        {ω : SimSample n | net.poissonCount t ω = 0 ∧ net.noTrueJumpUpTo x₀ t ω} =
          (net.poissonCount t) ⁻¹' {0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, noTrueJumpUpTo_def]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j hj ↦ absurd hj (by rw [h]; exact Nat.not_lt_zero j)⟩⟩
    have hfst : MeasurePreserving (Prod.fst : SimSample n → ℕ → ℝ≥0)
        (simMeasure n) ProbabilityTheory.unitExpSeqLaw :=
      ⟨measurable_fst, by rw [simMeasure_def]; simp⟩
    have hlaw : HasLaw (net.poissonCount t)
        (ProbabilityTheory.poissonMeasure (net.rateBoundNNReal * t)) (simMeasure n) := by
      have h1 := ProbabilityTheory.hasLaw_poissonCountingProcess net.rateBoundNNReal t
      have heq : net.poissonCount t =
          ProbabilityTheory.poissonCountingProcess net.rateBoundNNReal t ∘ Prod.fst :=
        funext fun ω ↦ net.poissonCount_def t ω
      refine ⟨(net.measurable_poissonCount t).aemeasurable, ?_⟩
      rw [heq, ← Measure.map_map
        (ProbabilityTheory.measurable_poissonCountingProcess _ t) measurable_fst, hfst.map_eq]
      exact h1.map_eq
    rw [hset, Measure.real,
      ← Measure.map_apply (net.measurable_poissonCount t) (by trivial : MeasurableSet[⊤] {0}),
      hlaw.map_eq]
    simp [ProbabilityTheory.poissonMeasure_singleton, neg_mul, Real.exp_nonneg]
  | succ m ih =>
    rcases eq_or_ne t 0 with rfl | ht_pos
    · have hemp :
          {ω : SimSample n | net.poissonCount 0 ω = m + 1 ∧ net.noTrueJumpUpTo x₀ 0 ω} = ∅ := by
        ext ω; simp
      rw [hemp]; simp
    · set lam : ℝ≥0 := net.rateBoundNNReal
      let S : ℕ → GeneState n → ℝ≥0 → Set (SimSample n) := fun k x s ↦
        {ω : SimSample n | net.poissonCount s ω = k ∧ net.noTrueJumpUpTo x s ω}
      have hS_meas : ∀ k x s, MeasurableSet (S k x s) := fun k x s ↦
        ((net.measurable_poissonCount s) (by trivial : MeasurableSet[⊤] {k})).inter
          (net.measurableSet_noTrueJumpUpTo x s)
      set μStep : Measure (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) :=
        (TauCeti.Probability.nnrealExpMeasure 1).prod (unifUnitLaw.prod (burstStepLaw n))
      let indG : SimSample n → ℝ := (S (m + 1) x₀ t).indicator 1
      have hindG_comp_meas : Measurable (indG ∘ combSample (n := n)) :=
        (measurable_const.indicator (hS_meas (m + 1) x₀ t)).comp measurable_combSample
      have hindG_int : Integrable (indG ∘ combSample (n := n)) (μStep.prod (simMeasure n)) := by
        refine Integrable.of_bound hindG_comp_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
        dsimp only [Function.comp_apply, indG]
        by_cases hp : combSample p ∈ S (m + 1) x₀ t <;> simp [hp]
      have hsplit_eq :
          (fun ω : SimSample n ↦ indG ω) =
            fun ω : SimSample n ↦ (indG ∘ combSample) ((ω.1 0, ω.2.1 0, ω.2.2 0),
              shiftSample ω) := by
        funext ω; dsimp only [Function.comp_apply]; rw [combSample_head_tail]
      have hmp := measurePreserving_head_shiftSample n
      change (simMeasure n).real (S (m + 1) x₀ t) = _
      rw [← integral_indicator_one (hS_meas (m + 1) x₀ t)]
      change ∫ ω, indG ω ∂simMeasure n = _
      rw [hsplit_eq,
        ← integral_map hmp.measurable.aemeasurable hindG_comp_meas.aestronglyMeasurable,
        hmp.map_eq]
      change (∫ p, (indG ∘ combSample) p ∂(μStep.prod (simMeasure n))) = _
      rw [integral_prod _ hindG_int]
      let innerVal : ℝ≥0 → ℝ := fun w ↦
        Real.exp (-net.rateBound * ((t - w / lam : ℝ≥0) : ℝ)) *
          ((∫ τ in (0 : ℝ)..((t - w / lam : ℝ≥0) : ℝ),
              (net.rateBound -
                net.totalKOn (net.flowP (net.flow x₀ (w / lam)).1
                  (net.flow x₀ (w / lam)).2 τ.toNNReal))) ^ m / (m ! : ℝ))
      have hinner_val_eq : ∀ w : ℝ≥0,
          innerVal w = (simMeasure n).real (S m (net.flow x₀ (w / lam)) (t - w / lam)) :=
        fun w ↦ (ih (net.flow x₀ (w / lam)) (t - w / lam)).symm
      have hbound_iv : ∀ w : ℝ≥0, ‖innerVal w‖ ≤ 1 := fun w ↦ by
        rw [hinner_val_eq w, Real.norm_eq_abs, abs_of_nonneg MeasureTheory.measureReal_nonneg]
        simpa [Measure.real] using
          (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := simMeasure n)))
      let A : Set (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) :=
        {q | q.1 / lam ≤ t ∧ net.thinSelect (net.flow x₀ (q.1 / lam)).2 q.2.1 = none}
      let K : ℝ≥0 × ℝ × (Fin n → ℝ≥0) → ℝ := A.indicator (fun q ↦ innerVal q.1)
      have hinner_step : ∀ step : ℝ≥0 × ℝ × (Fin n → ℝ≥0), 0 < step.1 →
          (∫ ω' : SimSample n, (indG ∘ combSample) (step, ω') ∂simMeasure n) = K step := by
        intro step hstep_pos
        set u : ℝ≥0 := step.1 / lam
        have hae_eq : ∀ᵐ ω' ∂simMeasure n,
            (indG ∘ combSample) (step, ω') =
              (if u ≤ t ∧ net.thinSelect (net.flow x₀ u).2 step.2.1 = none then (1 : ℝ) else 0) *
                (S m (net.flow x₀ u) (t - u)).indicator 1 ω' := by
          filter_upwards [net.ae_jumpTime_tendsto_and_count_iff] with ω' hω'
          have hiff := net.combSample_mem_noTrueJumpUpTo_iff m x₀ t step hstep_pos ω' hω'
          dsimp only [Function.comp_apply, indG, S]
          by_cases hcond : u ≤ t ∧ net.thinSelect (net.flow x₀ u).2 step.2.1 = none
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), one_mul]
            by_cases hmem : ω' ∈ S m (net.flow x₀ u) (t - u)
            · have hm1 : combSample (step, ω') ∈ S (m + 1) x₀ t := hiff.mpr ⟨hcond, hmem⟩
              rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hmem]; rfl
            · have hn1 : combSample (step, ω') ∉ S (m + 1) x₀ t := fun h1 ↦ hmem (hiff.mp h1).2
              rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hmem]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), zero_mul]
            exact Set.indicator_of_notMem (fun h1 ↦ hcond (hiff.mp h1).1) _
        rw [integral_congr_ae hae_eq, integral_const_mul,
          integral_indicator_one (hS_meas m (net.flow x₀ u) (t - u))]
        change (if u ≤ t ∧ net.thinSelect (net.flow x₀ u).2 step.2.1 = none then (1 : ℝ) else 0) *
            (simMeasure n).real (S m (net.flow x₀ u) (t - u)) = K step
        rw [← hinner_val_eq step.1]
        dsimp only [K]
        have hA_iff : step ∈ A ↔ u ≤ t ∧ net.thinSelect (net.flow x₀ u).2 step.2.1 = none := Iff.rfl
        by_cases hA : step ∈ A
        · rw [Set.indicator_of_mem hA, hA_iff] at *
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hA h), one_mul]
        · rw [Set.indicator_of_notMem hA, hA_iff] at *
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA), zero_mul]
      have hae_step : ∀ᵐ step : ℝ≥0 × ℝ × (Fin n → ℝ≥0) ∂μStep,
          (∫ ω' : SimSample n, (indG ∘ combSample) (step, ω') ∂simMeasure n) = K step := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_nnrealExpMeasure_one_pos] with
          step hpos
        exact hinner_step step hpos
      rw [integral_congr_ae hae_step]
      have hK_meas : Measurable K := by
        have huFn : Measurable (fun step : ℝ≥0 × ℝ × (Fin n → ℝ≥0) ↦ step.1 / lam) :=
          measurable_fst.div_const _
        have hfz : Measurable (fun step : ℝ≥0 × ℝ × (Fin n → ℝ≥0) ↦
            (net.flow x₀ (step.1 / lam)).2) :=
          continuous_snd.measurable.comp ((net.continuous_flow_right x₀).measurable.comp huFn)
        have hA_meas : MeasurableSet A :=
          (measurableSet_le huFn measurable_const).inter
            ((net.measurable_thinSelect_comp _ hfz _ (measurable_fst.comp measurable_snd))
              (by trivial : MeasurableSet[⊤] {none}))
        exact ((net.measurable_innerHazard x₀ t m).comp measurable_fst).indicator hA_meas
      have hK_int : Integrable K μStep := by
        refine Integrable.of_bound hK_meas.aestronglyMeasurable 1 (ae_of_all _ fun step ↦ ?_)
        dsimp only [K]
        by_cases hA : step ∈ A
        · rw [Set.indicator_of_mem hA]; exact hbound_iv step.1
        · rw [Set.indicator_of_notMem hA, norm_zero]; exact zero_le_one
      rw [integral_prod K hK_int]
      have hinner_w : ∀ w : ℝ≥0,
          (∫ q : ℝ × (Fin n → ℝ≥0), K (w, q) ∂(unifUnitLaw.prod (burstStepLaw n))) =
            {w' : ℝ≥0 | w' / lam ≤ t}.indicator
              (fun w' ↦ (1 - net.totalKOn (net.flowP x₀.1 x₀.2 (w' / lam)) / net.rateBound) *
                innerVal w') w := by
        intro w
        by_cases hw : w / lam ≤ t
        · have hmem_w : w ∈ {w' : ℝ≥0 | w' / lam ≤ t} := hw
          rw [Set.indicator_of_mem hmem_w]
          have heq_q : (fun q : ℝ × (Fin n → ℝ≥0) ↦ K (w, q)) =
              fun q ↦ {r : ℝ | net.thinSelect (net.flow x₀ (w / lam)).2 r = none}.indicator
                (fun _ ↦ innerVal w) q.1 := by
            funext q; dsimp only [K, A]
            by_cases hsel : net.thinSelect (net.flow x₀ (w / lam)).2 q.1 = none
            · have hm1 : (w, q) ∈ {q' : ℝ≥0 × ℝ × (Fin n → ℝ≥0) |
                  q'.1 / lam ≤ t ∧ net.thinSelect (net.flow x₀ (q'.1 / lam)).2 q'.2.1 = none} :=
                ⟨hw, hsel⟩
              have hm2 : q.1 ∈ {r : ℝ | net.thinSelect (net.flow x₀ (w / lam)).2 r = none} := hsel
              rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
            · have hn1 : (w, q) ∉ {q' : ℝ≥0 × ℝ × (Fin n → ℝ≥0) |
                  q'.1 / lam ≤ t ∧ net.thinSelect (net.flow x₀ (q'.1 / lam)).2 q'.2.1 = none} :=
                fun h ↦ hsel h.2
              have hn2 : q.1 ∉ {r : ℝ | net.thinSelect (net.flow x₀ (w / lam)).2 r = none} := hsel
              rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2]
          have hmeas_sel : MeasurableSet
              {r : ℝ | net.thinSelect (net.flow x₀ (w / lam)).2 r = none} :=
            (net.measurable_thinSelect_comp (fun _ ↦ (net.flow x₀ (w / lam)).2) measurable_const
              id measurable_id) (by trivial : MeasurableSet[⊤] {none})
          have hint_q : Integrable
              (fun q : ℝ × (Fin n → ℝ≥0) ↦
                {r : ℝ | net.thinSelect (net.flow x₀ (w / lam)).2 r = none}.indicator
                  (fun _ ↦ innerVal w) q.1)
              (unifUnitLaw.prod (burstStepLaw n)) := by
            refine Integrable.of_bound
              ((measurable_const.indicator hmeas_sel).comp measurable_fst).aestronglyMeasurable
              1 (ae_of_all _ fun q ↦ ?_)
            by_cases hsel : q.1 ∈ {r : ℝ | net.thinSelect (net.flow x₀ (w / lam)).2 r = none}
            · rw [Set.indicator_of_mem hsel]; exact hbound_iv w
            · rw [Set.indicator_of_notMem hsel, norm_zero]; exact zero_le_one
          rw [heq_q, integral_prod _ hint_q]
          simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
          rw [integral_indicator_const _ hmeas_sel, smul_eq_mul, Measure.real,
            net.unifUnitLaw_thinSelect (net.flow x₀ (w / lam)).2 none,
            ENNReal.toReal_ofReal (net.jumpProb_nonneg _ none), jumpProb_none, flow_snd]
        · have hnot_w : w ∉ {w' : ℝ≥0 | w' / lam ≤ t} := hw
          rw [Set.indicator_of_notMem hnot_w]
          have heq_q : (fun q : ℝ × (Fin n → ℝ≥0) ↦ K (w, q)) = fun _ ↦ 0 :=
            funext fun q ↦ Set.indicator_of_notMem (fun (h : (w, q) ∈ A) ↦ hw h.1) _
          rw [heq_q]; simp
      simp_rw [hinner_w]
      let ψ : ℝ → ℝ := fun s ↦
        (1 - net.totalKOn (net.flowP x₀.1 x₀.2 s.toNNReal) / net.rateBound) *
          (Real.exp (-net.rateBound * ((t : ℝ) - s)) *
            ((∫ τ in s..(t : ℝ),
                (net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 τ.toNNReal))) ^ m / (m ! : ℝ)))
      have hcomp_w :
          (fun w : ℝ≥0 ↦
            {w' : ℝ≥0 | w' / lam ≤ t}.indicator
              (fun w' ↦ (1 - net.totalKOn (net.flowP x₀.1 x₀.2 (w' / lam)) / net.rateBound) *
                innerVal w') w) =
            fun w : ℝ≥0 ↦ (Set.Iic (t : ℝ)).indicator ψ ((w : ℝ) / net.rateBound) := by
        funext w
        have hcoe_w : ((w / lam : ℝ≥0) : ℝ) = (w : ℝ) / net.rateBound := by simp [lam]
        have hw_div : w / lam = ((w : ℝ) / net.rateBound).toNNReal := by
          ext; simp [lam, Real.coe_toNNReal _ (div_nonneg w.coe_nonneg net.rateBound_pos.le)]
        by_cases hw : w / lam ≤ t
        · have hm1 : w ∈ {w' : ℝ≥0 | w' / lam ≤ t} := hw
          have hm2 : (w : ℝ) / net.rateBound ∈ Set.Iic (t : ℝ) := by
            rw [Set.mem_Iic]; simpa [lam] using NNReal.coe_le_coe.mpr hw
          rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
          dsimp only [ψ, innerVal]
          have hshift := net.integral_sub_totalKOn_shift x₀ hw
          rw [NNReal.coe_sub hw, hcoe_w] at hshift ⊢
          rw [hshift, hw_div]
        · have hn1 : w ∉ {w' : ℝ≥0 | w' / lam ≤ t} := hw
          have hn2 : (w : ℝ) / net.rateBound ∉ Set.Iic (t : ℝ) := by
            rw [Set.mem_Iic]; intro hle; apply hw; rw [← NNReal.coe_le_coe]; simpa [lam] using hle
          rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2]
      have hψ_cont : Continuous ψ := by
        have hα_cont := net.continuous_rateBound_sub_totalKOn x₀
        have hprim_cont : Continuous (fun b : ℝ ↦
            ∫ s in (0 : ℝ)..b, (net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 s.toNNReal))) :=
          Differentiable.continuous fun b ↦
            ⟨_, intervalIntegral.integral_hasDerivAt_right (hα_cont.intervalIntegrable 0 b)
              (hα_cont.stronglyMeasurableAtFilter _ _) hα_cont.continuousAt⟩
        have hF_cont : Continuous (fun s : ℝ ↦
            ∫ τ in s..(t : ℝ),
              (net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 τ.toNNReal))) := by
          have hsplit : (fun s : ℝ ↦
              ∫ τ in s..(t : ℝ),
                (net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 τ.toNNReal))) =
              fun s : ℝ ↦
                (∫ τ in (0 : ℝ)..(t : ℝ),
                  (net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 τ.toNNReal))) -
                (∫ τ in (0 : ℝ)..s,
                  (net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 τ.toNNReal))) := funext fun s ↦
            (intervalIntegral.integral_interval_sub_left
              (hα_cont.intervalIntegrable 0 (t : ℝ)) (hα_cont.intervalIntegrable 0 s)).symm
          rw [hsplit]; exact continuous_const.sub hprim_cont
        have hk_cont : Continuous (fun s : ℝ ↦ net.totalKOn (net.flowP x₀.1 x₀.2 s.toNNReal)) := by
          have h : (fun s : ℝ ↦ net.totalKOn (net.flowP x₀.1 x₀.2 s.toNNReal)) =
              fun s : ℝ ↦ net.totalKOn (net.flow x₀ s.toNNReal).2 := by
            funext s; simp
          rw [h]
          exact net.continuous_totalKOn.comp
            (continuous_snd.comp
              (net.continuous_flow.comp (continuous_const.prodMk continuous_real_toNNReal)))
        exact (continuous_const.sub (hk_cont.div_const _)).mul
          ((Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_id))).mul
            ((hF_cont.pow m).div_const _))
      rw [hcomp_w, net.integral_nnrealExp_indicator_Iic t ψ hψ_cont]
      have hcongr_int :
          (∫ u in (0 : ℝ)..(t : ℝ),
              (net.rateBound * Real.exp (-(net.rateBound * u))) * ψ u) =
            ∫ u in (0 : ℝ)..(t : ℝ),
              Real.exp (-net.rateBound * (t : ℝ)) *
                ((net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 u.toNNReal)) *
                  ((∫ s in u..(t : ℝ),
                      (net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 s.toNNReal))) ^ m /
                    (m ! : ℝ))) := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        dsimp only [ψ]
        have hrate_mul :
            net.rateBound * (1 - net.totalKOn (net.flowP x₀.1 x₀.2 u.toNNReal) / net.rateBound) =
              net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 u.toNNReal) := by
          field_simp [ne_of_gt net.rateBound_pos]
        have hexp_mul :
            Real.exp (-(net.rateBound * u)) * Real.exp (-net.rateBound * ((t : ℝ) - u)) =
              Real.exp (-net.rateBound * (t : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← hrate_mul, ← hexp_mul]; ring
      rw [hcongr_int, intervalIntegral.integral_const_mul,
        net.integral_hazard_pow_div_factorial x₀ t m]

/-- Probabilistic waiting-time survival law (`eq_waiting_time`, lines 207–210):
$\mathbb{P}_{x_0}(T_1^{\mathrm{true}} > t) =
\exp\bigl(-\int_0^t \sum_{i=1}^n k_{\mathrm{on},i}(\varphi_{\mathrm{P}}(y_0, z_0,
\tau))\,d\tau\bigr)$. -/
theorem measure_noTrueJumpUpTo_eq_waitingTimeSurvival (x₀ : GeneState n) (t : ℝ≥0) :
    (simMeasure n).real {ω : SimSample n | net.noTrueJumpUpTo x₀ t ω} =
      net.waitingTimeSurvival x₀ t := by
  let _ : MeasurableSpace ℕ := ⊤
  let E : ℕ → Set (SimSample n) := fun m ↦
    {ω : SimSample n | net.poissonCount t ω = m ∧ net.noTrueJumpUpTo x₀ t ω}
  have hE_meas : ∀ m : ℕ, MeasurableSet (E m) := fun m ↦
    ((net.measurable_poissonCount t) (by trivial : MeasurableSet[⊤] {m})).inter
      (net.measurableSet_noTrueJumpUpTo x₀ t)
  have hE_disj : Pairwise fun m₁ m₂ ↦ Disjoint (E m₁) (E m₂) := fun m₁ m₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hunion : {ω : SimSample n | net.noTrueJumpUpTo x₀ t ω} = ⋃ m : ℕ, E m := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    exact ⟨fun h ↦ ⟨net.poissonCount t ω, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  let I₀ : ℝ :=
    ∫ τ in (0 : ℝ)..(t : ℝ), (net.rateBound - net.totalKOn (net.flowP x₀.1 x₀.2 τ.toNNReal))
  have hsum_real :
      (simMeasure n).real {ω : SimSample n | net.noTrueJumpUpTo x₀ t ω} =
        ∑' m : ℕ, (simMeasure n).real (E m) := by
    rw [Measure.real, hunion, MeasureTheory.measure_iUnion hE_disj hE_meas,
      ENNReal.tsum_toReal_eq (fun m ↦ measure_ne_top (simMeasure n) (E m))]
    rfl
  have hsum_terms :
      (fun m : ℕ ↦ (simMeasure n).real (E m)) = fun m : ℕ ↦
        Real.exp (-net.rateBound * (t : ℝ)) * (I₀ ^ m / (m ! : ℝ)) :=
    funext fun m ↦ net.measure_noTrueJumpUpTo_and_poissonCount m x₀ t
  rw [hsum_terms, tsum_mul_left] at hsum_real
  have hexp_tsum : ∑' m : ℕ, I₀ ^ m / (m ! : ℝ) = Real.exp I₀ := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hsum_real, hexp_tsum, ← Real.exp_add, waitingTimeSurvival_def]
  congr 1
  have hk_cont : Continuous (fun τ : ℝ ↦ net.totalKOn (net.flowP x₀.1 x₀.2 τ.toNNReal)) := by
    have h : (fun τ : ℝ ↦ net.totalKOn (net.flowP x₀.1 x₀.2 τ.toNNReal)) =
        fun τ : ℝ ↦ net.totalKOn (net.flow x₀ τ.toNNReal).2 := by
      funext τ; simp
    rw [h]
    exact net.continuous_totalKOn.comp
      (continuous_snd.comp
        (net.continuous_flow.comp (continuous_const.prodMk continuous_real_toNNReal)))
  have hI₀ :
      I₀ = net.rateBound * (t : ℝ) -
        ∫ τ in (0 : ℝ)..(t : ℝ), net.totalKOn (net.flowP x₀.1 x₀.2 τ.toNNReal) := by
    dsimp only [I₀]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 (t : ℝ))
      (hk_cont.intervalIntegrable 0 (t : ℝ)), intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_comm]
  rw [hI₀]; ring

end BurstyGeneNetwork

/-! ### 3. Committed Public Errata Counterexample Theorems (`README.md#formalization-notes`) -/

private def erratumToggleKOn (i : Fin 2) (z : Fin 2 → ℝ≥0) : ℝ :=
  let u : ℝ := 2 - ∑ j : Fin 2, (if j = i then (0 : ℝ) else 1) * (z j : ℝ)
  (7 / 100 + (14 / 10) * Real.exp u) / (1 + Real.exp u)

private def erratumToggleNet : BurstyGeneNetwork 2 where
  d0 _ := 7 / 10
  s1 _ := 1
  d1 _ := 14 / 100
  b _ := 1 / 10
  kOn := erratumToggleKOn
  rateBound := 28 / 10
  d0_pos _ := by norm_num
  s1_nonneg _ := by norm_num
  d1_pos _ := by norm_num
  d0_ne_d1 _ := by norm_num
  b_pos _ := by norm_num
  kOn_continuous i := by
    unfold erratumToggleKOn
    have hexp := Real.continuous_exp.comp (by fun_prop : Continuous fun z : Fin 2 → ℝ≥0 ↦
      2 - ∑ j : Fin 2, (if j = i then (0 : ℝ) else 1) * (z j : ℝ))
    refine (continuous_const.add (continuous_const.mul hexp)).div (continuous_const.add hexp)
      fun z ↦ ?_
    linarith [Real.exp_pos (2 - ∑ j : Fin 2, (if j = i then (0 : ℝ) else 1) * (z j : ℝ))]
  kOn_nonneg i z := by
    dsimp only [erratumToggleKOn]
    have hden :
        0 < 1 + Real.exp (2 - ∑ j : Fin 2, (if j = i then (0 : ℝ) else 1) * (z j : ℝ)) := by
      linarith [Real.exp_pos (2 - ∑ j : Fin 2, (if j = i then (0 : ℝ) else 1) * (z j : ℝ))]
    positivity
  rateBound_pos := by norm_num
  sum_kOn_le_rateBound z := by
    rw [Fin.sum_univ_two]
    have hle : ∀ i : Fin 2, erratumToggleKOn i z ≤ 14 / 10 := fun i ↦ by
      dsimp only [erratumToggleKOn]
      set e := Real.exp (2 - ∑ j : Fin 2, (if j = i then (0 : ℝ) else 1) * (z j : ℝ))
      have hden : 0 < 1 + e := by positivity
      rw [div_le_iff₀ hden]; linarith
    linarith [hle 0, hle 1]

private def erratumSingleGeneNet : BurstyGeneNetwork 1 where
  d0 _ := 1
  s1 _ := 0
  d1 _ := 2
  b _ := 1
  kOn _ _ := 0
  rateBound := 1
  d0_pos _ := zero_lt_one
  s1_nonneg _ := le_rfl
  d1_pos _ := zero_lt_two
  d0_ne_d1 _ := by norm_num
  b_pos _ := zero_lt_one
  kOn_continuous _ := continuous_const
  kOn_nonneg _ _ := le_rfl
  rateBound_pos := zero_lt_one
  sum_kOn_le_rateBound _ := by simp

private def erratumDecayFun : ZeroAtInftyContinuousMap (GeneState 1) ℝ where
  toFun x := max (1 - (x.1 0 : ℝ)) 0 * max (1 - (x.2 0 : ℝ)) 0
  continuous_toFun := by fun_prop
  zero_at_infty' := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine Filter.mem_cocompact.mpr
      ⟨Metric.closedBall (0 : GeneState 1) 1, isCompact_closedBall _ _, fun x hx ↦ ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, Prod.dist_eq, not_le, lt_max_iff] at hx
    have hcoord : ∀ u : Fin 1 → ℝ≥0, 1 < dist u 0 → 1 < (u 0 : ℝ) := fun u hu ↦ by
      have hnot : ¬ dist u (0 : Fin 1 → ℝ≥0) ≤ 1 := not_le.mpr hu
      rw [dist_pi_le_iff zero_le_one] at hnot
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      simpa [NNReal.dist_eq, abs_of_nonneg (u 0).coe_nonneg] using hi
    have hzero : max (1 - (x.1 0 : ℝ)) 0 * max (1 - (x.2 0 : ℝ)) 0 = 0 := by
      rcases hx with hx1 | hx2
      · have h1 := hcoord x.1 hx1
        rw [max_eq_right (by linarith : 1 - (x.1 0 : ℝ) ≤ 0), zero_mul]
      · have h2 := hcoord x.2 hx2
        rw [max_eq_right (by linarith : 1 - (x.2 0 : ℝ) ≤ 0), mul_zero]
    rw [Set.mem_ofPred_eq, hzero, dist_self]; exact hε

private lemma integral_nnrealExp_neg_mul (c : ℝ) (hc : 0 < c) :
    (∫ u : ℝ≥0, Real.exp (-c * (u : ℝ)) ∂TauCeti.Probability.nnrealExpMeasure 1) = 1 / (1 + c) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hmp :
      MeasurePreserving NNReal.toReal (TauCeti.Probability.nnrealExpMeasure 1) (expMeasure 1) :=
    ⟨measurable_subtype_coe, BurstyGeneNetwork.nnrealExpMeasure_one_map_toReal_wt⟩
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (-c * x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have heq :
      (fun u : ℝ≥0 ↦ Real.exp (-c * (u : ℝ))) =
        fun u : ℝ≥0 ↦ (fun x : ℝ ↦ Real.exp (-c * x)) (u : ℝ) := rfl
  rw [heq, ← integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable, hmp.map_eq]
  have hmgf : (∫ x : ℝ, Real.exp (-c * x) ∂expMeasure 1) = mgf id (expMeasure 1) (-c) := by
    simp [mgf]
  rw [hmgf, TauCeti.Probability.mgf_id_expMeasure zero_lt_one (by linarith)]; ring

/-- **Erratum 1 counterexample (`article_simulation.tex`, line 319)**:
On the two-gene mutual-repression toggle switch network (`fig4`, $n = 2$) starting from
`x₀ = (0, 0)` at time `t = 1`, there exists an explicit sample path `ω : SimSample 2` with
`poissonCount 1 ω = 1` ($1 \in [T_1, T_2)$) where the pre-jump index $(Y_0, Z_0)$ written
at line 319 disagrees strictly with the true post-jump trajectory `pdmpState (0, 0) 1 ω`. -/
theorem erratum_postJump_index_counterexample :
    ∃ (net : BurstyGeneNetwork 2) (ω : SimSample 2),
      net.poissonCount 1 ω = 1 ∧
        net.jumpTime 1 ω ≤ 1 ∧
        1 < net.jumpTime 2 ω ∧
        net.flow (net.chainState (0, 0) 0 ω) (1 - net.jumpTime 1 ω) ≠
          net.pdmpState (0, 0) 1 ω := by
  let net : BurstyGeneNetwork 2 := erratumToggleNet
  let ω : SimSample 2 := (fun _ ↦ 2, fun _ ↦ 1, fun _ _ ↦ 1)
  have hlam_coe : (net.rateBoundNNReal : ℝ) = 28 / 10 := by
    rw [net.coe_rateBoundNNReal]; rfl
  have hcount1 : net.poissonCount 1 ω = 1 := by
    set T : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun j w ↦ w j
    set lam : ℝ≥0 := net.rateBoundNNReal
    have harr : ∀ k : ℕ, TauCeti.Probability.arrival T k ω.1 = (k : ℝ≥0) * 2 := fun k ↦ by
      simp [BurstyGeneNetwork.arrival_eq_sum_range_wt, T, ω]
    have hlim : Tendsto (fun k ↦ TauCeti.Probability.arrival T k ω.1) atTop atTop := by
      simp_rw [harr]; exact Tendsto.atTop_mul_const (by norm_num) tendsto_natCast_atTop_atTop
    have hc1 : TauCeti.Probability.renewalCountNat T (lam * 1) ω.1 = 1 := by
      rw [TauCeti.Probability.renewalCountNat_eq_iff hlim, harr 1, harr 2,
        ← NNReal.coe_le_coe, ← NNReal.coe_lt_coe]
      simp only [NNReal.coe_mul, NNReal.coe_one, NNReal.coe_natCast, NNReal.coe_ofNat, hlam_coe]
      norm_num
    have hc0 : TauCeti.Probability.renewalCountNat T 0 ω.1 = 0 := by
      rw [TauCeti.Probability.renewalCountNat_eq_iff hlim, harr 0, harr 1,
        ← NNReal.coe_le_coe, ← NNReal.coe_lt_coe]
      simp only [NNReal.coe_mul, NNReal.coe_zero, NNReal.coe_natCast, NNReal.coe_ofNat]
      norm_num
    rw [net.poissonCount_def, ProbabilityTheory.poissonCountingProcess_def]
    change TauCeti.Probability.renewalCountNat T (lam * 1) ω.1 -
      TauCeti.Probability.renewalCountNat T 0 ω.1 = 1
    rw [hc1, hc0]
  refine ⟨net, ω, hcount1, ?_, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, net.jumpTime_def, Finset.sum_range_one, net.interArrival_def]
    simp only [NNReal.coe_div, NNReal.coe_one, hlam_coe, ω]; norm_num
  · have hsum2 : ∑ j ∈ Finset.range 2, net.interArrival j ω =
        net.interArrival 0 ω + net.interArrival 1 ω := by
      simpa using Finset.sum_range_succ (fun j ↦ net.interArrival j ω) 1
    rw [← NNReal.coe_lt_coe, net.jumpTime_def, hsum2, net.interArrival_def, net.interArrival_def]
    simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, hlam_coe, ω]; norm_num
  · intro heq
    have hcoord := congr_arg (fun x : GeneState 2 ↦ (x.1 1 : ℝ)) heq
    have hflow0 : net.flow (0, 0) (net.interArrival 0 ω) = (0, 0) := by
      ext i <;> simp [net.couplingCoeff_def]
    have hsel :
        net.thinSelect (net.flow (net.chainState (0, 0) 0 ω) (net.interArrival 0 ω)).2
            (ω.2.1 0) = some 1 := by
      rw [net.chainState_zero, hflow0]; simp only [ω]; rw [net.thinSelect_eq_some_iff]
      have hcum2 : net.cumJumpProb 0 2 = 1 := net.cumJumpProb_eq_one 0
      have hsucc : net.cumJumpProb 0 2 = net.cumJumpProb 0 1 + net.jumpProb 0 (some 1) :=
        net.cumJumpProb_succ 0 1
      have hjp_pos : 0 < net.jumpProb 0 (some 1) := by
        rw [net.jumpProb_some]
        have hk_pos : 0 < net.kOn 1 0 := by
          dsimp only [net, erratumToggleNet, erratumToggleKOn]; positivity
        exact div_pos hk_pos net.rateBound_pos
      have h11 : (1 : ℕ) + 1 = 2 := rfl
      simp only [Fin.val_one, h11]; exact ⟨by linarith, hcum2.ge⟩
    have hchain1 :
        net.chainState (0, 0) 1 ω =
          BurstyGeneNetwork.burstShift 1 ((1 : ℝ) / (1 / 10)) (0, 0) := by
      rw [net.chainState_succ, net.stepState_of_thinSelect_some _ _ 1 hsel,
        net.chainState_zero, hflow0]
      rfl
    have hlhs :
        ((net.flow (net.chainState (0, 0) 0 ω) (1 - net.jumpTime 1 ω)).1 1 : ℝ) = 0 := by simp
    have hrhs : ((net.pdmpState (0, 0) 1 ω).1 1 : ℝ) =
        Real.exp (-(7 / 10 : ℝ) * ((1 - net.jumpTime 1 ω : ℝ≥0) : ℝ)) * 10 := by
      rw [net.pdmpState_def, hcount1, hchain1, BurstyGeneNetwork.flow_fst,
        BurstyGeneNetwork.coe_flowM_apply]
      have hd0 : net.d0 1 = 7 / 10 := rfl
      have hburst :
          ((BurstyGeneNetwork.burstShift 1 ((1 : ℝ) / (1 / 10))
              ((0 : Fin 2 → ℝ≥0), (0 : Fin 2 → ℝ≥0))).1 1 : ℝ) = 10 := by
        simp only [BurstyGeneNetwork.burstShift_fst, Function.update_self, Pi.zero_apply, zero_add]
        rw [Real.coe_toNNReal _ (by norm_num)]; norm_num
      rw [hd0, hburst]
    rw [hlhs, hrhs] at hcoord
    have hpos :
        0 < Real.exp (-(7 / 10 : ℝ) * ((1 - net.jumpTime 1 ω : ℝ≥0) : ℝ)) * 10 := by positivity
    linarith

/-- **Erratum 2 counterexample (`article_simulation.tex`, line 354)**:
For a one-gene network with zero burst rate ($k_{\mathrm{on}} = 0$, $d_0 = 1$, $d_1 = 2$,
$s_1 = 0$, $b = 1$, $\lambda = 1$) starting from $x_0 = (1, 0)$, replacing the independent
inter-arrival increment $U_1$ by $U_0$ in $\mathbb{E}_{x_0}[P f(Y_1, Z_1)]$ yields
$\mathbb{E}_{x_0}[K_{U_0} J f(Y_1, Z_1)] = \frac{2}{3} \neq \frac{3}{4} =
\mathbb{E}_{x_0}[P f(Y_1, Z_1)]$. -/
theorem erratum_interArrival_index_counterexample :
    ∃ (net : BurstyGeneNetwork 1) (x₀ : GeneState 1)
      (f : ZeroAtInftyContinuousMap (GeneState 1) ℝ),
      (∫ ω : SimSample 1, net.transitionOp f (net.chainState x₀ 1 ω) ∂simMeasure 1 = 3 / 4) ∧
        (∫ ω : SimSample 1,
          net.koopmanOp (net.interArrival 0 ω) (net.jumpOp f) (net.chainState x₀ 1 ω)
            ∂simMeasure 1 = 2 / 3) ∧
        (∫ ω : SimSample 1,
          net.koopmanOp (net.interArrival 0 ω) (net.jumpOp f) (net.chainState x₀ 1 ω)
            ∂simMeasure 1 ≠
          ∫ ω : SimSample 1, net.transitionOp f (net.chainState x₀ 1 ω) ∂simMeasure 1) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  let net : BurstyGeneNetwork 1 := erratumSingleGeneNet
  let x₀ : GeneState 1 := (fun _ ↦ 1, 0)
  let f : ZeroAtInftyContinuousMap (GeneState 1) ℝ := erratumDecayFun
  have hlam1 : net.rateBoundNNReal = 1 := by ext; simp [net, erratumSingleGeneNet]
  have hinter_eq : ∀ (k : ℕ) (ω : SimSample 1), net.interArrival k ω = ω.1 k := fun k ω ↦ by
    rw [net.interArrival_def, hlam1, div_one]
  have hthin_none : ∀ (z : Fin 1 → ℝ≥0) (r : ℝ), net.thinSelect z r = none := fun z r ↦ by
    rw [net.thinSelect_eq_none_iff]
    by_cases hr : r ≤ 1
    · refine Or.inl ?_; rw [net.jumpProb_none, net.totalKOn_def]; simpa [net,
      erratumSingleGeneNet] using hr
    · refine Or.inr fun i ⟨_, hle⟩ ↦ ?_
      have hi : i = 0 := Fin.eq_zero i; subst hi; simp only [Fin.val_zero, zero_add] at hle
      have h1 : net.cumJumpProb z 1 = 1 := net.cumJumpProb_eq_one z; linarith
  have hstep_eq : ∀ (x : GeneState 1) (step : ℝ≥0 × ℝ × (Fin 1 → ℝ≥0)),
      net.stepState x step = net.flow x step.1 :=
    fun x step ↦ net.stepState_of_thinSelect_none x step (hthin_none _ _)
  have hf_flow : ∀ t : ℝ≥0, f (net.flow x₀ t) = 1 - Real.exp (-(t : ℝ)) := fun t ↦ by
    have h1 : ((net.flow x₀ t).1 0 : ℝ) = Real.exp (-(t : ℝ)) := by
      simp [net, erratumSingleGeneNet, x₀]
    have h2 : ((net.flow x₀ t).2 0 : ℝ) = 0 := by
      simp [net, erratumSingleGeneNet, BurstyGeneNetwork.couplingCoeff_def, x₀]
    dsimp only [f, erratumDecayFun, ZeroAtInftyContinuousMap.coe_mk]; rw [h1, h2]; simp
  have heval : MeasurePreserving (fun ω : SimSample 1 ↦ ω.1 0) (simMeasure 1)
      (TauCeti.Probability.nnrealExpMeasure 1) :=
    (by rw [ProbabilityTheory.unitExpSeqLaw_def]; exact measurePreserving_eval_infinitePi _ 0 :
      MeasurePreserving (Function.eval 0) ProbabilityTheory.unitExpSeqLaw
        (TauCeti.Probability.nnrealExpMeasure 1)).comp
      ⟨measurable_fst, by rw [simMeasure_def]; simp⟩
  have hexp1_bound : ∀ u : ℝ≥0, |Real.exp (-(u : ℝ))| ≤ 1 := fun u ↦
    (abs_of_nonneg (Real.exp_nonneg _)).trans_le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr u.coe_nonneg))
  have hexp2_bound : ∀ u : ℝ≥0, |Real.exp (-2 * (u : ℝ))| ≤ 1 := fun u ↦
    (abs_of_nonneg (Real.exp_nonneg _)).trans_le
      (Real.exp_le_one_iff.mpr (by nlinarith [u.coe_nonneg]))
  have hI1 :
      (∫ ω : SimSample 1, net.transitionOp f (net.chainState x₀ 1 ω) ∂simMeasure 1) = 3 / 4 := by
    have hchain2 : ∀ ω : SimSample 1,
        f (net.chainState x₀ 2 ω) = 1 - Real.exp (-(ω.1 0 : ℝ)) * Real.exp (-(ω.1 1 : ℝ)) :=
      fun ω ↦ by
        rw [net.chainState_succ, hstep_eq, net.chainState_succ, hstep_eq, net.chainState_zero,
          hinter_eq 0 ω, hinter_eq 1 ω, net.flow_add, hf_flow]
        simp [Real.exp_add, mul_comm]
    change (∫ ω : SimSample 1, net.transitionOp f (net.chainState x₀ 1 ω) ∂simMeasure 1) = 3 / 4
    rw [← net.integral_chainState_succ 1 x₀ f]; simp_rw [hchain2]
    set μStep : Measure (ℝ≥0 × ℝ × (Fin 1 → ℝ≥0)) :=
      (TauCeti.Probability.nnrealExpMeasure 1).prod (unifUnitLaw.prod (burstStepLaw 1))
    let G : (ℝ≥0 × ℝ × (Fin 1 → ℝ≥0)) × SimSample 1 → ℝ :=
      fun p ↦ Real.exp (-(p.1.1 : ℝ)) * Real.exp (-(p.2.1 0 : ℝ))
    have hG_meas : Measurable G :=
      (Real.continuous_exp.measurable.comp
          (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).neg).mul
        (Real.continuous_exp.measurable.comp
          (measurable_subtype_coe.comp
            ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))).neg)
    have hG_int : Integrable G (μStep.prod (simMeasure 1)) := by
      refine Integrable.of_bound hG_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
      dsimp only [G]; rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hexp1_bound p.1.1) (hexp1_bound (p.2.1 0))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hint_prod :
        Integrable (fun ω : SimSample 1 ↦ Real.exp (-(ω.1 0 : ℝ)) * Real.exp (-(ω.1 1 : ℝ)))
          (simMeasure 1) := by
      refine Integrable.of_bound
        ((Real.continuous_exp.measurable.comp
          (measurable_subtype_coe.comp ((measurable_pi_apply 0).comp measurable_fst)).neg).mul
          (Real.continuous_exp.measurable.comp
            (measurable_subtype_coe.comp
              ((measurable_pi_apply 1).comp measurable_fst)).neg)).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hexp1_bound (ω.1 0)) (hexp1_bound (ω.1 1))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [integral_sub (integrable_const 1) hint_prod, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hcomp :
        (fun ω : SimSample 1 ↦ Real.exp (-(ω.1 0 : ℝ)) * Real.exp (-(ω.1 1 : ℝ))) =
          fun ω : SimSample 1 ↦ G ((ω.1 0, ω.2.1 0, ω.2.2 0), shiftSample ω) := by
      funext ω; simp [G, shiftSample_def]
    have hmp := measurePreserving_head_shiftSample 1
    have hsplit_int :
        (∫ ω : SimSample 1, Real.exp (-(ω.1 0 : ℝ)) * Real.exp (-(ω.1 1 : ℝ)) ∂simMeasure 1) =
          (∫ u : ℝ≥0, Real.exp (-(u : ℝ)) ∂TauCeti.Probability.nnrealExpMeasure 1) *
            (∫ u : ℝ≥0, Real.exp (-(u : ℝ)) ∂TauCeti.Probability.nnrealExpMeasure 1) := by
      rw [hcomp, ← integral_map hmp.measurable.aemeasurable hG_meas.aestronglyMeasurable,
        hmp.map_eq,
        integral_prod G hG_int]
      have hmeas_e : Measurable (fun u : ℝ≥0 ↦ Real.exp (-(u : ℝ))) :=
        Real.continuous_exp.measurable.comp measurable_subtype_coe.neg
      have hinner : ∀ step : ℝ≥0 × ℝ × (Fin 1 → ℝ≥0),
          (∫ ω' : SimSample 1, G (step, ω') ∂simMeasure 1) =
            Real.exp (-(step.1 : ℝ)) *
              (∫ u : ℝ≥0, Real.exp (-(u : ℝ)) ∂TauCeti.Probability.nnrealExpMeasure 1) :=
        fun step ↦ by
          dsimp only [G]
          rw [integral_const_mul, ← heval.map_eq,
            integral_map heval.measurable.aemeasurable hmeas_e.aestronglyMeasurable]
      simp_rw [hinner, integral_mul_const]
      congr 1
      have hfst : MeasurePreserving (Prod.fst : ℝ≥0 × ℝ × (Fin 1 → ℝ≥0) → ℝ≥0)
          μStep (TauCeti.Probability.nnrealExpMeasure 1) :=
        ⟨measurable_fst, by simp [μStep]⟩
      rw [← hfst.map_eq, integral_map hfst.measurable.aemeasurable hmeas_e.aestronglyMeasurable]
    have hexp1 :
        (∫ u : ℝ≥0, Real.exp (-(u : ℝ)) ∂TauCeti.Probability.nnrealExpMeasure 1) = 1 / 2 := by
      simpa using (integral_nnrealExp_neg_mul 1 zero_lt_one).trans
        (by norm_num : (1 : ℝ) / (1 + 1) = 1 / 2)
    rw [hsplit_int, hexp1]; norm_num
  have hI2 :
      (∫ ω : SimSample 1,
        net.koopmanOp (net.interArrival 0 ω) (net.jumpOp f) (net.chainState x₀ 1 ω)
          ∂simMeasure 1) = 2 / 3 := by
    have hjump_eq : net.jumpOp f = f := by
      ext x; rw [BurstyGeneNetwork.jumpOp_apply, BurstyGeneNetwork.jumpFun_def,
        net.jumpProb_none, net.totalKOn_def]; simp [net, erratumSingleGeneNet]
    have hbody : ∀ ω : SimSample 1,
        net.koopmanOp (net.interArrival 0 ω) (net.jumpOp f) (net.chainState x₀ 1 ω) =
          1 - Real.exp (-2 * (ω.1 0 : ℝ)) := fun ω ↦ by
      rw [hjump_eq, net.koopmanOp_apply, net.chainState_succ, hstep_eq, net.chainState_zero,
        hinter_eq 0 ω, net.flow_add, hf_flow]
      congr 1; simp only [NNReal.coe_add]; ring_nf
    simp_rw [hbody]
    have hmeas_2 : Measurable (fun u : ℝ≥0 ↦ 1 - Real.exp (-2 * (u : ℝ))) :=
      measurable_const.sub
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_subtype_coe))
    have hcomp_2 :
        (fun ω : SimSample 1 ↦ 1 - Real.exp (-2 * (ω.1 0 : ℝ))) =
          fun ω : SimSample 1 ↦ (fun u : ℝ≥0 ↦ 1 - Real.exp (-2 * (u : ℝ))) (ω.1 0) := rfl
    rw [hcomp_2, ← integral_map heval.measurable.aemeasurable hmeas_2.aestronglyMeasurable,
      heval.map_eq]
    have hint_e :
        Integrable (fun u : ℝ≥0 ↦ Real.exp (-2 * (u : ℝ)))
          (TauCeti.Probability.nnrealExpMeasure 1) :=
      Integrable.of_bound
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_subtype_coe)).aestronglyMeasurable
        1 (ae_of_all _ fun u ↦ (Real.norm_eq_abs _).trans_le (hexp2_bound u))
    rw [integral_sub (integrable_const 1) hint_e, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [integral_nnrealExp_neg_mul 2 zero_lt_two]; norm_num
  exact ⟨net, x₀, f, hI1, hI2, by rw [hI1, hI2]; norm_num⟩

end

end Papers.arxiv_2507_01922
