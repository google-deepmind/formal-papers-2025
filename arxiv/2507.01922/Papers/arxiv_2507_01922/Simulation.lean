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

public import Papers.arxiv_2507_01922.Operators
public import PaperLib.Probability.LevyProcess.ConvSemigroup
public import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Independence.InfinitePi

/-!
# Explicit Stochastic Construction and Exact Simulation Algorithm

This module constructs the canonical probability space carrying the homogeneous Poisson clock
$(N(t))_{t \ge 0}$ of intensity $\lambda$, the discrete-time embedded Markov chain
$(Y_k, Z_k)_{k \ge 0}$, the piecewise-deterministic Markov process $(Y(t), Z(t))_{t \ge 0}$, and
the thinning simulation procedure (`algo1`) of Gaillard and Herbach (`arXiv:2507.01922v3`):

* `SimSample`, `simMeasure`: canonical product probability space of unit exponential clock
  increments, uniform thinning variables on $(0, 1]$, and unit exponential burst variables.
* `thinSelect`, `stepState`: thinning selection $\mathcal{P}(z)$ on `Option (Fin n)` and single
  embedded transition step, proving $\mathbb{E}_{y,z}[f(Y_1, Z_1) \mid U_1 = u] = K_u J f(y, z)$
  and $\mathbb{E}_{y,z}[f(Y_1, Z_1)] = P f(y, z)$.
* `chainState`, `pdmpState`: recursive Markov chain $(Y_k, Z_k)_{k \ge 0}$ and continuous-time
  process $(Y(t), Z(t)) = \varphi(Y_k, Z_k, t - T_k)$ for $t \in [T_k, T_{k+1})$.
* `simulateAlgo1`, `ae_simulateAlgo1_eq_pdmpState`: step-bounded implementation of Algorithm 1
  (`algo1`) and proof that it terminates in finitely many iterations and reproduces
  $(Y(t), Z(t))$ almost surely.

## Source correspondence

* `article_simulation.tex` Section 3 (`sec_algorithm`, lines 207–251): first-jump survival
  formula (`eq_waiting_time`, line 209), thinning distribution (`eq_jump_probability`,
  lines 220–224), and simulation algorithm (`algo1`, lines 230–251).
* `article_simulation.tex` Section 5 (`sec_proof`, lines 308–344): explicit construction of
  $(Y_k, Z_k)_{k \ge 0}$ and $(Y(t), Z(t))_{t \ge 0}$, and Markov transition identity for $P$.

## Formalization Notes

* In `article_simulation.tex` line 319, the continuous-time trajectory on $[T_k, T_{k+1})$ is
  written $\varphi(y_{k-1}, z_{k-1}, t - T_k)$ with index $k - 1$; as stated in line 308 and
  illustrated in Figure 3 (`figure3.pdf`), the post-jump state at $T_k$ is $(Y_k, Z_k)$, so
  $(Y(t), Z(t)) = \varphi(Y_k, Z_k, t - T_k)$.
-/

public section

namespace Papers.arxiv_2507_01922

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

noncomputable section

/-! ### Canonical Simulation Sample Space and Product Measure -/

/-- Sample space $\mathbb{R}_{\ge 0}^{\mathbb{N}} \times \mathbb{R}^{\mathbb{N}} \times
(\mathbb{R}_{\ge 0}^n)^{\mathbb{N}}$ carrying the Poisson clock increments, uniform thinning
draws, and burst size draws. -/
abbrev SimSample (n : ℕ) : Type :=
  (ℕ → ℝ≥0) × (ℕ → ℝ) × (ℕ → Fin n → ℝ≥0)

/-- Uniform probability measure on $(0, 1]$ used for thinning decisions. -/
def unifUnitLaw : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

theorem unifUnitLaw_def :
    unifUnitLaw = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  unfold unifUnitLaw
  rfl

instance isProbabilityMeasure_unifUnitLaw : IsProbabilityMeasure unifUnitLaw where
  measure_univ := by
    rw [unifUnitLaw_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]

/-- Product probability law of i.i.d. $\mathrm{Uniform}(0, 1]$ thinning variables. -/
def unifSeqLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ unifUnitLaw

instance isProbabilityMeasure_unifSeqLaw : IsProbabilityMeasure unifSeqLaw := by
  rw [unifSeqLaw]
  infer_instance

/-- Joint law of $n$ independent unit-rate exponential burst variables on `Fin n → ℝ≥0`. -/
def burstStepLaw (n : ℕ) : Measure (Fin n → ℝ≥0) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.nnrealExpMeasure 1

instance isProbabilityMeasure_burstStepLaw (n : ℕ) : IsProbabilityMeasure (burstStepLaw n) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  rw [burstStepLaw]
  infer_instance

/-- Product probability law of i.i.d. burst-size vectors in `ℕ → Fin n → ℝ≥0`. -/
def burstExpSeqLaw (n : ℕ) : Measure (ℕ → Fin n → ℝ≥0) :=
  Measure.infinitePi fun _ : ℕ ↦ burstStepLaw n

instance isProbabilityMeasure_burstExpSeqLaw (n : ℕ) : IsProbabilityMeasure (burstExpSeqLaw n) := by
  rw [burstExpSeqLaw]
  infer_instance

/-- Canonical product probability measure on `SimSample n`. -/
def simMeasure (n : ℕ) : Measure (SimSample n) :=
  ProbabilityTheory.unitExpSeqLaw.prod (unifSeqLaw.prod (burstExpSeqLaw n))

theorem simMeasure_def (n : ℕ) :
    simMeasure n = ProbabilityTheory.unitExpSeqLaw.prod (unifSeqLaw.prod (burstExpSeqLaw n)) := by
  unfold simMeasure
  rfl

instance isProbabilityMeasure_simMeasure (n : ℕ) : IsProbabilityMeasure (simMeasure n) := by
  rw [simMeasure]
  infer_instance

/-- Tail shift dropping step $0$ of a simulation sample $\omega$. -/
def shiftSample {n : ℕ} (ω : SimSample n) : SimSample n :=
  (fun k ↦ ω.1 (k + 1), fun k ↦ ω.2.1 (k + 1), fun k ↦ ω.2.2 (k + 1))

theorem shiftSample_def {n : ℕ} (ω : SimSample n) :
    shiftSample ω = (fun k ↦ ω.1 (k + 1), fun k ↦ ω.2.1 (k + 1), fun k ↦ ω.2.2 (k + 1)) := by
  unfold shiftSample
  rfl

private lemma infinitePi_head_tail_measurePreserving {β : Type*} [MeasurableSpace β]
    (μ : Measure β) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : ℕ → β ↦ (x 0, fun k ↦ x (k + 1)))
      (Measure.infinitePi fun _ : ℕ ↦ μ)
      (μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)) where
  measurable := (measurable_pi_apply 0).prodMk
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
  map_eq := by
    have hdisj : Disjoint (Set.range (fun _ : Unit ↦ (0 : ℕ))) (Set.range Nat.succ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, rfl⟩ ⟨k, hk⟩
      exact Nat.succ_ne_zero k hk
    have hpair := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ μ)
      Nat.succ_injective hdisj
    have hmc : Measurable (fun (b : β) (_ : Unit) ↦ b) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    have heval : ((Measure.infinitePi fun _ : ℕ ↦ μ).map fun x (_ : Unit) ↦ x 0) =
        μ.map (fun b (_ : Unit) ↦ b) := by
      have hcomp0 : (fun x : ℕ → β ↦ fun _ : Unit ↦ x 0) =
          (fun b (_ : Unit) ↦ b) ∘ (fun x : ℕ → β ↦ x 0) := rfl
      rw [hcomp0, ← Measure.map_map hmc (measurable_pi_apply 0),
        Measure.infinitePi_map_eval]
    have hmp_unit :
        MeasurePreserving (fun f : Unit → β ↦ f ()) (μ.map (fun b (_ : Unit) ↦ b)) μ :=
      ⟨measurable_pi_apply (), by
        rw [Measure.map_map (measurable_pi_apply ()) hmc]
        exact Measure.map_id⟩
    have hcomp :
        (fun x : ℕ → β ↦ (x 0, fun k ↦ x (k + 1))) =
          (fun p : (Unit → β) × (ℕ → β) ↦ (p.1 (), p.2)) ∘
            (fun x : ℕ → β ↦ (fun _ : Unit ↦ x 0, fun k ↦ x (k + 1))) :=
      rfl
    have hproj : Measurable (fun p : (Unit → β) × (ℕ → β) ↦ (p.1 (), p.2)) :=
      ((measurable_pi_apply ()).comp measurable_fst).prodMk measurable_snd
    rw [hcomp, ← Measure.map_map hproj
      ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply 0).prodMk
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))), hpair, heval]
    exact (hmp_unit.prod (MeasurePreserving.id _)).map_eq

private lemma measurePreserving_prod_assoc
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ξ : Measure γ)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ξ] :
    MeasurePreserving (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × β × γ)
      ((μ.prod ν).prod ξ) (μ.prod (ν.prod ξ)) where
  measurable := MeasurableEquiv.prodAssoc.measurable
  map_eq := by
    classical
    let f : (α × β) × γ → α × β × γ := MeasurableEquiv.prodAssoc
    have hf : Measurable f := MeasurableEquiv.prodAssoc.measurable
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hf (MeasurableSet.prod hs ht),
      Measure.prod_apply ((MeasurableSet.prod hs ht).preimage hf)]
    have hpre : ∀ a : α,
        Prod.mk a ⁻¹' (s ×ˢ t) = if a ∈ s then t else ∅ := by
      intro a
      ext q
      by_cases ha : a ∈ s <;> simp [ha]
    have hlhs :
        (∫⁻ p : α × β, ξ (Prod.mk p ⁻¹' (f ⁻¹' (s ×ˢ t))) ∂(μ.prod ν)) =
          ∫⁻ a : α, ∫⁻ b : β, ξ (Prod.mk (a, b) ⁻¹' (f ⁻¹' (s ×ˢ t))) ∂ν ∂μ := by
      refine lintegral_prod _ ?_
      exact (measurable_measure_prodMk_left ((MeasurableSet.prod hs ht).preimage hf)).aemeasurable
    have hpre2 : ∀ (a : α) (b : β),
        Prod.mk (a, b) ⁻¹' (f ⁻¹' (s ×ˢ t)) = Prod.mk b ⁻¹' (Prod.mk a ⁻¹' (s ×ˢ t)) :=
      fun _ _ ↦ rfl
    have hrhs : μ s * (ν.prod ξ) t = ∫⁻ a : α, s.indicator (fun _ ↦ (ν.prod ξ) t) a ∂μ := by
      rw [lintegral_indicator_const hs, mul_comm]
    rw [hlhs, hrhs]
    refine lintegral_congr fun a ↦ ?_
    simp_rw [hpre2, hpre a]
    by_cases ha : a ∈ s
    · simp only [ha, ↓reduceIte, Set.indicator_of_mem]
      rw [Measure.prod_apply ht]
    · simp only [ha, ↓reduceIte, Set.indicator_of_notMem, not_false_eq_true,
        Set.preimage_empty, measure_empty, lintegral_zero]

private lemma measurePreserving_prod_assoc_symm
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ξ : Measure γ)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ξ] :
    MeasurePreserving (MeasurableEquiv.prodAssoc.symm : α × β × γ ≃ᵐ (α × β) × γ)
      (μ.prod (ν.prod ξ)) ((μ.prod ν).prod ξ) :=
  (measurePreserving_prod_assoc μ ν ξ).symm

private lemma measurePreserving_prod_swap
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] :
    MeasurePreserving (Prod.swap : α × β → β × α) (μ.prod ν) (ν.prod μ) :=
  ⟨measurable_swap, Measure.prod_swap⟩

private lemma measurePreserving_rearrange3
    {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₃]
    [MeasurableSpace β₁] [MeasurableSpace β₂] [MeasurableSpace β₃]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (μ₃ : Measure α₃)
    (ν₁ : Measure β₁) (ν₂ : Measure β₂) (ν₃ : Measure β₃)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₃] :
    MeasurePreserving
      (fun p : (α₁ × β₁) × (α₂ × β₂) × (α₃ × β₃) ↦
        ((p.1.1, p.2.1.1, p.2.2.1), (p.1.2, p.2.1.2, p.2.2.2)))
      ((μ₁.prod ν₁).prod ((μ₂.prod ν₂).prod (μ₃.prod ν₃)))
      ((μ₁.prod (μ₂.prod μ₃)).prod (ν₁.prod (ν₂.prod ν₃))) := by
  have step1 := measurePreserving_prod_assoc μ₁ ν₁ ((μ₂.prod ν₂).prod (μ₃.prod ν₃))
  have sub2a := measurePreserving_prod_assoc μ₂ ν₂ (μ₃.prod ν₃)
  have sub2b1 := measurePreserving_prod_assoc_symm ν₂ μ₃ ν₃
  have sub2b2 := (measurePreserving_prod_swap ν₂ μ₃).prod (MeasurePreserving.id ν₃)
  have sub2b3 := measurePreserving_prod_assoc μ₃ ν₂ ν₃
  have sub2b := (MeasurePreserving.id μ₂).prod (sub2b3.comp (sub2b2.comp sub2b1))
  have sub2c := measurePreserving_prod_assoc_symm μ₂ μ₃ (ν₂.prod ν₃)
  have sub2 := sub2c.comp (sub2b.comp sub2a)
  have step2 := (MeasurePreserving.id μ₁).prod ((MeasurePreserving.id ν₁).prod sub2)
  have sub3 := (measurePreserving_prod_assoc (μ₂.prod μ₃) ν₁ (ν₂.prod ν₃)).comp
    (((measurePreserving_prod_swap ν₁ (μ₂.prod μ₃)).prod
        (MeasurePreserving.id (ν₂.prod ν₃))).comp
      (measurePreserving_prod_assoc_symm ν₁ (μ₂.prod μ₃) (ν₂.prod ν₃)))
  have step3 := (MeasurePreserving.id μ₁).prod sub3
  have step4 := measurePreserving_prod_assoc_symm μ₁ (μ₂.prod μ₃) (ν₁.prod (ν₂.prod ν₃))
  exact step4.comp (step3.comp (step2.comp step1))

/-- Splitting step $0$ from the shifted tail `shiftSample ω` is measure-preserving. -/
theorem measurePreserving_head_shiftSample (n : ℕ) :
    MeasurePreserving (fun ω : SimSample n ↦ ((ω.1 0, ω.2.1 0, ω.2.2 0), shiftSample ω))
      (simMeasure n)
      (((TauCeti.Probability.nnrealExpMeasure 1).prod (unifUnitLaw.prod (burstStepLaw n))).prod
        (simMeasure n)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have h1 := infinitePi_head_tail_measurePreserving (TauCeti.Probability.nnrealExpMeasure 1)
  have h2 := infinitePi_head_tail_measurePreserving unifUnitLaw
  have h3 := infinitePi_head_tail_measurePreserving (burstStepLaw n)
  have hprod := h1.prod (h2.prod h3)
  have hrearr := measurePreserving_rearrange3
    (TauCeti.Probability.nnrealExpMeasure 1) unifUnitLaw (burstStepLaw n)
    (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1)
    (Measure.infinitePi fun _ : ℕ ↦ unifUnitLaw)
    (Measure.infinitePi fun _ : ℕ ↦ burstStepLaw n)
  have hres := hrearr.comp hprod
  unfold simMeasure unifSeqLaw burstExpSeqLaw
  rw [ProbabilityTheory.unitExpSeqLaw_def]
  exact hres

/-! ### First-Jump Survival Differential Equation and Thinning Selection -/

namespace BurstyGeneNetwork

variable {n : ℕ} (net : BurstyGeneNetwork n)

/-- Global Poisson clock bound $\lambda$ as an `ℝ≥0` value. -/
def rateBoundNNReal : ℝ≥0 :=
  ⟨net.rateBound, net.rateBound_pos.le⟩

@[simp]
theorem coe_rateBoundNNReal : (net.rateBoundNNReal : ℝ) = net.rateBound := by
  unfold rateBoundNNReal
  rfl

theorem rateBoundNNReal_pos : (0 : ℝ≥0) < net.rateBoundNNReal :=
  net.rateBound_pos

/-- Differential hazard characterization of `waitingTimeSurvival` (`eq_waiting_time`, line 209):
$\frac{d}{dt} \mathbb{P}_{y,z}(T_1 > t) =
-\bigl(\sum_{i=1}^n k_{\mathrm{on},i}(\varphi_{\mathrm{P}}(y, z, t))\bigr)
\mathbb{P}_{y,z}(T_1 > t)$. -/
theorem waitingTimeSurvival_hasDerivAt (x : GeneState n) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Real.exp (-∫ τ in (0 : ℝ)..s, net.totalKOn (net.flowP x.1 x.2 τ.toNNReal)))
      (-(net.totalKOn (net.flowP x.1 x.2 t.toNNReal)) *
        Real.exp (-∫ τ in (0 : ℝ)..t, net.totalKOn (net.flowP x.1 x.2 τ.toNNReal))) t := by
  have hcont : Continuous (fun τ : ℝ ↦ net.totalKOn (net.flowP x.1 x.2 τ.toNNReal)) := by
    have heq : (fun τ : ℝ ↦ net.totalKOn (net.flowP x.1 x.2 τ.toNNReal)) =
        fun τ : ℝ ↦ net.totalKOn (net.flow x τ.toNNReal).2 := by
      funext τ; simp
    rw [heq]
    exact net.continuous_totalKOn.comp
      (continuous_snd.comp
        (net.continuous_flow.comp (continuous_const.prodMk continuous_real_toNNReal)))
  have hint := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  simpa [mul_comm] using hint.neg.exp

/-- Cumulative thinning probability up to gene index `m`:
$p_0(z) + \sum_{j < m} p_{j+1}(z)$. -/
def cumJumpProb (z : Fin n → ℝ≥0) (m : ℕ) : ℝ :=
  net.jumpProb z none +
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), net.jumpProb z (some j)

@[simp]
theorem cumJumpProb_zero (z : Fin n → ℝ≥0) :
    net.cumJumpProb z 0 = net.jumpProb z none := by
  simp [cumJumpProb]

theorem cumJumpProb_succ (z : Fin n → ℝ≥0) (i : Fin n) :
    net.cumJumpProb z ((i : ℕ) + 1) = net.cumJumpProb z (i : ℕ) + net.jumpProb z (some i) := by
  unfold cumJumpProb
  have hfilt :
      Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ) + 1) =
        insert i (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)) := by
    simp
  rw [hfilt, Finset.sum_insert hnotmem]
  ring

theorem cumJumpProb_le_one (z : Fin n → ℝ≥0) (m : ℕ) :
    net.cumJumpProb z m ≤ 1 := by
  have hsub :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), net.jumpProb z (some j) ≤
        ∑ j : Fin n, net.jumpProb z (some j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ ↦ net.jumpProb_nonneg z (some j))
  have h1 : net.jumpProb z none + ∑ j : Fin n, net.jumpProb z (some j) = 1 := by
    rw [← Fintype.sum_option, net.sum_jumpProb_eq_one]
  unfold cumJumpProb
  linarith

theorem cumJumpProb_nonneg (z : Fin n → ℝ≥0) (m : ℕ) :
    0 ≤ net.cumJumpProb z m :=
  add_nonneg (net.jumpProb_nonneg z none)
    (Finset.sum_nonneg fun j _ ↦ net.jumpProb_nonneg z (some j))

theorem cumJumpProb_mono (z : Fin n → ℝ≥0) :
    Monotone (net.cumJumpProb z) := by
  intro a b hab
  have hsub :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < a), net.jumpProb z (some j) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < b), net.jumpProb z (some j) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ net.jumpProb_nonneg z (some j))
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  unfold cumJumpProb
  linarith

@[simp]
theorem cumJumpProb_eq_one (z : Fin n → ℝ≥0) :
    net.cumJumpProb z n = 1 := by
  unfold cumJumpProb
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n) = Finset.univ := by
    ext j; simp
  rw [hfilt, ← Fintype.sum_option, net.sum_jumpProb_eq_one]

/-- Inverse-CDF thinning selector mapping $r \in (0, 1]$ to `Option (Fin n)` with law
$\mathcal{P}(z)$ (`eq_jump_probability`, lines 220–224). -/
def thinSelect (z : Fin n → ℝ≥0) (r : ℝ) : Option (Fin n) :=
  if r ≤ net.jumpProb z none then none
  else
    match (Finset.univ.filter fun i : Fin n ↦
      net.cumJumpProb z (i : ℕ) < r ∧ r ≤ net.cumJumpProb z ((i : ℕ) + 1)).min with
    | ⊤ => none
    | (i : Fin n) => some i

theorem thinSelect_eq_some_iff (z : Fin n → ℝ≥0) (r : ℝ) (i : Fin n) :
    net.thinSelect z r = some i ↔
      net.cumJumpProb z (i : ℕ) < r ∧ r ≤ net.cumJumpProb z ((i : ℕ) + 1) := by
  unfold thinSelect
  constructor
  · intro hr
    split_ifs at hr with hle
    cases hmin : (Finset.univ.filter fun j : Fin n ↦
      net.cumJumpProb z (j : ℕ) < r ∧ r ≤ net.cumJumpProb z ((j : ℕ) + 1)).min with
    | top =>
      rw [hmin] at hr
      cases hr
    | coe j =>
      rw [hmin] at hr
      cases hr
      have hmem := Finset.mem_of_min hmin
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem
  · rintro ⟨hgt, hle⟩
    have hnot_le : ¬ r ≤ net.jumpProb z none := by
      have h0 : net.jumpProb z none ≤ net.cumJumpProb z (i : ℕ) := by
        rw [← net.cumJumpProb_zero z]
        exact net.cumJumpProb_mono z (Nat.zero_le _)
      linarith
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_le)]
    have hfilt :
        (Finset.univ.filter fun j : Fin n ↦
          net.cumJumpProb z (j : ℕ) < r ∧ r ≤ net.cumJumpProb z ((j : ℕ) + 1)) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨hj1, hj2⟩ ↦ ?_, ?_⟩
      · ext
        by_contra hne_val
        rcases lt_or_gt_of_ne hne_val with hlt | hgt'
        · have hle_c : net.cumJumpProb z ((j : ℕ) + 1) ≤ net.cumJumpProb z (i : ℕ) :=
            net.cumJumpProb_mono z (Nat.succ_le_of_lt hlt)
          linarith
        · have hle_c : net.cumJumpProb z ((i : ℕ) + 1) ≤ net.cumJumpProb z (j : ℕ) :=
            net.cumJumpProb_mono z (Nat.succ_le_of_lt hgt')
          linarith
      · rintro rfl
        exact ⟨hgt, hle⟩
    rw [hfilt, Finset.min_singleton]

theorem thinSelect_eq_none_iff (z : Fin n → ℝ≥0) (r : ℝ) :
    net.thinSelect z r = none ↔
      r ≤ net.jumpProb z none ∨
        ∀ i : Fin n, ¬(net.cumJumpProb z (i : ℕ) < r ∧ r ≤ net.cumJumpProb z ((i : ℕ) + 1)) := by
  constructor
  · intro hr
    by_cases hle : r ≤ net.jumpProb z none
    · exact Or.inl hle
    · refine Or.inr fun i hi ↦ ?_
      have hsome := (net.thinSelect_eq_some_iff z r i).mpr hi
      rw [hr] at hsome
      cases hsome
  · rintro (hle | hall)
    · unfold thinSelect
      exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
    · cases hopt : net.thinSelect z r with
      | none => rfl
      | some i =>
        exact absurd ((net.thinSelect_eq_some_iff z r i).mp hopt) (hall i)

theorem measurable_thinSelect_comp {α : Type*} [MeasurableSpace α]
    (fz : α → Fin n → ℝ≥0) (hfz : Measurable fz) (fr : α → ℝ) (hfr : Measurable fr) :
    @Measurable α (Option (Fin n)) _ ⊤ (fun a ↦ net.thinSelect (fz a) (fr a)) := by
  have hcum : ∀ m : ℕ, Measurable (fun a ↦ net.cumJumpProb (fz a) m) := fun m ↦ by
    unfold cumJumpProb
    refine ((net.continuous_jumpProb none).measurable.comp hfz).add ?_
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact (net.continuous_jumpProb (some j)).measurable.comp hfz
  have hsingle : ∀ opt : Option (Fin n),
      MeasurableSet {a | net.thinSelect (fz a) (fr a) = opt} := by
    intro opt
    cases opt with
    | none =>
      have heq : {a | net.thinSelect (fz a) (fr a) = none} =
          {a | fr a ≤ net.jumpProb (fz a) none} ∪
            ⋂ i : Fin n, {a | ¬(net.cumJumpProb (fz a) (i : ℕ) < fr a ∧
              fr a ≤ net.cumJumpProb (fz a) ((i : ℕ) + 1))} := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iInter, net.thinSelect_eq_none_iff]
      rw [heq]
      refine (measurableSet_le hfr ((net.continuous_jumpProb none).measurable.comp hfz)).union ?_
      refine MeasurableSet.iInter fun i ↦ ?_
      exact ((measurableSet_lt (hcum i) hfr).inter (measurableSet_le hfr (hcum (i + 1)))).compl
    | some i =>
      have heq : {a | net.thinSelect (fz a) (fr a) = some i} =
          {a | net.cumJumpProb (fz a) (i : ℕ) < fr a ∧
            fr a ≤ net.cumJumpProb (fz a) ((i : ℕ) + 1)} := by
        ext a
        simp only [Set.mem_ofPred_eq, net.thinSelect_eq_some_iff]
      rw [heq]
      exact (measurableSet_lt (hcum i) hfr).inter (measurableSet_le hfr (hcum (i + 1)))
  intro s _
  have hs_eq : (fun a ↦ net.thinSelect (fz a) (fr a)) ⁻¹' s =
      ⋃ opt ∈ s, {a | net.thinSelect (fz a) (fr a) = opt} := by
    ext a
    simp
  rw [hs_eq]
  exact MeasurableSet.biUnion (Set.to_countable s) fun opt _ ↦ hsingle opt

theorem unifUnitLaw_thinSelect (z : Fin n → ℝ≥0) (opt : Option (Fin n)) :
    unifUnitLaw {r : ℝ | net.thinSelect z r = opt} = ENNReal.ofReal (net.jumpProb z opt) := by
  have hmeas : MeasurableSet {r : ℝ | net.thinSelect z r = opt} :=
    (net.measurable_thinSelect_comp (fun _ ↦ z) measurable_const id measurable_id)
      (by trivial : MeasurableSet[⊤] {opt})
  rw [unifUnitLaw_def, Measure.restrict_apply hmeas]
  cases opt with
  | none =>
    have hinter : {r : ℝ | net.thinSelect z r = none} ∩ Set.Ioc 0 1 =
        Set.Ioc 0 (net.jumpProb z none) := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, net.thinSelect_eq_none_iff]
      constructor
      · rintro ⟨hle | hall, hr0, hr1⟩
        · exact ⟨hr0, hle⟩
        · by_cases hp0 : r ≤ net.jumpProb z none
          · exact ⟨hr0, hp0⟩
          · exfalso
            have hex : ∃ m : ℕ, m ≤ n ∧ r ≤ net.cumJumpProb z m :=
              ⟨n, le_rfl, by simpa using hr1⟩
            let m₀ := Nat.find hex
            have hm₀_spec := Nat.find_spec hex
            have hm₀_ne : m₀ ≠ 0 := by
              intro h0
              have hle0 : r ≤ net.cumJumpProb z m₀ := hm₀_spec.2
              rw [h0, net.cumJumpProb_zero] at hle0
              exact hp0 hle0
            obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_ne
            have hk_lt_n : k < n := by omega
            have hk_not : ¬ r ≤ net.cumJumpProb z k := by
              intro hle_k
              have hlt_m₀ : k < m₀ := by omega
              exact Nat.find_min hex hlt_m₀ ⟨by omega, hle_k⟩
            push Not at hk_not
            have hm₀_le : r ≤ net.cumJumpProb z (k + 1) := by
              have hle_m : r ≤ net.cumJumpProb z m₀ := hm₀_spec.2
              rwa [hk_eq] at hle_m
            exact hall ⟨k, hk_lt_n⟩ ⟨hk_not, hm₀_le⟩
      · rintro ⟨hr0, hle⟩
        have hle1 : net.jumpProb z none ≤ 1 := by
          rw [← net.cumJumpProb_zero z]
          exact net.cumJumpProb_le_one z 0
        exact ⟨Or.inl hle, hr0, hle.trans hle1⟩
    rw [hinter, Real.volume_Ioc, sub_zero]
  | some i =>
    have hinter : {r : ℝ | net.thinSelect z r = some i} ∩ Set.Ioc 0 1 =
        Set.Ioc (net.cumJumpProb z (i : ℕ)) (net.cumJumpProb z ((i : ℕ) + 1)) := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, net.thinSelect_eq_some_iff]
      constructor
      · rintro ⟨h, _, _⟩
        exact h
      · rintro ⟨hgt, hle⟩
        exact ⟨⟨hgt, hle⟩, lt_of_le_of_lt (net.cumJumpProb_nonneg z (i : ℕ)) hgt,
          hle.trans (net.cumJumpProb_le_one z ((i : ℕ) + 1))⟩
    rw [hinter, Real.volume_Ioc, net.cumJumpProb_succ z i, add_sub_cancel_left]

/-! ### One-Step Embedded Transition and Conditional Expectations -/

/-- Single embedded Markov chain transition step (`eq_jump_probability` + burst shift,
lines 309–317): flows for time `step.1`, selects a jump option via `thinSelect`, and adds an
exponential burst of rate `b_i` if `some i` is chosen. -/
def stepState (x : GeneState n) (step : ℝ≥0 × ℝ × (Fin n → ℝ≥0)) : GeneState n :=
  let x' := net.flow x step.1
  match net.thinSelect x'.2 step.2.1 with
  | none => x'
  | some i => burstShift i ((step.2.2 i : ℝ) / net.b i) x'

theorem stepState_def (x : GeneState n) (step : ℝ≥0 × ℝ × (Fin n → ℝ≥0)) :
    net.stepState x step =
      let x' := net.flow x step.1
      match net.thinSelect x'.2 step.2.1 with
      | none => x'
      | some i => burstShift i ((step.2.2 i : ℝ) / net.b i) x' := by
  unfold stepState
  rfl

theorem stepState_of_thinSelect_none (x : GeneState n) (step : ℝ≥0 × ℝ × (Fin n → ℝ≥0))
    (h : net.thinSelect (net.flow x step.1).2 step.2.1 = none) :
    net.stepState x step = net.flow x step.1 := by
  rw [stepState_def]
  dsimp only
  rw [h]

theorem stepState_of_thinSelect_some (x : GeneState n) (step : ℝ≥0 × ℝ × (Fin n → ℝ≥0))
    (i : Fin n) (h : net.thinSelect (net.flow x step.1).2 step.2.1 = some i) :
    net.stepState x step = burstShift i ((step.2.2 i : ℝ) / net.b i) (net.flow x step.1) := by
  rw [stepState_def]
  dsimp only
  rw [h]

theorem measurable_stepState :
    Measurable (fun p : GeneState n × (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) ↦ net.stepState p.1 p.2) := by
  let _ : MeasurableSpace (Option (Fin n)) := ⊤
  have hflow_meas : Measurable (fun p : GeneState n × (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) ↦
      net.flow p.1 p.2.1) :=
    net.continuous_flow.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hopt_meas : Measurable
      (fun p : GeneState n × (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) ↦
        net.thinSelect (net.flow p.1 p.2.1).2 p.2.2.1) :=
    net.measurable_thinSelect_comp
      (fun p : GeneState n × (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) ↦ (net.flow p.1 p.2.1).2)
      (measurable_snd.comp hflow_meas)
      (fun p : GeneState n × (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) ↦ p.2.2.1)
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hstep_eq :
      (fun p : GeneState n × (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) ↦ net.stepState p.1 p.2) =
        (fun q : Option (Fin n) × (GeneState n × (ℝ≥0 × ℝ × (Fin n → ℝ≥0))) ↦
          match q.1 with
          | none => net.flow q.2.1 q.2.2.1
          | some i => burstShift i ((q.2.2.2.2 i : ℝ) / net.b i) (net.flow q.2.1 q.2.2.1)) ∘
          (fun p : GeneState n × (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) ↦
            (net.thinSelect (net.flow p.1 p.2.1).2 p.2.2.1, p)) :=
    rfl
  rw [hstep_eq]
  refine Measurable.comp ?_ (hopt_meas.prodMk measurable_id)
  refine measurable_from_prod_countable_right fun opt : Option (Fin n) ↦ ?_
  cases opt with
  | none => exact hflow_meas
  | some i =>
    have heta :
        (fun y : GeneState n × (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) ↦
          burstShift i ((y.2.2.2 i : ℝ) / net.b i) (net.flow y.1 y.2.1)) =
        fun y ↦
          ((burstShift i ((y.2.2.2 i : ℝ) / net.b i) (net.flow y.1 y.2.1)).1,
           (burstShift i ((y.2.2.2 i : ℝ) / net.b i) (net.flow y.1 y.2.1)).2) :=
      funext fun _ ↦ Prod.mk.eta.symm
    rw [heta]
    refine Measurable.prodMk ?_ ?_
    · refine measurable_pi_iff.mpr fun j ↦ ?_
      by_cases hj : j = i
      · subst hj
        simp only [burstShift_fst, Function.update_self]
        have hb : Measurable (fun q : GeneState n × (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) ↦
            ((q.2.2.2 j : ℝ) / net.b j).toNNReal) :=
          measurable_real_toNNReal.comp
            ((measurable_subtype_coe.comp
              ((measurable_pi_apply j).comp
                (measurable_snd.comp (measurable_snd.comp measurable_snd)))).div_const _)
        exact ((measurable_pi_apply j).comp (measurable_fst.comp hflow_meas)).add hb
      · simp only [burstShift_fst, Function.update_of_ne hj]
        exact (measurable_pi_apply j).comp (measurable_fst.comp hflow_meas)
    · simp only [burstShift_snd]
      exact measurable_snd.comp hflow_meas

private lemma nnrealExpMeasure_one_map_toReal :
    (TauCeti.Probability.nnrealExpMeasure 1).map NNReal.toReal = expMeasure 1 := by
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_map (by fun_prop) measurable_real_toNNReal]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with y hy
  exact Real.coe_toNNReal y hy.le

/-- Conditional expectation given inter-arrival time $U_1 = u$ (lines 340–341):
$\mathbb{E}_{y,z}[f(Y_1, Z_1) \mid U_1 = u] = K_u J f(y, z)$. -/
theorem integral_stepState_given_u (x : GeneState n) (u : ℝ≥0)
    (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    ∫ q : ℝ × (Fin n → ℝ≥0), f (net.stepState x (u, q))
      ∂(unifUnitLaw.prod (burstStepLaw n)) =
      net.koopmanOp u (net.jumpOp f) x := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have : ∀ i, IsProbabilityMeasure (expMeasure (net.b i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (net.b_pos i)
  set x' : GeneState n := net.flow x u
  let g : Option (Fin n) → (Fin n → ℝ≥0) → ℝ := fun opt ξ ↦
    match opt with
    | none => f x'
    | some i => f (burstShift i ((ξ i : ℝ) / net.b i) x')
  have hg_meas : ∀ opt, Measurable (g opt) := by
    intro opt
    cases opt with
    | none => exact measurable_const
    | some i =>
      refine (map_continuous f).measurable.comp ?_
      refine Measurable.prodMk ?_ (by simp only [burstShift_snd]; exact measurable_const)
      refine measurable_pi_iff.mpr fun j ↦ ?_
      by_cases hj : j = i
      · subst hj
        simp only [burstShift_fst, Function.update_self]
        exact measurable_const.add
          (measurable_real_toNNReal.comp
            ((measurable_subtype_coe.comp (measurable_pi_apply j)).div_const _))
      · simp only [burstShift_fst, Function.update_of_ne hj]
        exact measurable_const
  have hg_bound : ∀ opt ξ, ‖g opt ξ‖ ≤ ‖f‖ := by
    intro opt ξ
    cases opt with
    | none =>
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF x'
    | some i =>
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF _
  have hthin_meas : ∀ opt : Option (Fin n),
      MeasurableSet {r : ℝ | net.thinSelect x'.2 r = opt} :=
    fun opt ↦ (net.measurable_thinSelect_comp (fun _ ↦ x'.2) measurable_const id measurable_id)
      (by trivial : MeasurableSet[⊤] {opt})
  have hstep_eq : ∀ q : ℝ × (Fin n → ℝ≥0),
      f (net.stepState x (u, q)) =
        ∑ opt : Option (Fin n),
          {r : ℝ | net.thinSelect x'.2 r = opt}.indicator (fun _ ↦ g opt q.2) q.1 := by
    intro ⟨r, ξ⟩
    unfold stepState
    dsimp only [x', g]
    rw [Finset.sum_eq_single (net.thinSelect x'.2 r)]
    · have hmem : r ∈ {r' : ℝ | net.thinSelect x'.2 r' = net.thinSelect x'.2 r} := rfl
      rw [Set.indicator_of_mem hmem]
      cases net.thinSelect x'.2 r <;> rfl
    · intro opt _ hne
      have hnot : r ∉ {r' : ℝ | net.thinSelect x'.2 r' = opt} := Ne.symm hne
      rw [Set.indicator_of_notMem hnot]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have hprod_int : Integrable (fun q : ℝ × (Fin n → ℝ≥0) ↦ f (net.stepState x (u, q)))
      (unifUnitLaw.prod (burstStepLaw n)) := by
    refine Integrable.of_bound ?_ ‖f‖ (ae_of_all _ fun q ↦ ?_)
    · exact ((map_continuous f).measurable.comp
        (net.measurable_stepState.comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
    · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF _
  rw [integral_prod _ hprod_int]
  have hinner : ∀ r : ℝ,
      ∫ ξ, f (net.stepState x (u, r, ξ)) ∂burstStepLaw n =
        ∑ opt : Option (Fin n),
          {r' : ℝ | net.thinSelect x'.2 r' = opt}.indicator
            (fun _ ↦ ∫ ξ, g opt ξ ∂burstStepLaw n) r := by
    intro r
    have hfun : (fun ξ : Fin n → ℝ≥0 ↦ f (net.stepState x (u, r, ξ))) =
        fun ξ ↦ ∑ opt : Option (Fin n),
          {r' : ℝ | net.thinSelect x'.2 r' = opt}.indicator (fun _ ↦ g opt ξ) r := by
      funext ξ; exact hstep_eq (r, ξ)
    rw [hfun]
    have hint_opt : ∀ opt : Option (Fin n),
        Integrable (fun ξ : Fin n → ℝ≥0 ↦
          {r' : ℝ | net.thinSelect x'.2 r' = opt}.indicator (fun _ ↦ g opt ξ) r)
          (burstStepLaw n) := by
      intro opt
      by_cases hr : net.thinSelect x'.2 r = opt
      · have hmem : r ∈ {r' : ℝ | net.thinSelect x'.2 r' = opt} := hr
        simp_rw [Set.indicator_of_mem hmem]
        exact Integrable.of_bound (hg_meas opt).aestronglyMeasurable ‖f‖
          (ae_of_all _ (hg_bound opt))
      · have hnot : r ∉ {r' : ℝ | net.thinSelect x'.2 r' = opt} := hr
        simp_rw [Set.indicator_of_notMem hnot]
        exact integrable_zero _ _ _
    have hsum_int : ∀ s : Finset (Option (Fin n)),
        Integrable (fun ξ : Fin n → ℝ≥0 ↦
          ∑ opt ∈ s, {r' : ℝ | net.thinSelect x'.2 r' = opt}.indicator (fun _ ↦ g opt ξ) r)
          (burstStepLaw n) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hint_opt a).add ih
    induction (Finset.univ : Finset (Option (Fin n))) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hint_opt a) (hsum_int s), ih]
      congr 1
      by_cases hr : net.thinSelect x'.2 r = a
      · have hmem : r ∈ {r' : ℝ | net.thinSelect x'.2 r' = a} := hr
        simp_rw [Set.indicator_of_mem hmem]
      · have hnot : r ∉ {r' : ℝ | net.thinSelect x'.2 r' = a} := hr
        simp_rw [Set.indicator_of_notMem hnot]
        exact integral_zero _ _
  simp_rw [hinner]
  have hint_outer : ∀ opt : Option (Fin n),
      Integrable (fun r : ℝ ↦
        {r' : ℝ | net.thinSelect x'.2 r' = opt}.indicator
          (fun _ ↦ ∫ ξ, g opt ξ ∂burstStepLaw n) r) unifUnitLaw :=
    fun opt ↦ (integrable_const (∫ ξ, g opt ξ ∂burstStepLaw n)).indicator (hthin_meas opt)
  have hsum_int_outer : ∀ s : Finset (Option (Fin n)),
      Integrable (fun r : ℝ ↦
        ∑ opt ∈ s, {r' : ℝ | net.thinSelect x'.2 r' = opt}.indicator
          (fun _ ↦ ∫ ξ, g opt ξ ∂burstStepLaw n) r) unifUnitLaw := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hint_outer a).add ih
  have hsum_outer :
      ∫ r : ℝ,
        ∑ opt : Option (Fin n),
          {r' : ℝ | net.thinSelect x'.2 r' = opt}.indicator
            (fun _ ↦ ∫ ξ, g opt ξ ∂burstStepLaw n) r ∂unifUnitLaw =
      ∑ opt : Option (Fin n),
        ∫ r : ℝ,
          {r' : ℝ | net.thinSelect x'.2 r' = opt}.indicator
            (fun _ ↦ ∫ ξ, g opt ξ ∂burstStepLaw n) r ∂unifUnitLaw := by
    induction (Finset.univ : Finset (Option (Fin n))) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hint_outer a) (hsum_int_outer s), ih]
  rw [hsum_outer]
  have hind_outer : ∀ opt : Option (Fin n),
      ∫ r : ℝ,
        {r' : ℝ | net.thinSelect x'.2 r' = opt}.indicator
          (fun _ ↦ ∫ ξ, g opt ξ ∂burstStepLaw n) r ∂unifUnitLaw =
      unifUnitLaw.real {r' : ℝ | net.thinSelect x'.2 r' = opt} *
        ∫ ξ, g opt ξ ∂burstStepLaw n :=
    fun opt ↦ integral_indicator_const _ (hthin_meas opt)
  simp_rw [hind_outer, Measure.real]
  have hg_none : ∫ ξ, g none ξ ∂burstStepLaw n = f x' := by
    simp [g]
  have hg_some : ∀ i : Fin n, ∫ ξ, g (some i) ξ ∂burstStepLaw n = net.burstAvg i f x' := by
    intro i
    dsimp only [g]
    have hscale : Measurable (fun e : ℝ≥0 ↦ (e : ℝ) / net.b i) :=
      measurable_subtype_coe.div_const _
    have hmp : MeasurePreserving (Function.eval i) (burstStepLaw n)
        (TauCeti.Probability.nnrealExpMeasure 1) :=
      ⟨measurable_pi_apply i, by
        unfold burstStepLaw
        simp [Measure.pi_map_eval]⟩
    have hcomp_eq :
        (fun ξ : Fin n → ℝ≥0 ↦ f (burstShift i ((ξ i : ℝ) / net.b i) x')) =
          (fun e : ℝ≥0 ↦ f (burstShift i ((e : ℝ) / net.b i) x')) ∘ Function.eval i :=
      rfl
    have hmeas_e : Measurable (fun e : ℝ≥0 ↦ f (burstShift i ((e : ℝ) / net.b i) x')) :=
      ((map_continuous f).measurable.comp (measurable_burstShift_right i x')).comp hscale
    change ∫ ξ : Fin n → ℝ≥0,
        (fun e : ℝ≥0 ↦ f (burstShift i ((e : ℝ) / net.b i) x')) (Function.eval i ξ)
      ∂burstStepLaw n = net.burstAvg i f x'
    rw [← integral_map hmp.measurable.aemeasurable hmeas_e.aestronglyMeasurable, hmp.map_eq]
    have hmap_exp :
        (TauCeti.Probability.nnrealExpMeasure 1).map (fun e : ℝ≥0 ↦ (e : ℝ) / net.b i) =
          expMeasure (net.b i) := by
      have hmp1 : MeasurePreserving NNReal.toReal
          (TauCeti.Probability.nnrealExpMeasure 1) (expMeasure 1) :=
        ⟨measurable_subtype_coe, nnrealExpMeasure_one_map_toReal⟩
      have hmp2 : MeasurePreserving (fun y : ℝ ↦ (net.b i)⁻¹ * y)
          (expMeasure 1) (expMeasure (net.b i)) :=
        ⟨by fun_prop, by
          rw [TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr (net.b_pos i)),
            one_div, inv_inv]⟩
      have heq_fn : (fun e : ℝ≥0 ↦ (e : ℝ) / net.b i) =
          (fun y : ℝ ↦ (net.b i)⁻¹ * y) ∘ NNReal.toReal := by
        funext e; simp [div_eq_mul_inv, mul_comm]
      rw [heq_fn]
      exact (hmp2.comp hmp1).map_eq
    let g_burst : ℝ → ℝ := fun h ↦ f (burstShift i h x')
    have hg_burst : Measurable g_burst :=
      (map_continuous f).measurable.comp (measurable_burstShift_right i x')
    rw [net.burstAvg_def, ← hmap_exp]
    exact (integral_map hscale.aemeasurable hg_burst.aestronglyMeasurable).symm
  rw [Fintype.sum_option, unifUnitLaw_thinSelect,
    ENNReal.toReal_ofReal (net.jumpProb_nonneg x'.2 none), hg_none, koopmanOp_apply, jumpOp_apply,
    net.jumpFun_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [unifUnitLaw_thinSelect,
    ENNReal.toReal_ofReal (net.jumpProb_nonneg x'.2 (some i)), hg_some]

/-- Full one-step transition expectation (line 344):
$\mathbb{E}_{y,z}[f(Y_1, Z_1)] = P f(y, z) =
\int_0^\infty K_s J f(y, z)\,\lambda e^{-\lambda s}\,ds$. -/
theorem integral_stepState_eq_transitionOp (x : GeneState n)
    (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    ∫ step : ℝ≥0 × ℝ × (Fin n → ℝ≥0),
        f (net.stepState x (step.1 / net.rateBoundNNReal, step.2))
      ∂((TauCeti.Probability.nnrealExpMeasure 1).prod
          (unifUnitLaw.prod (burstStepLaw n))) =
      net.transitionOp f x := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure net.rateBound) :=
    isProbabilityMeasure_expMeasure net.rateBound_pos
  have hint : Integrable (fun step : ℝ≥0 × ℝ × (Fin n → ℝ≥0) ↦
      f (net.stepState x (step.1 / net.rateBoundNNReal, step.2)))
      ((TauCeti.Probability.nnrealExpMeasure 1).prod (unifUnitLaw.prod (burstStepLaw n))) := by
    refine Integrable.of_bound ?_ ‖f‖ (ae_of_all _ fun step ↦ ?_)
    · have harg : Measurable (fun step : ℝ≥0 × ℝ × (Fin n → ℝ≥0) ↦
          (x, (step.1 / net.rateBoundNNReal, step.2))) :=
        measurable_const.prodMk ((measurable_fst.div_const _).prodMk measurable_snd)
      exact ((map_continuous f).measurable.comp
        (net.measurable_stepState.comp harg)).aestronglyMeasurable
    · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF _
  rw [integral_prod _ hint]
  simp_rw [net.integral_stepState_given_u x _ f]
  let g_real : ℝ → ℝ := fun s ↦ net.koopmanOp s.toNNReal (net.jumpOp f) x
  let φ : ℝ≥0 → ℝ := fun u ↦ (u : ℝ) / net.rateBound
  have hcomp_eq :
      (fun u : ℝ≥0 ↦ net.koopmanOp (u / net.rateBoundNNReal) (net.jumpOp f) x) =
        fun u : ℝ≥0 ↦ g_real (φ u) := by
    funext u
    dsimp only [g_real, φ]
    have hu_eq : u / net.rateBoundNNReal = ((u : ℝ) / net.rateBound).toNNReal := by
      ext
      simp [Real.coe_toNNReal _ (div_nonneg u.coe_nonneg net.rateBound_pos.le)]
    rw [hu_eq]
  have hmeas_k : Measurable g_real := by
    have heq : g_real = fun s : ℝ ↦ (net.jumpOp f) (net.flow x s.toNNReal) := by
      funext s; simp [g_real]
    rw [heq]
    exact (map_continuous (net.jumpOp f)).measurable.comp
      ((net.continuous_flow_right x).measurable.comp measurable_real_toNNReal)
  have hφ : Measurable φ := measurable_subtype_coe.div_const _
  have hmap_exp :
      (TauCeti.Probability.nnrealExpMeasure 1).map φ =
        expMeasure net.rateBound := by
    have hmp1 : MeasurePreserving NNReal.toReal
        (TauCeti.Probability.nnrealExpMeasure 1) (expMeasure 1) :=
      ⟨measurable_subtype_coe, nnrealExpMeasure_one_map_toReal⟩
    have hmp2 : MeasurePreserving (fun y : ℝ ↦ net.rateBound⁻¹ * y)
        (expMeasure 1) (expMeasure net.rateBound) :=
      ⟨by fun_prop, by
        rw [TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr net.rateBound_pos),
          one_div, inv_inv]⟩
    have h2 : φ = (fun y : ℝ ↦ net.rateBound⁻¹ * y) ∘ NNReal.toReal := by
      funext e; simp [φ, div_eq_mul_inv, mul_comm]
    rw [h2]
    exact (hmp2.comp hmp1).map_eq
  rw [hcomp_eq, transitionOp_apply, net.transitionFun_def, ← hmap_exp,
    integral_map hφ.aemeasurable hmeas_k.aestronglyMeasurable]

/-! ### Embedded Markov Chain, Continuous-Time PDMP, and Algorithm 1 -/

/-- Inter-arrival time $U_k = \omega_1(k) / \lambda$ of the Poisson clock of intensity $\lambda$. -/
def interArrival (k : ℕ) (ω : SimSample n) : ℝ≥0 :=
  ω.1 k / net.rateBoundNNReal

theorem interArrival_def (k : ℕ) (ω : SimSample n) :
    net.interArrival k ω = ω.1 k / net.rateBoundNNReal := by
  unfold interArrival
  rfl

/-- Jump arrival time $T_k = \sum_{j < k} U_j$ ($T_0 = 0$). -/
def jumpTime (k : ℕ) (ω : SimSample n) : ℝ≥0 :=
  ∑ j ∈ Finset.range k, net.interArrival j ω

theorem jumpTime_def (k : ℕ) (ω : SimSample n) :
    net.jumpTime k ω = ∑ j ∈ Finset.range k, net.interArrival j ω := by
  unfold jumpTime
  rfl

@[simp]
theorem jumpTime_zero (ω : SimSample n) :
    net.jumpTime 0 ω = 0 := by
  simp [jumpTime]

theorem jumpTime_succ (k : ℕ) (ω : SimSample n) :
    net.jumpTime (k + 1) ω = net.jumpTime k ω + net.interArrival k ω := by
  simp [jumpTime, Finset.sum_range_succ]

theorem jumpTime_mono (ω : SimSample n) :
    Monotone (fun k ↦ net.jumpTime k ω) := by
  intro a b hab
  simp only [jumpTime]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun _ _ _ ↦ bot_le)

/-- Homogeneous Poisson counting process $N(t)$ of rate $\lambda$ on `SimSample n`. -/
def poissonCount (t : ℝ≥0) (ω : SimSample n) : ℕ :=
  ProbabilityTheory.poissonCountingProcess net.rateBoundNNReal t ω.1

theorem poissonCount_def (t : ℝ≥0) (ω : SimSample n) :
    net.poissonCount t ω = ProbabilityTheory.poissonCountingProcess net.rateBoundNNReal t ω.1 := by
  unfold poissonCount
  rfl

@[simp]
theorem poissonCount_zero (ω : SimSample n) :
    net.poissonCount 0 ω = 0 :=
  ProbabilityTheory.poissonCountingProcess_zero_time _ ω.1

/-- Discrete-time embedded Markov chain $(Y_k, Z_k)_{k \ge 0}$ defined recursively by
$(Y_0, Z_0) = x_0$ and $(Y_{k+1}, Z_{k+1}) = \mathrm{stepState}(Y_k, Z_k, U_k, R_k, \xi_k)$
(lines 308–317). -/
def chainState (net : BurstyGeneNetwork n) (x₀ : GeneState n) (k : ℕ) (ω : SimSample n) :
    GeneState n :=
  Nat.rec x₀
    (fun j prev ↦ net.stepState prev (net.interArrival j ω, ω.2.1 j, ω.2.2 j)) k

@[simp]
theorem chainState_zero (x₀ : GeneState n) (ω : SimSample n) :
    net.chainState x₀ 0 ω = x₀ := by
  unfold chainState
  rfl

theorem chainState_succ (x₀ : GeneState n) (k : ℕ) (ω : SimSample n) :
    net.chainState x₀ (k + 1) ω =
      net.stepState (net.chainState x₀ k ω) (net.interArrival k ω, ω.2.1 k, ω.2.2 k) := by
  unfold chainState
  rfl

/-- Shift covariance of `chainState`: advancing one step and shifting $\omega$ agrees with
running $k + 1$ steps from $x_0$. -/
theorem chainState_succ_eq_shiftSample (x₀ : GeneState n) (k : ℕ) (ω : SimSample n) :
    net.chainState x₀ (k + 1) ω =
      net.chainState (net.stepState x₀ (net.interArrival 0 ω, ω.2.1 0, ω.2.2 0)) k
        (shiftSample ω) := by
  induction k with
  | zero =>
    rw [net.chainState_succ, net.chainState_zero, net.chainState_zero]
  | succ k ih =>
    rw [net.chainState_succ, ih, net.chainState_succ]
    rfl

/-- Continuous-time bursty PDMP trajectory
$(Y(t), Z(t)) = \varphi(Y_{N(t)}, Z_{N(t)}, t - T_{N(t)})$
for $t \in [T_{N(t)}, T_{N(t)+1})$ (line 319, with post-jump index $k = N(t)$). -/
def pdmpState (x₀ : GeneState n) (t : ℝ≥0) (ω : SimSample n) : GeneState n :=
  let k := net.poissonCount t ω
  net.flow (net.chainState x₀ k ω) (t - net.jumpTime k ω)

theorem pdmpState_def (x₀ : GeneState n) (t : ℝ≥0) (ω : SimSample n) :
    net.pdmpState x₀ t ω =
      net.flow (net.chainState x₀ (net.poissonCount t ω) ω)
        (t - net.jumpTime (net.poissonCount t ω) ω) := by
  unfold pdmpState
  rfl

@[simp]
theorem pdmpState_zero (x₀ : GeneState n) (ω : SimSample n) :
    net.pdmpState x₀ 0 ω = x₀ := by
  simp [pdmpState]

private lemma arrival_eq_sum_range (k : ℕ) (w : ℕ → ℝ≥0) :
    TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) k w = ∑ j ∈ Finset.range k, w j := by
  induction k with
  | zero => simp
  | succ k ih => simp [TauCeti.Probability.arrival_succ, ih, Finset.sum_range_succ]

private lemma jumpTime_eq_arrival_div (k : ℕ) (ω : SimSample n) :
    net.jumpTime k ω =
      TauCeti.Probability.arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) k ω.1 / net.rateBoundNNReal := by
  rw [arrival_eq_sum_range]
  simp only [jumpTime, interArrival]
  rw [Finset.sum_div]

theorem ae_jumpTime_tendsto_and_count_iff :
    ∀ᵐ ω ∂simMeasure n,
      Tendsto (fun k ↦ net.jumpTime k ω) atTop atTop ∧
      ∀ (t : ℝ≥0) (k : ℕ),
        net.poissonCount t ω = k ↔ net.jumpTime k ω ≤ t ∧ t < net.jumpTime (k + 1) ω := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hr : (0 : ℝ≥0) < net.rateBoundNNReal := net.rateBoundNNReal_pos
  have hlaw : ∀ m : ℕ, HasLaw (fun u : ℕ → ℝ≥0 ↦ (u m : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) := by
    intro m
    have heval : HasLaw (Function.eval m) (TauCeti.Probability.nnrealExpMeasure 1)
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) :=
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) m).hasLaw
    have hcomp := (hasLaw_map (P := TauCeti.Probability.nnrealExpMeasure 1)
      (X := NNReal.toReal) (by fun_prop)).fun_comp heval
    simpa only [NNReal.coe_one, nnrealExpMeasure_one_map_toReal] using hcomp
  have hae1 : ∀ᵐ w ∂ProbabilityTheory.unitExpSeqLaw,
      Tendsto (fun k ↦ TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) k w)
        atTop atTop := by
    rw [ProbabilityTheory.unitExpSeqLaw_def]
    exact TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
      (TauCeti.Probability.iIndepFun_eval_infinitePi _) hlaw
  have hae2 : ∀ᵐ w ∂ProbabilityTheory.unitExpSeqLaw,
      TauCeti.Probability.renewalCountNat (fun j (u : ℕ → ℝ≥0) ↦ u j) 0 w = 0 := by
    rw [ProbabilityTheory.unitExpSeqLaw_def]
    have hmeas0 := TauCeti.Probability.ae_renewalArrivalMeasure_Ioc_eq_of_expMeasure
      (r := (1 : ℝ≥0)) (TauCeti.Probability.iIndepFun_eval_infinitePi _) hlaw
    filter_upwards [hmeas0] with w' hw'
    have h0' := hw' 0
    simp only [Set.Ioc_self, measure_empty] at h0'
    exact_mod_cast h0'.symm
  have hprod_ae : ∀ᵐ ω ∂simMeasure n,
      Tendsto (fun k ↦ TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) k ω.1)
        atTop atTop ∧
      TauCeti.Probability.renewalCountNat (fun j (u : ℕ → ℝ≥0) ↦ u j) 0 ω.1 = 0 := by
    rw [simMeasure]
    have hfst : MeasurePreserving (Prod.fst : SimSample n → ℕ → ℝ≥0)
        (ProbabilityTheory.unitExpSeqLaw.prod (unifSeqLaw.prod (burstExpSeqLaw n)))
        ProbabilityTheory.unitExpSeqLaw :=
      ⟨measurable_fst, by simp⟩
    exact hfst.quasiMeasurePreserving.ae (hae1.and hae2)
  filter_upwards [hprod_ae] with ω ⟨harr, hzero⟩
  refine ⟨?_, fun t k ↦ ?_⟩
  · have hdiv : Tendsto (fun k ↦
        TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) k ω.1 / net.rateBoundNNReal)
        atTop atTop := by
      simpa [div_eq_mul_inv] using
        Tendsto.atTop_mul_const (inv_pos.mpr hr) harr
    simpa only [jumpTime_eq_arrival_div] using hdiv
  · unfold poissonCount
    rw [ProbabilityTheory.poissonCountingProcess_def, hzero, Nat.sub_zero,
      jumpTime_eq_arrival_div, jumpTime_eq_arrival_div,
      TauCeti.Probability.renewalCountNat_eq_iff harr]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(div_le_iff₀ hr).mpr (by simpa [mul_comm] using h1),
        (lt_div_iff₀ hr).mpr (by simpa [mul_comm] using h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa [mul_comm] using (div_le_iff₀ hr).mp h1,
        by simpa [mul_comm] using (lt_div_iff₀ hr).mp h2⟩

/-- Fuel-bounded execution of the `while T < t` loop in Algorithm 1 (`algo1`, lines 237–248),
carrying `(stepIndex, curState, curTime, oldState, oldTime)`. Returns
`some (φ(Y_old, Z_old, t - T_old))` upon loop exit (`T ≥ t`) within `fuel` steps, and `none`
if `fuel` is exhausted. -/
def algo1Loop (net : BurstyGeneNetwork n) (t : ℝ≥0) :
    ℕ → ℕ → GeneState n → ℝ≥0 → GeneState n → ℝ≥0 → SimSample n → Option (GeneState n)
  | 0, _, _, curTime, oldState, oldTime, _ =>
    if curTime < t then none else some (net.flow oldState (t - oldTime))
  | fuel + 1, k, curState, curTime, oldState, oldTime, ω =>
    if curTime < t then
      let nextState := net.stepState curState (net.interArrival k ω, ω.2.1 k, ω.2.2 k)
      let nextTime := curTime + net.interArrival k ω
      net.algo1Loop t fuel (k + 1) nextState nextTime curState curTime ω
    else
      some (net.flow oldState (t - oldTime))

/-- Step-bounded simulation procedure implementing Algorithm 1 (`algo1`, lines 230–251)
from initial state `x₀` to target time `t` with step budget `maxSteps`. -/
def simulateAlgo1 (x₀ : GeneState n) (t : ℝ≥0) (maxSteps : ℕ) (ω : SimSample n) :
    Option (GeneState n) :=
  net.algo1Loop t maxSteps 0 x₀ 0 x₀ 0 ω

private lemma algo1Loop_eq_of_strict_interval (x₀ : GeneState n) (t : ℝ≥0) (ω : SimSample n) :
    ∀ (fuel m k : ℕ),
      (∀ j ≤ k, net.jumpTime j ω < t) →
      t < net.jumpTime (k + 1) ω →
      (m + 1) + fuel = k + 1 →
      net.algo1Loop t fuel (m + 1)
        (net.chainState x₀ (m + 1) ω) (net.jumpTime (m + 1) ω)
        (net.chainState x₀ m ω) (net.jumpTime m ω) ω =
        some (net.flow (net.chainState x₀ k ω) (t - net.jumpTime k ω)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m k hlt hgt hbound
    have hmeq : m = k := by omega
    subst hmeq
    have hnot : ¬ net.jumpTime (m + 1) ω < t := not_lt.mpr hgt.le
    simp [algo1Loop, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  | succ fuel ih =>
    intro m k hlt hgt hbound
    by_cases hcur : net.jumpTime (m + 1) ω < t
    · simp only [algo1Loop, ite_eq_left_iff.mpr fun h ↦ absurd hcur h]
      have hstep_state :
          net.stepState (net.chainState x₀ (m + 1) ω)
            (net.interArrival (m + 1) ω, ω.2.1 (m + 1), ω.2.2 (m + 1)) =
            net.chainState x₀ (m + 2) ω :=
        (net.chainState_succ x₀ (m + 1) ω).symm
      have hstep_time :
          net.jumpTime (m + 1) ω + net.interArrival (m + 1) ω = net.jumpTime (m + 2) ω :=
        (net.jumpTime_succ (m + 1) ω).symm
      rw [hstep_state, hstep_time]
      exact ih (m + 1) k hlt hgt (by omega)
    · have hm_le : m ≤ k := by
        by_cases hle : m ≤ k
        · exact hle
        · have hm1 : k + 1 ≤ m := by omega
          have hmono : net.jumpTime (k + 1) ω ≤ net.jumpTime m ω := net.jumpTime_mono ω hm1
          have hlt_m : net.jumpTime m ω < t := hlt m (by omega)
          exact absurd (hlt_m.trans_le' hmono) (not_lt.mpr hgt.le)
      have hm_ge : k ≤ m := by
        by_cases hge : k ≤ m
        · exact hge
        · exact absurd (hlt (m + 1) (by omega)) hcur
      have hmeq : m = k := Nat.le_antisymm hm_le hm_ge
      subst hmeq
      simp [algo1Loop, ite_eq_right_iff.mpr fun h ↦ absurd h hcur]

private lemma nnrealExpMeasure_one_singleton (y : ℝ≥0) :
    (TauCeti.Probability.nnrealExpMeasure 1) {y} = 0 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_apply measurable_real_toNNReal (measurableSet_singleton y)]
  have hsub : Real.toNNReal ⁻¹' {y} ⊆ Set.Iic (0 : ℝ) ∪ {(y : ℝ)} := by
    intro r hr
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hr
    by_cases hr0 : r ≤ 0
    · exact Or.inl hr0
    · push Not at hr0
      refine Or.inr ?_
      rw [Set.mem_singleton_iff, ← hr, Real.coe_toNNReal r hr0.le]
  have hnull1 : (expMeasure 1) (Set.Iic (0 : ℝ)) = 0 := by
    have hae := TauCeti.Probability.ae_pos_expMeasure 1
    rw [ae_iff] at hae
    have heq : {a : ℝ | ¬ 0 < a} = Set.Iic (0 : ℝ) := by
      ext a; simp
    rwa [heq] at hae
  have hnull2 : (expMeasure 1) {(y : ℝ)} = 0 := by
    have hreal : (expMeasure 1).real {(y : ℝ)} = 0 := by
      have hind := integral_indicator_const (μ := expMeasure 1) (1 : ℝ)
        (measurableSet_singleton (y : ℝ))
      simp only [smul_eq_mul, mul_one] at hind
      rw [← hind, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
      have hae : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)),
          ((1 : ℝ) * Real.exp (-((1 : ℝ) * x))) •
            (({(y : ℝ)} : Set ℝ).indicator (fun _ : ℝ ↦ (1 : ℝ)) x) = 0 := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (y : ℝ))] with x hx
        rw [Set.indicator_of_notMem hx, smul_zero]
      rw [integral_congr_ae hae, integral_zero]
    have hfin : (expMeasure 1) {(y : ℝ)} ≠ ⊤ := measure_ne_top _ _
    have hdisj := (ENNReal.toReal_eq_zero_iff (x := (expMeasure 1) {(y : ℝ)})).mp hreal
    exact hdisj.resolve_right hfin
  exact measure_mono_null hsub (measure_union_null hnull1 hnull2)

/-- Standard unit exponential draws in `ℝ≥0` are strictly positive almost surely. -/
theorem ae_nnrealExpMeasure_one_pos :
    ∀ᵐ u : ℝ≥0 ∂TauCeti.Probability.nnrealExpMeasure 1, 0 < u := by
  rw [ae_iff]
  have heq : {u : ℝ≥0 | ¬ 0 < u} = {0} := by
    ext u; simp
  rw [heq]
  exact nnrealExpMeasure_one_singleton 0

/-- **Exactness of Algorithm 1 (`algo1`, lines 230–251)**: for every initial state $x_0$ and
final time $t \ge 0$, Algorithm 1 almost surely terminates in finitely many iterations and
returns the exact continuous-time PDMP state $(Y(t), Z(t))$. -/
theorem ae_simulateAlgo1_eq_pdmpState (x₀ : GeneState n) (t : ℝ≥0) :
    ∀ᵐ ω ∂simMeasure n,
      ∃ maxSteps : ℕ, net.simulateAlgo1 x₀ t maxSteps ω = some (net.pdmpState x₀ t ω) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  rcases eq_or_ne t 0 with rfl | ht_pos
  · refine ae_of_all _ fun ω ↦ ⟨1, ?_⟩
    simp [simulateAlgo1, algo1Loop]
  · have ht0 : (0 : ℝ≥0) < t := pos_iff_ne_zero.mpr ht_pos
    have hlam : (0 : ℝ≥0) < net.rateBoundNNReal := net.rateBoundNNReal_pos
    have hno_atom : ∀ (k : ℕ) (s : ℝ≥0),
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1).map
          (TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) (k + 1)) {s} = 0 := by
      intro k
      induction k with
      | zero =>
        intro s
        have harr1 :
            TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) 1 = Function.eval 0 := by
          funext w
          simp [arrival_eq_sum_range]
        rw [harr1, (measurePreserving_eval_infinitePi _ 0).map_eq]
        exact nnrealExpMeasure_one_singleton s
      | succ k ih =>
        intro s
        have hsplit :
            TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) (k + 2) =
              (fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2) ∘
                (fun w : ℕ → ℝ≥0 ↦
                  (w 0, TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) (k + 1)
                    (fun j ↦ w (j + 1)))) := by
          funext w
          dsimp only [Function.comp_apply]
          rw [arrival_eq_sum_range, arrival_eq_sum_range, Finset.sum_range_succ']
          abel
        have hmp_ht :=
          infinitePi_head_tail_measurePreserving (TauCeti.Probability.nnrealExpMeasure 1)
        have hmeas_arr_k : Measurable
            (TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) (k + 1)) := by
          have heq : TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) (k + 1) =
              fun w : ℕ → ℝ≥0 ↦ ∑ j ∈ Finset.range (k + 1), w j := by
            funext w; exact arrival_eq_sum_range (k + 1) w
          rw [heq]
          exact Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
        have hmp_arr : MeasurePreserving
            (fun w : ℕ → ℝ≥0 ↦
              (w 0, TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) (k + 1)
                (fun j ↦ w (j + 1))))
            (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1)
            ((TauCeti.Probability.nnrealExpMeasure 1).prod
              ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1).map
                (TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) (k + 1)))) :=
          (MeasurePreserving.id _ |>.prod ⟨hmeas_arr_k, rfl⟩).comp hmp_ht
        rw [hsplit, ← Measure.map_map (by fun_prop) hmp_arr.measurable, hmp_arr.map_eq,
          Measure.map_apply (by fun_prop) (measurableSet_singleton _),
          Measure.prod_apply ((measurableSet_singleton _).preimage (by fun_prop)),
          lintegral_congr_ae (ae_of_all _ fun y ↦ ?_), lintegral_zero]
        have hslice :
            Prod.mk y ⁻¹' ((fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2) ⁻¹' {s}) ⊆ {s - y} := by
          intro z hz
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
          exact (tsub_eq_of_eq_add_rev hz.symm).symm
        exact measure_mono_null hslice (ih (s - y))
    have hno_jump : ∀ k : ℕ, simMeasure n {ω : SimSample n | net.jumpTime (k + 1) ω = t} = 0 := by
      intro k
      have heq_set :
          {ω : SimSample n | net.jumpTime (k + 1) ω = t} =
            Prod.fst ⁻¹' ((TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) (k + 1)) ⁻¹'
              {net.rateBoundNNReal * t}) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
          jumpTime_eq_arrival_div]
        rw [div_eq_iff (ne_of_gt hlam), mul_comm]
      have hmeas_arr : Measurable
          (TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) (k + 1)) := by
        have heq : TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) (k + 1) =
            fun w : ℕ → ℝ≥0 ↦ ∑ j ∈ Finset.range (k + 1), w j := by
          funext w; exact arrival_eq_sum_range (k + 1) w
        rw [heq]
        exact Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
      rw [heq_set, simMeasure, ← Measure.map_apply measurable_fst
        (hmeas_arr (measurableSet_singleton _)), Measure.map_fst_prod]
      simp only [measure_univ, one_smul, ProbabilityTheory.unitExpSeqLaw_def,
        ← Measure.map_apply hmeas_arr (measurableSet_singleton _)]
      exact hno_atom k (net.rateBoundNNReal * t)
    have hae_no_hit : ∀ᵐ ω ∂simMeasure n, ∀ k : ℕ, net.jumpTime (k + 1) ω ≠ t :=
      ae_all_iff.mpr fun k ↦ compl_mem_ae_iff.mpr (hno_jump k)
    filter_upwards [net.ae_jumpTime_tendsto_and_count_iff, hae_no_hit] with ω ⟨_, hiff⟩ hne
    set k : ℕ := net.poissonCount t ω
    refine ⟨k + 1, ?_⟩
    obtain ⟨hk_le, hk_lt⟩ := (hiff t k).mp rfl
    have hlt_all : ∀ j ≤ k, net.jumpTime j ω < t := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simpa using ht0
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj_pos)
        exact lt_of_le_of_ne ((net.jumpTime_mono ω hj).trans hk_le) (hne m)
    have hstep0 :
        net.simulateAlgo1 x₀ t (k + 1) ω =
          net.algo1Loop t k 1 (net.chainState x₀ 1 ω) (net.jumpTime 1 ω)
            (net.chainState x₀ 0 ω) (net.jumpTime 0 ω) ω := by
      simp [simulateAlgo1, algo1Loop, ite_eq_left_iff.mpr fun h ↦ absurd ht0 h,
        chainState_succ, jumpTime_succ]
    rw [hstep0]
    simpa [pdmpState, k] using
      net.algo1Loop_eq_of_strict_interval x₀ t ω k 0 k hlt_all hk_lt (by omega)

end BurstyGeneNetwork

end

end Papers.arxiv_2507_01922
