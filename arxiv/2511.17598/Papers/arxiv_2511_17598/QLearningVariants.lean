module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhizuo Chen, Theodore T. Allen,
   "Non-stationary and Varying-discounting Markov Decision Processes for Reinforcement
   Learning", arXiv:2511.17598 (v2), https://arxiv.org/abs/2511.17598. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2511_17598.GeneralizedQLearning

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Q-Learning Variant Corollaries, Appendix Recalls, and Non-Vacuity Witnesses

This module formalizes the Q-learning convergence corollaries from Sections 3.3–3.4 of Zhizuo Chen
and Theodore T. Allen, *Non-stationary and Varying-discounting Markov Decision Processes for
Reinforcement Learning* (`arXiv:2511.17598v2`), recalls Appendix Lemmas A.5–A.7, and constructs
explicit two-filtration i.i.d. coin-flip probability-space witnesses establishing joint
satisfiability of all hypotheses of Theorem 3.3 (`genQLearning_ae_tendsto_of_visitTimes`,
`genQLearning_ae_tendsto`, `maxminQ_ae_tendsto_of_visitTimes`, and `maxminQ_ae_tendsto`):

1. **Appendix Lemmas A.5–A.7 recalls**:
   * `delayedAsync_ae_bddAbove` and `delayedAsync_ae_bddAbove_of_linear_condVar` (Lemma A.5).
   * `delayedAsync_ae_tendsto` and `delayedAsync_ae_tendsto_of_linear_condVar` (Lemma A.6).
   * `bernoulliSeries_ae_not_summable` (Lemma A.7).
2. **Q-learning convergence corollaries (iterated and visit-indexed forms)**:
   * `nvmdpQ_ae_tendsto`: NVMDP-Q-learning (`\label{algo:q-learn-nvmdp}`, $n = l = 1$).
   * `averagedQ_ae_tendsto` and `averagedQ_ae_tendsto_of_visitTimes`: Averaged Q-learning
     (`\eqref{avg-q-learn-f}`).
   * `maxminQ_ae_tendsto` and `maxminQ_ae_tendsto_of_visitTimes`: Maxmin Q-learning
     (`\eqref{mmx-q-learn-f}`).
   * `wtAvgQ_ae_tendsto` and `wtAvgQ_ae_tendsto_of_visitTimes`: Weighted-Average Q-learning
     (`\eqref{wta-q-learn-f}`, WtAvg-Q).
   * `ptMxmQ_ae_tendsto` and `ptMxmQ_ae_tendsto_of_visitTimes`: Present-Track-Maxmin Q-learning
     (`\eqref{ptm-q-learn-f}`, PTMxm-Q).
3. **Explicit probability-space witnesses**:
   * $n = 2, l = 1, H = 1$ witness: `fairCoinPMF`, `twoStateNVMDP`, `coinMeasure`,
     `coordPrefixMeasSpace`, `preTrackFiltration`, `postTrackFiltration`, `cyclicSlot`,
     `cyclicPair`, `cyclicTSA`, `cyclicVisitTime`, `cyclicStepSize`, `coinTrack`,
     `coinNextState`, `exists_witness_genQLearning_visitTimes`, and `exists_witness_maxminQ`.
   * Nontrivial $n = 2, l = 2, H = 2$ discounted multi-step witness: `nontrivialTwoStateNVMDP`,
     `cyclicSlot8`, `cyclicPair8`, `cyclicTSA8`, `cyclicVisitTime8`, `cyclicStepSize8`, and
     `exists_witness_maxminQ_nontrivial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_17598

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

/-! ### Appendix Lemmas A.5–A.7 recalls -/

section AppendixRecalls

/-- **Appendix Lemma A.5 (`\label{thm:stoapp-xk-absbnd}`, `NVMDP.tex:2019–2021`)**: almost-sure
uniform boundedness of delayed asynchronous stochastic approximation iterates under a quadratic
conditional variance bound (recalling `ProbabilityTheory.ae_bddAbove_norm_delayedAsync`). -/
theorem delayedAsync_ae_bddAbove
    {Ω ι L : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype ι] [Nonempty ι] [Fintype L] [Nonempty L]
    {ℱ : Filtration ℕ mΩ} {F : ι → (ι → L → ℝ) → ℝ} {xStar : ι → ℝ} {β : ℝ}
    (hF : IsMaxContraction F xStar β)
    {x : ℕ → Ω → ι → ℝ} {α : ℕ → Ω → ι → ℝ}
    {τ : ℕ → Ω → ι → ι → L → ℕ} {w : ℕ → Ω → ι → ℝ}
    (hrec : ∀ k ω i, x (k + 1) ω i = x k ω i + α k ω i *
      (F i (delayedAsyncMatrix (fun m ↦ x m ω) (τ k ω) i) - x k ω i + w k ω i))
    (hτ_le : ∀ k ω i u v, τ k ω i u v ≤ k)
    (hα_bnd : ∀ k ω i, 0 ≤ α k ω i ∧ α k ω i ≤ 1)
    (hα_div : ∀ i, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ α k ω i))
    (hα_sq : ∀ i, ∀ᵐ ω ∂μ, Summable (fun k ↦ α k ω i ^ 2))
    (hx₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (fun ω ↦ x 0 ω i))
    (hw_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ w k ω i))
    (hα_meas : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ α k ω i))
    (hτ_meas : ∀ k i u v, Measurable[ℱ k] (fun ω ↦ τ k ω i u v))
    (hF_meas : ∀ i, Measurable (F i))
    (hw_L2 : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hw_zero : ∀ k i, μ[fun ω ↦ w k ω i | ℱ k] =ᵐ[μ] 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw_var : ∀ k i, μ[fun ω ↦ w k ω i ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ A + B * (Finset.Iic k).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
        (fun m ↦ (Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|)) ^ 2)) :
    ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ k i, |x k ω i| ≤ M :=
  ProbabilityTheory.ae_bddAbove_norm_delayedAsync hF hrec hτ_le hα_bnd hα_div hα_sq hx₀_meas
    hw_meas hα_meas hτ_meas hF_meas hw_L2 hw_zero hA hB hw_var

/-- **Appendix Lemma A.5 (`\label{thm:stoapp-xk-absbnd}`, linear conditional-variance form)**:
almost-sure uniform boundedness of delayed asynchronous stochastic approximation iterates under a
linear conditional variance bound (recalling
`ProbabilityTheory.ae_bddAbove_norm_delayedAsync_of_linear_condVar`). -/
theorem delayedAsync_ae_bddAbove_of_linear_condVar
    {Ω ι L : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype ι] [Nonempty ι] [Fintype L] [Nonempty L]
    {ℱ : Filtration ℕ mΩ} {F : ι → (ι → L → ℝ) → ℝ} {xStar : ι → ℝ} {β : ℝ}
    (hF : IsMaxContraction F xStar β)
    {x : ℕ → Ω → ι → ℝ} {α : ℕ → Ω → ι → ℝ}
    {τ : ℕ → Ω → ι → ι → L → ℕ} {w : ℕ → Ω → ι → ℝ}
    (hrec : ∀ k ω i, x (k + 1) ω i = x k ω i + α k ω i *
      (F i (delayedAsyncMatrix (fun m ↦ x m ω) (τ k ω) i) - x k ω i + w k ω i))
    (hτ_le : ∀ k ω i u v, τ k ω i u v ≤ k)
    (hα_bnd : ∀ k ω i, 0 ≤ α k ω i ∧ α k ω i ≤ 1)
    (hα_div : ∀ i, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ α k ω i))
    (hα_sq : ∀ i, ∀ᵐ ω ∂μ, Summable (fun k ↦ α k ω i ^ 2))
    (hx₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (fun ω ↦ x 0 ω i))
    (hw_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ w k ω i))
    (hα_meas : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ α k ω i))
    (hτ_meas : ∀ k i u v, Measurable[ℱ k] (fun ω ↦ τ k ω i u v))
    (hF_meas : ∀ i, Measurable (F i))
    (hw_L2 : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hw_zero : ∀ k i, μ[fun ω ↦ w k ω i | ℱ k] =ᵐ[μ] 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw_var : ∀ k i, μ[fun ω ↦ w k ω i ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ A + B * (Finset.Iic k).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
        (fun m ↦ Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|))) :
    ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ k i, |x k ω i| ≤ M :=
  ProbabilityTheory.ae_bddAbove_norm_delayedAsync_of_linear_condVar hF hrec hτ_le hα_bnd hα_div
    hα_sq hx₀_meas hw_meas hα_meas hτ_meas hF_meas hw_L2 hw_zero hA hB hw_var

/-- **Appendix Lemma A.6 (`\label{thm:stoapp-xk-convg}`, `NVMDP.tex:2060–2065`)**: almost-sure
convergence of delayed asynchronous stochastic approximation iterates to the unique contraction
fixed point `xStar` under a quadratic conditional variance bound (recalling
`ProbabilityTheory.ae_tendsto_delayedAsync`). -/
theorem delayedAsync_ae_tendsto
    {Ω ι L : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype ι] [Nonempty ι] [Fintype L] [Nonempty L]
    {ℱ : Filtration ℕ mΩ} {F : ι → (ι → L → ℝ) → ℝ} {xStar : ι → ℝ} {β : ℝ}
    (hF : IsMaxContraction F xStar β)
    {x : ℕ → Ω → ι → ℝ} {α : ℕ → Ω → ι → ℝ}
    {τ : ℕ → Ω → ι → ι → L → ℕ} {w : ℕ → Ω → ι → ℝ}
    (hrec : ∀ k ω i, x (k + 1) ω i = x k ω i + α k ω i *
      (F i (delayedAsyncMatrix (fun m ↦ x m ω) (τ k ω) i) - x k ω i + w k ω i))
    (hτ_le : ∀ k ω i u v, τ k ω i u v ≤ k)
    (hτ_tendsto : ∀ i u v, ∀ᵐ ω ∂μ, Tendsto (fun k ↦ τ k ω i u v) atTop atTop)
    (hα_bnd : ∀ k ω i, 0 ≤ α k ω i ∧ α k ω i ≤ 1)
    (hα_div : ∀ i, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ α k ω i))
    (hα_sq : ∀ i, ∀ᵐ ω ∂μ, Summable (fun k ↦ α k ω i ^ 2))
    (hx₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (fun ω ↦ x 0 ω i))
    (hw_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ w k ω i))
    (hα_meas : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ α k ω i))
    (hτ_meas : ∀ k i u v, Measurable[ℱ k] (fun ω ↦ τ k ω i u v))
    (hF_meas : ∀ i, Measurable (F i))
    (hw_L2 : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hw_zero : ∀ k i, μ[fun ω ↦ w k ω i | ℱ k] =ᵐ[μ] 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw_var : ∀ k i, μ[fun ω ↦ w k ω i ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ A + B * (Finset.Iic k).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
        (fun m ↦ (Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|)) ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar) :=
  ProbabilityTheory.ae_tendsto_delayedAsync hF hrec hτ_le hτ_tendsto hα_bnd hα_div hα_sq hx₀_meas
    hw_meas hα_meas hτ_meas hF_meas hw_L2 hw_zero hA hB hw_var

/-- **Appendix Lemma A.6 (`\label{thm:stoapp-xk-convg}`, linear conditional-variance form)**:
almost-sure convergence of delayed asynchronous stochastic approximation iterates to `xStar` under
a linear conditional variance bound (recalling
`ProbabilityTheory.ae_tendsto_delayedAsync_of_linear_condVar`). -/
theorem delayedAsync_ae_tendsto_of_linear_condVar
    {Ω ι L : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype ι] [Nonempty ι] [Fintype L] [Nonempty L]
    {ℱ : Filtration ℕ mΩ} {F : ι → (ι → L → ℝ) → ℝ} {xStar : ι → ℝ} {β : ℝ}
    (hF : IsMaxContraction F xStar β)
    {x : ℕ → Ω → ι → ℝ} {α : ℕ → Ω → ι → ℝ}
    {τ : ℕ → Ω → ι → ι → L → ℕ} {w : ℕ → Ω → ι → ℝ}
    (hrec : ∀ k ω i, x (k + 1) ω i = x k ω i + α k ω i *
      (F i (delayedAsyncMatrix (fun m ↦ x m ω) (τ k ω) i) - x k ω i + w k ω i))
    (hτ_le : ∀ k ω i u v, τ k ω i u v ≤ k)
    (hτ_tendsto : ∀ i u v, ∀ᵐ ω ∂μ, Tendsto (fun k ↦ τ k ω i u v) atTop atTop)
    (hα_bnd : ∀ k ω i, 0 ≤ α k ω i ∧ α k ω i ≤ 1)
    (hα_div : ∀ i, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ α k ω i))
    (hα_sq : ∀ i, ∀ᵐ ω ∂μ, Summable (fun k ↦ α k ω i ^ 2))
    (hx₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (fun ω ↦ x 0 ω i))
    (hw_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ w k ω i))
    (hα_meas : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ α k ω i))
    (hτ_meas : ∀ k i u v, Measurable[ℱ k] (fun ω ↦ τ k ω i u v))
    (hF_meas : ∀ i, Measurable (F i))
    (hw_L2 : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hw_zero : ∀ k i, μ[fun ω ↦ w k ω i | ℱ k] =ᵐ[μ] 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw_var : ∀ k i, μ[fun ω ↦ w k ω i ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ A + B * (Finset.Iic k).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
        (fun m ↦ Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|))) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar) :=
  ProbabilityTheory.ae_tendsto_delayedAsync_of_linear_condVar hF hrec hτ_le hτ_tendsto hα_bnd
    hα_div hα_sq hx₀_meas hw_meas hα_meas hτ_meas hF_meas hw_L2 hw_zero hA hB hw_var

/-- **Appendix Lemma A.7 (`\label{thm:sub-seq-inf-sum}`, `NVMDP.tex:2151–2158`)**: almost-sure
divergence of a bounded nonnegative series masked by independent Bernoulli random variables when
the expected series diverges (recalling `ProbabilityTheory.ae_not_summable_indep_bernoulli_mul`). -/
theorem bernoulliSeries_ae_not_summable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℝ} {I : ℕ → Ω → ℝ} {R_X : ℝ}
    (hX_bnd : ∀ m, 0 ≤ X m ∧ X m ≤ R_X)
    (hI_meas : ∀ m, Measurable (I m))
    (hI_bin : ∀ m ω, I m ω = 0 ∨ I m ω = 1)
    (hI_indep : iIndepFun I μ)
    (hdiv : ¬ Summable (fun m ↦ μ.real {ω | I m ω = 1} * X m)) :
    ∀ᵐ ω ∂μ, ¬ Summable (fun m ↦ I m ω * X m) :=
  ProbabilityTheory.ae_not_summable_indep_bernoulli_mul hX_bnd hI_meas hI_bin hI_indep hdiv

end AppendixRecalls

/-! ### Almost-sure convergence corollaries for all 5 Q-learning variants -/

section VariantCorollaries

variable {S A : Type*}

/-- **Corollary 1**: Almost-sure
convergence of NVMDP-Q-learning ($n = l = 1$, `classicQAgg`) to $\hat{Q}^*_t(s, a)$. -/
theorem nvmdpQ_ae_tendsto [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A]
    [DecidableEq A] {H : ℕ} [NeZero H] {M : NVMDP S A} (hγ : HasNonnegDiscount M)
    (hr : HasBoundedRewards M) {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {tsa : ℕ → Ω → (Fin H × S) × A}
    {nextState : ℕ → Ω → S} {α : ℕ → Ω → ℝ}
    (htsa_meas : ∀ k x, MeasurableSet[ℱ k] {ω | tsa k ω = x})
    (hnext_meas : ∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'})
    (hα_meas : ∀ k, StronglyMeasurable[ℱ k] (α k)) (hα_bnd : ∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1)
    (hα_div : ∀ x, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ if tsa k ω = x then α k ω else 0))
    (hα_sq : ∀ x, ∀ᵐ ω ∂μ, Summable (fun k ↦ (if tsa k ω = x then α k ω else 0) ^ 2))
    (htsa_io : ∀ x, ∀ᵐ ω ∂μ, ∀ K : ℕ, ∃ k ≥ K, tsa k ω = x)
    (hnext_cond : ∀ k s', μ[{ω | nextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      fun ω ↦ (M.transition (tsa k ω).1.1 (tsa k ω).1.2 (tsa k ω).2 s').toReal) :
    ∀ᵐ ω ∂μ, ∀ (t : Fin H) (s : S) (a : A),
      Tendsto (fun k ↦ nvmdpQTrajectory M (fun m ↦ tsa m ω) (fun m ↦ nextState m ω)
        (fun m ↦ α m ω) k (t, s) a 0 0) atTop (𝓝 (dpValueIterQ M H t s a)) := by
  let upd : ℕ → Ω → (Fin H × S) × A × Fin 1 := fun k ω ↦ ((tsa k ω).1, (tsa k ω).2, 0)
  have hupd_eq : ∀ k ω (x : (Fin H × S) × A), (upd k ω = (x.1, x.2, (0 : Fin 1))) ↔ tsa k ω = x :=
    fun k ω x ↦ by simp [upd, Prod.ext_iff]
  have hmain := genQLearning_ae_tendsto (n := 1) (l := 1) hγ hr
    (fun _ ↦ isMaxQPreserving_classicQAgg) (fun _ ↦ isNonexpansiveQAgg_classicQAgg) (upd := upd)
    (fun k ⟨ts, a, i⟩ ↦ by fin_cases i; simpa [hupd_eq k _ (ts, a)] using htsa_meas k (ts, a))
    hnext_meas hα_meas hα_bnd
    (fun ⟨ts, a, i⟩ ↦ by fin_cases i; simpa [hupd_eq _ _ (ts, a)] using hα_div (ts, a))
    (fun ⟨ts, a, i⟩ ↦ by fin_cases i; simpa [hupd_eq _ _ (ts, a)] using hα_sq (ts, a))
    (fun ⟨ts, a, i⟩ ↦ by fin_cases i; simpa [hupd_eq _ _ (ts, a)] using htsa_io (ts, a))
    hnext_cond
  filter_upwards [hmain] with ω hω t s a; exact hω 0 0 t s a

/-- **Corollary 2 (`\eqref{avg-q-learn-f}`)**: Almost-sure convergence of Averaged Q-learning
in NVMDPs to $\hat{Q}^*_t(s, a)$. -/
theorem averagedQ_ae_tendsto [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A]
    [DecidableEq A] {n l H : ℕ} [NeZero n] [NeZero l] [NeZero H] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {upd : ℕ → Ω → (Fin H × S) × A × Fin n} {nextState : ℕ → Ω → S} {α : ℕ → Ω → ℝ}
    (hupd_meas : ∀ k idx, MeasurableSet[ℱ k] {ω | upd k ω = idx})
    (hnext_meas : ∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'})
    (hα_meas : ∀ k, StronglyMeasurable[ℱ k] (α k)) (hα_bnd : ∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1)
    (hα_div : ∀ idx, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ if upd k ω = idx then α k ω else 0))
    (hα_sq : ∀ idx, ∀ᵐ ω ∂μ, Summable (fun k ↦ (if upd k ω = idx then α k ω else 0) ^ 2))
    (hupd_io : ∀ idx, ∀ᵐ ω ∂μ, ∀ K : ℕ, ∃ k ≥ K, upd k ω = idx)
    (hnext_cond : ∀ k s', μ[{ω | nextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      fun ω ↦ (M.transition (upd k ω).1.1 (upd k ω).1.2 (upd k ω).2.1 s').toReal) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin n) (j : Fin l) (t : Fin H) (s : S) (a : A),
      Tendsto (fun k ↦ genQTrajectory M (fun _ ↦ averagedQAgg) (fun m ↦ upd m ω)
        (fun m ↦ nextState m ω) (fun m ↦ α m ω) k (t, s) a i j)
        atTop (𝓝 (dpValueIterQ M H t s a)) :=
  genQLearning_ae_tendsto hγ hr (fun _ ↦ isMaxQPreserving_averagedQAgg)
    (fun _ ↦ isNonexpansiveQAgg_averagedQAgg) hupd_meas hnext_meas hα_meas hα_bnd hα_div hα_sq
    hupd_io hnext_cond

/-- **Corollary 2 (visit-indexed form, `\eqref{avg-q-learn-f}`)**: Almost-sure convergence of
Averaged Q-learning in NVMDPs to $\hat{Q}^*_t(s, a)$ under visit-time stopping schedules and
random track selection. -/
theorem averagedQ_ae_tendsto_of_visitTimes [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A] [DecidableEq A] {n l H : ℕ} [NeZero n] [NeZero l] [NeZero H]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ_pre ℱ : Filtration ℕ mΩ} (hpre_le : ∀ k, ℱ_pre k ≤ ℱ k)
    (hstep_le : ∀ k, ℱ k ≤ ℱ_pre (k + 1))
    {tsa : ℕ → Ω → (Fin H × S) × A} {track : ℕ → Ω → Fin n}
    {nextState : ℕ → Ω → S} {α : ℕ → Ω → ℝ}
    {visitTime : (Fin H × S) → A → ℕ → Ω → ℕ} {p : ℝ} (hp : 0 < p)
    (htsa_meas : ∀ k x, MeasurableSet[ℱ_pre k] {ω | tsa k ω = x})
    (htrack_meas : ∀ k i, MeasurableSet[ℱ k] {ω | track k ω = i})
    (hnext_meas : ∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'})
    (hα_meas : ∀ k, StronglyMeasurable[ℱ_pre k] (α k)) (hα_bnd : ∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1)
    (hvisit_meas : ∀ ts a m k, MeasurableSet[ℱ_pre k] {ω | visitTime ts a m ω = k})
    (hvisit_strict : ∀ ts a m ω, visitTime ts a m ω < visitTime ts a (m + 1) ω)
    (hvisit_hit : ∀ ts a m ω, tsa (visitTime ts a m ω) ω = (ts, a))
    (hvisit_only : ∀ ts a k ω, tsa k ω = (ts, a) → ∃ m, visitTime ts a m ω = k)
    (hα_visit_div : ∀ ts a, ∀ᵐ ω ∂μ, ¬ Summable (fun m ↦ α (visitTime ts a m ω) ω))
    (hα_visit_sq : ∀ ts a, ∀ᵐ ω ∂μ, Summable (fun m ↦ α (visitTime ts a m ω) ω ^ 2))
    (htrack_cond : ∀ k i,
      (fun _ ↦ p) ≤ᵐ[μ] μ[fun ω ↦ if track k ω = i then (1 : ℝ) else 0 | ℱ_pre k])
    (hnext_cond : ∀ k s', μ[{ω | nextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      fun ω ↦ (M.transition (tsa k ω).1.1 (tsa k ω).1.2 (tsa k ω).2 s').toReal) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin n) (j : Fin l) (t : Fin H) (s : S) (a : A),
      Tendsto (fun k ↦ genQTrajectory M (fun _ ↦ averagedQAgg)
        (fun m ↦ ((tsa m ω).1, (tsa m ω).2, track m ω))
        (fun m ↦ nextState m ω) (fun m ↦ α m ω) k (t, s) a i j)
        atTop (𝓝 (dpValueIterQ M H t s a)) :=
  genQLearning_ae_tendsto_of_visitTimes hγ hr (fun _ ↦ isMaxQPreserving_averagedQAgg)
    (fun _ ↦ isNonexpansiveQAgg_averagedQAgg) hpre_le hstep_le hp htsa_meas htrack_meas hnext_meas
    hα_meas hα_bnd hvisit_meas hvisit_strict hvisit_hit hvisit_only hα_visit_div hα_visit_sq
    htrack_cond hnext_cond

/-- **Corollary 3 (`\eqref{mmx-q-learn-f}`)**: Almost-sure convergence of Maxmin Q-learning
in NVMDPs to $\hat{Q}^*_t(s, a)$. -/
theorem maxminQ_ae_tendsto [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A]
    [DecidableEq A] {n l H : ℕ} [NeZero n] [NeZero l] [NeZero H] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {upd : ℕ → Ω → (Fin H × S) × A × Fin n} {nextState : ℕ → Ω → S} {α : ℕ → Ω → ℝ}
    (hupd_meas : ∀ k idx, MeasurableSet[ℱ k] {ω | upd k ω = idx})
    (hnext_meas : ∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'})
    (hα_meas : ∀ k, StronglyMeasurable[ℱ k] (α k)) (hα_bnd : ∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1)
    (hα_div : ∀ idx, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ if upd k ω = idx then α k ω else 0))
    (hα_sq : ∀ idx, ∀ᵐ ω ∂μ, Summable (fun k ↦ (if upd k ω = idx then α k ω else 0) ^ 2))
    (hupd_io : ∀ idx, ∀ᵐ ω ∂μ, ∀ K : ℕ, ∃ k ≥ K, upd k ω = idx)
    (hnext_cond : ∀ k s', μ[{ω | nextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      fun ω ↦ (M.transition (upd k ω).1.1 (upd k ω).1.2 (upd k ω).2.1 s').toReal) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin n) (j : Fin l) (t : Fin H) (s : S) (a : A),
      Tendsto (fun k ↦ genQTrajectory M (fun _ ↦ maxminQAgg) (fun m ↦ upd m ω)
        (fun m ↦ nextState m ω) (fun m ↦ α m ω) k (t, s) a i j)
        atTop (𝓝 (dpValueIterQ M H t s a)) :=
  genQLearning_ae_tendsto hγ hr (fun _ ↦ isMaxQPreserving_maxminQAgg)
    (fun _ ↦ isNonexpansiveQAgg_maxminQAgg) hupd_meas hnext_meas hα_meas hα_bnd hα_div hα_sq
    hupd_io hnext_cond

/-- **Corollary 3 (visit-indexed form, `\eqref{mmx-q-learn-f}`)**: Almost-sure convergence of
Maxmin Q-learning in NVMDPs to $\hat{Q}^*_t(s, a)$ under visit-time stopping schedules and random
track selection. -/
theorem maxminQ_ae_tendsto_of_visitTimes [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A] [DecidableEq A] {n l H : ℕ} [NeZero n] [NeZero l] [NeZero H]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ_pre ℱ : Filtration ℕ mΩ} (hpre_le : ∀ k, ℱ_pre k ≤ ℱ k)
    (hstep_le : ∀ k, ℱ k ≤ ℱ_pre (k + 1))
    {tsa : ℕ → Ω → (Fin H × S) × A} {track : ℕ → Ω → Fin n}
    {nextState : ℕ → Ω → S} {α : ℕ → Ω → ℝ}
    {visitTime : (Fin H × S) → A → ℕ → Ω → ℕ} {p : ℝ} (hp : 0 < p)
    (htsa_meas : ∀ k x, MeasurableSet[ℱ_pre k] {ω | tsa k ω = x})
    (htrack_meas : ∀ k i, MeasurableSet[ℱ k] {ω | track k ω = i})
    (hnext_meas : ∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'})
    (hα_meas : ∀ k, StronglyMeasurable[ℱ_pre k] (α k)) (hα_bnd : ∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1)
    (hvisit_meas : ∀ ts a m k, MeasurableSet[ℱ_pre k] {ω | visitTime ts a m ω = k})
    (hvisit_strict : ∀ ts a m ω, visitTime ts a m ω < visitTime ts a (m + 1) ω)
    (hvisit_hit : ∀ ts a m ω, tsa (visitTime ts a m ω) ω = (ts, a))
    (hvisit_only : ∀ ts a k ω, tsa k ω = (ts, a) → ∃ m, visitTime ts a m ω = k)
    (hα_visit_div : ∀ ts a, ∀ᵐ ω ∂μ, ¬ Summable (fun m ↦ α (visitTime ts a m ω) ω))
    (hα_visit_sq : ∀ ts a, ∀ᵐ ω ∂μ, Summable (fun m ↦ α (visitTime ts a m ω) ω ^ 2))
    (htrack_cond : ∀ k i,
      (fun _ ↦ p) ≤ᵐ[μ] μ[fun ω ↦ if track k ω = i then (1 : ℝ) else 0 | ℱ_pre k])
    (hnext_cond : ∀ k s', μ[{ω | nextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      fun ω ↦ (M.transition (tsa k ω).1.1 (tsa k ω).1.2 (tsa k ω).2 s').toReal) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin n) (j : Fin l) (t : Fin H) (s : S) (a : A),
      Tendsto (fun k ↦ genQTrajectory M (fun _ ↦ maxminQAgg)
        (fun m ↦ ((tsa m ω).1, (tsa m ω).2, track m ω))
        (fun m ↦ nextState m ω) (fun m ↦ α m ω) k (t, s) a i j)
        atTop (𝓝 (dpValueIterQ M H t s a)) :=
  genQLearning_ae_tendsto_of_visitTimes hγ hr (fun _ ↦ isMaxQPreserving_maxminQAgg)
    (fun _ ↦ isNonexpansiveQAgg_maxminQAgg) hpre_le hstep_le hp htsa_meas htrack_meas hnext_meas
    hα_meas hα_bnd hvisit_meas hvisit_strict hvisit_hit hvisit_only hα_visit_div hα_visit_sq
    htrack_cond hnext_cond

/-- **Corollary 4 (`\eqref{wta-q-learn-f}`)**: Almost-sure convergence of Weighted-Average
Q-learning (WtAvg-Q) in NVMDPs for $\lambda, \eta \in (0, 1)$ to $\hat{Q}^*_t(s, a)$. -/
theorem wtAvgQ_ae_tendsto [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A]
    [DecidableEq A] {n l H : ℕ} [NeZero n] [NeZero l] [NeZero H] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) {lam eta : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (heta0 : 0 < eta) (heta1 : eta < 1) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {upd : ℕ → Ω → (Fin H × S) × A × Fin n} {nextState : ℕ → Ω → S} {α : ℕ → Ω → ℝ}
    (hupd_meas : ∀ k idx, MeasurableSet[ℱ k] {ω | upd k ω = idx})
    (hnext_meas : ∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'})
    (hα_meas : ∀ k, StronglyMeasurable[ℱ k] (α k)) (hα_bnd : ∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1)
    (hα_div : ∀ idx, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ if upd k ω = idx then α k ω else 0))
    (hα_sq : ∀ idx, ∀ᵐ ω ∂μ, Summable (fun k ↦ (if upd k ω = idx then α k ω else 0) ^ 2))
    (hupd_io : ∀ idx, ∀ᵐ ω ∂μ, ∀ K : ℕ, ∃ k ≥ K, upd k ω = idx)
    (hnext_cond : ∀ k s', μ[{ω | nextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      fun ω ↦ (M.transition (upd k ω).1.1 (upd k ω).1.2 (upd k ω).2.1 s').toReal) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin n) (j : Fin l) (t : Fin H) (s : S) (a : A),
      Tendsto (fun k ↦ genQTrajectory M (fun idx ↦ wtAvgQAgg lam eta idx) (fun m ↦ upd m ω)
        (fun m ↦ nextState m ω) (fun m ↦ α m ω) k (t, s) a i j)
        atTop (𝓝 (dpValueIterQ M H t s a)) :=
  genQLearning_ae_tendsto hγ hr (fun idx ↦ isMaxQPreserving_wtAvgQAgg hlam0 hlam1 idx)
    (fun idx ↦ isNonexpansiveQAgg_wtAvgQAgg hlam0 hlam1 heta0 heta1 idx) hupd_meas hnext_meas
    hα_meas hα_bnd hα_div hα_sq hupd_io hnext_cond

/-- **Corollary 4 (visit-indexed form, `\eqref{wta-q-learn-f}`)**: Almost-sure convergence of
Weighted-Average Q-learning (WtAvg-Q) in NVMDPs for $\lambda, \eta \in (0, 1)$ to
$\hat{Q}^*_t(s, a)$ under visit-time stopping schedules and random track selection. -/
theorem wtAvgQ_ae_tendsto_of_visitTimes [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A] [DecidableEq A] {n l H : ℕ} [NeZero n] [NeZero l] [NeZero H]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (heta0 : 0 < eta) (heta1 : eta < 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ_pre ℱ : Filtration ℕ mΩ} (hpre_le : ∀ k, ℱ_pre k ≤ ℱ k)
    (hstep_le : ∀ k, ℱ k ≤ ℱ_pre (k + 1))
    {tsa : ℕ → Ω → (Fin H × S) × A} {track : ℕ → Ω → Fin n}
    {nextState : ℕ → Ω → S} {α : ℕ → Ω → ℝ}
    {visitTime : (Fin H × S) → A → ℕ → Ω → ℕ} {p : ℝ} (hp : 0 < p)
    (htsa_meas : ∀ k x, MeasurableSet[ℱ_pre k] {ω | tsa k ω = x})
    (htrack_meas : ∀ k i, MeasurableSet[ℱ k] {ω | track k ω = i})
    (hnext_meas : ∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'})
    (hα_meas : ∀ k, StronglyMeasurable[ℱ_pre k] (α k)) (hα_bnd : ∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1)
    (hvisit_meas : ∀ ts a m k, MeasurableSet[ℱ_pre k] {ω | visitTime ts a m ω = k})
    (hvisit_strict : ∀ ts a m ω, visitTime ts a m ω < visitTime ts a (m + 1) ω)
    (hvisit_hit : ∀ ts a m ω, tsa (visitTime ts a m ω) ω = (ts, a))
    (hvisit_only : ∀ ts a k ω, tsa k ω = (ts, a) → ∃ m, visitTime ts a m ω = k)
    (hα_visit_div : ∀ ts a, ∀ᵐ ω ∂μ, ¬ Summable (fun m ↦ α (visitTime ts a m ω) ω))
    (hα_visit_sq : ∀ ts a, ∀ᵐ ω ∂μ, Summable (fun m ↦ α (visitTime ts a m ω) ω ^ 2))
    (htrack_cond : ∀ k i,
      (fun _ ↦ p) ≤ᵐ[μ] μ[fun ω ↦ if track k ω = i then (1 : ℝ) else 0 | ℱ_pre k])
    (hnext_cond : ∀ k s', μ[{ω | nextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      fun ω ↦ (M.transition (tsa k ω).1.1 (tsa k ω).1.2 (tsa k ω).2 s').toReal) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin n) (j : Fin l) (t : Fin H) (s : S) (a : A),
      Tendsto (fun k ↦ genQTrajectory M (fun idx ↦ wtAvgQAgg lam eta idx)
        (fun m ↦ ((tsa m ω).1, (tsa m ω).2, track m ω))
        (fun m ↦ nextState m ω) (fun m ↦ α m ω) k (t, s) a i j)
        atTop (𝓝 (dpValueIterQ M H t s a)) :=
  genQLearning_ae_tendsto_of_visitTimes hγ hr
    (fun idx ↦ isMaxQPreserving_wtAvgQAgg hlam0 hlam1 idx)
    (fun idx ↦ isNonexpansiveQAgg_wtAvgQAgg hlam0 hlam1 heta0 heta1 idx)
    hpre_le hstep_le hp htsa_meas htrack_meas hnext_meas hα_meas hα_bnd hvisit_meas hvisit_strict
    hvisit_hit hvisit_only hα_visit_div hα_visit_sq htrack_cond hnext_cond

/-- **Corollary 5 (`\eqref{ptm-q-learn-f}`)**: Almost-sure convergence of Present-Track-Maxmin
Q-learning (PTMxm-Q) in NVMDPs to $\hat{Q}^*_t(s, a)$. -/
theorem ptMxmQ_ae_tendsto [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A]
    [DecidableEq A] {n l H : ℕ} [NeZero n] [NeZero l] [NeZero H] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {upd : ℕ → Ω → (Fin H × S) × A × Fin n} {nextState : ℕ → Ω → S} {α : ℕ → Ω → ℝ}
    (hupd_meas : ∀ k idx, MeasurableSet[ℱ k] {ω | upd k ω = idx})
    (hnext_meas : ∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'})
    (hα_meas : ∀ k, StronglyMeasurable[ℱ k] (α k)) (hα_bnd : ∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1)
    (hα_div : ∀ idx, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ if upd k ω = idx then α k ω else 0))
    (hα_sq : ∀ idx, ∀ᵐ ω ∂μ, Summable (fun k ↦ (if upd k ω = idx then α k ω else 0) ^ 2))
    (hupd_io : ∀ idx, ∀ᵐ ω ∂μ, ∀ K : ℕ, ∃ k ≥ K, upd k ω = idx)
    (hnext_cond : ∀ k s', μ[{ω | nextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      fun ω ↦ (M.transition (upd k ω).1.1 (upd k ω).1.2 (upd k ω).2.1 s').toReal) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin n) (j : Fin l) (t : Fin H) (s : S) (a : A),
      Tendsto (fun k ↦ genQTrajectory M (fun idx ↦ ptMxmQAgg idx) (fun m ↦ upd m ω)
        (fun m ↦ nextState m ω) (fun m ↦ α m ω) k (t, s) a i j)
        atTop (𝓝 (dpValueIterQ M H t s a)) :=
  genQLearning_ae_tendsto hγ hr (fun idx ↦ isMaxQPreserving_ptMxmQAgg idx)
    (fun idx ↦ isNonexpansiveQAgg_ptMxmQAgg idx) hupd_meas hnext_meas hα_meas hα_bnd hα_div hα_sq
    hupd_io hnext_cond

/-- **Corollary 5 (visit-indexed form, `\eqref{ptm-q-learn-f}`)**: Almost-sure convergence of
Present-Track-Maxmin Q-learning (PTMxm-Q) in NVMDPs to $\hat{Q}^*_t(s, a)$ under visit-time
stopping schedules and random track selection. -/
theorem ptMxmQ_ae_tendsto_of_visitTimes [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A] [DecidableEq A] {n l H : ℕ} [NeZero n] [NeZero l] [NeZero H]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ_pre ℱ : Filtration ℕ mΩ} (hpre_le : ∀ k, ℱ_pre k ≤ ℱ k)
    (hstep_le : ∀ k, ℱ k ≤ ℱ_pre (k + 1))
    {tsa : ℕ → Ω → (Fin H × S) × A} {track : ℕ → Ω → Fin n}
    {nextState : ℕ → Ω → S} {α : ℕ → Ω → ℝ}
    {visitTime : (Fin H × S) → A → ℕ → Ω → ℕ} {p : ℝ} (hp : 0 < p)
    (htsa_meas : ∀ k x, MeasurableSet[ℱ_pre k] {ω | tsa k ω = x})
    (htrack_meas : ∀ k i, MeasurableSet[ℱ k] {ω | track k ω = i})
    (hnext_meas : ∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'})
    (hα_meas : ∀ k, StronglyMeasurable[ℱ_pre k] (α k)) (hα_bnd : ∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1)
    (hvisit_meas : ∀ ts a m k, MeasurableSet[ℱ_pre k] {ω | visitTime ts a m ω = k})
    (hvisit_strict : ∀ ts a m ω, visitTime ts a m ω < visitTime ts a (m + 1) ω)
    (hvisit_hit : ∀ ts a m ω, tsa (visitTime ts a m ω) ω = (ts, a))
    (hvisit_only : ∀ ts a k ω, tsa k ω = (ts, a) → ∃ m, visitTime ts a m ω = k)
    (hα_visit_div : ∀ ts a, ∀ᵐ ω ∂μ, ¬ Summable (fun m ↦ α (visitTime ts a m ω) ω))
    (hα_visit_sq : ∀ ts a, ∀ᵐ ω ∂μ, Summable (fun m ↦ α (visitTime ts a m ω) ω ^ 2))
    (htrack_cond : ∀ k i,
      (fun _ ↦ p) ≤ᵐ[μ] μ[fun ω ↦ if track k ω = i then (1 : ℝ) else 0 | ℱ_pre k])
    (hnext_cond : ∀ k s', μ[{ω | nextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      fun ω ↦ (M.transition (tsa k ω).1.1 (tsa k ω).1.2 (tsa k ω).2 s').toReal) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin n) (j : Fin l) (t : Fin H) (s : S) (a : A),
      Tendsto (fun k ↦ genQTrajectory M (fun idx ↦ ptMxmQAgg idx)
        (fun m ↦ ((tsa m ω).1, (tsa m ω).2, track m ω))
        (fun m ↦ nextState m ω) (fun m ↦ α m ω) k (t, s) a i j)
        atTop (𝓝 (dpValueIterQ M H t s a)) :=
  genQLearning_ae_tendsto_of_visitTimes hγ hr (fun idx ↦ isMaxQPreserving_ptMxmQAgg idx)
    (fun idx ↦ isNonexpansiveQAgg_ptMxmQAgg idx) hpre_le hstep_le hp htsa_meas htrack_meas
    hnext_meas hα_meas hα_bnd hvisit_meas hvisit_strict hvisit_hit hvisit_only hα_visit_div
    hα_visit_sq htrack_cond hnext_cond

end VariantCorollaries

/-! ### Explicit two-filtration i.i.d. probability-space witness (`n = 2, l = 1, H = 1`) -/

section ProbabilityWitness

/-- Fair coin probability mass function on `Bool`, assigning mass `1 / 2` to both outcomes. -/
noncomputable def fairCoinPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹)
    (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

/-- Definitional unfolding of `fairCoinPMF`. -/
theorem fairCoinPMF_def :
    fairCoinPMF = PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹)
      (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]) := by rfl

/-- Evaluation of `fairCoinPMF` at any Boolean outcome. -/
@[simp, grind =]
theorem fairCoinPMF_apply (b : Bool) : fairCoinPMF b = (2 : ℝ≥0∞)⁻¹ := by rfl

/-- Real-valued probability of each outcome under `fairCoinPMF`. -/
theorem fairCoinPMF_toReal (b : Bool) : (fairCoinPMF b).toReal = 1 / 2 := by
  simp [fairCoinPMF_apply, ENNReal.toReal_inv]

/-- Two-state, two-action, horizon-1 NVMDP with fair coin transitions and state-dependent
rewards `1` (`a = true, s' = true`), `0` (`a = true, s' = false`), and `-1` (`a = false`). -/
noncomputable def twoStateNVMDP : NVMDP Bool Bool where
  transition _ _ _ := fairCoinPMF
  reward _ _ a s' := if a then (if s' then 1 else 0) else -1
  discount := 0

/-- Definitional unfolding of `twoStateNVMDP`. -/
theorem twoStateNVMDP_def :
    twoStateNVMDP =
      { transition := fun _ _ _ ↦ fairCoinPMF
        reward := fun _ _ a s' ↦ if a then (if s' then 1 else 0) else -1
        discount := 0 } := by rfl

/-- Transition distribution of `twoStateNVMDP` is `fairCoinPMF`. -/
@[simp, grind =]
theorem twoStateNVMDP_transition (t : ℕ) (s a : Bool) :
    twoStateNVMDP.transition t s a = fairCoinPMF := by rfl

/-- Immediate reward of `twoStateNVMDP`. -/
@[simp, grind =]
theorem twoStateNVMDP_reward (t : ℕ) (s a s' : Bool) :
    twoStateNVMDP.reward t s a s' = if a then (if s' then 1 else 0) else -1 := by rfl

/-- Discount schedule of `twoStateNVMDP`. -/
@[simp, grind =]
theorem twoStateNVMDP_discount (t : ℕ) (s a s' : Bool) :
    twoStateNVMDP.discount t s a s' = 0 := by rfl

/-- `twoStateNVMDP` has nonnegative discounts. -/
theorem hasNonnegDiscount_twoStateNVMDP : HasNonnegDiscount twoStateNVMDP := by
  intro t s a s'; simp

/-- `twoStateNVMDP` has bounded rewards (with bound `1`). -/
theorem hasBoundedRewards_twoStateNVMDP : HasBoundedRewards twoStateNVMDP := by
  refine ⟨1, zero_lt_one, fun t s a s' ↦ ?_⟩
  cases a <;> cases s' <;> simp

/-- Exact optimal DP Q-value `dpValueIterQ twoStateNVMDP 1 0 s true = 1 / 2`. -/
@[simp]
theorem dpValueIterQ_twoStateNVMDP_true (s : Bool) :
    dpValueIterQ twoStateNVMDP 1 0 s true = 1 / 2 := by
  rw [dpValueIterQ_of_lt twoStateNVMDP (by omega)]
  simp only [Nat.reduceAdd, dpValueIterV_of_ge twoStateNVMDP le_rfl, mul_zero,
    Finset.sum_const_zero, add_zero, avgReward_eq_sum, twoStateNVMDP_transition,
    fairCoinPMF_toReal, twoStateNVMDP_reward]
  norm_num [Fintype.sum_bool]

/-- Exact optimal DP Q-value `dpValueIterQ twoStateNVMDP 1 0 s false = -1`. -/
@[simp]
theorem dpValueIterQ_twoStateNVMDP_false (s : Bool) :
    dpValueIterQ twoStateNVMDP 1 0 s false = -1 := by
  rw [dpValueIterQ_of_lt twoStateNVMDP (by omega)]
  simp only [Nat.reduceAdd, dpValueIterV_of_ge twoStateNVMDP le_rfl, mul_zero,
    Finset.sum_const_zero, add_zero, avgReward_eq_sum, twoStateNVMDP_transition,
    fairCoinPMF_toReal, twoStateNVMDP_reward]
  norm_num [Fintype.sum_bool]

/-- `twoStateNVMDP` has distinct optimal action-values for `true` vs `false`. -/
theorem dpValueIterQ_twoStateNVMDP_ne :
    dpValueIterQ twoStateNVMDP 1 0 false true ≠ dpValueIterQ twoStateNVMDP 1 0 false false := by
  simp; norm_num

/-- Product probability measure of i.i.d. fair coin flips on `ℕ → Bool`. -/
noncomputable def coinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ fairCoinPMF.toMeasure)

/-- Definitional unfolding of `coinMeasure`. -/
theorem coinMeasure_def :
    coinMeasure = Measure.infinitePi (fun _ : ℕ ↦ fairCoinPMF.toMeasure) := by rfl

/-- `coinMeasure` is a probability measure. -/
theorem isProbabilityMeasure_coinMeasure : IsProbabilityMeasure coinMeasure := by
  have : ∀ _ : ℕ, IsProbabilityMeasure fairCoinPMF.toMeasure := fun _ ↦ inferInstance
  rw [coinMeasure_def]; infer_instance

/-- $\sigma$-algebra on `ℕ → Bool` generated by coordinates `< N`. -/
@[instance_reducible]
def coordPrefixMeasSpace (N : ℕ) : MeasurableSpace (ℕ → Bool) :=
  MeasurableSpace.comap (fun ω (j : Finset.range N) ↦ ω j.1) inferInstance

/-- Definitional unfolding of `coordPrefixMeasSpace`. -/
theorem coordPrefixMeasSpace_def (N : ℕ) :
    coordPrefixMeasSpace N =
      MeasurableSpace.comap (fun ω (j : Finset.range N) ↦ ω j.1) inferInstance := by rfl

/-- `coordPrefixMeasSpace N` is a sub-$\sigma$-algebra of the product $\sigma$-algebra. -/
theorem coordPrefixMeasSpace_le (N : ℕ) :
    coordPrefixMeasSpace N ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) := by
  let proj : (ℕ → Bool) → (Finset.range N → Bool) := fun ω j ↦ ω j.1
  have hproj : @Measurable _ _ MeasurableSpace.pi MeasurableSpace.pi proj :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
  rw [coordPrefixMeasSpace_def]
  exact hproj.comap_le

/-- Monotonicity of `coordPrefixMeasSpace` in the coordinate prefix bound. -/
theorem coordPrefixMeasSpace_mono {M N : ℕ} (hMN : M ≤ N) :
    coordPrefixMeasSpace M ≤ coordPrefixMeasSpace N := by
  let res : (Π _ : Finset.range N, Bool) → (Π _ : Finset.range M, Bool) :=
    fun f j ↦ f ⟨j.1, Finset.range_mono hMN j.2⟩
  have hres : Measurable res := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
  have hcomp : (fun (ω : ℕ → Bool) (j : Finset.range M) ↦ ω j.1) =
      res ∘ (fun ω (j : Finset.range N) ↦ ω j.1) := rfl
  rw [coordPrefixMeasSpace_def, coordPrefixMeasSpace_def, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hres.comap_le

/-- Pre-track filtration $\mathcal{F}_{\mathrm{pre}, k}$ generated by coordinates `< 2 * k`. -/
def preTrackFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq k := coordPrefixMeasSpace (2 * k)
  mono' _ _ h := coordPrefixMeasSpace_mono (Nat.mul_le_mul_left 2 h)
  le' k := coordPrefixMeasSpace_le (2 * k)

/-- Post-track / pre-transition filtration $\mathcal{F}_k$ generated by coordinates
`< 2 * k + 1`. -/
def postTrackFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq k := coordPrefixMeasSpace (2 * k + 1)
  mono' _ _ h := coordPrefixMeasSpace_mono (by omega)
  le' k := coordPrefixMeasSpace_le (2 * k + 1)

/-- Pointwise evaluation of `preTrackFiltration`. -/
@[simp, grind =]
theorem preTrackFiltration_apply (k : ℕ) :
    (preTrackFiltration k : MeasurableSpace (ℕ → Bool)) = coordPrefixMeasSpace (2 * k) := by rfl

/-- Pointwise evaluation of `postTrackFiltration`. -/
@[simp, grind =]
theorem postTrackFiltration_apply (k : ℕ) :
    (postTrackFiltration k : MeasurableSpace (ℕ → Bool)) =
      coordPrefixMeasSpace (2 * k + 1) := by rfl

/-- Pre-track history is contained in post-track history at every step `k`. -/
theorem preTrackFiltration_le_postTrackFiltration (k : ℕ) :
    preTrackFiltration k ≤ postTrackFiltration k :=
  coordPrefixMeasSpace_mono (by omega)

/-- Post-track history at step `k` is contained in pre-track history at step `k + 1`. -/
theorem postTrackFiltration_le_preTrackFiltration_succ (k : ℕ) :
    postTrackFiltration k ≤ preTrackFiltration (k + 1) :=
  coordPrefixMeasSpace_mono (by omega)

private lemma measurable_coord_of_lt {m N : ℕ} (hm : m < N) :
    Measurable[coordPrefixMeasSpace N] (fun ω : ℕ → Bool ↦ ω m) := by
  let evalm : (Π _ : Finset.range N, Bool) → Bool := fun f ↦ f ⟨m, Finset.mem_range.mpr hm⟩
  have hcomp : (fun ω : ℕ → Bool ↦ ω m) =
      evalm ∘ (fun ω (j : Finset.range N) ↦ ω j.1) := rfl
  rw [coordPrefixMeasSpace_def, hcomp]
  exact (measurable_pi_apply (⟨m, Finset.mem_range.mpr hm⟩ : Finset.range N)).comp
    (Measurable.of_comap_le le_rfl)

private lemma indep_coord_coordPrefix (m : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω m) inferInstance)
      (coordPrefixMeasSpace m) coinMeasure := by
  have : ∀ _ : ℕ, IsProbabilityMeasure fairCoinPMF.toMeasure := fun _ ↦ inferInstance
  have hind : iIndepFun (fun i (ω : ℕ → Bool) ↦ ω i) coinMeasure := by
    rw [coinMeasure_def]
    exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hdisj : Disjoint ({m} : Finset ℕ) (Finset.range m) :=
    Finset.disjoint_singleton_left.mpr Finset.notMem_range_self
  have hfin := hind.indepFun_finset {m} (Finset.range m) hdisj (fun i ↦ measurable_pi_apply i)
  have hcomp := hfin.comp
    (measurable_pi_apply (⟨m, Finset.mem_singleton_self m⟩ : ({m} : Finset ℕ)))
    measurable_id
  rw [coordPrefixMeasSpace_def]
  exact (IndepFun_iff_Indep _ _ _).mp hcomp

private lemma condExp_coord_coordPrefix (m : ℕ) (g : Bool → ℝ) :
    coinMeasure[fun ω ↦ g (ω m) | coordPrefixMeasSpace m] =ᵐ[coinMeasure]
      fun _ ↦ (g false + g true) / 2 := by
  have : ∀ _ : ℕ, IsProbabilityMeasure fairCoinPMF.toMeasure := fun _ ↦ inferInstance
  let _ : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  have hle₁ : MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω m) inferInstance ≤
      MeasurableSpace.pi :=
    @Measurable.comap_le _ _ MeasurableSpace.pi _ _ (measurable_pi_apply m)
  have hle₂ : coordPrefixMeasSpace m ≤ MeasurableSpace.pi := coordPrefixMeasSpace_le m
  have hg_sm :
      StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω m) inferInstance]
        (fun ω ↦ g (ω m)) :=
    ((@Measurable.of_discrete Bool ℝ _ _ _ g).comp
      (Measurable.of_comap_le
        (m₁ := MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω m) inferInstance)
        le_rfl)).stronglyMeasurable
  have hce := condExp_indep_eq hle₁ hle₂ hg_sm (indep_coord_coordPrefix m)
  have hmap : coinMeasure.map (fun ω ↦ ω m) = fairCoinPMF.toMeasure := by
    rw [coinMeasure_def]; exact Measure.infinitePi_map_eval _ m
  have hint : ∫ ω, g (ω m) ∂coinMeasure = (g false + g true) / 2 := by
    rw [← integral_map (measurable_pi_apply m).aemeasurable
      (@Measurable.of_discrete Bool ℝ _ _ _ g).aestronglyMeasurable, hmap,
      PMF.integral_eq_sum]
    simp; ring
  filter_upwards [hce] with ω hω
  exact hω.trans hint

/-- Canonical slot index in `{0, 1, 2, 3}` for each pair `((t, s), a) : (Fin 1 × Bool) × Bool`. -/
def cyclicSlot (x : (Fin 1 × Bool) × Bool) : ℕ :=
  (if x.1.2 then 2 else 0) + (if x.2 then 1 else 0)

/-- Definitional unfolding of `cyclicSlot`. -/
theorem cyclicSlot_def (x : (Fin 1 × Bool) × Bool) :
    cyclicSlot x = (if x.1.2 then 2 else 0) + (if x.2 then 1 else 0) := by rfl

/-- `cyclicSlot x` is strictly less than `4`. -/
theorem cyclicSlot_lt_four (x : (Fin 1 × Bool) × Bool) : cyclicSlot x < 4 := by
  rcases x with ⟨⟨t, s⟩, a⟩; cases s <;> cases a <;> simp [cyclicSlot_def]

/-- Inverse cyclic mapping from step index `k` to `(Fin 1 × Bool) × Bool`. -/
def cyclicPair (k : ℕ) : (Fin 1 × Bool) × Bool :=
  ((0, decide (2 ≤ k % 4)), decide (k % 2 = 1))

/-- Definitional unfolding of `cyclicPair`. -/
theorem cyclicPair_def (k : ℕ) :
    cyclicPair k = ((0, decide (2 ≤ k % 4)), decide (k % 2 = 1)) := by rfl

/-- Round-trip property `cyclicSlot (cyclicPair k) = k % 4`. -/
@[simp]
theorem cyclicSlot_cyclicPair (k : ℕ) : cyclicSlot (cyclicPair k) = k % 4 := by
  simp only [cyclicSlot_def, cyclicPair_def]
  by_cases h1 : 2 ≤ k % 4 <;> by_cases h2 : k % 2 = 1 <;> simp [h1, h2] <;> omega

/-- Round-trip property `cyclicPair (4 * m + cyclicSlot x) = x`. -/
@[simp]
theorem cyclicPair_four_mul_add_slot (x : (Fin 1 × Bool) × Bool) (m : ℕ) :
    cyclicPair (4 * m + cyclicSlot x) = x := by
  rcases x with ⟨⟨t, s⟩, a⟩
  fin_cases t
  cases s <;> cases a <;> simp [cyclicPair_def, cyclicSlot_def] <;> omega

/-- Deterministic cyclic exploration schedule `tsa` over `(Fin 1 × Bool) × Bool`. -/
def cyclicTSA (k : ℕ) (_ : ℕ → Bool) : (Fin 1 × Bool) × Bool :=
  cyclicPair k

/-- Pointwise evaluation of `cyclicTSA`. -/
@[simp, grind =]
theorem cyclicTSA_apply (k : ℕ) (ω : ℕ → Bool) : cyclicTSA k ω = cyclicPair k := by rfl

/-- Visit-time schedule `visitTime ts a m` for the `m`-th visit to `(ts, a)`. -/
def cyclicVisitTime (ts : Fin 1 × Bool) (a : Bool) (m : ℕ) (_ : ℕ → Bool) : ℕ :=
  4 * m + cyclicSlot (ts, a)

/-- Pointwise evaluation of `cyclicVisitTime`. -/
@[simp, grind =]
theorem cyclicVisitTime_apply (ts : Fin 1 × Bool) (a : Bool) (m : ℕ) (ω : ℕ → Bool) :
    cyclicVisitTime ts a m ω = 4 * m + cyclicSlot (ts, a) := by rfl

/-- Visit times under `cyclicVisitTime` are strictly increasing in `m`. -/
theorem cyclicVisitTime_strictMono (ts : Fin 1 × Bool) (a : Bool) (m : ℕ) (ω : ℕ → Bool) :
    cyclicVisitTime ts a m ω < cyclicVisitTime ts a (m + 1) ω := by
  simp

/-- Every visit time `cyclicVisitTime ts a m ω` hits `(ts, a)` in `cyclicTSA`. -/
theorem cyclicTSA_cyclicVisitTime (ts : Fin 1 × Bool) (a : Bool) (m : ℕ) (ω : ℕ → Bool) :
    cyclicTSA (cyclicVisitTime ts a m ω) ω = (ts, a) := by
  simp

/-- Only visit times in the range of `cyclicVisitTime ts a · ω` visit `(ts, a)`. -/
theorem cyclicVisitTime_only (ts : Fin 1 × Bool) (a : Bool) (k : ℕ) (ω : ℕ → Bool)
    (h : cyclicTSA k ω = (ts, a)) : ∃ m, cyclicVisitTime ts a m ω = k := by
  refine Exists.intro (k / 4) ?_
  have hslot : cyclicSlot (ts, a) = k % 4 := by
    have := congrArg cyclicSlot h
    simpa using this.symm
  simp [hslot, Nat.div_add_mod]

/-- Epoch-indexed harmonic step size $\alpha_k = 1 / (\lfloor k / 4 \rfloor + 1)$. -/
noncomputable def cyclicStepSize (k : ℕ) (_ : ℕ → Bool) : ℝ :=
  1 / (((k / 4 : ℕ) : ℝ) + 1)

/-- Pointwise evaluation of `cyclicStepSize`. -/
@[simp, grind =]
theorem cyclicStepSize_apply (k : ℕ) (ω : ℕ → Bool) :
    cyclicStepSize k ω = 1 / (((k / 4 : ℕ) : ℝ) + 1) := by rfl

/-- Step sizes `cyclicStepSize` lie in `[0, 1]`. -/
theorem cyclicStepSize_mem_unit (k : ℕ) (ω : ℕ → Bool) :
    0 ≤ cyclicStepSize k ω ∧ cyclicStepSize k ω ≤ 1 := by
  rw [cyclicStepSize_apply]
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  linarith [Nat.cast_nonneg (α := ℝ) (k / 4)]

/-- At the `m`-th visit time, `cyclicStepSize` equals the harmonic sequence `1 / (m + 1)`. -/
theorem cyclicStepSize_cyclicVisitTime (ts : Fin 1 × Bool) (a : Bool) (m : ℕ) (ω : ℕ → Bool) :
    cyclicStepSize (cyclicVisitTime ts a m ω) ω = 1 / ((m : ℝ) + 1) := by
  have hslot : cyclicSlot (ts, a) < 4 := cyclicSlot_lt_four (ts, a)
  have hdiv : (4 * m + cyclicSlot (ts, a)) / 4 = m := by omega
  simp [hdiv]

/-- Visit-indexed step sizes under `cyclicStepSize` form a Robbins–Monro sequence (`not Summable`
and `Summable` of squares). -/
theorem isRobbinsMonroStepSize_cyclicStepSize_visit (ts : Fin 1 × Bool) (a : Bool)
    (ω : ℕ → Bool) :
    IsRobbinsMonroStepSize (fun m ↦ cyclicStepSize (cyclicVisitTime ts a m ω) ω) := by
  have hfun : (fun m ↦ cyclicStepSize (cyclicVisitTime ts a m ω) ω) =
      fun m : ℕ ↦ 1 / ((m : ℝ) + 1) :=
    funext fun m ↦ cyclicStepSize_cyclicVisitTime ts a m ω
  rw [hfun]
  exact ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ

/-- Random track selection `track k ω ∈ Fin 2` driven by coordinate `2 * k`. -/
def coinTrack (k : ℕ) (ω : ℕ → Bool) : Fin 2 :=
  if ω (2 * k) then 1 else 0

/-- Pointwise evaluation of `coinTrack`. -/
@[simp, grind =]
theorem coinTrack_apply (k : ℕ) (ω : ℕ → Bool) :
    coinTrack k ω = if ω (2 * k) then 1 else 0 := by rfl

/-- Random next-state transition `nextState k ω : Bool` driven by coordinate `2 * k + 1`. -/
def coinNextState (k : ℕ) (ω : ℕ → Bool) : Bool :=
  ω (2 * k + 1)

/-- Pointwise evaluation of `coinNextState`. -/
@[simp, grind =]
theorem coinNextState_apply (k : ℕ) (ω : ℕ → Bool) : coinNextState k ω = ω (2 * k + 1) := by rfl

private lemma frequently_upd_of_not_summable' {ι : Type*} [DecidableEq ι] {upd : ℕ → ι}
    {α : ℕ → ℝ} {idx : ι} (hdiv : ¬ Summable (fun k ↦ if upd k = idx then α k else 0)) :
    ∀ K : ℕ, ∃ k ≥ K, upd k = idx := by
  by_contra hnot; push Not at hnot; obtain ⟨K, hK⟩ := hnot; apply hdiv
  refine summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk; exact ite_eq_right_iff.mpr fun h ↦ absurd h (hK k hk)

private lemma measurableSet_cyclicTSA (k : ℕ) (x : (Fin 1 × Bool) × Bool) :
    MeasurableSet[preTrackFiltration k] {ω | cyclicTSA k ω = x} := by
  by_cases h : cyclicPair k = x
  · have : {ω : ℕ → Bool | cyclicTSA k ω = x} = Set.univ := by ext ω; simp [h]
    rw [this]; exact @MeasurableSet.univ _ (preTrackFiltration k)
  · have : {ω : ℕ → Bool | cyclicTSA k ω = x} = ∅ := by ext ω; simp [h]
    rw [this]; exact @MeasurableSet.empty _ (preTrackFiltration k)

private lemma measurableSet_cyclicVisitTime (ts : Fin 1 × Bool) (a : Bool) (m k : ℕ) :
    MeasurableSet[preTrackFiltration k] {ω | cyclicVisitTime ts a m ω = k} := by
  by_cases h : 4 * m + cyclicSlot (ts, a) = k
  · have : {ω : ℕ → Bool | cyclicVisitTime ts a m ω = k} = Set.univ := by ext ω; simp [h]
    rw [this]; exact @MeasurableSet.univ _ (preTrackFiltration k)
  · have : {ω : ℕ → Bool | cyclicVisitTime ts a m ω = k} = ∅ := by ext ω; simp [h]
    rw [this]; exact @MeasurableSet.empty _ (preTrackFiltration k)

private lemma measurableSet_coinTrack (k : ℕ) (i : Fin 2) :
    MeasurableSet[postTrackFiltration k] {ω | coinTrack k ω = i} := by
  have hm : Measurable[postTrackFiltration k] (coinTrack k) := by
    have hfn : coinTrack k = (fun b ↦ if b then (1 : Fin 2) else 0) ∘ (fun ω ↦ ω (2 * k)) := by
      ext ω; simp
    rw [hfn, postTrackFiltration_apply]
    exact (@Measurable.of_discrete Bool (Fin 2) _ _ _ _).comp (measurable_coord_of_lt (by omega))
  exact hm (measurableSet_singleton i)

private lemma measurableSet_coinNextState (k : ℕ) (s' : Bool) :
    MeasurableSet[postTrackFiltration (k + 1)] {ω | coinNextState k ω = s'} := by
  have hfn : coinNextState k = fun ω ↦ ω (2 * k + 1) := by ext ω; simp
  rw [hfn, postTrackFiltration_apply]
  exact (measurable_coord_of_lt (by omega)) (measurableSet_singleton s')

private lemma condExp_coinTrack (k : ℕ) (i : Fin 2) :
    (fun _ ↦ (1 / 2 : ℝ)) ≤ᵐ[coinMeasure]
      coinMeasure[fun ω ↦ if coinTrack k ω = i then (1 : ℝ) else 0 | preTrackFiltration k] := by
  have hce := condExp_coord_coordPrefix (2 * k)
    (fun b ↦ if (if b then (1 : Fin 2) else 0) = i then (1 : ℝ) else 0)
  have hsum : ((if (if false then (1 : Fin 2) else 0) = i then (1 : ℝ) else 0) +
      (if (if true then (1 : Fin 2) else 0) = i then (1 : ℝ) else 0)) / 2 = 1 / 2 := by
    fin_cases i <;> norm_num
  have heq_fn : (fun ω ↦ if coinTrack k ω = i then (1 : ℝ) else 0) =
      fun ω ↦ if (if ω (2 * k) then (1 : Fin 2) else 0) = i then 1 else 0 := by
    ext ω; simp [coinTrack_apply]
  rw [preTrackFiltration_apply, heq_fn]
  filter_upwards [hce] with ω hω
  rw [hω, hsum]

private lemma condExp_coinNextState (k : ℕ) (s' : Bool) :
    coinMeasure[{ω | coinNextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) |
      postTrackFiltration k] =ᵐ[coinMeasure]
      fun _ ↦ (fairCoinPMF s').toReal := by
  have hind : {ω : ℕ → Bool | coinNextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ if ω (2 * k + 1) = s' then 1 else 0 := by
    ext ω; simp [Set.indicator_apply]
  have hce := condExp_coord_coordPrefix (2 * k + 1) (fun b ↦ if b = s' then (1 : ℝ) else 0)
  have hsum : ((if false = s' then (1 : ℝ) else 0) + (if true = s' then 1 else 0)) / 2 =
      1 / 2 := by
    cases s' <;> norm_num
  rw [postTrackFiltration_apply, hind]
  filter_upwards [hce] with ω hω
  rw [hω, hsum, fairCoinPMF_toReal]

/-- **Non-vacuity witness for `genQLearning_ae_tendsto_of_visitTimes`**: on the explicit
two-filtration i.i.d. coin-flip probability space (`n = 2, l = 1, H = 1, S = Bool, A = Bool`),
all hypotheses of `genQLearning_ae_tendsto_of_visitTimes` hold simultaneously (with nontrivial
distinct optimal values `1 / 2 ≠ -1`, `p = 1 / 2 > 0`) and imply almost-sure convergence for
every valid aggregator family `f`. -/
theorem exists_witness_genQLearning_visitTimes :
    ∃ (M : NVMDP Bool Bool) (μ : Measure (ℕ → Bool))
      (ℱ_pre ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (tsa : ℕ → (ℕ → Bool) → (Fin 1 × Bool) × Bool)
      (track : ℕ → (ℕ → Bool) → Fin 2)
      (nextState : ℕ → (ℕ → Bool) → Bool)
      (α : ℕ → (ℕ → Bool) → ℝ)
      (visitTime : (Fin 1 × Bool) → Bool → ℕ → (ℕ → Bool) → ℕ)
      (p : ℝ),
      IsProbabilityMeasure μ ∧
      HasNonnegDiscount M ∧
      HasBoundedRewards M ∧
      dpValueIterQ M 1 0 false true ≠ dpValueIterQ M 1 0 false false ∧
      (∀ k, ℱ_pre k ≤ ℱ k) ∧
      (∀ k, ℱ k ≤ ℱ_pre (k + 1)) ∧
      0 < p ∧
      (∀ k x, MeasurableSet[ℱ_pre k] {ω | tsa k ω = x}) ∧
      (∀ k i, MeasurableSet[ℱ k] {ω | track k ω = i}) ∧
      (∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'}) ∧
      (∀ k, StronglyMeasurable[ℱ_pre k] (α k)) ∧
      (∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1) ∧
      (∀ ts a m k, MeasurableSet[ℱ_pre k] {ω | visitTime ts a m ω = k}) ∧
      (∀ ts a m ω, visitTime ts a m ω < visitTime ts a (m + 1) ω) ∧
      (∀ ts a m ω, tsa (visitTime ts a m ω) ω = (ts, a)) ∧
      (∀ ts a k ω, tsa k ω = (ts, a) → ∃ m, visitTime ts a m ω = k) ∧
      (∀ ts a, ∀ᵐ ω ∂μ, ¬ Summable (fun m ↦ α (visitTime ts a m ω) ω)) ∧
      (∀ ts a, ∀ᵐ ω ∂μ, Summable (fun m ↦ α (visitTime ts a m ω) ω ^ 2)) ∧
      (∀ k i,
        (fun _ ↦ p) ≤ᵐ[μ] μ[fun ω ↦ if track k ω = i then (1 : ℝ) else 0 | ℱ_pre k]) ∧
      (∀ k s', μ[{ω | nextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
        fun ω ↦ (M.transition (tsa k ω).1.1 (tsa k ω).1.2 (tsa k ω).2 s').toReal) ∧
      (∀ (f : Fin 2 → QTensor Bool 2 1 → ℝ),
        (∀ i, IsMaxQPreserving (f i)) → (∀ i, IsNonexpansiveQAgg (f i)) →
        ∀ᵐ ω ∂μ, ∀ (i : Fin 2) (j : Fin 1) (t : Fin 1) (s : Bool) (a : Bool),
          Tendsto (fun k ↦ genQTrajectory M f (fun m ↦ ((tsa m ω).1, (tsa m ω).2, track m ω))
            (fun m ↦ nextState m ω) (fun m ↦ α m ω) k (t, s) a i j)
            atTop (𝓝 (dpValueIterQ M 1 t s a))) := by
  let _ : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  have hα_meas : ∀ k, StronglyMeasurable[preTrackFiltration k] (cyclicStepSize k) := fun k ↦
    @stronglyMeasurable_const _ _ (preTrackFiltration k) _ _
  have hα_div : ∀ ts a, ∀ᵐ ω ∂coinMeasure,
      ¬ Summable (fun m ↦ cyclicStepSize (cyclicVisitTime ts a m ω) ω) := fun ts a ↦
    ae_of_all _ fun ω ↦ (isRobbinsMonroStepSize_cyclicStepSize_visit ts a ω).not_summable
  have hα_sq : ∀ ts a, ∀ᵐ ω ∂coinMeasure,
      Summable (fun m ↦ cyclicStepSize (cyclicVisitTime ts a m ω) ω ^ 2) := fun ts a ↦
    ae_of_all _ fun ω ↦ (isRobbinsMonroStepSize_cyclicStepSize_visit ts a ω).summable_sq
  have hnext_cond : ∀ k s',
      coinMeasure[{ω | coinNextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) |
        postTrackFiltration k] =ᵐ[coinMeasure]
      fun ω ↦ (twoStateNVMDP.transition (cyclicTSA k ω).1.1 (cyclicTSA k ω).1.2
        (cyclicTSA k ω).2 s').toReal := by
    intro k s'
    filter_upwards [condExp_coinNextState k s'] with ω hω
    simpa [twoStateNVMDP_transition] using hω
  refine ⟨twoStateNVMDP, coinMeasure, preTrackFiltration, postTrackFiltration, cyclicTSA,
    coinTrack, coinNextState, cyclicStepSize, cyclicVisitTime, 1 / 2,
    isProbabilityMeasure_coinMeasure, hasNonnegDiscount_twoStateNVMDP,
    hasBoundedRewards_twoStateNVMDP, dpValueIterQ_twoStateNVMDP_ne,
    preTrackFiltration_le_postTrackFiltration, postTrackFiltration_le_preTrackFiltration_succ,
    by norm_num, measurableSet_cyclicTSA, measurableSet_coinTrack, measurableSet_coinNextState,
    hα_meas, cyclicStepSize_mem_unit, measurableSet_cyclicVisitTime,
    cyclicVisitTime_strictMono, cyclicTSA_cyclicVisitTime, cyclicVisitTime_only,
    hα_div, hα_sq, condExp_coinTrack, hnext_cond, fun f hf_max hf_lip ↦ ?_⟩
  exact genQLearning_ae_tendsto_of_visitTimes (n := 2) (l := 1) (H := 1)
    hasNonnegDiscount_twoStateNVMDP hasBoundedRewards_twoStateNVMDP hf_max hf_lip
    preTrackFiltration_le_postTrackFiltration postTrackFiltration_le_preTrackFiltration_succ
    (by norm_num : (0 : ℝ) < 1 / 2) measurableSet_cyclicTSA measurableSet_coinTrack
    measurableSet_coinNextState hα_meas cyclicStepSize_mem_unit measurableSet_cyclicVisitTime
    cyclicVisitTime_strictMono cyclicTSA_cyclicVisitTime cyclicVisitTime_only
    hα_div hα_sq condExp_coinTrack hnext_cond

/-- **Non-vacuity witness for `maxminQ_ae_tendsto` and `genQLearning_ae_tendsto`**: on the same
explicit i.i.d. coin-flip probability space (`n = 2, l = 1, H = 1, S = Bool, A = Bool`),
all hypotheses of `maxminQ_ae_tendsto` (and `genQLearning_ae_tendsto`) hold simultaneously and
yield almost-sure convergence to the distinct optimal values `1 / 2 ≠ -1`. -/
theorem exists_witness_maxminQ :
    ∃ (M : NVMDP Bool Bool) (μ : Measure (ℕ → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (upd : ℕ → (ℕ → Bool) → (Fin 1 × Bool) × Bool × Fin 2)
      (nextState : ℕ → (ℕ → Bool) → Bool)
      (α : ℕ → (ℕ → Bool) → ℝ),
      IsProbabilityMeasure μ ∧
      HasNonnegDiscount M ∧
      HasBoundedRewards M ∧
      dpValueIterQ M 1 0 false true ≠ dpValueIterQ M 1 0 false false ∧
      (∀ k idx, MeasurableSet[ℱ k] {ω | upd k ω = idx}) ∧
      (∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'}) ∧
      (∀ k, StronglyMeasurable[ℱ k] (α k)) ∧
      (∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1) ∧
      (∀ idx, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ if upd k ω = idx then α k ω else 0)) ∧
      (∀ idx, ∀ᵐ ω ∂μ, Summable (fun k ↦ (if upd k ω = idx then α k ω else 0) ^ 2)) ∧
      (∀ idx, ∀ᵐ ω ∂μ, ∀ K : ℕ, ∃ k ≥ K, upd k ω = idx) ∧
      (∀ k s', μ[{ω | nextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
        fun ω ↦ (M.transition (upd k ω).1.1 (upd k ω).1.2 (upd k ω).2.1 s').toReal) ∧
      (∀ᵐ ω ∂μ, ∀ (i : Fin 2) (j : Fin 1) (t : Fin 1) (s : Bool) (a : Bool),
        Tendsto (fun k ↦ genQTrajectory M (fun _ ↦ maxminQAgg) (fun m ↦ upd m ω)
          (fun m ↦ nextState m ω) (fun m ↦ α m ω) k (t, s) a i j)
          atTop (𝓝 (dpValueIterQ M 1 t s a))) ∧
      (∀ (f : Fin 2 → QTensor Bool 2 1 → ℝ),
        (∀ i, IsMaxQPreserving (f i)) → (∀ i, IsNonexpansiveQAgg (f i)) →
        ∀ᵐ ω ∂μ, ∀ (i : Fin 2) (j : Fin 1) (t : Fin 1) (s : Bool) (a : Bool),
          Tendsto (fun k ↦ genQTrajectory M f (fun m ↦ upd m ω)
            (fun m ↦ nextState m ω) (fun m ↦ α m ω) k (t, s) a i j)
            atTop (𝓝 (dpValueIterQ M 1 t s a))) := by
  let _ : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  let upd : ℕ → (ℕ → Bool) → (Fin 1 × Bool) × Bool × Fin 2 :=
    fun k ω ↦ ((cyclicTSA k ω).1, (cyclicTSA k ω).2, coinTrack k ω)
  have hupd_meas : ∀ k idx, MeasurableSet[postTrackFiltration k] {ω | upd k ω = idx} := by
    intro k ⟨ts, a, i⟩
    have heq : {ω | upd k ω = (ts, a, i)} =
        {ω | cyclicTSA k ω = (ts, a)} ∩ {ω | coinTrack k ω = i} := by
      ext ω; simp [upd, Prod.ext_iff, and_assoc]
    rw [heq]
    exact (preTrackFiltration_le_postTrackFiltration k _ (measurableSet_cyclicTSA k (ts, a))).inter
      (measurableSet_coinTrack k i)
  have hα_meas : ∀ k, StronglyMeasurable[postTrackFiltration k] (cyclicStepSize k) := fun k ↦
    @stronglyMeasurable_const _ _ (postTrackFiltration k) _ _
  have hα_pre_meas : ∀ k, StronglyMeasurable[preTrackFiltration k] (cyclicStepSize k) := fun k ↦
    @stronglyMeasurable_const _ _ (preTrackFiltration k) _ _
  have hα_div : ∀ idx, ∀ᵐ ω ∂coinMeasure,
      ¬ Summable (fun k ↦ if upd k ω = idx then cyclicStepSize k ω else 0) := by
    intro ⟨ts, a, i⟩
    have htrk := ae_not_summable_track_stepSize (ℱ := preTrackFiltration) (upd := upd)
      (visitTime := cyclicVisitTime ts a) (idx := (ts, a, i)) (i := i)
      (by norm_num : (0 : ℝ) < 1 / 2) (measurableSet_cyclicVisitTime ts a)
      (cyclicVisitTime_strictMono ts a)
      (fun m ω htr ↦ by dsimp only [upd]; rw [cyclicTSA_cyclicVisitTime ts a m ω, htr])
      hα_pre_meas cyclicStepSize_mem_unit
      (fun k i' ↦ postTrackFiltration_le_preTrackFiltration_succ k _ (measurableSet_coinTrack k i'))
      (fun k ↦ condExp_coinTrack k i)
    filter_upwards [htrk] with ω hω
    exact hω (isRobbinsMonroStepSize_cyclicStepSize_visit ts a ω).not_summable
  have hα_sq : ∀ idx, ∀ᵐ ω ∂coinMeasure,
      Summable (fun k ↦ (if upd k ω = idx then cyclicStepSize k ω else 0) ^ 2) := by
    intro ⟨ts, a, i⟩
    refine ae_of_all _ fun ω ↦ ?_
    have hinj : Function.Injective (fun m ↦ cyclicVisitTime ts a m ω) :=
      (strictMono_nat_of_lt_succ fun m ↦ cyclicVisitTime_strictMono ts a m ω).injective
    have hdom : Summable (fun m ↦ (if upd (cyclicVisitTime ts a m ω) ω = (ts, a, i) then
        cyclicStepSize (cyclicVisitTime ts a m ω) ω else 0) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
        (isRobbinsMonroStepSize_cyclicStepSize_visit ts a ω).summable_sq
      split_ifs <;> simp [sq_nonneg]
    rw [← hinj.summable_iff]
    · exact hdom
    · intro k hk
      have hne_tsa : cyclicTSA k ω ≠ (ts, a) := fun h ↦
        let ⟨m, hm⟩ := cyclicVisitTime_only ts a k ω h; hk ⟨m, hm⟩
      have hne_upd : upd k ω ≠ (ts, a, i) := fun h ↦
        hne_tsa (congrArg (fun x : (Fin 1 × Bool) × Bool × Fin 2 ↦ (x.1, x.2.1)) h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_upd, zero_pow two_ne_zero]
  have hupd_io : ∀ idx, ∀ᵐ ω ∂coinMeasure, ∀ K : ℕ, ∃ k ≥ K, upd k ω = idx := fun idx ↦ by
    filter_upwards [hα_div idx] with ω hdiv
    exact frequently_upd_of_not_summable' hdiv
  have hnext_cond : ∀ k s',
      coinMeasure[{ω | coinNextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) |
        postTrackFiltration k] =ᵐ[coinMeasure]
      fun ω ↦ (twoStateNVMDP.transition (upd k ω).1.1 (upd k ω).1.2 (upd k ω).2.1 s').toReal := by
    intro k s'
    filter_upwards [condExp_coinNextState k s'] with ω hω
    simpa [twoStateNVMDP_transition] using hω
  refine ⟨twoStateNVMDP, coinMeasure, postTrackFiltration, upd, coinNextState, cyclicStepSize,
    isProbabilityMeasure_coinMeasure, hasNonnegDiscount_twoStateNVMDP,
    hasBoundedRewards_twoStateNVMDP, dpValueIterQ_twoStateNVMDP_ne, hupd_meas,
    measurableSet_coinNextState, hα_meas, cyclicStepSize_mem_unit, hα_div, hα_sq, hupd_io,
    hnext_cond, ?_, ?_⟩
  · exact maxminQ_ae_tendsto (n := 2) (l := 1) (H := 1)
      hasNonnegDiscount_twoStateNVMDP hasBoundedRewards_twoStateNVMDP
      hupd_meas measurableSet_coinNextState hα_meas cyclicStepSize_mem_unit hα_div hα_sq hupd_io
      hnext_cond
  · exact fun f hf_max hf_lip ↦ genQLearning_ae_tendsto (n := 2) (l := 1) (H := 1)
      hasNonnegDiscount_twoStateNVMDP hasBoundedRewards_twoStateNVMDP hf_max hf_lip
      hupd_meas measurableSet_coinNextState hα_meas cyclicStepSize_mem_unit hα_div hα_sq hupd_io
      hnext_cond

end ProbabilityWitness

/-! ### Nontrivial multi-step discounted witness (`n = 2, l = 2, H = 2`) -/

section NontrivialWitness

/-- Two-state, two-action, horizon-2 NVMDP with fair coin transitions, state-dependent rewards
`1` (`a = true, s' = true`), `0` (`a = true, s' = false`), and `-1` (`a = false`), and
nonzero time-varying discount `1 / 2` at `t = 0` and `1 / 4` for `t ≥ 1`. -/
noncomputable def nontrivialTwoStateNVMDP : NVMDP Bool Bool where
  transition _ _ _ := fairCoinPMF
  reward _ _ a s' := if a then (if s' then 1 else 0) else -1
  discount t _ _ _ := if t = 0 then 1 / 2 else 1 / 4

/-- Definitional unfolding of `nontrivialTwoStateNVMDP`. -/
theorem nontrivialTwoStateNVMDP_def :
    nontrivialTwoStateNVMDP =
      { transition := fun _ _ _ ↦ fairCoinPMF
        reward := fun _ _ a s' ↦ if a then (if s' then 1 else 0) else -1
        discount := fun t _ _ _ ↦ if t = 0 then 1 / 2 else 1 / 4 } := by rfl

/-- Transition distribution of `nontrivialTwoStateNVMDP` is `fairCoinPMF`. -/
@[simp, grind =]
theorem nontrivialTwoStateNVMDP_transition (t : ℕ) (s a : Bool) :
    nontrivialTwoStateNVMDP.transition t s a = fairCoinPMF := by rfl

/-- Immediate reward of `nontrivialTwoStateNVMDP`. -/
@[simp, grind =]
theorem nontrivialTwoStateNVMDP_reward (t : ℕ) (s a s' : Bool) :
    nontrivialTwoStateNVMDP.reward t s a s' = if a then (if s' then 1 else 0) else -1 := by rfl

/-- Time-varying discount schedule of `nontrivialTwoStateNVMDP`. -/
@[simp, grind =]
theorem nontrivialTwoStateNVMDP_discount (t : ℕ) (s a s' : Bool) :
    nontrivialTwoStateNVMDP.discount t s a s' = if t = 0 then 1 / 2 else 1 / 4 := by rfl

/-- `nontrivialTwoStateNVMDP` has nonnegative discounts. -/
theorem hasNonnegDiscount_nontrivialTwoStateNVMDP :
    HasNonnegDiscount nontrivialTwoStateNVMDP := by
  intro t s a s'
  simp only [nontrivialTwoStateNVMDP_discount]
  split_ifs <;> norm_num

/-- `nontrivialTwoStateNVMDP` has bounded rewards (with bound `1`). -/
theorem hasBoundedRewards_nontrivialTwoStateNVMDP :
    HasBoundedRewards nontrivialTwoStateNVMDP := by
  refine ⟨1, zero_lt_one, fun t s a s' ↦ ?_⟩
  cases a <;> cases s' <;> simp

/-- `nontrivialTwoStateNVMDP` has strictly positive maximal horizon discount over `H = 2`. -/
theorem maxDiscountHorizon_nontrivialTwoStateNVMDP_pos :
    0 < maxDiscountHorizon nontrivialTwoStateNVMDP 2 := by
  have hle := discount_le_maxDiscountHorizon nontrivialTwoStateNVMDP (by omega : 0 < 2)
    false true false
  simp only [nontrivialTwoStateNVMDP_discount, ↓reduceIte] at hle
  linarith

/-- Exact optimal DP Q-value `dpValueIterQ nontrivialTwoStateNVMDP 2 1 s true = 1 / 2`. -/
@[simp]
theorem dpValueIterQ_nontrivialTwoStateNVMDP_one_true (s : Bool) :
    dpValueIterQ nontrivialTwoStateNVMDP 2 1 s true = 1 / 2 := by
  rw [dpValueIterQ_of_lt nontrivialTwoStateNVMDP (by omega)]
  simp only [Nat.reduceAdd, dpValueIterV_of_ge nontrivialTwoStateNVMDP le_rfl, mul_zero,
    Finset.sum_const_zero, add_zero, avgReward_eq_sum, nontrivialTwoStateNVMDP_transition,
    fairCoinPMF_toReal, nontrivialTwoStateNVMDP_reward]
  norm_num [Fintype.sum_bool]

/-- Exact optimal DP Q-value `dpValueIterQ nontrivialTwoStateNVMDP 2 1 s false = -1`. -/
@[simp]
theorem dpValueIterQ_nontrivialTwoStateNVMDP_one_false (s : Bool) :
    dpValueIterQ nontrivialTwoStateNVMDP 2 1 s false = -1 := by
  rw [dpValueIterQ_of_lt nontrivialTwoStateNVMDP (by omega)]
  simp only [Nat.reduceAdd, dpValueIterV_of_ge nontrivialTwoStateNVMDP le_rfl, mul_zero,
    Finset.sum_const_zero, add_zero, avgReward_eq_sum, nontrivialTwoStateNVMDP_transition,
    fairCoinPMF_toReal, nontrivialTwoStateNVMDP_reward]
  norm_num [Fintype.sum_bool]

/-- Exact optimal DP state value `dpValueIterV nontrivialTwoStateNVMDP 2 1 s = 1 / 2`. -/
@[simp]
theorem dpValueIterV_nontrivialTwoStateNVMDP_one (s : Bool) :
    dpValueIterV nontrivialTwoStateNVMDP 2 1 s = 1 / 2 := by
  rw [dpValueIterV_of_lt nontrivialTwoStateNVMDP (by omega)]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    cases a
    · simp; norm_num
    · simp
  · calc
      (1 / 2 : ℝ) = dpValueIterQ nontrivialTwoStateNVMDP 2 1 s true :=
        (dpValueIterQ_nontrivialTwoStateNVMDP_one_true s).symm
      _ ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun a ↦ dpValueIterQ nontrivialTwoStateNVMDP 2 1 s a) :=
        Finset.le_sup' (fun a ↦ dpValueIterQ nontrivialTwoStateNVMDP 2 1 s a)
          (Finset.mem_univ true)

/-- Exact optimal DP Q-value `dpValueIterQ nontrivialTwoStateNVMDP 2 0 s true = 3 / 4`,
exhibiting nontrivial discounted bootstrapping from `t = 1` to `t = 0`. -/
@[simp]
theorem dpValueIterQ_nontrivialTwoStateNVMDP_zero_true (s : Bool) :
    dpValueIterQ nontrivialTwoStateNVMDP 2 0 s true = 3 / 4 := by
  rw [dpValueIterQ_of_lt nontrivialTwoStateNVMDP (by omega)]
  simp only [zero_add, dpValueIterV_nontrivialTwoStateNVMDP_one, avgReward_eq_sum,
    nontrivialTwoStateNVMDP_transition, fairCoinPMF_toReal, nontrivialTwoStateNVMDP_reward,
    nontrivialTwoStateNVMDP_discount, ↓reduceIte]
  norm_num [Fintype.sum_bool]

/-- `nontrivialTwoStateNVMDP` has distinct optimal Q-values at `t = 0` vs `t = 1`. -/
theorem dpValueIterQ_nontrivialTwoStateNVMDP_ne :
    dpValueIterQ nontrivialTwoStateNVMDP 2 0 false true ≠
      dpValueIterQ nontrivialTwoStateNVMDP 2 1 false true := by
  rw [dpValueIterQ_nontrivialTwoStateNVMDP_zero_true,
    dpValueIterQ_nontrivialTwoStateNVMDP_one_true]
  norm_num

/-- Canonical slot index in `{0, ..., 7}` for each tuple `((t, s), a) : (Fin 2 × Bool) × Bool`. -/
def cyclicSlot8 (x : (Fin 2 × Bool) × Bool) : ℕ :=
  4 * (x.1.1 : ℕ) + (if x.1.2 then 2 else 0) + (if x.2 then 1 else 0)

/-- Definitional unfolding of `cyclicSlot8`. -/
theorem cyclicSlot8_def (x : (Fin 2 × Bool) × Bool) :
    cyclicSlot8 x = 4 * (x.1.1 : ℕ) + (if x.1.2 then 2 else 0) + (if x.2 then 1 else 0) := by rfl

/-- `cyclicSlot8 x` is strictly less than `8`. -/
theorem cyclicSlot8_lt_eight (x : (Fin 2 × Bool) × Bool) : cyclicSlot8 x < 8 := by
  rcases x with ⟨⟨t, s⟩, a⟩
  fin_cases t <;> cases s <;> cases a <;> simp [cyclicSlot8_def]

/-- Inverse cyclic mapping from step index `k` to `(Fin 2 × Bool) × Bool`. -/
def cyclicPair8 (k : ℕ) : (Fin 2 × Bool) × Bool :=
  ((⟨(k % 8) / 4, Nat.div_lt_of_lt_mul (Nat.mod_lt k (by norm_num))⟩,
    decide (2 ≤ k % 4)),
   decide (k % 2 = 1))

/-- Definitional unfolding of `cyclicPair8`. -/
theorem cyclicPair8_def (k : ℕ) :
    cyclicPair8 k =
      ((⟨(k % 8) / 4, Nat.div_lt_of_lt_mul (Nat.mod_lt k (by norm_num))⟩,
        decide (2 ≤ k % 4)),
       decide (k % 2 = 1)) := by rfl

/-- Round-trip property `cyclicSlot8 (cyclicPair8 k) = k % 8`. -/
@[simp]
theorem cyclicSlot8_cyclicPair8 (k : ℕ) : cyclicSlot8 (cyclicPair8 k) = k % 8 := by
  simp only [cyclicSlot8_def, cyclicPair8_def]
  by_cases h1 : 2 ≤ k % 4 <;> by_cases h2 : k % 2 = 1 <;> simp [h1, h2] <;> omega

/-- Round-trip property `cyclicPair8 (8 * m + cyclicSlot8 x) = x`. -/
@[simp]
theorem cyclicPair8_eight_mul_add_slot (x : (Fin 2 × Bool) × Bool) (m : ℕ) :
    cyclicPair8 (8 * m + cyclicSlot8 x) = x := by
  rcases x with ⟨⟨t, s⟩, a⟩
  fin_cases t <;> cases s <;> cases a <;> simp [cyclicPair8_def, cyclicSlot8_def] <;> omega

/-- Deterministic period-8 cyclic exploration schedule `tsa` over `(Fin 2 × Bool) × Bool`. -/
def cyclicTSA8 (k : ℕ) (_ : ℕ → Bool) : (Fin 2 × Bool) × Bool :=
  cyclicPair8 k

/-- Pointwise evaluation of `cyclicTSA8`. -/
@[simp, grind =]
theorem cyclicTSA8_apply (k : ℕ) (ω : ℕ → Bool) : cyclicTSA8 k ω = cyclicPair8 k := by rfl

/-- Period-8 visit-time schedule `visitTime ts a m` for the `m`-th visit to `(ts, a)`. -/
def cyclicVisitTime8 (ts : Fin 2 × Bool) (a : Bool) (m : ℕ) (_ : ℕ → Bool) : ℕ :=
  8 * m + cyclicSlot8 (ts, a)

/-- Pointwise evaluation of `cyclicVisitTime8`. -/
@[simp, grind =]
theorem cyclicVisitTime8_apply (ts : Fin 2 × Bool) (a : Bool) (m : ℕ) (ω : ℕ → Bool) :
    cyclicVisitTime8 ts a m ω = 8 * m + cyclicSlot8 (ts, a) := by rfl

/-- Visit times under `cyclicVisitTime8` are strictly increasing in `m`. -/
theorem cyclicVisitTime8_strictMono (ts : Fin 2 × Bool) (a : Bool) (m : ℕ) (ω : ℕ → Bool) :
    cyclicVisitTime8 ts a m ω < cyclicVisitTime8 ts a (m + 1) ω := by
  simp

/-- Every visit time `cyclicVisitTime8 ts a m ω` hits `(ts, a)` in `cyclicTSA8`. -/
theorem cyclicTSA8_cyclicVisitTime8 (ts : Fin 2 × Bool) (a : Bool) (m : ℕ) (ω : ℕ → Bool) :
    cyclicTSA8 (cyclicVisitTime8 ts a m ω) ω = (ts, a) := by
  simp

/-- Only visit times in the range of `cyclicVisitTime8 ts a · ω` visit `(ts, a)`. -/
theorem cyclicVisitTime8_only (ts : Fin 2 × Bool) (a : Bool) (k : ℕ) (ω : ℕ → Bool)
    (h : cyclicTSA8 k ω = (ts, a)) : ∃ m, cyclicVisitTime8 ts a m ω = k := by
  refine ⟨k / 8, ?_⟩
  have hslot : cyclicSlot8 (ts, a) = k % 8 := by
    have := congrArg cyclicSlot8 h
    simpa using this.symm
  simp [hslot, Nat.div_add_mod]

/-- Epoch-indexed harmonic step size $\alpha_k = 1 / (\lfloor k / 8 \rfloor + 1)$. -/
noncomputable def cyclicStepSize8 (k : ℕ) (_ : ℕ → Bool) : ℝ :=
  1 / (((k / 8 : ℕ) : ℝ) + 1)

/-- Pointwise evaluation of `cyclicStepSize8`. -/
@[simp, grind =]
theorem cyclicStepSize8_apply (k : ℕ) (ω : ℕ → Bool) :
    cyclicStepSize8 k ω = 1 / (((k / 8 : ℕ) : ℝ) + 1) := by rfl

/-- Step sizes `cyclicStepSize8` lie in `[0, 1]`. -/
theorem cyclicStepSize8_mem_unit (k : ℕ) (ω : ℕ → Bool) :
    0 ≤ cyclicStepSize8 k ω ∧ cyclicStepSize8 k ω ≤ 1 := by
  rw [cyclicStepSize8_apply]
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  linarith [Nat.cast_nonneg (α := ℝ) (k / 8)]

/-- At the `m`-th visit time, `cyclicStepSize8` equals the harmonic sequence `1 / (m + 1)`. -/
theorem cyclicStepSize8_cyclicVisitTime8 (ts : Fin 2 × Bool) (a : Bool) (m : ℕ) (ω : ℕ → Bool) :
    cyclicStepSize8 (cyclicVisitTime8 ts a m ω) ω = 1 / ((m : ℝ) + 1) := by
  have hslot : cyclicSlot8 (ts, a) < 8 := cyclicSlot8_lt_eight (ts, a)
  have hdiv : (8 * m + cyclicSlot8 (ts, a)) / 8 = m := by omega
  simp [hdiv]

/-- Visit-indexed step sizes under `cyclicStepSize8` form a Robbins–Monro sequence (`not Summable`
and `Summable` of squares). -/
theorem isRobbinsMonroStepSize_cyclicStepSize8_visit (ts : Fin 2 × Bool) (a : Bool)
    (ω : ℕ → Bool) :
    IsRobbinsMonroStepSize (fun m ↦ cyclicStepSize8 (cyclicVisitTime8 ts a m ω) ω) := by
  have hfun : (fun m ↦ cyclicStepSize8 (cyclicVisitTime8 ts a m ω) ω) =
      fun m : ℕ ↦ 1 / ((m : ℝ) + 1) :=
    funext fun m ↦ cyclicStepSize8_cyclicVisitTime8 ts a m ω
  rw [hfun]
  exact ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ

private lemma measurableSet_cyclicTSA8 (k : ℕ) (x : (Fin 2 × Bool) × Bool) :
    MeasurableSet[preTrackFiltration k] {ω | cyclicTSA8 k ω = x} := by
  by_cases h : cyclicPair8 k = x
  · have : {ω : ℕ → Bool | cyclicTSA8 k ω = x} = Set.univ := by ext ω; simp [h]
    rw [this]; exact @MeasurableSet.univ _ (preTrackFiltration k)
  · have : {ω : ℕ → Bool | cyclicTSA8 k ω = x} = ∅ := by ext ω; simp [h]
    rw [this]; exact @MeasurableSet.empty _ (preTrackFiltration k)

private lemma measurableSet_cyclicVisitTime8 (ts : Fin 2 × Bool) (a : Bool) (m k : ℕ) :
    MeasurableSet[preTrackFiltration k] {ω | cyclicVisitTime8 ts a m ω = k} := by
  by_cases h : 8 * m + cyclicSlot8 (ts, a) = k
  · have : {ω : ℕ → Bool | cyclicVisitTime8 ts a m ω = k} = Set.univ := by ext ω; simp [h]
    rw [this]; exact @MeasurableSet.univ _ (preTrackFiltration k)
  · have : {ω : ℕ → Bool | cyclicVisitTime8 ts a m ω = k} = ∅ := by ext ω; simp [h]
    rw [this]; exact @MeasurableSet.empty _ (preTrackFiltration k)

/-- **Genuinely non-degenerate multi-step discounted non-vacuity witness (`n = 2, l = 2, H = 2`)**:
on `S = Bool`, `A = Bool`, `H = 2`, `n = 2`, `l = 2` (zero `Fin 1` / `Subsingleton` indices) with
nonzero time-varying discount (`1 / 2` at `t = 0`, `1 / 4` at `t = 1`), deterministic period-8
visit schedule over `(Fin 2 × Bool) × Bool`, and the two-filtration i.i.d. coin-flip space
`coinMeasure`:
1. All hypotheses of `genQLearning_ae_tendsto_of_visitTimes` and `maxminQ_ae_tendsto_of_visitTimes`
   hold simultaneously;
2. `0 < maxDiscountHorizon M 2`;
3. `dpValueIterQ M 2 0 false true ≠ dpValueIterQ M 2 1 false true` (`3 / 4 ≠ 1 / 2`, active
   multi-step discounted bootstrapping from `t = 1` to `t = 0`);
4. Almost-sure convergence holds for Maxmin Q-learning (`maxminQ_ae_tendsto_of_visitTimes`) and
   every valid generalized Q-learning aggregator family
   (`genQLearning_ae_tendsto_of_visitTimes`). -/
theorem exists_witness_maxminQ_nontrivial :
    ∃ (M : NVMDP Bool Bool) (μ : Measure (ℕ → Bool))
      (ℱ_pre ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (tsa : ℕ → (ℕ → Bool) → (Fin 2 × Bool) × Bool)
      (track : ℕ → (ℕ → Bool) → Fin 2)
      (nextState : ℕ → (ℕ → Bool) → Bool)
      (α : ℕ → (ℕ → Bool) → ℝ)
      (visitTime : (Fin 2 × Bool) → Bool → ℕ → (ℕ → Bool) → ℕ)
      (p : ℝ),
      IsProbabilityMeasure μ ∧
      HasNonnegDiscount M ∧
      HasBoundedRewards M ∧
      0 < maxDiscountHorizon M 2 ∧
      dpValueIterQ M 2 0 false true ≠ dpValueIterQ M 2 1 false true ∧
      (∀ k, ℱ_pre k ≤ ℱ k) ∧
      (∀ k, ℱ k ≤ ℱ_pre (k + 1)) ∧
      0 < p ∧
      (∀ k x, MeasurableSet[ℱ_pre k] {ω | tsa k ω = x}) ∧
      (∀ k i, MeasurableSet[ℱ k] {ω | track k ω = i}) ∧
      (∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'}) ∧
      (∀ k, StronglyMeasurable[ℱ_pre k] (α k)) ∧
      (∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1) ∧
      (∀ ts a m k, MeasurableSet[ℱ_pre k] {ω | visitTime ts a m ω = k}) ∧
      (∀ ts a m ω, visitTime ts a m ω < visitTime ts a (m + 1) ω) ∧
      (∀ ts a m ω, tsa (visitTime ts a m ω) ω = (ts, a)) ∧
      (∀ ts a k ω, tsa k ω = (ts, a) → ∃ m, visitTime ts a m ω = k) ∧
      (∀ ts a, ∀ᵐ ω ∂μ, ¬ Summable (fun m ↦ α (visitTime ts a m ω) ω)) ∧
      (∀ ts a, ∀ᵐ ω ∂μ, Summable (fun m ↦ α (visitTime ts a m ω) ω ^ 2)) ∧
      (∀ k i,
        (fun _ ↦ p) ≤ᵐ[μ] μ[fun ω ↦ if track k ω = i then (1 : ℝ) else 0 | ℱ_pre k]) ∧
      (∀ k s', μ[{ω | nextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
        fun ω ↦ (M.transition (tsa k ω).1.1 (tsa k ω).1.2 (tsa k ω).2 s').toReal) ∧
      (∀ᵐ ω ∂μ, ∀ (t : Fin 2) (s : Bool) (a : Bool) (i : Fin 2) (j : Fin 2),
        Tendsto (fun k ↦ genQTrajectory M (fun _ ↦ maxminQAgg)
          (fun m ↦ ((tsa m ω).1, (tsa m ω).2, track m ω))
          (fun m ↦ nextState m ω) (fun m ↦ α m ω) k (t, s) a i j)
          atTop (𝓝 (dpValueIterQ M 2 t s a))) ∧
      (∀ (f : Fin 2 → QTensor Bool 2 2 → ℝ),
        (∀ i, IsMaxQPreserving (f i)) → (∀ i, IsNonexpansiveQAgg (f i)) →
        ∀ᵐ ω ∂μ, ∀ (i : Fin 2) (j : Fin 2) (t : Fin 2) (s : Bool) (a : Bool),
          Tendsto (fun k ↦ genQTrajectory M f
            (fun m ↦ ((tsa m ω).1, (tsa m ω).2, track m ω))
            (fun m ↦ nextState m ω) (fun m ↦ α m ω) k (t, s) a i j)
            atTop (𝓝 (dpValueIterQ M 2 t s a))) := by
  let _ : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  have hα_meas : ∀ k, StronglyMeasurable[preTrackFiltration k] (cyclicStepSize8 k) := fun k ↦
    @stronglyMeasurable_const _ _ (preTrackFiltration k) _ _
  have hα_div : ∀ ts a, ∀ᵐ ω ∂coinMeasure,
      ¬ Summable (fun m ↦ cyclicStepSize8 (cyclicVisitTime8 ts a m ω) ω) := fun ts a ↦
    ae_of_all _ fun ω ↦ (isRobbinsMonroStepSize_cyclicStepSize8_visit ts a ω).not_summable
  have hα_sq : ∀ ts a, ∀ᵐ ω ∂coinMeasure,
      Summable (fun m ↦ cyclicStepSize8 (cyclicVisitTime8 ts a m ω) ω ^ 2) := fun ts a ↦
    ae_of_all _ fun ω ↦ (isRobbinsMonroStepSize_cyclicStepSize8_visit ts a ω).summable_sq
  have hnext_cond : ∀ k s',
      coinMeasure[{ω | coinNextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) |
        postTrackFiltration k] =ᵐ[coinMeasure]
      fun ω ↦ (nontrivialTwoStateNVMDP.transition (cyclicTSA8 k ω).1.1 (cyclicTSA8 k ω).1.2
        (cyclicTSA8 k ω).2 s').toReal := by
    intro k s'
    filter_upwards [condExp_coinNextState k s'] with ω hω
    simpa [nontrivialTwoStateNVMDP_transition] using hω
  refine ⟨nontrivialTwoStateNVMDP, coinMeasure, preTrackFiltration, postTrackFiltration,
    cyclicTSA8, coinTrack, coinNextState, cyclicStepSize8, cyclicVisitTime8, 1 / 2,
    isProbabilityMeasure_coinMeasure, hasNonnegDiscount_nontrivialTwoStateNVMDP,
    hasBoundedRewards_nontrivialTwoStateNVMDP, maxDiscountHorizon_nontrivialTwoStateNVMDP_pos,
    dpValueIterQ_nontrivialTwoStateNVMDP_ne, preTrackFiltration_le_postTrackFiltration,
    postTrackFiltration_le_preTrackFiltration_succ, by norm_num, measurableSet_cyclicTSA8,
    measurableSet_coinTrack, measurableSet_coinNextState, hα_meas, cyclicStepSize8_mem_unit,
    measurableSet_cyclicVisitTime8, cyclicVisitTime8_strictMono, cyclicTSA8_cyclicVisitTime8,
    cyclicVisitTime8_only, hα_div, hα_sq, condExp_coinTrack, hnext_cond, ?_, ?_⟩
  · have hconv := maxminQ_ae_tendsto_of_visitTimes (n := 2) (l := 2) (H := 2)
      hasNonnegDiscount_nontrivialTwoStateNVMDP hasBoundedRewards_nontrivialTwoStateNVMDP
      preTrackFiltration_le_postTrackFiltration postTrackFiltration_le_preTrackFiltration_succ
      (by norm_num : (0 : ℝ) < 1 / 2) measurableSet_cyclicTSA8 measurableSet_coinTrack
      measurableSet_coinNextState hα_meas cyclicStepSize8_mem_unit measurableSet_cyclicVisitTime8
      cyclicVisitTime8_strictMono cyclicTSA8_cyclicVisitTime8 cyclicVisitTime8_only
      hα_div hα_sq condExp_coinTrack hnext_cond
    filter_upwards [hconv] with ω hω t s a i j
    exact hω i j t s a
  · exact fun f hf_max hf_lip ↦ genQLearning_ae_tendsto_of_visitTimes (n := 2) (l := 2) (H := 2)
      hasNonnegDiscount_nontrivialTwoStateNVMDP hasBoundedRewards_nontrivialTwoStateNVMDP
      hf_max hf_lip preTrackFiltration_le_postTrackFiltration
      postTrackFiltration_le_preTrackFiltration_succ (by norm_num : (0 : ℝ) < 1 / 2)
      measurableSet_cyclicTSA8 measurableSet_coinTrack measurableSet_coinNextState
      hα_meas cyclicStepSize8_mem_unit measurableSet_cyclicVisitTime8
      cyclicVisitTime8_strictMono cyclicTSA8_cyclicVisitTime8 cyclicVisitTime8_only
      hα_div hα_sq condExp_coinTrack hnext_cond

end NontrivialWitness

end Papers.arxiv_2511_17598
