module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Shreyas Sundaram, Mahsa
   Ghasemi, "Robust Information Selection for Hypothesis Testing with Misclassification
   Penalties", arXiv:2502.14738 (v2), https://arxiv.org/abs/2502.14738. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2502_14738.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.Finite
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Asymptotic Convergence of Bayesian Belief

This module formalizes the asymptotic almost-sure convergence of the Bayesian belief update rule
under independent and identically distributed finite-space observations from:

* Jayanth Bhargav, Shreyas Sundaram, and Mahsa Ghasemi, *"Robust Information Selection for
  Hypothesis Testing with Misclassification Penalties"*, `arXiv:2502.14738v2`.

## Source Correspondence

* Section 2, Theorem 1 (`\label{thm2}`, `main.tex:174–181`):
  under Assumption 1 and uniform prior `μ₀(θ) = 1 / |Θ|`, for true state `θ_p` and selected
  information set `I ⊆ D`:
  - Part (a) (`bayesianBelief_eq_of_mem_obsEquivSet`, `bayesianBelief_sub_tendsto_zero_ae`,
    `bayesianBelief_tendsto_inv_card_ae`): for every `θ_q ∈ F_{θ_p}(I)`, the posterior belief
    `μ_t^I(θ_q)` coincides identically with `μ_t^I(θ_p)` at every step `t` and converges
    `ℙ^{θ_p}`-almost surely to `1 / |F_{θ_p}(I)|`.
  - Part (b) (`bayesianBelief_tendsto_zero_ae`): for every `θ_q ∉ F_{θ_p}(I)`, the posterior
    belief `μ_t^I(θ_q)` converges `ℙ^{θ_p}`-almost surely to `0` via strict negativity of the
    expected single-step log-likelihood ratio (Gibbs' inequality) and Kolmogorov's Strong Law of
    Large Numbers on the infinite product trajectory space `M.obsMeasure θ_p`.
  - Combined almost-sure convergence (`thm_bayesian_belief_convergence`,
    `thm_bayesian_belief_convergence_subset`) and uniform asymptotic prediction over
    `F_{θ_p}(I)` (`main.tex:185`), accompanied by a concrete `Fin 3` / `Fin 2` non-vacuity
    benchmark (`benchmarkObsModel_bayesian_convergence`).

All declarations rely exclusively on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_14738

open scoped BigOperators Topology
open Function MeasureTheory ProbabilityTheory Filter

/-! ### 1. Exact Posterior Symmetry on Observationally Equivalent Hypotheses -/

section ObsEquivSymmetry

variable {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [∀ i, Fintype (O i)]
  [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]

/-- Whenever two hypotheses lie in the same observational equivalence set on `I` and share the
same prior weight, their posterior Bayesian beliefs coincide at every time step along every
observation trajectory. -/
theorem bayesianBelief_eq_of_mem_obsEquivSet_of_prior_eq (M : ObservationModel Θ ι O)
    {μ₀ : Θ → ℝ} {θ_p θ_q : Θ} {I : Finset ι} (hθ : θ_q ∈ M.obsEquivSet θ_p I)
    (hμ : μ₀ θ_q = μ₀ θ_p) (t : ℕ) (ω : ObsTraj O) :
    bayesianBelief M μ₀ I t ω θ_q = bayesianBelief M μ₀ I t ω θ_p := by
  have hlik := (M.mem_obsEquivSet_iff_subsetLikelihood θ_p θ_q I).mp hθ
  rw [bayesianBelief_apply, bayesianBelief_apply, hμ]
  congr 2
  exact Finset.prod_congr rfl fun j _ ↦ hlik (subsetObsRestrict I (ω j))

/-- Under the uniform prior, every hypothesis `θ_q` observationally equivalent to `θ_p` on `I`
has posterior belief identical to that of `θ_p` at every time step `t` and along every
observation trajectory `ω`. -/
theorem bayesianBelief_eq_of_mem_obsEquivSet (M : ObservationModel Θ ι O)
    {θ_p θ_q : Θ} {I : Finset ι} (hθ : θ_q ∈ M.obsEquivSet θ_p I) (t : ℕ) (ω : ObsTraj O) :
    bayesianBelief M (uniformPrior Θ) I t ω θ_q =
      bayesianBelief M (uniformPrior Θ) I t ω θ_p :=
  bayesianBelief_eq_of_mem_obsEquivSet_of_prior_eq M hθ
    (by rw [uniformPrior_apply, uniformPrior_apply]) t ω

/-- Deterministic convergence to zero of the posterior belief difference between any
observationally equivalent hypothesis `θ_q ∈ F_{θ_p}(I)` and `θ_p`. -/
theorem bayesianBelief_sub_tendsto_zero_of_mem_obsEquivSet (M : ObservationModel Θ ι O)
    {θ_p θ_q : Θ} {I : Finset ι} (hθ : θ_q ∈ M.obsEquivSet θ_p I) (ω : ObsTraj O) :
    Tendsto
      (fun t ↦
        bayesianBelief M (uniformPrior Θ) I t ω θ_q -
          bayesianBelief M (uniformPrior Θ) I t ω θ_p)
      atTop (𝓝 0) := by
  have hzero :
      (fun t ↦
        bayesianBelief M (uniformPrior Θ) I t ω θ_q -
          bayesianBelief M (uniformPrior Θ) I t ω θ_p) = fun _ ↦ (0 : ℝ) := by
    ext t
    rw [bayesianBelief_eq_of_mem_obsEquivSet M hθ t ω, sub_self]
  rw [hzero]
  exact tendsto_const_nhds

/-- Almost-sure convergence to zero of the posterior belief difference between any
observationally equivalent hypothesis `θ_q ∈ F_{θ_p}(I)` and `θ_p`. -/
theorem bayesianBelief_sub_tendsto_zero_ae [Fintype ι] (M : ObservationModel Θ ι O)
    {θ_p θ_q : Θ} {I : Finset ι} (hθ : θ_q ∈ M.obsEquivSet θ_p I) :
    ∀ᵐ ω ∂M.obsMeasure θ_p,
      Tendsto
        (fun t ↦
          bayesianBelief M (uniformPrior Θ) I t ω θ_q -
            bayesianBelief M (uniformPrior Θ) I t ω θ_p)
        atTop (𝓝 0) :=
  Filter.Eventually.of_forall (bayesianBelief_sub_tendsto_zero_of_mem_obsEquivSet M hθ)

end ObsEquivSymmetry

/-! ### 2. Single-Step Log-Likelihood Ratio and Strict Negativity via Gibbs' Inequality -/

section StepLogLikelihoodRatio

variable {Θ ι : Type*} {O : ι → Type*} [∀ i, Fintype (O i)]

/-- Single-step log-likelihood ratio `log (ℓ_I(o | θ_q) / ℓ_I(o | θ_p))` comparing candidate
hypothesis `θ_q` against true hypothesis `θ_p` on subset observation `o`. -/
noncomputable def stepLogLikelihoodRatio (M : ObservationModel Θ ι O) (I : Finset ι)
    (θ_p θ_q : Θ) (o : SubsetObs O I) : ℝ :=
  Real.log (M.subsetLikelihood I θ_q o / M.subsetLikelihood I θ_p o)

theorem stepLogLikelihoodRatio_def (M : ObservationModel Θ ι O) (I : Finset ι) (θ_p θ_q : Θ) :
    stepLogLikelihoodRatio M I θ_p θ_q =
      fun o ↦ Real.log (M.subsetLikelihood I θ_q o / M.subsetLikelihood I θ_p o) := by
  rfl

@[simp]
theorem stepLogLikelihoodRatio_apply (M : ObservationModel Θ ι O) (I : Finset ι)
    (θ_p θ_q : Θ) (o : SubsetObs O I) :
    stepLogLikelihoodRatio M I θ_p θ_q o =
      Real.log (M.subsetLikelihood I θ_q o / M.subsetLikelihood I θ_p o) := by
  rfl

theorem stepLogLikelihoodRatio_self (M : ObservationModel Θ ι O) (I : Finset ι)
    (θ : Θ) (o : SubsetObs O I) :
    stepLogLikelihoodRatio M I θ θ o = 0 := by
  rw [stepLogLikelihoodRatio_apply, div_self (M.subsetLikelihood_ne_zero I θ o), Real.log_one]

/-- Exponentiating the single-step log-likelihood ratio recovers the exact likelihood ratio. -/
theorem exp_stepLogLikelihoodRatio (M : ObservationModel Θ ι O) (I : Finset ι)
    (θ_p θ_q : Θ) (o : SubsetObs O I) :
    Real.exp (stepLogLikelihoodRatio M I θ_p θ_q o) =
      M.subsetLikelihood I θ_q o / M.subsetLikelihood I θ_p o := by
  rw [stepLogLikelihoodRatio_apply]
  exact Real.exp_log (div_pos (M.subsetLikelihood_pos I θ_q o) (M.subsetLikelihood_pos I θ_p o))

theorem stepLogLikelihoodRatio_eq_zero_of_mem_obsEquivSet [Fintype Θ]
    [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {θ_p θ_q : Θ} {I : Finset ι}
    (hθ : θ_q ∈ M.obsEquivSet θ_p I) (o : SubsetObs O I) :
    stepLogLikelihoodRatio M I θ_p θ_q o = 0 := by
  have hlik := (M.mem_obsEquivSet_iff_subsetLikelihood θ_p θ_q I).mp hθ o
  rw [stepLogLikelihoodRatio_apply, hlik, div_self (M.subsetLikelihood_ne_zero I θ_p o),
    Real.log_one]

private theorem mul_stepLogLikelihoodRatio_le_sub (M : ObservationModel Θ ι O) (I : Finset ι)
    (θ_p θ_q : Θ) (o : SubsetObs O I) :
    M.subsetLikelihood I θ_p o * stepLogLikelihoodRatio M I θ_p θ_q o ≤
      M.subsetLikelihood I θ_q o - M.subsetLikelihood I θ_p o := by
  have hp : 0 < M.subsetLikelihood I θ_p o := M.subsetLikelihood_pos I θ_p o
  have hq : 0 < M.subsetLikelihood I θ_q o := M.subsetLikelihood_pos I θ_q o
  rw [stepLogLikelihoodRatio_apply]
  calc M.subsetLikelihood I θ_p o *
        Real.log (M.subsetLikelihood I θ_q o / M.subsetLikelihood I θ_p o)
      ≤ M.subsetLikelihood I θ_p o *
          (M.subsetLikelihood I θ_q o / M.subsetLikelihood I θ_p o - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le
    _ = M.subsetLikelihood I θ_q o - M.subsetLikelihood I θ_p o := by
        rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one]

/-- Non-positivity of the expected single-step log-likelihood ratio (finite-sum Gibbs'
inequality). -/
theorem sum_mul_stepLogLikelihoodRatio_nonpos [DecidableEq ι] (M : ObservationModel Θ ι O)
    (I : Finset ι) (θ_p θ_q : Θ) :
    ∑ o : SubsetObs O I, M.subsetLikelihood I θ_p o * stepLogLikelihoodRatio M I θ_p θ_q o ≤
      0 := by
  calc ∑ o : SubsetObs O I, M.subsetLikelihood I θ_p o * stepLogLikelihoodRatio M I θ_p θ_q o
      ≤ ∑ o : SubsetObs O I, (M.subsetLikelihood I θ_q o - M.subsetLikelihood I θ_p o) :=
        Finset.sum_le_sum fun o _ ↦ mul_stepLogLikelihoodRatio_le_sub M I θ_p θ_q o
    _ = (∑ o : SubsetObs O I, M.subsetLikelihood I θ_q o) -
          ∑ o : SubsetObs O I, M.subsetLikelihood I θ_p o := Finset.sum_sub_distrib _ _
    _ = 0 := by rw [M.sum_subsetLikelihood I θ_q, M.sum_subsetLikelihood I θ_p, sub_self]

/-- Strict negativity of the expected single-step log-likelihood ratio whenever `θ_q` is
observationally distinguishable from `θ_p` on `I` (`θ_q ∉ F_{θ_p}(I)`). -/
theorem sum_mul_stepLogLikelihoodRatio_lt_zero [Fintype Θ] [DecidableEq ι]
    [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {θ_p θ_q : Θ} {I : Finset ι}
    (hθ : θ_q ∉ M.obsEquivSet θ_p I) :
    ∑ o : SubsetObs O I, M.subsetLikelihood I θ_p o * stepLogLikelihoodRatio M I θ_p θ_q o <
      0 := by
  have hex : ∃ o₀ : SubsetObs O I,
      M.subsetLikelihood I θ_q o₀ ≠ M.subsetLikelihood I θ_p o₀ := by
    rwa [M.mem_obsEquivSet_iff_subsetLikelihood, not_forall] at hθ
  obtain ⟨o₀, ho₀⟩ := hex
  have hlt₀ :
      M.subsetLikelihood I θ_p o₀ * stepLogLikelihoodRatio M I θ_p θ_q o₀ <
        M.subsetLikelihood I θ_q o₀ - M.subsetLikelihood I θ_p o₀ := by
    have hp₀ : 0 < M.subsetLikelihood I θ_p o₀ := M.subsetLikelihood_pos I θ_p o₀
    have hq₀ : 0 < M.subsetLikelihood I θ_q o₀ := M.subsetLikelihood_pos I θ_q o₀
    have hdiv_ne : M.subsetLikelihood I θ_q o₀ / M.subsetLikelihood I θ_p o₀ ≠ 1 := by
      intro hdiv
      exact ho₀ ((div_eq_one_iff_eq hp₀.ne').mp hdiv)
    rw [stepLogLikelihoodRatio_apply]
    calc M.subsetLikelihood I θ_p o₀ *
          Real.log (M.subsetLikelihood I θ_q o₀ / M.subsetLikelihood I θ_p o₀)
        < M.subsetLikelihood I θ_p o₀ *
            (M.subsetLikelihood I θ_q o₀ / M.subsetLikelihood I θ_p o₀ - 1) :=
          mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hq₀ hp₀) hdiv_ne) hp₀
      _ = M.subsetLikelihood I θ_q o₀ - M.subsetLikelihood I θ_p o₀ := by
          rw [mul_sub, mul_div_cancel₀ _ hp₀.ne', mul_one]
  calc ∑ o : SubsetObs O I, M.subsetLikelihood I θ_p o * stepLogLikelihoodRatio M I θ_p θ_q o
      < ∑ o : SubsetObs O I, (M.subsetLikelihood I θ_q o - M.subsetLikelihood I θ_p o) :=
        Finset.sum_lt_sum (fun o _ ↦ mul_stepLogLikelihoodRatio_le_sub M I θ_p θ_q o)
          ⟨o₀, Finset.mem_univ o₀, hlt₀⟩
    _ = (∑ o : SubsetObs O I, M.subsetLikelihood I θ_q o) -
          ∑ o : SubsetObs O I, M.subsetLikelihood I θ_p o := Finset.sum_sub_distrib _ _
    _ = 0 := by rw [M.sum_subsetLikelihood I θ_q, M.sum_subsetLikelihood I θ_p, sub_self]

/-- Single-step log-likelihood ratio evaluated along trajectory `ω` at time index `j`. -/
noncomputable def trajStepLLR (M : ObservationModel Θ ι O) (I : Finset ι) (θ_p θ_q : Θ)
    (j : ℕ) (ω : ObsTraj O) : ℝ :=
  stepLogLikelihoodRatio M I θ_p θ_q (subsetObsRestrict I (ω j))

theorem trajStepLLR_def (M : ObservationModel Θ ι O) (I : Finset ι) (θ_p θ_q : Θ) (j : ℕ) :
    trajStepLLR M I θ_p θ_q j =
      fun ω ↦ stepLogLikelihoodRatio M I θ_p θ_q (subsetObsRestrict I (ω j)) := by
  rfl

@[simp]
theorem trajStepLLR_apply (M : ObservationModel Θ ι O) (I : Finset ι) (θ_p θ_q : Θ)
    (j : ℕ) (ω : ObsTraj O) :
    trajStepLLR M I θ_p θ_q j ω =
      stepLogLikelihoodRatio M I θ_p θ_q (subsetObsRestrict I (ω j)) := by
  rfl

/-- Exponentiating the cumulative log-likelihood ratio over `0, ..., t - 1` yields the product
joint-likelihood ratio between `θ_q` and `θ_p`. -/
theorem exp_sum_trajStepLLR (M : ObservationModel Θ ι O) (I : Finset ι) (θ_p θ_q : Θ)
    (t : ℕ) (ω : ObsTraj O) :
    Real.exp (∑ j ∈ Finset.range t, trajStepLLR M I θ_p θ_q j ω) =
      (∏ j ∈ Finset.range t, M.subsetLikelihood I θ_q (subsetObsRestrict I (ω j))) /
        ∏ j ∈ Finset.range t, M.subsetLikelihood I θ_p (subsetObsRestrict I (ω j)) := by
  rw [Real.exp_sum, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [trajStepLLR_apply, exp_stepLogLikelihoodRatio]

/-- Under the uniform prior, the posterior Bayesian belief in `θ_q` at step `t` is bounded above
by the exponentiated cumulative log-likelihood ratio relative to any `θ_p : Θ`. -/
theorem bayesianBelief_le_exp_sum_trajStepLLR [Fintype Θ] (M : ObservationModel Θ ι O)
    (I : Finset ι) (θ_p θ_q : Θ) (t : ℕ) (ω : ObsTraj O) :
    bayesianBelief M (uniformPrior Θ) I t ω θ_q ≤
      Real.exp (∑ j ∈ Finset.range t, trajStepLLR M I θ_p θ_q j ω) := by
  have _ : Nonempty Θ := ⟨θ_p⟩
  have hu_pos : 0 < uniformPrior Θ θ_p := uniformPrior_pos θ_p
  have hP_pos : ∀ θ : Θ,
      0 < ∏ j ∈ Finset.range t, M.subsetLikelihood I θ (subsetObsRestrict I (ω j)) :=
    fun θ ↦ Finset.prod_pos fun j _ ↦ M.subsetLikelihood_pos I θ _
  have hden_ge :
      uniformPrior Θ θ_p *
          ∏ j ∈ Finset.range t, M.subsetLikelihood I θ_p (subsetObsRestrict I (ω j)) ≤
        ∑ θ' : Θ,
          uniformPrior Θ θ' *
            ∏ j ∈ Finset.range t, M.subsetLikelihood I θ' (subsetObsRestrict I (ω j)) :=
    Finset.single_le_sum
      (fun θ' _ ↦ mul_nonneg (uniformPrior_nonneg θ') (hP_pos θ').le)
      (Finset.mem_univ θ_p)
  have hu_eq : uniformPrior Θ θ_q = uniformPrior Θ θ_p := by
    rw [uniformPrior_apply, uniformPrior_apply]
  rw [bayesianBelief_apply, exp_sum_trajStepLLR, hu_eq]
  calc (uniformPrior Θ θ_p *
          ∏ j ∈ Finset.range t, M.subsetLikelihood I θ_q (subsetObsRestrict I (ω j))) /
        ∑ θ' : Θ,
          uniformPrior Θ θ' *
            ∏ j ∈ Finset.range t, M.subsetLikelihood I θ' (subsetObsRestrict I (ω j))
      ≤ (uniformPrior Θ θ_p *
          ∏ j ∈ Finset.range t, M.subsetLikelihood I θ_q (subsetObsRestrict I (ω j))) /
        (uniformPrior Θ θ_p *
          ∏ j ∈ Finset.range t, M.subsetLikelihood I θ_p (subsetObsRestrict I (ω j))) :=
        div_le_div_of_nonneg_left
          (mul_nonneg hu_pos.le (hP_pos θ_q).le)
          (mul_pos hu_pos (hP_pos θ_p))
          hden_ge
    _ = (∏ j ∈ Finset.range t, M.subsetLikelihood I θ_q (subsetObsRestrict I (ω j))) /
          ∏ j ∈ Finset.range t, M.subsetLikelihood I θ_p (subsetObsRestrict I (ω j)) :=
        mul_div_mul_left _ _ hu_pos.ne'

end StepLogLikelihoodRatio

/-! ### 3. Trajectory Log-Likelihood Process and Strong Law of Large Numbers -/

section TrajectoryStrongLaw

variable {Θ ι : Type*} {O : ι → Type*} [Fintype ι] [∀ i, Fintype (O i)]
  [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]

/-- Mutual independence across time of the coordinate log-likelihood ratios under
`M.obsMeasure θ_p`. -/
theorem iIndepFun_trajStepLLR (M : ObservationModel Θ ι O) (I : Finset ι) (θ_p θ_q : Θ) :
    iIndepFun (trajStepLLR M I θ_p θ_q) (M.obsMeasure θ_p) := by
  have hf_meas : Measurable (fun o : JointObs O ↦
      stepLogLikelihoodRatio M I θ_p θ_q (subsetObsRestrict I o)) :=
    Measurable.of_discrete
  rw [M.obsMeasure_def]
  have h := iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ M.stepMeasure θ_p)
    (X := fun _ : ℕ ↦ fun o : JointObs O ↦
      stepLogLikelihoodRatio M I θ_p θ_q (subsetObsRestrict I o))
    (fun _ ↦ hf_meas)
  have hfun :
      (fun j (ω : ObsTraj O) ↦
        stepLogLikelihoodRatio M I θ_p θ_q (subsetObsRestrict I (ω j))) =
        trajStepLLR M I θ_p θ_q := by
    ext j ω
    rw [trajStepLLR_apply]
  rwa [hfun] at h

/-- Pairwise independence across time of `trajStepLLR` under `M.obsMeasure θ_p`. -/
theorem pairwise_indepFun_trajStepLLR (M : ObservationModel Θ ι O) (I : Finset ι)
    (θ_p θ_q : Θ) :
    Pairwise ((· ⟂ᵢ[M.obsMeasure θ_p] ·) on trajStepLLR M I θ_p θ_q) :=
  fun _ _ hij ↦ (iIndepFun_trajStepLLR M I θ_p θ_q).indepFun hij

/-- Identical distribution of `trajStepLLR M I θ_p θ_q j` and `trajStepLLR M I θ_p θ_q 0` under
`M.obsMeasure θ_p`. -/
theorem identDistrib_trajStepLLR (M : ObservationModel Θ ι O) (I : Finset ι)
    (θ_p θ_q : Θ) (j : ℕ) :
    IdentDistrib (trajStepLLR M I θ_p θ_q j) (trajStepLLR M I θ_p θ_q 0)
      (M.obsMeasure θ_p) (M.obsMeasure θ_p) := by
  have hf_meas : Measurable (fun o : JointObs O ↦
      stepLogLikelihoodRatio M I θ_p θ_q (subsetObsRestrict I o)) :=
    Measurable.of_discrete
  have heval : IdentDistrib (fun ω : ObsTraj O ↦ ω j) (fun ω : ObsTraj O ↦ ω 0)
      (M.obsMeasure θ_p) (M.obsMeasure θ_p) :=
    { aemeasurable_fst := (measurable_pi_apply j).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
      map_eq := by rw [M.obsMeasure_def, Measure.infinitePi_map_eval,
        Measure.infinitePi_map_eval] }
  exact heval.comp hf_meas

/-- Integrability of each single-step log-likelihood ratio under `M.obsMeasure θ_p`. -/
theorem integrable_trajStepLLR (M : ObservationModel Θ ι O) (I : Finset ι)
    (θ_p θ_q : Θ) (j : ℕ) :
    Integrable (trajStepLLR M I θ_p θ_q j) (M.obsMeasure θ_p) := by
  let f : JointObs O → ℝ :=
    fun o ↦ stepLogLikelihoodRatio M I θ_p θ_q (subsetObsRestrict I o)
  have hf_int : Integrable f (M.stepMeasure θ_p) := Integrable.of_finite
  have hmap : (M.obsMeasure θ_p).map (fun ω : ObsTraj O ↦ ω j) = M.stepMeasure θ_p := by
    rw [M.obsMeasure_def, Measure.infinitePi_map_eval]
  have hf_map : Integrable f ((M.obsMeasure θ_p).map (fun ω : ObsTraj O ↦ ω j)) := by
    rwa [hmap]
  exact (integrable_map_measure hf_map.aestronglyMeasurable
    (measurable_pi_apply j).aemeasurable).mp hf_map

/-- Expectation of `trajStepLLR` at `j = 0` under `M.obsMeasure θ_p` equals the finite sum over
`SubsetObs O I` weighted by `M.subsetLikelihood I θ_p`. -/
theorem integral_trajStepLLR_zero [DecidableEq ι] (M : ObservationModel Θ ι O) (I : Finset ι)
    (θ_p θ_q : Θ) :
    ∫ ω, trajStepLLR M I θ_p θ_q 0 ω ∂(M.obsMeasure θ_p) =
      ∑ o : SubsetObs O I,
        M.subsetLikelihood I θ_p o * stepLogLikelihoodRatio M I θ_p θ_q o := by
  let g : SubsetObs O I → ℝ := stepLogLikelihoodRatio M I θ_p θ_q
  have hg_int : Integrable g (M.subsetMeasure I θ_p) := Integrable.of_finite
  have hmap0 : (M.obsMeasure θ_p).map (fun ω : ObsTraj O ↦ ω 0) = M.stepMeasure θ_p := by
    rw [M.obsMeasure_def, Measure.infinitePi_map_eval]
  have hf_int : Integrable (fun o : JointObs O ↦ g (subsetObsRestrict I o))
      (M.stepMeasure θ_p) := Integrable.of_finite
  have hstep1 :
      ∫ ω, trajStepLLR M I θ_p θ_q 0 ω ∂(M.obsMeasure θ_p) =
        ∫ o, g (subsetObsRestrict I o) ∂(M.stepMeasure θ_p) := by
    have h := integral_map (μ := M.obsMeasure θ_p) (φ := fun ω : ObsTraj O ↦ ω 0)
      (measurable_pi_apply 0).aemeasurable
      (f := fun o : JointObs O ↦ g (subsetObsRestrict I o))
      (by rw [hmap0]; exact hf_int.aestronglyMeasurable)
    rw [hmap0] at h
    exact h.symm
  have hstep2 :
      ∫ o, g (subsetObsRestrict I o) ∂(M.stepMeasure θ_p) =
        ∫ o_I, g o_I ∂(M.subsetMeasure I θ_p) := by
    have hmeas_rest : Measurable (subsetObsRestrict (O := O) I) := Measurable.of_discrete
    have h := integral_map (μ := M.stepMeasure θ_p) (φ := subsetObsRestrict (O := O) I)
      hmeas_rest.aemeasurable (f := g)
      (by rw [M.stepMeasure_map_subsetObsRestrict I θ_p]; exact hg_int.aestronglyMeasurable)
    rw [M.stepMeasure_map_subsetObsRestrict I θ_p] at h
    exact h.symm
  rw [hstep1, hstep2, integral_fintype hg_int]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [measureReal_def, M.subsetMeasure_singleton,
    ENNReal.toReal_ofReal (M.subsetLikelihood_nonneg I θ_p o), smul_eq_mul]

/-- Kolmogorov's Strong Law of Large Numbers for the empirical average of single-step
log-likelihood ratios along `M.obsMeasure θ_p`. -/
theorem strong_law_trajStepLLR [DecidableEq ι] (M : ObservationModel Θ ι O) (I : Finset ι)
    (θ_p θ_q : Θ) :
    ∀ᵐ ω ∂M.obsMeasure θ_p,
      Tendsto
        (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ j ∈ Finset.range t, trajStepLLR M I θ_p θ_q j ω)
        atTop
        (𝓝 (∑ o : SubsetObs O I,
          M.subsetLikelihood I θ_p o * stepLogLikelihoodRatio M I θ_p θ_q o)) := by
  have hslln := strong_law_ae (trajStepLLR M I θ_p θ_q)
    (integrable_trajStepLLR M I θ_p θ_q 0)
    (pairwise_indepFun_trajStepLLR M I θ_p θ_q)
    (identDistrib_trajStepLLR M I θ_p θ_q)
  rwa [integral_trajStepLLR_zero M I θ_p θ_q] at hslln

end TrajectoryStrongLaw

/-! ### 4. Asymptotic Convergence of Posterior Bayesian Beliefs -/

section DeterministicLimits

variable {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [∀ i, Fintype (O i)]

private theorem tendsto_bayesianBelief_zero_of_slln (M : ObservationModel Θ ι O)
    {θ_p θ_q : Θ} {I : Finset ι} {μ_LLR : ℝ} (hμ_neg : μ_LLR < 0) {ω : ObsTraj O}
    (h_avg : Tendsto
      (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ j ∈ Finset.range t, trajStepLLR M I θ_p θ_q j ω)
      atTop (𝓝 μ_LLR)) :
    Tendsto (fun t ↦ bayesianBelief M (uniformPrior Θ) I t ω θ_q) atTop (𝓝 0) := by
  let c : ℝ := μ_LLR / 2
  have hc_neg : c < 0 := by dsimp [c]; linarith
  have hμ_lt_c : μ_LLR < c := by dsimp [c]; linarith
  have hev_avg : ∀ᶠ t : ℕ in atTop,
      (t : ℝ)⁻¹ • ∑ j ∈ Finset.range t, trajStepLLR M I θ_p θ_q j ω < c :=
    h_avg.eventually (Iio_mem_nhds hμ_lt_c)
  have hev_pos : ∀ᶠ t : ℕ in atTop, (0 : ℝ) < (t : ℝ) :=
    (eventually_gt_atTop 0).mono fun t ht ↦ Nat.cast_pos.mpr ht
  have hev_bound : ∀ᶠ t : ℕ in atTop,
      bayesianBelief M (uniformPrior Θ) I t ω θ_q ≤ Real.exp (c * (t : ℝ)) := by
    filter_upwards [hev_avg, hev_pos] with t ht_avg ht_pos
    rw [smul_eq_mul] at ht_avg
    have hsum_le : ∑ j ∈ Finset.range t, trajStepLLR M I θ_p θ_q j ω ≤ c * (t : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left ht_avg ht_pos
      rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_comm (t : ℝ) c] at hmul
      exact hmul.le
    exact (bayesianBelief_le_exp_sum_trajStepLLR M I θ_p θ_q t ω).trans
      (Real.exp_le_exp.mpr hsum_le)
  have hexp_zero : Tendsto (fun t : ℕ ↦ Real.exp (c * (t : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hc_neg)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Filter.Eventually.of_forall fun t ↦ bayesianBelief_nonneg M uniformPrior_nonneg I t ω θ_q)
    hev_bound

private theorem tendsto_bayesianBelief_inv_card_of_forall_notMem
    [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {θ_p θ_q : Θ} {I : Finset ι}
    (hθ : θ_q ∈ M.obsEquivSet θ_p I) {ω : ObsTraj O}
    (hω : ∀ θ' : Θ, θ' ∉ M.obsEquivSet θ_p I →
      Tendsto (fun t ↦ bayesianBelief M (uniformPrior Θ) I t ω θ') atTop (𝓝 0)) :
    Tendsto (fun t ↦ bayesianBelief M (uniformPrior Θ) I t ω θ_q) atTop
      (𝓝 (1 / ((M.obsEquivSet θ_p I).card : ℝ))) := by
  classical
  let F := M.obsEquivSet θ_p I
  have _ : Nonempty Θ := ⟨θ_p⟩
  have hcard_pos : 0 < (F.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (M.obsEquivSet_nonempty θ_p I))
  have hform : ∀ t : ℕ,
      bayesianBelief M (uniformPrior Θ) I t ω θ_q =
        (1 - ∑ θ' ∈ Finset.univ \ F, bayesianBelief M (uniformPrior Θ) I t ω θ') /
          (F.card : ℝ) := by
    intro t
    have hsum1 := sum_bayesianBelief M uniformPrior_nonneg ⟨θ_p, uniformPrior_pos θ_p⟩ I t ω
    rw [← Finset.sum_sdiff (Finset.subset_univ F)] at hsum1
    have hsumF :
        ∑ θ' ∈ F, bayesianBelief M (uniformPrior Θ) I t ω θ' =
          (F.card : ℝ) * bayesianBelief M (uniformPrior Θ) I t ω θ_p := by
      calc ∑ θ' ∈ F, bayesianBelief M (uniformPrior Θ) I t ω θ'
          = ∑ _ ∈ F, bayesianBelief M (uniformPrior Θ) I t ω θ_p :=
            Finset.sum_congr rfl fun θ' hθ' ↦
              bayesianBelief_eq_of_mem_obsEquivSet M hθ' t ω
        _ = (F.card : ℝ) * bayesianBelief M (uniformPrior Θ) I t ω θ_p := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsumF] at hsum1
    rw [bayesianBelief_eq_of_mem_obsEquivSet M hθ t ω]
    apply (eq_div_iff hcard_pos.ne').mpr
    linarith
  have hsum_tendsto :
      Tendsto
        (fun t ↦ ∑ θ' ∈ Finset.univ \ F, bayesianBelief M (uniformPrior Θ) I t ω θ')
        atTop (𝓝 0) := by
    have hsum_zero : ∀ s : Finset Θ,
        (∀ θ' ∈ s, Tendsto (fun t ↦ bayesianBelief M (uniformPrior Θ) I t ω θ') atTop (𝓝 0)) →
        Tendsto (fun t ↦ ∑ θ' ∈ s, bayesianBelief M (uniformPrior Θ) I t ω θ') atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        simp only [Finset.sum_insert ha]
        have h := (hs a (Finset.mem_insert_self a s)).add
          (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
        rwa [add_zero] at h
    exact hsum_zero (Finset.univ \ F) fun θ' hθ' ↦ hω θ' (Finset.mem_sdiff.mp hθ').2
  have hlim :
      Tendsto
        (fun t ↦
          (1 - ∑ θ' ∈ Finset.univ \ F, bayesianBelief M (uniformPrior Θ) I t ω θ') /
            (F.card : ℝ))
        atTop (𝓝 (1 / (F.card : ℝ))) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hsum_tendsto).div_const (F.card : ℝ)
    rwa [sub_zero] at h
  exact hlim.congr fun t ↦ (hform t).symm

end DeterministicLimits

section MainConvergence

variable {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [Fintype ι] [∀ i, Fintype (O i)]
  [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]

/-- Under the uniform prior, for any hypothesis `θ_q` outside `F_{θ_p}(I)`, the posterior
Bayesian belief `μ_t^I(θ_q)` converges `ℙ^{θ_p}`-almost surely to `0`. -/
theorem bayesianBelief_tendsto_zero_ae (M : ObservationModel Θ ι O) {θ_p θ_q : Θ}
    {I : Finset ι} (hθ : θ_q ∉ M.obsEquivSet θ_p I) :
    ∀ᵐ ω ∂M.obsMeasure θ_p,
      Tendsto (fun t ↦ bayesianBelief M (uniformPrior Θ) I t ω θ_q) atTop (𝓝 0) := by
  classical
  have hneg := sum_mul_stepLogLikelihoodRatio_lt_zero M hθ
  filter_upwards [strong_law_trajStepLLR M I θ_p θ_q] with ω hω
  exact tendsto_bayesianBelief_zero_of_slln M hneg hω

/-- Simultaneous `ℙ^{θ_p}`-almost-sure vanishing of posterior Bayesian beliefs across all
observationally distinguishable hypotheses `θ_q ∉ F_{θ_p}(I)`. -/
theorem bayesianBelief_tendsto_zero_forall_ae (M : ObservationModel Θ ι O) (θ_p : Θ)
    (I : Finset ι) :
    ∀ᵐ ω ∂M.obsMeasure θ_p, ∀ θ_q : Θ, θ_q ∉ M.obsEquivSet θ_p I →
      Tendsto (fun t ↦ bayesianBelief M (uniformPrior Θ) I t ω θ_q) atTop (𝓝 0) := by
  rw [eventually_all]
  intro θ_q
  by_cases hθ : θ_q ∉ M.obsEquivSet θ_p I
  · exact (bayesianBelief_tendsto_zero_ae M hθ).mono fun ω hω _ ↦ hω
  · exact Filter.Eventually.of_forall fun _ hnot ↦ False.elim (hθ hnot)

/-- Under the uniform prior, for every hypothesis `θ_q ∈ F_{θ_p}(I)`, the posterior Bayesian
belief `μ_t^I(θ_q)` converges `ℙ^{θ_p}`-almost surely to the uniform weight
`1 / |F_{θ_p}(I)|`. -/
theorem bayesianBelief_tendsto_inv_card_ae (M : ObservationModel Θ ι O) {θ_p θ_q : Θ}
    {I : Finset ι} (hθ : θ_q ∈ M.obsEquivSet θ_p I) :
    ∀ᵐ ω ∂M.obsMeasure θ_p,
      Tendsto (fun t ↦ bayesianBelief M (uniformPrior Θ) I t ω θ_q) atTop
        (𝓝 (1 / ((M.obsEquivSet θ_p I).card : ℝ))) := by
  filter_upwards [bayesianBelief_tendsto_zero_forall_ae M θ_p I] with ω hω
  exact tendsto_bayesianBelief_inv_card_of_forall_notMem M hθ hω

/-- Asymptotic convergence of the Bayesian belief update rule under uniform prior: on a single
full-`ℙ^{θ_p}`-measure event of infinite observation trajectories, every observationally
equivalent hypothesis `θ_q ∈ F_{θ_p}(I)` shares the exact posterior belief of `θ_p` at all times
and converges to `1 / |F_{θ_p}(I)|`, while every distinguishable hypothesis `θ_q ∉ F_{θ_p}(I)`
has posterior belief converging to `0`. -/
theorem thm_bayesian_belief_convergence (M : ObservationModel Θ ι O) (θ_p : Θ)
    (I : Finset ι) :
    ∀ᵐ ω ∂M.obsMeasure θ_p,
      (∀ θ_q ∈ M.obsEquivSet θ_p I,
        (∀ t : ℕ,
          bayesianBelief M (uniformPrior Θ) I t ω θ_q =
            bayesianBelief M (uniformPrior Θ) I t ω θ_p) ∧
        Tendsto (fun t ↦ bayesianBelief M (uniformPrior Θ) I t ω θ_q) atTop
          (𝓝 (1 / ((M.obsEquivSet θ_p I).card : ℝ)))) ∧
      (∀ θ_q : Θ, θ_q ∉ M.obsEquivSet θ_p I →
        Tendsto (fun t ↦ bayesianBelief M (uniformPrior Θ) I t ω θ_q) atTop (𝓝 0)) := by
  filter_upwards [bayesianBelief_tendsto_zero_forall_ae M θ_p I] with ω hω
  refine ⟨fun θ_q hθ ↦ ⟨fun t ↦ bayesianBelief_eq_of_mem_obsEquivSet M hθ t ω,
    tendsto_bayesianBelief_inv_card_of_forall_notMem M hθ hω⟩, hω⟩

/-- Subset-quantified formulation of Bayesian belief convergence across all selected information
subsets `I ⊆ D` of a ground source set `D`. -/
theorem thm_bayesian_belief_convergence_subset (M : ObservationModel Θ ι O) (D : Finset ι)
    (θ_p : Θ) :
    ∀ I ⊆ D, ∀ᵐ ω ∂M.obsMeasure θ_p,
      (∀ θ_q ∈ M.obsEquivSet θ_p I,
        (∀ t : ℕ,
          bayesianBelief M (uniformPrior Θ) I t ω θ_q =
            bayesianBelief M (uniformPrior Θ) I t ω θ_p) ∧
        Tendsto (fun t ↦ bayesianBelief M (uniformPrior Θ) I t ω θ_q) atTop
          (𝓝 (1 / ((M.obsEquivSet θ_p I).card : ℝ)))) ∧
      (∀ θ_q : Θ, θ_q ∉ M.obsEquivSet θ_p I →
        Tendsto (fun t ↦ bayesianBelief M (uniformPrior Θ) I t ω θ_q) atTop (𝓝 0)) :=
  fun I _ ↦ thm_bayesian_belief_convergence M θ_p I

end MainConvergence

/-! ### 5. Concrete Non-Vacuity Benchmark (`Fin 3` Hypotheses, `Fin 2` Sources) -/

section Benchmark

/-- Concrete 3-hypothesis, 2-sensor binary-observation model in which sensor `0` confuses
hypotheses `0` and `1` while distinguishing `2`, and sensor `1` distinguishes `0` from
`{1, 2}`. -/
noncomputable def benchmarkObsModel : ObservationModel (Fin 3) (Fin 2) (fun _ ↦ Fin 2) where
  lik i θ o :=
    if i = 0 then
      if θ = 2 then (if o = 0 then 1 / 4 else 3 / 4)
      else (if o = 0 then 3 / 4 else 1 / 4)
    else
      if θ = 0 then (if o = 0 then 3 / 4 else 1 / 4)
      else (if o = 0 then 1 / 4 else 3 / 4)
  lik_pos i θ o := by fin_cases i <;> fin_cases θ <;> fin_cases o <;> norm_num
  sum_lik_eq_one i θ := by
    fin_cases i <;> fin_cases θ <;>
      simp [Fin.sum_univ_two] <;> norm_num

@[simp]
theorem benchmarkObsModel_lik_apply (i : Fin 2) (θ : Fin 3) (o : Fin 2) :
    benchmarkObsModel.lik i θ o =
      if i = 0 then
        if θ = 2 then (if o = 0 then 1 / 4 else 3 / 4)
        else (if o = 0 then 3 / 4 else 1 / 4)
      else
        if θ = 0 then (if o = 0 then 3 / 4 else 1 / 4)
        else (if o = 0 then 1 / 4 else 3 / 4) := by
  rfl

/-- Under sensor `0` alone, the observational equivalence set of true state `0` is `{0, 1}`,
exhibiting both a nontrivial indistinguishable false hypothesis (`1 ∈ F_0({0})`) and a
distinguishable false hypothesis (`2 ∉ F_0({0})`). -/
theorem benchmarkObsModel_obsEquivSet_sensor0 :
    benchmarkObsModel.obsEquivSet 0 {0} = ({0, 1} : Finset (Fin 3)) := by
  ext θ
  rw [benchmarkObsModel.mem_obsEquivSet_singleton_iff]
  fin_cases θ <;> simp [Fin.forall_fin_two]; norm_num

/-- Selecting both sensors `{0, 1}` resolves all ambiguity for true state `0`, reducing
`F_0(univ)` to `{0}`. -/
theorem benchmarkObsModel_obsEquivSet_univ :
    benchmarkObsModel.obsEquivSet 0 Finset.univ = ({0} : Finset (Fin 3)) := by
  ext θ
  rw [benchmarkObsModel.mem_obsEquivSet_iff_forall_mem]
  simp only [Finset.mem_univ, forall_true_left, Finset.mem_singleton,
    benchmarkObsModel.mem_obsEquivSet_singleton_iff]
  fin_cases θ <;> simp [Fin.forall_fin_two] <;> norm_num

/-- Concrete instantiation of almost-sure Bayesian belief convergence on `benchmarkObsModel`
for true hypothesis `0` and sensor subset `{0}`: beliefs on `0` and `1` coincide at all times
and converge `ℙ^0`-almost surely to `1 / 2`, while the belief on `2` converges `ℙ^0`-almost
surely to `0`. -/
theorem benchmarkObsModel_bayesian_convergence :
    ∀ᵐ ω ∂benchmarkObsModel.obsMeasure 0,
      (∀ t : ℕ,
        bayesianBelief benchmarkObsModel (uniformPrior (Fin 3)) {0} t ω 1 =
          bayesianBelief benchmarkObsModel (uniformPrior (Fin 3)) {0} t ω 0) ∧
      Tendsto (fun t ↦ bayesianBelief benchmarkObsModel (uniformPrior (Fin 3)) {0} t ω 0)
        atTop (𝓝 (1 / 2 : ℝ)) ∧
      Tendsto (fun t ↦ bayesianBelief benchmarkObsModel (uniformPrior (Fin 3)) {0} t ω 1)
        atTop (𝓝 (1 / 2 : ℝ)) ∧
      Tendsto (fun t ↦ bayesianBelief benchmarkObsModel (uniformPrior (Fin 3)) {0} t ω 2)
        atTop (𝓝 0) := by
  filter_upwards [thm_bayesian_belief_convergence benchmarkObsModel 0 {0}] with ω hω
  rw [benchmarkObsModel_obsEquivSet_sensor0] at hω
  have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  rw [hcard, Nat.cast_ofNat] at hω
  have h0 : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have h1 : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have h2 : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
  exact ⟨(hω.1 1 h1).1, (hω.1 0 h0).2, (hω.1 1 h1).2, hω.2 2 h2⟩

end Benchmark

end Papers.arxiv_2502_14738
