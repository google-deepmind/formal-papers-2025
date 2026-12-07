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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Problem Formulation and Core Definitions for Robust Information Selection

This module formalizes the foundational statistical model, Bayesian belief update rule,
Kullback–Leibler observational equivalence sets, misclassification penalty matrices, and
bilevel robust subset selection optimization problems from:

* Jayanth Bhargav, Shreyas Sundaram, and Mahsa Ghasemi, *"Robust Information Selection for
  Hypothesis Testing with Misclassification Penalties"*, `arXiv:2502.14738v2`.

## Source Correspondence

* Section 2, Assumption 1: finite observation spaces, strictly positive
  normalized marginal likelihoods, conditional independence across sources, and i.i.d. infinite
  observation trajectories (`ObservationModel`, `subsetLikelihood`, `subsetPMF`, `subsetMeasure`,
  `stepMeasure`, `obsMeasure`).
* Equation (1): full-history and recursive Bayesian belief updates and
  uniform prior (`bayesianBelief`, `uniformPrior`).
* Definition 1, Equation (3), and Equation (4): Kullback–Leibler observationally equivalent
  hypothesis sets
  and their pointwise likelihood and single-source intersection characterizations (`obsEquivSet`).
* Section 2 & Section 3, Assumption 2: row-stochastic zero-diagonal misclassification penalty
  matrices and unique per-row penalties (`IsPenaltyMatrix`, `HasUniquePenalties`).
* Problem 1, Equations and:
  Robust Minimum Penalty Information Set Selection (R-MPIS) min-max and max-min formulations and
  optimizer equivalence (`maxMisclassPenalty`, `rmpisPenaltySum`, `classUtility`,
  `rmpisObjective`, `worstCaseMaxPenalty`, `worstCaseRmpisUtility`).
* Section 4, Equation, Problem 2, Equations and: total
  misclassification penalty and Modified R-MPIS (M-RMPIS) min-max and max-min formulations and
  optimizer equivalence (`totalPenalty`, `mrmpisPenaltySum`, `surrogateClassUtility`,
  `mrmpisObjective`, `worstCaseTotalPenalty`, `worstCaseMrmpisUtility`).

All declarations rely exclusively on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_14738

open scoped BigOperators ENNReal
open MeasureTheory InformationTheory

/-! ### 1. Observation Model and Canonical Probability Measures (Section 2, Assumption 1) -/

/-- Statistical observation model over hypothesis space `Θ`, information source index type `ι`,
and finite source observation spaces `O : ι → Type*`, encoding strictly positive normalized
marginal conditional likelihoods `lik i θ o`. -/
structure ObservationModel (Θ ι : Type*) (O : ι → Type*) [∀ i, Fintype (O i)] where
  /-- Marginal likelihood of observing `o : O i` at source `i` given true state `θ`. -/
  lik : ∀ i : ι, Θ → O i → ℝ
  /-- Every observation outcome at every source has strictly positive conditional likelihood. -/
  lik_pos : ∀ (i : ι) (θ : Θ) (o : O i), 0 < lik i θ o
  /-- Conditional likelihoods at each source sum to `1` over its finite observation space. -/
  sum_lik_eq_one : ∀ (i : ι) (θ : Θ), ∑ o : O i, lik i θ o = 1

/-- Joint observation profile over an information subset `I : Finset ι`. -/
abbrev SubsetObs {ι : Type*} (O : ι → Type*) (I : Finset ι) : Type _ := ∀ i : I, O i

/-- Full single-step joint observation profile across all sources `ι`. -/
abbrev JointObs {ι : Type*} (O : ι → Type*) : Type _ := ∀ i : ι, O i

/-- Infinite-horizon discrete-time joint observation trajectory. -/
abbrev ObsTraj {ι : Type*} (O : ι → Type*) : Type _ := ℕ → ∀ i : ι, O i

/-- Projection restricting a full joint observation profile to an information subset `I`. -/
def subsetObsRestrict {ι : Type*} {O : ι → Type*} (I : Finset ι)
    (o : ∀ i : ι, O i) : ∀ i : I, O i :=
  fun i ↦ o i.1

theorem subsetObsRestrict_def {ι : Type*} {O : ι → Type*} (I : Finset ι) :
    subsetObsRestrict (O := O) I = fun o i ↦ o i.1 := by rfl

@[simp]
theorem subsetObsRestrict_apply {ι : Type*} {O : ι → Type*} (I : Finset ι)
    (o : ∀ i : ι, O i) (i : I) : subsetObsRestrict I o i = o i.1 := by rfl

namespace ObservationModel

variable {Θ ι : Type*} {O : ι → Type*} [∀ i, Fintype (O i)]

theorem lik_nonneg (M : ObservationModel Θ ι O) (i : ι) (θ : Θ) (o : O i) :
    0 ≤ M.lik i θ o := (M.lik_pos i θ o).le

theorem lik_ne_zero (M : ObservationModel Θ ι O) (i : ι) (θ : Θ) (o : O i) :
    M.lik i θ o ≠ 0 := (M.lik_pos i θ o).ne'

theorem lik_le_one (M : ObservationModel Θ ι O) (i : ι) (θ : Θ) (o : O i) :
    M.lik i θ o ≤ 1 := by
  rw [← M.sum_lik_eq_one i θ]
  exact Finset.single_le_sum (fun o' _ ↦ M.lik_nonneg i θ o') (Finset.mem_univ o)

theorem obs_nonempty [Nonempty Θ] (M : ObservationModel Θ ι O) (i : ι) : Nonempty (O i) := by
  obtain ⟨θ⟩ := ‹Nonempty Θ›
  by_contra h
  rw [not_nonempty_iff] at h
  have hzero : (∑ o : O i, M.lik i θ o) = 0 := Finset.sum_eq_zero fun o _ ↦ h.elim o
  linarith [M.sum_lik_eq_one i θ]

theorem subsetObs_nonempty [Nonempty Θ] (M : ObservationModel Θ ι O) (I : Finset ι) :
    Nonempty (∀ i : I, O i) :=
  Classical.nonempty_pi.mpr fun i ↦ M.obs_nonempty i.1

/-- Product conditional likelihood of a joint observation on subset `I` given hypothesis `θ`. -/
def subsetLikelihood (M : ObservationModel Θ ι O) (I : Finset ι) (θ : Θ)
    (o : ∀ i : I, O i) : ℝ :=
  ∏ i : I, M.lik i.1 θ (o i)

theorem subsetLikelihood_def (M : ObservationModel Θ ι O) (I : Finset ι) (θ : Θ) :
    M.subsetLikelihood I θ = fun o ↦ ∏ i : I, M.lik i.1 θ (o i) := by rfl

@[simp]
theorem subsetLikelihood_apply (M : ObservationModel Θ ι O) (I : Finset ι) (θ : Θ)
    (o : ∀ i : I, O i) : M.subsetLikelihood I θ o = ∏ i : I, M.lik i.1 θ (o i) := by rfl

theorem subsetLikelihood_empty (M : ObservationModel Θ ι O) (θ : Θ)
    (o : ∀ i : (∅ : Finset ι), O i) : M.subsetLikelihood ∅ θ o = 1 := by simp

theorem subsetLikelihood_singleton (M : ObservationModel Θ ι O) (s : ι) (θ : Θ)
    (o : ∀ i : ({s} : Finset ι), O i) :
    M.subsetLikelihood {s} θ o = M.lik s θ (o ⟨s, Finset.mem_singleton_self s⟩) := by
  rw [subsetLikelihood_apply]
  have huniv : (Finset.univ : Finset ({s} : Finset ι)) = {⟨s, Finset.mem_singleton_self s⟩} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim _ _
  rw [huniv, Finset.prod_singleton]

theorem subsetLikelihood_pos (M : ObservationModel Θ ι O) (I : Finset ι) (θ : Θ)
    (o : ∀ i : I, O i) : 0 < M.subsetLikelihood I θ o := by
  rw [subsetLikelihood_apply]
  exact Finset.prod_pos fun i _ ↦ M.lik_pos i.1 θ (o i)

theorem subsetLikelihood_nonneg (M : ObservationModel Θ ι O) (I : Finset ι) (θ : Θ)
    (o : ∀ i : I, O i) : 0 ≤ M.subsetLikelihood I θ o :=
  (M.subsetLikelihood_pos I θ o).le

theorem subsetLikelihood_ne_zero (M : ObservationModel Θ ι O) (I : Finset ι) (θ : Θ)
    (o : ∀ i : I, O i) : M.subsetLikelihood I θ o ≠ 0 :=
  (M.subsetLikelihood_pos I θ o).ne'

theorem sum_subsetLikelihood [DecidableEq ι] (M : ObservationModel Θ ι O) (I : Finset ι)
    (θ : Θ) : ∑ o : (∀ i : I, O i), M.subsetLikelihood I θ o = 1 := by
  simp only [subsetLikelihood_apply]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ M.sum_lik_eq_one i.1 θ

theorem subsetLikelihood_le_one (M : ObservationModel Θ ι O) (I : Finset ι) (θ : Θ)
    (o : ∀ i : I, O i) : M.subsetLikelihood I θ o ≤ 1 := by
  classical
  rw [← M.sum_subsetLikelihood I θ]
  exact Finset.single_le_sum (fun o' _ ↦ M.subsetLikelihood_nonneg I θ o') (Finset.mem_univ o)

theorem hasSum_ofReal_subsetLikelihood (M : ObservationModel Θ ι O) (I : Finset ι) (θ : Θ) :
    HasSum (fun o : (∀ i : I, O i) ↦ ENNReal.ofReal (M.subsetLikelihood I θ o)) 1 := by
  classical
  rw [← ENNReal.ofReal_one, ← M.sum_subsetLikelihood I θ,
    ENNReal.ofReal_sum_of_nonneg fun o _ ↦ M.subsetLikelihood_nonneg I θ o]
  exact hasSum_fintype _

/-- Full single-step product conditional likelihood across all sources `ι`. -/
def jointLikelihood [Fintype ι] (M : ObservationModel Θ ι O) (θ : Θ) (o : ∀ i : ι, O i) : ℝ :=
  ∏ i : ι, M.lik i θ (o i)

theorem jointLikelihood_def [Fintype ι] (M : ObservationModel Θ ι O) (θ : Θ) :
    M.jointLikelihood θ = fun o ↦ ∏ i : ι, M.lik i θ (o i) := by rfl

@[simp]
theorem jointLikelihood_apply [Fintype ι] (M : ObservationModel Θ ι O) (θ : Θ)
    (o : ∀ i : ι, O i) : M.jointLikelihood θ o = ∏ i : ι, M.lik i θ (o i) := by rfl

theorem jointLikelihood_pos [Fintype ι] (M : ObservationModel Θ ι O) (θ : Θ)
    (o : ∀ i : ι, O i) : 0 < M.jointLikelihood θ o := by
  rw [jointLikelihood_apply]
  exact Finset.prod_pos fun i _ ↦ M.lik_pos i θ (o i)

theorem jointLikelihood_nonneg [Fintype ι] (M : ObservationModel Θ ι O) (θ : Θ)
    (o : ∀ i : ι, O i) : 0 ≤ M.jointLikelihood θ o :=
  (M.jointLikelihood_pos θ o).le

theorem sum_jointLikelihood [Fintype ι] [DecidableEq ι] (M : ObservationModel Θ ι O) (θ : Θ) :
    ∑ o : (∀ i : ι, O i), M.jointLikelihood θ o = 1 := by
  simp only [jointLikelihood_apply]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ M.sum_lik_eq_one i θ

theorem hasSum_ofReal_jointLikelihood [Fintype ι] (M : ObservationModel Θ ι O) (θ : Θ) :
    HasSum (fun o : (∀ i : ι, O i) ↦ ENNReal.ofReal (M.jointLikelihood θ o)) 1 := by
  classical
  rw [← ENNReal.ofReal_one, ← M.sum_jointLikelihood θ,
    ENNReal.ofReal_sum_of_nonneg fun o _ ↦ M.jointLikelihood_nonneg θ o]
  exact hasSum_fintype _

/-- Probability mass function of joint observations on subset `I` under hypothesis `θ`. -/
noncomputable def subsetPMF (M : ObservationModel Θ ι O) (I : Finset ι) (θ : Θ) :
    PMF (∀ i : I, O i) :=
  ⟨fun o ↦ ENNReal.ofReal (M.subsetLikelihood I θ o), M.hasSum_ofReal_subsetLikelihood I θ⟩

theorem subsetPMF_def (M : ObservationModel Θ ι O) (I : Finset ι) (θ : Θ) :
    M.subsetPMF I θ =
      ⟨fun o ↦ ENNReal.ofReal (M.subsetLikelihood I θ o),
        M.hasSum_ofReal_subsetLikelihood I θ⟩ := by rfl

@[simp]
theorem subsetPMF_apply (M : ObservationModel Θ ι O) (I : Finset ι) (θ : Θ)
    (o : ∀ i : I, O i) : M.subsetPMF I θ o = ENNReal.ofReal (M.subsetLikelihood I θ o) := by rfl

/-- Probability mass function of a full single-step observation profile under hypothesis `θ`. -/
noncomputable def jointPMF [Fintype ι] (M : ObservationModel Θ ι O) (θ : Θ) :
    PMF (∀ i : ι, O i) :=
  ⟨fun o ↦ ENNReal.ofReal (M.jointLikelihood θ o), M.hasSum_ofReal_jointLikelihood θ⟩

theorem jointPMF_def [Fintype ι] (M : ObservationModel Θ ι O) (θ : Θ) :
    M.jointPMF θ =
      ⟨fun o ↦ ENNReal.ofReal (M.jointLikelihood θ o),
        M.hasSum_ofReal_jointLikelihood θ⟩ := by rfl

@[simp]
theorem jointPMF_apply [Fintype ι] (M : ObservationModel Θ ι O) (θ : Θ) (o : ∀ i : ι, O i) :
    M.jointPMF θ o = ENNReal.ofReal (M.jointLikelihood θ o) := by rfl

/-- Probability measure on joint observations over `I` induced by `subsetPMF`. -/
noncomputable def subsetMeasure [∀ i, MeasurableSpace (O i)] (M : ObservationModel Θ ι O)
    (I : Finset ι) (θ : Θ) : Measure (∀ i : I, O i) :=
  (M.subsetPMF I θ).toMeasure

theorem subsetMeasure_def [∀ i, MeasurableSpace (O i)] (M : ObservationModel Θ ι O)
    (I : Finset ι) (θ : Θ) : M.subsetMeasure I θ = (M.subsetPMF I θ).toMeasure := by rfl

instance instIsProbabilityMeasureSubsetMeasure [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (I : Finset ι) (θ : Θ) :
    IsProbabilityMeasure (M.subsetMeasure I θ) := by
  rw [subsetMeasure_def]
  infer_instance

@[simp]
theorem subsetMeasure_singleton [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) (I : Finset ι) (θ : Θ)
    (o : ∀ i : I, O i) :
    M.subsetMeasure I θ {o} = ENNReal.ofReal (M.subsetLikelihood I θ o) := by
  rw [subsetMeasure_def, (M.subsetPMF I θ).toMeasure_apply_singleton o MeasurableSet.of_discrete,
    subsetPMF_apply]

/-- Single-step joint observation probability measure across all sources under hypothesis `θ`. -/
noncomputable def stepMeasure [Fintype ι] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (θ : Θ) : Measure (∀ i : ι, O i) :=
  (M.jointPMF θ).toMeasure

theorem stepMeasure_def [Fintype ι] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (θ : Θ) : M.stepMeasure θ = (M.jointPMF θ).toMeasure := by rfl

instance instIsProbabilityMeasureStepMeasure [Fintype ι] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (θ : Θ) : IsProbabilityMeasure (M.stepMeasure θ) := by
  rw [stepMeasure_def]
  infer_instance

@[simp]
theorem stepMeasure_singleton [Fintype ι] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) (θ : Θ)
    (o : ∀ i : ι, O i) :
    M.stepMeasure θ {o} = ENNReal.ofReal (M.jointLikelihood θ o) := by
  rw [stepMeasure_def, (M.jointPMF θ).toMeasure_apply_singleton o MeasurableSet.of_discrete,
    jointPMF_apply]

/-- Marginalizing the full single-step observation measure to `I` yields `subsetMeasure`. -/
theorem stepMeasure_map_subsetObsRestrict [Fintype ι] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) (I : Finset ι) (θ : Θ) :
    (M.stepMeasure θ).map (subsetObsRestrict I) = M.subsetMeasure I θ := by
  classical
  have hmeas : Measurable (subsetObsRestrict (O := O) I) := Measurable.of_discrete
  rw [stepMeasure_def, subsetMeasure_def,
    PMF.toMeasure_map (subsetObsRestrict I) (M.jointPMF θ) hmeas]
  refine congrArg PMF.toMeasure (PMF.ext fun o_I ↦ ?_)
  rw [PMF.map_apply, subsetPMF_apply, tsum_fintype]
  let e : (∀ i : ι, O i) ≃ (∀ i : I, O i) × (∀ i : {j : ι // j ∉ I}, O i.1) :=
    { toFun := fun o ↦ (fun i ↦ o i.1, fun i ↦ o i.1)
      invFun := fun p i ↦ if hi : i ∈ I then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun o ↦ by ext i; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨p₁, p₂⟩ ↦ by ext i <;> simp [i.2] }
  rw [← e.symm.sum_comp]
  have hsplit : ∀ p : (∀ i : I, O i) × (∀ i : {j : ι // j ∉ I}, O i.1),
      M.jointLikelihood θ (e.symm p) =
        M.subsetLikelihood I θ p.1 * ∏ j : {j : ι // j ∉ I}, M.lik j.1 θ (p.2 j) := by
    intro ⟨p₁, p₂⟩
    simp only [jointLikelihood_apply, subsetLikelihood_apply]
    rw [← Finset.prod_sdiff (Finset.subset_univ I), mul_comm]
    congr 1
    · rw [← Finset.prod_coe_sort I]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [e, i.2]
    · refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_sdiff.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩) fun j hj ↦ ?_
      simp [e, (Finset.mem_sdiff.mp hj).2]
  have hproj : ∀ p : (∀ i : I, O i) × (∀ i : {j : ι // j ∉ I}, O i.1),
      subsetObsRestrict I (e.symm p) = p.1 := fun ⟨_, _⟩ ↦ by ext i; simp [subsetObsRestrict, e]
  simp only [hproj, jointPMF_apply, hsplit, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single o_I (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
  simp only [↓reduceIte]
  have hrest : (∑ r : (∀ i : {j : ι // j ∉ I}, O i.1),
      ENNReal.ofReal (M.subsetLikelihood I θ o_I *
        ∏ j : {j : ι // j ∉ I}, M.lik j.1 θ (r j))) =
      ENNReal.ofReal (M.subsetLikelihood I θ o_I) *
        ENNReal.ofReal (∑ r : (∀ i : {j : ι // j ∉ I}, O i.1),
          ∏ j : {j : ι // j ∉ I}, M.lik j.1 θ (r j)) := by
    rw [← ENNReal.ofReal_mul (M.subsetLikelihood_nonneg I θ o_I), Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg]
    exact fun r _ ↦ mul_nonneg (M.subsetLikelihood_nonneg I θ o_I)
      (Finset.prod_nonneg fun j _ ↦ M.lik_nonneg j.1 θ (r j))
  rw [hrest, ← Fintype.prod_sum, Finset.prod_eq_one fun j _ ↦ M.sum_lik_eq_one j.1 θ,
    ENNReal.ofReal_one, mul_one]

/-- Infinite-horizon product probability measure `ℙ^{θ_p}` over observation trajectories. -/
noncomputable def obsMeasure [Fintype ι] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (θ_p : Θ) : Measure (ℕ → ∀ i : ι, O i) :=
  Measure.infinitePi (fun _ : ℕ ↦ M.stepMeasure θ_p)

theorem obsMeasure_def [Fintype ι] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (θ_p : Θ) :
    M.obsMeasure θ_p = Measure.infinitePi (fun _ : ℕ ↦ M.stepMeasure θ_p) := by rfl

instance instIsProbabilityMeasureObsMeasure [Fintype ι] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (θ_p : Θ) : IsProbabilityMeasure (M.obsMeasure θ_p) := by
  rw [obsMeasure_def]
  infer_instance

end ObservationModel

export ObservationModel (subsetLikelihood jointLikelihood subsetPMF jointPMF
  subsetMeasure stepMeasure obsMeasure)

/-! ### 2. Bayesian Belief Update Rule (Section 2, Equation (1) `\label{eq:bayes_full}`) -/

/-- Uniform prior distribution `μ₀(θ) = 1 / |Θ|` over a finite hypothesis space `Θ`. -/
noncomputable def uniformPrior (Θ : Type*) [Fintype Θ] : Θ → ℝ :=
  fun _ ↦ 1 / (Fintype.card Θ : ℝ)

theorem uniformPrior_def (Θ : Type*) [Fintype Θ] :
    uniformPrior Θ = fun _ ↦ 1 / (Fintype.card Θ : ℝ) := by rfl

@[simp]
theorem uniformPrior_apply (Θ : Type*) [Fintype Θ] (θ : Θ) :
    uniformPrior Θ θ = 1 / (Fintype.card Θ : ℝ) := by rfl

theorem uniformPrior_pos {Θ : Type*} [Fintype Θ] [Nonempty Θ] (θ : Θ) :
    0 < uniformPrior Θ θ := by rw [uniformPrior_apply]; positivity

theorem uniformPrior_nonneg {Θ : Type*} [Fintype Θ] (θ : Θ) :
    0 ≤ uniformPrior Θ θ := by rw [uniformPrior_apply]; positivity

theorem sum_uniformPrior (Θ : Type*) [Fintype Θ] [Nonempty Θ] :
    ∑ θ : Θ, uniformPrior Θ θ = 1 := by
  simp only [uniformPrior_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Posterior Bayesian belief `μ_t^I(θ)` at time step `t` given prior `μ₀`, selected source
subset `I`, and infinite observation trajectory `ω`. -/
noncomputable def bayesianBelief {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [∀ i, Fintype (O i)]
    (M : ObservationModel Θ ι O) (μ₀ : Θ → ℝ) (I : Finset ι) (t : ℕ)
    (ω : ℕ → ∀ i : ι, O i) (θ : Θ) : ℝ :=
  (μ₀ θ * ∏ j ∈ Finset.range t, M.subsetLikelihood I θ (subsetObsRestrict I (ω j))) /
    ∑ θ' : Θ, μ₀ θ' * ∏ j ∈ Finset.range t, M.subsetLikelihood I θ' (subsetObsRestrict I (ω j))

theorem bayesianBelief_def {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [∀ i, Fintype (O i)]
    (M : ObservationModel Θ ι O) (μ₀ : Θ → ℝ) (I : Finset ι) (t : ℕ)
    (ω : ℕ → ∀ i : ι, O i) :
    bayesianBelief M μ₀ I t ω = fun θ ↦
      (μ₀ θ * ∏ j ∈ Finset.range t, M.subsetLikelihood I θ (subsetObsRestrict I (ω j))) /
        ∑ θ' : Θ,
          μ₀ θ' * ∏ j ∈ Finset.range t, M.subsetLikelihood I θ' (subsetObsRestrict I (ω j)) := by
  rfl

@[simp]
theorem bayesianBelief_apply {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [∀ i, Fintype (O i)]
    (M : ObservationModel Θ ι O) (μ₀ : Θ → ℝ) (I : Finset ι) (t : ℕ)
    (ω : ℕ → ∀ i : ι, O i) (θ : Θ) :
    bayesianBelief M μ₀ I t ω θ =
      (μ₀ θ * ∏ j ∈ Finset.range t, M.subsetLikelihood I θ (subsetObsRestrict I (ω j))) /
        ∑ θ' : Θ,
          μ₀ θ' * ∏ j ∈ Finset.range t, M.subsetLikelihood I θ' (subsetObsRestrict I (ω j)) := by
  rfl

/-- At `t = 0`, the Bayesian belief coincides with any normalized prior `μ₀`. -/
theorem bayesianBelief_zero {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [∀ i, Fintype (O i)]
    (M : ObservationModel Θ ι O) {μ₀ : Θ → ℝ} (hμ : ∑ θ' : Θ, μ₀ θ' = 1) (I : Finset ι)
    (ω : ℕ → ∀ i : ι, O i) (θ : Θ) : bayesianBelief M μ₀ I 0 ω θ = μ₀ θ := by simp [hμ]

/-- Full-history Bayesian update formula at step `t + 1` over indices `0, ..., t`. -/
theorem bayesianBelief_succ_eq_bayes_full {Θ ι : Type*} {O : ι → Type*} [Fintype Θ]
    [∀ i, Fintype (O i)] (M : ObservationModel Θ ι O) (μ₀ : Θ → ℝ) (I : Finset ι) (t : ℕ)
    (ω : ℕ → ∀ i : ι, O i) (θ : Θ) :
    bayesianBelief M μ₀ I (t + 1) ω θ =
      (μ₀ θ * ∏ j ∈ Finset.range (t + 1), M.subsetLikelihood I θ (subsetObsRestrict I (ω j))) /
        ∑ θ_i : Θ,
          μ₀ θ_i *
            ∏ j ∈ Finset.range (t + 1), M.subsetLikelihood I θ_i (subsetObsRestrict I (ω j)) := by
  rfl

theorem bayesianBelief_denom_pos {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [∀ i, Fintype (O i)]
    (M : ObservationModel Θ ι O) {μ₀ : Θ → ℝ} (hμ_nonneg : ∀ θ', 0 ≤ μ₀ θ')
    (hμ_pos : ∃ θ', 0 < μ₀ θ') (I : Finset ι) (t : ℕ) (ω : ℕ → ∀ i : ι, O i) :
    0 < ∑ θ' : Θ,
      μ₀ θ' * ∏ j ∈ Finset.range t, M.subsetLikelihood I θ' (subsetObsRestrict I (ω j)) := by
  obtain ⟨θ₀, hθ₀⟩ := hμ_pos
  refine Finset.sum_pos' (fun θ' _ ↦ mul_nonneg (hμ_nonneg θ')
    (Finset.prod_nonneg fun j _ ↦ M.subsetLikelihood_nonneg I θ' _)) ⟨θ₀, Finset.mem_univ θ₀, ?_⟩
  exact mul_pos hθ₀ (Finset.prod_pos fun j _ ↦ M.subsetLikelihood_pos I θ₀ _)

theorem bayesianBelief_nonneg {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [∀ i, Fintype (O i)]
    (M : ObservationModel Θ ι O) {μ₀ : Θ → ℝ} (hμ_nonneg : ∀ θ', 0 ≤ μ₀ θ') (I : Finset ι)
    (t : ℕ) (ω : ℕ → ∀ i : ι, O i) (θ : Θ) : 0 ≤ bayesianBelief M μ₀ I t ω θ := by
  rw [bayesianBelief_apply]
  refine div_nonneg
    (mul_nonneg (hμ_nonneg θ) (Finset.prod_nonneg fun j _ ↦ M.subsetLikelihood_nonneg I θ _))
    (Finset.sum_nonneg fun θ' _ ↦
      mul_nonneg (hμ_nonneg θ') (Finset.prod_nonneg fun j _ ↦ M.subsetLikelihood_nonneg I θ' _))

theorem sum_bayesianBelief {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [∀ i, Fintype (O i)]
    (M : ObservationModel Θ ι O) {μ₀ : Θ → ℝ} (hμ_nonneg : ∀ θ', 0 ≤ μ₀ θ')
    (hμ_pos : ∃ θ', 0 < μ₀ θ') (I : Finset ι) (t : ℕ) (ω : ℕ → ∀ i : ι, O i) :
    ∑ θ : Θ, bayesianBelief M μ₀ I t ω θ = 1 := by
  simp only [bayesianBelief_apply, ← Finset.sum_div]
  exact div_self (bayesianBelief_denom_pos M hμ_nonneg hμ_pos I t ω).ne'

/-- Single-step recursive Bayesian belief update from step `t` to `t + 1`. -/
theorem bayesianBelief_succ_rec {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [∀ i, Fintype (O i)]
    (M : ObservationModel Θ ι O) {μ₀ : Θ → ℝ} (hμ_nonneg : ∀ θ', 0 ≤ μ₀ θ')
    (hμ_pos : ∃ θ', 0 < μ₀ θ') (I : Finset ι) (t : ℕ) (ω : ℕ → ∀ i : ι, O i) (θ : Θ) :
    bayesianBelief M μ₀ I (t + 1) ω θ =
      (bayesianBelief M μ₀ I t ω θ * M.subsetLikelihood I θ (subsetObsRestrict I (ω t))) /
        ∑ θ' : Θ,
          bayesianBelief M μ₀ I t ω θ' * M.subsetLikelihood I θ' (subsetObsRestrict I (ω t)) := by
  have hden : (∑ θ' : Θ,
      μ₀ θ' * ∏ j ∈ Finset.range t, M.subsetLikelihood I θ' (subsetObsRestrict I (ω j))) ≠ 0 :=
    (bayesianBelief_denom_pos M hμ_nonneg hμ_pos I t ω).ne'
  simp only [bayesianBelief_apply, Finset.prod_range_succ, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ hden]
  congr 1 <;> ring_nf

/-! ### 3. Observationally Equivalent Hypothesis Sets (Definition 1 & Equations (3)–(4)) -/

namespace ObservationModel

variable {Θ ι : Type*} {O : ι → Type*} [∀ i, Fintype (O i)]

/-- Observationally equivalent set `F_θ(I)` of hypotheses having zero Kullback–Leibler divergence
from `θ` with respect to joint observations on `I`. -/
noncomputable def obsEquivSet [Fintype Θ] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (θ : Θ) (I : Finset ι) : Finset Θ :=
  let _ : DecidablePred fun θ_i : Θ ↦
    InformationTheory.klDiv (M.subsetMeasure I θ_i) (M.subsetMeasure I θ) = 0 :=
    Classical.decPred _
  Finset.univ.filter fun θ_i ↦
    InformationTheory.klDiv (M.subsetMeasure I θ_i) (M.subsetMeasure I θ) = 0

theorem obsEquivSet_def [Fintype Θ] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (θ : Θ) (I : Finset ι) :
    M.obsEquivSet θ I =
      @Finset.filter Θ
        (fun θ_i ↦ InformationTheory.klDiv (M.subsetMeasure I θ_i) (M.subsetMeasure I θ) = 0)
        (Classical.decPred _) Finset.univ := by rfl

@[simp]
theorem mem_obsEquivSet_iff [Fintype Θ] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (θ θ_i : Θ) (I : Finset ι) :
    θ_i ∈ M.obsEquivSet θ I ↔
      InformationTheory.klDiv (M.subsetMeasure I θ_i) (M.subsetMeasure I θ) = 0 := by
  rw [obsEquivSet_def, @Finset.mem_filter]
  simp

theorem self_mem_obsEquivSet [Fintype Θ] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (θ : Θ) (I : Finset ι) : θ ∈ M.obsEquivSet θ I := by
  rw [mem_obsEquivSet_iff]
  exact InformationTheory.klDiv_self (M.subsetMeasure I θ)

theorem obsEquivSet_nonempty [Fintype Θ] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (θ : Θ) (I : Finset ι) : (M.obsEquivSet θ I).Nonempty :=
  ⟨θ, M.self_mem_obsEquivSet θ I⟩

@[simp]
theorem obsEquivSet_empty [Fintype Θ] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (θ : Θ) : M.obsEquivSet θ ∅ = Finset.univ := by
  ext θ_i
  simp only [mem_obsEquivSet_iff, Finset.mem_univ, iff_true]
  have hpmf : M.subsetPMF ∅ θ_i = M.subsetPMF ∅ θ := by ext o; simp
  rw [subsetMeasure_def, subsetMeasure_def, hpmf]
  exact InformationTheory.klDiv_self _

/-- Pointwise joint-likelihood characterization of `obsEquivSet`. -/
theorem mem_obsEquivSet_iff_subsetLikelihood [Fintype Θ] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) (θ θ_i : Θ)
    (I : Finset ι) :
    θ_i ∈ M.obsEquivSet θ I ↔
      ∀ o : (∀ i : I, O i), M.subsetLikelihood I θ_i o = M.subsetLikelihood I θ o := by
  rw [mem_obsEquivSet_iff, InformationTheory.klDiv_eq_zero_iff, subsetMeasure_def,
    subsetMeasure_def, PMF.toMeasure_inj, DFunLike.ext_iff]
  refine forall_congr' fun o ↦ ?_
  rw [subsetPMF_apply, subsetPMF_apply,
    ENNReal.ofReal_eq_ofReal_iff (M.subsetLikelihood_nonneg I θ_i o)
      (M.subsetLikelihood_nonneg I θ o)]

/-- Symmetry of membership in `obsEquivSet`. -/
theorem mem_obsEquivSet_comm [Fintype Θ] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) (θ₁ θ₂ : Θ)
    (I : Finset ι) : θ₁ ∈ M.obsEquivSet θ₂ I ↔ θ₂ ∈ M.obsEquivSet θ₁ I := by
  simp only [mem_obsEquivSet_iff_subsetLikelihood, eq_comm]

/-- Single-source marginal-likelihood characterization of `obsEquivSet`. -/
theorem mem_obsEquivSet_singleton_iff [Fintype Θ] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) (θ θ_i : Θ) (s : ι) :
    θ_i ∈ M.obsEquivSet θ {s} ↔ ∀ o_s : O s, M.lik s θ_i o_s = M.lik s θ o_s := by
  rw [mem_obsEquivSet_iff_subsetLikelihood]
  constructor
  · intro h o_s
    let o : ∀ i : ({s} : Finset ι), O i :=
      fun i ↦ cast (congrArg O (Finset.mem_singleton.mp i.2).symm) o_s
    have ho := h o
    rwa [M.subsetLikelihood_singleton, M.subsetLikelihood_singleton] at ho
  · intro h o
    rw [M.subsetLikelihood_singleton, M.subsetLikelihood_singleton]
    exact h _

/-- Single-source intersection characterization: `θ_i ∈ F_θ(I)` iff `θ_i ∈ F_θ({s})` for every
source `s ∈ I`. -/
theorem mem_obsEquivSet_iff_forall_mem [Fintype Θ] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) (θ θ_i : Θ)
    (I : Finset ι) : θ_i ∈ M.obsEquivSet θ I ↔ ∀ s ∈ I, θ_i ∈ M.obsEquivSet θ {s} := by
  classical
  rw [mem_obsEquivSet_iff_subsetLikelihood]
  constructor
  · intro h s hs
    rw [mem_obsEquivSet_singleton_iff]
    intro o_s
    let s₀ : I := ⟨s, hs⟩
    let extObs : (∀ j : {j : I // j ≠ s₀}, O j.1.1) → (∀ j : I, O j.1) :=
      fun r j ↦
        if hj : j = s₀ then cast (congrArg O (congrArg Subtype.val hj).symm) o_s else r ⟨j, hj⟩
    have hsum_eq : ∀ θ' : Θ,
        (∑ r : (∀ j : {j : I // j ≠ s₀}, O j.1.1), M.subsetLikelihood I θ' (extObs r)) =
          M.lik s θ' o_s := by
      intro θ'
      have hfactor : ∀ r : (∀ j : {j : I // j ≠ s₀}, O j.1.1),
          M.subsetLikelihood I θ' (extObs r) =
            M.lik s θ' o_s * ∏ j : {j : I // j ≠ s₀}, M.lik j.1.1 θ' (r j) := by
        intro r
        rw [subsetLikelihood_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
        congr 1
        · simp [extObs, s₀]
        · refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h' ↦ Subtype.ext_iff.mp h')
            (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
            fun j hj ↦ by simp [extObs, (Finset.mem_erase.mp hj).1]
      simp only [hfactor, ← Finset.mul_sum]
      rw [← Fintype.prod_sum, Finset.prod_eq_one fun j _ ↦ M.sum_lik_eq_one j.1.1 θ', mul_one]
    rw [← hsum_eq θ_i, ← hsum_eq θ]
    exact Finset.sum_congr rfl fun r _ ↦ h (extObs r)
  · intro h o
    simp only [subsetLikelihood_apply]
    exact Finset.prod_congr rfl fun i _ ↦
      (M.mem_obsEquivSet_singleton_iff θ θ_i i.1).mp (h i.1 i.2) (o i)

/-- Lattice-infimum formulation of the intersection law `F_θ(I) = ⋂_{s ∈ I} F_θ(s)`. -/
theorem obsEquivSet_eq_inf [Fintype Θ] [DecidableEq Θ] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) (θ : Θ)
    (I : Finset ι) : M.obsEquivSet θ I = I.inf fun s ↦ M.obsEquivSet θ {s} := by
  ext θ_i
  rw [mem_obsEquivSet_iff_forall_mem, Finset.mem_inf]

theorem obsEquivSet_union [Fintype Θ] [DecidableEq Θ] [DecidableEq ι]
    [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (θ : Θ) (I₁ I₂ : Finset ι) :
    M.obsEquivSet θ (I₁ ∪ I₂) = M.obsEquivSet θ I₁ ∩ M.obsEquivSet θ I₂ := by
  ext θ_i
  rw [Finset.mem_inter, mem_obsEquivSet_iff_forall_mem, mem_obsEquivSet_iff_forall_mem,
    mem_obsEquivSet_iff_forall_mem]
  simp only [Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun s hs ↦ h s (Or.inl hs), fun s hs ↦ h s (Or.inr hs)⟩,
    fun ⟨h₁, h₂⟩ s hs ↦ hs.elim (h₁ s) (h₂ s)⟩

theorem obsEquivSet_insert [Fintype Θ] [DecidableEq Θ] [DecidableEq ι]
    [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (θ : Θ) (s : ι) (I : Finset ι) :
    M.obsEquivSet θ (insert s I) = M.obsEquivSet θ {s} ∩ M.obsEquivSet θ I := by
  rw [← Finset.singleton_union, obsEquivSet_union]

theorem obsEquivSet_antitone [Fintype Θ] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) (θ : Θ)
    {I₁ I₂ : Finset ι} (hsub : I₁ ⊆ I₂) :
    M.obsEquivSet θ I₂ ⊆ M.obsEquivSet θ I₁ := by
  intro θ_i hθ
  rw [mem_obsEquivSet_iff_forall_mem] at hθ ⊢
  exact fun s hs ↦ hθ s (hsub hs)

end ObservationModel

export ObservationModel (obsEquivSet)

/-! ### 4. Misclassification Penalty Matrices & Assumption 2 -/

/-- Row-stochastic misclassification penalty matrix `Xi` with entries in `[0, 1]` and zero
diagonal entries. -/
def IsPenaltyMatrix {Θ : Type*} [Fintype Θ] (Xi : Matrix Θ Θ ℝ) : Prop :=
  (∀ i j, 0 ≤ Xi i j ∧ Xi i j ≤ 1) ∧ (∀ i, ∑ j : Θ, Xi i j = 1) ∧ (∀ i, Xi i i = 0)

theorem isPenaltyMatrix_def {Θ : Type*} [Fintype Θ] (Xi : Matrix Θ Θ ℝ) :
    IsPenaltyMatrix Xi =
      ((∀ i j, 0 ≤ Xi i j ∧ Xi i j ≤ 1) ∧ (∀ i, ∑ j : Θ, Xi i j = 1) ∧ (∀ i, Xi i i = 0)) := by
  rfl

@[simp]
theorem isPenaltyMatrix_iff {Θ : Type*} [Fintype Θ] (Xi : Matrix Θ Θ ℝ) :
    IsPenaltyMatrix Xi ↔
      (∀ i j, 0 ≤ Xi i j ∧ Xi i j ≤ 1) ∧ (∀ i, ∑ j : Θ, Xi i j = 1) ∧ (∀ i, Xi i i = 0) := by
  rfl

namespace IsPenaltyMatrix

variable {Θ : Type*} [Fintype Θ] {Xi : Matrix Θ Θ ℝ}

theorem entry_nonneg (hXi : IsPenaltyMatrix Xi) (i j : Θ) : 0 ≤ Xi i j := (hXi.1 i j).1

theorem entry_le_one (hXi : IsPenaltyMatrix Xi) (i j : Θ) : Xi i j ≤ 1 := (hXi.1 i j).2

theorem row_sum_eq_one (hXi : IsPenaltyMatrix Xi) (i : Θ) : ∑ j : Θ, Xi i j = 1 := hXi.2.1 i

theorem diag_eq_zero (hXi : IsPenaltyMatrix Xi) (i : Θ) : Xi i i = 0 := hXi.2.2 i

/-- Any nonempty hypothesis space admitting a row-stochastic zero-diagonal penalty matrix has at
least two distinct hypotheses. -/
theorem nontrivial [Nonempty Θ] (hXi : IsPenaltyMatrix Xi) : Nontrivial Θ := by
  obtain ⟨θ⟩ := ‹Nonempty Θ›
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hsum := hXi.row_sum_eq_one θ
  rw [Fintype.sum_subsingleton _ θ, hXi.diag_eq_zero θ] at hsum
  norm_num at hsum

end IsPenaltyMatrix

/-- Pairwise distinctness of misclassification penalties within every row of `Xi`. -/
def HasUniquePenalties {Θ : Type*} (Xi : Matrix Θ Θ ℝ) : Prop :=
  ∀ p i j : Θ, i ≠ j → Xi p i ≠ Xi p j

theorem hasUniquePenalties_def {Θ : Type*} (Xi : Matrix Θ Θ ℝ) :
    HasUniquePenalties Xi = ∀ p i j : Θ, i ≠ j → Xi p i ≠ Xi p j := by rfl

@[simp]
theorem hasUniquePenalties_iff {Θ : Type*} (Xi : Matrix Θ Θ ℝ) :
    HasUniquePenalties Xi ↔ ∀ p i j : Θ, i ≠ j → Xi p i ≠ Xi p j := by rfl

/-! ### 5. Problem 1: R-MPIS Formulations and Equivalence -/

section Subsets

/-- Family of admissible adversarial removal subsets `I' ⊆ I` of cardinality at most `A`. -/
def attackSubsets {ι : Type*} (A : ℕ) (I : Finset ι) : Finset (Finset ι) :=
  I.powerset.filter fun I' ↦ I'.card ≤ A

theorem attackSubsets_def {ι : Type*} (A : ℕ) (I : Finset ι) :
    attackSubsets A I = I.powerset.filter fun I' ↦ I'.card ≤ A := by rfl

@[simp]
theorem mem_attackSubsets_iff {ι : Type*} {A : ℕ} {I I' : Finset ι} :
    I' ∈ attackSubsets A I ↔ I' ⊆ I ∧ I'.card ≤ A := by
  rw [attackSubsets_def, Finset.mem_filter, Finset.mem_powerset]

theorem empty_mem_attackSubsets {ι : Type*} (A : ℕ) (I : Finset ι) : ∅ ∈ attackSubsets A I := by
  simp

theorem attackSubsets_nonempty {ι : Type*} (A : ℕ) (I : Finset ι) :
    (attackSubsets A I).Nonempty := ⟨∅, empty_mem_attackSubsets A I⟩

/-- Family of budget-feasible selected source subsets `I ⊆ D` of cardinality at most `K`. -/
def budgetSubsets {ι : Type*} (K : ℕ) (D : Finset ι) : Finset (Finset ι) :=
  D.powerset.filter fun I ↦ I.card ≤ K

theorem budgetSubsets_def {ι : Type*} (K : ℕ) (D : Finset ι) :
    budgetSubsets K D = D.powerset.filter fun I ↦ I.card ≤ K := by rfl

@[simp]
theorem mem_budgetSubsets_iff {ι : Type*} {K : ℕ} {D I : Finset ι} :
    I ∈ budgetSubsets K D ↔ I ⊆ D ∧ I.card ≤ K := by
  rw [budgetSubsets_def, Finset.mem_filter, Finset.mem_powerset]

theorem empty_mem_budgetSubsets {ι : Type*} (K : ℕ) (D : Finset ι) : ∅ ∈ budgetSubsets K D := by
  simp

theorem budgetSubsets_nonempty {ι : Type*} (K : ℕ) (D : Finset ι) :
    (budgetSubsets K D).Nonempty := ⟨∅, empty_mem_budgetSubsets K D⟩

end Subsets

section RMPIS

variable {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [∀ i, Fintype (O i)]
  [∀ i, MeasurableSpace (O i)]

/-- Maximum misclassification penalty `max_{θ_j ∈ F_{θ_p}(I)} Xi_{p, j}` for true hypothesis
`θ_p` given selected source subset `I`. -/
noncomputable def maxMisclassPenalty (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (θ_p : Θ) (I : Finset ι) : ℝ :=
  (M.obsEquivSet θ_p I).sup' (M.obsEquivSet_nonempty θ_p I) fun θ_j ↦ Xi θ_p θ_j

theorem maxMisclassPenalty_def (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    maxMisclassPenalty M Xi θ_p = fun I ↦
      (M.obsEquivSet θ_p I).sup' (M.obsEquivSet_nonempty θ_p I) fun θ_j ↦ Xi θ_p θ_j := by rfl

@[simp]
theorem maxMisclassPenalty_apply (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (θ_p : Θ)
    (I : Finset ι) :
    maxMisclassPenalty M Xi θ_p I =
      (M.obsEquivSet θ_p I).sup' (M.obsEquivSet_nonempty θ_p I) fun θ_j ↦ Xi θ_p θ_j := by rfl

theorem maxMisclassPenalty_empty (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    maxMisclassPenalty M Xi θ_p ∅ =
      Finset.univ.sup' ⟨θ_p, Finset.mem_univ θ_p⟩ fun θ_j ↦ Xi θ_p θ_j := by simp

theorem maxMisclassPenalty_nonneg (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) (I : Finset ι) :
    0 ≤ maxMisclassPenalty M Xi θ_p I := by
  have hself : Xi θ_p θ_p ≤ maxMisclassPenalty M Xi θ_p I :=
    Finset.le_sup' (fun θ_j ↦ Xi θ_p θ_j) (M.self_mem_obsEquivSet θ_p I)
  rwa [hXi.diag_eq_zero θ_p] at hself

theorem maxMisclassPenalty_le_one (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) (I : Finset ι) :
    maxMisclassPenalty M Xi θ_p I ≤ 1 := by
  rw [maxMisclassPenalty_apply]
  exact Finset.sup'_le _ _ fun θ_j _ ↦ hXi.entry_le_one θ_p θ_j

theorem maxMisclassPenalty_antitone [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (θ_p : Θ)
    {I₁ I₂ : Finset ι} (hsub : I₁ ⊆ I₂) :
    maxMisclassPenalty M Xi θ_p I₂ ≤ maxMisclassPenalty M Xi θ_p I₁ := by
  rw [maxMisclassPenalty_apply, maxMisclassPenalty_apply]
  exact Finset.sup'_mono (fun θ_j ↦ Xi θ_p θ_j) (M.obsEquivSet_antitone θ_p hsub)
    (M.obsEquivSet_nonempty θ_p I₂)

/-- Scalarized sum of maximum misclassification penalties across all hypotheses `θ_p ∈ Θ`. -/
noncomputable def rmpisPenaltySum (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (I : Finset ι) : ℝ :=
  ∑ θ_p : Θ, maxMisclassPenalty M Xi θ_p I

theorem rmpisPenaltySum_def (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) :
    rmpisPenaltySum M Xi = fun I ↦ ∑ θ_p : Θ, maxMisclassPenalty M Xi θ_p I := by rfl

@[simp]
theorem rmpisPenaltySum_apply (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (I : Finset ι) : rmpisPenaltySum M Xi I = ∑ θ_p : Θ, maxMisclassPenalty M Xi θ_p I := by rfl

/-- Per-hypothesis utility `f_{θ_p}(I) = 1 - max_{θ_j ∈ F_{θ_p}(I)} Xi_{p, j}`. -/
noncomputable def classUtility (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (θ_p : Θ)
    (I : Finset ι) : ℝ :=
  1 - maxMisclassPenalty M Xi θ_p I

theorem classUtility_def (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    classUtility M Xi θ_p = fun I ↦ 1 - maxMisclassPenalty M Xi θ_p I := by rfl

@[simp]
theorem classUtility_apply (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (θ_p : Θ)
    (I : Finset ι) : classUtility M Xi θ_p I = 1 - maxMisclassPenalty M Xi θ_p I := by rfl

theorem classUtility_empty (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    classUtility M Xi θ_p ∅ =
      1 - Finset.univ.sup' ⟨θ_p, Finset.mem_univ θ_p⟩ fun θ_j ↦ Xi θ_p θ_j := by simp

theorem classUtility_nonneg (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) (I : Finset ι) :
    0 ≤ classUtility M Xi θ_p I :=
  sub_nonneg.mpr (maxMisclassPenalty_le_one M hXi θ_p I)

theorem classUtility_le_one (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) (I : Finset ι) :
    classUtility M Xi θ_p I ≤ 1 :=
  sub_le_self 1 (maxMisclassPenalty_nonneg M hXi θ_p I)

theorem classUtility_mono [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (θ_p : Θ)
    {I₁ I₂ : Finset ι} (hsub : I₁ ⊆ I₂) :
    classUtility M Xi θ_p I₁ ≤ classUtility M Xi θ_p I₂ :=
  sub_le_sub_left (maxMisclassPenalty_antitone M Xi θ_p hsub) 1

/-- Total R-MPIS maximization objective `Λ(I) = ∑_{θ_p ∈ Θ} f_{θ_p}(I)`. -/
noncomputable def rmpisObjective (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (I : Finset ι) : ℝ :=
  ∑ θ_p : Θ, classUtility M Xi θ_p I

theorem rmpisObjective_def (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) :
    rmpisObjective M Xi = fun I ↦ ∑ θ_p : Θ, classUtility M Xi θ_p I := by rfl

@[simp]
theorem rmpisObjective_apply (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (I : Finset ι) : rmpisObjective M Xi I = ∑ θ_p : Θ, classUtility M Xi θ_p I := by rfl

theorem rmpisObjective_eq_card_sub_rmpisPenaltySum (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (I : Finset ι) :
    rmpisObjective M Xi I = (Fintype.card Θ : ℝ) - rmpisPenaltySum M Xi I := by
  simp [Finset.sum_sub_distrib]

theorem rmpisObjective_nonneg (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (I : Finset ι) : 0 ≤ rmpisObjective M Xi I :=
  Finset.sum_nonneg fun θ_p _ ↦ classUtility_nonneg M hXi θ_p I

theorem rmpisObjective_mono [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    {I₁ I₂ : Finset ι} (hsub : I₁ ⊆ I₂) :
    rmpisObjective M Xi I₁ ≤ rmpisObjective M Xi I₂ :=
  Finset.sum_le_sum fun θ_p _ ↦ classUtility_mono M Xi θ_p hsub

/-- Worst-case post-attack maximum misclassification penalty sum over removals `I' ⊆ I` with
`|I'| ≤ A`. -/
noncomputable def worstCaseMaxPenalty [DecidableEq ι] (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (A : ℕ) (I : Finset ι) : ℝ :=
  (attackSubsets A I).sup' (attackSubsets_nonempty A I) fun I' ↦ rmpisPenaltySum M Xi (I \ I')

theorem worstCaseMaxPenalty_def [DecidableEq ι] (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (A : ℕ) :
    worstCaseMaxPenalty M Xi A = fun I ↦
      (attackSubsets A I).sup' (attackSubsets_nonempty A I)
        fun I' ↦ rmpisPenaltySum M Xi (I \ I') := by rfl

@[simp]
theorem worstCaseMaxPenalty_apply [DecidableEq ι] (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (A : ℕ) (I : Finset ι) :
    worstCaseMaxPenalty M Xi A I =
      (attackSubsets A I).sup' (attackSubsets_nonempty A I)
        fun I' ↦ rmpisPenaltySum M Xi (I \ I') := by rfl

/-- Worst-case post-attack R-MPIS utility `min_{I' ⊆ I, |I'| ≤ A} Λ(I \ I')`. -/
noncomputable def worstCaseRmpisUtility [DecidableEq ι] (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (A : ℕ) (I : Finset ι) : ℝ :=
  (attackSubsets A I).inf' (attackSubsets_nonempty A I) fun I' ↦ rmpisObjective M Xi (I \ I')

theorem worstCaseRmpisUtility_def [DecidableEq ι] (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (A : ℕ) :
    worstCaseRmpisUtility M Xi A = fun I ↦
      (attackSubsets A I).inf' (attackSubsets_nonempty A I)
        fun I' ↦ rmpisObjective M Xi (I \ I') := by rfl

@[simp]
theorem worstCaseRmpisUtility_apply [DecidableEq ι] (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (A : ℕ) (I : Finset ι) :
    worstCaseRmpisUtility M Xi A I =
      (attackSubsets A I).inf' (attackSubsets_nonempty A I)
        fun I' ↦ rmpisObjective M Xi (I \ I') := by rfl

/-- Constant-shift negation identity relating worst-case R-MPIS utility and worst-case penalty. -/
theorem worstCaseRmpisUtility_eq_card_sub_worstCaseMaxPenalty [DecidableEq ι]
    (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (A : ℕ) (I : Finset ι) :
    worstCaseRmpisUtility M Xi A I =
      (Fintype.card Θ : ℝ) - worstCaseMaxPenalty M Xi A I := by
  apply le_antisymm
  · obtain ⟨I', hI', hsup⟩ :=
      Finset.exists_mem_eq_sup' (attackSubsets_nonempty A I)
        (fun J' ↦ rmpisPenaltySum M Xi (I \ J'))
    rw [worstCaseMaxPenalty_apply, hsup]
    calc worstCaseRmpisUtility M Xi A I
        ≤ rmpisObjective M Xi (I \ I') :=
          Finset.inf'_le (fun J' ↦ rmpisObjective M Xi (I \ J')) hI'
      _ = (Fintype.card Θ : ℝ) - rmpisPenaltySum M Xi (I \ I') :=
          rmpisObjective_eq_card_sub_rmpisPenaltySum M Xi (I \ I')
  · rw [worstCaseRmpisUtility_apply]
    refine Finset.le_inf' (attackSubsets_nonempty A I) _ fun I' hI' ↦ ?_
    rw [rmpisObjective_eq_card_sub_rmpisPenaltySum M Xi (I \ I'), worstCaseMaxPenalty_apply]
    exact sub_le_sub_left (Finset.le_sup' (fun J' ↦ rmpisPenaltySum M Xi (I \ J')) hI') _

/-- Optimality of `I` for the min-max R-MPIS penalty problem over `{I ⊆ D | |I| ≤ K}`. -/
def IsRmpisMinMaxOpt [DecidableEq ι] (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) (I : Finset ι) : Prop :=
  I ∈ budgetSubsets K D ∧
    ∀ J ∈ budgetSubsets K D, worstCaseMaxPenalty M Xi A I ≤ worstCaseMaxPenalty M Xi A J

theorem isRmpisMinMaxOpt_def [DecidableEq ι] (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) :
    IsRmpisMinMaxOpt M Xi D K A = fun I ↦
      I ∈ budgetSubsets K D ∧
        ∀ J ∈ budgetSubsets K D,
          worstCaseMaxPenalty M Xi A I ≤ worstCaseMaxPenalty M Xi A J := by rfl

@[simp]
theorem isRmpisMinMaxOpt_iff [DecidableEq ι] (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) (I : Finset ι) :
    IsRmpisMinMaxOpt M Xi D K A I ↔
      I ∈ budgetSubsets K D ∧
        ∀ J ∈ budgetSubsets K D,
          worstCaseMaxPenalty M Xi A I ≤ worstCaseMaxPenalty M Xi A J := by rfl

/-- Optimality of `I` for the max-min R-MPIS utility problem over `{I ⊆ D | |I| ≤ K}`. -/
def IsRmpisMaxMinOpt [DecidableEq ι] (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) (I : Finset ι) : Prop :=
  I ∈ budgetSubsets K D ∧
    ∀ J ∈ budgetSubsets K D, worstCaseRmpisUtility M Xi A J ≤ worstCaseRmpisUtility M Xi A I

theorem isRmpisMaxMinOpt_def [DecidableEq ι] (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) :
    IsRmpisMaxMinOpt M Xi D K A = fun I ↦
      I ∈ budgetSubsets K D ∧
        ∀ J ∈ budgetSubsets K D,
          worstCaseRmpisUtility M Xi A J ≤ worstCaseRmpisUtility M Xi A I := by rfl

@[simp]
theorem isRmpisMaxMinOpt_iff [DecidableEq ι] (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) (I : Finset ι) :
    IsRmpisMaxMinOpt M Xi D K A I ↔
      I ∈ budgetSubsets K D ∧
        ∀ J ∈ budgetSubsets K D,
          worstCaseRmpisUtility M Xi A J ≤ worstCaseRmpisUtility M Xi A I := by rfl

/-- Equivalence of outer-level optimizers between the min-max and max-min R-MPIS formulations. -/
theorem isRmpisMinMaxOpt_iff_isRmpisMaxMinOpt [DecidableEq ι] (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (D : Finset ι) (K A : ℕ) (I : Finset ι) :
    IsRmpisMinMaxOpt M Xi D K A I ↔ IsRmpisMaxMinOpt M Xi D K A I := by
  simp only [isRmpisMinMaxOpt_iff, isRmpisMaxMinOpt_iff,
    worstCaseRmpisUtility_eq_card_sub_worstCaseMaxPenalty, sub_le_sub_iff_left]

/-- Equivalence of inner-level worst-case attack optimizers `I' ⊆ I` (`|I'| ≤ A`) between
maximizing R-MPIS penalty and minimizing R-MPIS utility. -/
theorem rmpisAttack_max_iff_min [DecidableEq ι] (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (A : ℕ) (I I' : Finset ι) :
    (I' ∈ attackSubsets A I ∧
        ∀ J' ∈ attackSubsets A I,
          rmpisPenaltySum M Xi (I \ J') ≤ rmpisPenaltySum M Xi (I \ I')) ↔
      (I' ∈ attackSubsets A I ∧
        ∀ J' ∈ attackSubsets A I,
          rmpisObjective M Xi (I \ I') ≤ rmpisObjective M Xi (I \ J')) := by
  simp only [rmpisObjective_eq_card_sub_rmpisPenaltySum, sub_le_sub_iff_left]

end RMPIS

/-! ### 6. Section 4 & Problem 2: Surrogate Metric and M-RMPIS -/

section MRMPIS

variable {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [∀ i, Fintype (O i)]
  [∀ i, MeasurableSpace (O i)]

/-- Total misclassification penalty `ρ_{θ_p}(I) = ∑_{θ_i ∈ F_{θ_p}(I)} Xi_{p, i}` for true
hypothesis `θ_p` given selected source subset `I`. -/
noncomputable def totalPenalty (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (θ_p : Θ)
    (I : Finset ι) : ℝ :=
  ∑ θ_i ∈ M.obsEquivSet θ_p I, Xi θ_p θ_i

theorem totalPenalty_def (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    totalPenalty M Xi θ_p = fun I ↦ ∑ θ_i ∈ M.obsEquivSet θ_p I, Xi θ_p θ_i := by rfl

@[simp]
theorem totalPenalty_apply (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (θ_p : Θ)
    (I : Finset ι) : totalPenalty M Xi θ_p I = ∑ θ_i ∈ M.obsEquivSet θ_p I, Xi θ_p θ_i := by rfl

theorem totalPenalty_empty (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) : totalPenalty M Xi θ_p ∅ = 1 := by
  rw [totalPenalty_apply, M.obsEquivSet_empty, hXi.row_sum_eq_one θ_p]

theorem totalPenalty_nonneg (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) (I : Finset ι) : 0 ≤ totalPenalty M Xi θ_p I :=
  Finset.sum_nonneg fun θ_i _ ↦ hXi.entry_nonneg θ_p θ_i

theorem totalPenalty_le_one (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) (I : Finset ι) : totalPenalty M Xi θ_p I ≤ 1 := by
  rw [totalPenalty_apply, ← hXi.row_sum_eq_one θ_p]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun θ_i _ _ ↦ hXi.entry_nonneg θ_p θ_i

theorem totalPenalty_antitone [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) {I₁ I₂ : Finset ι} (hsub : I₁ ⊆ I₂) :
    totalPenalty M Xi θ_p I₂ ≤ totalPenalty M Xi θ_p I₁ :=
  Finset.sum_le_sum_of_subset_of_nonneg (M.obsEquivSet_antitone θ_p hsub)
    fun θ_i _ _ ↦ hXi.entry_nonneg θ_p θ_i

/-- Scalarized sum of total misclassification penalties across all hypotheses `θ_p ∈ Θ`. -/
noncomputable def mrmpisPenaltySum (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (I : Finset ι) : ℝ :=
  ∑ θ_p : Θ, totalPenalty M Xi θ_p I

theorem mrmpisPenaltySum_def (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) :
    mrmpisPenaltySum M Xi = fun I ↦ ∑ θ_p : Θ, totalPenalty M Xi θ_p I := by rfl

@[simp]
theorem mrmpisPenaltySum_apply (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (I : Finset ι) : mrmpisPenaltySum M Xi I = ∑ θ_p : Θ, totalPenalty M Xi θ_p I := by rfl

/-- Per-hypothesis surrogate utility `g_{θ_p}(I) = 1 - ρ_{θ_p}(I)`. -/
noncomputable def surrogateClassUtility (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (θ_p : Θ) (I : Finset ι) : ℝ :=
  1 - totalPenalty M Xi θ_p I

theorem surrogateClassUtility_def (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    surrogateClassUtility M Xi θ_p = fun I ↦ 1 - totalPenalty M Xi θ_p I := by rfl

@[simp]
theorem surrogateClassUtility_apply (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (θ_p : Θ) (I : Finset ι) : surrogateClassUtility M Xi θ_p I = 1 - totalPenalty M Xi θ_p I := by
  rfl

theorem surrogateClassUtility_empty (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) : surrogateClassUtility M Xi θ_p ∅ = 0 := by
  rw [surrogateClassUtility_apply, totalPenalty_empty M hXi θ_p, sub_self]

/-- Complement-sum representation `g_{θ_p}(I) = ∑_{θ_i ∉ F_{θ_p}(I)} Xi_{p, i}` for any
row-stochastic penalty matrix `Xi`. -/
theorem surrogateClassUtility_eq_sum_compl [DecidableEq Θ] (M : ObservationModel Θ ι O)
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) (I : Finset ι) :
    surrogateClassUtility M Xi θ_p I =
      ∑ θ_i ∈ Finset.univ \ M.obsEquivSet θ_p I, Xi θ_p θ_i := by
  rw [surrogateClassUtility_apply, totalPenalty_apply, ← hXi.row_sum_eq_one θ_p,
    ← Finset.sum_sdiff (Finset.subset_univ (M.obsEquivSet θ_p I)), add_sub_cancel_right]

theorem surrogateClassUtility_nonneg (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) (I : Finset ι) :
    0 ≤ surrogateClassUtility M Xi θ_p I :=
  sub_nonneg.mpr (totalPenalty_le_one M hXi θ_p I)

theorem surrogateClassUtility_le_one (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) (I : Finset ι) :
    surrogateClassUtility M Xi θ_p I ≤ 1 :=
  sub_le_self 1 (totalPenalty_nonneg M hXi θ_p I)

theorem surrogateClassUtility_mono [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) {I₁ I₂ : Finset ι} (hsub : I₁ ⊆ I₂) :
    surrogateClassUtility M Xi θ_p I₁ ≤ surrogateClassUtility M Xi θ_p I₂ :=
  sub_le_sub_left (totalPenalty_antitone M hXi θ_p hsub) 1

/-- Total M-RMPIS surrogate maximization objective `Γ(I) = ∑_{θ_p ∈ Θ} g_{θ_p}(I)`. -/
noncomputable def mrmpisObjective (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (I : Finset ι) : ℝ :=
  ∑ θ_p : Θ, surrogateClassUtility M Xi θ_p I

theorem mrmpisObjective_def (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) :
    mrmpisObjective M Xi = fun I ↦ ∑ θ_p : Θ, surrogateClassUtility M Xi θ_p I := by rfl

@[simp]
theorem mrmpisObjective_apply (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (I : Finset ι) : mrmpisObjective M Xi I = ∑ θ_p : Θ, surrogateClassUtility M Xi θ_p I := by
  rfl

theorem mrmpisObjective_empty (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) : mrmpisObjective M Xi ∅ = 0 := by
  rw [mrmpisObjective_apply]
  exact Finset.sum_eq_zero fun θ_p _ ↦ surrogateClassUtility_empty M hXi θ_p

theorem mrmpisObjective_eq_card_sub_mrmpisPenaltySum (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (I : Finset ι) :
    mrmpisObjective M Xi I = (Fintype.card Θ : ℝ) - mrmpisPenaltySum M Xi I := by
  simp [Finset.sum_sub_distrib]

theorem mrmpisObjective_nonneg (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (I : Finset ι) : 0 ≤ mrmpisObjective M Xi I :=
  Finset.sum_nonneg fun θ_p _ ↦ surrogateClassUtility_nonneg M hXi θ_p I

theorem mrmpisObjective_mono [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) {I₁ I₂ : Finset ι} (hsub : I₁ ⊆ I₂) :
    mrmpisObjective M Xi I₁ ≤ mrmpisObjective M Xi I₂ :=
  Finset.sum_le_sum fun θ_p _ ↦ surrogateClassUtility_mono M hXi θ_p hsub

/-- Worst-case post-attack total misclassification penalty sum over removals `I' ⊆ I` with
`|I'| ≤ A`. -/
noncomputable def worstCaseTotalPenalty [DecidableEq ι] (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (A : ℕ) (I : Finset ι) : ℝ :=
  (attackSubsets A I).sup' (attackSubsets_nonempty A I) fun I' ↦ mrmpisPenaltySum M Xi (I \ I')

theorem worstCaseTotalPenalty_def [DecidableEq ι] (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (A : ℕ) :
    worstCaseTotalPenalty M Xi A = fun I ↦
      (attackSubsets A I).sup' (attackSubsets_nonempty A I)
        fun I' ↦ mrmpisPenaltySum M Xi (I \ I') := by rfl

@[simp]
theorem worstCaseTotalPenalty_apply [DecidableEq ι] (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (A : ℕ) (I : Finset ι) :
    worstCaseTotalPenalty M Xi A I =
      (attackSubsets A I).sup' (attackSubsets_nonempty A I)
        fun I' ↦ mrmpisPenaltySum M Xi (I \ I') := by rfl

/-- Worst-case post-attack M-RMPIS surrogate utility `min_{I' ⊆ I, |I'| ≤ A} Γ(I \ I')`. -/
noncomputable def worstCaseMrmpisUtility [DecidableEq ι] (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (A : ℕ) (I : Finset ι) : ℝ :=
  (attackSubsets A I).inf' (attackSubsets_nonempty A I) fun I' ↦ mrmpisObjective M Xi (I \ I')

theorem worstCaseMrmpisUtility_def [DecidableEq ι] (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (A : ℕ) :
    worstCaseMrmpisUtility M Xi A = fun I ↦
      (attackSubsets A I).inf' (attackSubsets_nonempty A I)
        fun I' ↦ mrmpisObjective M Xi (I \ I') := by rfl

@[simp]
theorem worstCaseMrmpisUtility_apply [DecidableEq ι] (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (A : ℕ) (I : Finset ι) :
    worstCaseMrmpisUtility M Xi A I =
      (attackSubsets A I).inf' (attackSubsets_nonempty A I)
        fun I' ↦ mrmpisObjective M Xi (I \ I') := by rfl

/-- Constant-shift negation identity relating worst-case M-RMPIS utility and worst-case total
penalty. -/
theorem worstCaseMrmpisUtility_eq_card_sub_worstCaseTotalPenalty [DecidableEq ι]
    (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (A : ℕ) (I : Finset ι) :
    worstCaseMrmpisUtility M Xi A I =
      (Fintype.card Θ : ℝ) - worstCaseTotalPenalty M Xi A I := by
  apply le_antisymm
  · obtain ⟨I', hI', hsup⟩ :=
      Finset.exists_mem_eq_sup' (attackSubsets_nonempty A I)
        (fun J' ↦ mrmpisPenaltySum M Xi (I \ J'))
    rw [worstCaseTotalPenalty_apply, hsup]
    calc worstCaseMrmpisUtility M Xi A I
        ≤ mrmpisObjective M Xi (I \ I') :=
          Finset.inf'_le (fun J' ↦ mrmpisObjective M Xi (I \ J')) hI'
      _ = (Fintype.card Θ : ℝ) - mrmpisPenaltySum M Xi (I \ I') :=
          mrmpisObjective_eq_card_sub_mrmpisPenaltySum M Xi (I \ I')
  · rw [worstCaseMrmpisUtility_apply]
    refine Finset.le_inf' (attackSubsets_nonempty A I) _ fun I' hI' ↦ ?_
    rw [mrmpisObjective_eq_card_sub_mrmpisPenaltySum M Xi (I \ I'), worstCaseTotalPenalty_apply]
    exact sub_le_sub_left (Finset.le_sup' (fun J' ↦ mrmpisPenaltySum M Xi (I \ J')) hI') _

/-- Optimality of `I` for the min-max M-RMPIS total-penalty problem over `{I ⊆ D | |I| ≤ K}`. -/
def IsMrmpisMinMaxOpt [DecidableEq ι] (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) (I : Finset ι) : Prop :=
  I ∈ budgetSubsets K D ∧
    ∀ J ∈ budgetSubsets K D, worstCaseTotalPenalty M Xi A I ≤ worstCaseTotalPenalty M Xi A J

theorem isMrmpisMinMaxOpt_def [DecidableEq ι] (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) :
    IsMrmpisMinMaxOpt M Xi D K A = fun I ↦
      I ∈ budgetSubsets K D ∧
        ∀ J ∈ budgetSubsets K D,
          worstCaseTotalPenalty M Xi A I ≤ worstCaseTotalPenalty M Xi A J := by rfl

@[simp]
theorem isMrmpisMinMaxOpt_iff [DecidableEq ι] (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) (I : Finset ι) :
    IsMrmpisMinMaxOpt M Xi D K A I ↔
      I ∈ budgetSubsets K D ∧
        ∀ J ∈ budgetSubsets K D,
          worstCaseTotalPenalty M Xi A I ≤ worstCaseTotalPenalty M Xi A J := by rfl

/-- Optimality of `I` for the max-min M-RMPIS surrogate-utility problem over `{I ⊆ D | |I| ≤ K}`. -/
def IsMrmpisMaxMinOpt [DecidableEq ι] (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) (I : Finset ι) : Prop :=
  I ∈ budgetSubsets K D ∧
    ∀ J ∈ budgetSubsets K D,
      worstCaseMrmpisUtility M Xi A J ≤ worstCaseMrmpisUtility M Xi A I

theorem isMrmpisMaxMinOpt_def [DecidableEq ι] (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) :
    IsMrmpisMaxMinOpt M Xi D K A = fun I ↦
      I ∈ budgetSubsets K D ∧
        ∀ J ∈ budgetSubsets K D,
          worstCaseMrmpisUtility M Xi A J ≤ worstCaseMrmpisUtility M Xi A I := by rfl

@[simp]
theorem isMrmpisMaxMinOpt_iff [DecidableEq ι] (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) (I : Finset ι) :
    IsMrmpisMaxMinOpt M Xi D K A I ↔
      I ∈ budgetSubsets K D ∧
        ∀ J ∈ budgetSubsets K D,
          worstCaseMrmpisUtility M Xi A J ≤ worstCaseMrmpisUtility M Xi A I := by rfl

/-- Equivalence of outer-level optimizers between the min-max and max-min M-RMPIS formulations. -/
theorem isMrmpisMinMaxOpt_iff_isMrmpisMaxMinOpt [DecidableEq ι] (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (D : Finset ι) (K A : ℕ) (I : Finset ι) :
    IsMrmpisMinMaxOpt M Xi D K A I ↔ IsMrmpisMaxMinOpt M Xi D K A I := by
  simp only [isMrmpisMinMaxOpt_iff, isMrmpisMaxMinOpt_iff,
    worstCaseMrmpisUtility_eq_card_sub_worstCaseTotalPenalty, sub_le_sub_iff_left]

/-- Equivalence of inner-level worst-case attack optimizers `I' ⊆ I` (`|I'| ≤ A`) between
maximizing M-RMPIS total penalty and minimizing M-RMPIS surrogate utility. -/
theorem mrmpisAttack_max_iff_min [DecidableEq ι] (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (A : ℕ) (I I' : Finset ι) :
    (I' ∈ attackSubsets A I ∧
        ∀ J' ∈ attackSubsets A I,
          mrmpisPenaltySum M Xi (I \ J') ≤ mrmpisPenaltySum M Xi (I \ I')) ↔
      (I' ∈ attackSubsets A I ∧
        ∀ J' ∈ attackSubsets A I,
          mrmpisObjective M Xi (I \ I') ≤ mrmpisObjective M Xi (I \ J')) := by
  simp only [mrmpisObjective_eq_card_sub_mrmpisPenaltySum, sub_le_sub_iff_left]

end MRMPIS

end Papers.arxiv_2502_14738
