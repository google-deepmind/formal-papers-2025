module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Mifrani, Dominikus Noll, "Linear
   programming for finite-horizon vector-valued Markov decision processes", arXiv:2502.13697,
   https://arxiv.org/abs/2502.13697v3, DOI: https://doi.org/10.61208/pjo-2025-028. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2502_13697.LPFormulation

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numerical Example: Two-Component Engineering Design Problem

This module formalizes the two-component engineering design vMDP of Section 8 of Mifrani and
Noll (`arXiv:2502.13697`), together with the exact
enumeration of all ten efficient deterministic policies for the `k₁ = k₂ = 5` instance of
Table 2 and Table 3:

- **General engineering design vMDP (`designVMDP`)**: two components (`S = 2`), two decision epochs
  (`T = 3`), bi-objective cost/log-reliability rewards (`k = 2`), deterministic swap transitions
  at epoch `1` (`p₁(j | s, a) = 1 - δ_{js}`), uniform terminal transitions (`p₂(j | s, a) = 1 / 2`),
  LP dimensions `m = 6` and `n = 2(k₁ + k₂ + 1)`, regularity via `VMDP.isRegularVMDP_iff`,
  closed-form Bochner and finite-sum `policyValue` identities, and epoch-reversal symmetry under
  balanced initial probabilities `α(0) = α(1) = 1 / 2`.
- **Concrete instance (`table2VMDP`) and exact efficient deterministic policy set
  (`table3Selectors`)**: proves `table3Selectors.card = 10` and the exact characterization
  `table2VMDP.IsEfficientPolicy (table2VMDP.detPolicy sel) ↔ sel ∈ table3Selectors`, along with
  the componentwise selection properties, exact rational cost and log-reliability values (noting
  that Table 3 of the paper displays two-decimal rounded summaries from the underlying
  floating-point sample), and reversal-pair value equalities.

## Main declarations

- `designNumActions`, `designVMDP`, `designVMDP_horizon`, `designVMDP_card_rowIdx`,
  `designVMDP_card_varIdx`, `isRegularVMDP_designVMDP`, `designVMDP_stateDistGiven_one`,
  `designVMDP_stateDistGiven_two`, `designVMDP_expectedRewardFrom_zero_eq_integral`,
  `designVMDP_expectedRewardFrom_one_eq_integral`, `designVMDP_policyValue_zero_eq_integral`,
  `designVMDP_policyValue_one_eq_integral`, `designVMDP_policyValue_zero`,
  `designVMDP_policyValue_one`, `designVMDP_policyValue_detPolicy_zero`,
  `designVMDP_policyValue_detPolicy_one`.
- `reverseDesignPolicy`, `reverseDesignSelector`, `designVMDP_policyValue_reverse`,
  `designVMDP_isEfficientPolicy_reverse_iff`.
- `table2InitDist`, `table2Cost`, `table2Rel`, `table2VMDP`, `isRegularVMDP_table2VMDP`,
  `mkTable2Selector`, `table3Selectors`, `table3Selectors_card`,
  `table2VMDP_isEfficientPolicy_detPolicy_iff`, `table2VMDP_efficient_comp1_mem`,
  `table2VMDP_efficient_comp2_mem`, `table2VMDP_policyValue_mkTable2Selector_zero`,
  `table2VMDP_policyValue_mkTable2Selector_one`, `table2VMDP_efficient_costs`,
  `table2VMDP_efficient_logReliabilities`, `table2VMDP_reversal_pairs`.

## Source correspondence

Corresponds to Section 8 (`\label{sect_numeric}`, Tables 2–3, `L1745-1873`) of
`pjo-sample_1_.tex` (`arXiv:2502.13697`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2502_13697

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ x : Fin 2, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

/-! ### Part 1: General Two-Component Engineering Design vMDP -/

/-- Action-set size function assigning `k₁` design options to component `0` and `k₂` design options
to component `1`. -/
abbrev designNumActions (k₁ k₂ : ℕ) : Fin 2 → ℕ
  | ⟨0, _⟩ => k₁
  | ⟨1, _⟩ => k₂

/-- Definitional equality for `designNumActions`. -/
theorem designNumActions_def (k₁ k₂ : ℕ) :
    designNumActions k₁ k₂ = fun s : Fin 2 ↦
      match s with
      | ⟨0, _⟩ => k₁
      | ⟨1, _⟩ => k₂ := by rfl

/-- Evaluation of `designNumActions` at component `0`. -/
theorem designNumActions_zero (k₁ k₂ : ℕ) : designNumActions k₁ k₂ 0 = k₁ := by rfl

/-- Evaluation of `designNumActions` at component `1`. -/
theorem designNumActions_one (k₁ k₂ : ℕ) : designNumActions k₁ k₂ 1 = k₂ := by rfl

/-- Two-component engineering design vMDP with `k₁`, `k₂` component design alternatives, initial
order distribution `α`, component costs `cost`, and component reliabilities `rel`. -/
noncomputable abbrev designVMDP {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h2 : 1 < k₁ ∨ 1 < k₂) (α : Fin 2 → ℝ) (hα_pos : ∀ s, 0 < α s) (hα_sum : α 0 + α 1 = 1)
    (cost : (s : Fin 2) → Fin (designNumActions k₁ k₂ s) → ℝ)
    (rel : (s : Fin 2) → Fin (designNumActions k₁ k₂ s) → ℝ) : VMDP where
  numDecisionEpochs := 2
  numDecisionEpochs_pos := by decide
  numStates := 2
  numStates_pos := by decide
  numActions := designNumActions k₁ k₂
  numActions_pos := fun s ↦ by
    induction s using fin2_cases
    · exact hk₁
    · exact hk₂
  exists_two_le_numActions := by
    rcases h2 with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  numObjectives := 2
  reward := fun _ s a i ↦ if i = 0 then -cost s a else Real.log (rel s a)
  termReward := fun _ _ ↦ 0
  transProb := fun t s _ ↦
    if t = 0 then PMF.pure (Fin.rev s) else
      PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹) (by simp [ENNReal.mul_inv_cancel])
  initDist := α
  initDist_pos := hα_pos
  sum_initDist := by simpa [Fin.sum_univ_two] using hα_sum

section DesignVMDP

variable {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h2 : 1 < k₁ ∨ 1 < k₂)
  (α : Fin 2 → ℝ) (hα_pos : ∀ s, 0 < α s) (hα_sum : α 0 + α 1 = 1)
  (cost : (s : Fin 2) → Fin (designNumActions k₁ k₂ s) → ℝ)
  (rel : (s : Fin 2) → Fin (designNumActions k₁ k₂ s) → ℝ)

private lemma fin2_eq_rev_iff (j s : Fin 2) : j = Fin.rev s ↔ j ≠ s := by
  fin_cases j <;> fin_cases s <;> decide

/-- The horizon of `designVMDP` is `T = 3`. -/
@[simp]
theorem designVMDP_horizon :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).horizon = 3 := by
  rw [VMDP.horizon_def]

/-- Total number of state-action pairs per epoch is `k₁ + k₂`. -/
@[simp]
theorem designVMDP_totalActions :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).totalActions = k₁ + k₂ := by
  rw [VMDP.totalActions_def]
  exact Fin.sum_univ_two (designNumActions k₁ k₂)

/-- The vectorized LP for `designVMDP` has `m = 6` equality constraints. -/
theorem designVMDP_card_rowIdx :
    Fintype.card (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).RowIdx = 6 := by
  rw [VMDP.card_rowIdx, designVMDP_horizon]; rfl

/-- The vectorized LP for `designVMDP` has `n = 2(k₁ + k₂ + 1)` decision variables. -/
theorem designVMDP_card_varIdx :
    Fintype.card (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).VarIdx =
      2 * (k₁ + k₂ + 1) := by
  rw [VMDP.card_varIdx, designVMDP_totalActions]
  change 2 * (k₁ + k₂) + 2 = 2 * (k₁ + k₂ + 1)
  ring

/-- Epoch-0 transition probabilities equal `1 - δ_{js}`. -/
@[simp]
theorem designVMDP_transProbReal_zero (s : Fin 2) (a : Fin (designNumActions k₁ k₂ s))
    (j : Fin 2) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).transProbReal 0 s a j =
      if j = s then 0 else 1 := by
  rw [VMDP.transProbReal_def]
  change (PMF.pure (Fin.rev s) j).toReal = _
  rw [PMF.pure_apply, fin2_eq_rev_iff]
  by_cases h : j = s <;> simp [h]

/-- Epoch-1 transition probabilities are uniformly `1 / 2`. -/
@[simp]
theorem designVMDP_transProbReal_one (s : Fin 2) (a : Fin (designNumActions k₁ k₂ s))
    (j : Fin 2) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).transProbReal 1 s a j = 1 / 2 := by
  rw [VMDP.transProbReal_def]
  change (PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹)
    (by simp [ENNReal.mul_inv_cancel]) j).toReal = 1 / 2
  rw [PMF.ofFintype_apply]
  simp

private lemma fin2_ne_rev (s : Fin 2) : s ≠ Fin.rev s := by
  fin_cases s <;> decide

/-- The two-component engineering design vMDP is regular. -/
theorem isRegularVMDP_designVMDP :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).IsRegularVMDP := by
  rw [VMDP.isRegularVMDP_iff]
  intro s t
  induction t using fin2_cases
  · refine ⟨Fin.rev s, fun a ↦ ?_⟩
    rw [designVMDP_transProbReal_zero]
    simp [fin2_ne_rev s]
  · refine ⟨0, fun a ↦ ?_⟩
    rw [designVMDP_transProbReal_one]
    norm_num

/-- Conditional state distribution at epoch `1` is the point mass on `Fin.rev s₀`, independent of
the policy `π`. -/
@[simp]
theorem designVMDP_stateDistGiven_one
    (π : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).Policy) (s₀ : Fin 2) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).stateDistGiven π s₀ 1 =
      PMF.pure (Fin.rev s₀) := by
  change (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).stateDistGiven π s₀
      (0 : Fin 2).succ = _
  have h0 : ((0 : Fin 2).castSucc : Fin 3) = 0 := rfl
  rw [VMDP.stateDistGiven_succ, h0, VMDP.stateDistGiven_zero, PMF.pure_bind]
  change (π 0 s₀).bind (fun _ ↦ PMF.pure (Fin.rev s₀)) = PMF.pure (Fin.rev s₀)
  exact PMF.bind_const (π 0 s₀) (PMF.pure (Fin.rev s₀))

/-- Conditional state distribution at terminal epoch `2` is uniform on `Fin 2`, independent of
the policy `π`. -/
@[simp]
theorem designVMDP_stateDistGiven_two
    (π : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).Policy) (s₀ : Fin 2) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).stateDistGiven π s₀ 2 =
      PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹) (by simp [ENNReal.mul_inv_cancel]) := by
  change (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).stateDistGiven π s₀
      (1 : Fin 2).succ = _
  have h1 : ((1 : Fin 2).castSucc : Fin 3) = 1 := rfl
  rw [VMDP.stateDistGiven_succ, h1, designVMDP_stateDistGiven_one, PMF.pure_bind]
  exact PMF.bind_const _ _

/-- Negative expected total cost from initial component `s₀` expressed as a Bochner expectation
over trajectories. -/
theorem designVMDP_expectedRewardFrom_zero_eq_integral
    (π : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).Policy) (s₀ : Fin 2) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).expectedRewardFrom π s₀ 0 =
      -∫ τ, (∑ t : Fin 2, cost (τ.state t.castSucc) (τ.action t))
        ∂((designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).trajMeasureGiven π s₀) := by
  let M := designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel
  rw [M.expectedRewardFrom_eq_sum, M.trajMeasureGiven_def, PMF.integral_eq_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M.trajTotalReward_def, Pi.add_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  change (M.trajPMFGiven π s₀ τ).toReal *
      ((∑ t : Fin 2, -cost (τ.state t.castSucc) (τ.action t)) + 0) = _
  rw [add_zero, Finset.sum_neg_distrib, mul_neg]

/-- Expected log product reliability from initial component `s₀` expressed as a Bochner
expectation over trajectories, assuming strictly positive component reliabilities. -/
theorem designVMDP_expectedRewardFrom_one_eq_integral
    (hrel : ∀ s a, 0 < rel s a)
    (π : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).Policy) (s₀ : Fin 2) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).expectedRewardFrom π s₀ 1 =
      ∫ τ, Real.log (∏ t : Fin 2, rel (τ.state t.castSucc) (τ.action t))
        ∂((designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).trajMeasureGiven π s₀) := by
  let M := designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel
  rw [M.expectedRewardFrom_eq_sum, M.trajMeasureGiven_def, PMF.integral_eq_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M.trajTotalReward_def, Pi.add_apply]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  congr 1
  change (∑ t : Fin 2, Real.log (rel (τ.state t.castSucc) (τ.action t))) + 0 = _
  rw [add_zero, Fin.sum_univ_two, Fin.prod_univ_two,
    Real.log_mul (hrel _ _).ne' (hrel _ _).ne']

/-- Negative expected total cost of any policy expressed as an `α`-weighted sum of Bochner
expectations over trajectories. -/
theorem designVMDP_policyValue_zero_eq_integral
    (π : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).Policy) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).policyValue π 0 =
      ∑ s₀ : Fin 2, α s₀ * (-∫ τ, (∑ t : Fin 2, cost (τ.state t.castSucc) (τ.action t))
        ∂((designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).trajMeasureGiven π s₀)) := by
  rw [VMDP.policyValue_def]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [designVMDP_expectedRewardFrom_zero_eq_integral]

/-- Expected log product reliability of any policy expressed as an `α`-weighted sum of Bochner
expectations over trajectories, assuming strictly positive component reliabilities. -/
theorem designVMDP_policyValue_one_eq_integral
    (hrel : ∀ s a, 0 < rel s a)
    (π : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).Policy) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).policyValue π 1 =
      ∑ s₀ : Fin 2, α s₀ * (∫ τ, Real.log (∏ t : Fin 2, rel (τ.state t.castSucc) (τ.action t))
        ∂((designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).trajMeasureGiven π s₀)) := by
  rw [VMDP.policyValue_def]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [designVMDP_expectedRewardFrom_one_eq_integral hk₁ hk₂ h2 α hα_pos hα_sum cost rel hrel]

private lemma designVMDP_expectedRewardFrom_apply
    (π : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).Policy) (s₀ : Fin 2) (i : Fin 2) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).expectedRewardFrom π s₀ i =
      (∑ a, (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 0 s₀ a *
          (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).reward 0 s₀ a i) +
      (∑ a, (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 1 (Fin.rev s₀) a *
          (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).reward 1 (Fin.rev s₀) a i) := by
  rw [VMDP.expectedRewardFrom_eq_sum_state_action]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    mul_zero, add_zero]
  have h0 : ((0 : Fin 2).castSucc : Fin 3) = 0 := rfl
  have h1 : ((1 : Fin 2).castSucc : Fin 3) = 1 := rfl
  rw [h0, h1, VMDP.stateDistGiven_zero, designVMDP_stateDistGiven_one]
  induction s₀ using fin2_cases <;> simp

private lemma sum_mul_neg {n : ℕ} (w f : Fin n → ℝ) :
    ∑ a : Fin n, w a * (-f a) = -(∑ a : Fin n, w a * f a) := by
  simp only [mul_neg, Finset.sum_neg_distrib]

/-- Closed-form first objective (negative expected total cost) of any policy in `designVMDP`. -/
theorem designVMDP_policyValue_zero
    (π : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).Policy) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).policyValue π 0 =
      -(α 0 * ((∑ a : Fin k₁,
            (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 0 0 a * cost 0 a) +
          ∑ a : Fin k₂,
            (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 1 1 a * cost 1 a) +
        α 1 * ((∑ a : Fin k₂,
            (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 0 1 a * cost 1 a) +
          ∑ a : Fin k₁,
            (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 1 0 a * cost 0 a)) := by
  rw [VMDP.policyValue_def]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  rw [designVMDP_expectedRewardFrom_apply, designVMDP_expectedRewardFrom_apply]
  have h1 := sum_mul_neg (fun a : Fin k₁ ↦
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 0 0 a) (cost 0)
  have h2' := sum_mul_neg (fun a : Fin k₂ ↦
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 1 1 a) (cost 1)
  have h3 := sum_mul_neg (fun a : Fin k₂ ↦
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 0 1 a) (cost 1)
  have h4 := sum_mul_neg (fun a : Fin k₁ ↦
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 1 0 a) (cost 0)
  change α 0 * ((∑ a : Fin k₁,
      (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 0 0 a * (-cost 0 a)) +
      ∑ a : Fin k₂,
      (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 1 1 a * (-cost 1 a)) +
    α 1 * ((∑ a : Fin k₂,
      (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 0 1 a * (-cost 1 a)) +
      ∑ a : Fin k₁,
      (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 1 0 a * (-cost 0 a)) = _
  rw [h1, h2', h3, h4]
  ring

/-- Closed-form second objective (expected log-reliability) of any policy in `designVMDP`. -/
theorem designVMDP_policyValue_one
    (π : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).Policy) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).policyValue π 1 =
      α 0 * ((∑ a : Fin k₁,
            (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 0 0 a *
              Real.log (rel 0 a)) +
          ∑ a : Fin k₂,
            (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 1 1 a *
              Real.log (rel 1 a)) +
        α 1 * ((∑ a : Fin k₂,
            (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 0 1 a *
              Real.log (rel 1 a)) +
          ∑ a : Fin k₁,
            (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 1 0 a *
              Real.log (rel 0 a)) := by
  rw [VMDP.policyValue_def]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  rw [designVMDP_expectedRewardFrom_apply, designVMDP_expectedRewardFrom_apply]
  rfl

private lemma sum_actionProb_detPolicy_mul
    (sel : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).DetSelector) (t s : Fin 2)
    (f : Fin (designNumActions k₁ k₂ s) → ℝ) :
    ∑ a : Fin (designNumActions k₁ k₂ s),
      (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb
        ((designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).detPolicy sel) t s a * f a =
      f (sel t s) := by
  rw [Finset.sum_eq_single (sel t s)]
  · rw [VMDP.actionProb_detPolicy]; simp
  · intro a _ ha; rw [VMDP.actionProb_detPolicy]; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Closed-form first objective (negative expected total cost) of a deterministic policy in
`designVMDP`. -/
theorem designVMDP_policyValue_detPolicy_zero
    (sel : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).DetSelector) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).policyValue
        ((designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).detPolicy sel) 0 =
      -(α 0 * (cost 0 (sel 0 0) + cost 1 (sel 1 1)) +
        α 1 * (cost 1 (sel 0 1) + cost 0 (sel 1 0))) := by
  rw [designVMDP_policyValue_zero,
    sum_actionProb_detPolicy_mul hk₁ hk₂ h2 α hα_pos hα_sum cost rel sel 0 0,
    sum_actionProb_detPolicy_mul hk₁ hk₂ h2 α hα_pos hα_sum cost rel sel 1 1,
    sum_actionProb_detPolicy_mul hk₁ hk₂ h2 α hα_pos hα_sum cost rel sel 0 1,
    sum_actionProb_detPolicy_mul hk₁ hk₂ h2 α hα_pos hα_sum cost rel sel 1 0]

/-- Closed-form second objective (expected log product reliability) of a deterministic policy in
`designVMDP`, assuming strictly positive component reliabilities. -/
theorem designVMDP_policyValue_detPolicy_one
    (hrel : ∀ s a, 0 < rel s a)
    (sel : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).DetSelector) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).policyValue
        ((designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).detPolicy sel) 1 =
      α 0 * Real.log (rel 0 (sel 0 0) * rel 1 (sel 1 1)) +
        α 1 * Real.log (rel 1 (sel 0 1) * rel 0 (sel 1 0)) := by
  rw [designVMDP_policyValue_one,
    sum_actionProb_detPolicy_mul hk₁ hk₂ h2 α hα_pos hα_sum cost rel sel 0 0,
    sum_actionProb_detPolicy_mul hk₁ hk₂ h2 α hα_pos hα_sum cost rel sel 1 1,
    sum_actionProb_detPolicy_mul hk₁ hk₂ h2 α hα_pos hα_sum cost rel sel 0 1,
    sum_actionProb_detPolicy_mul hk₁ hk₂ h2 α hα_pos hα_sum cost rel sel 1 0,
    Real.log_mul (hrel 0 (sel 0 0)).ne' (hrel 1 (sel 1 1)).ne',
    Real.log_mul (hrel 1 (sel 0 1)).ne' (hrel 0 (sel 1 0)).ne']

/-- Reversal of the two decision rules `(π₀, π₁) ↦ (π₁, π₀)` of a policy in `designVMDP`. -/
noncomputable def reverseDesignPolicy
    (π : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).Policy) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).Policy :=
  fun t ↦ π (Fin.rev t)

/-- Definitional equality for `reverseDesignPolicy`. -/
theorem reverseDesignPolicy_def
    (π : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).Policy) :
    reverseDesignPolicy hk₁ hk₂ h2 α hα_pos hα_sum cost rel π = fun t ↦ π (Fin.rev t) := by rfl

/-- Evaluation of `reverseDesignPolicy` at epoch `t`. -/
@[simp]
theorem reverseDesignPolicy_apply
    (π : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).Policy) (t : Fin 2) :
    reverseDesignPolicy hk₁ hk₂ h2 α hα_pos hα_sum cost rel π t = π (Fin.rev t) := by rfl

/-- `reverseDesignPolicy` is an involution. -/
@[simp]
theorem reverseDesignPolicy_reverse
    (π : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).Policy) :
    reverseDesignPolicy hk₁ hk₂ h2 α hα_pos hα_sum cost rel
      (reverseDesignPolicy hk₁ hk₂ h2 α hα_pos hα_sum cost rel π) = π := by
  funext t
  simp [reverseDesignPolicy_apply]

/-- Reversal of the two decision epochs of a deterministic selector in `designVMDP`. -/
noncomputable def reverseDesignSelector
    (sel : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).DetSelector) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).DetSelector :=
  fun t ↦ sel (Fin.rev t)

/-- Definitional equality for `reverseDesignSelector`. -/
theorem reverseDesignSelector_def
    (sel : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).DetSelector) :
    reverseDesignSelector hk₁ hk₂ h2 α hα_pos hα_sum cost rel sel =
      fun t ↦ sel (Fin.rev t) := by rfl

/-- Evaluation of `reverseDesignSelector` at epoch `t`. -/
@[simp]
theorem reverseDesignSelector_apply
    (sel : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).DetSelector) (t : Fin 2) :
    reverseDesignSelector hk₁ hk₂ h2 α hα_pos hα_sum cost rel sel t = sel (Fin.rev t) := by rfl

/-- Reversing a deterministic policy corresponds to reversing its action selector. -/
@[simp]
theorem reverseDesignPolicy_detPolicy
    (sel : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).DetSelector) :
    reverseDesignPolicy hk₁ hk₂ h2 α hα_pos hα_sum cost rel
        ((designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).detPolicy sel) =
      (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).detPolicy
        (reverseDesignSelector hk₁ hk₂ h2 α hα_pos hα_sum cost rel sel) := by
  funext t s
  simp [reverseDesignPolicy_apply, reverseDesignSelector_apply]

/-- Under a balanced initial component order (`α 0 = α 1`), reversing the order of the two
decision rules preserves the vector value of any policy. -/
theorem designVMDP_policyValue_reverse (hα_eq : α 0 = α 1)
    (π : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).Policy) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).policyValue
        (reverseDesignPolicy hk₁ hk₂ h2 α hα_pos hα_sum cost rel π) =
      (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).policyValue π := by
  have hrev : ∀ (t s : Fin 2)
      (a : Fin ((designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).numActions s)),
      (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb
          (reverseDesignPolicy hk₁ hk₂ h2 α hα_pos hα_sum cost rel π) t s a =
        (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π (Fin.rev t) s a :=
    fun t s a ↦ by
      rw [VMDP.actionProb_def, VMDP.actionProb_def, reverseDesignPolicy_apply]
  have h00 : ∀ a : Fin k₁, (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb
      (reverseDesignPolicy hk₁ hk₂ h2 α hα_pos hα_sum cost rel π) 0 0 a =
      (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 1 0 a := hrev 0 0
  have h11 : ∀ a : Fin k₂, (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb
      (reverseDesignPolicy hk₁ hk₂ h2 α hα_pos hα_sum cost rel π) 1 1 a =
      (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 0 1 a := hrev 1 1
  have h01 : ∀ a : Fin k₂, (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb
      (reverseDesignPolicy hk₁ hk₂ h2 α hα_pos hα_sum cost rel π) 0 1 a =
      (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 1 1 a := hrev 0 1
  have h10 : ∀ a : Fin k₁, (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb
      (reverseDesignPolicy hk₁ hk₂ h2 α hα_pos hα_sum cost rel π) 1 0 a =
      (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).actionProb π 0 0 a := hrev 1 0
  funext i
  induction i using fin2_cases
  · rw [designVMDP_policyValue_zero, designVMDP_policyValue_zero]
    simp_rw [h00, h11, h01, h10]
    rw [hα_eq]; ring
  · rw [designVMDP_policyValue_one, designVMDP_policyValue_one]
    simp_rw [h00, h11, h01, h10]
    rw [hα_eq]; ring

/-- Under a balanced initial component order (`α 0 = α 1`), Pareto efficiency is invariant under
reversing the order of the two decision rules. -/
theorem designVMDP_isEfficientPolicy_reverse_iff (hα_eq : α 0 = α 1)
    (π : (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).Policy) :
    (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).IsEfficientPolicy
        (reverseDesignPolicy hk₁ hk₂ h2 α hα_pos hα_sum cost rel π) ↔
      (designVMDP hk₁ hk₂ h2 α hα_pos hα_sum cost rel).IsEfficientPolicy π := by
  simp only [VMDP.isEfficientPolicy_iff,
    designVMDP_policyValue_reverse hk₁ hk₂ h2 α hα_pos hα_sum cost rel hα_eq]

end DesignVMDP

/-! ### Part 2: Concrete Five-Alternative Instance and Exact Efficient Policy Enumeration -/

/-- Balanced initial distribution `α(0) = α(1) = 1 / 2` for the concrete five-alternative
engineering design instance. -/
noncomputable def table2InitDist : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Definitional equality for `table2InitDist`. -/
theorem table2InitDist_def : table2InitDist = fun _ ↦ (1 / 2 : ℝ) := by rfl

/-- Evaluation of `table2InitDist`. -/
@[simp]
theorem table2InitDist_apply (s : Fin 2) : table2InitDist s = 1 / 2 := by rfl

/-- Strict positivity of `table2InitDist`. -/
theorem table2InitDist_pos (s : Fin 2) : 0 < table2InitDist s := by
  rw [table2InitDist_apply]; norm_num

/-- Normalization of `table2InitDist`. -/
theorem table2InitDist_sum : table2InitDist 0 + table2InitDist 1 = 1 := by
  simp only [table2InitDist_apply]; norm_num

/-- Costs of the five design alternatives for component `0` (0-indexed). -/
noncomputable def table2CostComp1 : Fin 5 → ℝ
  | ⟨0, _⟩ => 70 / 100
  | ⟨1, _⟩ => 33 / 100
  | ⟨2, _⟩ => 83 / 100
  | ⟨3, _⟩ => 60 / 100
  | ⟨4, _⟩ => 29 / 100

/-- Costs of the five design alternatives for component `1` (0-indexed). -/
noncomputable def table2CostComp2 : Fin 5 → ℝ
  | ⟨0, _⟩ => 48 / 100
  | ⟨1, _⟩ => 42 / 100
  | ⟨2, _⟩ => 39 / 100
  | ⟨3, _⟩ => 76 / 100
  | ⟨4, _⟩ => 98 / 100

/-- Component costs for the concrete five-alternative engineering design instance. -/
noncomputable def table2Cost : (s : Fin 2) → Fin (designNumActions 5 5 s) → ℝ
  | ⟨0, _⟩ => table2CostComp1
  | ⟨1, _⟩ => table2CostComp2

/-- Definitional equality for `table2Cost`. -/
theorem table2Cost_def :
    table2Cost = fun s : Fin 2 ↦
      match s with
      | ⟨0, _⟩ => table2CostComp1
      | ⟨1, _⟩ => table2CostComp2 := by rfl

/-- Reliabilities of the five design alternatives for component `0` (0-indexed). -/
noncomputable def table2RelComp1 : Fin 5 → ℝ
  | ⟨0, _⟩ => 48 / 100
  | ⟨1, _⟩ => 21 / 100
  | ⟨2, _⟩ => 58 / 100
  | ⟨3, _⟩ => 81 / 100
  | ⟨4, _⟩ => 68 / 100

/-- Reliabilities of the five design alternatives for component `1` (0-indexed). -/
noncomputable def table2RelComp2 : Fin 5 → ℝ
  | ⟨0, _⟩ => 56 / 100
  | ⟨1, _⟩ => 79 / 100
  | ⟨2, _⟩ => 46 / 100
  | ⟨3, _⟩ => 38 / 100
  | ⟨4, _⟩ => 90 / 100

/-- Component reliabilities for the concrete five-alternative engineering design instance. -/
noncomputable def table2Rel : (s : Fin 2) → Fin (designNumActions 5 5 s) → ℝ
  | ⟨0, _⟩ => table2RelComp1
  | ⟨1, _⟩ => table2RelComp2

/-- Definitional equality for `table2Rel`. -/
theorem table2Rel_def :
    table2Rel = fun s : Fin 2 ↦
      match s with
      | ⟨0, _⟩ => table2RelComp1
      | ⟨1, _⟩ => table2RelComp2 := by rfl

/-- Evaluation of `table2Cost` on component `0`. -/
@[simp]
theorem table2Cost_zero (a : Fin 5) : table2Cost 0 a = table2CostComp1 a := by rfl

/-- Evaluation of `table2Cost` on component `1`. -/
@[simp]
theorem table2Cost_one (a : Fin 5) : table2Cost 1 a = table2CostComp2 a := by rfl

/-- Evaluation of `table2Rel` on component `0`. -/
@[simp]
theorem table2Rel_zero (a : Fin 5) : table2Rel 0 a = table2RelComp1 a := by rfl

/-- Evaluation of `table2Rel` on component `1`. -/
@[simp]
theorem table2Rel_one (a : Fin 5) : table2Rel 1 a = table2RelComp2 a := by rfl

private lemma table2CostComp1_0 : table2CostComp1 0 = 70 / 100 := rfl
private lemma table2CostComp1_1 : table2CostComp1 1 = 33 / 100 := rfl
private lemma table2CostComp1_2 : table2CostComp1 2 = 83 / 100 := rfl
private lemma table2CostComp1_3 : table2CostComp1 3 = 60 / 100 := rfl
private lemma table2CostComp1_4 : table2CostComp1 4 = 29 / 100 := rfl

private lemma table2CostComp2_0 : table2CostComp2 0 = 48 / 100 := rfl
private lemma table2CostComp2_1 : table2CostComp2 1 = 42 / 100 := rfl
private lemma table2CostComp2_2 : table2CostComp2 2 = 39 / 100 := rfl
private lemma table2CostComp2_3 : table2CostComp2 3 = 76 / 100 := rfl
private lemma table2CostComp2_4 : table2CostComp2 4 = 98 / 100 := rfl

private lemma table2RelComp1_0 : table2RelComp1 0 = 48 / 100 := rfl
private lemma table2RelComp1_1 : table2RelComp1 1 = 21 / 100 := rfl
private lemma table2RelComp1_2 : table2RelComp1 2 = 58 / 100 := rfl
private lemma table2RelComp1_3 : table2RelComp1 3 = 81 / 100 := rfl
private lemma table2RelComp1_4 : table2RelComp1 4 = 68 / 100 := rfl

private lemma table2RelComp2_0 : table2RelComp2 0 = 56 / 100 := rfl
private lemma table2RelComp2_1 : table2RelComp2 1 = 79 / 100 := rfl
private lemma table2RelComp2_2 : table2RelComp2 2 = 46 / 100 := rfl
private lemma table2RelComp2_3 : table2RelComp2 3 = 38 / 100 := rfl
private lemma table2RelComp2_4 : table2RelComp2 4 = 90 / 100 := rfl

private lemma fin5_cases {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ x : Fin 5, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4

/-- Strict positivity of every component reliability in `table2Rel`. -/
theorem table2Rel_pos (s : Fin 2) (a : Fin (designNumActions 5 5 s)) : 0 < table2Rel s a := by
  induction s using fin2_cases
  · rw [table2Rel_zero]
    induction a using fin5_cases <;> norm_num [table2RelComp1_0, table2RelComp1_1,
      table2RelComp1_2, table2RelComp1_3, table2RelComp1_4]
  · rw [table2Rel_one]
    induction a using fin5_cases <;> norm_num [table2RelComp2_0, table2RelComp2_1,
      table2RelComp2_2, table2RelComp2_3, table2RelComp2_4]

/-- Concrete five-alternative two-component engineering design vMDP instance (`k₁ = k₂ = 5`,
`α = (1/2, 1/2)`). -/
noncomputable abbrev table2VMDP : VMDP :=
  designVMDP (k₁ := 5) (k₂ := 5) (by decide) (by decide) (Or.inl (by decide))
    table2InitDist table2InitDist_pos table2InitDist_sum table2Cost table2Rel

/-- The vectorized LP for `table2VMDP` has `6` constraints. -/
theorem table2VMDP_card_rowIdx : Fintype.card table2VMDP.RowIdx = 6 :=
  designVMDP_card_rowIdx _ _ _ _ _ _ _ _

/-- The vectorized LP for `table2VMDP` has `22` decision variables. -/
theorem table2VMDP_card_varIdx : Fintype.card table2VMDP.VarIdx = 22 :=
  designVMDP_card_varIdx _ _ _ _ _ _ _ _

/-- The concrete five-alternative engineering design vMDP is regular. -/
theorem isRegularVMDP_table2VMDP : table2VMDP.IsRegularVMDP :=
  isRegularVMDP_designVMDP _ _ _ _ _ _ _ _

/-- Construct a deterministic action selector for `table2VMDP` choosing `(a₁, b₁)` at epoch `0`
and `(a₂, b₂)` at epoch `1` (0-indexed alternatives in `Fin 5`). -/
noncomputable def mkTable2Selector (a₁ b₁ a₂ b₂ : Fin 5) : table2VMDP.DetSelector
  | ⟨0, _⟩, ⟨0, _⟩ => a₁
  | ⟨0, _⟩, ⟨1, _⟩ => b₁
  | ⟨1, _⟩, ⟨0, _⟩ => a₂
  | ⟨1, _⟩, ⟨1, _⟩ => b₂

/-- Definitional equality for `mkTable2Selector`. -/
theorem mkTable2Selector_def (a₁ b₁ a₂ b₂ : Fin 5) :
    mkTable2Selector a₁ b₁ a₂ b₂ = fun t s ↦
      match t, s with
      | ⟨0, _⟩, ⟨0, _⟩ => a₁
      | ⟨0, _⟩, ⟨1, _⟩ => b₁
      | ⟨1, _⟩, ⟨0, _⟩ => a₂
      | ⟨1, _⟩, ⟨1, _⟩ => b₂ := by rfl

/-- Evaluation of `mkTable2Selector` at epoch `0`, component `0`. -/
@[simp]
theorem mkTable2Selector_zero_zero (a₁ b₁ a₂ b₂ : Fin 5) :
    mkTable2Selector a₁ b₁ a₂ b₂ 0 0 = a₁ := by rfl

/-- Evaluation of `mkTable2Selector` at epoch `0`, component `1`. -/
@[simp]
theorem mkTable2Selector_zero_one (a₁ b₁ a₂ b₂ : Fin 5) :
    mkTable2Selector a₁ b₁ a₂ b₂ 0 1 = b₁ := by rfl

/-- Evaluation of `mkTable2Selector` at epoch `1`, component `0`. -/
@[simp]
theorem mkTable2Selector_one_zero (a₁ b₁ a₂ b₂ : Fin 5) :
    mkTable2Selector a₁ b₁ a₂ b₂ 1 0 = a₂ := by rfl

/-- Evaluation of `mkTable2Selector` at epoch `1`, component `1`. -/
@[simp]
theorem mkTable2Selector_one_one (a₁ b₁ a₂ b₂ : Fin 5) :
    mkTable2Selector a₁ b₁ a₂ b₂ 1 1 = b₂ := by rfl

/-- Injectivity characterization of `mkTable2Selector`. -/
theorem mkTable2Selector_eq_iff {a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' : Fin 5} :
    mkTable2Selector a₁ b₁ a₂ b₂ = mkTable2Selector a₁' b₁' a₂' b₂' ↔
      a₁ = a₁' ∧ b₁ = b₁' ∧ a₂ = a₂' ∧ b₂ = b₂' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact congrFun (congrFun h 0) 0
    · exact congrFun (congrFun h 0) 1
    · exact congrFun (congrFun h 1) 0
    · exact congrFun (congrFun h 1) 1
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Every deterministic selector of `table2VMDP` is uniquely of the form `mkTable2Selector`. -/
theorem eq_mkTable2Selector (sel : table2VMDP.DetSelector) :
    sel = mkTable2Selector (sel 0 0) (sel 0 1) (sel 1 0) (sel 1 1) := by
  funext t s
  induction t using fin2_cases <;> induction s using fin2_cases <;> rfl

/-- The explicit set of ten efficient deterministic selectors for `table2VMDP` (0-indexed). -/
noncomputable def table3Selectors : Finset table2VMDP.DetSelector :=
  { mkTable2Selector 4 1 4 1,
    mkTable2Selector 3 1 4 1,
    mkTable2Selector 3 1 3 1,
    mkTable2Selector 3 4 3 1,
    mkTable2Selector 3 4 3 4,
    mkTable2Selector 3 1 3 4,
    mkTable2Selector 4 1 3 1,
    mkTable2Selector 4 1 4 2,
    mkTable2Selector 4 2 4 2,
    mkTable2Selector 4 2 4 1 }

/-- Definitional equality for `table3Selectors`. -/
theorem table3Selectors_def :
    table3Selectors =
      { mkTable2Selector 4 1 4 1,
        mkTable2Selector 3 1 4 1,
        mkTable2Selector 3 1 3 1,
        mkTable2Selector 3 4 3 1,
        mkTable2Selector 3 4 3 4,
        mkTable2Selector 3 1 3 4,
        mkTable2Selector 4 1 3 1,
        mkTable2Selector 4 1 4 2,
        mkTable2Selector 4 2 4 2,
        mkTable2Selector 4 2 4 1 } := by rfl

/-- There are exactly `10` deterministic selectors in `table3Selectors`. -/
theorem table3Selectors_card : table3Selectors.card = 10 := by
  rw [table3Selectors_def]
  simp [Finset.card_insert_of_notMem, mkTable2Selector_eq_iff]

/-- Exact negative expected total cost of `mkTable2Selector a₁ b₁ a₂ b₂`. -/
theorem table2VMDP_policyValue_mkTable2Selector_zero (a₁ b₁ a₂ b₂ : Fin 5) :
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector a₁ b₁ a₂ b₂)) 0 =
      -(1 / 2 : ℝ) *
        (table2CostComp1 a₁ + table2CostComp1 a₂ + table2CostComp2 b₁ + table2CostComp2 b₂) := by
  rw [designVMDP_policyValue_detPolicy_zero]
  simp only [table2InitDist_apply, mkTable2Selector_zero_zero, mkTable2Selector_zero_one,
    mkTable2Selector_one_zero, mkTable2Selector_one_one, table2Cost_zero, table2Cost_one]
  ring

/-- Exact expected log-reliability of `mkTable2Selector a₁ b₁ a₂ b₂`. -/
theorem table2VMDP_policyValue_mkTable2Selector_one (a₁ b₁ a₂ b₂ : Fin 5) :
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector a₁ b₁ a₂ b₂)) 1 =
      (1 / 2 : ℝ) *
        (Real.log (table2RelComp1 a₁ * table2RelComp2 b₂) +
          Real.log (table2RelComp2 b₁ * table2RelComp1 a₂)) := by
  rw [designVMDP_policyValue_detPolicy_one _ _ _ _ _ _ _ _ table2Rel_pos]
  simp only [table2InitDist_apply, mkTable2Selector_zero_zero, mkTable2Selector_zero_one,
    mkTable2Selector_one_zero, mkTable2Selector_one_one, table2Rel_zero, table2Rel_one]
  ring

/-! ### Private Dominance and Scalarization Helpers for `table2VMDP` -/

private lemma table2VMDP_policyValue_zero_eq (π : table2VMDP.Policy) :
    table2VMDP.policyValue π 0 =
      -(1 / 2 : ℝ) *
        ((∑ a : Fin 5, table2VMDP.actionProb π 0 0 a * table2CostComp1 a) +
         (∑ a : Fin 5, table2VMDP.actionProb π 1 0 a * table2CostComp1 a) +
         (∑ a : Fin 5, table2VMDP.actionProb π 0 1 a * table2CostComp2 a) +
         (∑ a : Fin 5, table2VMDP.actionProb π 1 1 a * table2CostComp2 a)) := by
  rw [designVMDP_policyValue_zero]
  simp only [table2InitDist_apply, table2Cost_zero, table2Cost_one]
  ring

private lemma table2VMDP_policyValue_one_eq (π : table2VMDP.Policy) :
    table2VMDP.policyValue π 1 =
      (1 / 2 : ℝ) *
        ((∑ a : Fin 5, table2VMDP.actionProb π 0 0 a * Real.log (table2RelComp1 a)) +
         (∑ a : Fin 5, table2VMDP.actionProb π 1 0 a * Real.log (table2RelComp1 a)) +
         (∑ a : Fin 5, table2VMDP.actionProb π 0 1 a * Real.log (table2RelComp2 a)) +
         (∑ a : Fin 5, table2VMDP.actionProb π 1 1 a * Real.log (table2RelComp2 a))) := by
  rw [designVMDP_policyValue_one]
  simp only [table2InitDist_apply, table2Rel_zero, table2Rel_one]
  ring

private lemma table2VMDP_detPolicy_zero_eq (sel : table2VMDP.DetSelector) :
    table2VMDP.policyValue (table2VMDP.detPolicy sel) 0 =
      -(1 / 2 : ℝ) *
        (table2CostComp1 (sel 0 0) + table2CostComp1 (sel 1 0) +
          table2CostComp2 (sel 0 1) + table2CostComp2 (sel 1 1)) := by
  rw [table2VMDP_policyValue_zero_eq]
  simp [VMDP.actionProb_detPolicy]

private lemma table2VMDP_detPolicy_one_eq (sel : table2VMDP.DetSelector) :
    table2VMDP.policyValue (table2VMDP.detPolicy sel) 1 =
      (1 / 2 : ℝ) *
        (Real.log (table2RelComp1 (sel 0 0)) + Real.log (table2RelComp1 (sel 1 0)) +
          Real.log (table2RelComp2 (sel 0 1)) + Real.log (table2RelComp2 (sel 1 1))) := by
  rw [table2VMDP_policyValue_one_eq]
  simp [VMDP.actionProb_detPolicy]

private lemma sum_weighted (w c l : Fin 5 → ℝ) (p₁ : ℝ) :
    ∑ a : Fin 5, w a * (p₁ * (-c a) + l a) =
      -(p₁ * ∑ a : Fin 5, w a * c a) + ∑ a : Fin 5, w a * l a := by
  have h1 : ∀ a : Fin 5, w a * (p₁ * (-c a) + l a) = -(p₁ * (w a * c a)) + w a * l a :=
    fun a ↦ by ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]

private lemma table2VMDP_weighted_eq (p₁ : ℝ) (π : table2VMDP.Policy) :
    p₁ * table2VMDP.policyValue π 0 + table2VMDP.policyValue π 1 =
      (1 / 2 : ℝ) *
        ((∑ a : Fin 5, table2VMDP.actionProb π 0 0 a *
            (p₁ * (-table2CostComp1 a) + Real.log (table2RelComp1 a))) +
         (∑ a : Fin 5, table2VMDP.actionProb π 1 0 a *
            (p₁ * (-table2CostComp1 a) + Real.log (table2RelComp1 a))) +
         (∑ a : Fin 5, table2VMDP.actionProb π 0 1 a *
            (p₁ * (-table2CostComp2 a) + Real.log (table2RelComp2 a))) +
         (∑ a : Fin 5, table2VMDP.actionProb π 1 1 a *
            (p₁ * (-table2CostComp2 a) + Real.log (table2RelComp2 a)))) := by
  rw [table2VMDP_policyValue_zero_eq, table2VMDP_policyValue_one_eq,
    sum_weighted, sum_weighted, sum_weighted, sum_weighted]
  ring

private lemma isEfficientPolicy_of_pos_weight (p₁ : ℝ) (hp₁ : 0 < p₁) (π : table2VMDP.Policy)
    (hmax : ∀ π' : table2VMDP.Policy,
      p₁ * table2VMDP.policyValue π' 0 + table2VMDP.policyValue π' 1 ≤
        p₁ * table2VMDP.policyValue π 0 + table2VMDP.policyValue π 1) :
    table2VMDP.IsEfficientPolicy π := by
  rw [VMDP.isEfficientPolicy_iff]
  intro π' hle
  have h0 : table2VMDP.policyValue π 0 ≤ table2VMDP.policyValue π' 0 := hle 0
  have h1 : table2VMDP.policyValue π 1 ≤ table2VMDP.policyValue π' 1 := hle 1
  have hm := hmax π'
  have heq0 : table2VMDP.policyValue π' 0 = table2VMDP.policyValue π 0 := by nlinarith
  have heq1 : table2VMDP.policyValue π' 1 = table2VMDP.policyValue π 1 := by nlinarith
  funext i
  induction i using fin2_cases
  · exact heq0
  · exact heq1

private lemma sum_actionProb_mul_le {π : table2VMDP.Policy} (t s : Fin 2)
    (f : Fin (designNumActions 5 5 s) → ℝ) (M : ℝ) (hM : ∀ a, f a ≤ M) :
    ∑ a, table2VMDP.actionProb π t s a * f a ≤ M := by
  calc
    ∑ a, table2VMDP.actionProb π t s a * f a
      ≤ ∑ a, table2VMDP.actionProb π t s a * M :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (hM a) (table2VMDP.actionProb_nonneg π t s a)
    _ = (∑ a, table2VMDP.actionProb π t s a) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [table2VMDP.sum_actionProb, one_mul]

private lemma isEfficientPolicy_detPolicy_of_score_max (p₁ : ℝ) (hp₁ : 0 < p₁)
    (sel : table2VMDP.DetSelector)
    (h0 : ∀ (t : Fin 2) (a : Fin 5),
      p₁ * (-table2CostComp1 a) + Real.log (table2RelComp1 a) ≤
        p₁ * (-table2CostComp1 (sel t 0)) + Real.log (table2RelComp1 (sel t 0)))
    (h1 : ∀ (t : Fin 2) (b : Fin 5),
      p₁ * (-table2CostComp2 b) + Real.log (table2RelComp2 b) ≤
        p₁ * (-table2CostComp2 (sel t 1)) + Real.log (table2RelComp2 (sel t 1))) :
    table2VMDP.IsEfficientPolicy (table2VMDP.detPolicy sel) := by
  refine isEfficientPolicy_of_pos_weight p₁ hp₁ _ fun π' ↦ ?_
  rw [table2VMDP_weighted_eq, table2VMDP_weighted_eq]
  simp only [VMDP.actionProb_detPolicy, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have s00 := sum_actionProb_mul_le (π := π') 0 0
    (fun a ↦ p₁ * (-table2CostComp1 a) + Real.log (table2RelComp1 a)) _ (h0 0)
  have s10 := sum_actionProb_mul_le (π := π') 1 0
    (fun a ↦ p₁ * (-table2CostComp1 a) + Real.log (table2RelComp1 a)) _ (h0 1)
  have s01 := sum_actionProb_mul_le (π := π') 0 1
    (fun b ↦ p₁ * (-table2CostComp2 b) + Real.log (table2RelComp2 b)) _ (h1 0)
  have s11 := sum_actionProb_mul_le (π := π') 1 1
    (fun b ↦ p₁ * (-table2CostComp2 b) + Real.log (table2RelComp2 b)) _ (h1 1)
  linarith

private lemma log_ratio_lt_slope1 :
    31 * Real.log (90 / 79 : ℝ) < 56 * Real.log (81 / 68 : ℝ) := by
  have hpow : ((90 / 79 : ℝ) ^ (31 : ℕ)) < ((81 / 68 : ℝ) ^ (56 : ℕ)) := by
    calc
      ((90 / 79 : ℝ) ^ (31 : ℕ)) < ((81 / 68 : ℝ) ^ (31 : ℕ)) :=
        pow_lt_pow_left₀ (by norm_num) (by norm_num) (by decide)
      _ < ((81 / 68 : ℝ) ^ (56 : ℕ)) :=
        pow_lt_pow_right₀ (by norm_num) (by decide)
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog ⊢
  linarith

private lemma log_ratio_lt_slope2 :
    3 * Real.log (81 / 68 : ℝ) < 31 * Real.log (79 / 46 : ℝ) := by
  have hpow : ((81 / 68 : ℝ) ^ (3 : ℕ)) < ((79 / 46 : ℝ) ^ (31 : ℕ)) := by
    calc
      ((81 / 68 : ℝ) ^ (3 : ℕ)) < ((79 / 46 : ℝ) ^ (3 : ℕ)) :=
        pow_lt_pow_left₀ (by norm_num) (by norm_num) (by decide)
      _ < ((79 / 46 : ℝ) ^ (31 : ℕ)) :=
        pow_lt_pow_right₀ (by norm_num) (by decide)
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog ⊢
  linarith

private lemma log_div_hundred (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.log (a / 100) - Real.log (b / 100) = Real.log (a / b) := by
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp

private lemma score_comp1_le_max (p₁ : ℝ) (hp₁ : 0 < p₁) (a : Fin 5) :
    p₁ * (-table2CostComp1 a) + Real.log (table2RelComp1 a) ≤
      max (p₁ * (-table2CostComp1 3) + Real.log (table2RelComp1 3))
        (p₁ * (-table2CostComp1 4) + Real.log (table2RelComp1 4)) := by
  induction a using fin5_cases
  · refine le_trans ?_ (le_max_left _ _)
    have hlog : Real.log (48 / 100 : ℝ) ≤ Real.log (81 / 100 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [table2CostComp1_0, table2CostComp1_3, table2RelComp1_0, table2RelComp1_3]
    nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    have hlog : Real.log (21 / 100 : ℝ) ≤ Real.log (68 / 100 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [table2CostComp1_1, table2CostComp1_4, table2RelComp1_1, table2RelComp1_4]
    nlinarith
  · refine le_trans ?_ (le_max_left _ _)
    have hlog : Real.log (58 / 100 : ℝ) ≤ Real.log (81 / 100 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [table2CostComp1_2, table2CostComp1_3, table2RelComp1_2, table2RelComp1_3]
    nlinarith
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma score_comp2_le_max (p₁ : ℝ) (hp₁ : 0 < p₁) (b : Fin 5) :
    p₁ * (-table2CostComp2 b) + Real.log (table2RelComp2 b) ≤
      max (p₁ * (-table2CostComp2 1) + Real.log (table2RelComp2 1))
        (max (p₁ * (-table2CostComp2 2) + Real.log (table2RelComp2 2))
          (p₁ * (-table2CostComp2 4) + Real.log (table2RelComp2 4))) := by
  induction b using fin5_cases
  · refine le_trans ?_ (le_max_left _ _)
    have hlog : Real.log (56 / 100 : ℝ) ≤ Real.log (79 / 100 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [table2CostComp2_0, table2CostComp2_1, table2RelComp2_0, table2RelComp2_1]
    nlinarith
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    have hlog : Real.log (38 / 100 : ℝ) ≤ Real.log (79 / 100 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [table2CostComp2_3, table2CostComp2_1, table2RelComp2_3, table2RelComp2_1]
    nlinarith
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

private noncomputable def twoPointPMF (a b : Fin 5) (hab : a ≠ b) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 5) :=
  PMF.ofFintype
    (fun x ↦ if x = a then ENNReal.ofReal p else if x = b then ENNReal.ofReal (1 - p) else 0) <| by
    have hsum :
        ∑ x : Fin 5,
          (if x = a then ENNReal.ofReal p else if x = b then ENNReal.ofReal (1 - p) else 0) =
        ENNReal.ofReal p + ENNReal.ofReal (1 - p) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [↓reduceIte]
      congr 1
      rw [Finset.sum_eq_single b]
      · simp [hab.symm]
      · intro x hx hxb
        have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
        simp [hxa, hxb]
      · intro hb; exact absurd (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) hb
    rw [hsum, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

private lemma sum_twoPointPMF_toReal_mul (a b : Fin 5) (hab : a ≠ b) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : Fin 5 → ℝ) :
    ∑ x : Fin 5, (twoPointPMF a b hab p hp0 hp1 x).toReal * g x =
      p * g a + (1 - p) * g b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have ha : (twoPointPMF a b hab p hp0 hp1 a).toReal = p := by
    simp [twoPointPMF, ENNReal.toReal_ofReal hp0]
  rw [ha]
  congr 1
  rw [Finset.sum_eq_single b]
  · simp [twoPointPMF, hab.symm, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  · intro x hx hxb
    have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
    simp [twoPointPMF, hxa, hxb]
  · intro hb; exact absurd (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) hb

private lemma sum_pure_toReal_mul (a : Fin 5) (g : Fin 5 → ℝ) :
    ∑ x : Fin 5, (PMF.pure a x).toReal * g x = g a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hxa; simp [hxa]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma sum_fin2_update (t₀ : Fin 2) (f : Fin 2 → ℝ) (v : ℝ) :
    (if (0 : Fin 2) = t₀ then v else f 0) + (if (1 : Fin 2) = t₀ then v else f 1) =
      f 0 + f 1 + (v - f t₀) := by
  induction t₀ using fin2_cases
  · simp; ring
  · simp

private lemma not_isEfficient_of_dom (π π' : table2VMDP.Policy)
    (h0 : table2VMDP.policyValue π 0 ≤ table2VMDP.policyValue π' 0)
    (h1 : table2VMDP.policyValue π 1 < table2VMDP.policyValue π' 1) :
    ¬ table2VMDP.IsEfficientPolicy π := by
  intro heff
  rw [VMDP.isEfficientPolicy_iff] at heff
  have hle : table2VMDP.policyValue π ≤ table2VMDP.policyValue π' := by
    intro i; induction i using fin2_cases
    · exact h0
    · exact h1.le
  have heq := congrFun (heff π' hle) 1
  linarith

private lemma not_isEfficient_det_of_dom (sel sel' : table2VMDP.DetSelector)
    (hc : table2CostComp1 (sel' 0 0) + table2CostComp1 (sel' 1 0) +
        table2CostComp2 (sel' 0 1) + table2CostComp2 (sel' 1 1) ≤
      table2CostComp1 (sel 0 0) + table2CostComp1 (sel 1 0) +
        table2CostComp2 (sel 0 1) + table2CostComp2 (sel 1 1))
    (hr : Real.log (table2RelComp1 (sel 0 0)) + Real.log (table2RelComp1 (sel 1 0)) +
        Real.log (table2RelComp2 (sel 0 1)) + Real.log (table2RelComp2 (sel 1 1)) <
      Real.log (table2RelComp1 (sel' 0 0)) + Real.log (table2RelComp1 (sel' 1 0)) +
        Real.log (table2RelComp2 (sel' 0 1)) + Real.log (table2RelComp2 (sel' 1 1))) :
    ¬ table2VMDP.IsEfficientPolicy (table2VMDP.detPolicy sel) := by
  refine not_isEfficient_of_dom (table2VMDP.detPolicy sel) (table2VMDP.detPolicy sel') ?_ ?_
  · rw [table2VMDP_detPolicy_zero_eq, table2VMDP_detPolicy_zero_eq]; linarith
  · rw [table2VMDP_detPolicy_one_eq, table2VMDP_detPolicy_one_eq]; linarith

private lemma table2_comp1_mem_of_efficient {sel : table2VMDP.DetSelector}
    (heff : table2VMDP.IsEfficientPolicy (table2VMDP.detPolicy sel)) (t₀ : Fin 2) :
    sel t₀ 0 = 3 ∨ sel t₀ 0 = 4 := by
  by_contra hnot
  have hdom : ∃ a' : Fin 5, table2CostComp1 a' ≤ table2CostComp1 (sel t₀ 0) ∧
      table2RelComp1 (sel t₀ 0) < table2RelComp1 a' := by
    generalize ha : sel t₀ 0 = a at hnot ⊢
    induction a using fin5_cases
    · exact ⟨3, by norm_num [table2CostComp1_0, table2CostComp1_3],
        by norm_num [table2RelComp1_0, table2RelComp1_3]⟩
    · exact ⟨4, by norm_num [table2CostComp1_1, table2CostComp1_4],
        by norm_num [table2RelComp1_1, table2RelComp1_4]⟩
    · exact ⟨3, by norm_num [table2CostComp1_2, table2CostComp1_3],
        by norm_num [table2RelComp1_2, table2RelComp1_3]⟩
    · exact absurd (Or.inl rfl) hnot
    · exact absurd (Or.inr rfl) hnot
  obtain ⟨a', hc, hr⟩ := hdom
  have hlog : Real.log (table2RelComp1 (sel t₀ 0)) < Real.log (table2RelComp1 a') :=
    Real.log_lt_log (table2Rel_pos 0 (sel t₀ 0)) hr
  induction t₀ using fin2_cases
  · exact not_isEfficient_det_of_dom sel (mkTable2Selector a' (sel 0 1) (sel 1 0) (sel 1 1))
      (by simp only [mkTable2Selector_zero_zero, mkTable2Selector_zero_one,
        mkTable2Selector_one_zero, mkTable2Selector_one_one]; linarith)
      (by simp only [mkTable2Selector_zero_zero, mkTable2Selector_zero_one,
        mkTable2Selector_one_zero, mkTable2Selector_one_one]; linarith) heff
  · exact not_isEfficient_det_of_dom sel (mkTable2Selector (sel 0 0) (sel 0 1) a' (sel 1 1))
      (by simp only [mkTable2Selector_zero_zero, mkTable2Selector_zero_one,
        mkTable2Selector_one_zero, mkTable2Selector_one_one]; linarith)
      (by simp only [mkTable2Selector_zero_zero, mkTable2Selector_zero_one,
        mkTable2Selector_one_zero, mkTable2Selector_one_one]; linarith) heff

private lemma table2_comp2_mem_of_efficient {sel : table2VMDP.DetSelector}
    (heff : table2VMDP.IsEfficientPolicy (table2VMDP.detPolicy sel)) (t₀ : Fin 2) :
    sel t₀ 1 = 1 ∨ sel t₀ 1 = 2 ∨ sel t₀ 1 = 4 := by
  by_contra hnot
  have hdom : table2CostComp2 1 ≤ table2CostComp2 (sel t₀ 1) ∧
      table2RelComp2 (sel t₀ 1) < table2RelComp2 1 := by
    generalize hb : sel t₀ 1 = b at hnot ⊢
    induction b using fin5_cases
    · exact ⟨by norm_num [table2CostComp2_0, table2CostComp2_1],
        by norm_num [table2RelComp2_0, table2RelComp2_1]⟩
    · exact absurd (Or.inl rfl) hnot
    · exact absurd (Or.inr (Or.inl rfl)) hnot
    · exact ⟨by norm_num [table2CostComp2_3, table2CostComp2_1],
        by norm_num [table2RelComp2_3, table2RelComp2_1]⟩
    · exact absurd (Or.inr (Or.inr rfl)) hnot
  obtain ⟨hc, hr⟩ := hdom
  have hlog : Real.log (table2RelComp2 (sel t₀ 1)) < Real.log (table2RelComp2 1) :=
    Real.log_lt_log (table2Rel_pos 1 (sel t₀ 1)) hr
  induction t₀ using fin2_cases
  · exact not_isEfficient_det_of_dom sel (mkTable2Selector (sel 0 0) 1 (sel 1 0) (sel 1 1))
      (by simp only [mkTable2Selector_zero_zero, mkTable2Selector_zero_one,
        mkTable2Selector_one_zero, mkTable2Selector_one_one]; linarith)
      (by simp only [mkTable2Selector_zero_zero, mkTable2Selector_zero_one,
        mkTable2Selector_one_zero, mkTable2Selector_one_one]; linarith) heff
  · exact not_isEfficient_det_of_dom sel (mkTable2Selector (sel 0 0) (sel 0 1) (sel 1 0) 1)
      (by simp only [mkTable2Selector_zero_zero, mkTable2Selector_zero_one,
        mkTable2Selector_one_zero, mkTable2Selector_one_one]; linarith)
      (by simp only [mkTable2Selector_zero_zero, mkTable2Selector_zero_one,
        mkTable2Selector_one_zero, mkTable2Selector_one_one]; linarith) heff

private lemma table2_not_four_and_four {sel : table2VMDP.DetSelector}
    (heff : table2VMDP.IsEfficientPolicy (table2VMDP.detPolicy sel))
    {t₁ t₂ : Fin 2} (h1 : sel t₁ 0 = 4) (h2 : sel t₂ 1 = 4) : False := by
  let μ : PMF (Fin 5) := twoPointPMF 1 4 (by decide) (31 / 56) (by norm_num) (by norm_num)
  let π' : table2VMDP.Policy := fun t s ↦
    match s with
    | ⟨0, _⟩ => if t = t₁ then PMF.pure 3 else PMF.pure (sel t 0)
    | ⟨1, _⟩ => if t = t₂ then μ else PMF.pure (sel t 1)
  have hsum_c1 : ∀ (t : Fin 2) (g : Fin 5 → ℝ),
      ∑ a : Fin 5, table2VMDP.actionProb π' t 0 a * g a =
        if t = t₁ then g 3 else g (sel t 0) := fun t g ↦ by
    simp_rw [VMDP.actionProb_def]
    change ∑ a : Fin 5, ((if t = t₁ then PMF.pure 3 else PMF.pure (sel t 0)) a).toReal * g a = _
    split_ifs <;> exact sum_pure_toReal_mul _ g
  have hsum_c2 : ∀ (t : Fin 2) (g : Fin 5 → ℝ),
      ∑ b : Fin 5, table2VMDP.actionProb π' t 1 b * g b =
        if t = t₂ then (31 / 56 : ℝ) * g 1 + (1 - 31 / 56) * g 4 else g (sel t 1) := fun t g ↦ by
    simp_rw [VMDP.actionProb_def]
    change ∑ b : Fin 5, ((if t = t₂ then μ else PMF.pure (sel t 1)) b).toReal * g b = _
    split_ifs
    · exact sum_twoPointPMF_toReal_mul 1 4 (by decide) (31 / 56) (by norm_num) (by norm_num) g
    · exact sum_pure_toReal_mul _ g
  refine not_isEfficient_of_dom (table2VMDP.detPolicy sel) π' ?_ ?_ heff
  · rw [table2VMDP_detPolicy_zero_eq, table2VMDP_policyValue_zero_eq,
      hsum_c1 0, hsum_c1 1, hsum_c2 0, hsum_c2 1]
    have hu1 := sum_fin2_update t₁ (fun t ↦ table2CostComp1 (sel t 0)) (table2CostComp1 3)
    have hu2 := sum_fin2_update t₂ (fun t ↦ table2CostComp2 (sel t 1))
      ((31 / 56 : ℝ) * table2CostComp2 1 + (1 - 31 / 56) * table2CostComp2 4)
    rw [h1, table2CostComp1_3, table2CostComp1_4] at hu1
    rw [h2, table2CostComp2_1, table2CostComp2_4] at hu2
    rw [table2CostComp1_3, table2CostComp2_1, table2CostComp2_4]
    linarith
  · rw [table2VMDP_detPolicy_one_eq, table2VMDP_policyValue_one_eq,
      hsum_c1 0, hsum_c1 1, hsum_c2 0, hsum_c2 1]
    have hu1 := sum_fin2_update t₁ (fun t ↦ Real.log (table2RelComp1 (sel t 0)))
      (Real.log (table2RelComp1 3))
    have hu2 := sum_fin2_update t₂ (fun t ↦ Real.log (table2RelComp2 (sel t 1)))
      ((31 / 56 : ℝ) * Real.log (table2RelComp2 1) +
        (1 - 31 / 56) * Real.log (table2RelComp2 4))
    rw [h1, table2RelComp1_3, table2RelComp1_4] at hu1
    rw [h2, table2RelComp2_1, table2RelComp2_4] at hu2
    rw [table2RelComp1_3, table2RelComp2_1, table2RelComp2_4]
    have hd1 := log_div_hundred 81 68 (by norm_num) (by norm_num)
    have hd2 := log_div_hundred 90 79 (by norm_num) (by norm_num)
    have hslope := log_ratio_lt_slope1
    linarith

private lemma table2_not_three_and_two {sel : table2VMDP.DetSelector}
    (heff : table2VMDP.IsEfficientPolicy (table2VMDP.detPolicy sel))
    {t₁ t₂ : Fin 2} (h1 : sel t₁ 0 = 3) (h2 : sel t₂ 1 = 2) : False := by
  let μ : PMF (Fin 5) := twoPointPMF 4 3 (by decide) (3 / 31) (by norm_num) (by norm_num)
  let π' : table2VMDP.Policy := fun t s ↦
    match s with
    | ⟨0, _⟩ => if t = t₁ then μ else PMF.pure (sel t 0)
    | ⟨1, _⟩ => if t = t₂ then PMF.pure 1 else PMF.pure (sel t 1)
  have hsum_c1 : ∀ (t : Fin 2) (g : Fin 5 → ℝ),
      ∑ a : Fin 5, table2VMDP.actionProb π' t 0 a * g a =
        if t = t₁ then (3 / 31 : ℝ) * g 4 + (1 - 3 / 31) * g 3 else g (sel t 0) := fun t g ↦ by
    simp_rw [VMDP.actionProb_def]
    change ∑ a : Fin 5, ((if t = t₁ then μ else PMF.pure (sel t 0)) a).toReal * g a = _
    split_ifs
    · exact sum_twoPointPMF_toReal_mul 4 3 (by decide) (3 / 31) (by norm_num) (by norm_num) g
    · exact sum_pure_toReal_mul _ g
  have hsum_c2 : ∀ (t : Fin 2) (g : Fin 5 → ℝ),
      ∑ b : Fin 5, table2VMDP.actionProb π' t 1 b * g b =
        if t = t₂ then g 1 else g (sel t 1) := fun t g ↦ by
    simp_rw [VMDP.actionProb_def]
    change ∑ b : Fin 5, ((if t = t₂ then PMF.pure 1 else PMF.pure (sel t 1)) b).toReal * g b = _
    split_ifs <;> exact sum_pure_toReal_mul _ g
  refine not_isEfficient_of_dom (table2VMDP.detPolicy sel) π' ?_ ?_ heff
  · rw [table2VMDP_detPolicy_zero_eq, table2VMDP_policyValue_zero_eq,
      hsum_c1 0, hsum_c1 1, hsum_c2 0, hsum_c2 1]
    have hu1 := sum_fin2_update t₁ (fun t ↦ table2CostComp1 (sel t 0))
      ((3 / 31 : ℝ) * table2CostComp1 4 + (1 - 3 / 31) * table2CostComp1 3)
    have hu2 := sum_fin2_update t₂ (fun t ↦ table2CostComp2 (sel t 1)) (table2CostComp2 1)
    rw [h1, table2CostComp1_3, table2CostComp1_4] at hu1
    rw [h2, table2CostComp2_1, table2CostComp2_2] at hu2
    rw [table2CostComp1_3, table2CostComp1_4, table2CostComp2_1]
    linarith
  · rw [table2VMDP_detPolicy_one_eq, table2VMDP_policyValue_one_eq,
      hsum_c1 0, hsum_c1 1, hsum_c2 0, hsum_c2 1]
    have hu1 := sum_fin2_update t₁ (fun t ↦ Real.log (table2RelComp1 (sel t 0)))
      ((3 / 31 : ℝ) * Real.log (table2RelComp1 4) +
        (1 - 3 / 31) * Real.log (table2RelComp1 3))
    have hu2 := sum_fin2_update t₂ (fun t ↦ Real.log (table2RelComp2 (sel t 1)))
      (Real.log (table2RelComp2 1))
    rw [h1, table2RelComp1_3, table2RelComp1_4] at hu1
    rw [h2, table2RelComp2_1, table2RelComp2_2] at hu2
    rw [table2RelComp1_3, table2RelComp1_4, table2RelComp2_1]
    have hd1 := log_div_hundred 81 68 (by norm_num) (by norm_num)
    have hd2 := log_div_hundred 79 46 (by norm_num) (by norm_num)
    have hslope := log_ratio_lt_slope2
    linarith

private lemma table2_not_comp2_four_and_two {sel : table2VMDP.DetSelector}
    (heff : table2VMDP.IsEfficientPolicy (table2VMDP.detPolicy sel))
    {t₁ t₂ : Fin 2} (h1 : sel t₁ 1 = 4) (h2 : sel t₂ 1 = 2) : False := by
  have hne : t₁ ≠ t₂ := fun heq ↦ by
    subst heq; rw [h1] at h2; exact absurd h2 (by decide)
  have hlog : Real.log (90 / 100 : ℝ) + Real.log (46 / 100 : ℝ) <
      Real.log (79 / 100 : ℝ) + Real.log (79 / 100 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  refine not_isEfficient_det_of_dom sel (mkTable2Selector (sel 0 0) 1 (sel 1 0) 1) ?_ ?_ heff
  · simp only [mkTable2Selector_zero_zero, mkTable2Selector_zero_one,
      mkTable2Selector_one_zero, mkTable2Selector_one_one]
    induction t₁ using fin2_cases <;> induction t₂ using fin2_cases
    · exact absurd rfl hne
    · rw [h1, h2, table2CostComp2_1, table2CostComp2_2, table2CostComp2_4]; linarith
    · rw [h1, h2, table2CostComp2_1, table2CostComp2_2, table2CostComp2_4]; linarith
    · exact absurd rfl hne
  · simp only [mkTable2Selector_zero_zero, mkTable2Selector_zero_one,
      mkTable2Selector_one_zero, mkTable2Selector_one_one]
    induction t₁ using fin2_cases <;> induction t₂ using fin2_cases
    · exact absurd rfl hne
    · rw [h1, h2, table2RelComp2_1, table2RelComp2_2, table2RelComp2_4]; linarith
    · rw [h1, h2, table2RelComp2_1, table2RelComp2_2, table2RelComp2_4]; linarith
    · exact absurd rfl hne

private lemma table2_log_slope_facts :
    (Real.log (81 / 100 : ℝ) - Real.log (68 / 100 : ℝ) = Real.log (81 / 68 : ℝ)) ∧
    (Real.log (90 / 100 : ℝ) - Real.log (79 / 100 : ℝ) = Real.log (90 / 79 : ℝ)) ∧
    (Real.log (79 / 100 : ℝ) - Real.log (46 / 100 : ℝ) = Real.log (79 / 46 : ℝ)) ∧
    ((31 : ℝ) * Real.log (90 / 79 : ℝ) < (56 : ℝ) * Real.log (81 / 68 : ℝ)) ∧
    ((3 : ℝ) * Real.log (81 / 68 : ℝ) < (31 : ℝ) * Real.log (79 / 46 : ℝ)) :=
  ⟨log_div_hundred 81 68 (by norm_num) (by norm_num),
   log_div_hundred 90 79 (by norm_num) (by norm_num),
   log_div_hundred 79 46 (by norm_num) (by norm_num),
   log_ratio_lt_slope1, log_ratio_lt_slope2⟩

private lemma table2_regime1_efficient {sel : table2VMDP.DetSelector}
    (hc1 : ∀ t, sel t 0 = 3) (hc2 : ∀ t, sel t 1 = 1 ∨ sel t 1 = 4) :
    table2VMDP.IsEfficientPolicy (table2VMDP.detPolicy sel) := by
  let p₁ : ℝ := Real.log (90 / 79 : ℝ) / (56 / 100 : ℝ)
  have hp₁ : 0 < p₁ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  obtain ⟨hd1, hd2, hd3, hs1, hs2⟩ := table2_log_slope_facts
  have hp1_mul : p₁ * (56 / 100 : ℝ) = Real.log (90 / 79 : ℝ) := div_mul_cancel₀ _ (by norm_num)
  refine isEfficientPolicy_detPolicy_of_score_max p₁ hp₁ sel (fun t a ↦ ?_) (fun t b ↦ ?_)
  · rw [hc1 t]
    refine le_trans (score_comp1_le_max p₁ hp₁ a) (max_le le_rfl ?_)
    rw [table2CostComp1_3, table2CostComp1_4, table2RelComp1_3, table2RelComp1_4]
    linarith
  · have htie : p₁ * (-table2CostComp2 1) + Real.log (table2RelComp2 1) =
        p₁ * (-table2CostComp2 4) + Real.log (table2RelComp2 4) := by
      rw [table2CostComp2_1, table2CostComp2_4, table2RelComp2_1, table2RelComp2_4]
      linarith
    have h2le1 : p₁ * (-table2CostComp2 2) + Real.log (table2RelComp2 2) ≤
        p₁ * (-table2CostComp2 1) + Real.log (table2RelComp2 1) := by
      rw [table2CostComp2_1, table2CostComp2_2, table2RelComp2_1, table2RelComp2_2]
      linarith
    have hle1 : p₁ * (-table2CostComp2 b) + Real.log (table2RelComp2 b) ≤
        p₁ * (-table2CostComp2 1) + Real.log (table2RelComp2 1) :=
      le_trans (score_comp2_le_max p₁ hp₁ b) (max_le le_rfl (max_le h2le1 htie.ge))
    rcases hc2 t with h | h
    · rwa [h]
    · rw [h, ← htie]; exact hle1

private lemma table2_regime2_efficient {sel : table2VMDP.DetSelector}
    (hc1 : ∀ t, sel t 0 = 3 ∨ sel t 0 = 4) (hc2 : ∀ t, sel t 1 = 1) :
    table2VMDP.IsEfficientPolicy (table2VMDP.detPolicy sel) := by
  let p₁ : ℝ := Real.log (81 / 68 : ℝ) / (31 / 100 : ℝ)
  have hp₁ : 0 < p₁ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  obtain ⟨hd1, hd2, hd3, hs1, hs2⟩ := table2_log_slope_facts
  have hp1_mul : p₁ * (31 / 100 : ℝ) = Real.log (81 / 68 : ℝ) := div_mul_cancel₀ _ (by norm_num)
  refine isEfficientPolicy_detPolicy_of_score_max p₁ hp₁ sel (fun t a ↦ ?_) (fun t b ↦ ?_)
  · have htie : p₁ * (-table2CostComp1 3) + Real.log (table2RelComp1 3) =
        p₁ * (-table2CostComp1 4) + Real.log (table2RelComp1 4) := by
      rw [table2CostComp1_3, table2CostComp1_4, table2RelComp1_3, table2RelComp1_4]
      linarith
    have hle3 : p₁ * (-table2CostComp1 a) + Real.log (table2RelComp1 a) ≤
        p₁ * (-table2CostComp1 3) + Real.log (table2RelComp1 3) :=
      le_trans (score_comp1_le_max p₁ hp₁ a) (max_le le_rfl htie.ge)
    rcases hc1 t with h | h
    · rwa [h]
    · rw [h, ← htie]; exact hle3
  · rw [hc2 t]
    refine le_trans (score_comp2_le_max p₁ hp₁ b) (max_le le_rfl (max_le ?_ ?_))
    · rw [table2CostComp2_1, table2CostComp2_2, table2RelComp2_1, table2RelComp2_2]; linarith
    · rw [table2CostComp2_1, table2CostComp2_4, table2RelComp2_1, table2RelComp2_4]; linarith

private lemma table2_regime3_efficient {sel : table2VMDP.DetSelector}
    (hc1 : ∀ t, sel t 0 = 4) (hc2 : ∀ t, sel t 1 = 1 ∨ sel t 1 = 2) :
    table2VMDP.IsEfficientPolicy (table2VMDP.detPolicy sel) := by
  let p₁ : ℝ := Real.log (79 / 46 : ℝ) / (3 / 100 : ℝ)
  have hp₁ : 0 < p₁ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  obtain ⟨hd1, hd2, hd3, hs1, hs2⟩ := table2_log_slope_facts
  have hp1_mul : p₁ * (3 / 100 : ℝ) = Real.log (79 / 46 : ℝ) := div_mul_cancel₀ _ (by norm_num)
  refine isEfficientPolicy_detPolicy_of_score_max p₁ hp₁ sel (fun t a ↦ ?_) (fun t b ↦ ?_)
  · rw [hc1 t]
    refine le_trans (score_comp1_le_max p₁ hp₁ a) (max_le ?_ le_rfl)
    rw [table2CostComp1_3, table2CostComp1_4, table2RelComp1_3, table2RelComp1_4]
    linarith
  · have htie : p₁ * (-table2CostComp2 1) + Real.log (table2RelComp2 1) =
        p₁ * (-table2CostComp2 2) + Real.log (table2RelComp2 2) := by
      rw [table2CostComp2_1, table2CostComp2_2, table2RelComp2_1, table2RelComp2_2]
      linarith
    have h4le1 : p₁ * (-table2CostComp2 4) + Real.log (table2RelComp2 4) ≤
        p₁ * (-table2CostComp2 1) + Real.log (table2RelComp2 1) := by
      rw [table2CostComp2_1, table2CostComp2_4, table2RelComp2_1, table2RelComp2_4]
      linarith
    have hle1 : p₁ * (-table2CostComp2 b) + Real.log (table2RelComp2 b) ≤
        p₁ * (-table2CostComp2 1) + Real.log (table2RelComp2 1) :=
      le_trans (score_comp2_le_max p₁ hp₁ b) (max_le le_rfl (max_le htie.ge h4le1))
    rcases hc2 t with h | h
    · rwa [h]
    · rw [h, ← htie]; exact hle1

/-! ### Exact Characterization and Structural Properties of `table2VMDP` -/

/-- Exact characterization of all efficient deterministic policies of `table2VMDP`: a deterministic
policy `detPolicy sel` is Pareto efficient if and only if `sel` belongs to the ten-element set
`table3Selectors`. -/
theorem table2VMDP_isEfficientPolicy_detPolicy_iff (sel : table2VMDP.DetSelector) :
    table2VMDP.IsEfficientPolicy (table2VMDP.detPolicy sel) ↔ sel ∈ table3Selectors := by
  constructor
  · intro heff
    have ha0 := table2_comp1_mem_of_efficient heff 0
    have ha1 := table2_comp1_mem_of_efficient heff 1
    have hb0 := table2_comp2_mem_of_efficient heff 0
    have hb1 := table2_comp2_mem_of_efficient heff 1
    rw [eq_mkTable2Selector sel, table3Selectors_def]
    rcases ha0 with h00 | h00 <;> rcases ha1 with h10 | h10 <;>
      rcases hb0 with h01 | h01 | h01 <;> rcases hb1 with h11 | h11 | h11
    · simp [h00, h10, h01, h11]
    · exact absurd (table2_not_three_and_two heff h00 h11) id
    · simp [h00, h10, h01, h11]
    · exact absurd (table2_not_three_and_two heff h00 h01) id
    · exact absurd (table2_not_three_and_two heff h00 h01) id
    · exact absurd (table2_not_three_and_two heff h00 h01) id
    · simp [h00, h10, h01, h11]
    · exact absurd (table2_not_comp2_four_and_two heff h01 h11) id
    · simp [h00, h10, h01, h11]
    · simp [h00, h10, h01, h11]
    · exact absurd (table2_not_three_and_two heff h00 h11) id
    · exact absurd (table2_not_four_and_four heff h10 h11) id
    · exact absurd (table2_not_three_and_two heff h00 h01) id
    · exact absurd (table2_not_three_and_two heff h00 h01) id
    · exact absurd (table2_not_four_and_four heff h10 h11) id
    · exact absurd (table2_not_four_and_four heff h10 h01) id
    · exact absurd (table2_not_four_and_four heff h10 h01) id
    · exact absurd (table2_not_four_and_four heff h10 h01) id
    · simp [h00, h10, h01, h11]
    · exact absurd (table2_not_three_and_two heff h10 h11) id
    · exact absurd (table2_not_four_and_four heff h00 h11) id
    · exact absurd (table2_not_three_and_two heff h10 h01) id
    · exact absurd (table2_not_three_and_two heff h10 h01) id
    · exact absurd (table2_not_four_and_four heff h00 h11) id
    · exact absurd (table2_not_four_and_four heff h00 h01) id
    · exact absurd (table2_not_four_and_four heff h00 h01) id
    · exact absurd (table2_not_four_and_four heff h00 h01) id
    · simp [h00, h10, h01, h11]
    · simp [h00, h10, h01, h11]
    · exact absurd (table2_not_four_and_four heff h00 h11) id
    · simp [h00, h10, h01, h11]
    · simp [h00, h10, h01, h11]
    · exact absurd (table2_not_four_and_four heff h00 h11) id
    · exact absurd (table2_not_four_and_four heff h00 h01) id
    · exact absurd (table2_not_four_and_four heff h00 h01) id
    · exact absurd (table2_not_four_and_four heff h00 h01) id
  · intro hmem
    rw [table3Selectors_def] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact table2_regime2_efficient (fun t ↦ by induction t using fin2_cases <;> simp)
        (fun t ↦ by induction t using fin2_cases <;> simp)
    · exact table2_regime2_efficient (fun t ↦ by induction t using fin2_cases <;> simp)
        (fun t ↦ by induction t using fin2_cases <;> simp)
    · exact table2_regime2_efficient (fun t ↦ by induction t using fin2_cases <;> simp)
        (fun t ↦ by induction t using fin2_cases <;> simp)
    · exact table2_regime1_efficient (fun t ↦ by induction t using fin2_cases <;> simp)
        (fun t ↦ by induction t using fin2_cases <;> simp)
    · exact table2_regime1_efficient (fun t ↦ by induction t using fin2_cases <;> simp)
        (fun t ↦ by induction t using fin2_cases <;> simp)
    · exact table2_regime1_efficient (fun t ↦ by induction t using fin2_cases <;> simp)
        (fun t ↦ by induction t using fin2_cases <;> simp)
    · exact table2_regime2_efficient (fun t ↦ by induction t using fin2_cases <;> simp)
        (fun t ↦ by induction t using fin2_cases <;> simp)
    · exact table2_regime3_efficient (fun t ↦ by induction t using fin2_cases <;> simp)
        (fun t ↦ by induction t using fin2_cases <;> simp)
    · exact table2_regime3_efficient (fun t ↦ by induction t using fin2_cases <;> simp)
        (fun t ↦ by induction t using fin2_cases <;> simp)
    · exact table2_regime3_efficient (fun t ↦ by induction t using fin2_cases <;> simp)
        (fun t ↦ by induction t using fin2_cases <;> simp)

/-- Every efficient deterministic policy of `table2VMDP` selects only the most reliable (`3`) or
cheapest (`4`) alternative for component `0`. -/
theorem table2VMDP_efficient_comp1_mem {sel : table2VMDP.DetSelector}
    (heff : table2VMDP.IsEfficientPolicy (table2VMDP.detPolicy sel)) (t : Fin 2) :
    sel t 0 = 3 ∨ sel t 0 = 4 :=
  table2_comp1_mem_of_efficient heff t

/-- Every efficient deterministic policy of `table2VMDP` selects only alternatives `1`, `2`, or `4`
for component `1`. -/
theorem table2VMDP_efficient_comp2_mem {sel : table2VMDP.DetSelector}
    (heff : table2VMDP.IsEfficientPolicy (table2VMDP.detPolicy sel)) (t : Fin 2) :
    sel t 1 = 1 ∨ sel t 1 = 2 ∨ sel t 1 = 4 :=
  table2_comp2_mem_of_efficient heff t

/-- Reversing the decision rules of `mkTable2Selector a₁ b₁ a₂ b₂` yields
`mkTable2Selector a₂ b₂ a₁ b₁` and preserves the vector value in `table2VMDP`. -/
theorem table2VMDP_policyValue_swap (a₁ b₁ a₂ b₂ : Fin 5) :
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector a₂ b₂ a₁ b₁)) =
      table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector a₁ b₁ a₂ b₂)) := by
  have hswap : mkTable2Selector a₂ b₂ a₁ b₁ =
      reverseDesignSelector (k₁ := 5) (k₂ := 5) (by decide) (by decide) (Or.inl (by decide))
        table2InitDist table2InitDist_pos table2InitDist_sum table2Cost table2Rel
        (mkTable2Selector a₁ b₁ a₂ b₂) := by
    funext t s
    induction t using fin2_cases <;> induction s using fin2_cases <;> rfl
  rw [hswap, ← reverseDesignPolicy_detPolicy]
  exact designVMDP_policyValue_reverse _ _ _ _ _ _ _ _ rfl _

/-- Exact negative expected total costs of the ten efficient deterministic policies of
`table2VMDP`. -/
theorem table2VMDP_efficient_costs :
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 4 1 4 1)) 0 = -71 / 100 ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 3 1 4 1)) 0 = -173 / 200 ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 3 1 3 1)) 0 = -102 / 100 ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 3 4 3 1)) 0 = -130 / 100 ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 3 4 3 4)) 0 = -158 / 100 ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 3 1 3 4)) 0 = -130 / 100 ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 4 1 3 1)) 0 = -173 / 200 ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 4 1 4 2)) 0 = -139 / 200 ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 4 2 4 2)) 0 = -68 / 100 ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 4 2 4 1)) 0 = -139 / 200 := by
  simp only [table2VMDP_policyValue_mkTable2Selector_zero, table2CostComp1_3, table2CostComp1_4,
    table2CostComp2_1, table2CostComp2_2, table2CostComp2_4]
  norm_num

/-- Exact expected log-reliabilities of the ten efficient deterministic policies of
`table2VMDP`. -/
theorem table2VMDP_efficient_logReliabilities :
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 4 1 4 1)) 1 =
      Real.log (1343 / 2500) ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 3 1 4 1)) 1 =
      (1 / 2 : ℝ) * (Real.log (6399 / 10000) + Real.log (1343 / 2500)) ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 3 1 3 1)) 1 =
      Real.log (6399 / 10000) ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 3 4 3 1)) 1 =
      (1 / 2 : ℝ) * (Real.log (6399 / 10000) + Real.log (729 / 1000)) ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 3 4 3 4)) 1 =
      Real.log (729 / 1000) ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 3 1 3 4)) 1 =
      (1 / 2 : ℝ) * (Real.log (6399 / 10000) + Real.log (729 / 1000)) ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 4 1 3 1)) 1 =
      (1 / 2 : ℝ) * (Real.log (6399 / 10000) + Real.log (1343 / 2500)) ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 4 1 4 2)) 1 =
      (1 / 2 : ℝ) * (Real.log (1343 / 2500) + Real.log (391 / 1250)) ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 4 2 4 2)) 1 =
      Real.log (391 / 1250) ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 4 2 4 1)) 1 =
      (1 / 2 : ℝ) * (Real.log (1343 / 2500) + Real.log (391 / 1250)) := by
  simp only [table2VMDP_policyValue_mkTable2Selector_one, table2RelComp1_3, table2RelComp1_4,
    table2RelComp2_1, table2RelComp2_2, table2RelComp2_4]
  norm_num
  repeat' constructor
  all_goals ring

/-- Exact value equalities for the three non-stationary reversal pairs among the ten efficient
deterministic policies of `table2VMDP`. -/
theorem table2VMDP_reversal_pairs :
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 4 1 3 1)) =
      table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 3 1 4 1)) ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 3 1 3 4)) =
      table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 3 4 3 1)) ∧
    table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 4 2 4 1)) =
      table2VMDP.policyValue (table2VMDP.detPolicy (mkTable2Selector 4 1 4 2)) :=
  ⟨table2VMDP_policyValue_swap 3 1 4 1,
   table2VMDP_policyValue_swap 3 4 3 1,
   table2VMDP_policyValue_swap 4 1 4 2⟩

end Papers.arxiv_2502_13697
