module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad El-Taha, "Classification of
   Discrete-Time Queues", arXiv:2509.01696 (arXiv:2509.01696v1),
   https://arxiv.org/abs/2509.01696. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.DiscreteBirthDeath
public import Papers.arxiv_2509_01696.SchedulingCoherence

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Birth–Death Queues across Coherence Classes

This module formalizes Section 5 (`\label{sec:LLbdq}`, lines 760–927) of Muhammad El-Taha,
*Classification of Discrete-Time Queues* (`arXiv:2509.01696v1`, `Classification-DTQ-Aug25.TEX`),
under standard Lean axioms:

1. **General discrete-time birth–death systems across observation epochs (Subsection 5.1,
   lines 768–797)**: the cut-edge generalized birth–death equations, their
   equivalence with global balance for `ProbabilityTheory.discreteBDTransition` at every
   scheduling rule and observation epoch, the product-form stationary distribution and
   empty-system normalization, and
   stationarity, reversibility, and uniqueness for `ProbabilityTheory.discreteBDKernel`.
2. **Class-indexed `B/Geom/1` birth–death parameters, Theorem 5.1, general mean queue length, and
   Theorem 5.2 (Subsection 5.1, lines 798–861)**: the Bernoulli arrival sequence `bGeomArrival`,
   the repaired class-indexed service completion sequence `bGeomService` and step ratios
   `bGeomGammaZero` and `bGeomGammaOne`, genuine-carrier counterexamples for both compiled
   discrepancies (`erratum_theorem_5_1_superCoherent_counterexample` and
   `erratum_section_5_1_mean_formula_counterexample`), the repaired two-threshold stationary law
   (`theorem_5_1_bGeom1_all_classes`), the repaired
   two-threshold mean queue length (`bGeom1_general_mean_queue_length`), the explicit closed-form
   laws and Little's law means for coherent, sub-coherent, and super-coherent queues
   (`theorem_5_2_bGeom1_three_classes`), and invariance across `(SchedulingRule, ObservationEpoch)`
   regimes within each class, including the `EAS` and `LA-DF` potential pre-arrival coincidence
   with the sub-coherent geometric law (`bGeom1_eas_laDF_preArrival_eq_subCoherent`).
3. **Unified coherent and sub-coherent one-threshold formulas and server utilization remark
   (Subsection 5.2, lines 864–927)**: the boundary-parameterized service sequence
   `bGeomOneThresholdService` unifying $\beta(0) = 0$ and $\beta(0) = \beta$, the stationary
   distribution, the step-by-step mean queue length derivation and
   specialization, the empty-system and positive-occupancy probabilities, and the comparison
   against server utilization $U = \alpha / \beta$ and
   server idle probability $I = 1 - \rho$, proving equality at
   $\beta(0) = 0$ and strict inequality $\pi(0) = 1 - \gamma > 1 - \rho$ and
   $1 - \pi(0) = \gamma < \rho$ at $\beta(0) = \beta$ (`bGeom1_subCoherent_idle_strict_gt`).

## Main declarations

- `Papers.arxiv_2509_01696.generalized_birth_death_epoch_balance`,
  `discreteBDNormConst_eq_one_add_tsum_succ`, `generalized_birth_death_product_solution`,
  `generalized_birth_death_kernel_uniqueness`.
- `Papers.arxiv_2509_01696.bGeomArrival`, `bGeomService`, `bGeomGammaZero`, `bGeomGammaOne`,
  `paperSuperCoherentService`, `erratum_theorem_5_1_superCoherent_counterexample`,
  `paperSuperCoherentService_zero_lt`, `theorem_5_1_bGeom1_all_classes`.
- `Papers.arxiv_2509_01696.paperTwoThresholdMean`,
  `erratum_section_5_1_mean_formula_counterexample`, `bGeom1_general_mean_queue_length`.
- `Papers.arxiv_2509_01696.bGeom1_coherent_stationary`, `bGeom1_subCoherent_stationary`,
  `bGeom1_superCoherent_stationary`, `theorem_5_2_bGeom1_three_classes`,
  `bGeomRegimeStationary`, `bGeomRegimeStationary_eq_of_same_class`,
  `bGeom1_eas_laDF_preArrival_eq_subCoherent`.
- `Papers.arxiv_2509_01696.bGeomOneThresholdService`, `bGeomOneThreshold_stationary`,
  `bGeomOneThreshold_mean_queue_length`, `bGeomOneThreshold_occupancy_probabilities`,
  `bGeomOneThreshold_server_utilization_remark`, `bGeom1_subCoherent_idle_strict_gt`.

## Source correspondence

All references below point to `Classification-DTQ-Aug25.TEX`
(`arXiv:2509.01696v1`):

- Subsection 5.1, Generalized Birth–Death Equations (`\label{sec:LLbdq}`, lines 768–797):
  `generalized_birth_death_epoch_balance`, `discreteBDRatio_paper_form`,
  `discreteBDNormConst_eq_one_add_tsum_succ`, `generalized_birth_death_product_solution`,
  `generalized_birth_death_kernel_uniqueness`.
- Subsection 5.1, `B/Geom/1` Parameters & Theorem 5.1 (`\label{thm:all}`,
  lines 798–823): `bGeomArrival`, `bGeomService`, `bGeomService_tail_eq_inv_posGeomMean`,
  `bGeomGammaZero`, `bGeomGammaOne`, `bGeom_step_ratios`, `paperSuperCoherentService`,
  `paperSuperCoherentService_step_ratios`, `erratum_theorem_5_1_superCoherent_counterexample`,
  `paperSuperCoherentService_zero_lt`, `theorem_5_1_bGeom1_all_classes`.
- Subsection 5.1, General Stationary Mean Queue Length $L$ (lines 825–830):
  `paperTwoThresholdMean`, `erratum_section_5_1_mean_formula_counterexample`,
  `bGeom1_general_mean_queue_length`.
- Subsection 5.1, Theorem 5.2 & Regime Invariance (`\label{eq:bd-coh}`, lines 832–861):
  `bGeom1_coherent_stationary`,
  `bGeom1_subCoherent_stationary`, `bGeom1_superCoherent_stationary`,
  `theorem_5_2_bGeom1_three_classes`, `bGeomRegimeStationary`,
  `bGeomRegimeStationary_eq_of_same_class`, `bGeom1_eas_laDF_preArrival_eq_subCoherent`.
- Subsection 5.2, Coherent and Sub-Coherent Unified Formulas & Server Utilization Remark
  (`\label{eq:bd-gbd1}`,
  lines 864–927): `bGeomOneThresholdService`, `bGeomOneThresholdService_zero_eq_coherent`,
  `bGeomOneThresholdService_self_eq_subCoherent`, `bGeomOneThreshold_stationary`,
  `bGeomOneThreshold_mean_queue_length`, `bGeomOneThreshold_occupancy_probabilities`,
  `bGeomOneThreshold_server_utilization_remark`, `bGeom1_subCoherent_idle_strict_gt`.

## Formalization Notes

1. **Super-coherent `B/Geom/1` state-`1` service completion probability in Subsection 5.1
   (`arXiv:2509.01696v1`, line 801 and Theorem 5.1 `\label{thm:all}` line 822)**: line 801 sets
   $\beta(1) = \frac{\beta(1 - \alpha)}{1 + \beta}$ for super-coherent systems, which in
   (` \label{eq:gbdeqs}`) multiplies $(1 - \alpha)$ a second time and produces line 822's ratios
   $\gamma(0) = \frac{\alpha(1 + \beta)}{\beta(1 - \alpha)^2}$ and
   $\gamma(1) = \frac{\alpha(1 + \alpha\beta)}{\beta(1 - \alpha)(1 + \beta)}$
   (`paperSuperCoherentService`, `paperSuperCoherentService_step_ratios`). Under all standing
   assumptions $0 < \alpha < \beta < 1$ (for instance $\alpha = 1 / 4, \beta = 1 / 2$), the
   resulting stationary distribution on `ProbabilityTheory.discreteBDStationary` gives
   $\pi(0) = 3 / 10 \ne 3 / 8 = (1 - \alpha)(1 - \rho)$ (contradicting Theorem 5.2(iii)
   `\label{eq:bd-super}`) and mean queue length $L = 23 / 20 \ne 1 = \alpha(W + 1)$
   (contradicting Theorem 4.2(iii) `\label{eq:Lsup}`; see
   `erratum_theorem_5_1_superCoherent_counterexample` and `paperSuperCoherentService_zero_lt`).
   Restoring the un-duplicated state-`1` completion parameter $\beta(1) = \frac{\beta}{1 + \beta}$
   in `bGeomService` yields $\gamma(0) = \frac{\alpha(1 + \beta)}{\beta(1 - \alpha)}$ and
   $\gamma(1) = \frac{\alpha}{\beta(1 - \alpha)(1 + \beta)}$, from which Theorem 5.1, Theorem
   5.2(iii), and Little's law $L = \alpha(W + 1)$ hold identically
   (`theorem_5_1_bGeom1_all_classes`, `bGeom1_superCoherent_stationary`).
2. **Displayed general mean queue-length expression in Subsection 5.1 (`arXiv:2509.01696v1`,
   lines 828–829)**: in simplifying $\sum_{n = 2}^\infty n \gamma^{n - 2} =
   \frac{1 - (1 - \gamma)^2}{\gamma(1 - \gamma)^2} = \frac{2 - \gamma}{(1 - \gamma)^2}$, lines
   828–829 write $1 - \gamma(1 - \gamma)^2$ in place of $1 - (1 - \gamma)^2$ (with denominator
   $\gamma(1 - \gamma)^2 D$, modeled in `paperTwoThresholdMean`). On the sub-coherent `B/Geom/1`
   queue with $\alpha = 1 / 3, \beta = 1 / 2$ ($\gamma_0 = \gamma_1 = \gamma = 1 / 2$), the actual
   stationary mean queue length is $1$, whereas `paperTwoThresholdMean` evaluates to $9 / 8 \ne 1$
   (`erratum_section_5_1_mean_formula_counterexample`). The sharp simplified formula is
   $\frac{\gamma(0)(1 - \gamma)^2 + \gamma(0)\gamma(1)(2 - \gamma)}{(1 - \gamma)
   [1 - \gamma + \gamma(0) - \gamma(0)\gamma + \gamma(0)\gamma(1)]}$
   (`bGeom1_general_mean_queue_length`).
-/

public section

namespace Papers.arxiv_2509_01696

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Subsection 5.1: Generalized birth–death equations and product-form stationary law -/

/-- Equivalence between the cut-edge birth–death equations and global balance for the one-step
birth–death transition matrix at any scheduling rule and observation epoch. -/
theorem generalized_birth_death_epoch_balance (sr : SchedulingRule) (ep : ObservationEpoch)
    (α β : SchedulingRule → ObservationEpoch → ℕ → ℝ) (π : ℕ → ℝ) :
    (IsDiscreteBDCutBalanced (α sr ep) (β sr ep) π ↔
      ∀ n : ℕ, α sr ep n * (1 - β sr ep n) * π n =
        (1 - α sr ep (n + 1)) * β sr ep (n + 1) * π (n + 1)) ∧
    (IsDiscreteBDCutBalanced (α sr ep) (β sr ep) π ↔
      ∀ y : ℕ, (∑' x : ℕ, π x * discreteBDTransition (α sr ep) (β sr ep) x y) = π y) :=
  ⟨isDiscreteBDCutBalanced_iff (α sr ep) (β sr ep) π,
    isDiscreteBDCutBalanced_iff_global_balance (α sr ep) (β sr ep) π⟩

/-- Step ratio identity with service completion factor written first in the denominator. -/
theorem discreteBDRatio_paper_form (α β : ℕ → ℝ) (j : ℕ) :
    discreteBDRatio α β j = α j * (1 - β j) / (β (j + 1) * (1 - α (j + 1))) := by
  rw [discreteBDRatio_apply, mul_comm (1 - α (j + 1)) (β (j + 1))]

/-- Decomposition of the birth–death normalization constant into $1$ plus the positive-index sum
of finite step-ratio products $\sum_{k = 1}^\infty \prod_{j = 0}^{k - 1} \gamma(j)$. -/
theorem discreteBDNormConst_eq_one_add_tsum_succ {α β : ℕ → ℝ}
    (hsum : Summable (discreteBDWeight α β)) :
    discreteBDNormConst α β =
      1 + ∑' k : ℕ, ∏ j ∈ Finset.range (k + 1), discreteBDRatio α β j := by
  rw [discreteBDNormConst_def, hsum.tsum_eq_zero_add, discreteBDWeight_zero]
  congr 1

/-- Product-form stationary distribution, empty-state normalization, and global-balance uniqueness
for a state-dependent discrete-time birth–death chain at any scheduling rule and observation
epoch. -/
theorem generalized_birth_death_product_solution (sr : SchedulingRule) (ep : ObservationEpoch)
    {α β : SchedulingRule → ObservationEpoch → ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α sr ep n ∧ α sr ep n < 1)
    (hβ0 : 0 ≤ β sr ep 0 ∧ β sr ep 0 ≤ 1)
    (hβ_pos : ∀ n, 0 < β sr ep (n + 1) ∧ β sr ep (n + 1) ≤ 1)
    (hsum : Summable (discreteBDWeight (α sr ep) (β sr ep))) :
    IsDiscreteBDCutBalanced (α sr ep) (β sr ep) (discreteBDStationary (α sr ep) (β sr ep)) ∧
    (∀ n : ℕ, discreteBDStationary (α sr ep) (β sr ep) n =
      (∏ j ∈ Finset.range n, discreteBDRatio (α sr ep) (β sr ep) j) *
        discreteBDStationary (α sr ep) (β sr ep) 0) ∧
    discreteBDStationary (α sr ep) (β sr ep) 0 =
      (1 + ∑' k : ℕ, ∏ j ∈ Finset.range (k + 1), discreteBDRatio (α sr ep) (β sr ep) j)⁻¹ ∧
    (∀ ν : ℕ → ℝ, HasSum ν 1 →
      (∀ y : ℕ, (∑' x : ℕ, ν x * discreteBDTransition (α sr ep) (β sr ep) x y) = ν y) →
        ν = discreteBDStationary (α sr ep) (β sr ep)) := by
  have hγ := discreteBDRatio_nonneg_of_pos_den hα hβ0 hβ_pos
  refine ⟨isDiscreteBDCutBalanced_discreteBDStationary hα hβ0 hβ_pos hsum, fun n ↦ ?_, ?_,
    fun ν hν hgb ↦ eq_discreteBDStationary_of_global_balance hα hβ0 hβ_pos hsum hν hgb⟩
  · rw [discreteBDStationary_of_summable hγ hsum n,
      discreteBDStationary_of_summable hγ hsum 0, discreteBDWeight_zero, discreteBDWeight_def]
    ring
  · rw [discreteBDStationary_of_summable hγ hsum 0, discreteBDWeight_zero, one_div,
      discreteBDNormConst_eq_one_add_tsum_succ hsum]

/-- Measure-level reversibility, stationarity, and uniqueness of the product stationary measure for
the countable-state birth–death Markov kernel at any scheduling rule and observation epoch. -/
theorem generalized_birth_death_kernel_uniqueness (sr : SchedulingRule) (ep : ObservationEpoch)
    {α β : SchedulingRule → ObservationEpoch → ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α sr ep n ∧ α sr ep n < 1)
    (hβ0 : 0 ≤ β sr ep 0 ∧ β sr ep 0 ≤ 1)
    (hβ_pos : ∀ n, 0 < β sr ep (n + 1) ∧ β sr ep (n + 1) ≤ 1)
    (hsum : Summable (discreteBDWeight (α sr ep) (β sr ep))) :
    (discreteBDKernel (discreteBD_mem_Icc_of_lt_one hα)
      (discreteBD_mem_Icc_of_pos_succ hβ0 hβ_pos)).IsReversible
      (discreteBDStationaryMeasure (discreteBDRatio_nonneg_of_pos_den hα hβ0 hβ_pos) hsum) ∧
    (discreteBDKernel (discreteBD_mem_Icc_of_lt_one hα)
      (discreteBD_mem_Icc_of_pos_succ hβ0 hβ_pos)).Invariant
      (discreteBDStationaryMeasure (discreteBDRatio_nonneg_of_pos_den hα hβ0 hβ_pos) hsum) ∧
    ∀ (μ : Measure ℕ) [IsProbabilityMeasure μ],
      (discreteBDKernel (discreteBD_mem_Icc_of_lt_one hα)
        (discreteBD_mem_Icc_of_pos_succ hβ0 hβ_pos)).Invariant μ →
      μ = discreteBDStationaryMeasure (discreteBDRatio_nonneg_of_pos_den hα hβ0 hβ_pos) hsum :=
  ⟨isReversible_discreteBDKernel hα hβ0 hβ_pos hsum,
    invariant_discreteBDKernel hα hβ0 hβ_pos hsum,
    fun _ _ hinv ↦ eq_discreteBDStationaryMeasure_of_invariant hα hβ0 hβ_pos hsum hinv⟩

/-! ### Subsection 5.1: `B/Geom/1` class parameters, Errata 1 & 2, and Theorem 5.1 -/

/-- State-independent Bernoulli slot arrival probability sequence $\alpha(n) = \alpha$. -/
def bGeomArrival (α : ℝ) : ℕ → ℝ := fun _ ↦ α

lemma bGeomArrival_def (α : ℝ) : bGeomArrival α = fun _ ↦ α := by rfl

@[simp, grind =]
lemma bGeomArrival_apply (α : ℝ) (n : ℕ) : bGeomArrival α n = α := by rfl

/-- Repaired class-indexed service completion probability sequence $\beta(n)$ of a `B/Geom/1`
discrete-time queue across the coherent, sub-coherent, and super-coherent classes. -/
noncomputable def bGeomService : CoherenceClass → ℝ → ℕ → ℝ
  | .coherent, _, 0 => 0
  | .coherent, β, _ + 1 => β
  | .subCoherent, β, _ => β
  | .superCoherent, _, 0 => 0
  | .superCoherent, β, 1 => β / (1 + β)
  | .superCoherent, β, _ + 2 => β

lemma bGeomService_def (c : CoherenceClass) (β : ℝ) :
    bGeomService c β = fun n ↦ match c, n with
      | .coherent, 0 => 0
      | .coherent, _ + 1 => β
      | .subCoherent, _ => β
      | .superCoherent, 0 => 0
      | .superCoherent, 1 => β / (1 + β)
      | .superCoherent, _ + 2 => β := by
  ext n; rcases c <;> rcases n with _ | _ | _ <;> rfl

@[simp, grind =]
lemma bGeomService_coherent_zero (β : ℝ) : bGeomService .coherent β 0 = 0 := by rfl

@[simp, grind =]
lemma bGeomService_coherent_succ (β : ℝ) (n : ℕ) : bGeomService .coherent β (n + 1) = β := by rfl

@[simp, grind =]
lemma bGeomService_subCoherent_apply (β : ℝ) (n : ℕ) :
    bGeomService .subCoherent β n = β := by rfl

@[simp, grind =]
lemma bGeomService_superCoherent_zero (β : ℝ) : bGeomService .superCoherent β 0 = 0 := by rfl

@[simp, grind =]
lemma bGeomService_superCoherent_one (β : ℝ) :
    bGeomService .superCoherent β 1 = β / (1 + β) := by rfl

@[simp, grind =]
lemma bGeomService_superCoherent_add_two (β : ℝ) (n : ℕ) :
    bGeomService .superCoherent β (n + 2) = β := by rfl

/-- For every coherence class and every state $n \ge 2$, the `B/Geom/1` service completion
probability equals the reciprocal of the mean of `posGeomPMF`. -/
theorem bGeomService_tail_eq_inv_posGeomMean (c : CoherenceClass) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (n : ℕ) :
    bGeomService c β (n + 2) = (∑' m : ℕ, (m : ℝ) * (posGeomPMF hβ0 hβ1 m).toReal)⁻¹ := by
  rw [tsum_posGeomPMF_mean hβ0 hβ1, one_div, inv_inv]
  rcases c <;> simp

/-- Initial step ratio $\gamma(0)$ of the repaired `B/Geom/1` queue for each coherence class. -/
noncomputable def bGeomGammaZero (c : CoherenceClass) (α β : ℝ) : ℝ :=
  match c with
  | .coherent => α / (β * (1 - α))
  | .subCoherent => α * (1 - β) / (β * (1 - α))
  | .superCoherent => α * (1 + β) / (β * (1 - α))

lemma bGeomGammaZero_def (c : CoherenceClass) (α β : ℝ) :
    bGeomGammaZero c α β = match c with
      | .coherent => α / (β * (1 - α))
      | .subCoherent => α * (1 - β) / (β * (1 - α))
      | .superCoherent => α * (1 + β) / (β * (1 - α)) := by rfl

@[simp, grind =]
lemma bGeomGammaZero_coherent (α β : ℝ) :
    bGeomGammaZero .coherent α β = α / (β * (1 - α)) := by rfl

@[simp, grind =]
lemma bGeomGammaZero_subCoherent (α β : ℝ) :
    bGeomGammaZero .subCoherent α β = α * (1 - β) / (β * (1 - α)) := by rfl

@[simp, grind =]
lemma bGeomGammaZero_superCoherent (α β : ℝ) :
    bGeomGammaZero .superCoherent α β = α * (1 + β) / (β * (1 - α)) := by rfl

/-- Second step ratio $\gamma(1)$ of the repaired `B/Geom/1` queue for each coherence class. -/
noncomputable def bGeomGammaOne (c : CoherenceClass) (α β : ℝ) : ℝ :=
  match c with
  | .coherent => α * (1 - β) / (β * (1 - α))
  | .subCoherent => α * (1 - β) / (β * (1 - α))
  | .superCoherent => α / (β * (1 - α) * (1 + β))

lemma bGeomGammaOne_def (c : CoherenceClass) (α β : ℝ) :
    bGeomGammaOne c α β = match c with
      | .coherent => α * (1 - β) / (β * (1 - α))
      | .subCoherent => α * (1 - β) / (β * (1 - α))
      | .superCoherent => α / (β * (1 - α) * (1 + β)) := by rfl

@[simp, grind =]
lemma bGeomGammaOne_coherent (α β : ℝ) :
    bGeomGammaOne .coherent α β = α * (1 - β) / (β * (1 - α)) := by rfl

@[simp, grind =]
lemma bGeomGammaOne_subCoherent (α β : ℝ) :
    bGeomGammaOne .subCoherent α β = α * (1 - β) / (β * (1 - α)) := by rfl

@[simp, grind =]
lemma bGeomGammaOne_superCoherent (α β : ℝ) :
    bGeomGammaOne .superCoherent α β = α / (β * (1 - α) * (1 + β)) := by rfl

private lemma bGeomArrival_bounds {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) (n : ℕ) :
    0 ≤ bGeomArrival α n ∧ bGeomArrival α n < 1 :=
  ⟨hα0, lt_of_lt_of_le hαβ hβ1⟩

private lemma bGeomService_zero_bounds (c : CoherenceClass) {α β : ℝ} (hα0 : 0 ≤ α)
    (hαβ : α < β) (hβ1 : β ≤ 1) :
    0 ≤ bGeomService c β 0 ∧ bGeomService c β 0 ≤ 1 := by
  have hβ0 : 0 < β := lt_of_le_of_lt hα0 hαβ
  rcases c <;> simp [hβ0.le, hβ1]

private lemma bGeomService_succ_bounds (c : CoherenceClass) {α β : ℝ} (hα0 : 0 ≤ α)
    (hαβ : α < β) (hβ1 : β ≤ 1) (n : ℕ) :
    0 < bGeomService c β (n + 1) ∧ bGeomService c β (n + 1) ≤ 1 := by
  have hβ0 : 0 < β := lt_of_le_of_lt hα0 hαβ
  have h1β : 0 < 1 + β := by linarith
  rcases c with _ | _ | _
  · simp [hβ0, hβ1]
  · simp [hβ0, hβ1]
  · rcases n with _ | m
    · simp only [zero_add, bGeomService_superCoherent_one]
      exact ⟨div_pos hβ0 h1β, (div_le_one h1β).mpr (by linarith)⟩
    · simp [hβ0, hβ1]

/-- Evaluation of the birth–death step ratios $\gamma(0)$, $\gamma(1)$, and $\gamma(j)$ ($j \ge 2$)
associated with `bGeomArrival` and `bGeomService`. -/
theorem bGeom_step_ratios (c : CoherenceClass) {α β : ℝ} (hβ0 : 0 < β) (hα1 : α < 1) :
    discreteBDRatio (bGeomArrival α) (bGeomService c β) 0 = bGeomGammaZero c α β ∧
    discreteBDRatio (bGeomArrival α) (bGeomService c β) 1 = bGeomGammaOne c α β ∧
    ∀ j : ℕ, 2 ≤ j → discreteBDRatio (bGeomArrival α) (bGeomService c β) j =
      α * (1 - β) / (β * (1 - α)) := by
  have hβ_ne : β ≠ 0 := hβ0.ne'
  have h1α_ne : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have h1β_ne : 1 + β ≠ 0 := by linarith
  refine ⟨?_, ?_, fun j hj ↦ ?_⟩
  · rcases c with _ | _ | _
    · rw [discreteBDRatio_apply]; simp [mul_comm (1 - α) β]
    · rw [discreteBDRatio_apply]; simp [mul_comm (1 - α) β]
    · rw [discreteBDRatio_apply]; simp; field_simp [hβ_ne, h1α_ne, h1β_ne]
  · rcases c with _ | _ | _
    · rw [discreteBDRatio_apply]; simp [mul_comm (1 - α) β]
    · rw [discreteBDRatio_apply]; simp [mul_comm (1 - α) β]
    · rw [discreteBDRatio_apply]; simp; field_simp [hβ_ne, h1α_ne, h1β_ne]; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rcases c <;> rw [discreteBDRatio_apply] <;> simp [mul_comm (1 - α) β]

private lemma bGeom_gamma_bounds (c : CoherenceClass) {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β)
    (hβ1 : β ≤ 1) :
    0 ≤ bGeomGammaZero c α β ∧ 0 ≤ bGeomGammaOne c α β ∧
      0 ≤ α * (1 - β) / (β * (1 - α)) ∧ α * (1 - β) / (β * (1 - α)) < 1 := by
  have hβ0 : 0 < β := lt_of_le_of_lt hα0 hαβ
  have hα1 : α < 1 := lt_of_lt_of_le hαβ hβ1
  have hden : 0 < β * (1 - α) := mul_pos hβ0 (sub_pos.mpr hα1)
  have h1β : 0 < 1 + β := by linarith
  have htail0 : 0 ≤ α * (1 - β) / (β * (1 - α)) :=
    div_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hβ1)) hden.le
  have htail1 : α * (1 - β) / (β * (1 - α)) < 1 :=
    (div_lt_one hden).mpr (by nlinarith)
  refine ⟨?_, ?_, htail0, htail1⟩
  · rcases c with _ | _ | _
    · exact div_nonneg hα0 hden.le
    · exact htail0
    · exact div_nonneg (mul_nonneg hα0 h1β.le) hden.le
  · rcases c with _ | _ | _
    · exact htail0
    · exact htail0
    · exact div_nonneg hα0 (mul_pos hden h1β).le

/-- Unrepaired super-coherent service completion sequence setting $\beta(0) = 0$,
$\beta(1) = \frac{\beta(1 - \alpha)}{1 + \beta}$, and $\beta(n + 2) = \beta$. -/
noncomputable def paperSuperCoherentService (α β : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => β * (1 - α) / (1 + β)
  | _ + 2 => β

lemma paperSuperCoherentService_def (α β : ℝ) :
    paperSuperCoherentService α β = fun n ↦ match n with
      | 0 => 0
      | 1 => β * (1 - α) / (1 + β)
      | _ + 2 => β := by
  ext (_ | _ | _) <;> rfl

@[simp, grind =]
lemma paperSuperCoherentService_zero (α β : ℝ) : paperSuperCoherentService α β 0 = 0 := by rfl

@[simp, grind =]
lemma paperSuperCoherentService_one (α β : ℝ) :
    paperSuperCoherentService α β 1 = β * (1 - α) / (1 + β) := by rfl

@[simp, grind =]
lemma paperSuperCoherentService_add_two (α β : ℝ) (n : ℕ) :
    paperSuperCoherentService α β (n + 2) = β := by rfl

/-- Step ratios induced by `paperSuperCoherentService`, yielding the extra $(1 - \alpha)$ factor
in $\gamma(0) = \frac{\alpha(1 + \beta)}{\beta(1 - \alpha)^2}$ and
$\gamma(1) = \frac{\alpha(1 + \alpha\beta)}{\beta(1 - \alpha)(1 + \beta)}$. -/
theorem paperSuperCoherentService_step_ratios {α β : ℝ} (hβ0 : 0 < β) (hα1 : α < 1) :
    discreteBDRatio (bGeomArrival α) (paperSuperCoherentService α β) 0 =
      α * (1 + β) / (β * (1 - α) ^ 2) ∧
    discreteBDRatio (bGeomArrival α) (paperSuperCoherentService α β) 1 =
      α * (1 + α * β) / (β * (1 - α) * (1 + β)) ∧
    ∀ j : ℕ, 2 ≤ j → discreteBDRatio (bGeomArrival α) (paperSuperCoherentService α β) j =
      α * (1 - β) / (β * (1 - α)) := by
  have hβ_ne : β ≠ 0 := hβ0.ne'
  have h1α_ne : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have h1β_ne : 1 + β ≠ 0 := by linarith
  refine ⟨?_, ?_, fun j hj ↦ ?_⟩
  · rw [discreteBDRatio_apply]; simp; field_simp [hβ_ne, h1α_ne, h1β_ne]
  · rw [discreteBDRatio_apply]; simp; field_simp [hβ_ne, h1α_ne, h1β_ne]; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [discreteBDRatio_apply]; simp [mul_comm (1 - α) β]

/-- Concrete subcritical counterexample ($\alpha = 1 / 4, \beta = 1 / 2$) showing that
`paperSuperCoherentService` yields empty-system probability $3 / 10 \ne 3 / 8 =
(1 - \alpha)(1 - \rho)$ and stationary mean queue length $23 / 20 \ne 1 = \alpha(W + 1)$. -/
theorem erratum_theorem_5_1_superCoherent_counterexample :
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    Summable (discreteBDWeight (bGeomArrival (1 / 4))
      (paperSuperCoherentService (1 / 4) (1 / 2))) ∧
    discreteBDStationary (bGeomArrival (1 / 4))
      (paperSuperCoherentService (1 / 4) (1 / 2)) 0 = 3 / 10 ∧
    discreteBDStationary (bGeomArrival (1 / 4))
      (paperSuperCoherentService (1 / 4) (1 / 2)) 0 ≠
        (1 - (1 / 4 : ℝ)) * (1 - (1 / 4 : ℝ) / (1 / 2 : ℝ)) ∧
    (∑' n : ℕ, (n : ℝ) * discreteBDStationary (bGeomArrival (1 / 4))
      (paperSuperCoherentService (1 / 4) (1 / 2)) n) = 23 / 20 ∧
    (∑' n : ℕ, (n : ℝ) * discreteBDStationary (bGeomArrival (1 / 4))
      (paperSuperCoherentService (1 / 4) (1 / 2)) n) ≠
        (1 / 4 : ℝ) * ((1 - (1 / 4 : ℝ)) / ((1 / 2 : ℝ) - (1 / 4 : ℝ)) + 1) := by
  obtain ⟨h0, h1, hge⟩ := paperSuperCoherentService_step_ratios
    (α := (1 / 4 : ℝ)) (β := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h0' : discreteBDRatio (bGeomArrival (1 / 4))
      (paperSuperCoherentService (1 / 4) (1 / 2)) 0 = 4 / 3 := by
    rw [h0]; norm_num
  have h1' : discreteBDRatio (bGeomArrival (1 / 4))
      (paperSuperCoherentService (1 / 4) (1 / 2)) 1 = 1 / 2 := by
    rw [h1]; norm_num
  have hge' : ∀ j : ℕ, 2 ≤ j → discreteBDRatio (bGeomArrival (1 / 4))
      (paperSuperCoherentService (1 / 4) (1 / 2)) j = 1 / 3 := fun j hj ↦ by
    rw [hge j hj]; norm_num
  have hsum := summable_discreteBDWeight_of_two_threshold h0' h1' hge' (by norm_num) (by norm_num)
  have hp0 : discreteBDStationary (bGeomArrival (1 / 4))
      (paperSuperCoherentService (1 / 4) (1 / 2)) 0 = 3 / 10 := by
    rw [discreteBDStationary_eq_twoThresholdBDStationary h0' h1' hge'
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0,
      twoThresholdBDStationary_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hmean : (∑' n : ℕ, (n : ℝ) * discreteBDStationary (bGeomArrival (1 / 4))
      (paperSuperCoherentService (1 / 4) (1 / 2)) n) = 23 / 20 := by
    rw [tsum_discreteBDStationary_mean_of_two_threshold h0' h1' hge'
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, hsum, hp0, ?_, hmean, ?_⟩
  · rw [hp0]; norm_num
  · rw [hmean]; norm_num

/-- Universal strict discrepancy: across the entire open parameter region $0 < \alpha < \beta < 1$,
`paperSuperCoherentService` strictly underestimates the super-coherent empty-system probability
$(1 - \alpha)(1 - \alpha / \beta)$. -/
theorem paperSuperCoherentService_zero_lt {α β : ℝ} (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β < 1) :
    discreteBDStationary (bGeomArrival α) (paperSuperCoherentService α β) 0 <
      (1 - α) * (1 - α / β) := by
  have hβ0 : 0 < β := lt_trans hα0 hαβ
  have hα1 : α < 1 := lt_trans hαβ hβ1
  obtain ⟨h0, h1, hge⟩ := paperSuperCoherentService_step_ratios hβ0 hα1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 + β := by linarith
  have hden : 0 < β * (1 - α) := mul_pos hβ0 h1α
  have hγ0_nn : 0 ≤ α * (1 + β) / (β * (1 - α) ^ 2) :=
    div_nonneg (mul_nonneg hα0.le h1β.le) (mul_pos hβ0 (sq_pos_of_pos h1α)).le
  have hγ1_nn : 0 ≤ α * (1 + α * β) / (β * (1 - α) * (1 + β)) :=
    div_nonneg (mul_nonneg hα0.le (by nlinarith)) (mul_pos hden h1β).le
  have hγ_nn : 0 ≤ α * (1 - β) / (β * (1 - α)) :=
    div_nonneg (mul_nonneg hα0.le (sub_nonneg.mpr hβ1.le)) hden.le
  have hγ_lt : α * (1 - β) / (β * (1 - α)) < 1 := (div_lt_one hden).mpr (by nlinarith)
  rw [discreteBDStationary_eq_twoThresholdBDStationary h0 h1 hge hγ0_nn hγ1_nn hγ_nn hγ_lt 0,
    twoThresholdBDStationary_zero hγ0_nn hγ1_nn hγ_nn hγ_lt]
  set γ := α * (1 - β) / (β * (1 - α))
  set γ₀ := α * (1 + β) / (β * (1 - α) ^ 2)
  set γ₁ := α * (1 + α * β) / (β * (1 - α) * (1 + β))
  have h1γ : 1 - γ = (β - α) / (β * (1 - α)) := by
    dsimp [γ]; field_simp [hβ0.ne', h1α.ne']; ring
  have h1γ_pos : 0 < 1 - γ := by rw [h1γ]; exact div_pos (sub_pos.mpr hαβ) hden
  have hD_rep : (1 - γ) * (1 + α * (1 + β) / (β * (1 - α))) +
      (α * (1 + β) / (β * (1 - α))) * (α / (β * (1 - α) * (1 + β))) =
      1 / (1 - α) ^ 2 := by
    rw [h1γ]; field_simp [hβ0.ne', h1α.ne', h1β.ne']; ring
  have hγ0_gt : α * (1 + β) / (β * (1 - α)) < γ₀ := by
    dsimp [γ₀]
    have hnum : 0 < α * (1 + β) := mul_pos hα0 h1β
    have hsq : β * (1 - α) ^ 2 < β * (1 - α) := by nlinarith
    exact div_lt_div_of_pos_left hnum (mul_pos hβ0 (sq_pos_of_pos h1α)) hsq
  have hprod_gt : (α * (1 + β) / (β * (1 - α))) * (α / (β * (1 - α) * (1 + β))) < γ₀ * γ₁ := by
    have hlhs : (α * (1 + β) / (β * (1 - α))) * (α / (β * (1 - α) * (1 + β))) =
        α ^ 2 / (β ^ 2 * (1 - α) ^ 2) := by field_simp [hβ0.ne', h1α.ne', h1β.ne']
    have hrhs : γ₀ * γ₁ = α ^ 2 * (1 + α * β) / (β ^ 2 * (1 - α) ^ 3) := by
      dsimp [γ₀, γ₁]; field_simp [hβ0.ne', h1α.ne', h1β.ne']
    rw [hlhs, hrhs, div_lt_div_iff₀ (mul_pos (sq_pos_of_pos hβ0) (sq_pos_of_pos h1α))
      (mul_pos (sq_pos_of_pos hβ0) (pow_pos h1α 3))]
    have hgap : α ^ 2 * (β ^ 2 * (1 - α) ^ 3) <
        α ^ 2 * (1 + α * β) * (β ^ 2 * (1 - α) ^ 2) := by
      have hpos : 0 < α ^ 2 * β ^ 2 * (1 - α) ^ 2 := by positivity
      have hfactor : 1 - α < 1 + α * β := by nlinarith
      nlinarith
    exact hgap
  have hD_gt : 1 / (1 - α) ^ 2 < 1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁ := by
    have hexp : 1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁ = (1 - γ) * (1 + γ₀) + γ₀ * γ₁ := by ring
    rw [← hD_rep, hexp]
    exact add_lt_add (mul_lt_mul_of_pos_left (by linarith) h1γ_pos) hprod_gt
  have hrhs_eq : (1 - α) * (1 - α / β) = (1 - γ) / (1 / (1 - α) ^ 2) := by
    rw [h1γ]; field_simp [hβ0.ne', h1α.ne']
  rw [hrhs_eq]
  exact div_lt_div_of_pos_left h1γ_pos (div_pos one_pos (sq_pos_of_pos h1α)) hD_gt

/-- Repaired two-threshold stationary distribution and global-balance uniqueness for the `B/Geom/1`
queue across all three coherence classes. -/
theorem theorem_5_1_bGeom1_all_classes (c : CoherenceClass) {α β : ℝ} (hα0 : 0 ≤ α)
    (hαβ : α < β) (hβ1 : β ≤ 1) :
    let γ := α * (1 - β) / (β * (1 - α))
    let γ₀ := bGeomGammaZero c α β
    let γ₁ := bGeomGammaOne c α β
    let π := discreteBDStationary (bGeomArrival α) (bGeomService c β)
    HasSum π 1 ∧
    IsDiscreteBDCutBalanced (bGeomArrival α) (bGeomService c β) π ∧
    (∀ ν : ℕ → ℝ, HasSum ν 1 →
      (∀ y : ℕ, (∑' x : ℕ,
        ν x * discreteBDTransition (bGeomArrival α) (bGeomService c β) x y) = ν y) →
      ν = π) ∧
    (∀ n : ℕ, π n = twoThresholdBDStationary γ₀ γ₁ γ n) ∧
    π 0 = (1 - γ) / (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁) ∧
    π 1 = γ₀ * π 0 ∧
    (∀ k : ℕ, π (k + 2) = γ₀ * γ₁ * γ ^ k * π 0) := by
  have hβ0 : 0 < β := lt_of_le_of_lt hα0 hαβ
  have hα1 : α < 1 := lt_of_lt_of_le hαβ hβ1
  obtain ⟨h0, h1, hge⟩ := bGeom_step_ratios c hβ0 hα1
  obtain ⟨hγ₀_nn, hγ₁_nn, hγ_nn, hγ_lt⟩ := bGeom_gamma_bounds c hα0 hαβ hβ1
  have hα_bds := bGeomArrival_bounds hα0 hαβ hβ1
  have hβ0_bds := bGeomService_zero_bounds c hα0 hαβ hβ1
  have hβs_bds := bGeomService_succ_bounds c hα0 hαβ hβ1
  have hsum := summable_discreteBDWeight_of_two_threshold h0 h1 hge hγ_nn hγ_lt
  have hγ_pos_den := discreteBDRatio_nonneg_of_pos_den hα_bds hβ0_bds hβs_bds
  have heq : ∀ n : ℕ, discreteBDStationary (bGeomArrival α) (bGeomService c β) n =
      twoThresholdBDStationary (bGeomGammaZero c α β) (bGeomGammaOne c α β)
        (α * (1 - β) / (β * (1 - α))) n :=
    discreteBDStationary_eq_twoThresholdBDStationary h0 h1 hge hγ₀_nn hγ₁_nn hγ_nn hγ_lt
  refine ⟨hasSum_discreteBDStationary hγ_pos_den hsum,
    isDiscreteBDCutBalanced_discreteBDStationary hα_bds hβ0_bds hβs_bds hsum,
    fun ν hν hgb ↦ eq_discreteBDStationary_of_global_balance hα_bds hβ0_bds hβs_bds hsum hν hgb,
    heq, ?_, ?_, fun k ↦ ?_⟩
  · rw [heq 0, twoThresholdBDStationary_zero hγ₀_nn hγ₁_nn hγ_nn hγ_lt]
  · rw [heq 1, heq 0, twoThresholdBDStationary_one_eq_mul_zero]
  · rw [heq (k + 2), heq 0, twoThresholdBDStationary_add_two_eq_mul_zero]

/-! ### Subsection 5.1: Erratum 2 and repaired general two-threshold mean queue length -/

/-- Unrepaired two-threshold mean queue-length algebraic expression containing $1 - \gamma(1 -
\gamma)^2$ in place of $1 - (1 - \gamma)^2$. -/
noncomputable def paperTwoThresholdMean (γ₀ γ₁ γ : ℝ) : ℝ :=
  ((γ₀ * γ * (1 - γ) ^ 2 + γ₀ * γ₁ * (1 - γ * (1 - γ) ^ 2)) * (1 - γ)) /
    (γ * (1 - γ) ^ 2 * (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁))

lemma paperTwoThresholdMean_def (γ₀ γ₁ γ : ℝ) :
    paperTwoThresholdMean γ₀ γ₁ γ =
      ((γ₀ * γ * (1 - γ) ^ 2 + γ₀ * γ₁ * (1 - γ * (1 - γ) ^ 2)) * (1 - γ)) /
        (γ * (1 - γ) ^ 2 * (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁)) := by rfl

@[simp, grind =]
lemma paperTwoThresholdMean_apply (γ₀ γ₁ γ : ℝ) :
    paperTwoThresholdMean γ₀ γ₁ γ =
      ((γ₀ * γ * (1 - γ) ^ 2 + γ₀ * γ₁ * (1 - γ * (1 - γ) ^ 2)) * (1 - γ)) /
        (γ * (1 - γ) ^ 2 * (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁)) := by rfl

/-- Concrete sub-coherent `B/Geom/1` counterexample ($\alpha = 1 / 3, \beta = 1 / 2$, so
$\gamma_0 = \gamma_1 = \gamma = 1 / 2$): the stationary mean queue length is $1$, whereas
`paperTwoThresholdMean` evaluates to $9 / 8 \ne 1$. -/
theorem erratum_section_5_1_mean_formula_counterexample :
    (0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    bGeomGammaZero .subCoherent (1 / 3) (1 / 2) = 1 / 2 ∧
    bGeomGammaOne .subCoherent (1 / 3) (1 / 2) = 1 / 2 ∧
    (∑' n : ℕ, (n : ℝ) *
      discreteBDStationary (bGeomArrival (1 / 3)) (bGeomService .subCoherent (1 / 2)) n) = 1 ∧
    paperTwoThresholdMean (1 / 2) (1 / 2) (1 / 2) = 9 / 8 ∧
    (∑' n : ℕ, (n : ℝ) *
      discreteBDStationary (bGeomArrival (1 / 3)) (bGeomService .subCoherent (1 / 2)) n) ≠
        paperTwoThresholdMean (1 / 2) (1 / 2) (1 / 2) := by
  obtain ⟨h0, h1, hge⟩ := bGeom_step_ratios .subCoherent
    (α := (1 / 3 : ℝ)) (β := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hmean : (∑' n : ℕ, (n : ℝ) *
      discreteBDStationary (bGeomArrival (1 / 3)) (bGeomService .subCoherent (1 / 2)) n) = 1 := by
    rw [tsum_discreteBDStationary_mean_of_two_threshold h0 h1 hge
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hpaper : paperTwoThresholdMean (1 / 2) (1 / 2) (1 / 2) = 9 / 8 := by
    rw [paperTwoThresholdMean_apply]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hmean, hpaper, ?_⟩
  rw [hmean, hpaper]; norm_num

/-- Repaired closed-form stationary mean queue length $L = \sum_{n = 0}^\infty n \pi(n)$ for the
`B/Geom/1` queue across all three coherence classes. -/
theorem bGeom1_general_mean_queue_length (c : CoherenceClass) {α β : ℝ} (hα0 : 0 ≤ α)
    (hαβ : α < β) (hβ1 : β ≤ 1) :
    let γ := α * (1 - β) / (β * (1 - α))
    let γ₀ := bGeomGammaZero c α β
    let γ₁ := bGeomGammaOne c α β
    (∑' n : ℕ, (n : ℝ) * discreteBDStationary (bGeomArrival α) (bGeomService c β) n) =
      (γ₀ * (1 - γ) ^ 2 + γ₀ * γ₁ * (2 - γ)) /
        ((1 - γ) * (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁)) := by
  have hβ0 : 0 < β := lt_of_le_of_lt hα0 hαβ
  have hα1 : α < 1 := lt_of_lt_of_le hαβ hβ1
  obtain ⟨h0, h1, hge⟩ := bGeom_step_ratios c hβ0 hα1
  obtain ⟨hγ₀_nn, hγ₁_nn, hγ_nn, hγ_lt⟩ := bGeom_gamma_bounds c hα0 hαβ hβ1
  exact tsum_discreteBDStationary_mean_of_two_threshold h0 h1 hge hγ₀_nn hγ₁_nn hγ_nn hγ_lt

/-! ### Subsection 5.1: Theorem 5.2 closed-form class laws and regime invariance -/

private lemma bGeom_subcritical_ne_zero {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) :
    0 < β ∧ α < 1 ∧ β ≠ 0 ∧ 1 - α ≠ 0 ∧ β - α ≠ 0 := by
  have hβ0 : 0 < β := lt_of_le_of_lt hα0 hαβ
  have hα1 : α < 1 := lt_of_lt_of_le hαβ hβ1
  exact ⟨hβ0, hα1, hβ0.ne', (sub_pos.mpr hα1).ne', (sub_pos.mpr hαβ).ne'⟩

private lemma bGeom_mean_denom_ne_zero (c : CoherenceClass) {α β : ℝ} (hα0 : 0 ≤ α)
    (hαβ : α < β) (hβ1 : β ≤ 1) :
    let γ := α * (1 - β) / (β * (1 - α))
    let γ₀ := bGeomGammaZero c α β
    let γ₁ := bGeomGammaOne c α β
    1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁ ≠ 0 ∧
      (1 - γ) * (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁) ≠ 0 := by
  obtain ⟨hγ₀_nn, hγ₁_nn, _, hγ_lt⟩ := bGeom_gamma_bounds c hα0 hαβ hβ1
  have h1γ : 0 < 1 - α * (1 - β) / (β * (1 - α)) := sub_pos.mpr hγ_lt
  have hD : 0 < 1 - α * (1 - β) / (β * (1 - α)) + bGeomGammaZero c α β -
      bGeomGammaZero c α β * (α * (1 - β) / (β * (1 - α))) +
      bGeomGammaZero c α β * bGeomGammaOne c α β := by nlinarith
  exact ⟨hD.ne', (mul_pos h1γ hD).ne'⟩

/-- Closed-form stationary distribution and Little's law mean queue length $L = \alpha W$ of a
coherent `B/Geom/1` queue. -/
theorem bGeom1_coherent_stationary {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) :
    let γ := α * (1 - β) / (β * (1 - α))
    let ρ := α / β
    let W := (1 - α) / (β - α)
    let π := discreteBDStationary (bGeomArrival α) (bGeomService .coherent β)
    π 0 = 1 - ρ ∧
    (∀ m : ℕ, π (m + 1) = ρ * (1 - γ) * γ ^ m) ∧
    (∑' n : ℕ, (n : ℝ) * π n) = α * (1 - α) / (β - α) ∧
    (∑' n : ℕ, (n : ℝ) * π n) = α * W := by
  obtain ⟨_, _, hβ_ne, h1α_ne, hβα_ne⟩ := bGeom_subcritical_ne_zero hα0 hαβ hβ1
  obtain ⟨_, hM_ne⟩ := bGeom_mean_denom_ne_zero .coherent hα0 hαβ hβ1
  obtain ⟨_, _, _, heq, _, _, _⟩ := theorem_5_1_bGeom1_all_classes .coherent hα0 hαβ hβ1
  obtain ⟨hγ₀_nn, _, hγ_nn, hγ_lt⟩ := bGeom_gamma_bounds .coherent hα0 hαβ hβ1
  have hmean : (∑' n : ℕ, (n : ℝ) *
      discreteBDStationary (bGeomArrival α) (bGeomService .coherent β) n) =
      α * (1 - α) / (β - α) := by
    rw [bGeom1_general_mean_queue_length .coherent hα0 hαβ hβ1, div_eq_div_iff hM_ne hβα_ne,
      bGeomGammaZero_coherent, bGeomGammaOne_coherent]
    field_simp [hβ_ne, h1α_ne]; ring
  have hDc_ne : 1 - α * (1 - β) / (β * (1 - α)) + bGeomGammaZero .coherent α β ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sub_pos.mpr hγ_lt) hγ₀_nn).ne'
  have hratio : bGeomGammaZero .coherent α β /
      (1 - α * (1 - β) / (β * (1 - α)) + bGeomGammaZero .coherent α β) = α / β := by
    rw [div_eq_div_iff hDc_ne hβ_ne, bGeomGammaZero_coherent]
    field_simp [hβ_ne, h1α_ne]; ring
  refine ⟨?_, fun m ↦ ?_, hmean, ?_⟩
  · rw [heq 0, bGeomGammaOne_coherent, twoThresholdBDStationary_self_zero hγ₀_nn hγ_nn hγ_lt,
      div_eq_iff hDc_ne, bGeomGammaZero_coherent]
    field_simp [hβ_ne, h1α_ne]; ring
  · rw [heq (m + 1), bGeomGammaOne_coherent,
      twoThresholdBDStationary_self_succ hγ₀_nn hγ_nn hγ_lt m, ← hratio]
    ring
  · rw [hmean, mul_div_assoc]

/-- Closed-form geometric stationary distribution, bridge to `slottedBernoulliStationary`, and
Little's law mean queue length $L = \alpha(W - 1)$ of a sub-coherent `B/Geom/1` queue. -/
theorem bGeom1_subCoherent_stationary {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) :
    let γ := α * (1 - β) / (β * (1 - α))
    let W := (1 - α) / (β - α)
    let π := discreteBDStationary (bGeomArrival α) (bGeomService .subCoherent β)
    (∀ n : ℕ, π n = (1 - γ) * γ ^ n) ∧
    (∀ n : ℕ, π n = slottedBernoulliStationary α β n) ∧
    (∑' n : ℕ, (n : ℝ) * π n) = α * (1 - β) / (β - α) ∧
    (∑' n : ℕ, (n : ℝ) * π n) = α * (W - 1) := by
  obtain ⟨_, _, hβ_ne, h1α_ne, hβα_ne⟩ := bGeom_subcritical_ne_zero hα0 hαβ hβ1
  obtain ⟨_, hM_ne⟩ := bGeom_mean_denom_ne_zero .subCoherent hα0 hαβ hβ1
  have hsb : ∀ n : ℕ, discreteBDStationary (bGeomArrival α) (bGeomService .subCoherent β) n =
      slottedBernoulliStationary α β n := fun n ↦ by
    rw [bGeomArrival_def, bGeomService_def]
    exact discreteBDStationary_const hα0 hαβ hβ1 n
  have hgeom : ∀ n : ℕ, discreteBDStationary (bGeomArrival α) (bGeomService .subCoherent β) n =
      (1 - α * (1 - β) / (β * (1 - α))) * (α * (1 - β) / (β * (1 - α))) ^ n := fun n ↦ by
    rw [hsb n, slottedBernoulliStationary_of_subcritical hα0 hαβ hβ1 n,
      slottedBernoulliTrafficRatio_apply, mul_comm (1 - α) β]
  have hmean : (∑' n : ℕ, (n : ℝ) *
      discreteBDStationary (bGeomArrival α) (bGeomService .subCoherent β) n) =
      α * (1 - β) / (β - α) := by
    rw [bGeom1_general_mean_queue_length .subCoherent hα0 hαβ hβ1, div_eq_div_iff hM_ne hβα_ne,
      bGeomGammaZero_subCoherent, bGeomGammaOne_subCoherent]
    field_simp [hβ_ne, h1α_ne]; ring
  refine ⟨hgeom, hsb, hmean, ?_⟩
  rw [hmean]; field_simp [hβα_ne]; ring

/-- Closed-form stationary distribution and Little's law mean queue length $L = \alpha(W + 1)$ of a
super-coherent `B/Geom/1` queue. -/
theorem bGeom1_superCoherent_stationary {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) :
    let γ := α * (1 - β) / (β * (1 - α))
    let ρ := α / β
    let W := (1 - α) / (β - α)
    let π := discreteBDStationary (bGeomArrival α) (bGeomService .superCoherent β)
    π 0 = (1 - α) * (1 - ρ) ∧
    π 1 = (α + ρ) * (1 - ρ) ∧
    (∀ k : ℕ, π (k + 2) = ρ ^ 2 * (1 - γ) * γ ^ k) ∧
    (∑' n : ℕ, (n : ℝ) * π n) = α * (1 + β - 2 * α) / (β - α) ∧
    (∑' n : ℕ, (n : ℝ) * π n) = α * (W + 1) := by
  obtain ⟨_, _, hβ_ne, h1α_ne, hβα_ne⟩ := bGeom_subcritical_ne_zero hα0 hαβ hβ1
  obtain ⟨hD_ne, hM_ne⟩ := bGeom_mean_denom_ne_zero .superCoherent hα0 hαβ hβ1
  have h1β_ne : 1 + β ≠ 0 := by linarith
  obtain ⟨_, _, _, _, hp0_raw, hp1_raw, hpk_raw⟩ :=
    theorem_5_1_bGeom1_all_classes .superCoherent hα0 hαβ hβ1
  have hp0 : discreteBDStationary (bGeomArrival α) (bGeomService .superCoherent β) 0 =
      (1 - α) * (1 - α / β) := by
    rw [hp0_raw, div_eq_iff hD_ne, bGeomGammaZero_superCoherent, bGeomGammaOne_superCoherent]
    field_simp [hβ_ne, h1α_ne, h1β_ne]; ring
  have hp1 : discreteBDStationary (bGeomArrival α) (bGeomService .superCoherent β) 1 =
      (α + α / β) * (1 - α / β) := by
    rw [hp1_raw, hp0, bGeomGammaZero_superCoherent]
    field_simp [hβ_ne, h1α_ne]; ring
  have hpk : ∀ k : ℕ,
      discreteBDStationary (bGeomArrival α) (bGeomService .superCoherent β) (k + 2) =
        (α / β) ^ 2 * (1 - α * (1 - β) / (β * (1 - α))) *
          (α * (1 - β) / (β * (1 - α))) ^ k := fun k ↦ by
    rw [hpk_raw k, hp0, bGeomGammaZero_superCoherent, bGeomGammaOne_superCoherent]
    field_simp [hβ_ne, h1α_ne, h1β_ne]; ring
  have hmean : (∑' n : ℕ, (n : ℝ) *
      discreteBDStationary (bGeomArrival α) (bGeomService .superCoherent β) n) =
      α * (1 + β - 2 * α) / (β - α) := by
    rw [bGeom1_general_mean_queue_length .superCoherent hα0 hαβ hβ1, div_eq_div_iff hM_ne hβα_ne,
      bGeomGammaZero_superCoherent, bGeomGammaOne_superCoherent]
    field_simp [hβ_ne, h1α_ne, h1β_ne]; ring
  refine ⟨hp0, hp1, hpk, hmean, ?_⟩
  rw [hmean]; field_simp [hβα_ne]; ring

/-- Complete three-class specialization of the `B/Geom/1` stationary distribution for coherent,
sub-coherent, and super-coherent discrete-time queues. -/
theorem theorem_5_2_bGeom1_three_classes {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) :
    let γ := α * (1 - β) / (β * (1 - α))
    let ρ := α / β
    (discreteBDStationary (bGeomArrival α) (bGeomService .coherent β) 0 = 1 - ρ ∧
      ∀ m : ℕ, discreteBDStationary (bGeomArrival α) (bGeomService .coherent β) (m + 1) =
        ρ * (1 - γ) * γ ^ m) ∧
    (∀ n : ℕ, discreteBDStationary (bGeomArrival α) (bGeomService .subCoherent β) n =
      (1 - γ) * γ ^ n) ∧
    (discreteBDStationary (bGeomArrival α) (bGeomService .superCoherent β) 0 =
        (1 - α) * (1 - ρ) ∧
      discreteBDStationary (bGeomArrival α) (bGeomService .superCoherent β) 1 =
        (α + ρ) * (1 - ρ) ∧
      ∀ k : ℕ, discreteBDStationary (bGeomArrival α) (bGeomService .superCoherent β) (k + 2) =
        ρ ^ 2 * (1 - γ) * γ ^ k) := by
  obtain ⟨hc0, hcs, _, _⟩ := bGeom1_coherent_stationary hα0 hαβ hβ1
  obtain ⟨hsub, _, _, _⟩ := bGeom1_subCoherent_stationary hα0 hαβ hβ1
  obtain ⟨hsup0, hsup1, hsupk, _, _⟩ := bGeom1_superCoherent_stationary hα0 hαβ hβ1
  exact ⟨⟨hc0, hcs⟩, hsub, ⟨hsup0, hsup1, hsupk⟩⟩

/-- Stationary queue-length distribution of a `B/Geom/1` queue indexed by scheduling rule `sr` and
observation epoch `ep` via `classifyRegime sr ep`. -/
noncomputable def bGeomRegimeStationary (sr : SchedulingRule) (ep : ObservationEpoch)
    (α β : ℝ) (n : ℕ) : ℝ :=
  discreteBDStationary (bGeomArrival α) (bGeomService (classifyRegime sr ep) β) n

lemma bGeomRegimeStationary_def (sr : SchedulingRule) (ep : ObservationEpoch) (α β : ℝ) :
    bGeomRegimeStationary sr ep α β =
      discreteBDStationary (bGeomArrival α) (bGeomService (classifyRegime sr ep) β) := by rfl

@[simp, grind =]
lemma bGeomRegimeStationary_apply (sr : SchedulingRule) (ep : ObservationEpoch) (α β : ℝ)
    (n : ℕ) : bGeomRegimeStationary sr ep α β n =
      discreteBDStationary (bGeomArrival α) (bGeomService (classifyRegime sr ep) β) n := by rfl

/-- Any two `(SchedulingRule, ObservationEpoch)` regimes belonging to the same coherence class
share the exact same `B/Geom/1` stationary distribution. -/
theorem bGeomRegimeStationary_eq_of_same_class {sr₁ sr₂ : SchedulingRule}
    {ep₁ ep₂ : ObservationEpoch} (hcls : classifyRegime sr₁ ep₁ = classifyRegime sr₂ ep₂)
    (α β : ℝ) :
    bGeomRegimeStationary sr₁ ep₁ α β = bGeomRegimeStationary sr₂ ep₂ α β := by
  rw [bGeomRegimeStationary_def, bGeomRegimeStationary_def, hcls]

/-- At potential pre-arrival epochs, both the early arrival system (`eas`) and the late arrivals
departures-first system (`laDF`) are sub-coherent and share the pure geometric stationary law
$(1 - \gamma)\gamma^n$. -/
theorem bGeom1_eas_laDF_preArrival_eq_subCoherent {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β)
    (hβ1 : β ≤ 1) :
    let γ := α * (1 - β) / (β * (1 - α))
    classifyRegime .eas .potPreArrival = .subCoherent ∧
    classifyRegime .laDF .potPreArrival = .subCoherent ∧
    (∀ n : ℕ, bGeomRegimeStationary .eas .potPreArrival α β n = (1 - γ) * γ ^ n) ∧
    (∀ n : ℕ, bGeomRegimeStationary .laDF .potPreArrival α β n = (1 - γ) * γ ^ n) := by
  have heas : classifyRegime .eas .potPreArrival = .subCoherent := by
    rw [classifyRegime_def, windowMode_def]
  have hladf : classifyRegime .laDF .potPreArrival = .subCoherent := by
    rw [classifyRegime_def, windowMode_def]
  obtain ⟨hsub, _, _, _⟩ := bGeom1_subCoherent_stationary hα0 hαβ hβ1
  refine ⟨heas, hladf, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [bGeomRegimeStationary_apply, heas, hsub n]
  · rw [bGeomRegimeStationary_apply, hladf, hsub n]

/-! ### Subsection 5.2: Unified coherent / sub-coherent formulas and server utilization remark -/

/-- One-threshold `B/Geom/1` service completion sequence setting $\beta(0) = \beta_0$ and
$\beta(n + 1) = \beta$, unifying coherent ($\beta_0 = 0$) and sub-coherent ($\beta_0 = \beta$)
systems. -/
def bGeomOneThresholdService (β₀ β : ℝ) : ℕ → ℝ
  | 0 => β₀
  | _ + 1 => β

lemma bGeomOneThresholdService_def (β₀ β : ℝ) :
    bGeomOneThresholdService β₀ β = fun n ↦ match n with
      | 0 => β₀
      | _ + 1 => β := by
  ext (_ | _) <;> rfl

@[simp, grind =]
lemma bGeomOneThresholdService_zero (β₀ β : ℝ) :
    bGeomOneThresholdService β₀ β 0 = β₀ := by rfl

@[simp, grind =]
lemma bGeomOneThresholdService_succ (β₀ β : ℝ) (n : ℕ) :
    bGeomOneThresholdService β₀ β (n + 1) = β := by rfl

/-- Specialization of `bGeomOneThresholdService` at $\beta_0 = 0$ to coherent `bGeomService`. -/
theorem bGeomOneThresholdService_zero_eq_coherent (β : ℝ) :
    bGeomOneThresholdService 0 β = bGeomService .coherent β := by
  ext (_ | _) <;> simp

/-- Specialization of `bGeomOneThresholdService` at $\beta_0 = \beta$ to sub-coherent
`bGeomService`. -/
theorem bGeomOneThresholdService_self_eq_subCoherent (β : ℝ) :
    bGeomOneThresholdService β β = bGeomService .subCoherent β := by
  ext (_ | _) <;> simp

private lemma bGeomOneThreshold_step_ratios (α β₀ β : ℝ) :
    discreteBDRatio (bGeomArrival α) (bGeomOneThresholdService β₀ β) 0 =
      α * (1 - β₀) / (β * (1 - α)) ∧
    ∀ j : ℕ, discreteBDRatio (bGeomArrival α) (bGeomOneThresholdService β₀ β) (j + 1) =
      α * (1 - β) / (β * (1 - α)) := by
  refine ⟨?_, fun j ↦ ?_⟩ <;> rw [discreteBDRatio_apply] <;> simp [mul_comm (1 - α) β]

private lemma bGeomOneThreshold_setup {α β₀ β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1)
    (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ ≤ 1) :
    let γ := α * (1 - β) / (β * (1 - α))
    let γ₀ := α * (1 - β₀) / (β * (1 - α))
    let π := discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService β₀ β)
    0 ≤ γ₀ ∧ 0 ≤ γ ∧ γ < 1 ∧
    HasSum π 1 ∧
    IsDiscreteBDCutBalanced (bGeomArrival α) (bGeomOneThresholdService β₀ β) π ∧
    ∀ n : ℕ, π n = twoThresholdBDStationary γ₀ γ γ n := by
  obtain ⟨hβ0, hα1, _, _, _⟩ := bGeom_subcritical_ne_zero hα0 hαβ hβ1
  have hden : 0 < β * (1 - α) := mul_pos hβ0 (sub_pos.mpr hα1)
  have hγ₀_nn : 0 ≤ α * (1 - β₀) / (β * (1 - α)) :=
    div_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hβ₀1)) hden.le
  have hγ_nn : 0 ≤ α * (1 - β) / (β * (1 - α)) :=
    div_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hβ1)) hden.le
  have hγ_lt : α * (1 - β) / (β * (1 - α)) < 1 := (div_lt_one hden).mpr (by nlinarith)
  obtain ⟨h0, hsucc⟩ := bGeomOneThreshold_step_ratios α β₀ β
  have hge : ∀ j : ℕ, 2 ≤ j →
      discreteBDRatio (bGeomArrival α) (bGeomOneThresholdService β₀ β) j =
        α * (1 - β) / (β * (1 - α)) := fun j hj ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact hsucc (k + 1)
  have hα_bds := bGeomArrival_bounds hα0 hαβ hβ1
  have hβ0_bds : 0 ≤ bGeomOneThresholdService β₀ β 0 ∧ bGeomOneThresholdService β₀ β 0 ≤ 1 := by
    simp [hβ₀0, hβ₀1]
  have hβs_bds : ∀ n, 0 < bGeomOneThresholdService β₀ β (n + 1) ∧
      bGeomOneThresholdService β₀ β (n + 1) ≤ 1 := fun n ↦ by simp [hβ0, hβ1]
  have hsum := summable_discreteBDWeight_of_two_threshold h0 (hsucc 0) hge hγ_nn hγ_lt
  have hγ_pos := discreteBDRatio_nonneg_of_pos_den hα_bds hβ0_bds hβs_bds
  exact ⟨hγ₀_nn, hγ_nn, hγ_lt, hasSum_discreteBDStationary hγ_pos hsum,
    isDiscreteBDCutBalanced_discreteBDStationary hα_bds hβ0_bds hβs_bds hsum,
    discreteBDStationary_eq_twoThresholdBDStationary h0 (hsucc 0) hge hγ₀_nn hγ_nn hγ_nn hγ_lt⟩

/-- Unified one-threshold stationary normalization, cut-edge balance, and closed-form distribution
$\pi(0) = \frac{1 - \gamma}{1 - \gamma + \gamma(0)}$ and
$\pi(n) = \frac{\gamma(0)(1 - \gamma)\gamma^{n - 1}}{1 - \gamma + \gamma(0)}$ ($n \ge 1$) for
boundary service probability $\beta_0 \in [0, 1]$. -/
theorem bGeomOneThreshold_stationary {α β₀ β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1)
    (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ ≤ 1) :
    let γ := α * (1 - β) / (β * (1 - α))
    let γ₀ := α * (1 - β₀) / (β * (1 - α))
    let π := discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService β₀ β)
    HasSum π 1 ∧
    IsDiscreteBDCutBalanced (bGeomArrival α) (bGeomOneThresholdService β₀ β) π ∧
    π 0 = (1 - γ) / (1 - γ + γ₀) ∧
    ∀ m : ℕ, π (m + 1) = γ₀ * (1 - γ) * γ ^ m / (1 - γ + γ₀) := by
  obtain ⟨hγ₀_nn, hγ_nn, hγ_lt, hsum, hcut, heq⟩ :=
    bGeomOneThreshold_setup hα0 hαβ hβ1 hβ₀0 hβ₀1
  exact ⟨hsum, hcut, (heq 0).trans (twoThresholdBDStationary_self_zero hγ₀_nn hγ_nn hγ_lt),
    fun m ↦ (heq (m + 1)).trans (twoThresholdBDStationary_self_succ hγ₀_nn hγ_nn hγ_lt m)⟩

/-- Unified mean queue-length derivation for `bGeomOneThresholdService`, expressing $L$ via the
derivative-geometric series $(1 - \gamma)^{-2}$, the ratio $\frac{\gamma(0)}{(1 - \gamma +
\gamma(0))(1 - \gamma)}$, the factored input-parameter formula, and its coherent ($\beta_0 = 0$)
and sub-coherent ($\beta_0 = \beta$) specializations. -/
theorem bGeomOneThreshold_mean_queue_length {α β₀ β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β)
    (hβ1 : β ≤ 1) (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ ≤ 1) :
    let γ := α * (1 - β) / (β * (1 - α))
    let γ₀ := α * (1 - β₀) / (β * (1 - α))
    let L := ∑' n : ℕ,
      (n : ℝ) * discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService β₀ β) n
    (∑' m : ℕ, ((m : ℝ) + 1) * γ ^ m) = 1 / (1 - γ) ^ 2 ∧
    L = (1 - γ) * γ₀ / (1 - γ + γ₀) * (1 / (1 - γ) ^ 2) ∧
    L = γ₀ / ((1 - γ + γ₀) * (1 - γ)) ∧
    L = (α - α * β₀) / (β - α * β₀) * (β * (1 - α) / (β - α)) ∧
    (∑' n : ℕ, (n : ℝ) *
      discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService 0 β) n) =
        α * (1 - α) / (β - α) ∧
    (∑' n : ℕ, (n : ℝ) *
      discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService β β) n) =
        α * (1 - β) / (β - α) := by
  obtain ⟨_, _, hβ_ne, h1α_ne, hβα_ne⟩ := bGeom_subcritical_ne_zero hα0 hαβ hβ1
  obtain ⟨hγ₀_nn, hγ_nn, hγ_lt, _, _, heq⟩ :=
    bGeomOneThreshold_setup hα0 hαβ hβ1 hβ₀0 hβ₀1
  set γ := α * (1 - β) / (β * (1 - α))
  set γ₀ := α * (1 - β₀) / (β * (1 - α))
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have h1γ_ne : 1 - γ ≠ 0 := h1γ_pos.ne'
  have hD_pos : 0 < 1 - γ + γ₀ := by linarith
  have hD_ne : 1 - γ + γ₀ ≠ 0 := hD_pos.ne'
  have hβα₀_pos : 0 < β - α * β₀ := by nlinarith
  have hdgeom : (∑' m : ℕ, ((m : ℝ) + 1) * γ ^ m) = 1 / (1 - γ) ^ 2 := by
    have hnorm : ‖γ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hγ_nn]
    have hs : HasSum (fun m : ℕ ↦ ((m : ℝ) + 1) * γ ^ m) (γ / (1 - γ) ^ 2 + (1 - γ)⁻¹) :=
      ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
        (hasSum_geometric_of_lt_one hγ_nn hγ_lt)).congr_fun fun m ↦ by ring
    rw [hs.tsum_eq]; field_simp [h1γ_ne]; ring
  have hL_eq : (∑' n : ℕ,
      (n : ℝ) * discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService β₀ β) n) =
      γ₀ / ((1 - γ + γ₀) * (1 - γ)) := by
    have hfn : (fun n : ℕ ↦ (n : ℝ) *
        discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService β₀ β) n) =
        fun n : ℕ ↦ (n : ℝ) * twoThresholdBDStationary γ₀ γ γ n := by
      ext n; rw [heq n]
    rw [hfn, tsum_twoThresholdBDStationary_self_mean hγ₀_nn hγ_nn hγ_lt, mul_comm (1 - γ)]
  have hL_step : γ₀ / ((1 - γ + γ₀) * (1 - γ)) =
      (1 - γ) * γ₀ / (1 - γ + γ₀) * (1 / (1 - γ) ^ 2) := by
    field_simp [h1γ_ne, hD_ne]
  have hL_param : γ₀ / ((1 - γ + γ₀) * (1 - γ)) =
      (α - α * β₀) / (β - α * β₀) * (β * (1 - α) / (β - α)) := by
    rw [div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hD_ne h1γ_ne) (mul_ne_zero hβα₀_pos.ne' hβα_ne)]
    dsimp [γ, γ₀]; field_simp [hβ_ne, h1α_ne]; ring
  obtain ⟨_, _, hcoh_mean, _⟩ := bGeom1_coherent_stationary hα0 hαβ hβ1
  obtain ⟨_, _, hsub_mean, _⟩ := bGeom1_subCoherent_stationary hα0 hαβ hβ1
  refine ⟨hdgeom, hL_eq.trans hL_step, hL_eq, hL_eq.trans hL_param, ?_, ?_⟩
  · rwa [bGeomOneThresholdService_zero_eq_coherent]
  · rwa [bGeomOneThresholdService_self_eq_subCoherent]

/-- Empty-system probability $\pi(0) = \frac{\beta - \alpha}{\beta - \alpha\beta_0}$ and
positive-occupancy probability $1 - \pi(0) = \sum_{n = 1}^\infty \pi(n) =
\frac{\gamma(0)}{1 - \gamma + \gamma(0)} = \frac{\alpha - \alpha\beta_0}{\beta - \alpha\beta_0}$. -/
theorem bGeomOneThreshold_occupancy_probabilities {α β₀ β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β)
    (hβ1 : β ≤ 1) (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ ≤ 1) :
    let γ := α * (1 - β) / (β * (1 - α))
    let γ₀ := α * (1 - β₀) / (β * (1 - α))
    let π := discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService β₀ β)
    1 - γ + γ₀ = (β - α * β₀) / (β * (1 - α)) ∧
    π 0 = (β - α) / (β - α * β₀) ∧
    1 - π 0 = (∑' m : ℕ, π (m + 1)) ∧
    1 - π 0 = γ₀ / (1 - γ + γ₀) ∧
    γ₀ / (1 - γ + γ₀) = (α - α * β₀) / (β - α * β₀) := by
  obtain ⟨hβ0, hα1, hβ_ne, h1α_ne, _⟩ := bGeom_subcritical_ne_zero hα0 hαβ hβ1
  have hβα₀_pos : 0 < β - α * β₀ := by nlinarith
  have hβα₀_ne : β - α * β₀ ≠ 0 := hβα₀_pos.ne'
  obtain ⟨hsum_π, _, hp0_g, _⟩ := bGeomOneThreshold_stationary hα0 hαβ hβ1 hβ₀0 hβ₀1
  set γ := α * (1 - β) / (β * (1 - α))
  set γ₀ := α * (1 - β₀) / (β * (1 - α))
  have hdenom : 1 - γ + γ₀ = (β - α * β₀) / (β * (1 - α)) := by
    dsimp [γ, γ₀]; field_simp [hβ_ne, h1α_ne]; ring
  have hD_ne : 1 - γ + γ₀ ≠ 0 := by
    rw [hdenom]; exact (div_pos hβα₀_pos (mul_pos hβ0 (sub_pos.mpr hα1))).ne'
  have hp0_param : discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService β₀ β) 0 =
      (β - α) / (β - α * β₀) := by
    rw [hp0_g, hdenom]; dsimp [γ]; field_simp [hβ_ne, h1α_ne, hβα₀_ne]; ring
  have htail : 1 - discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService β₀ β) 0 =
      ∑' m : ℕ, discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService β₀ β) (m + 1) := by
    have h1 := hsum_π.tsum_eq
    rw [hsum_π.summable.tsum_eq_zero_add] at h1
    linarith
  refine ⟨hdenom, hp0_param, htail, ?_, ?_⟩
  · rw [hp0_g]; field_simp [hD_ne]; ring
  · rw [hdenom]; dsimp [γ₀]; field_simp [hβ_ne, h1α_ne, hβα₀_ne]

/-- Comparison of empty-system and positive-occupancy probabilities against actual server idle
probability $I = 1 - \rho$ and server utilization $U = \rho = \alpha / \beta$ at $\beta_0 = 0$
(coherent) and $\beta_0 = \beta$ (sub-coherent). -/
theorem bGeomOneThreshold_server_utilization_remark {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β)
    (hβ1 : β ≤ 1) :
    let ρ := α / β
    let γ := α * (1 - β) / (β * (1 - α))
    (discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService 0 β) 0 = (β - α) / β ∧
      (β - α) / β = 1 - ρ ∧
      1 - discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService 0 β) 0 = ρ) ∧
    (discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService β β) 0 =
        (β - α) / (β - α * β) ∧
      (β - α) / (β - α * β) = 1 - γ ∧
      1 - discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService β β) 0 = γ) := by
  obtain ⟨hβ0, _, hβ_ne, h1α_ne, _⟩ := bGeom_subcritical_ne_zero hα0 hαβ hβ1
  obtain ⟨_, hp0_0, _, _, _⟩ :=
    bGeomOneThreshold_occupancy_probabilities hα0 hαβ hβ1 le_rfl zero_le_one
  obtain ⟨_, hp0_b, _, _, _⟩ :=
    bGeomOneThreshold_occupancy_probabilities hα0 hαβ hβ1 hβ0.le hβ1
  have h0_simp : (β - α) / (β - α * 0) = (β - α) / β := by ring
  have hρ_eq : (β - α) / β = 1 - α / β := by field_simp [hβ_ne]
  have hγ_eq : (β - α) / (β - α * β) = 1 - α * (1 - β) / (β * (1 - α)) := by
    have hβαβ : β - α * β = β * (1 - α) := by ring
    rw [hβαβ]; field_simp [hβ_ne, h1α_ne]; ring
  refine ⟨⟨hp0_0.trans h0_simp, hρ_eq, ?_⟩, ⟨hp0_b, hγ_eq, ?_⟩⟩
  · rw [hp0_0, h0_simp, hρ_eq]; ring
  · rw [hp0_b, hγ_eq]; ring

/-- In every non-empty subcritical sub-coherent `B/Geom/1` queue ($0 < \alpha < \beta \le 1$, and
in particular $0 < \alpha < \beta < 1$), the observed empty-system probability $\pi(0) = 1 -
\gamma$ strictly exceeds the actual server idle probability $1 - \rho$ by
$\frac{\alpha(\beta - \alpha)}{\beta(1 - \alpha)} > 0$, while $1 - \pi(0) = \gamma$ is strictly
less than server utilization $U = \rho = \alpha / \beta$. -/
theorem bGeom1_subCoherent_idle_strict_gt {α β : ℝ} (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β ≤ 1) :
    let ρ := α / β
    let π := discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService β β)
    π 0 - (1 - ρ) = α * (β - α) / (β * (1 - α)) ∧
    1 - ρ < π 0 ∧
    1 - π 0 < ρ := by
  have hβ0 : 0 < β := lt_trans hα0 hαβ
  have hα1 : α < 1 := lt_of_lt_of_le hαβ hβ1
  obtain ⟨_, hp0_b, hγ_eq, hp1_b⟩ :=
    bGeomOneThreshold_server_utilization_remark hα0.le hαβ hβ1
  have hp0 : discreteBDStationary (bGeomArrival α) (bGeomOneThresholdService β β) 0 =
      1 - α * (1 - β) / (β * (1 - α)) := hp0_b.trans hγ_eq
  have hgap : (1 - α * (1 - β) / (β * (1 - α))) - (1 - α / β) =
      α * (β - α) / (β * (1 - α)) := by
    field_simp [hβ0.ne', (sub_pos.mpr hα1).ne']; ring
  have hpos : 0 < α * (β - α) / (β * (1 - α)) :=
    div_pos (mul_pos hα0 (sub_pos.mpr hαβ)) (mul_pos hβ0 (sub_pos.mpr hα1))
  refine ⟨by rw [hp0, hgap], ?_, ?_⟩
  · linarith [hp0, hgap, hpos]
  · linarith [hp0, hp1_b, hgap, hpos]

end Papers.arxiv_2509_01696
