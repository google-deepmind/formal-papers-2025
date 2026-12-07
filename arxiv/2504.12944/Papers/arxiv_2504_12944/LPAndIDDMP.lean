module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Fairley, Rob Shone, Peter Jacko,
   Jefferson Huang, "A Bi-Objective Markov Decision Process Design approach to redundancy
   allocation with dynamic maintenance for a parallel system", arXiv:2504.12944 (v2),
   https://arxiv.org/abs/2504.12944. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Probability.Decision.MarkovDecisionProcess.AverageCost
public import Papers.arxiv_2504_12944.Dynamics

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Linear Programming Formulations, Rate Scaling, Nested Emulation, and Knapsack DP Reduction

This module formalizes the Bi-Objective Dynamic Maintenance Problem (`BO-DMP`), its penalty
scalarization (`p-DMP`), the deterministic-policy state-action frequency embedding connecting
`IsDMPFeasible` to continuous-time Markov chain global balance and stationary average cost,
event-rate scaling invariance, nested-design policy emulation, the Integrated Design and Dynamic
Maintenance Problem (`p-IDDMP`) with its big-M-free linking constraints, and the dynamic
programming prefix reduction constructing `\mathcal{S}^{\max}_{\mathrm{knap}}` and
`\mathcal{A}_{\mathrm{knap}}(s)`.

## Main declarations

* `Papers.arxiv_2504_12944.StateActionFreq`, `Papers.arxiv_2504_12944.IsDMPFeasible`,
  `Papers.arxiv_2504_12944.bodmpOpObj`, `Papers.arxiv_2504_12944.bodmpFailObj`,
  `Papers.arxiv_2504_12944.bodmpBiObj`, `Papers.arxiv_2504_12944.pdmpObj`,
  `Papers.arxiv_2504_12944.pdmpObj_eq`, `Papers.arxiv_2504_12944.pdmp_optimal_isEfficient`:
  state-action frequency polytope, `BO-DMP` / `p-DMP` objectives, and Pareto efficiency of `p-DMP`
  optima for `p > 0`.
* `Papers.arxiv_2504_12944.policyStateActionFreq`,
  `Papers.arxiv_2504_12944.isCTMCGlobalBalance_dmpGenerator_iff`,
  `Papers.arxiv_2504_12944.bodmpOpObj_policyStateActionFreq`,
  `Papers.arxiv_2504_12944.bodmpFailObj_policyStateActionFreq`: embedding of deterministic
  stationary policies into the LP polytope.
* `Papers.arxiv_2504_12944.scaleRates`, `Papers.arxiv_2504_12944.isDMPFeasible_scaleRates_iff`:
  event-rate scaling invariance of component reliabilities, LP feasibility, and objectives.
* `Papers.arxiv_2504_12944.embedDMPState`, `Papers.arxiv_2504_12944.embedAction`,
  `Papers.arxiv_2504_12944.liftStateActionFreq`,
  `Papers.arxiv_2504_12944.isDMPFeasible_liftStateActionFreq`: nested-design policy emulation.
* `Papers.arxiv_2504_12944.BinaryDesign`,
  `Papers.arxiv_2504_12944.BinaryDesign.IsSymmetryBroken`,
  `Papers.arxiv_2504_12944.BinaryDesign.copyCount`,
  `Papers.arxiv_2504_12944.IsIDDMPFeasible`: binary design variables, symmetry breaking, and
  `p-IDDMP` linking properties.
* `Papers.arxiv_2504_12944.minRequiredDesign`, `Papers.arxiv_2504_12944.dpValidStatePrefix`,
  `Papers.arxiv_2504_12944.sMaxKnap`, `Papers.arxiv_2504_12944.dpValidActionPrefix`,
  `Papers.arxiv_2504_12944.aKnap`: prefix DP reduction of the `IDDMP` state and action spaces.

## Source correspondence

Corresponds to Section 2.1 (`\label{paper1:formulation:dynamic}`, Eqs. 1–7), Section 2.2
(`\label{paper1:formulation:int}`, Eqs. 8–13), Section 3.2, Section 4.4 (event-rate scaling),
Appendix A.2
(efficient DP construction of `\mathcal{S}^{\max}`), and Appendix B.2 (`NonNestedDesigns`) of
`arXiv:2504.12944v2` (`main_short.tex`).

## Formalization Notes

Equation (3) (line 287 of `arXiv:2504.12944v2`) indexes the inner action sum of the CTMDP balance
equation over `\bm{a} \in \mathcal{A}(\bm{s}')` instead of `\bm{a} \in \mathcal{A}(\bm{s})`;
`IsDMPFeasible` sums over `a : FeasibleAction s` so `q(s, a, s')` and `\pi(s, a)` are well-typed
(see `ErrataCounterexamples.lean`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2504_12944

/-! ### 1. BO-DMP and p-DMP Linear Programs -/

/-- State-action frequency decision variable `\pi(s, a)` assigning a real weight to each state
`s` and feasible action `a ∈ \mathcal{A}(s)`. -/
abbrev StateActionFreq {N : ℕ} (P : DMPParams N) :=
  (s : DMPState P.copies) → FeasibleAction s → ℝ

/-- Linear-programming feasibility of a state-action frequency `\pi` for the CTMDP: nonnegativity,
normalization to `1`, and continuous-time global balance across all target states `s'`. -/
def IsDMPFeasible {N : ℕ} (P : DMPParams N) (π : StateActionFreq P) : Prop :=
  (∀ s a, 0 ≤ π s a) ∧
  (∑ s : DMPState P.copies, ∑ a : FeasibleAction s, π s a = 1) ∧
  (∀ s' : DMPState P.copies,
    ∑ s : DMPState P.copies, ∑ a : FeasibleAction s, dmpRate P s a s' * π s a = 0)

/-- Definitional equality for `IsDMPFeasible`. -/
lemma isDMPFeasible_def {N : ℕ} (P : DMPParams N) (π : StateActionFreq P) :
    IsDMPFeasible P π =
      ((∀ s a, 0 ≤ π s a) ∧
        (∑ s : DMPState P.copies, ∑ a : FeasibleAction s, π s a = 1) ∧
        (∀ s' : DMPState P.copies,
          ∑ s : DMPState P.copies, ∑ a : FeasibleAction s, dmpRate P s a s' * π s a = 0)) := by
  rfl

@[simp] lemma isDMPFeasible_iff {N : ℕ} {P : DMPParams N} {π : StateActionFreq P} :
    IsDMPFeasible P π ↔
      (∀ s a, 0 ≤ π s a) ∧
      (∑ s : DMPState P.copies, ∑ a : FeasibleAction s, π s a = 1) ∧
      (∀ s' : DMPState P.copies,
        ∑ s : DMPState P.copies, ∑ a : FeasibleAction s, dmpRate P s a s' * π s a = 0) := by
  rw [isDMPFeasible_def]

lemma IsDMPFeasible.nonneg {N : ℕ} {P : DMPParams N} {π : StateActionFreq P}
    (h : IsDMPFeasible P π) (s : DMPState P.copies) (a : FeasibleAction s) :
    0 ≤ π s a :=
  (isDMPFeasible_iff.mp h).1 s a

lemma IsDMPFeasible.sum_eq_one {N : ℕ} {P : DMPParams N} {π : StateActionFreq P}
    (h : IsDMPFeasible P π) :
    ∑ s : DMPState P.copies, ∑ a : FeasibleAction s, π s a = 1 :=
  (isDMPFeasible_iff.mp h).2.1

lemma IsDMPFeasible.balance {N : ℕ} {P : DMPParams N} {π : StateActionFreq P}
    (h : IsDMPFeasible P π) (s' : DMPState P.copies) :
    ∑ s : DMPState P.copies, ∑ a : FeasibleAction s, dmpRate P s a s' * π s a = 0 :=
  (isDMPFeasible_iff.mp h).2.2 s'

/-- Every individual state-action frequency of a feasible `\pi` is at most `1`. -/
lemma IsDMPFeasible.le_one {N : ℕ} {P : DMPParams N} {π : StateActionFreq P}
    (h : IsDMPFeasible P π) (s : DMPState P.copies) (a : FeasibleAction s) :
    π s a ≤ 1 := by
  have h1 : π s a ≤ ∑ a' : FeasibleAction s, π s a' :=
    Finset.single_le_sum (fun a' _ ↦ h.nonneg s a') (Finset.mem_univ a)
  have h2 : ∑ a' : FeasibleAction s, π s a' ≤
      ∑ s' : DMPState P.copies, ∑ a' : FeasibleAction s', π s' a' :=
    Finset.single_le_sum
      (f := fun s' : DMPState P.copies ↦ ∑ a' : FeasibleAction s', π s' a')
      (fun s' _ ↦ Finset.sum_nonneg fun a' _ ↦ h.nonneg s' a')
      (Finset.mem_univ s)
  linarith [h.sum_eq_one]

/-- Operational cost objective `g^o(\pi) = \sum_{s, a} c^o(s, a) \pi(s, a)` of `BO-DMP`. -/
def bodmpOpObj {N : ℕ} (P : DMPParams N) (π : StateActionFreq P) : ℝ :=
  ∑ s : DMPState P.copies, ∑ a : FeasibleAction s, opCostRate P s a * π s a

/-- Definitional equality for `bodmpOpObj`. -/
lemma bodmpOpObj_def {N : ℕ} (P : DMPParams N) (π : StateActionFreq P) :
    bodmpOpObj P π =
      ∑ s : DMPState P.copies, ∑ a : FeasibleAction s, opCostRate P s a * π s a := by
  rfl

/-- System failure rate objective `g^f(\pi) = \sum_{s, a} c^f(s, a) \pi(s, a)` of `BO-DMP`. -/
def bodmpFailObj {N : ℕ} (P : DMPParams N) (π : StateActionFreq P) : ℝ :=
  ∑ s : DMPState P.copies, ∑ a : FeasibleAction s, failCostRate P s a * π s a

/-- Definitional equality for `bodmpFailObj`. -/
lemma bodmpFailObj_def {N : ℕ} (P : DMPParams N) (π : StateActionFreq P) :
    bodmpFailObj P π =
      ∑ s : DMPState P.copies, ∑ a : FeasibleAction s, failCostRate P s a * π s a := by
  rfl

/-- Bi-objective cost vector `(g^o(\pi), g^f(\pi))` of `BO-DMP`. -/
def bodmpBiObj {N : ℕ} (P : DMPParams N) (π : StateActionFreq P) : Fin 2 → ℝ :=
  ![bodmpOpObj P π, bodmpFailObj P π]

/-- Definitional equality for `bodmpBiObj`. -/
lemma bodmpBiObj_def {N : ℕ} (P : DMPParams N) (π : StateActionFreq P) :
    bodmpBiObj P π = ![bodmpOpObj P π, bodmpFailObj P π] := by
  rfl

@[simp] lemma bodmpBiObj_zero {N : ℕ} (P : DMPParams N) (π : StateActionFreq P) :
    bodmpBiObj P π 0 = bodmpOpObj P π := by
  simp [bodmpBiObj_def]

@[simp] lemma bodmpBiObj_one {N : ℕ} (P : DMPParams N) (π : StateActionFreq P) :
    bodmpBiObj P π 1 = bodmpFailObj P π := by
  simp [bodmpBiObj_def]

/-- Penalty-scalarized objective `g(\pi) = \sum_{s, a} (c^o(s, a) + p c^f(s, a)) \pi(s, a)` of
`p-DMP`. -/
def pdmpObj {N : ℕ} (P : DMPParams N) (p : ℝ) (π : StateActionFreq P) : ℝ :=
  ∑ s : DMPState P.copies, ∑ a : FeasibleAction s, pCostRate P p s a * π s a

/-- Definitional equality for `pdmpObj`. -/
lemma pdmpObj_def {N : ℕ} (P : DMPParams N) (p : ℝ) (π : StateActionFreq P) :
    pdmpObj P p π =
      ∑ s : DMPState P.copies, ∑ a : FeasibleAction s, pCostRate P p s a * π s a := by
  rfl

/-- `pdmpObj` decomposes into `bodmpOpObj P π + p * bodmpFailObj P π`. -/
theorem pdmpObj_eq {N : ℕ} (P : DMPParams N) (p : ℝ) (π : StateActionFreq P) :
    pdmpObj P p π = bodmpOpObj P π + p * bodmpFailObj P π := by
  rw [pdmpObj_def, bodmpOpObj_def, bodmpFailObj_def]
  simp_rw [pCostRate_def, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- `pdmpObj` coincides with `Multiobjective.weightedObj ![1, p] (bodmpBiObj P)`. -/
lemma pdmpObj_eq_weightedObj {N : ℕ} (P : DMPParams N) (p : ℝ) (π : StateActionFreq P) :
    pdmpObj P p π = Multiobjective.weightedObj ![1, p] (bodmpBiObj P) π := by
  rw [Multiobjective.weightedObj_fin_two, bodmpBiObj_zero, bodmpBiObj_one, pdmpObj_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]

/-- For any strictly positive penalty `p > 0`, every optimal solution `πStar` of `p-DMP` over the
feasible polytope `{π | IsDMPFeasible P π}` is Pareto-efficient for `BO-DMP`. -/
theorem pdmp_optimal_isEfficient {N : ℕ} (P : DMPParams N) {p : ℝ} (hp : 0 < p)
    {πStar : StateActionFreq P} (hFeas : IsDMPFeasible P πStar)
    (hMin : IsMinOn (pdmpObj P p) {π | IsDMPFeasible P π} πStar) :
    Multiobjective.IsEfficient {π | IsDMPFeasible P π} (bodmpBiObj P) πStar := by
  have hw : ∀ i : Fin 2, 0 < (![1, p] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i
    · exact zero_lt_one
    · exact hp
  have hEq : pdmpObj P p = Multiobjective.weightedObj ![1, p] (bodmpBiObj P) := by
    funext π
    exact pdmpObj_eq_weightedObj P p π
  rw [hEq] at hMin
  exact Multiobjective.isEfficient_of_isMinOn_weightedObj hFeas hw hMin

/-- State-action frequency induced by a deterministic stationary policy `μ` and a state weight
vector `w`, concentrating all mass at `a = μ s`. -/
def policyStateActionFreq {N : ℕ} {M : Fin N → ℕ} (μ : DSPolicy M) (w : DMPState M → ℝ)
    (s : DMPState M) (a : FeasibleAction s) : ℝ :=
  if a = μ s then w s else 0

/-- Definitional equality for `policyStateActionFreq`. -/
lemma policyStateActionFreq_def {N : ℕ} {M : Fin N → ℕ} (μ : DSPolicy M)
    (w : DMPState M → ℝ) (s : DMPState M) (a : FeasibleAction s) :
    policyStateActionFreq μ w s a = if a = μ s then w s else 0 := by
  rfl

@[simp] lemma policyStateActionFreq_apply {N : ℕ} {M : Fin N → ℕ} (μ : DSPolicy M)
    (w : DMPState M → ℝ) (s : DMPState M) (a : FeasibleAction s) :
    policyStateActionFreq μ w s a = if a = μ s then w s else 0 := by
  rw [policyStateActionFreq_def]

/-- A state weight `w` satisfies continuous-time global balance for `dmpGenerator P μ` if and only
if `policyStateActionFreq μ w` is feasible for the `BO-DMP` linear program. -/
theorem isCTMCGlobalBalance_dmpGenerator_iff {N : ℕ} (P : DMPParams N)
    (μ : DSPolicy P.copies) (w : DMPState P.copies → ℝ) :
    ProbabilityTheory.IsCTMCGlobalBalance (dmpGenerator P μ) w ↔
      IsDMPFeasible P (policyStateActionFreq μ w) := by
  refine (ProbabilityTheory.isCTMCGlobalBalance_iff (dmpGenerator P μ) w).trans ?_
  rw [ProbabilityTheory.isProbWeight_iff w, isDMPFeasible_iff]
  have hnonneg : (∀ s, 0 ≤ w s) ↔ ∀ s a, 0 ≤ policyStateActionFreq μ w s a := by
    refine ⟨fun hw s a ↦ ?_, fun h s ↦ ?_⟩
    · rw [policyStateActionFreq_apply]
      split_ifs
      · exact hw s
      · exact le_rfl
    · simpa [policyStateActionFreq_apply] using h s (μ s)
  have hsum : (∑ s : DMPState P.copies, ∑ a : FeasibleAction s,
      policyStateActionFreq μ w s a) = ∑ s : DMPState P.copies, w s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [policyStateActionFreq_apply]
  have hbal :
      (∀ s' : DMPState P.copies,
        ∑ s ∈ Finset.univ.erase s', w s * dmpGenerator P μ s s' =
          w s' * ProbabilityTheory.outgoingRate (dmpGenerator P μ) s') ↔
      (∀ s' : DMPState P.copies,
        ∑ s : DMPState P.copies, ∑ a : FeasibleAction s,
          dmpRate P s a s' * policyStateActionFreq μ w s a = 0) := by
    refine forall_congr' fun s' ↦ ?_
    have hinner :
        (∑ s : DMPState P.copies, ∑ a : FeasibleAction s,
          dmpRate P s a s' * policyStateActionFreq μ w s a) =
        ∑ s : DMPState P.copies, w s * dmpGenerator P μ s s' := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [policyStateActionFreq_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, dmpGenerator_apply]
      ring
    rw [hinner, ← Matrix.departureRate_eq_outgoingRate,
      (isMarkovGenerator_dmpGenerator P μ).departureRate_eq_neg_diag s',
      ← Finset.add_sum_erase _ _ (Finset.mem_univ s')]
    constructor <;> intro h <;> linarith
  rw [hnonneg, hsum, hbal, and_assoc]

/-- Under `policyStateActionFreq μ w`, `bodmpOpObj` equals the stationary average operational cost
of policy `μ` under `w`. -/
theorem bodmpOpObj_policyStateActionFreq {N : ℕ} (P : DMPParams N)
    (μ : DSPolicy P.copies) (w : DMPState P.copies → ℝ) :
    bodmpOpObj P (policyStateActionFreq μ w) =
      ProbabilityTheory.stationaryAverageCost w (fun s ↦ opCostRate P s (μ s)) := by
  rw [bodmpOpObj_def, ProbabilityTheory.stationaryAverageCost_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [policyStateActionFreq_apply, mul_comm]

/-- Under `policyStateActionFreq μ w`, `bodmpFailObj` equals the stationary average failure rate of
policy `μ` under `w`. -/
theorem bodmpFailObj_policyStateActionFreq {N : ℕ} (P : DMPParams N)
    (μ : DSPolicy P.copies) (w : DMPState P.copies → ℝ) :
    bodmpFailObj P (policyStateActionFreq μ w) =
      ProbabilityTheory.stationaryAverageCost w (fun s ↦ failCostRate P s (μ s)) := by
  rw [bodmpFailObj_def, ProbabilityTheory.stationaryAverageCost_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [policyStateActionFreq_apply, mul_comm]

/-! ### 2. Event-Rate Scaling Invariance -/

/-- Componentwise scaling of failure and repair rates by positive multipliers `m i > 0`. -/
abbrev scaleComponentRates {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) : DMPParams N where
  copies := P.copies
  failRate i := m i * P.failRate i
  repairRate i := m i * P.repairRate i
  usageCost := P.usageCost
  repairCost := P.repairCost
  failRate_pos i := mul_pos (hm i) (P.failRate_pos i)
  repairRate_pos i := mul_pos (hm i) (P.repairRate_pos i)

/-- Componentwise scaling of `\alpha_i` and `\tau_i` by `m_i > 0` leaves `fullyActiveProb` (`p_i`)
unchanged. -/
@[simp] theorem fullyActiveProb_scaleComponentRates {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) :
    fullyActiveProb (scaleComponentRates P m hm) = fullyActiveProb P := by
  funext i
  rw [fullyActiveProb_def, fullyActiveProb_def]
  dsimp only [scaleComponentRates]
  rw [← mul_add, mul_div_mul_left _ _ (hm i).ne']

/-- Componentwise scaling of `\alpha_i` and `\tau_i` by `m_i > 0` leaves `fullyActiveFailProb`
(`q_i`) unchanged. -/
@[simp] theorem fullyActiveFailProb_scaleComponentRates {N : ℕ} (P : DMPParams N) (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) :
    fullyActiveFailProb (scaleComponentRates P m hm) = fullyActiveFailProb P := by
  funext i
  rw [fullyActiveFailProb_def, fullyActiveFailProb_def]
  dsimp only [scaleComponentRates]
  rw [← mul_add, mul_div_mul_left _ _ (hm i).ne']

/-- Uniform event-rate scaling multiplying all failure and repair rates of `P` by `m > 0`. -/
abbrev scaleRates {N : ℕ} (P : DMPParams N) (m : ℝ) (hm : 0 < m) : DMPParams N :=
  scaleComponentRates P (fun _ ↦ m) (fun _ ↦ hm)

/-- Definitional equality for `scaleRates`. -/
lemma scaleRates_def {N : ℕ} (P : DMPParams N) (m : ℝ) (hm : 0 < m) :
    scaleRates P m hm = scaleComponentRates P (fun _ ↦ m) (fun _ ↦ hm) := by
  rfl

lemma dmpTotalExitRate_scaleRates {N : ℕ} (P : DMPParams N) (m : ℝ) (hm : 0 < m)
    (v : DMPState P.copies) :
    dmpTotalExitRate (scaleRates P m hm) v = m * dmpTotalExitRate P v := by
  rw [dmpTotalExitRate_def, dmpTotalExitRate_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [scaleRates, scaleComponentRates]
  ring

lemma dmpOffDiagRate_scaleRates {N : ℕ} (P : DMPParams N) (m : ℝ) (hm : 0 < m)
    (v s' : DMPState P.copies) :
    dmpOffDiagRate (scaleRates P m hm) v s' = m * dmpOffDiagRate P v s' := by
  rw [dmpOffDiagRate_def, dmpOffDiagRate_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [scaleRates, scaleComponentRates]
  rw [mul_add]
  congr 1
  · split_ifs <;> ring
  · split_ifs <;> ring

/-- Uniform rate scaling by `m > 0` scales every entry of `dmpRate` by `m`. -/
theorem dmpRate_scaleRates {N : ℕ} (P : DMPParams N) (m : ℝ) (hm : 0 < m)
    (s : DMPState P.copies) (a : FeasibleAction s) (s' : DMPState P.copies) :
    dmpRate (scaleRates P m hm) s a s' = m * dmpRate P s a s' := by
  rw [dmpRate_def (scaleRates P m hm), dmpRate_def P]
  split_ifs
  · rw [dmpTotalExitRate_scaleRates, mul_neg]
  · exact dmpOffDiagRate_scaleRates P m hm (postDecision s a) s'

/-- Uniform event-rate scaling preserves `IsDMPFeasible`. -/
theorem isDMPFeasible_scaleRates_iff {N : ℕ} (P : DMPParams N) (m : ℝ) (hm : 0 < m)
    (π : StateActionFreq P) :
    IsDMPFeasible (scaleRates P m hm) π ↔ IsDMPFeasible P π := by
  rw [isDMPFeasible_iff (P := scaleRates P m hm), isDMPFeasible_iff (P := P)]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun s' ↦ ?_
  simp_rw [dmpRate_scaleRates P m hm, mul_assoc, ← Finset.mul_sum]
  exact mul_eq_zero_iff_left hm.ne'

lemma opCostRate_scaleRates {N : ℕ} (P : DMPParams N) (m : ℝ) (hm : 0 < m)
    (s : DMPState P.copies) (a : FeasibleAction s) :
    opCostRate (scaleRates P m hm) s a = opCostRate P s a := by
  rw [opCostRate_def (scaleRates P m hm), opCostRate_def P,
    usageCostRate_def (scaleRates P m hm), usageCostRate_def P,
    repairCostRate_def (scaleRates P m hm), repairCostRate_def P]

lemma failCostRate_scaleRates {N : ℕ} (P : DMPParams N) (m : ℝ) (hm : 0 < m)
    (s : DMPState P.copies) (a : FeasibleAction s) :
    failCostRate (scaleRates P m hm) s a = failCostRate P s a := by
  rw [failCostRate_def (scaleRates P m hm), failCostRate_def P]

theorem bodmpOpObj_scaleRates {N : ℕ} (P : DMPParams N) (m : ℝ) (hm : 0 < m)
    (π : StateActionFreq P) :
    bodmpOpObj (scaleRates P m hm) π = bodmpOpObj P π := by
  rw [bodmpOpObj_def (scaleRates P m hm), bodmpOpObj_def P]
  simp_rw [opCostRate_scaleRates P m hm]

theorem bodmpFailObj_scaleRates {N : ℕ} (P : DMPParams N) (m : ℝ) (hm : 0 < m)
    (π : StateActionFreq P) :
    bodmpFailObj (scaleRates P m hm) π = bodmpFailObj P π := by
  rw [bodmpFailObj_def (scaleRates P m hm), bodmpFailObj_def P]
  simp_rw [failCostRate_scaleRates P m hm]

theorem bodmpBiObj_scaleRates {N : ℕ} (P : DMPParams N) (m : ℝ) (hm : 0 < m)
    (π : StateActionFreq P) :
    bodmpBiObj (scaleRates P m hm) π = bodmpBiObj P π := by
  rw [bodmpBiObj_def (scaleRates P m hm), bodmpBiObj_def P,
    bodmpOpObj_scaleRates P m hm, bodmpFailObj_scaleRates P m hm]

/-! ### 3. Nested-Design Policy Emulation -/

/-- Embed a single-component state from copy count `M₁` into `M₂ ≥ M₁` by keeping all `M₂ - M₁`
extra copies permanently damaged and unmaintained, preserving `healthy` and `repairing`. -/
def embedCompState {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (s : CompState M₁) : CompState M₂ where
  repairing := s.repairing
  damaged := s.damaged + (M₂ - M₁)
  sum_le := by
    have hs := s.sum_le
    omega

/-- Definitional equality for `embedCompState`. -/
lemma embedCompState_def {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (s : CompState M₁) :
    embedCompState h s = ⟨s.repairing, s.damaged + (M₂ - M₁), by have := s.sum_le; omega⟩ := by
  rfl

@[simp] lemma embedCompState_repairing {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (s : CompState M₁) :
    (embedCompState h s).repairing = s.repairing := by
  rw [embedCompState_def]

@[simp] lemma embedCompState_damaged {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (s : CompState M₁) :
    (embedCompState h s).damaged = s.damaged + (M₂ - M₁) := by
  rw [embedCompState_def]

@[simp] lemma embedCompState_healthy {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (s : CompState M₁) :
    (embedCompState h s).healthy = s.healthy := by
  have h1 := s.healthy_add_repairing_add_damaged
  have h2 := (embedCompState h s).healthy_add_repairing_add_damaged
  simp only [embedCompState_repairing, embedCompState_damaged] at h2
  omega

lemma embedCompState_injective {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    Function.Injective (embedCompState h) := by
  intro s₁ s₂ heq
  have hr := congrArg CompState.repairing heq
  have hd := congrArg CompState.damaged heq
  simp only [embedCompState_repairing, embedCompState_damaged] at hr hd
  ext
  · exact hr
  · omega

/-- Embed a full system state from `M₁` into a dominating design `M₂` (`∀ i, M₁ i ≤ M₂ i`) by
keeping `M₂ i - M₁ i` extra copies permanently damaged and unmaintained. -/
def embedDMPState {N : ℕ} {M₁ M₂ : Fin N → ℕ} (hM : ∀ i, M₁ i ≤ M₂ i)
    (s : DMPState M₁) : DMPState M₂ :=
  fun i ↦ embedCompState (hM i) (s i)

/-- Definitional equality for `embedDMPState`. -/
lemma embedDMPState_def {N : ℕ} {M₁ M₂ : Fin N → ℕ} (hM : ∀ i, M₁ i ≤ M₂ i)
    (s : DMPState M₁) :
    embedDMPState hM s = fun i ↦ embedCompState (hM i) (s i) := by
  rfl

@[simp] lemma embedDMPState_apply {N : ℕ} {M₁ M₂ : Fin N → ℕ} (hM : ∀ i, M₁ i ≤ M₂ i)
    (s : DMPState M₁) (i : Fin N) :
    embedDMPState hM s i = embedCompState (hM i) (s i) := by
  rw [embedDMPState_def]

lemma embedDMPState_injective {N : ℕ} {M₁ M₂ : Fin N → ℕ} (hM : ∀ i, M₁ i ≤ M₂ i) :
    Function.Injective (embedDMPState hM) := by
  intro s₁ s₂ heq
  funext i
  exact embedCompState_injective (hM i) (congrFun heq i)

/-- Embed a feasible action `a ∈ \mathcal{A}(s)` into `\mathcal{A}(\mathrm{embedDMPState}\, s)`
by starting the exact same repair counts `a.start` and ignoring the `M₂ i - M₁ i` extra copies. -/
def embedAction {N : ℕ} {M₁ M₂ : Fin N → ℕ} (hM : ∀ i, M₁ i ≤ M₂ i)
    {s : DMPState M₁} (a : FeasibleAction s) : FeasibleAction (embedDMPState hM s) where
  start := a.start
  start_le i := by
    simp only [embedDMPState_apply, embedCompState_damaged]
    exact le_trans (a.start_le i) (Nat.le_add_right _ _)

/-- Definitional equality for `embedAction`. -/
lemma embedAction_def {N : ℕ} {M₁ M₂ : Fin N → ℕ} (hM : ∀ i, M₁ i ≤ M₂ i)
    {s : DMPState M₁} (a : FeasibleAction s) :
    embedAction hM a = ⟨a.start, fun i ↦ by
      simp only [embedDMPState_apply, embedCompState_damaged]
      exact le_trans (a.start_le i) (Nat.le_add_right _ _)⟩ := by
  rfl

@[simp] lemma embedAction_start {N : ℕ} {M₁ M₂ : Fin N → ℕ} (hM : ∀ i, M₁ i ≤ M₂ i)
    {s : DMPState M₁} (a : FeasibleAction s) (i : Fin N) :
    (embedAction hM a).start i = a.start i := by
  rw [embedAction_def]

/-- `postDecision` commutes with `embedDMPState` and `embedAction`. -/
lemma postDecision_embedDMPState {N : ℕ} {M₁ M₂ : Fin N → ℕ} (hM : ∀ i, M₁ i ≤ M₂ i)
    (s : DMPState M₁) (a : FeasibleAction s) :
    postDecision (embedDMPState hM s) (embedAction hM a) =
      embedDMPState hM (postDecision s a) := by
  funext i
  have ha := a.start_le i
  ext
  · simp
  · simp only [postDecision_damaged, embedDMPState_apply, embedCompState_damaged, embedAction_start]
    omega

private lemma failStep_embedDMPState {N : ℕ} {M₁ M₂ : Fin N → ℕ} (hM : ∀ i, M₁ i ≤ M₂ i)
    (v : DMPState M₁) (i : Fin N) (h : 0 < (v i).healthy)
    (h' : 0 < (embedDMPState hM v i).healthy) :
    failStep (embedDMPState hM v) i h' = embedDMPState hM (failStep v i h) := by
  funext j
  by_cases hji : j = i
  · subst hji
    ext
    · simp
    · simp only [failStep_same, CompState.fail_damaged, embedDMPState_apply, embedCompState_damaged]
      omega
  · simp [failStep_ne _ _ hji]

private lemma repairStep_embedDMPState {N : ℕ} {M₁ M₂ : Fin N → ℕ} (hM : ∀ i, M₁ i ≤ M₂ i)
    (v : DMPState M₁) (i : Fin N) (h : 0 < (v i).repairing)
    (h' : 0 < (embedDMPState hM v i).repairing) :
    repairStep (embedDMPState hM v) i h' = embedDMPState hM (repairStep v i h) := by
  funext j
  by_cases hji : j = i
  · subst hji
    ext <;> simp
  · simp [repairStep_ne _ _ hji]

/-- Operational cost rate is preserved under nested-design state-action embedding whenever usage
and repair cost parameters agree. -/
theorem opCostRate_embedDMPState {N : ℕ} {P₁ P₂ : DMPParams N}
    (hM : ∀ i, P₁.copies i ≤ P₂.copies i)
    (hUsage : P₁.usageCost = P₂.usageCost) (hRepair : P₁.repairCost = P₂.repairCost)
    (s : DMPState P₁.copies) (a : FeasibleAction s) :
    opCostRate P₂ (embedDMPState hM s) (embedAction hM a) = opCostRate P₁ s a := by
  rw [opCostRate_def, opCostRate_def, postDecision_embedDMPState]
  congr 1
  · rw [usageCostRate_def, usageCostRate_def, hUsage]
    have hfilt : (Finset.univ.filter fun i : Fin N ↦
        0 < (embedDMPState hM (postDecision s a) i).healthy) =
        (Finset.univ.filter fun i : Fin N ↦ 0 < (postDecision s a i).healthy) := by
      ext i
      simp
    simp_rw [hfilt]
  · rw [repairCostRate_def, repairCostRate_def, hRepair]
    simp

/-- Failure cost rate is preserved under nested-design state-action embedding. -/
theorem failCostRate_embedDMPState {N : ℕ} {P₁ P₂ : DMPParams N}
    (hM : ∀ i, P₁.copies i ≤ P₂.copies i) (s : DMPState P₁.copies) (a : FeasibleAction s) :
    failCostRate P₂ (embedDMPState hM s) (embedAction hM a) = failCostRate P₁ s a := by
  rw [failCostRate_def, failCostRate_def, postDecision_embedDMPState]
  simp

/-- Transition rate `dmpRate` on the embedded image equals the smaller-system `dmpRate`. -/
theorem dmpRate_embedDMPState {N : ℕ} {P₁ P₂ : DMPParams N}
    (hM : ∀ i, P₁.copies i ≤ P₂.copies i)
    (hFail : P₁.failRate = P₂.failRate) (hRep : P₁.repairRate = P₂.repairRate)
    (s : DMPState P₁.copies) (a : FeasibleAction s) (s' : DMPState P₁.copies) :
    dmpRate P₂ (embedDMPState hM s) (embedAction hM a) (embedDMPState hM s') =
      dmpRate P₁ s a s' := by
  rw [dmpRate_def, dmpRate_def, postDecision_embedDMPState]
  simp only [(embedDMPState_injective hM).eq_iff]
  split_ifs
  · rw [dmpTotalExitRate_def, dmpTotalExitRate_def, hFail, hRep]
    simp
  · rw [dmpOffDiagRate_def, dmpOffDiagRate_def, hFail, hRep]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    · by_cases hh : 0 < (postDecision s a i).healthy
      · have hh' : 0 < (embedDMPState hM (postDecision s a) i).healthy := by simpa using hh
        simp only [hh, ↓reduceDIte, embedDMPState_apply, embedCompState_healthy,
          failStep_embedDMPState hM (postDecision s a) i hh hh',
          (embedDMPState_injective hM).eq_iff]
      · have hh' : ¬ 0 < (embedDMPState hM (postDecision s a) i).healthy := by simpa using hh
        simp only [hh, hh', ↓reduceDIte]
    · by_cases hr : 0 < (postDecision s a i).repairing
      · have hr' : 0 < (embedDMPState hM (postDecision s a) i).repairing := by simpa using hr
        simp only [hr, ↓reduceDIte, embedDMPState_apply, embedCompState_repairing,
          repairStep_embedDMPState hM (postDecision s a) i hr hr',
          (embedDMPState_injective hM).eq_iff]
      · have hr' : ¬ 0 < (embedDMPState hM (postDecision s a) i).repairing := by simpa using hr
        simp only [hr, hr', ↓reduceDIte]

/-- Transition rate from any embedded state-action pair to a state outside
`Set.range (embedDMPState hM)` vanishes identically. -/
theorem dmpRate_embedDMPState_of_not_mem_range {N : ℕ} {P₁ P₂ : DMPParams N}
    (hM : ∀ i, P₁.copies i ≤ P₂.copies i) (s : DMPState P₁.copies) (a : FeasibleAction s)
    {s₂' : DMPState P₂.copies} (hs₂' : s₂' ∉ Set.range (embedDMPState hM)) :
    dmpRate P₂ (embedDMPState hM s) (embedAction hM a) s₂' = 0 := by
  have hne : s₂' ≠ embedDMPState hM s := fun heq ↦ hs₂' ⟨s, heq.symm⟩
  rw [dmpRate_of_ne P₂ _ hne, postDecision_embedDMPState, dmpOffDiagRate_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 : (if h : 0 < (embedDMPState hM (postDecision s a) i).healthy then
      if s₂' = failStep (embedDMPState hM (postDecision s a)) i h then
        ((embedDMPState hM (postDecision s a) i).healthy : ℝ) * P₂.failRate i
      else 0
    else 0) = 0 := by
    split_ifs with h' heq
    · have h : 0 < (postDecision s a i).healthy := by simpa using h'
      rw [failStep_embedDMPState hM (postDecision s a) i h h'] at heq
      exact absurd ⟨failStep (postDecision s a) i h, heq.symm⟩ hs₂'
    · rfl
    · rfl
  have h2 : (if h : 0 < (embedDMPState hM (postDecision s a) i).repairing then
      if s₂' = repairStep (embedDMPState hM (postDecision s a)) i h then
        ((embedDMPState hM (postDecision s a) i).repairing : ℝ) * P₂.repairRate i
      else 0
    else 0) = 0 := by
    split_ifs with h' heq
    · have h : 0 < (postDecision s a i).repairing := by simpa using h'
      rw [repairStep_embedDMPState hM (postDecision s a) i h h'] at heq
      exact absurd ⟨repairStep (postDecision s a) i h, heq.symm⟩ hs₂'
    · rfl
    · rfl
  rw [h1, h2, add_zero]

/-- Project a state `s₂ : DMPState M₂` satisfying `∀ i, M₂ i - M₁ i ≤ (s₂ i).damaged` back to
`DMPState M₁` by removing the `M₂ i - M₁ i` permanently damaged extra copies. -/
def unembedDMPState {N : ℕ} {M₁ M₂ : Fin N → ℕ} (hM : ∀ i, M₁ i ≤ M₂ i)
    (s₂ : DMPState M₂) (hs : ∀ i, M₂ i - M₁ i ≤ (s₂ i).damaged) : DMPState M₁ :=
  fun i ↦
    ⟨(s₂ i).repairing, (s₂ i).damaged - (M₂ i - M₁ i), by
      have hsum := (s₂ i).sum_le
      have hmi := hM i
      have hdi := hs i
      omega⟩

/-- Definitional equality for `unembedDMPState`. -/
lemma unembedDMPState_def {N : ℕ} {M₁ M₂ : Fin N → ℕ} (hM : ∀ i, M₁ i ≤ M₂ i)
    (s₂ : DMPState M₂) (hs : ∀ i, M₂ i - M₁ i ≤ (s₂ i).damaged) :
    unembedDMPState hM s₂ hs =
      fun i ↦ ⟨(s₂ i).repairing, (s₂ i).damaged - (M₂ i - M₁ i), by
        have := (s₂ i).sum_le; have := hM i; have := hs i; omega⟩ := by
  rfl

lemma embedDMPState_unembedDMPState {N : ℕ} {M₁ M₂ : Fin N → ℕ}
    (hM : ∀ i, M₁ i ≤ M₂ i) (s₂ : DMPState M₂)
    (hs : ∀ i, M₂ i - M₁ i ≤ (s₂ i).damaged) :
    embedDMPState hM (unembedDMPState hM s₂ hs) = s₂ := by
  funext i
  have hdi := hs i
  ext
  · simp [unembedDMPState_def]
  · simp only [embedDMPState_apply, embedCompState_damaged, unembedDMPState_def]
    omega

lemma unembedDMPState_embedDMPState {N : ℕ} {M₁ M₂ : Fin N → ℕ}
    (hM : ∀ i, M₁ i ≤ M₂ i) (s₁ : DMPState M₁)
    (hs : ∀ i, M₂ i - M₁ i ≤ (embedDMPState hM s₁ i).damaged) :
    unembedDMPState hM (embedDMPState hM s₁) hs = s₁ := by
  funext i
  ext <;> simp [unembedDMPState_def]

private lemma eval_freq_congr {N : ℕ} {M : Fin N → ℕ}
    (π : (s : DMPState M) → FeasibleAction s → ℝ)
    {s s' : DMPState M} (hs : s = s') (a : FeasibleAction s) (a' : FeasibleAction s')
    (ha : a.start = a'.start) :
    π s a = π s' a' := by
  subst hs
  congr 1
  exact FeasibleAction.ext ha

/-- Lift a state-action frequency `π₁` from design `P₁` to a dominating design `P₂`
(`∀ i, P₁.copies i ≤ P₂.copies i`) by assigning mass `π₁ s₁ a₁` on embedded pairs
`(embedDMPState hM s₁, embedAction hM a₁)` and `0` elsewhere. -/
def liftStateActionFreq {N : ℕ} {P₁ P₂ : DMPParams N}
    (hM : ∀ i, P₁.copies i ≤ P₂.copies i) (π₁ : StateActionFreq P₁) :
    StateActionFreq P₂ :=
  fun s₂ a₂ ↦
    if hs : ∀ i, P₂.copies i - P₁.copies i ≤ (s₂ i).damaged then
      if ha : ∀ i, a₂.start i ≤ (unembedDMPState hM s₂ hs i).damaged then
        π₁ (unembedDMPState hM s₂ hs) ⟨a₂.start, ha⟩
      else 0
    else 0

/-- Definitional equality for `liftStateActionFreq`. -/
lemma liftStateActionFreq_def {N : ℕ} {P₁ P₂ : DMPParams N}
    (hM : ∀ i, P₁.copies i ≤ P₂.copies i) (π₁ : StateActionFreq P₁)
    (s₂ : DMPState P₂.copies) (a₂ : FeasibleAction s₂) :
    liftStateActionFreq hM π₁ s₂ a₂ =
      if hs : ∀ i, P₂.copies i - P₁.copies i ≤ (s₂ i).damaged then
        if ha : ∀ i, a₂.start i ≤ (unembedDMPState hM s₂ hs i).damaged then
          π₁ (unembedDMPState hM s₂ hs) ⟨a₂.start, ha⟩
        else 0
      else 0 := by
  rfl

@[simp] lemma liftStateActionFreq_embed {N : ℕ} {P₁ P₂ : DMPParams N}
    (hM : ∀ i, P₁.copies i ≤ P₂.copies i) (π₁ : StateActionFreq P₁)
    (s₁ : DMPState P₁.copies) (a₁ : FeasibleAction s₁) :
    liftStateActionFreq hM π₁ (embedDMPState hM s₁) (embedAction hM a₁) = π₁ s₁ a₁ := by
  rw [liftStateActionFreq_def]
  have hs0 : ∀ i, P₂.copies i - P₁.copies i ≤ (embedDMPState hM s₁ i).damaged := fun i ↦ by
    simp
  split_ifs with ha
  · exact eval_freq_congr π₁ (unembedDMPState_embedDMPState hM s₁ hs0) _ a₁ rfl
  · exfalso
    apply ha
    intro i
    rw [unembedDMPState_embedDMPState hM s₁ hs0, embedAction_start]
    exact a₁.start_le i

private lemma sum_mul_liftStateActionFreq {N : ℕ} {P₁ P₂ : DMPParams N}
    (hM : ∀ i, P₁.copies i ≤ P₂.copies i) (π₁ : StateActionFreq P₁)
    (g : (s₂ : DMPState P₂.copies) → FeasibleAction s₂ → ℝ) :
    (∑ s₂ : DMPState P₂.copies, ∑ a₂ : FeasibleAction s₂,
        g s₂ a₂ * liftStateActionFreq hM π₁ s₂ a₂) =
      ∑ s₁ : DMPState P₁.copies, ∑ a₁ : FeasibleAction s₁,
        g (embedDMPState hM s₁) (embedAction hM a₁) * π₁ s₁ a₁ := by
  have houter :
      (∑ s₂ : DMPState P₂.copies, ∑ a₂ : FeasibleAction s₂,
        g s₂ a₂ * liftStateActionFreq hM π₁ s₂ a₂) =
      ∑ s₂ ∈ Finset.univ.filter
        (fun s₂ : DMPState P₂.copies ↦ ∀ i, P₂.copies i - P₁.copies i ≤ (s₂ i).damaged),
        ∑ a₂ : FeasibleAction s₂, g s₂ a₂ * liftStateActionFreq hM π₁ s₂ a₂ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s₂ _ hs₂ ↦ ?_
    rw [Finset.mem_filter] at hs₂
    have hns : ¬ ∀ i, P₂.copies i - P₁.copies i ≤ (s₂ i).damaged := fun h ↦
      hs₂ ⟨Finset.mem_univ s₂, h⟩
    refine Finset.sum_eq_zero fun a₂ _ ↦ ?_
    rw [liftStateActionFreq_def]
    split_ifs
    exact mul_zero _
  rw [houter]
  symm
  refine Finset.sum_bij (fun s₁ _ ↦ embedDMPState hM s₁)
    (fun s₁ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by simp⟩)
    (fun s₁ _ s₁' _ heq ↦ embedDMPState_injective hM heq)
    (fun s₂ hs₂ ↦ ⟨unembedDMPState hM s₂ (Finset.mem_filter.mp hs₂).2,
      Finset.mem_univ _, embedDMPState_unembedDMPState hM s₂ _⟩)
    fun s₁ _ ↦ ?_
  have hinner :
      (∑ a₂ : FeasibleAction (embedDMPState hM s₁),
        g (embedDMPState hM s₁) a₂ * liftStateActionFreq hM π₁ (embedDMPState hM s₁) a₂) =
      ∑ a₂ ∈ Finset.univ.filter
        (fun a₂ : FeasibleAction (embedDMPState hM s₁) ↦ ∀ i, a₂.start i ≤ (s₁ i).damaged),
        g (embedDMPState hM s₁) a₂ * liftStateActionFreq hM π₁ (embedDMPState hM s₁) a₂ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a₂ _ ha₂ ↦ ?_
    rw [Finset.mem_filter] at ha₂
    have hna : ¬ ∀ i, a₂.start i ≤ (s₁ i).damaged := fun h ↦ ha₂ ⟨Finset.mem_univ a₂, h⟩
    rw [liftStateActionFreq_def]
    split_ifs with hs ha
    · exfalso
      apply hna
      intro i
      have hi := ha i
      rwa [unembedDMPState_embedDMPState hM s₁ hs] at hi
    · exact mul_zero _
    · exact mul_zero _
  rw [hinner]
  refine Finset.sum_bij (fun a₁ _ ↦ embedAction hM a₁)
    (fun a₁ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ a₁.start_le i⟩)
    (fun a₁ _ a₁' _ heq ↦ FeasibleAction.ext (congrArg (fun u ↦ u.start) heq))
    (fun a₂ ha₂ ↦ ⟨⟨a₂.start, (Finset.mem_filter.mp ha₂).2⟩, Finset.mem_univ _,
      FeasibleAction.ext rfl⟩)
    fun a₁ _ ↦ by rw [liftStateActionFreq_embed]

/-- Lifting any feasible state-action frequency `π₁` of `P₁` along a dominating design `P₂`
(`∀ i, P₁.copies i ≤ P₂.copies i`) with matching rate parameters yields a feasible state-action
frequency of `P₂`. -/
theorem isDMPFeasible_liftStateActionFreq {N : ℕ} {P₁ P₂ : DMPParams N}
    (hM : ∀ i, P₁.copies i ≤ P₂.copies i)
    (hFail : P₁.failRate = P₂.failRate) (hRep : P₁.repairRate = P₂.repairRate)
    {π₁ : StateActionFreq P₁} (hπ₁ : IsDMPFeasible P₁ π₁) :
    IsDMPFeasible P₂ (liftStateActionFreq hM π₁) := by
  rw [isDMPFeasible_iff]
  refine ⟨fun s₂ a₂ ↦ ?_, ?_, fun s₂' ↦ ?_⟩
  · rw [liftStateActionFreq_def]
    split_ifs
    · exact hπ₁.nonneg _ _
    · exact le_rfl
    · exact le_rfl
  · have hsum := sum_mul_liftStateActionFreq hM π₁ (fun _ _ ↦ 1)
    simp only [one_mul] at hsum
    rw [hsum, hπ₁.sum_eq_one]
  · rw [sum_mul_liftStateActionFreq hM π₁ (fun s₂ a₂ ↦ dmpRate P₂ s₂ a₂ s₂')]
    by_cases hmem : s₂' ∈ Set.range (embedDMPState hM)
    · obtain ⟨s₁', rfl⟩ := hmem
      simp_rw [dmpRate_embedDMPState hM hFail hRep _ _ s₁']
      exact hπ₁.balance s₁'
    · refine Finset.sum_eq_zero fun s₁ _ ↦ Finset.sum_eq_zero fun a₁ _ ↦ ?_
      rw [dmpRate_embedDMPState_of_not_mem_range hM s₁ a₁ hmem, zero_mul]

/-- Lifting a state-action frequency to a dominating design preserves `bodmpOpObj`. -/
theorem bodmpOpObj_liftStateActionFreq {N : ℕ} {P₁ P₂ : DMPParams N}
    (hM : ∀ i, P₁.copies i ≤ P₂.copies i)
    (hUsage : P₁.usageCost = P₂.usageCost) (hRepair : P₁.repairCost = P₂.repairCost)
    (π₁ : StateActionFreq P₁) :
    bodmpOpObj P₂ (liftStateActionFreq hM π₁) = bodmpOpObj P₁ π₁ := by
  rw [bodmpOpObj_def, sum_mul_liftStateActionFreq hM π₁ (opCostRate P₂), bodmpOpObj_def]
  refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [opCostRate_embedDMPState hM hUsage hRepair]

/-- Lifting a state-action frequency to a dominating design preserves `bodmpFailObj`. -/
theorem bodmpFailObj_liftStateActionFreq {N : ℕ} {P₁ P₂ : DMPParams N}
    (hM : ∀ i, P₁.copies i ≤ P₂.copies i) (π₁ : StateActionFreq P₁) :
    bodmpFailObj P₂ (liftStateActionFreq hM π₁) = bodmpFailObj P₁ π₁ := by
  rw [bodmpFailObj_def, sum_mul_liftStateActionFreq hM π₁ (failCostRate P₂), bodmpFailObj_def]
  refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [failCostRate_embedDMPState hM]

/-- Lifting a state-action frequency to a dominating design preserves `bodmpBiObj`. -/
theorem bodmpBiObj_liftStateActionFreq {N : ℕ} {P₁ P₂ : DMPParams N}
    (hM : ∀ i, P₁.copies i ≤ P₂.copies i)
    (hUsage : P₁.usageCost = P₂.usageCost) (hRepair : P₁.repairCost = P₂.repairCost)
    (π₁ : StateActionFreq P₁) :
    bodmpBiObj P₂ (liftStateActionFreq hM π₁) = bodmpBiObj P₁ π₁ := by
  rw [bodmpBiObj_def, bodmpBiObj_def, bodmpOpObj_liftStateActionFreq hM hUsage hRepair,
    bodmpFailObj_liftStateActionFreq hM]

/-! ### 4. p-IDDMP Formulation and Linking Properties -/

/-- Binary design matrix `x_{i, j} ∈ \{0, 1\}` specifying whether copy slot `j` of component type
`i` is installed. -/
abbrev BinaryDesign {N : ℕ} (M : Fin N → ℕ) :=
  (i : Fin N) → Fin (M i) → Bool

/-- Symmetry-breaking constraint `x_{i, j+1} ≤ x_{i, j}` ensuring copies of each component type
are installed in contiguous prefix slots. -/
def BinaryDesign.IsSymmetryBroken {N : ℕ} {M : Fin N → ℕ} (x : BinaryDesign M) : Prop :=
  ∀ (i : Fin N) (j : Fin (M i)) (hj : j.val + 1 < M i),
    x i ⟨j.val + 1, hj⟩ = true → x i j = true

/-- Definitional equality for `BinaryDesign.IsSymmetryBroken`. -/
lemma BinaryDesign.isSymmetryBroken_def {N : ℕ} {M : Fin N → ℕ} (x : BinaryDesign M) :
    x.IsSymmetryBroken =
      ∀ (i : Fin N) (j : Fin (M i)) (hj : j.val + 1 < M i),
        x i ⟨j.val + 1, hj⟩ = true → x i j = true := by
  rfl

@[simp] lemma BinaryDesign.isSymmetryBroken_iff {N : ℕ} {M : Fin N → ℕ} {x : BinaryDesign M} :
    x.IsSymmetryBroken ↔
      ∀ (i : Fin N) (j : Fin (M i)) (hj : j.val + 1 < M i),
        x i ⟨j.val + 1, hj⟩ = true → x i j = true := by
  rw [BinaryDesign.isSymmetryBroken_def]

/-- Total number of installed copies `\sum_{j=1}^{M_i} x_{i, j}` of component type `i` under a
binary design `x`. -/
def BinaryDesign.copyCount {N : ℕ} {M : Fin N → ℕ} (x : BinaryDesign M) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun j : Fin (M i) ↦ x i j = true).card

/-- Definitional equality for `BinaryDesign.copyCount`. -/
lemma BinaryDesign.copyCount_def {N : ℕ} {M : Fin N → ℕ} (x : BinaryDesign M) (i : Fin N) :
    x.copyCount i = (Finset.univ.filter fun j : Fin (M i) ↦ x i j = true).card := by
  rfl

lemma BinaryDesign.copyCount_le {N : ℕ} {M : Fin N → ℕ} (x : BinaryDesign M) (i : Fin N) :
    x.copyCount i ≤ M i := by
  rw [BinaryDesign.copyCount_def]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- Downward closure of `x i · = true` along slot indices under `IsSymmetryBroken`. -/
lemma BinaryDesign.IsSymmetryBroken.mono {N : ℕ} {M : Fin N → ℕ} {x : BinaryDesign M}
    (hx : x.IsSymmetryBroken) {i : Fin N} {j k : Fin (M i)} (hjk : j.val ≤ k.val)
    (hk : x i k = true) : x i j = true := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
  induction d generalizing k with
  | zero =>
    have heq : j = k := Fin.ext (by omega)
    rwa [heq]
  | succ d ih =>
    have hk'_lt : j.val + d < M i := by
      have := k.isLt
      omega
    let k' : Fin (M i) := ⟨j.val + d, hk'_lt⟩
    have hsucc : (⟨k'.val + 1, by dsimp [k']; omega⟩ : Fin (M i)) = k :=
      Fin.ext (by dsimp [k']; omega)
    have hk'_true : x i k' = true := hx i k' (by dsimp [k']; omega) (hsucc.symm ▸ hk)
    exact ih (Nat.le_add_right _ _) hk'_true rfl

/-- Under `IsSymmetryBroken`, `x i j = false` implies `x.copyCount i ≤ j.val`. -/
lemma BinaryDesign.IsSymmetryBroken.copyCount_le_of_eq_false {N : ℕ} {M : Fin N → ℕ}
    {x : BinaryDesign M} (hx : x.IsSymmetryBroken) {i : Fin N} {j : Fin (M i)}
    (hj : x i j = false) : x.copyCount i ≤ j.val := by
  rw [BinaryDesign.copyCount_def]
  let f : Fin j.val → Fin (M i) := fun r ↦ ⟨r.val, lt_trans r.isLt j.isLt⟩
  have hsub : (Finset.univ.filter fun t : Fin (M i) ↦ x i t = true) ⊆
      Finset.univ.image f := by
    intro t ht
    rw [Finset.mem_filter] at ht
    have hlt : t.val < j.val := by
      by_contra hge
      have htrue := hx.mono (Nat.le_of_not_lt hge) ht.2
      rw [hj] at htrue
      exact Bool.false_ne_true htrue
    exact Finset.mem_image.mpr ⟨⟨t.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  exact le_trans (Finset.card_le_card hsub)
    (le_trans Finset.card_image_le (by simp))

/-- Under `IsSymmetryBroken`, `x i j = true` implies `j.val < x.copyCount i`. -/
lemma BinaryDesign.IsSymmetryBroken.lt_copyCount_of_eq_true {N : ℕ} {M : Fin N → ℕ}
    {x : BinaryDesign M} (hx : x.IsSymmetryBroken) {i : Fin N} {j : Fin (M i)}
    (hj : x i j = true) : j.val < x.copyCount i := by
  rw [BinaryDesign.copyCount_def]
  let f : Fin (j.val + 1) → Fin (M i) :=
    fun r ↦ ⟨r.val, lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt j.isLt)⟩
  have hinj : Function.Injective f := fun r₁ r₂ h ↦ Fin.ext (congrArg (fun u ↦ u.val) h)
  have hsub : Finset.univ.image f ⊆
      (Finset.univ.filter fun t : Fin (M i) ↦ x i t = true) := by
    intro t ht
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hx.mono (Nat.lt_succ_iff.mp r.isLt) hj⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- Exact characterization of `x i j = true` via `j.val < x.copyCount i` under symmetry breaking. -/
lemma BinaryDesign.IsSymmetryBroken.eq_true_iff {N : ℕ} {M : Fin N → ℕ}
    {x : BinaryDesign M} (hx : x.IsSymmetryBroken) (i : Fin N) (j : Fin (M i)) :
    x i j = true ↔ j.val < x.copyCount i := by
  refine ⟨hx.lt_copyCount_of_eq_true, fun hlt ↦ ?_⟩
  cases h : x i j
  · exact absurd (hx.copyCount_le_of_eq_false h) (not_le_of_gt hlt)
  · rfl

/-- Exact characterization of `x i j = false` via `x.copyCount i ≤ j.val` under symmetry
breaking. -/
lemma BinaryDesign.IsSymmetryBroken.eq_false_iff {N : ℕ} {M : Fin N → ℕ}
    {x : BinaryDesign M} (hx : x.IsSymmetryBroken) (i : Fin N) (j : Fin (M i)) :
    x i j = false ↔ x.copyCount i ≤ j.val := by
  refine ⟨hx.copyCount_le_of_eq_false, fun hle ↦ ?_⟩
  cases h : x i j
  · rfl
  · exact absurd (hx.lt_copyCount_of_eq_true h) (not_lt_of_ge hle)

/-- Feasibility of a joint design-and-maintenance solution `(π, x)` for `p-IDDMP` and `BO-IDDMP`:
CTMDP LP feasibility of `π`, knapsack feasibility of `x.copyCount`, symmetry breaking of `x`, and
the big-M-free linking constraints bounding active copy utilization by `x_{i, j}`. -/
def IsIDDMPFeasible {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (π : StateActionFreq P) (x : BinaryDesign P.copies) : Prop :=
  IsDMPFeasible P π ∧
  kc.Satisfies x.copyCount ∧
  x.IsSymmetryBroken ∧
  ∀ (i : Fin N) (j : Fin (P.copies i)),
    (∑ s : DMPState P.copies,
      ∑ a ∈ Finset.univ.filter (fun a : FeasibleAction s ↦
        (postDecision s a i).damaged ≤ P.copies i - (j.val + 1)),
      π s a) ≤ if x i j then 1 else 0

/-- Definitional equality for `IsIDDMPFeasible`. -/
lemma isIDDMPFeasible_def {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (π : StateActionFreq P) (x : BinaryDesign P.copies) :
    IsIDDMPFeasible P kc π x =
      (IsDMPFeasible P π ∧
        kc.Satisfies x.copyCount ∧
        x.IsSymmetryBroken ∧
        ∀ (i : Fin N) (j : Fin (P.copies i)),
          (∑ s : DMPState P.copies,
            ∑ a ∈ Finset.univ.filter (fun a : FeasibleAction s ↦
              (postDecision s a i).damaged ≤ P.copies i - (j.val + 1)),
            π s a) ≤ if x i j then 1 else 0) := by
  rfl

@[simp] lemma isIDDMPFeasible_iff {N K : ℕ} {P : DMPParams N} {kc : KnapsackConstraint K N}
    {π : StateActionFreq P} {x : BinaryDesign P.copies} :
    IsIDDMPFeasible P kc π x ↔
      IsDMPFeasible P π ∧
      kc.Satisfies x.copyCount ∧
      x.IsSymmetryBroken ∧
      ∀ (i : Fin N) (j : Fin (P.copies i)),
        (∑ s : DMPState P.copies,
          ∑ a ∈ Finset.univ.filter (fun a : FeasibleAction s ↦
            (postDecision s a i).damaged ≤ P.copies i - (j.val + 1)),
          π s a) ≤ if x i j then 1 else 0 := by
  rw [isIDDMPFeasible_def]

/-- Linking property when `x_{i, j} = 0`: every state-action pair `(s, a)` leaving at most
`M_i - (j + 1)` damaged copies of type `i` after the impulsive action has zero frequency. -/
theorem IsIDDMPFeasible.freq_eq_zero_of_eq_false {N K : ℕ} {P : DMPParams N}
    {kc : KnapsackConstraint K N} {π : StateActionFreq P} {x : BinaryDesign P.copies}
    (hFeas : IsIDDMPFeasible P kc π x) {i : Fin N} {j : Fin (P.copies i)}
    (hx : x i j = false) (s : DMPState P.copies) (a : FeasibleAction s)
    (hDam : (postDecision s a i).damaged ≤ P.copies i - (j.val + 1)) :
    π s a = 0 := by
  obtain ⟨hπ, -, -, hLink⟩ := isIDDMPFeasible_iff.mp hFeas
  have hbound := hLink i j
  rw [hx] at hbound
  simp only [Bool.false_eq_true, ↓reduceIte] at hbound
  have hnonneg : 0 ≤ π s a := hπ.nonneg s a
  have hmem : a ∈ Finset.univ.filter (fun a' : FeasibleAction s ↦
      (postDecision s a' i).damaged ≤ P.copies i - (j.val + 1)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, hDam⟩
  have hle1 : π s a ≤
      ∑ a' ∈ Finset.univ.filter (fun a' : FeasibleAction s ↦
        (postDecision s a' i).damaged ≤ P.copies i - (j.val + 1)), π s a' :=
    Finset.single_le_sum (fun a' _ ↦ hπ.nonneg s a') hmem
  have hle2 :
      (∑ a' ∈ Finset.univ.filter (fun a' : FeasibleAction s ↦
        (postDecision s a' i).damaged ≤ P.copies i - (j.val + 1)), π s a') ≤
      ∑ s' : DMPState P.copies,
        ∑ a' ∈ Finset.univ.filter (fun a' : FeasibleAction s' ↦
          (postDecision s' a' i).damaged ≤ P.copies i - (j.val + 1)), π s' a' :=
    Finset.single_le_sum
      (f := fun s' : DMPState P.copies ↦
        ∑ a' ∈ Finset.univ.filter (fun a' : FeasibleAction s' ↦
          (postDecision s' a' i).damaged ≤ P.copies i - (j.val + 1)), π s' a')
      (fun s' _ ↦ Finset.sum_nonneg fun a' _ ↦ hπ.nonneg s' a')
      (Finset.mem_univ s)
  linarith

/-- Linking property when `x_{i, j} = 1`: the `(i, j)` linking constraint is redundant and holds
automatically for every `IsDMPFeasible P π`. -/
theorem iddmp_link_of_eq_true {N : ℕ} {P : DMPParams N} {π : StateActionFreq P}
    (hπ : IsDMPFeasible P π) {x : BinaryDesign P.copies} {i : Fin N} {j : Fin (P.copies i)}
    (hx : x i j = true) :
    (∑ s : DMPState P.copies,
      ∑ a ∈ Finset.univ.filter (fun a : FeasibleAction s ↦
        (postDecision s a i).damaged ≤ P.copies i - (j.val + 1)),
      π s a) ≤ if x i j then 1 else 0 := by
  rw [hx]
  simp only [↓reduceIte]
  calc
    (∑ s : DMPState P.copies,
      ∑ a ∈ Finset.univ.filter (fun a : FeasibleAction s ↦
        (postDecision s a i).damaged ≤ P.copies i - (j.val + 1)), π s a) ≤
      ∑ s : DMPState P.copies, ∑ a : FeasibleAction s, π s a := by
        refine Finset.sum_le_sum fun s _ ↦
          Finset.sum_le_univ_sum_of_nonneg fun a ↦ hπ.nonneg s a
    _ = 1 := hπ.sum_eq_one

/-- Non-vacuity of `IsIDDMPFeasible`: for every `P : DMPParams N` and `kc : KnapsackConstraint K N`,
the empty binary design paired with the absorbing idle distribution at `allDamagedState P.copies`
is feasible for `p-IDDMP`. -/
theorem exists_isIDDMPFeasible {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N) :
    ∃ (π : StateActionFreq P) (x : BinaryDesign P.copies), IsIDDMPFeasible P kc π x := by
  let s₀ := allDamagedState P.copies
  let π₀ : StateActionFreq P :=
    policyStateActionFreq (zeroPolicy P.copies) (fun s ↦ if s = s₀ then 1 else 0)
  let x₀ : BinaryDesign P.copies := fun _ _ ↦ false
  have hπ₀ : IsDMPFeasible P π₀ := by
    rw [isDMPFeasible_iff]
    refine ⟨fun s a ↦ ?_, ?_, fun s' ↦ ?_⟩
    · dsimp only [π₀]
      rw [policyStateActionFreq_apply]
      split_ifs <;> linarith
    · have hsum : (∑ s : DMPState P.copies, ∑ a : FeasibleAction s, π₀ s a) =
          ∑ s : DMPState P.copies, (if s = s₀ then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [π₀]
        simp [policyStateActionFreq_apply]
      rw [hsum]
      simp
    · refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      dsimp only [π₀]
      rw [policyStateActionFreq_apply]
      split_ifs with ha hs
      · subst hs
        rw [ha, zeroPolicy_apply]
        have hz : dmpRate P s₀ (FeasibleAction.zero s₀) s' = 0 := by
          rw [dmpRate_def, postDecision_zero]
          split_ifs
          · simp [dmpTotalExitRate_def, s₀]
          · simp [dmpOffDiagRate_def, s₀]
        rw [hz, zero_mul]
      · exact mul_zero _
      · exact mul_zero _
  refine ⟨π₀, x₀, isIDDMPFeasible_iff.mpr ⟨hπ₀, ?_, ?_, fun i j ↦ ?_⟩⟩
  · have hcc : x₀.copyCount = fun _ ↦ 0 := by
      funext i
      simp [BinaryDesign.copyCount_def, x₀]
    rw [hcc]
    exact kc.satisfies_zero
  · rw [BinaryDesign.isSymmetryBroken_iff]
    intro _ _ _ h
    exact absurd h Bool.false_ne_true
  · simp only [x₀, Bool.false_eq_true, ↓reduceIte]
    refine le_of_eq (Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun a ha ↦ ?_)
    dsimp only [π₀]
    rw [policyStateActionFreq_apply]
    split_ifs with ha0 hs
    · exfalso
      subst hs
      rw [ha0, zeroPolicy_apply, Finset.mem_filter] at ha
      have hdam := ha.2
      simp only [postDecision_zero, allDamagedState_apply, CompState.allDamaged_damaged, s₀] at hdam
      have hj := j.isLt
      omega
    · rfl
    · rfl

/-! ### 5. Dynamic Programming Prefix Construction of Knapsack-Valid States and Actions -/

/-- Minimal integer design `x(s)_i = M_i - s_{i2}` required to support state `s` without violating
copy capacities. -/
def minRequiredDesign {N : ℕ} (M : Fin N → ℕ) (s : DMPState M) : Fin N → ℕ :=
  fun i ↦ M i - (s i).damaged

/-- Definitional equality for `minRequiredDesign`. -/
lemma minRequiredDesign_def {N : ℕ} (M : Fin N → ℕ) (s : DMPState M) :
    minRequiredDesign M s = fun i ↦ M i - (s i).damaged := by
  rfl

@[simp] lemma minRequiredDesign_apply {N : ℕ} (M : Fin N → ℕ) (s : DMPState M) (i : Fin N) :
    minRequiredDesign M s i = M i - (s i).damaged := by
  rw [minRequiredDesign_def]

/-- Copy-count vector restricted to the first `n ≤ N` component types. -/
abbrev prefixCopies {N : ℕ} (M : Fin N → ℕ) {n : ℕ} (hn : n ≤ N) : Fin n → ℕ :=
  fun i ↦ M (Fin.castLE hn i)

/-- Partial DMP state space `\mathcal{S}_{1:n} = \prod_{i=1}^n \mathcal{S}_i` over the first
`n ≤ N` component types. -/
abbrev DMPStatePrefix {N : ℕ} (M : Fin N → ℕ) (n : ℕ) (hn : n ≤ N) :=
  DMPState (prefixCopies M hn)

/-- Restrict a full state `s` to its length-`n` prefix `s_{1:n}`. -/
abbrev statePrefix {N : ℕ} {M : Fin N → ℕ} {n : ℕ} (hn : n ≤ N) (s : DMPState M) :
    DMPStatePrefix M n hn :=
  fun i ↦ s (Fin.castLE hn i)

/-- Drop the last coordinate of a length-`(n + 1)` partial state. -/
abbrev truncateStatePrefix {N : ℕ} {M : Fin N → ℕ} {n : ℕ} (hn : n + 1 ≤ N)
    (s : DMPStatePrefix M (n + 1) hn) : DMPStatePrefix M n (Nat.le_of_succ_le hn) :=
  fun i ↦ s (Fin.castSucc i)

/-- Minimal integer design `[x(s_{1:n})]_i` of a partial state `s_{1:n}`, returning
`M_i - (s_{1:n})_i.\mathrm{damaged}` for `i < n` and `0` for `i ≥ n`. -/
def minRequiredDesignPrefix {N : ℕ} (M : Fin N → ℕ) {n : ℕ} (hn : n ≤ N)
    (s : DMPStatePrefix M n hn) : Fin N → ℕ :=
  fun i ↦ if hi : i.val < n then M i - (s ⟨i.val, hi⟩).damaged else 0

/-- Definitional equality for `minRequiredDesignPrefix`. -/
lemma minRequiredDesignPrefix_def {N : ℕ} (M : Fin N → ℕ) {n : ℕ} (hn : n ≤ N)
    (s : DMPStatePrefix M n hn) :
    minRequiredDesignPrefix M hn s =
      fun i ↦ if hi : i.val < n then M i - (s ⟨i.val, hi⟩).damaged else 0 := by
  rfl

lemma minRequiredDesignPrefix_statePrefix_full {N : ℕ} (M : Fin N → ℕ) (s : DMPState M) :
    minRequiredDesignPrefix M le_rfl (statePrefix le_rfl s) = minRequiredDesign M s := by
  funext i
  rw [minRequiredDesignPrefix_def, minRequiredDesign_apply]
  simp only [i.isLt, ↓reduceDIte, statePrefix]
  rfl

private lemma minRequiredDesignPrefix_truncate_le {N : ℕ} (M : Fin N → ℕ) {n : ℕ}
    (hn : n + 1 ≤ N) (s : DMPStatePrefix M (n + 1) hn) (i : Fin N) :
    minRequiredDesignPrefix M (Nat.le_of_succ_le hn) (truncateStatePrefix hn s) i ≤
      minRequiredDesignPrefix M hn s i := by
  rw [minRequiredDesignPrefix_def, minRequiredDesignPrefix_def]
  by_cases hi : i.val < n
  · have hi' : i.val < n + 1 := Nat.lt_succ_of_lt hi
    simp only [hi, hi', ↓reduceDIte, truncateStatePrefix]
    rfl
  · simp only [hi, ↓reduceDIte]
    exact Nat.zero_le _

/-- Inductive dynamic programming prefix state subsets `\mathcal{S}^{\max}_{1:n}` over `n ≤ N`,
filtering extensions of `\mathcal{S}^{\max}_{1:(n-1)}` by knapsack feasibility of `x(s_{1:n})`. -/
def dpValidStatePrefix {N K : ℕ} (kc : KnapsackConstraint K N) (M : Fin N → ℕ) :
    (n : ℕ) → (hn : n ≤ N) → Set (DMPStatePrefix M n hn)
  | 0, hn => {s | kc.Satisfies (minRequiredDesignPrefix M hn s)}
  | n + 1, hn =>
      {s | truncateStatePrefix hn s ∈
          dpValidStatePrefix kc M n (Nat.le_of_succ_le hn) ∧
        kc.Satisfies (minRequiredDesignPrefix M hn s)}

@[simp] lemma dpValidStatePrefix_zero {N K : ℕ} (kc : KnapsackConstraint K N) (M : Fin N → ℕ)
    (hn : 0 ≤ N) :
    dpValidStatePrefix kc M 0 hn = {s | kc.Satisfies (minRequiredDesignPrefix M hn s)} := by
  rfl

@[simp] lemma dpValidStatePrefix_succ {N K : ℕ} (kc : KnapsackConstraint K N) (M : Fin N → ℕ)
    (n : ℕ) (hn : n + 1 ≤ N) :
    dpValidStatePrefix kc M (n + 1) hn =
      {s | truncateStatePrefix hn s ∈
          dpValidStatePrefix kc M n (Nat.le_of_succ_le hn) ∧
        kc.Satisfies (minRequiredDesignPrefix M hn s)} := by
  rfl

/-- At every prefix length `n ≤ N`, membership in `dpValidStatePrefix kc M n hn` is equivalent to
`kc.Satisfies (minRequiredDesignPrefix M hn s)`. -/
theorem mem_dpValidStatePrefix_iff {N K : ℕ} (kc : KnapsackConstraint K N) (M : Fin N → ℕ)
    (n : ℕ) (hn : n ≤ N) (s : DMPStatePrefix M n hn) :
    s ∈ dpValidStatePrefix kc M n hn ↔ kc.Satisfies (minRequiredDesignPrefix M hn s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dpValidStatePrefix_succ, Set.mem_ofPred, ih]
    exact ⟨And.right, fun h ↦ ⟨h.anti (minRequiredDesignPrefix_truncate_le M hn s), h⟩⟩

/-- Reduced `IDDMP` state space `\mathcal{S}^{\max}_{\mathrm{knap}} = \mathcal{S}^{\max}_{1:N}`. -/
def sMaxKnap {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N) :
    Set (DMPState P.copies) :=
  {s | statePrefix le_rfl s ∈ dpValidStatePrefix kc P.copies N le_rfl}

/-- Definitional equality for `sMaxKnap`. -/
lemma sMaxKnap_def {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N) :
    sMaxKnap P kc = {s | statePrefix le_rfl s ∈ dpValidStatePrefix kc P.copies N le_rfl} := by
  rfl

/-- `\mathcal{S}^{\max}_{\mathrm{knap}}` coincides exactly with the set of states whose minimal
required design `x(s)` satisfies `A x(s) ≤ b`. -/
theorem sMaxKnap_eq {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N) :
    sMaxKnap P kc = {s : DMPState P.copies | kc.Satisfies (minRequiredDesign P.copies s)} := by
  ext s
  rw [sMaxKnap_def, Set.mem_ofPred, mem_dpValidStatePrefix_iff,
    minRequiredDesignPrefix_statePrefix_full, Set.mem_ofPred]

/-- Drop the last coordinate of a length-`(n + 1)` partial action on `statePrefix hn s`. -/
def truncateActionPrefix {N : ℕ} {M : Fin N → ℕ} {n : ℕ} (hn : n + 1 ≤ N) (s : DMPState M)
    (a : FeasibleAction (statePrefix hn s)) :
    FeasibleAction (statePrefix (Nat.le_of_succ_le hn) s) where
  start i := a.start (Fin.castSucc i)
  start_le i := a.start_le (Fin.castSucc i)

private lemma minRequiredDesignPrefix_postDecision_truncate_le {N : ℕ} {M : Fin N → ℕ} {n : ℕ}
    (hn : n + 1 ≤ N) (s : DMPState M) (a : FeasibleAction (statePrefix hn s)) (i : Fin N) :
    minRequiredDesignPrefix M (Nat.le_of_succ_le hn)
        (postDecision (statePrefix (Nat.le_of_succ_le hn) s)
          (truncateActionPrefix hn s a)) i ≤
      minRequiredDesignPrefix M hn (postDecision (statePrefix hn s) a) i := by
  rw [minRequiredDesignPrefix_def, minRequiredDesignPrefix_def]
  by_cases hi : i.val < n
  · have hi' : i.val < n + 1 := Nat.lt_succ_of_lt hi
    simp only [hi, hi', ↓reduceDIte, postDecision_damaged]
    rfl
  · simp only [hi, ↓reduceDIte]
    exact Nat.zero_le _

/-- Inductive dynamic programming prefix action subsets `\mathcal{A}_{1:n}(s)` over `n ≤ N`,
filtering extensions of `\mathcal{A}_{1:(n-1)}(s)` by knapsack feasibility of
`x(s_{1:n} \oplus a_{1:n})`. -/
def dpValidActionPrefix {N K : ℕ} (kc : KnapsackConstraint K N) {M : Fin N → ℕ}
    (s : DMPState M) :
    (n : ℕ) → (hn : n ≤ N) → Set (FeasibleAction (statePrefix hn s))
  | 0, hn =>
      {a | kc.Satisfies (minRequiredDesignPrefix M hn (postDecision (statePrefix hn s) a))}
  | n + 1, hn =>
      {a | truncateActionPrefix hn s a ∈
          dpValidActionPrefix kc s n (Nat.le_of_succ_le hn) ∧
        kc.Satisfies (minRequiredDesignPrefix M hn (postDecision (statePrefix hn s) a))}

@[simp] lemma dpValidActionPrefix_zero {N K : ℕ} (kc : KnapsackConstraint K N) {M : Fin N → ℕ}
    (s : DMPState M) (hn : 0 ≤ N) :
    dpValidActionPrefix kc s 0 hn =
      {a | kc.Satisfies (minRequiredDesignPrefix M hn (postDecision (statePrefix hn s) a))} := by
  rfl

@[simp] lemma dpValidActionPrefix_succ {N K : ℕ} (kc : KnapsackConstraint K N) {M : Fin N → ℕ}
    (s : DMPState M) (n : ℕ) (hn : n + 1 ≤ N) :
    dpValidActionPrefix kc s (n + 1) hn =
      {a | truncateActionPrefix hn s a ∈
          dpValidActionPrefix kc s n (Nat.le_of_succ_le hn) ∧
        kc.Satisfies (minRequiredDesignPrefix M hn (postDecision (statePrefix hn s) a))} := by
  rfl

/-- At every prefix length `n ≤ N`, membership in `dpValidActionPrefix kc s n hn` is equivalent to
knapsack feasibility of `minRequiredDesignPrefix M hn (postDecision (statePrefix hn s) a)`. -/
theorem mem_dpValidActionPrefix_iff {N K : ℕ} (kc : KnapsackConstraint K N) {M : Fin N → ℕ}
    (s : DMPState M) (n : ℕ) (hn : n ≤ N) (a : FeasibleAction (statePrefix hn s)) :
    a ∈ dpValidActionPrefix kc s n hn ↔
      kc.Satisfies (minRequiredDesignPrefix M hn (postDecision (statePrefix hn s) a)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dpValidActionPrefix_succ, Set.mem_ofPred, ih]
    exact ⟨And.right,
      fun h ↦ ⟨h.anti (minRequiredDesignPrefix_postDecision_truncate_le hn s a), h⟩⟩

/-- Restrict a full feasible action `a : FeasibleAction s` to a prefix action in
`FeasibleAction (statePrefix hn s)`. -/
abbrev actionPrefix {N : ℕ} {M : Fin N → ℕ} {n : ℕ} (hn : n ≤ N) {s : DMPState M}
    (a : FeasibleAction s) : FeasibleAction (statePrefix hn s) where
  start i := a.start (Fin.castLE hn i)
  start_le i := a.start_le (Fin.castLE hn i)

/-- Reduced `IDDMP` action space `\mathcal{A}_{\mathrm{knap}}(s) = \mathcal{A}_{1:N}(s)`. -/
def aKnap {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N) (s : DMPState P.copies) :
    Set (FeasibleAction s) :=
  {a | actionPrefix le_rfl a ∈ dpValidActionPrefix kc s N le_rfl}

/-- Definitional equality for `aKnap`. -/
lemma aKnap_def {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (s : DMPState P.copies) :
    aKnap P kc s = {a | actionPrefix le_rfl a ∈ dpValidActionPrefix kc s N le_rfl} := by
  rfl

/-- `\mathcal{A}_{\mathrm{knap}}(s)` coincides exactly with the set of feasible actions `a` whose
impulsive post-decision state `s \oplus a` satisfies `A x(s \oplus a) ≤ b`. -/
theorem aKnap_eq {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (s : DMPState P.copies) :
    aKnap P kc s =
      {a : FeasibleAction s | kc.Satisfies (minRequiredDesign P.copies (postDecision s a))} := by
  ext a
  rw [aKnap_def, Set.mem_ofPred, mem_dpValidActionPrefix_iff, Set.mem_ofPred]
  have hdes : minRequiredDesignPrefix P.copies le_rfl
      (postDecision (statePrefix le_rfl s) (actionPrefix le_rfl a)) =
      minRequiredDesign P.copies (postDecision s a) := by
    funext i
    rw [minRequiredDesignPrefix_def, minRequiredDesign_apply]
    simp only [i.isLt, ↓reduceDIte, postDecision_damaged, statePrefix, actionPrefix]
    rfl
  rw [hdes]

/-- Every state containing at least one knapsack-valid action in `aKnap P kc s` itself belongs to
`sMaxKnap P kc`. -/
lemma mem_sMaxKnap_of_mem_aKnap {N K : ℕ} {P : DMPParams N} {kc : KnapsackConstraint K N}
    {s : DMPState P.copies} {a : FeasibleAction s} (ha : a ∈ aKnap P kc s) :
    s ∈ sMaxKnap P kc := by
  rw [aKnap_eq, Set.mem_ofPred] at ha
  rw [sMaxKnap_eq, Set.mem_ofPred]
  refine ha.anti fun i ↦ ?_
  simp only [minRequiredDesign_apply, postDecision_damaged]
  omega

/-- For every feasible `p-IDDMP` solution `(π, x)`, `π s a = 0` whenever `a ∉ aKnap P kc s`. -/
theorem iddmp_freq_eq_zero_of_not_mem_aKnap {N K : ℕ} {P : DMPParams N}
    {kc : KnapsackConstraint K N} {π : StateActionFreq P} {x : BinaryDesign P.copies}
    (hFeas : IsIDDMPFeasible P kc π x) {s : DMPState P.copies} {a : FeasibleAction s}
    (ha : a ∉ aKnap P kc s) :
    π s a = 0 := by
  by_contra hne
  obtain ⟨-, hKnap, hSym, -⟩ := isIDDMPFeasible_iff.mp hFeas
  apply ha
  rw [aKnap_eq, Set.mem_ofPred]
  refine hKnap.anti fun i ↦ ?_
  by_contra hgt
  have hlt_count : x.copyCount i < minRequiredDesign P.copies (postDecision s a) i :=
    Nat.lt_of_not_ge hgt
  rw [minRequiredDesign_apply] at hlt_count
  have hj_lt : x.copyCount i < P.copies i :=
    lt_of_lt_of_le hlt_count (Nat.sub_le _ _)
  let j : Fin (P.copies i) := ⟨x.copyCount i, hj_lt⟩
  have hxj : x i j = false := hSym.eq_false_iff i j |>.mpr le_rfl
  have hdam : (postDecision s a i).damaged ≤ P.copies i - (j.val + 1) := by
    have hdle : (postDecision s a i).damaged ≤ P.copies i := CompState.damaged_le _
    dsimp only [j]
    omega
  exact hne (hFeas.freq_eq_zero_of_eq_false hxj s a hdam)

/-- For every feasible `p-IDDMP` solution `(π, x)`, `π s a = 0` for all `a : FeasibleAction s`
whenever `s ∉ sMaxKnap P kc`. -/
theorem iddmp_freq_eq_zero_of_not_mem_sMaxKnap {N K : ℕ} {P : DMPParams N}
    {kc : KnapsackConstraint K N} {π : StateActionFreq P} {x : BinaryDesign P.copies}
    (hFeas : IsIDDMPFeasible P kc π x) {s : DMPState P.copies} (hs : s ∉ sMaxKnap P kc)
    (a : FeasibleAction s) :
    π s a = 0 :=
  iddmp_freq_eq_zero_of_not_mem_aKnap hFeas fun ha ↦ hs (mem_sMaxKnap_of_mem_aKnap ha)

/-- Transition rate from any knapsack-valid action `a ∈ aKnap P kc s` to a target state outside
`sMaxKnap P kc` is zero, because single failures and repair completions never decrease damaged
counts below those of `s \oplus a`. -/
theorem dmpRate_eq_zero_of_mem_aKnap_of_not_mem_sMaxKnap {N K : ℕ} {P : DMPParams N}
    {kc : KnapsackConstraint K N} {s s' : DMPState P.copies} {a : FeasibleAction s}
    (ha : a ∈ aKnap P kc s) (hs' : s' ∉ sMaxKnap P kc) :
    dmpRate P s a s' = 0 := by
  have hne : s' ≠ s := fun heq ↦ hs' (heq ▸ mem_sMaxKnap_of_mem_aKnap ha)
  have hnonneg : 0 ≤ dmpRate P s a s' := dmpRate_nonneg_of_ne P a hne
  by_contra hnz
  have hpos : 0 < dmpRate P s a s' := lt_of_le_of_ne hnonneg (Ne.symm hnz)
  rw [aKnap_eq, Set.mem_ofPred] at ha
  apply hs'
  rw [sMaxKnap_eq, Set.mem_ofPred]
  rcases eq_failStep_or_repairStep_of_dmpRate_pos P a hne hpos with ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩
  · refine ha.anti fun j ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp only [minRequiredDesign_apply, failStep_same, CompState.fail_damaged]
      omega
    · simp [minRequiredDesign_apply, failStep_ne _ _ hji]
  · refine ha.anti fun j ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp [minRequiredDesign_apply]
    · simp [minRequiredDesign_apply, repairStep_ne _ _ hji]

/-- If `π` vanishes outside `aKnap P kc` and satisfies the CTMDP balance equation at every
`s' ∈ sMaxKnap P kc`, then `π` satisfies the CTMDP balance equation at all states `s'`. -/
theorem iddmp_balance_of_sMaxKnap {N K : ℕ} {P : DMPParams N} {kc : KnapsackConstraint K N}
    {π : StateActionFreq P} (hZero : ∀ s a, a ∉ aKnap P kc s → π s a = 0)
    (hBal : ∀ s' ∈ sMaxKnap P kc,
      ∑ s : DMPState P.copies, ∑ a : FeasibleAction s, dmpRate P s a s' * π s a = 0)
    (s' : DMPState P.copies) :
    ∑ s : DMPState P.copies, ∑ a : FeasibleAction s, dmpRate P s a s' * π s a = 0 := by
  by_cases hs' : s' ∈ sMaxKnap P kc
  · exact hBal s' hs'
  · refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : a ∈ aKnap P kc s
    · rw [dmpRate_eq_zero_of_mem_aKnap_of_not_mem_sMaxKnap ha hs', zero_mul]
    · rw [hZero s a ha, mul_zero]

end Papers.arxiv_2504_12944
