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

public import Papers.arxiv_2504_12944.WeaklyCommunicating
public import Papers.arxiv_2504_12944.LPAndIDDMP
public import Papers.arxiv_2504_12944.FullyActiveBridge
public import Papers.arxiv_2504_12944.ProbChain

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Compiled-Source Discrepancies and Counterexamples

This module formalizes explicit counterexamples and disproofs for the five compiled-source
discrepancies in `arXiv:2504.12944v2` (`main_short.tex`),
using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2504_12944.erratum_card_compState_ne`,
  `Papers.arxiv_2504_12944.erratum_card_compState_witness`: disproof of the `M(M + 1)/2`
  component state-space cardinality formula.
* `Papers.arxiv_2504_12944.paperRawDiagRate`, `Papers.arxiv_2504_12944.paperRawMatrix`,
  `Papers.arxiv_2504_12944.erratum_paperRawMatrix_rowSum_lt_zero`,
  `Papers.arxiv_2504_12944.erratum_paperRawMatrix_not_isMarkovGenerator`,
  `Papers.arxiv_2504_12944.erratum_paperRawMatrix_witness`: disproof of the zero-action
  diagonal transition-rate formula.
* `Papers.arxiv_2504_12944.erratum_eq3_action_domain_mismatch`,
  `Papers.arxiv_2504_12944.eq3RawBalanceLHS`,
  `Papers.arxiv_2504_12944.erratum_eq3_wrong_action_index`: disproof of the `A(s')`-indexed
  balance equation.
* `Papers.arxiv_2504_12944.appA1FiveStateSet`,
  `Papers.arxiv_2504_12944.erratum_appA1_fiveStateSet_not_communicatingClass`: disproof that
  the five-state set including `((0, 1), (2, 0))` is a recurrent communicating class.
* `Papers.arxiv_2504_12944.alg1WrongEpsSeq`, `Papers.arxiv_2504_12944.alg1RawGuard`,
  `Papers.arxiv_2504_12944.erratum_alg1_while_guard`: zero-iteration premature exit and
  infinite-loop counterexamples for the raw `SP1` loop guard.

## Source correspondence

Corresponds to `arXiv:2504.12944v2` (`main_short.tex`):
Section 2.1 (lines 230–231, 254, Eq. (3) line 287), Appendix A.1 (line 966), and
Appendix B.2 Algorithm 1 `SP1` (line 1132).
-/

public section

namespace Papers.arxiv_2504_12944

open ProbabilityTheory
open scoped BigOperators

/-! ### 1. Component State-Space Cardinality -/

/-- The single-component state-space cardinality never equals `M * (M + 1) / 2`. -/
theorem erratum_card_compState_ne (M : ℕ) :
    Fintype.card (CompState M) ≠ M * (M + 1) / 2 := by
  rw [card_compState]
  obtain ⟨k, hk⟩ := (Nat.even_mul_succ_self M).two_dvd
  have hk2 : (M + 1) * (M + 2) = 2 * (k + M + 1) := by
    have hmul : (M + 1) * (M + 2) = M * (M + 1) + 2 * (M + 1) := by ring
    omega
  rw [hk, hk2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
  omega

/-- Concrete non-vacuity witness for `M = 1`: `CompState 1` has `3` states while
`1 * (1 + 1) / 2 = 1`. -/
theorem erratum_card_compState_witness :
    Fintype.card (CompState 1) = 3 ∧ 1 * (1 + 1) / 2 = 1 := by
  rw [card_compState]
  decide

/-! ### 2. Zero-Action Diagonal Rate -/

/-- Unrepaired zero-action diagonal rate `-∑_i (s_{i1}(τ_i + α_i) + s_{i0} α_i)`. -/
def paperRawDiagRate {N : ℕ} (P : DMPParams N) (s : DMPState P.copies) : ℝ :=
  -∑ i : Fin N,
    (((s i).repairing : ℝ) * (P.repairRate i + P.failRate i) +
      ((s i).healthy : ℝ) * P.failRate i)

/-- Definitional equality for `paperRawDiagRate`. -/
lemma paperRawDiagRate_def {N : ℕ} (P : DMPParams N) (s : DMPState P.copies) :
    paperRawDiagRate P s =
      -∑ i : Fin N,
        (((s i).repairing : ℝ) * (P.repairRate i + P.failRate i) +
          ((s i).healthy : ℝ) * P.failRate i) := by
  rfl

/-- Unrepaired zero-action rate matrix constructed using `paperRawDiagRate` on the diagonal and
`dmpOffDiagRate` off the diagonal. -/
def paperRawMatrix {N : ℕ} (P : DMPParams N) :
    Matrix (DMPState P.copies) (DMPState P.copies) ℝ :=
  Matrix.of fun s s' ↦ if s' = s then paperRawDiagRate P s else dmpOffDiagRate P s s'

/-- Definitional equality for `paperRawMatrix`. -/
lemma paperRawMatrix_def {N : ℕ} (P : DMPParams N) :
    paperRawMatrix P =
      Matrix.of fun s s' ↦ if s' = s then paperRawDiagRate P s else dmpOffDiagRate P s s' := by
  rfl

/-- Pointwise evaluation of `paperRawMatrix`. -/
@[simp] lemma paperRawMatrix_apply {N : ℕ} (P : DMPParams N) (s s' : DMPState P.copies) :
    paperRawMatrix P s s' =
      if s' = s then paperRawDiagRate P s else dmpOffDiagRate P s s' := by
  rw [paperRawMatrix_def, Matrix.of_apply]

/-- Exact row sum of `paperRawMatrix P` at any state `s`. -/
lemma paperRawMatrix_rowSum {N : ℕ} (P : DMPParams N) (s : DMPState P.copies) :
    (∑ s' : DMPState P.copies, paperRawMatrix P s s') =
      -∑ i : Fin N, ((s i).repairing : ℝ) * P.failRate i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), paperRawMatrix_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have herase :
      (∑ s' ∈ Finset.univ.erase s, paperRawMatrix P s s') = dmpTotalExitRate P s := by
    rw [← sum_dmpOffDiagRate P s, ← Finset.add_sum_erase _ _ (Finset.mem_univ s),
      dmpOffDiagRate_self, zero_add]
    refine Finset.sum_congr rfl fun s' hs' ↦ ?_
    rw [paperRawMatrix_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hs'))]
  rw [herase, paperRawDiagRate_def, dmpTotalExitRate_def, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  have hterm :
      (∑ i : Fin N,
        (-(((s i).repairing : ℝ) * (P.repairRate i + P.failRate i) +
            ((s i).healthy : ℝ) * P.failRate i) +
          (((s i).healthy : ℝ) * P.failRate i +
            ((s i).repairing : ℝ) * P.repairRate i))) =
        ∑ i : Fin N, -(((s i).repairing : ℝ) * P.failRate i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hterm, Finset.sum_neg_distrib]

/-- Whenever at least one component has `s_{i1} > 0`, the row sum of `paperRawMatrix P` at `s`
equals `-∑_i s_{i1} α_i` and is strictly negative. -/
theorem erratum_paperRawMatrix_rowSum_lt_zero {N : ℕ} (P : DMPParams N)
    (s : DMPState P.copies) (hs : ∃ i, 0 < (s i).repairing) :
    (∑ s' : DMPState P.copies, paperRawMatrix P s s') =
        -∑ i : Fin N, ((s i).repairing : ℝ) * P.failRate i ∧
      (∑ s' : DMPState P.copies, paperRawMatrix P s s') < 0 := by
  have hrow := paperRawMatrix_rowSum P s
  refine ⟨hrow, ?_⟩
  rw [hrow]
  obtain ⟨i₀, hi₀⟩ := hs
  have hsingle : ((s i₀).repairing : ℝ) * P.failRate i₀ ≤
      ∑ i : Fin N, ((s i).repairing : ℝ) * P.failRate i :=
    Finset.single_le_sum
      (f := fun i : Fin N ↦ ((s i).repairing : ℝ) * P.failRate i)
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (le_of_lt (P.failRate_pos i)))
      (Finset.mem_univ i₀)
  have hpos : 0 < ((s i₀).repairing : ℝ) * P.failRate i₀ :=
    mul_pos (Nat.cast_pos.mpr hi₀) (P.failRate_pos i₀)
  linarith

/-- Whenever some state has a component currently under repair, `paperRawMatrix P` fails to be a
Markov generator. -/
theorem erratum_paperRawMatrix_not_isMarkovGenerator {N : ℕ} (P : DMPParams N)
    (hs : ∃ (i : Fin N) (s : DMPState P.copies), 0 < (s i).repairing) :
    ¬ (paperRawMatrix P).IsMarkovGenerator := by
  intro hM
  obtain ⟨i, s, hi⟩ := hs
  have hzero := hM.row_sum s
  have hlt := (erratum_paperRawMatrix_rowSum_lt_zero P s ⟨i, hi⟩).2
  linarith

/-- Single-type unit DMP configuration (`N = 1`, `copies = ![1]`, `failRate = ![1]`,
`repairRate = ![1]`). -/
def unitDMPParams : DMPParams 1 where
  copies := ![1]
  failRate := ![1]
  repairRate := ![1]
  usageCost := ![1]
  repairCost := ![1]
  failRate_pos i := by fin_cases i; norm_num
  repairRate_pos i := by fin_cases i; norm_num

@[simp] lemma unitDMPParams_copies : unitDMPParams.copies = ![1] := by
  dsimp only [unitDMPParams]

@[simp] lemma unitDMPParams_failRate : unitDMPParams.failRate = ![1] := by
  dsimp only [unitDMPParams]

@[simp] lemma unitDMPParams_repairRate : unitDMPParams.repairRate = ![1] := by
  dsimp only [unitDMPParams]

/-- Non-vacuity witness on a genuine `1`-type DMP where `paperRawMatrix` is not a Markov
generator. -/
theorem erratum_paperRawMatrix_witness :
    ∃ P : DMPParams 1,
      P.copies = ![1] ∧
      (∀ i, 0 < P.failRate i) ∧
      (∀ i, 0 < P.repairRate i) ∧
      ¬ (paperRawMatrix P).IsMarkovGenerator := by
  refine ⟨unitDMPParams, unitDMPParams_copies, unitDMPParams.failRate_pos,
    unitDMPParams.repairRate_pos, ?_⟩
  refine erratum_paperRawMatrix_not_isMarkovGenerator unitDMPParams
    ⟨0, allRepairingState unitDMPParams.copies, ?_⟩
  simp

/-! ### 3. Wrong Inner Action Index `a ∈ A(s')` -/

/-- Whenever at least one component type has positive installed copy count, `FeasibleAction s`
and `FeasibleAction s'` differ: there exist states and an action feasible at one whose `start`
strictly exceeds the damaged count of the other (and symmetrically). -/
theorem erratum_eq3_action_domain_mismatch {N : ℕ} (P : DMPParams N)
    (hM : ∃ i, 0 < P.copies i) :
    ∃ i : Fin N,
      (∃ (s s' : DMPState P.copies) (a : FeasibleAction s), (s' i).damaged < a.start i) ∧
      (∃ (s s' : DMPState P.copies) (a' : FeasibleAction s'), (s i).damaged < a'.start i) := by
  obtain ⟨i, hi⟩ := hM
  refine ⟨i, ?_, ?_⟩
  · refine ⟨allDamagedState P.copies, allHealthyState P.copies,
      FeasibleAction.fullyActive (allDamagedState P.copies), ?_⟩
    simpa using hi
  · refine ⟨allHealthyState P.copies, allDamagedState P.copies,
      FeasibleAction.fullyActive (allDamagedState P.copies), ?_⟩
    simpa using hi

/-- Non-vacuity witness for the action-domain mismatch on `N = 1`, `copies = ![1]`. -/
theorem erratum_eq3_action_domain_mismatch_witness :
    ∃ P : DMPParams 1,
      P.copies = ![1] ∧
      (∃ (s s' : DMPState P.copies) (a : FeasibleAction s), (s' 0).damaged < a.start 0) ∧
      (∃ (s s' : DMPState P.copies) (a' : FeasibleAction s'), (s 0).damaged < a'.start 0) := by
  obtain ⟨i, h1, h2⟩ :=
    erratum_eq3_action_domain_mismatch unitDMPParams ⟨0, by simp⟩
  fin_cases i
  exact ⟨unitDMPParams, unitDMPParams_copies, h1, h2⟩

/-- Literal balance-equation LHS with inner sum indexed by `a : FeasibleAction s'` instead of
`a : FeasibleAction s`, clamping `a.start` to `(s i).damaged` so `dmpRate` typechecks. -/
def eq3RawBalanceLHS {N : ℕ} (P : DMPParams N)
    (π : (s : DMPState P.copies) → (Fin N → ℕ) → ℝ)
    (s' : DMPState P.copies) : ℝ :=
  ∑ s : DMPState P.copies, ∑ a : FeasibleAction s',
    dmpRate P s (⟨fun i ↦ min (a.start i) (s i).damaged, fun _ ↦ min_le_right _ _⟩) s' *
      π s a.start

/-- Definitional equality for `eq3RawBalanceLHS`. -/
lemma eq3RawBalanceLHS_def {N : ℕ} (P : DMPParams N)
    (π : (s : DMPState P.copies) → (Fin N → ℕ) → ℝ) (s' : DMPState P.copies) :
    eq3RawBalanceLHS P π s' =
      ∑ s : DMPState P.copies, ∑ a : FeasibleAction s',
        dmpRate P s (⟨fun i ↦ min (a.start i) (s i).damaged, fun _ ↦ min_le_right _ _⟩) s' *
          π s a.start := by
  rfl

/-- Extension of a `StateActionFreq P` to arbitrary vectors `a : Fin N → ℕ`, vanishing outside
`FeasibleAction s`. -/
def extendStateActionFreq {N : ℕ} {P : DMPParams N} (π : StateActionFreq P)
    (s : DMPState P.copies) (a : Fin N → ℕ) : ℝ :=
  if h : ∀ i, a i ≤ (s i).damaged then π s ⟨a, h⟩ else 0

/-- Definitional equality for `extendStateActionFreq`. -/
lemma extendStateActionFreq_def {N : ℕ} {P : DMPParams N} (π : StateActionFreq P)
    (s : DMPState P.copies) (a : Fin N → ℕ) :
    extendStateActionFreq π s a =
      if h : ∀ i, a i ≤ (s i).damaged then π s ⟨a, h⟩ else 0 := by
  rfl

/-- `extendStateActionFreq` agrees with `π` on every feasible action `a : FeasibleAction s`. -/
@[simp] lemma extendStateActionFreq_feasible {N : ℕ} {P : DMPParams N} (π : StateActionFreq P)
    (s : DMPState P.copies) (a : FeasibleAction s) :
    extendStateActionFreq π s a.start = π s a := by
  rw [extendStateActionFreq_def]
  split_ifs with h
  · rfl
  · exact absurd a.start_le h

private lemma unitDMPParams_state_cases (s : DMPState unitDMPParams.copies) :
    s = allHealthyState unitDMPParams.copies ∨
    s = allRepairingState unitDMPParams.copies ∨
    s = allDamagedState unitDMPParams.copies := by
  have hle : (s 0).repairing + (s 0).damaged ≤ 1 := by
    simpa [unitDMPParams] using (s 0).sum_le
  have hr : (s 0).repairing = 0 ∨ (s 0).repairing = 1 := by omega
  have hd : (s 0).damaged = 0 ∨ (s 0).damaged = 1 := by omega
  rcases hr with hr0 | hr1 <;> rcases hd with hd0 | hd1
  · left; funext i; fin_cases i; ext <;> simp [hr0, hd0]
  · right; right; funext i; fin_cases i; ext <;> simp [hr0, hd1, unitDMPParams]
  · right; left; funext i; fin_cases i; ext <;> simp [hr1, hd0, unitDMPParams]
  · omega

private lemma unitDMPParams_states_ne :
    allHealthyState unitDMPParams.copies ≠ allRepairingState unitDMPParams.copies ∧
    allHealthyState unitDMPParams.copies ≠ allDamagedState unitDMPParams.copies ∧
    allRepairingState unitDMPParams.copies ≠ allDamagedState unitDMPParams.copies := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · have := congrArg (fun u : DMPState unitDMPParams.copies ↦ (u 0).repairing) h
    simp [unitDMPParams] at this
  · have := congrArg (fun u : DMPState unitDMPParams.copies ↦ (u 0).damaged) h
    simp [unitDMPParams] at this
  · have := congrArg (fun u : DMPState unitDMPParams.copies ↦ (u 0).repairing) h
    simp [unitDMPParams] at this

private lemma fullyActiveStatDist_unit_healthy :
    fullyActiveStatDist unitDMPParams (allHealthyState unitDMPParams.copies) = 1 / 2 := by
  let h₀ := allHealthyState unitDMPParams.copies
  let r₀ := allRepairingState unitDMPParams.copies
  let d₀ := allDamagedState unitDMPParams.copies
  change fullyActiveStatDist unitDMPParams h₀ = 1 / 2
  have hexit :
      dmpTotalExitRate unitDMPParams (postDecision h₀ (FeasibleAction.fullyActive h₀)) = 1 := by
    rw [dmpTotalExitRate_def, Fin.sum_univ_one, postDecision_healthy, postDecision_repairing]
    simp [h₀, unitDMPParams]
  rw [fullyActiveStatDist_def,
    ite_eq_right_iff.mpr (fun hz ↦ by rw [hexit] at hz; exact (one_ne_zero hz).elim),
    hexit, div_one]
  have hr₀_eq : dmpOffDiagRate unitDMPParams r₀ h₀ = 1 := by
    have hrep : 0 < (r₀ 0).repairing := by simp [r₀, unitDMPParams]
    have heq : repairStep r₀ 0 hrep = h₀ := by
      funext i; fin_cases i; ext <;> simp [r₀, h₀]
    rw [← heq, dmpOffDiagRate_repairStep]
    simp [r₀, unitDMPParams]
  have hd₀_eq : fullyActivePostStatDist unitDMPParams d₀ = 0 := by
    refine fullyActivePostStatDist_of_not unitDMPParams fun h ↦ ?_
    have := h 0
    simp [d₀, unitDMPParams] at this
  have hr₀_dist : fullyActivePostStatDist unitDMPParams r₀ = 1 / 2 := by
    rw [fullyActivePostStatDist_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd (fun i ↦ by fin_cases i; simp [r₀]) h),
      Fin.prod_univ_one, fullyActiveProb_def, fullyActiveFailProb_def]
    simp only [r₀, allRepairingState_apply, CompState.allRepairing_healthy,
      CompState.allRepairing_repairing, unitDMPParams_copies, unitDMPParams_failRate,
      unitDMPParams_repairRate]
    norm_num
  have hsum :
      (∑ v : DMPState unitDMPParams.copies,
        fullyActivePostStatDist unitDMPParams v * dmpOffDiagRate unitDMPParams v h₀) =
      fullyActivePostStatDist unitDMPParams h₀ * dmpOffDiagRate unitDMPParams h₀ h₀ +
      fullyActivePostStatDist unitDMPParams r₀ * dmpOffDiagRate unitDMPParams r₀ h₀ +
      fullyActivePostStatDist unitDMPParams d₀ * dmpOffDiagRate unitDMPParams d₀ h₀ := by
    have hs12 : h₀ ≠ r₀ := unitDMPParams_states_ne.1
    have hs13 : h₀ ≠ d₀ := unitDMPParams_states_ne.2.1
    have hs23 : r₀ ≠ d₀ := unitDMPParams_states_ne.2.2
    have huniv :
        (Finset.univ : Finset (DMPState unitDMPParams.copies)) = {h₀, r₀, d₀} := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact unitDMPParams_state_cases v
    rw [huniv, Finset.sum_insert (by simp [hs12, hs13]),
      Finset.sum_insert (by simp [hs23]), Finset.sum_singleton]
    ring
  rw [hsum, dmpOffDiagRate_self, mul_zero, zero_add, hr₀_eq, hr₀_dist, hd₀_eq, zero_mul,
    add_zero, mul_one]

private lemma fullyActiveStatDist_unit_repairing :
    fullyActiveStatDist unitDMPParams (allRepairingState unitDMPParams.copies) = 0 := by
  let h₀ := allHealthyState unitDMPParams.copies
  let r₀ := allRepairingState unitDMPParams.copies
  let d₀ := allDamagedState unitDMPParams.copies
  change fullyActiveStatDist unitDMPParams r₀ = 0
  have hexit :
      dmpTotalExitRate unitDMPParams (postDecision r₀ (FeasibleAction.fullyActive r₀)) = 1 := by
    rw [dmpTotalExitRate_def, Fin.sum_univ_one, postDecision_healthy, postDecision_repairing]
    simp [r₀, unitDMPParams]
  rw [fullyActiveStatDist_def,
    ite_eq_right_iff.mpr (fun hz ↦ by rw [hexit] at hz; exact (one_ne_zero hz).elim),
    hexit, div_one]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rcases unitDMPParams_state_cases v with rfl | rfl | rfl
  · have hrate : dmpOffDiagRate unitDMPParams h₀ r₀ = 0 := by
      rw [dmpOffDiagRate_def, Fin.sum_univ_one]
      have hh : 0 < (h₀ 0).healthy := by simp [h₀, unitDMPParams]
      have hne : r₀ ≠ failStep h₀ 0 hh := by
        intro heq
        have := congrArg (fun u : DMPState unitDMPParams.copies ↦ (u 0).repairing) heq
        simp [r₀, h₀, unitDMPParams] at this
      have hr : ¬ 0 < (h₀ 0).repairing := by simp [h₀]
      simp [hh, hne, hr]
    rw [hrate, mul_zero]
  · rw [dmpOffDiagRate_self, mul_zero]
  · have hd₀_eq : fullyActivePostStatDist unitDMPParams d₀ = 0 := by
      refine fullyActivePostStatDist_of_not unitDMPParams fun h ↦ ?_
      have := h 0
      simp [d₀, unitDMPParams] at this
    rw [hd₀_eq, zero_mul]

/-- On the unit `1`-type DMP (`copies = ![1]`, `failRate = ![1]`, `repairRate = ![1]`), the
genuine stationary `IsDMPFeasible` frequency `fullyActiveFreq P` fails the literal `A(s')`-indexed
balance equation at `allHealthyState P.copies`, evaluating strictly to `-1 / 2 < 0`. -/
theorem erratum_eq3_wrong_action_index :
    ∃ P : DMPParams 1,
      P.copies = ![1] ∧
      P.failRate = ![1] ∧
      P.repairRate = ![1] ∧
      IsDMPFeasible P (fullyActiveFreq P) ∧
      (∀ πRaw : (s : DMPState P.copies) → (Fin 1 → ℕ) → ℝ,
        (∀ s (a : FeasibleAction s), πRaw s a.start = fullyActiveFreq P s a) →
        eq3RawBalanceLHS P πRaw (allHealthyState P.copies) = -(1 / 2 : ℝ) ∧
        eq3RawBalanceLHS P πRaw (allHealthyState P.copies) < 0 ∧
        eq3RawBalanceLHS P πRaw (allHealthyState P.copies) ≠ 0) ∧
      eq3RawBalanceLHS P (extendStateActionFreq (fullyActiveFreq P))
        (allHealthyState P.copies) = -(1 / 2 : ℝ) := by
  let P := unitDMPParams
  let h₀ := allHealthyState P.copies
  let r₀ := allRepairingState P.copies
  let d₀ := allDamagedState P.copies
  have hmain :
      ∀ πRaw : (s : DMPState P.copies) → (Fin 1 → ℕ) → ℝ,
        (∀ s (a : FeasibleAction s), πRaw s a.start = fullyActiveFreq P s a) →
        eq3RawBalanceLHS P πRaw h₀ = -(1 / 2 : ℝ) := by
    intro πRaw hπ
    rw [eq3RawBalanceLHS_def]
    have huniq : ∀ s : DMPState P.copies,
        (∑ a : FeasibleAction h₀,
          dmpRate P s (⟨fun i ↦ min (a.start i) (s i).damaged, fun _ ↦ min_le_right _ _⟩) h₀ *
            πRaw s a.start) =
        dmpRate P s (FeasibleAction.zero s) h₀ * πRaw s (FeasibleAction.zero h₀).start := by
      intro s
      rw [Finset.sum_eq_single (FeasibleAction.zero h₀)]
      · congr 2
        ext i
        simp
      · intro a _ ha
        exfalso
        apply ha
        ext i
        fin_cases i
        have := a.start_le 0
        simp [h₀] at this
        simpa using this
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    simp_rw [huniq]
    have hfreq_h : πRaw h₀ (FeasibleAction.zero h₀).start = 1 / 2 := by
      rw [hπ h₀ (FeasibleAction.zero h₀), fullyActiveFreq_def, policyStateActionFreq_apply]
      have hact : FeasibleAction.zero h₀ = FeasibleAction.fullyActive h₀ := by
        ext i; fin_cases i; simp [h₀]
      rw [fullyActivePolicy_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hact h)]
      exact fullyActiveStatDist_unit_healthy
    have hfreq_r : πRaw r₀ (FeasibleAction.zero h₀).start = 0 := by
      have hz : (FeasibleAction.zero h₀).start = (FeasibleAction.zero r₀).start := by
        funext i; simp
      rw [hz, hπ r₀ (FeasibleAction.zero r₀), fullyActiveFreq_def, policyStateActionFreq_apply]
      have hact : FeasibleAction.zero r₀ = FeasibleAction.fullyActive r₀ := by
        ext i; fin_cases i; simp [r₀]
      rw [fullyActivePolicy_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hact h)]
      exact fullyActiveStatDist_unit_repairing
    have hfreq_d : πRaw d₀ (FeasibleAction.zero h₀).start = 0 := by
      have hz : (FeasibleAction.zero h₀).start = (FeasibleAction.zero d₀).start := by
        funext i; simp
      rw [hz, hπ d₀ (FeasibleAction.zero d₀), fullyActiveFreq_def, policyStateActionFreq_apply]
      have hne : FeasibleAction.zero d₀ ≠ FeasibleAction.fullyActive d₀ := by
        intro heq
        have := congrArg (fun a : FeasibleAction d₀ ↦ a.start 0) heq
        simp [d₀, P] at this
      rw [fullyActivePolicy_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    have hrate_h : dmpRate P h₀ (FeasibleAction.zero h₀) h₀ = -1 := by
      rw [dmpRate_self, postDecision_zero, dmpTotalExitRate_def, Fin.sum_univ_one]
      simp [h₀, P, unitDMPParams]
    have hs12 : h₀ ≠ r₀ := unitDMPParams_states_ne.1
    have hs13 : h₀ ≠ d₀ := unitDMPParams_states_ne.2.1
    have hs23 : r₀ ≠ d₀ := unitDMPParams_states_ne.2.2
    have huniv : (Finset.univ : Finset (DMPState P.copies)) = {h₀, r₀, d₀} := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact unitDMPParams_state_cases v
    rw [huniv, Finset.sum_insert (by simp [hs12, hs13]),
      Finset.sum_insert (by simp [hs23]), Finset.sum_singleton,
      hrate_h, hfreq_h, hfreq_r, hfreq_d]
    ring
  refine ⟨P, unitDMPParams_copies, unitDMPParams_failRate, unitDMPParams_repairRate,
    isDMPFeasible_fullyActive P, ?_, ?_⟩
  · intro πRaw hπ
    have heq := hmain πRaw hπ
    refine ⟨heq, ?_, ?_⟩
    · linarith
    · linarith
  · exact hmain (extendStateActionFreq (fullyActiveFreq P))
      (fun s a ↦ extendStateActionFreq_feasible (fullyActiveFreq P) s a)

/-! ### 4. Appendix A.1 Five-State Set -/

/-- Five-state set obtained by appending the leapfrogged state `((0, 1), (2, 0))` to
`nonUnichainClassTwo`. -/
def appA1FiveStateSet : Set (DMPState nonUnichainParams.copies) :=
  {nonUnichainS2_10, nonUnichainS2_11, nonUnichainS2_01, nonUnichainS2_00, nonUnichainS2_20}

/-- Definitional equality for `appA1FiveStateSet`. -/
lemma appA1FiveStateSet_def :
    appA1FiveStateSet =
      {nonUnichainS2_10, nonUnichainS2_11, nonUnichainS2_01, nonUnichainS2_00,
        nonUnichainS2_20} := by
  rfl

private lemma appA1FiveStateSet_eq_insert :
    appA1FiveStateSet = insert nonUnichainS2_20 nonUnichainClassTwo := by
  ext s
  simp only [appA1FiveStateSet_def, nonUnichainClassTwo_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- `appA1FiveStateSet` is closed under `dmpKernel nonUnichainParams nonUnichainPolicy`. -/
lemma isClosedSet_appA1FiveStateSet :
    (dmpKernel nonUnichainParams nonUnichainPolicy).IsClosedSet appA1FiveStateSet := by
  rw [appA1FiveStateSet_eq_insert]
  exact isClosedSet_insert_nonUnichainS2_20_classTwo

/-- Although `appA1FiveStateSet` is closed under `dmpKernel nonUnichainParams nonUnichainPolicy`,
it contains the transient state `nonUnichainS2_20` (`((0, 1), (2, 0))`), so no other element of
`appA1FiveStateSet` communicates with `nonUnichainS2_20` and `appA1FiveStateSet` is not a
communicating class of any state. -/
theorem erratum_appA1_fiveStateSet_not_communicatingClass :
    (dmpKernel nonUnichainParams nonUnichainPolicy).IsClosedSet appA1FiveStateSet ∧
    nonUnichainS2_20 ∈ appA1FiveStateSet ∧
    (dmpKernel nonUnichainParams nonUnichainPolicy).IsTransient nonUnichainS2_20 ∧
    ¬ (dmpKernel nonUnichainParams nonUnichainPolicy).IsRecurrent nonUnichainS2_20 ∧
    (∀ s ∈ appA1FiveStateSet, s ≠ nonUnichainS2_20 →
      ¬ (dmpKernel nonUnichainParams nonUnichainPolicy).Communicates s nonUnichainS2_20) ∧
    (∀ s : DMPState nonUnichainParams.copies,
      appA1FiveStateSet ≠
        (dmpKernel nonUnichainParams nonUnichainPolicy).communicatingClass s) := by
  have hclosed :
      (dmpKernel nonUnichainParams nonUnichainPolicy).IsClosedSet appA1FiveStateSet :=
    isClosedSet_appA1FiveStateSet
  have hmem20 : nonUnichainS2_20 ∈ appA1FiveStateSet := by
    rw [appA1FiveStateSet_eq_insert]
    exact Set.mem_insert _ _
  have htr :
      (dmpKernel nonUnichainParams nonUnichainPolicy).IsTransient nonUnichainS2_20 :=
    isTransient_nonUnichainS2_20
  have hnrec :
      ¬ (dmpKernel nonUnichainParams nonUnichainPolicy).IsRecurrent nonUnichainS2_20 :=
    Kernel.isTransient_iff.mp htr
  have hno_comm :
      ∀ s ∈ appA1FiveStateSet, s ≠ nonUnichainS2_20 →
        ¬ (dmpKernel nonUnichainParams nonUnichainPolicy).Communicates s nonUnichainS2_20 := by
    intro s hs hne hcomm
    rw [appA1FiveStateSet_eq_insert, Set.mem_insert_iff] at hs
    have hs2 : s ∈ nonUnichainClassTwo := hs.resolve_left hne
    have hreach : (dmpKernel nonUnichainParams nonUnichainPolicy).Reaches s nonUnichainS2_20 :=
      ((Kernel.communicates_def s nonUnichainS2_20).mp hcomm).1
    exact nonUnichainS2_20_not_mem_classTwo
      (isClosedSet_nonUnichainClassTwo.mem_of_reaches
        (Set.to_countable _).measurableSet hs2 hreach)
  refine ⟨hclosed, hmem20, htr, hnrec, hno_comm, ?_⟩
  intro s heq
  have h10_mem : nonUnichainS2_10 ∈ appA1FiveStateSet := by
    simp [appA1FiveStateSet_def]
  have h10_c2 : nonUnichainS2_10 ∈ nonUnichainClassTwo := by
    simp [nonUnichainClassTwo_def]
  have h10_ne : nonUnichainS2_10 ≠ nonUnichainS2_20 := fun h ↦
    nonUnichainS2_20_not_mem_classTwo (h ▸ h10_c2)
  have hcomm_s20 : (dmpKernel nonUnichainParams nonUnichainPolicy).Communicates
      s nonUnichainS2_20 :=
    (Kernel.mem_communicatingClass_iff _ _).mp (heq ▸ hmem20)
  have hcomm_s10 : (dmpKernel nonUnichainParams nonUnichainPolicy).Communicates
      s nonUnichainS2_10 :=
    (Kernel.mem_communicatingClass_iff _ _).mp (heq ▸ h10_mem)
  exact hno_comm nonUnichainS2_10 h10_mem h10_ne (hcomm_s10.symm.trans hcomm_s20)

/-- `nonUnichainS2_10` cannot reach `nonUnichainS2_20` under `nonUnichainPolicy`. -/
lemma not_reaches_nonUnichainS2_10_s2_20 :
    ¬ (dmpKernel nonUnichainParams nonUnichainPolicy).Reaches
        nonUnichainS2_10 nonUnichainS2_20 := by
  intro hreach
  have h10_c2 : nonUnichainS2_10 ∈ nonUnichainClassTwo := by
    simp [nonUnichainClassTwo_def]
  exact nonUnichainS2_20_not_mem_classTwo
    (isClosedSet_nonUnichainClassTwo.mem_of_reaches
      (Set.to_countable _).measurableSet h10_c2 hreach)

/-- Not all pairs of states in `appA1FiveStateSet` communicate under `nonUnichainPolicy`. -/
lemma appA1FiveStateSet_not_all_communicates :
    ¬ ∀ x ∈ appA1FiveStateSet, ∀ y ∈ appA1FiveStateSet,
        (dmpKernel nonUnichainParams nonUnichainPolicy).Communicates x y := by
  intro hall
  have h10_mem : nonUnichainS2_10 ∈ appA1FiveStateSet := by simp [appA1FiveStateSet_def]
  have h10_c2 : nonUnichainS2_10 ∈ nonUnichainClassTwo := by simp [nonUnichainClassTwo_def]
  have h10_ne : nonUnichainS2_10 ≠ nonUnichainS2_20 := fun h ↦
    nonUnichainS2_20_not_mem_classTwo (h ▸ h10_c2)
  exact erratum_appA1_fiveStateSet_not_communicatingClass.2.2.2.2.1
    nonUnichainS2_10 h10_mem h10_ne
    (hall nonUnichainS2_10 h10_mem nonUnichainS2_20
      erratum_appA1_fiveStateSet_not_communicatingClass.2.1)

/-! ### 5. Algorithm 1 (`SP1`) Loop Guard -/

/-- Sequence of `ε` iterates produced by the epsilon-constraint update loop. -/
def alg1WrongEpsSeq (lfr : ℕ → ℝ) (Δε ε₀ : ℝ) : ℕ → ℝ
  | 0 => ε₀
  | k + 1 => lfr k + Δε

@[simp] lemma alg1WrongEpsSeq_zero (lfr : ℕ → ℝ) (Δε ε₀ : ℝ) :
    alg1WrongEpsSeq lfr Δε ε₀ 0 = ε₀ := by
  rfl

@[simp] lemma alg1WrongEpsSeq_succ (lfr : ℕ → ℝ) (Δε ε₀ : ℝ) (k : ℕ) :
    alg1WrongEpsSeq lfr Δε ε₀ (k + 1) = lfr k + Δε := by
  rfl

/-- Raw `while` loop guard `ε ≤ ln g^f_f`. -/
def alg1RawGuard (lfrOpt ε : ℝ) : Prop :=
  ε ≤ lfrOpt

/-- Definitional equality for `alg1RawGuard`. -/
lemma alg1RawGuard_def (lfrOpt ε : ℝ) :
    alg1RawGuard lfrOpt ε = (ε ≤ lfrOpt) := by
  rfl

/-- Equivalence characterizing `alg1RawGuard`. -/
@[simp] lemma alg1RawGuard_iff (lfrOpt ε : ℝ) :
    alg1RawGuard lfrOpt ε ↔ ε ≤ lfrOpt := by
  rfl

/-- Both failure modes of the raw `while` guard `ε ≤ lfrOpt`:
- Zero-iteration premature exit whenever `lfrOpt < ε₀`.
- Infinite non-terminating loop whenever `ε₀ ≤ lfrOpt`, `Δε < 0`, and `∀ k, lfr k ≤ lfrOpt`. -/
theorem erratum_alg1_while_guard :
    (∀ lfrOpt ε₀ : ℝ, lfrOpt < ε₀ → ¬ alg1RawGuard lfrOpt ε₀) ∧
    (∀ (lfr : ℕ → ℝ) (lfrOpt Δε ε₀ : ℝ),
      ε₀ ≤ lfrOpt → Δε < 0 → (∀ k, lfr k ≤ lfrOpt) →
      ∀ k : ℕ, alg1RawGuard lfrOpt (alg1WrongEpsSeq lfr Δε ε₀ k)) := by
  refine ⟨fun lfrOpt ε₀ hlt ↦ ?_, fun lfr lfrOpt Δε ε₀ h0 hΔ hlfr k ↦ ?_⟩
  · rw [alg1RawGuard_iff]
    linarith
  · cases k with
    | zero =>
      simpa [alg1WrongEpsSeq_zero, alg1RawGuard_iff] using h0
    | succ m =>
      rw [alg1WrongEpsSeq_succ, alg1RawGuard_iff]
      have hm := hlfr m
      linarith

/-- Concrete `instance6_20Base` non-vacuity witness for `erratum_alg1_while_guard`:
`fdopObj instance6_20Base ![4, 5, 4, 5] < 0`, triggering zero-iteration exit from `ε₀ = 0` and
non-termination when initialized at `ε₀ = lfrOpt` with `Δε = -1`. -/
theorem erratum_alg1_while_guard_witness :
    let lfrOpt := fdopObj instance6_20Base ![4, 5, 4, 5]
    lfrOpt < 0 ∧
    ¬ alg1RawGuard lfrOpt 0 ∧
    (∀ k : ℕ, alg1RawGuard lfrOpt (alg1WrongEpsSeq (fun _ ↦ lfrOpt) (-1) lfrOpt k)) := by
  intro lfrOpt
  have hlt : lfrOpt < 0 := by
    dsimp only [lfrOpt]
    rw [fdopObj_def, Fin.sum_univ_four]
    have hlog : ∀ i : Fin 4, Real.log (fullyActiveFailProb instance6_20Base i) < 0 := fun i ↦
      Real.log_neg (fullyActiveFailProb_pos instance6_20Base i)
        (fullyActiveFailProb_lt_one instance6_20Base i)
    have h0 := hlog 0
    have h1 := hlog 1
    have h2 := hlog 2
    have h3 := hlog 3
    norm_num
    nlinarith
  refine ⟨hlt, erratum_alg1_while_guard.1 lfrOpt 0 hlt,
    erratum_alg1_while_guard.2 (fun _ ↦ lfrOpt) lfrOpt (-1) lfrOpt le_rfl (by norm_num)
      (fun _ ↦ le_rfl)⟩

end Papers.arxiv_2504_12944
