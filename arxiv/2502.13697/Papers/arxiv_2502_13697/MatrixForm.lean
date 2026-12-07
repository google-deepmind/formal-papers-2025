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

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2502_13697.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Vectorized Linear Programming Representation of a Finite-Horizon vMDP

This module constructs the canonical vectorized matrix representation `(A, b, C)` of the
finite-horizon vMDP linear program `(vLP)` (Definition 3.2, Section 3, and Appendix), defines
the state-action frequency polyhedron `stateActionFreqSet` directly via
`LinearProgramming.IsPrimalFeasible`, proves its componentwise characterization and compactness,
and defines the policy-to-frequency map `stateActionFreq`.

## Main declarations

- `VMDP.VarIdx`, `VMDP.RowIdx`, `VMDP.totalActions`, `VMDP.card_rowIdx`, `VMDP.card_varIdx`.
- `VMDP.constraintMatrix`, `VMDP.rhsVec`, `VMDP.rewardMatrix`, `VMDP.rewardMatrix_mulVec`.
- `VMDP.stateActionFreqSet`, `VMDP.mem_stateActionFreqSet_iff`,
  `VMDP.sum_stateActionFreq_eq_one`, `VMDP.sum_stateActionFreq_term_eq_one`,
  `VMDP.stateActionFreq_le_one`, `VMDP.isCompact_stateActionFreqSet`.
- `VMDP.stateActionFreq`, `VMDP.stateActionFreq_inl`, `VMDP.stateActionFreq_inr`,
  `VMDP.sum_stateActionFreq_inl`, `VMDP.lpValueSet`, `VMDP.IsEfficientLP`.

## Source correspondence

Corresponds to Equations (3.2)–(3.4), Definition 3.2, Section 3 (`L937-958`), and the Appendix
block matrix construction of `pjo-sample_1_.tex`
(`arXiv:2502.13697`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2502_13697

namespace VMDP

variable (M : VMDP)

/-- Variable index type of the vectorized LP `(vLP)`: non-terminal triples `(t, ⟨s, a⟩)` for
`t < T - 1, s ∈ 𝕊, a ∈ 𝔸_s`, together with terminal state indices `s ∈ 𝕊`. -/
abbrev VarIdx : Type :=
  (Fin M.numDecisionEpochs × (s : Fin M.numStates) × Fin (M.numActions s)) ⊕ Fin M.numStates

/-- Constraint row index type of `(vLP)`: pairs `(r, j)` for epoch `r ∈ {0, …, T - 1}` and state
`j ∈ 𝕊`. -/
abbrev RowIdx : Type :=
  Fin (M.numDecisionEpochs + 1) × Fin M.numStates

/-- Total number of state-action pairs `K = ∑ s, k_s` at a single decision epoch. -/
def totalActions : ℕ :=
  ∑ s : Fin M.numStates, M.numActions s

/-- Definitional equality for `VMDP.totalActions`. -/
theorem totalActions_def : M.totalActions = ∑ s : Fin M.numStates, M.numActions s := by rfl

/-- Number of equality constraints `m = T · S`. -/
theorem card_rowIdx : Fintype.card M.RowIdx = M.horizon * M.numStates := by
  simp [horizon_def]

/-- Number of LP decision variables `n = (T - 1) · K + S`. -/
theorem card_varIdx :
    Fintype.card M.VarIdx = M.numDecisionEpochs * M.totalActions + M.numStates := by
  simp [totalActions_def, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma]

/-- The constraint matrix `A` of size `m × n` obtained by vectorizing equations (a)–(c) of
Proposition 3.1 (Appendix block form with `Σ`, `-P_t`, and `I_S` blocks). -/
noncomputable def constraintMatrix : Matrix M.RowIdx M.VarIdx ℝ :=
  Matrix.of fun row col ↦
    match col with
    | .inl (t, ⟨s, a⟩) =>
      (if row.1 = t.castSucc ∧ row.2 = s then (1 : ℝ) else 0) -
        (if row.1 = t.succ then M.transProbReal t s a row.2 else 0)
    | .inr s =>
      if row.1 = Fin.last M.numDecisionEpochs ∧ row.2 = s then 1 else 0

/-- Evaluation of `constraintMatrix` on a non-terminal column `.inl (t, ⟨s, a⟩)`. -/
@[simp]
theorem constraintMatrix_apply_inl (row : M.RowIdx) (t : Fin M.numDecisionEpochs)
    (s : Fin M.numStates) (a : Fin (M.numActions s)) :
    M.constraintMatrix row (.inl (t, ⟨s, a⟩)) =
      (if row.1 = t.castSucc ∧ row.2 = s then (1 : ℝ) else 0) -
        (if row.1 = t.succ then M.transProbReal t s a row.2 else 0) := by rfl

/-- Evaluation of `constraintMatrix` on a terminal column `.inr s`. -/
@[simp]
theorem constraintMatrix_apply_inr (row : M.RowIdx) (s : Fin M.numStates) :
    M.constraintMatrix row (.inr s) =
      if row.1 = Fin.last M.numDecisionEpochs ∧ row.2 = s then 1 else 0 := by rfl

/-- The right-hand side vector `b = (α, 0)` of the vectorized LP `(vLP)`. -/
def rhsVec : M.RowIdx → ℝ :=
  fun row ↦ if row.1 = 0 then M.initDist row.2 else 0

/-- Evaluation of `rhsVec` at epoch `0`. -/
@[simp]
theorem rhsVec_zero (j : Fin M.numStates) : M.rhsVec (0, j) = M.initDist j := by
  simp [rhsVec]

/-- Evaluation of `rhsVec` at any epoch `t.succ` (`t ≥ 0`). -/
@[simp]
theorem rhsVec_succ (t : Fin M.numDecisionEpochs) (j : Fin M.numStates) :
    M.rhsVec (t.succ, j) = 0 := by
  simp [rhsVec]

/-- The reward objective matrix `C` of size `k × n` gathering `R_t(s, a)` and `R_T(s)`. -/
def rewardMatrix : Matrix (Fin M.numObjectives) M.VarIdx ℝ :=
  Matrix.of fun i col ↦
    match col with
    | .inl (t, ⟨s, a⟩) => M.reward t s a i
    | .inr s => M.termReward s i

/-- Evaluation of `rewardMatrix` on a non-terminal column. -/
@[simp]
theorem rewardMatrix_apply_inl (i : Fin M.numObjectives) (t : Fin M.numDecisionEpochs)
    (s : Fin M.numStates) (a : Fin (M.numActions s)) :
    M.rewardMatrix i (.inl (t, ⟨s, a⟩)) = M.reward t s a i := by rfl

/-- Evaluation of `rewardMatrix` on a terminal column. -/
@[simp]
theorem rewardMatrix_apply_inr (i : Fin M.numObjectives) (s : Fin M.numStates) :
    M.rewardMatrix i (.inr s) = M.termReward s i := by rfl

/-- Evaluation of `C *ᵥ x` as the explicit sum of immediate and terminal rewards. -/
theorem rewardMatrix_mulVec (x : M.VarIdx → ℝ) :
    M.rewardMatrix *ᵥ x =
      (∑ t : Fin M.numDecisionEpochs, ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
        x (.inl (t, ⟨s, a⟩)) • M.reward t s a) +
      ∑ s : Fin M.numStates, x (.inr s) • M.termReward s := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_sigma, rewardMatrix_apply_inl, rewardMatrix_apply_inr, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Evaluation of `(A *ᵥ x) (0, j)` gives `∑_a x_0(j, a)`. -/
theorem constraintMatrix_mulVec_zero (x : M.VarIdx → ℝ) (j : Fin M.numStates) :
    (M.constraintMatrix *ᵥ x) (0, j) =
      ∑ a : Fin (M.numActions j), x (.inl (⟨0, M.numDecisionEpochs_pos⟩, ⟨j, a⟩)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_sigma, constraintMatrix_apply_inl, constraintMatrix_apply_inr]
  have h0ne : (0 : Fin (M.numDecisionEpochs + 1)) ≠ Fin.last M.numDecisionEpochs := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    exact M.numDecisionEpochs_pos.ne hv
  simp only [h0ne, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
  have h1 : ∀ t : Fin M.numDecisionEpochs,
      ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
        ((if (0 : Fin (M.numDecisionEpochs + 1)) = t.castSucc ∧ j = s then (1 : ℝ) else 0) -
          if (0 : Fin (M.numDecisionEpochs + 1)) = t.succ then M.transProbReal t s a j else 0) *
          x (.inl (t, ⟨s, a⟩)) =
      if t = ⟨0, M.numDecisionEpochs_pos⟩ then
        ∑ a : Fin (M.numActions j), x (.inl (t, ⟨j, a⟩))
      else 0 := fun t ↦ by
    have hsucc : (0 : Fin (M.numDecisionEpochs + 1)) ≠ t.succ := (Fin.succ_ne_zero t).symm
    simp only [hsucc, ↓reduceIte, sub_zero]
    by_cases ht : t = ⟨0, M.numDecisionEpochs_pos⟩
    · subst ht
      have hcz : (0 : Fin (M.numDecisionEpochs + 1)) =
          (⟨0, M.numDecisionEpochs_pos⟩ : Fin M.numDecisionEpochs).castSucc := by
        ext; simp
      simp only [hcz, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hs; simp [hs.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · have hcz : (0 : Fin (M.numDecisionEpochs + 1)) ≠ t.castSucc := by
        intro h; apply ht; ext; simpa using (congrArg Fin.val h).symm
      simp [ht, hcz]
  simp_rw [h1]
  simp

/-- Evaluation of `(A *ᵥ x) (t.succ, j)` when `t.val + 1 < numDecisionEpochs` gives
`∑_a x_{t+1}(j, a) - ∑_{s, a} p_t(j | s, a) x_t(s, a)`. -/
theorem constraintMatrix_mulVec_succ_of_lt (x : M.VarIdx → ℝ)
    (t : Fin M.numDecisionEpochs) (ht : t.val + 1 < M.numDecisionEpochs) (j : Fin M.numStates) :
    (M.constraintMatrix *ᵥ x) (t.succ, j) =
      (∑ a : Fin (M.numActions j), x (.inl (⟨t.val + 1, ht⟩, ⟨j, a⟩))) -
        ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
          M.transProbReal t s a j * x (.inl (t, ⟨s, a⟩)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_sigma, constraintMatrix_apply_inl, constraintMatrix_apply_inr]
  have hne_last : t.succ ≠ Fin.last M.numDecisionEpochs := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_last] at this
    omega
  simp only [hne_last, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single (⟨t.val + 1, ht⟩ : Fin M.numDecisionEpochs)]
    · have hcast : t.succ = (⟨t.val + 1, ht⟩ : Fin M.numDecisionEpochs).castSucc := by
        ext; simp
      rw [Finset.sum_eq_single j]
      · simp [hcast]
      · intro s _ hs; simp [hs.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro u _ hu
      have hne : t.succ ≠ u.castSucc := by
        intro h; apply hu; ext; simpa [Fin.val_succ] using (congrArg Fin.val h).symm
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [Finset.sum_eq_single t]
    · simp
    · intro u _ hu
      have hne : t.succ ≠ u.succ := fun h ↦ hu (Fin.succ_injective _ h).symm
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Evaluation of `(A *ᵥ x) (Fin.last numDecisionEpochs, j)` gives
`x_T(j) - ∑_{s, a} p_{T-1}(j | s, a) x_{T-1}(s, a)`. -/
theorem constraintMatrix_mulVec_last (x : M.VarIdx → ℝ) (j : Fin M.numStates) :
    (M.constraintMatrix *ᵥ x) (Fin.last M.numDecisionEpochs, j) =
      x (.inr j) -
        ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
          M.transProbReal ⟨M.numDecisionEpochs - 1, Nat.sub_lt M.numDecisionEpochs_pos one_pos⟩
            s a j *
            x (.inl (⟨M.numDecisionEpochs - 1, Nat.sub_lt M.numDecisionEpochs_pos one_pos⟩,
              ⟨s, a⟩)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_sigma, constraintMatrix_apply_inl, constraintMatrix_apply_inr, true_and]
  have hterm : ∑ s : Fin M.numStates, (if j = s then (1 : ℝ) else 0) * x (.inr s) = x (.inr j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro s _ hs; simp [hs.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hterm]
  have hcast : ∀ u : Fin M.numDecisionEpochs, Fin.last M.numDecisionEpochs ≠ u.castSucc :=
    fun u ↦ (Fin.castSucc_lt_last u).ne'
  simp only [hcast, false_and, ↓reduceIte, zero_sub, neg_mul, Finset.sum_neg_distrib]
  rw [neg_add_eq_sub]
  congr 1
  let tLast : Fin M.numDecisionEpochs :=
    ⟨M.numDecisionEpochs - 1, Nat.sub_lt M.numDecisionEpochs_pos one_pos⟩
  rw [Finset.sum_eq_single tLast]
  · have hsucc : Fin.last M.numDecisionEpochs = tLast.succ := by
      ext; simp [tLast]; have := M.numDecisionEpochs_pos; omega
    simp [hsucc, tLast]
  · intro u _ hu
    have hne : Fin.last M.numDecisionEpochs ≠ u.succ := by
      intro h; apply hu; ext
      have hv := congrArg Fin.val h
      simp only [Fin.val_last, Fin.val_succ] at hv
      simp only [tLast]; omega
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- The set `P` of state-action frequency vectors (Definition 3.2), defined directly as the
canonical standard-form LP primal feasible set `LinearProgramming.IsPrimalFeasible A b`. -/
def stateActionFreqSet : Set (M.VarIdx → ℝ) :=
  {x | LinearProgramming.IsPrimalFeasible M.constraintMatrix M.rhsVec x}

/-- Definitional equality for `VMDP.stateActionFreqSet`. -/
theorem stateActionFreqSet_def :
    M.stateActionFreqSet =
      {x | LinearProgramming.IsPrimalFeasible M.constraintMatrix M.rhsVec x} := by rfl

/-- Membership characterization for `stateActionFreqSet` via `LinearProgramming.IsPrimalFeasible`.
-/
theorem mem_stateActionFreqSet_iff_isPrimalFeasible {x : M.VarIdx → ℝ} :
    x ∈ M.stateActionFreqSet ↔
      LinearProgramming.IsPrimalFeasible M.constraintMatrix M.rhsVec x := by rfl

/-- Explicit componentwise characterization of `stateActionFreqSet` matching conditions (a)–(c)
of Proposition 3.1 and Definition 3.2. -/
theorem mem_stateActionFreqSet_iff {x : M.VarIdx → ℝ} :
    x ∈ M.stateActionFreqSet ↔
      (∀ idx, 0 ≤ x idx) ∧
      (∀ j : Fin M.numStates,
        ∑ a : Fin (M.numActions j), x (.inl (⟨0, M.numDecisionEpochs_pos⟩, ⟨j, a⟩)) =
          M.initDist j) ∧
      (∀ (t : Fin M.numDecisionEpochs) (ht : t.val + 1 < M.numDecisionEpochs)
          (j : Fin M.numStates),
        ∑ a : Fin (M.numActions j), x (.inl (⟨t.val + 1, ht⟩, ⟨j, a⟩)) =
          ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
            M.transProbReal t s a j * x (.inl (t, ⟨s, a⟩))) ∧
      (∀ j : Fin M.numStates,
        x (.inr j) =
          ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
            M.transProbReal ⟨M.numDecisionEpochs - 1, Nat.sub_lt M.numDecisionEpochs_pos one_pos⟩
              s a j *
              x (.inl (⟨M.numDecisionEpochs - 1, Nat.sub_lt M.numDecisionEpochs_pos one_pos⟩,
                ⟨s, a⟩))) := by
  rw [mem_stateActionFreqSet_iff_isPrimalFeasible, LinearProgramming.isPrimalFeasible_iff]
  constructor
  · rintro ⟨hAx, hnn⟩
    refine ⟨hnn, fun j ↦ ?_, fun t ht j ↦ ?_, fun j ↦ ?_⟩
    · have h := congrFun hAx (0, j)
      rwa [M.constraintMatrix_mulVec_zero, M.rhsVec_zero] at h
    · have h := congrFun hAx (t.succ, j)
      rw [M.constraintMatrix_mulVec_succ_of_lt x t ht j, M.rhsVec_succ] at h
      exact sub_eq_zero.mp h
    · have h := congrFun hAx (Fin.last M.numDecisionEpochs, j)
      rw [M.constraintMatrix_mulVec_last x j] at h
      have h0 : M.rhsVec (Fin.last M.numDecisionEpochs, j) = 0 := by
        have hne : Fin.last M.numDecisionEpochs ≠ 0 := by
          intro h'
          have hv := congrArg Fin.val h'
          simp only [Fin.val_last, Fin.val_zero] at hv
          exact M.numDecisionEpochs_pos.ne' hv
        simp [rhsVec, hne]
      rw [h0] at h
      exact sub_eq_zero.mp h
  · rintro ⟨hnn, ha, hb, hc⟩
    refine ⟨funext fun ⟨r, j⟩ ↦ ?_, hnn⟩
    refine Fin.cases ?_ (fun t ↦ ?_) r
    · rw [M.constraintMatrix_mulVec_zero, M.rhsVec_zero]; exact ha j
    · by_cases ht : t.val + 1 < M.numDecisionEpochs
      · rw [M.constraintMatrix_mulVec_succ_of_lt x t ht j, M.rhsVec_succ, sub_eq_zero]
        exact hb t ht j
      · have hlast : t.succ = Fin.last M.numDecisionEpochs := by
          ext; simp only [Fin.val_succ, Fin.val_last]; omega
        rw [hlast, M.constraintMatrix_mulVec_last x j, ← hlast, M.rhsVec_succ, sub_eq_zero]
        exact hc j

/-- Every state-action frequency vector sums to `1` at every decision epoch. -/
theorem sum_stateActionFreq_eq_one {x : M.VarIdx → ℝ} (hx : x ∈ M.stateActionFreqSet) :
    ∀ t : Fin M.numDecisionEpochs,
      ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s), x (.inl (t, ⟨s, a⟩)) = 1 := by
  obtain ⟨_, ha, hb, _⟩ := M.mem_stateActionFreqSet_iff.mp hx
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    calc
      ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
          x (.inl (⟨0, hk⟩, ⟨s, a⟩))
        = ∑ s : Fin M.numStates, M.initDist s := Finset.sum_congr rfl fun s _ ↦ ha s
      _ = 1 := M.sum_initDist
  | succ k ih =>
    have hk' : k < M.numDecisionEpochs := Nat.lt_of_succ_lt hk
    calc
      ∑ j : Fin M.numStates, ∑ a : Fin (M.numActions j),
          x (.inl (⟨k + 1, hk⟩, ⟨j, a⟩))
        = ∑ j : Fin M.numStates, ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
            M.transProbReal ⟨k, hk'⟩ s a j * x (.inl (⟨k, hk'⟩, ⟨s, a⟩)) :=
          Finset.sum_congr rfl fun j _ ↦ hb ⟨k, hk'⟩ hk j
      _ = ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
            (∑ j : Fin M.numStates, M.transProbReal ⟨k, hk'⟩ s a j) *
              x (.inl (⟨k, hk'⟩, ⟨s, a⟩)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
            x (.inl (⟨k, hk'⟩, ⟨s, a⟩)) := by
          simp_rw [M.sum_transProbReal, one_mul]
      _ = 1 := ih hk'

/-- Every state-action frequency vector sums to `1` across terminal states. -/
theorem sum_stateActionFreq_term_eq_one {x : M.VarIdx → ℝ} (hx : x ∈ M.stateActionFreqSet) :
    ∑ j : Fin M.numStates, x (.inr j) = 1 := by
  obtain ⟨_, _, _, hc⟩ := M.mem_stateActionFreqSet_iff.mp hx
  let tLast : Fin M.numDecisionEpochs :=
    ⟨M.numDecisionEpochs - 1, Nat.sub_lt M.numDecisionEpochs_pos one_pos⟩
  calc
    ∑ j : Fin M.numStates, x (.inr j)
      = ∑ j : Fin M.numStates, ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
          M.transProbReal tLast s a j * x (.inl (tLast, ⟨s, a⟩)) :=
        Finset.sum_congr rfl fun j _ ↦ hc j
    _ = ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
          (∑ j : Fin M.numStates, M.transProbReal tLast s a j) * x (.inl (tLast, ⟨s, a⟩)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s), x (.inl (tLast, ⟨s, a⟩)) := by
        simp_rw [M.sum_transProbReal, one_mul]
    _ = 1 := M.sum_stateActionFreq_eq_one hx tLast

/-- Every coordinate of a state-action frequency vector lies in `[0, 1]`. -/
theorem stateActionFreq_le_one {x : M.VarIdx → ℝ} (hx : x ∈ M.stateActionFreqSet)
    (idx : M.VarIdx) : x idx ≤ 1 := by
  have hnn : ∀ i, 0 ≤ x i := (M.mem_stateActionFreqSet_iff_isPrimalFeasible.mp hx).nonneg
  cases idx with
  | inl p =>
    rcases p with ⟨t, ⟨s, a⟩⟩
    have hsum := M.sum_stateActionFreq_eq_one hx t
    have h1 : x (.inl (t, ⟨s, a⟩)) ≤ ∑ a' : Fin (M.numActions s), x (.inl (t, ⟨s, a'⟩)) :=
      Finset.single_le_sum (f := fun a' ↦ x (.inl (t, ⟨s, a'⟩)))
        (fun a' _ ↦ hnn _) (Finset.mem_univ a)
    have h2 : ∑ a' : Fin (M.numActions s), x (.inl (t, ⟨s, a'⟩)) ≤
        ∑ s' : Fin M.numStates, ∑ a' : Fin (M.numActions s'), x (.inl (t, ⟨s', a'⟩)) :=
      Finset.single_le_sum
        (f := fun s' ↦ ∑ a' : Fin (M.numActions s'), x (.inl (t, ⟨s', a'⟩)))
        (fun s' _ ↦ Finset.sum_nonneg fun a' _ ↦ hnn _) (Finset.mem_univ s)
    linarith
  | inr j =>
    calc
      x (.inr j) ≤ ∑ s : Fin M.numStates, x (.inr s) :=
        Finset.single_le_sum (f := fun s ↦ x (.inr s)) (fun s _ ↦ hnn _) (Finset.mem_univ j)
      _ = 1 := M.sum_stateActionFreq_term_eq_one hx

/-- The state-action frequency polyhedron `P` is compact. -/
theorem isCompact_stateActionFreqSet : IsCompact M.stateActionFreqSet := by
  have hsub : M.stateActionFreqSet ⊆ Set.Icc (0 : M.VarIdx → ℝ) (fun _ ↦ 1) := by
    intro x hx
    exact ⟨fun i ↦ (M.mem_stateActionFreqSet_iff_isPrimalFeasible.mp hx).nonneg i,
      fun i ↦ M.stateActionFreq_le_one hx i⟩
  have hclosed : IsClosed M.stateActionFreqSet := by
    have heq : M.stateActionFreqSet =
        {x | M.constraintMatrix *ᵥ x = M.rhsVec} ∩ {x | ∀ i, 0 ≤ x i} := by
      ext x; simp [stateActionFreqSet]
    rw [heq]
    refine IsClosed.inter
      (isClosed_eq M.constraintMatrix.mulVecLin.continuous_of_finiteDimensional continuous_const) ?_
    have hnn : {x : M.VarIdx → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} := by ext x; simp
    rw [hnn]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

/-- State-action frequency vector `x_π` induced by a policy `π` via Equations (3.3) and (3.4). -/
noncomputable def stateActionFreq (π : M.Policy) : M.VarIdx → ℝ :=
  fun idx ↦
    match idx with
    | .inl (t, ⟨s, a⟩) =>
      ∑ j : Fin M.numStates, M.initDist j *
        (M.trajMeasureGiven π j
          {τ | (⟨τ.state t.castSucc, τ.action t⟩ :
            (u : Fin M.numStates) × Fin (M.numActions u)) = ⟨s, a⟩}).toReal
    | .inr s =>
      ∑ j : Fin M.numStates, M.initDist j *
        (M.trajMeasureGiven π j {τ | τ.state (Fin.last M.numDecisionEpochs) = s}).toReal

/-- Non-terminal component of `stateActionFreq π` via `stateDistGiven` and `actionProb`. -/
theorem stateActionFreq_inl (π : M.Policy) (t : Fin M.numDecisionEpochs)
    (s : Fin M.numStates) (a : Fin (M.numActions s)) :
    M.stateActionFreq π (.inl (t, ⟨s, a⟩)) =
      (∑ j : Fin M.numStates, M.initDist j * (M.stateDistGiven π j t.castSucc s).toReal) *
        M.actionProb π t s a := by
  simp only [stateActionFreq, M.trajMeasureGiven_state_action, ENNReal.toReal_mul, ← mul_assoc,
    ← Finset.sum_mul, actionProb_def]

/-- Terminal component of `stateActionFreq π` via `stateDistGiven`. -/
theorem stateActionFreq_inr (π : M.Policy) (s : Fin M.numStates) :
    M.stateActionFreq π (.inr s) =
      ∑ j : Fin M.numStates,
        M.initDist j * (M.stateDistGiven π j (Fin.last M.numDecisionEpochs) s).toReal := by
  simp only [stateActionFreq, M.trajMeasureGiven_state]

/-- Nonnegativity of `stateActionFreq π`. -/
theorem stateActionFreq_nonneg (π : M.Policy) (idx : M.VarIdx) :
    0 ≤ M.stateActionFreq π idx := by
  cases idx with
  | inl p =>
    rcases p with ⟨t, ⟨s, a⟩⟩
    rw [M.stateActionFreq_inl]
    exact mul_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (M.initDist_pos j).le ENNReal.toReal_nonneg)
      (M.actionProb_nonneg π t s a)
  | inr s =>
    rw [M.stateActionFreq_inr]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (M.initDist_pos j).le ENNReal.toReal_nonneg

/-- Sum of `x_{π, t}(s, a)` over actions `a` equals the marginal state probability at epoch `t`. -/
theorem sum_stateActionFreq_inl (π : M.Policy) (t : Fin M.numDecisionEpochs)
    (s : Fin M.numStates) :
    ∑ a : Fin (M.numActions s), M.stateActionFreq π (.inl (t, ⟨s, a⟩)) =
      ∑ j : Fin M.numStates, M.initDist j * (M.stateDistGiven π j t.castSucc s).toReal := by
  simp_rw [M.stateActionFreq_inl, ← Finset.mul_sum, M.sum_actionProb, mul_one]

/-- The LP value set `V' = {C x : x ∈ P}` of program `(vLP)`. -/
noncomputable def lpValueSet : Set (Fin M.numObjectives → ℝ) :=
  (M.rewardMatrix *ᵥ ·) '' M.stateActionFreqSet

/-- Definitional equality for `VMDP.lpValueSet`. -/
theorem lpValueSet_def :
    M.lpValueSet = (M.rewardMatrix *ᵥ ·) '' M.stateActionFreqSet := by rfl

/-- Membership characterization for `lpValueSet`. -/
@[simp]
theorem mem_lpValueSet_iff {v : Fin M.numObjectives → ℝ} :
    v ∈ M.lpValueSet ↔ ∃ x ∈ M.stateActionFreqSet, M.rewardMatrix *ᵥ x = v := by rfl

/-- An efficient solution of the vectorized LP `(vLP)`. -/
def IsEfficientLP (x : M.VarIdx → ℝ) : Prop :=
  IsEfficientSol M.stateActionFreqSet (M.rewardMatrix *ᵥ ·) x

/-- Definitional equality for `VMDP.IsEfficientLP`. -/
theorem isEfficientLP_def (x : M.VarIdx → ℝ) :
    M.IsEfficientLP x = IsEfficientSol M.stateActionFreqSet (M.rewardMatrix *ᵥ ·) x := by rfl

/-- Characterization of `IsEfficientLP`. -/
@[simp]
theorem isEfficientLP_iff {x : M.VarIdx → ℝ} :
    M.IsEfficientLP x ↔ x ∈ M.stateActionFreqSet ∧
      ∀ y ∈ M.stateActionFreqSet, M.rewardMatrix *ᵥ x ≤ M.rewardMatrix *ᵥ y →
        M.rewardMatrix *ᵥ y = M.rewardMatrix *ᵥ x :=
  isEfficientSol_iff

end VMDP

end Papers.arxiv_2502_13697
