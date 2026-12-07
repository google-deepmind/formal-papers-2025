module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Natalya Ter-Saakov,
   Doron Zeilberger, "Cutting 4 by $n$ grids into two congruent pieces", arXiv:2510.16153 (v2),
   https://arxiv.org/abs/2510.16153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16153.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic.FinCases

/-!
# Nine-State Transfer Automaton for $4 \times n$ Graham Matrices

This module formalizes the $9$-state finite state machine, its $9 \times 9$ transfer matrix $T$,
the regular-grammar transition and acceptance properties, the walk-counting formula for
`fsmWalkCount`, and planar grid non-crossing lemmas for the initial column.

## Main declarations
- `Papers.arxiv_2510_16153.transferMatrixNat`, `Papers.arxiv_2510_16153.transferMatrix`,
  `Papers.arxiv_2510_16153.stateCol`: the exact $9 \times 9$ adjacency/transfer matrix over
  $\mathbb{N}$ and $\mathbb{Q}$, together with the state-to-column decoding into
  $\mathrm{Fin}\,4 \to \mathrm{Fin}\,2$.
- `Papers.arxiv_2510_16153.isStartState`, `Papers.arxiv_2510_16153.isGreenState`,
  `Papers.arxiv_2510_16153.isPurpleState`, `Papers.arxiv_2510_16153.isEvenAcceptState`,
  `Papers.arxiv_2510_16153.fsmWalkCount`: start states $\{0, 4, 6\}$, parity-independent green
  accepting states $\{6, 7, 8\}$, even-parity purple accepting states $\{0, 1, 2, 4, 5\}$, and the
  walk-count sequence on `transferMatrixNat`.
- `Papers.arxiv_2510_16153.isStartState_iff_stateCol`,
  `Papers.arxiv_2510_16153.state_six_example_transitions`,
  `Papers.arxiv_2510_16153.transferMatrixNat_six_iff`,
  `Papers.arxiv_2510_16153.spawn_transition_properties`,
  `Papers.arxiv_2510_16153.stateCol_complement_rev_iff_isGreenState`,
  `Papers.arxiv_2510_16153.isGreenState_iff_stateCol`,
  `Papers.arxiv_2510_16153.state_three_always_rejected`: grammar transition, spawning,
  symmetry, and rejection properties of the $9$-state automaton.
- `Papers.arxiv_2510_16153.IsTransferWalk`, `Papers.arxiv_2510_16153.IsValidWalk`,
  `Papers.arxiv_2510_16153.fsmWalkCount_succ_eq_card_validWalks`: transfer-graph walk predicates
  and equality between `fsmWalkCount (n + 1)` and the cardinality of valid accepting walks.

## Source correspondence
- `decoupage.tex` (`arXiv:2510.16153v2`): Subsection "How did we find this beautiful
  generating function?" (lines 284–327, Figure 1) and Section "The grammar" (lines 331–511),
  providing the $9$-state intermediate base for the $15$-state automaton in `TransferAutomatonV2`.
-/

public section

namespace Papers.arxiv_2510_16153

open Combinatorics.Grid
open scoped Finset Matrix

section TransferAutomatonDefs

/-- The $9 \times 9$ integer transfer matrix of the finite state machine recognizing $4 \times n$
stipulated Graham matrices. -/
@[expose] def transferMatrixNat : Matrix (Fin 9) (Fin 9) ℕ :=
  Matrix.of fun (i j : Fin 9) ↦ match (i : ℕ), (j : ℕ) with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 8 => 1
    | 1, 1 | 1, 3 | 1, 5 | 1, 6 => 1
    | 2, 2 | 2, 3 | 2, 5 | 2, 8 => 1
    | 3, 1 | 3, 2 | 3, 3 | 3, 5 | 3, 6 => 1
    | 4, 4 | 4, 5 | 4, 6 | 4, 8 => 1
    | 5, 4 | 5, 5 | 5, 6 | 5, 7 => 1
    | 6, 4 | 6, 5 | 6, 6 => 1
    | 7, 4 | 7, 7 => 1
    | 8, 5 | 8, 8 => 1
    | _, _ => 0

/-- Definitional unfolding of `transferMatrixNat`. -/
lemma transferMatrixNat_def :
    transferMatrixNat =
      Matrix.of fun (i j : Fin 9) ↦ match (i : ℕ), (j : ℕ) with
        | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 8 => 1
        | 1, 1 | 1, 3 | 1, 5 | 1, 6 => 1
        | 2, 2 | 2, 3 | 2, 5 | 2, 8 => 1
        | 3, 1 | 3, 2 | 3, 3 | 3, 5 | 3, 6 => 1
        | 4, 4 | 4, 5 | 4, 6 | 4, 8 => 1
        | 5, 4 | 5, 5 | 5, 6 | 5, 7 => 1
        | 6, 4 | 6, 5 | 6, 6 => 1
        | 7, 4 | 7, 7 => 1
        | 8, 5 | 8, 8 => 1
        | _, _ => 0 := rfl

/-- Entry evaluation for `transferMatrixNat`. -/
@[simp, grind =] lemma transferMatrixNat_apply (i j : Fin 9) :
    transferMatrixNat i j =
      match (i : ℕ), (j : ℕ) with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 8 => 1
      | 1, 1 | 1, 3 | 1, 5 | 1, 6 => 1
      | 2, 2 | 2, 3 | 2, 5 | 2, 8 => 1
      | 3, 1 | 3, 2 | 3, 3 | 3, 5 | 3, 6 => 1
      | 4, 4 | 4, 5 | 4, 6 | 4, 8 => 1
      | 5, 4 | 5, 5 | 5, 6 | 5, 7 => 1
      | 6, 4 | 6, 5 | 6, 6 => 1
      | 7, 4 | 7, 7 => 1
      | 8, 5 | 8, 8 => 1
      | _, _ => 0 := rfl

/-- Every entry of `transferMatrixNat` is either $0$ or $1$. -/
lemma transferMatrixNat_entry_zero_or_one (i j : Fin 9) :
    transferMatrixNat i j = 0 ∨ transferMatrixNat i j = 1 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Rational-valued $9 \times 9$ transfer matrix for generating function computations. -/
@[expose] def transferMatrix : Matrix (Fin 9) (Fin 9) ℚ :=
  transferMatrixNat.map Nat.cast

/-- Definitional unfolding of `transferMatrix`. -/
lemma transferMatrix_def : transferMatrix = transferMatrixNat.map Nat.cast := rfl

/-- Entry evaluation for `transferMatrix`. -/
@[simp, grind =] lemma transferMatrix_apply (i j : Fin 9) :
    transferMatrix i j = (transferMatrixNat i j : ℚ) := rfl

/-- Decoding of each automaton state $s \in \mathrm{Fin}\,9$ into its $4$-entry column vector. -/
@[expose] def stateCol (s : Fin 9) : Fin 4 → Fin 2 :=
  match (s : ℕ) with
  | 0 => ![0, 0, 0, 0]
  | 1 => ![0, 1, 0, 0]
  | 2 => ![0, 0, 1, 0]
  | 3 => ![0, 1, 1, 0]
  | 4 => ![1, 0, 0, 0]
  | 5 => ![1, 1, 1, 0]
  | 6 => ![1, 1, 0, 0]
  | 7 => ![1, 0, 1, 0]
  | _ => ![1, 0, 1, 0]

/-- Definitional unfolding of `stateCol`. -/
lemma stateCol_def (s : Fin 9) :
    stateCol s =
      match (s : ℕ) with
      | 0 => ![0, 0, 0, 0]
      | 1 => ![0, 1, 0, 0]
      | 2 => ![0, 0, 1, 0]
      | 3 => ![0, 1, 1, 0]
      | 4 => ![1, 0, 0, 0]
      | 5 => ![1, 1, 1, 0]
      | 6 => ![1, 1, 0, 0]
      | 7 => ![1, 0, 1, 0]
      | _ => ![1, 0, 1, 0] := rfl

/-- Every state column has bottom entry $0$. -/
@[simp, grind =] lemma stateCol_bottom (s : Fin 9) : stateCol s 3 = 0 := by
  fin_cases s <;> decide

/-- Rectangular start states $\{0, 4, 6\}$ of the $9$-state automaton. -/
@[expose] def isStartState (s : Fin 9) : Prop := s = 0 ∨ s = 4 ∨ s = 6

/-- Definitional unfolding of `isStartState`. -/
lemma isStartState_def (s : Fin 9) : isStartState s ↔ s = 0 ∨ s = 4 ∨ s = 6 := Iff.rfl

/-- Logical characterization of `isStartState`. -/
@[simp, grind =] lemma isStartState_iff {s : Fin 9} :
    isStartState s ↔ s = 0 ∨ s = 4 ∨ s = 6 := Iff.rfl

/-- Decidability of `isStartState`. -/
instance instDecidablePredIsStartState : DecidablePred isStartState :=
  fun s ↦ inferInstanceAs (Decidable (s = 0 ∨ s = 4 ∨ s = 6))

/-- Green accepting states $\{6, 7, 8\}$ that accept words of any length parity (in particular
odd $n$). -/
@[expose] def isGreenState (s : Fin 9) : Prop := s = 6 ∨ s = 7 ∨ s = 8

/-- Definitional unfolding of `isGreenState`. -/
lemma isGreenState_def (s : Fin 9) : isGreenState s ↔ s = 6 ∨ s = 7 ∨ s = 8 := Iff.rfl

/-- Logical characterization of `isGreenState`. -/
@[simp, grind =] lemma isGreenState_iff {s : Fin 9} :
    isGreenState s ↔ s = 6 ∨ s = 7 ∨ s = 8 := Iff.rfl

/-- Decidability of `isGreenState`. -/
instance instDecidablePredIsGreenState : DecidablePred isGreenState :=
  fun s ↦ inferInstanceAs (Decidable (s = 6 ∨ s = 7 ∨ s = 8))

/-- Purple accepting states $\{0, 1, 2, 4, 5\}$ that accept only when $n$ is even. -/
@[expose] def isPurpleState (s : Fin 9) : Prop := s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5

/-- Definitional unfolding of `isPurpleState`. -/
lemma isPurpleState_def (s : Fin 9) :
    isPurpleState s ↔ s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5 := Iff.rfl

/-- Logical characterization of `isPurpleState`. -/
@[simp, grind =] lemma isPurpleState_iff {s : Fin 9} :
    isPurpleState s ↔ s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5 := Iff.rfl

/-- Decidability of `isPurpleState`. -/
instance instDecidablePredIsPurpleState : DecidablePred isPurpleState :=
  fun s ↦ inferInstanceAs (Decidable (s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5))

/-- States accepting when $n$ is even: the union of purple and green states (equivalently
$s \ne 3$). -/
@[expose] def isEvenAcceptState (s : Fin 9) : Prop := isPurpleState s ∨ isGreenState s

/-- Definitional unfolding of `isEvenAcceptState`. -/
lemma isEvenAcceptState_def (s : Fin 9) :
    isEvenAcceptState s ↔ isPurpleState s ∨ isGreenState s := Iff.rfl

/-- Logical characterization of `isEvenAcceptState`. -/
@[simp, grind =] lemma isEvenAcceptState_iff {s : Fin 9} :
    isEvenAcceptState s ↔ isPurpleState s ∨ isGreenState s := Iff.rfl

/-- Decidability of `isEvenAcceptState`. -/
instance instDecidablePredIsEvenAcceptState : DecidablePred isEvenAcceptState :=
  fun s ↦ inferInstanceAs (Decidable (isPurpleState s ∨ isGreenState s))

/-- Even-parity acceptance excludes solely state $3$. -/
lemma isEvenAcceptState_iff_ne_three (s : Fin 9) : isEvenAcceptState s ↔ s ≠ 3 := by
  fin_cases s <;> decide

/-- Number of accepted walks in the $9$-state finite state machine corresponding to $4 \times n$
stipulated Graham matrices. -/
@[expose] def fsmWalkCount : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let k := n / 2
    if Even (n + 1) then
      ∑ i ∈ ({0, 4, 6} : Finset (Fin 9)),
        ∑ j ∈ Finset.univ.filter (fun s : Fin 9 ↦ s ≠ 3), (transferMatrixNat ^ k) i j
    else
      ∑ i ∈ ({0, 4, 6} : Finset (Fin 9)),
        ∑ j ∈ ({6, 7, 8} : Finset (Fin 9)), (transferMatrixNat ^ k) i j

/-- Base value `fsmWalkCount 0 = 0`. -/
@[simp, grind =] lemma fsmWalkCount_zero : fsmWalkCount 0 = 0 := rfl

/-- Step formula for `fsmWalkCount (n + 1)`. -/
lemma fsmWalkCount_succ (n : ℕ) :
    fsmWalkCount (n + 1) =
      let k := n / 2
      if Even (n + 1) then
        ∑ i ∈ ({0, 4, 6} : Finset (Fin 9)),
          ∑ j ∈ Finset.univ.filter (fun s : Fin 9 ↦ s ≠ 3), (transferMatrixNat ^ k) i j
      else
        ∑ i ∈ ({0, 4, 6} : Finset (Fin 9)),
          ∑ j ∈ ({6, 7, 8} : Finset (Fin 9)), (transferMatrixNat ^ k) i j := rfl

end TransferAutomatonDefs

section GrammarProperties

/-- Start states correspond precisely to the three initial column vectors $(0,0,0,0)$,
$(1,0,0,0)$, and $(1,1,0,0)$. -/
theorem isStartState_iff_stateCol (s : Fin 9) :
    isStartState s ↔
      stateCol s = ![0, 0, 0, 0] ∨ stateCol s = ![1, 0, 0, 0] ∨ stateCol s = ![1, 1, 0, 0] := by
  fin_cases s <;> decide

/-- The four transition examples from column $(1, 1, 0, 0)$ (state $6$): self-loop to $(1, 1, 0, 0)$
is valid, step to $(0, 0, 1, 0)$ (state $2$) is invalid, and steps to $(1, 0, 0, 0)$ (state $4$)
and $(1, 1, 1, 0)$ (state $5$) are valid. -/
theorem state_six_example_transitions :
    transferMatrixNat 6 6 = 1 ∧ transferMatrixNat 6 2 = 0 ∧
      transferMatrixNat 6 4 = 1 ∧ transferMatrixNat 6 5 = 1 := by
  decide

/-- Full characterization of outgoing transitions from state $6$ ($(1, 1, 0, 0)$). -/
theorem transferMatrixNat_six_iff (s : Fin 9) :
    transferMatrixNat 6 s = 1 ↔
      stateCol s = ![1, 0, 0, 0] ∨ stateCol s = ![1, 1, 1, 0] ∨ stateCol s = ![1, 1, 0, 0] := by
  fin_cases s <;> decide

/-- Spawning transition $(1, 0, 0, 0) \to (1, 0, 1, 0)$ enters state $8$ ($1$'s disconnected,
$0$'s connected) rather than state $7$ ($1$'s connected, $0$'s disconnected), whereas
$(1, 1, 1, 0) \to (1, 0, 1, 0)$ enters state $7$. -/
theorem spawn_transition_properties :
    stateCol 7 = ![1, 0, 1, 0] ∧ stateCol 8 = ![1, 0, 1, 0] ∧ (7 : Fin 9) ≠ 8 ∧
      transferMatrixNat 4 8 = 1 ∧ transferMatrixNat 4 7 = 0 ∧
      transferMatrixNat 5 7 = 1 ∧ transferMatrixNat 5 8 = 0 := by
  decide

/-- A state column is fixed under vertical reversal and complement ($c_i = 1 - c_{3 - i}$) if and
only if the state is green ($\{6, 7, 8\}$), i.e., its column is $(1, 1, 0, 0)$ or $(1, 0, 1, 0)$. -/
theorem stateCol_complement_rev_iff_isGreenState (s : Fin 9) :
    (∀ i : Fin 4, stateCol s i = 1 - stateCol s i.rev) ↔ isGreenState s := by
  fin_cases s <;> decide

/-- Equivalence of green states with having column $(1, 1, 0, 0)$ or $(1, 0, 1, 0)$. -/
theorem isGreenState_iff_stateCol (s : Fin 9) :
    isGreenState s ↔ stateCol s = ![1, 1, 0, 0] ∨ stateCol s = ![1, 0, 1, 0] := by
  fin_cases s <;> decide

/-- State $3$ is the unique state decoding to $(0, 1, 1, 0)$ and is rejected for all parities. -/
theorem state_three_always_rejected :
    (∀ s : Fin 9, stateCol s = ![0, 1, 1, 0] ↔ s = 3) ∧
      ¬ isStartState 3 ∧ ¬ isGreenState 3 ∧ ¬ isPurpleState 3 ∧ ¬ isEvenAcceptState 3 := by
  refine ⟨fun s ↦ ?_, by decide, by decide, by decide, by decide⟩
  fin_cases s <;> decide

end GrammarProperties

section WalkCounting

/-- A walk `w : Fin (k + 1) → Fin 9` is a valid path in the transfer graph if every step has
entry $1$ in `transferMatrixNat`. -/
@[expose] def IsTransferWalk {k : ℕ} (w : Fin (k + 1) → Fin 9) : Prop :=
  ∀ t : Fin k, transferMatrixNat (w t.castSucc) (w t.succ) = 1

/-- Definitional unfolding of `IsTransferWalk`. -/
lemma isTransferWalk_def {k : ℕ} (w : Fin (k + 1) → Fin 9) :
    IsTransferWalk w ↔ ∀ t : Fin k, transferMatrixNat (w t.castSucc) (w t.succ) = 1 := Iff.rfl

/-- Decidability of `IsTransferWalk`. -/
instance instDecidablePredIsTransferWalk (k : ℕ) :
    DecidablePred (IsTransferWalk (k := k)) :=
  fun w ↦ inferInstanceAs (Decidable (∀ t : Fin k, transferMatrixNat (w t.castSucc) (w t.succ) = 1))

/-- A state sequence `w : Fin (n / 2 + 1) → Fin 9` is a valid accepting walk for width $n + 1$
if it starts in a rectangular start state, follows valid transitions of `transferMatrixNat`, and
ends in an accepting state for the parity of $n + 1$. -/
@[expose] def IsValidWalk (n : ℕ) (w : Fin (n / 2 + 1) → Fin 9) : Prop :=
  isStartState (w 0) ∧ IsTransferWalk w ∧
    if Even (n + 1) then isEvenAcceptState (w (Fin.last (n / 2)))
    else isGreenState (w (Fin.last (n / 2)))

/-- Definitional unfolding of `IsValidWalk`. -/
lemma isValidWalk_def (n : ℕ) (w : Fin (n / 2 + 1) → Fin 9) :
    IsValidWalk n w ↔
      isStartState (w 0) ∧ IsTransferWalk w ∧
        if Even (n + 1) then isEvenAcceptState (w (Fin.last (n / 2)))
        else isGreenState (w (Fin.last (n / 2))) := Iff.rfl

/-- Decidability of `IsValidWalk`. -/
instance instDecidablePredIsValidWalk (n : ℕ) : DecidablePred (IsValidWalk n) :=
  fun w ↦ inferInstanceAs (Decidable
    (isStartState (w 0) ∧ IsTransferWalk w ∧
      if Even (n + 1) then isEvenAcceptState (w (Fin.last (n / 2)))
      else isGreenState (w (Fin.last (n / 2)))))

private def appendState {k : ℕ} (w : Fin (k + 1) → Fin 9) (s : Fin 9) (t : Fin (k + 2)) : Fin 9 :=
  if h : (t : ℕ) < k + 1 then w ⟨t, h⟩ else s

private lemma appendState_castSucc {k : ℕ} (w : Fin (k + 1) → Fin 9) (s : Fin 9)
    (t : Fin (k + 1)) : appendState w s t.castSucc = w t := by
  simp [appendState, t.isLt]

private lemma appendState_last {k : ℕ} (w : Fin (k + 1) → Fin 9) (s : Fin 9) :
    appendState w s (Fin.last (k + 1)) = s := by
  simp [appendState]

private lemma matrixPow_eq_card_walks :
    ∀ (k : ℕ) (i j : Fin 9),
      (transferMatrixNat ^ k) i j =
        #(Finset.univ.filter fun w : Fin (k + 1) → Fin 9 ↦
          w 0 = i ∧ w (Fin.last k) = j ∧ IsTransferWalk w)
  | 0, i, j => by
    rw [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), Eq.comm, Finset.card_eq_one]
      refine ⟨fun _ ↦ i, ?_⟩
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ⟨h0, _, _⟩; funext t; fin_cases t; exact h0
      · rintro rfl; exact ⟨rfl, rfl, fun t ↦ Fin.elim0 t⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)), Eq.comm, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact hij (hw.1.symm.trans hw.2.1)
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    have hsplit : ∀ mid : Fin 9,
        (transferMatrixNat ^ k) i mid * transferMatrixNat mid j =
          #(Finset.univ.filter fun w : Fin (k + 2) → Fin 9 ↦
            w 0 = i ∧ w (Fin.last k).castSucc = mid ∧ w (Fin.last (k + 1)) = j ∧
              IsTransferWalk w) := by
      intro mid
      rw [matrixPow_eq_card_walks k i mid]
      rcases transferMatrixNat_entry_zero_or_one mid j with h0 | h1
      · rw [h0, mul_zero, Eq.comm, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hstep := hw.2.2.2 (Fin.last k)
        rw [hw.2.1, Fin.succ_last, hw.2.2.1, h0] at hstep
        omega
      · rw [h1, mul_one]
        refine Finset.card_bij (fun (w : Fin (k + 1) → Fin 9) _ ↦ appendState w j) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
          refine ⟨?_, ?_, appendState_last w j, fun t ↦ ?_⟩
          · rw [h0, appendState_castSucc]; exact hw.1
          · rw [appendState_castSucc]; exact hw.2.1
          · refine Fin.lastCases ?_ ?_ t
            · rw [Fin.succ_last, appendState_last, appendState_castSucc, hw.2.1]; exact h1
            · intro t₀
              have hsc : (t₀.castSucc.succ : Fin (k + 2)) = t₀.succ.castSucc := rfl
              rw [appendState_castSucc, hsc, appendState_castSucc]
              exact hw.2.2 t₀
        · intro w₁ _ w₂ _ heq
          funext t
          exact (appendState_castSucc w₁ j t).symm.trans
            ((congrFun heq t.castSucc).trans (appendState_castSucc w₂ j t))
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine ⟨fun t : Fin (k + 1) ↦ w t.castSucc, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
            exact ⟨by rw [← h0]; exact hw.1, hw.2.1, fun t ↦ hw.2.2.2 t.castSucc⟩
          · funext t
            refine Fin.lastCases ?_ ?_ t
            · rw [appendState_last, hw.2.2.1]
            · intro t₀
              exact appendState_castSucc (fun s : Fin (k + 1) ↦ w s.castSucc) j t₀
    simp_rw [hsplit]
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨_, h0, _, hlast, hwalk⟩
        exact ⟨h0, hlast, hwalk⟩
      · rintro ⟨h0, hlast, hwalk⟩
        exact ⟨w (Fin.last k).castSucc, h0, rfl, hlast, hwalk⟩
    · intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
      simp only [Finset.mem_filter] at hw1 hw2
      exact hne (hw1.2.2.1.symm.trans hw2.2.2.1)

/-- `fsmWalkCount (n + 1)` equals the cardinality of the `Finset` of valid automaton walks
`IsValidWalk n`. -/
theorem fsmWalkCount_succ_eq_card_validWalks (n : ℕ) :
    fsmWalkCount (n + 1) = #(Finset.univ.filter (IsValidWalk n)) := by
  rw [fsmWalkCount_succ]
  set k := n / 2
  let accSet : Finset (Fin 9) :=
    if Even (n + 1) then Finset.univ.filter (fun s : Fin 9 ↦ s ≠ 3) else {6, 7, 8}
  have hacc : ∀ s : Fin 9, s ∈ accSet ↔
      if Even (n + 1) then isEvenAcceptState s else isGreenState s := by
    intro s
    by_cases hev : Even (n + 1)
    · simp only [accSet, hev, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (isEvenAcceptState_iff_ne_three s).symm
    · simp [accSet, hev]
  have hstart : ∀ s : Fin 9, s ∈ ({0, 4, 6} : Finset (Fin 9)) ↔ isStartState s := by
    intro s; simp [isStartState_iff]
  have hinner : ∀ i ∈ ({0, 4, 6} : Finset (Fin 9)),
      ∑ j ∈ accSet, (transferMatrixNat ^ k) i j =
        #(Finset.univ.filter fun w : Fin (k + 1) → Fin 9 ↦
          w 0 = i ∧ w (Fin.last k) ∈ accSet ∧ IsTransferWalk w) := by
    intro i _
    simp_rw [matrixPow_eq_card_walks k i]
    rw [← Finset.card_biUnion]
    · congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun ⟨j, hj, h0, hlast, hwalk⟩ ↦ ⟨h0, hlast ▸ hj, hwalk⟩,
        fun ⟨h0, hlast, hwalk⟩ ↦ ⟨w (Fin.last k), hlast, h0, rfl, hwalk⟩⟩
    · intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
      simp only [Finset.mem_filter] at hw1 hw2
      exact hne (hw1.2.2.1.symm.trans hw2.2.2.1)
  have houter :
      ∑ i ∈ ({0, 4, 6} : Finset (Fin 9)),
        ∑ j ∈ accSet, (transferMatrixNat ^ k) i j =
          #(Finset.univ.filter (IsValidWalk n)) := by
    rw [Finset.sum_congr rfl hinner, ← Finset.card_biUnion]
    · congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        isValidWalk_def, hstart, hacc]
      exact ⟨fun ⟨i, hi, h0, hlast, hwalk⟩ ↦ ⟨h0 ▸ hi, hwalk, hlast⟩,
        fun ⟨h0, hwalk, hlast⟩ ↦ ⟨w 0, h0, rfl, hlast, hwalk⟩⟩
    · intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
      simp only [Finset.mem_filter] at hw1 hw2
      exact hne (hw1.2.1.symm.trans hw2.2.1)
  by_cases hev : Even (n + 1) <;> simpa [accSet, hev] using houter

end WalkCounting

section PlanarCrossing

private def IsLatticeStep (p p' : ℤ × ℤ) : Prop :=
  (p.1 = p'.1 ∧ (p.2 = p'.2 + 1 ∨ p'.2 = p.2 + 1)) ∨
    (p.2 = p'.2 ∧ (p.1 = p'.1 + 1 ∨ p'.1 = p.1 + 1))

private def IsLatticeChain : List (ℤ × ℤ) → Prop
  | [] | [_] => True
  | p :: p' :: rest => IsLatticeStep p p' ∧ IsLatticeChain (p' :: rest)

private def leftCross (e : (ℤ × ℤ) × (ℤ × ℤ)) (q : ℤ × ℤ) : Bool :=
  decide (e.1.1 = e.2.1 ∧ e.1.1 ≤ q.1 ∧
    ((e.1.2 = q.2 - 1 ∧ e.2.2 = q.2) ∨ (e.2.2 = q.2 - 1 ∧ e.1.2 = q.2)))

private def pathLeftCross : List (ℤ × ℤ) → ℤ × ℤ → Bool
  | [], _ | [_], _ => false
  | p :: p' :: rest, q => leftCross (p, p') q ^^ pathLeftCross (p' :: rest) q

private def chainLast : ℤ × ℤ → List (ℤ × ℤ) → ℤ × ℤ
  | x₀, [] => x₀
  | _, x₁ :: rest => chainLast x₁ rest

private lemma chainLast_append_cons (y : ℤ × ℤ) (tail : List (ℤ × ℤ)) :
    ∀ (pref : List (ℤ × ℤ)) (x₀ : ℤ × ℤ),
      chainLast x₀ (pref ++ y :: tail) = chainLast y tail
  | [], _ => rfl
  | z :: rest, _ => chainLast_append_cons y tail rest z

private lemma leftCross_step_horiz {p p' q : ℤ × ℤ} (hp : IsLatticeStep p p')
    (hq : q.1 + 1 ≠ p.1 ∨ (p.2 ≠ q.2 ∧ p'.2 ≠ q.2)) :
    leftCross (p, p') q = leftCross (p, p') (q.1 + 1, q.2) := by
  rcases p with ⟨px, py⟩; rcases p' with ⟨p'x, p'y⟩; rcases q with ⟨qx, qy⟩
  simp only [IsLatticeStep, leftCross, decide_eq_decide] at hp hq ⊢
  omega

private lemma bool_xor_eq_xor (a b c d : Bool)
    (h : ((a = true) ↔ (b = true)) ↔ ((c = true) ↔ (d = true))) :
    Bool.xor a b = Bool.xor c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private lemma leftCross_step_vert {p p' q : ℤ × ℤ} (hp : IsLatticeStep p p')
    (hpq : p ≠ q) (hp'q : p' ≠ q)
    (hpq' : p ≠ (q.1, q.2 + 1)) (hp'q' : p' ≠ (q.1, q.2 + 1)) :
    Bool.xor (leftCross (p, p') q) (leftCross (p, p') (q.1, q.2 + 1)) =
      Bool.xor (decide (p.1 ≤ q.1 ∧ p.2 = q.2)) (decide (p'.1 ≤ q.1 ∧ p'.2 = q.2)) := by
  rcases p with ⟨px, py⟩; rcases p' with ⟨p'x, p'y⟩; rcases q with ⟨qx, qy⟩
  have h1 : px ≠ qx ∨ py ≠ qy := by
    by_cases h : px = qx; · right; intro h'; exact hpq (Prod.ext h h')
    · exact Or.inl h
  have h2 : p'x ≠ qx ∨ p'y ≠ qy := by
    by_cases h : p'x = qx; · right; intro h'; exact hp'q (Prod.ext h h')
    · exact Or.inl h
  have h3 : px ≠ qx ∨ py ≠ qy + 1 := by
    by_cases h : px = qx; · right; intro h'; exact hpq' (Prod.ext h h')
    · exact Or.inl h
  have h4 : p'x ≠ qx ∨ p'y ≠ qy + 1 := by
    by_cases h : p'x = qx; · right; intro h'; exact hp'q' (Prod.ext h h')
    · exact Or.inl h
  apply bool_xor_eq_xor
  simp only [IsLatticeStep, leftCross, decide_eq_true_eq] at hp ⊢
  grind

private lemma pathLeftCross_closed_step {q q' : ℤ × ℤ} (hq : IsLatticeStep q q') :
    ∀ (pts : List (ℤ × ℤ)) (p₀ : ℤ × ℤ),
      IsLatticeChain (p₀ :: pts) →
      chainLast p₀ pts = p₀ →
      (∀ z ∈ p₀ :: pts, z ≠ q ∧ z ≠ q') →
      pathLeftCross (p₀ :: pts) q = pathLeftCross (p₀ :: pts) q' := by
  have hhoriz : ∀ (a : ℤ × ℤ) (pts : List (ℤ × ℤ)) (p₀ : ℤ × ℤ),
      IsLatticeChain (p₀ :: pts) →
      (∀ z ∈ p₀ :: pts, z ≠ a ∧ z ≠ (a.1 + 1, a.2)) →
      pathLeftCross (p₀ :: pts) a = pathLeftCross (p₀ :: pts) (a.1 + 1, a.2) := by
    intro a pts
    induction pts with
    | nil => intro _ _ _; rfl
    | cons p₁ rest ih =>
      intro p₀ ⟨hstep, hc'⟩ havoid
      have ha : p₀ ≠ (a.1 + 1, a.2) := (havoid p₀ List.mem_cons_self).2
      have ha' : p₁ ≠ (a.1 + 1, a.2) :=
        (havoid p₁ (List.mem_cons_of_mem p₀ List.mem_cons_self)).2
      have hlc : leftCross (p₀, p₁) a = leftCross (p₀, p₁) (a.1 + 1, a.2) := by
        apply leftCross_step_horiz hstep
        by_cases hpx : a.1 + 1 = p₀.1
        · right
          have hp₀y : p₀.2 ≠ a.2 := fun h ↦ ha (Prod.ext hpx.symm h)
          refine ⟨hp₀y, fun h ↦ ?_⟩
          have hx1 : a.1 + 1 = p₁.1 := by
            rcases p₀ with ⟨p₀x, p₀y⟩; rcases p₁ with ⟨p₁x, p₁y⟩
            simp only [IsLatticeStep] at hstep hpx hp₀y h ⊢
            rcases hstep with ⟨hx, _⟩ | ⟨hy, _⟩ <;> omega
          exact ha' (Prod.ext hx1.symm h)
        · exact Or.inl hpx
      simp only [pathLeftCross, hlc,
        ih p₁ hc' (fun z hz ↦ havoid z (List.mem_cons_of_mem p₀ hz))]
  have hvert : ∀ (a : ℤ × ℤ) (pts : List (ℤ × ℤ)) (p₀ : ℤ × ℤ),
      IsLatticeChain (p₀ :: pts) →
      chainLast p₀ pts = p₀ →
      (∀ z ∈ p₀ :: pts, z ≠ a ∧ z ≠ (a.1, a.2 + 1)) →
      pathLeftCross (p₀ :: pts) a = pathLeftCross (p₀ :: pts) (a.1, a.2 + 1) := by
    intro a pts p₀ hc hlast havoid
    let f : ℤ × ℤ → Bool := fun x ↦ decide (x.1 ≤ a.1 ∧ x.2 = a.2)
    have htele : ∀ (l : List (ℤ × ℤ)) (x₀ : ℤ × ℤ),
        IsLatticeChain (x₀ :: l) →
        (∀ z ∈ x₀ :: l, z ≠ a ∧ z ≠ (a.1, a.2 + 1)) →
        Bool.xor (pathLeftCross (x₀ :: l) a) (pathLeftCross (x₀ :: l) (a.1, a.2 + 1)) =
          Bool.xor (f x₀) (f (chainLast x₀ l)) := by
      intro l
      induction l with
      | nil => intro x₀ _ _; simp [pathLeftCross, chainLast]
      | cons x₁ rest ih =>
        intro x₀ ⟨hstep, hc'⟩ hav
        have hx₀ := hav x₀ List.mem_cons_self
        have hx₁ := hav x₁ (List.mem_cons_of_mem x₀ List.mem_cons_self)
        have h1 := leftCross_step_vert hstep hx₀.1 hx₁.1 hx₀.2 hx₁.2
        have h2 := ih x₁ hc' (fun z hz ↦ hav z (List.mem_cons_of_mem x₀ hz))
        simp only [pathLeftCross]
        change Bool.xor (Bool.xor (leftCross (x₀, x₁) a) (pathLeftCross (x₁ :: rest) a))
          (Bool.xor (leftCross (x₀, x₁) (a.1, a.2 + 1))
            (pathLeftCross (x₁ :: rest) (a.1, a.2 + 1))) = _
        rw [Bool.xor_assoc, ← Bool.xor_assoc (pathLeftCross (x₁ :: rest) a),
          Bool.xor_comm (pathLeftCross (x₁ :: rest) a), Bool.xor_assoc, ← Bool.xor_assoc,
          h1, h2]
        dsimp only [f]
        rw [Bool.xor_assoc, ← Bool.xor_assoc (decide (x₁.1 ≤ a.1 ∧ x₁.2 = a.2)),
          Bool.xor_self, Bool.false_xor]
        rfl
    have hres := htele pts p₀ hc havoid
    rw [hlast, Bool.xor_self] at hres
    cases hA : pathLeftCross (p₀ :: pts) a <;> cases hB : pathLeftCross (p₀ :: pts) (a.1, a.2 + 1)
    · rfl
    · rw [hA, hB] at hres; exact False.elim (Bool.noConfusion hres)
    · rw [hA, hB] at hres; exact False.elim (Bool.noConfusion hres)
    · rfl
  rcases hq with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
  · have hq' : q = (q'.1, q'.2 + 1) := Prod.ext hx (by omega)
    exact fun pts p₀ hc hlast havoid ↦
      (hq' ▸ hvert q' pts p₀ hc hlast (fun z hz ↦ ⟨(havoid z hz).2, hq' ▸ (havoid z hz).1⟩)).symm
  · have hq' : q' = (q.1, q.2 + 1) := Prod.ext hx.symm (by omega)
    exact fun pts p₀ hc hlast havoid ↦
      hq' ▸ hvert q pts p₀ hc hlast (fun z hz ↦ ⟨(havoid z hz).1, hq' ▸ (havoid z hz).2⟩)
  · have hq' : q = (q'.1 + 1, q'.2) := Prod.ext (by omega) hy
    exact fun pts p₀ hc _ havoid ↦
      (hq' ▸ hhoriz q' pts p₀ hc (fun z hz ↦ ⟨(havoid z hz).2, hq' ▸ (havoid z hz).1⟩)).symm
  · have hq' : q' = (q.1 + 1, q.2) := Prod.ext (by omega) hy.symm
    exact fun pts p₀ hc _ havoid ↦
      hq' ▸ hhoriz q pts p₀ hc (fun z hz ↦ ⟨(havoid z hz).1, hq' ▸ (havoid z hz).2⟩)

private lemma isLatticeStep_of_rectGridAdj {m n : ℕ} {u v : Fin m × Fin n}
    (h : (rectGridGraph m n).Adj u v) :
    IsLatticeStep ((u.1 : ℤ), (u.2 : ℤ)) ((v.1 : ℤ), (v.2 : ℤ)) := by
  rw [rectGridGraph_adj, rectGridDist_def] at h
  rcases (by omega :
      ((u.1 : ℕ) = (v.1 : ℕ) ∧ ((u.2 : ℕ) = (v.2 : ℕ) + 1 ∨ (v.2 : ℕ) = (u.2 : ℕ) + 1)) ∨
      ((u.2 : ℕ) = (v.2 : ℕ) ∧ ((u.1 : ℕ) = (v.1 : ℕ) + 1 ∨ (v.1 : ℕ) = (u.1 : ℕ) + 1))) with
    ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · exact Or.inl ⟨by dsimp only; exact_mod_cast h1, Or.inl (by dsimp only; exact_mod_cast h2)⟩
  · exact Or.inl ⟨by dsimp only; exact_mod_cast h1, Or.inr (by dsimp only; exact_mod_cast h2)⟩
  · exact Or.inr ⟨by dsimp only; exact_mod_cast h2, Or.inl (by dsimp only; exact_mod_cast h1)⟩
  · exact Or.inr ⟨by dsimp only; exact_mod_cast h2, Or.inr (by dsimp only; exact_mod_cast h1)⟩

private def walkSupportZ2 {m n : ℕ} {S : Finset (Fin m × Fin n)} :
    ∀ {u v : (S : Set (Fin m × Fin n))},
      ((rectGridGraph m n).induce (S : Set (Fin m × Fin n))).Walk u v → List (ℤ × ℤ)
  | u, _, .nil => [((u.1.1 : ℤ), (u.1.2 : ℤ))]
  | u, _, .cons _ w => ((u.1.1 : ℤ), (u.1.2 : ℤ)) :: walkSupportZ2 w

private lemma walkSupportZ2_props {m n : ℕ} {S : Finset (Fin m × Fin n)}
    {u v : (S : Set (Fin m × Fin n))}
    (w : ((rectGridGraph m n).induce (S : Set (Fin m × Fin n))).Walk u v) :
    ∃ (p₀ : ℤ × ℤ) (rest : List (ℤ × ℤ)),
      walkSupportZ2 w = p₀ :: rest ∧
      p₀ = ((u.1.1 : ℤ), (u.1.2 : ℤ)) ∧
      chainLast p₀ rest = ((v.1.1 : ℤ), (v.1.2 : ℤ)) ∧
      IsLatticeChain (p₀ :: rest) ∧
      ∀ z ∈ p₀ :: rest, ∃ x ∈ S, ((x.1 : ℤ), (x.2 : ℤ)) = z := by
  induction w with
  | @nil u =>
    refine ⟨((u.1.1 : ℤ), (u.1.2 : ℤ)), [], rfl, rfl, rfl, trivial, fun z hz ↦ ?_⟩
    rcases List.mem_singleton.mp hz with rfl
    exact ⟨u.1, u.2, rfl⟩
  | @cons a b c hadj q ih =>
    rcases ih with ⟨p₁, rest, hq, rfl, hlast, hc, hmem⟩
    have hstep := isLatticeStep_of_rectGridAdj hadj
    refine ⟨((a.1.1 : ℤ), (a.1.2 : ℤ)), ((b.1.1 : ℤ), (b.1.2 : ℤ)) :: rest,
      by simp [walkSupportZ2, hq], rfl, hlast, ⟨hstep, hc⟩, fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ⟨a.1, a.2, rfl⟩
    · exact hmem z hz'

private lemma split_at_chainLast :
    ∀ (x₀ : ℤ × ℤ) (l : List (ℤ × ℤ)), ∃ pref : List (ℤ × ℤ), x₀ :: l = pref ++ [chainLast x₀ l]
  | x₀, [] => ⟨[], rfl⟩
  | x₀, x₁ :: rest =>
    let ⟨pref, hp⟩ := split_at_chainLast x₁ rest
    ⟨x₀ :: pref, by simp only [List.cons_append]; exact congrArg (x₀ :: ·) hp⟩

private lemma pathLeftCross_append {p : ℤ × ℤ} :
    ∀ (l₁ l₂ : List (ℤ × ℤ)) (q : ℤ × ℤ),
      pathLeftCross (l₁ ++ p :: l₂) q =
        Bool.xor (pathLeftCross (l₁ ++ [p]) q) (pathLeftCross (p :: l₂) q)
  | [], _, _ => by simp [pathLeftCross]
  | [_], _, _ => by simp [pathLeftCross]
  | head :: y :: rest, l₂, q => by
    have ih := @pathLeftCross_append p (y :: rest) l₂ q
    change Bool.xor (leftCross (head, y) q) (pathLeftCross (y :: rest ++ p :: l₂) q) =
      Bool.xor (Bool.xor (leftCross (head, y) q) (pathLeftCross (y :: rest ++ [p]) q))
        (pathLeftCross (p :: l₂) q)
    rw [ih, Bool.xor_assoc]

private lemma isLatticeChain_append {p : ℤ × ℤ} :
    ∀ (l₁ l₂ : List (ℤ × ℤ)),
      IsLatticeChain (l₁ ++ [p]) → IsLatticeChain (p :: l₂) → IsLatticeChain (l₁ ++ p :: l₂)
  | [], _, _, h2 => h2
  | [_], _, h1, h2 => ⟨h1.1, h2⟩
  | _ :: y :: rest, l₂, h1, h2 => ⟨h1.1, isLatticeChain_append (y :: rest) l₂ h1.2 h2⟩

private lemma pathLeftCross_false_of_forall_fst_nonneg (q : ℤ × ℤ) (hq : q.1 < 0) :
    ∀ (l : List (ℤ × ℤ)), (∀ z ∈ l, (0 : ℤ) ≤ z.1) → pathLeftCross l q = false
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hl => by
    have ha := hl a List.mem_cons_self
    have hlc : leftCross (a, b) q = false := by
      simp only [leftCross, decide_eq_false_iff_not]; omega
    simp [pathLeftCross, hlc,
      pathLeftCross_false_of_forall_fst_nonneg q hq (b :: rest)
        (fun z hz ↦ hl z (List.mem_cons_of_mem a hz))]

private lemma pathLeftCross_false_of_forall_snd_ge (q : ℤ × ℤ) (hq : q.2 ≤ 0) :
    ∀ (l : List (ℤ × ℤ)), (∀ z ∈ l, (0 : ℤ) ≤ z.2) → pathLeftCross l q = false
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hl => by
    have ha := hl a List.mem_cons_self
    have hb := hl b (List.mem_cons_of_mem a List.mem_cons_self)
    have hlc : leftCross (a, b) q = false := by
      simp only [leftCross, decide_eq_false_iff_not]; omega
    simp [pathLeftCross, hlc,
      pathLeftCross_false_of_forall_snd_ge q hq (b :: rest)
        (fun z hz ↦ hl z (List.mem_cons_of_mem a hz))]

private lemma pathLeftCross_inv_walk (loop : List (ℤ × ℤ)) (p₀ : ℤ × ℤ)
    (hloop : IsLatticeChain (p₀ :: loop)) (hlast : chainLast p₀ loop = p₀) :
    ∀ (l : List (ℤ × ℤ)) (q₀ : ℤ × ℤ),
      IsLatticeChain (q₀ :: l) →
      (∀ z ∈ q₀ :: l, ∀ w ∈ p₀ :: loop, z ≠ w) →
      pathLeftCross (p₀ :: loop) q₀ = pathLeftCross (p₀ :: loop) (chainLast q₀ l)
  | [], _, _, _ => rfl
  | q₁ :: rest, q₀, ⟨hstep, hc'⟩, hav =>
    (pathLeftCross_closed_step hstep loop p₀ hloop hlast
      (fun w hw ↦ ⟨(hav q₀ List.mem_cons_self w hw).symm,
        (hav q₁ (List.mem_cons_of_mem q₀ List.mem_cons_self) w hw).symm⟩)).trans
      (pathLeftCross_inv_walk loop p₀ hloop hlast rest q₁ hc'
        (fun z hz ↦ hav z (List.mem_cons_of_mem q₀ hz)))

private lemma grid_no_crossing_top_bottom {n : ℕ} {S₀ S₁ : Finset (Fin 4 × Fin (n + 1))}
    (hdisj : Disjoint S₀ S₁)
    (h00 : (0, 0) ∈ S₀) (h30 : (3, 0) ∈ S₀)
    {r : Fin 4} (hr1 : (r : ℕ) = 1 ∨ (r : ℕ) = 2)
    (hr0 : (r, 0) ∈ S₁) (h0n : (0, Fin.last n) ∈ S₁) :
    ¬ (((rectGridGraph 4 (n + 1)).induce (S₀ : Set _)).Connected ∧
       ((rectGridGraph 4 (n + 1)).induce (S₁ : Set _)).Connected) := by
  rintro ⟨hconn0, hconn1⟩
  obtain ⟨w₀⟩ := hconn0 ⟨(0, 0), h00⟩ ⟨(3, 0), h30⟩
  obtain ⟨w₁⟩ := hconn1 ⟨(r, 0), hr0⟩ ⟨(0, Fin.last n), h0n⟩
  obtain ⟨p₀, rest₀, _, hp₀, hlast₀, hc₀, hmem₀⟩ := walkSupportZ2_props w₀
  obtain ⟨q₀, rest₁, _, hq₀, hlast₁, hc₁, hmem₁⟩ := walkSupportZ2_props w₁
  have hp₀' : p₀ = (0, 0) := by simpa using hp₀
  have hlast₀' : chainLast p₀ rest₀ = (3, 0) := by simpa using hlast₀
  have hq₀' : q₀ = ((r : ℤ), 0) := by simpa using hq₀
  have hlast₁' : chainLast q₀ rest₁ = (0, (n : ℤ)) := by simpa using hlast₁
  subst hp₀' hq₀'
  obtain ⟨pref, hpref⟩ := split_at_chainLast (0, 0) rest₀
  rw [hlast₀'] at hpref
  let tailPts : List (ℤ × ℤ) := [(3, -1), (2, -1), (1, -1), (0, -1), (0, 0)]
  let loop : List (ℤ × ℤ) := ((0, 0) :: rest₀) ++ tailPts
  have hjoin : loop = pref ++ (3, 0) :: tailPts := by
    simp only [loop, hpref, List.append_assoc, List.singleton_append]
  have hloop_chain : IsLatticeChain loop := by
    rw [hjoin]
    refine isLatticeChain_append pref tailPts (hpref ▸ hc₀) ?_
    simp [tailPts, IsLatticeChain, IsLatticeStep]
  have hloop_last : chainLast (0, 0) (rest₀ ++ tailPts) = (0, 0) := by
    change chainLast (0, 0) loop = (0, 0)
    rw [hjoin, chainLast_append_cons]
    rfl
  have hmem_loop : ∀ z ∈ loop,
      (∃ x ∈ S₀, ((x.1 : ℤ), (x.2 : ℤ)) = z) ∨
        z ∈ ([(3, -1), (2, -1), (1, -1), (0, -1)] : List (ℤ × ℤ)) := by
    intro z hz
    rcases List.mem_append.mp hz with hz1 | hz2
    · exact Or.inl (hmem₀ z hz1)
    · simp only [tailPts, List.mem_cons, List.not_mem_nil, or_false] at hz2
      rcases hz2 with rfl | rfl | rfl | rfl | rfl <;> simp [h00]
  have havoid_S₁ : ∀ x ∈ S₁, ∀ z ∈ loop, ((x.1 : ℤ), (x.2 : ℤ)) ≠ z := by
    intro x hx z hz heq
    rcases hmem_loop z hz with ⟨y, hy, hyz⟩ | hneg
    · have hxy : x = y := Prod.ext (Fin.ext (by
          have := congrArg Prod.fst (heq.trans hyz.symm); omega))
        (Fin.ext (by have := congrArg Prod.snd (heq.trans hyz.symm); omega))
      exact Finset.disjoint_left.mp hdisj hy (hxy ▸ hx)
    · have hsnd : (x.2 : ℤ) ≥ 0 := Int.natCast_nonneg _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
      rcases hneg with rfl | rfl | rfl | rfl <;>
        (simp only [Prod.mk.injEq] at heq; omega)
  have hstart_end : pathLeftCross loop (((r : ℤ), 0)) =
      pathLeftCross loop ((0, (n : ℤ))) := by
    rw [← hlast₁']
    refine pathLeftCross_inv_walk (rest₀ ++ tailPts) (0, 0) hloop_chain hloop_last
      rest₁ ((r : ℤ), 0) hc₁ fun z hz w hw ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hmem₁ z hz
    exact havoid_S₁ x hx w hw
  have hout : pathLeftCross loop (0, (n : ℤ)) = pathLeftCross loop (-1, (n : ℤ)) := by
    have hstep : IsLatticeStep (0, (n : ℤ)) (-1, (n : ℤ)) := Or.inr ⟨rfl, Or.inl (by omega)⟩
    refine pathLeftCross_closed_step hstep
      (rest₀ ++ tailPts) (0, 0) hloop_chain hloop_last fun w hw ↦ ⟨?_, ?_⟩
    · exact (havoid_S₁ (0, Fin.last n) h0n w hw).symm
    · intro heq
      rcases hmem_loop w hw with ⟨y, _, rfl⟩ | hneg
      · have hfst : (y.1 : ℤ) ≥ 0 := Int.natCast_nonneg _
        simp only [Prod.mk.injEq] at heq; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
        rcases hneg with rfl | rfl | rfl | rfl <;> cases heq
  have hneg1 : pathLeftCross loop (-1, (n : ℤ)) = false := by
    refine pathLeftCross_false_of_forall_fst_nonneg (-1, (n : ℤ)) (by omega) loop fun z hz ↦ ?_
    rcases hmem_loop z hz with ⟨y, _, rfl⟩ | hneg
    · exact Int.natCast_nonneg _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
      rcases hneg with rfl | rfl | rfl | rfl <;> decide
  have hpos1 : pathLeftCross loop ((r : ℤ), 0) = true := by
    rw [hjoin, pathLeftCross_append]
    have hfront : pathLeftCross (pref ++ [(3, 0)]) ((r : ℤ), 0) = false := by
      refine pathLeftCross_false_of_forall_snd_ge ((r : ℤ), 0) le_rfl _ fun z hz ↦ ?_
      obtain ⟨y, _, rfl⟩ := hmem₀ z (hpref ▸ hz)
      exact Int.natCast_nonneg _
    have hback : pathLeftCross ((3, 0) :: tailPts) ((r : ℤ), 0) = true := by
      rcases hr1 with hr | hr <;> simp [tailPts, pathLeftCross, leftCross, hr]
    rw [hfront, hback]
    rfl
  rw [hpos1, hout, hneg1] at hstart_end
  exact Bool.noConfusion hstart_end

private lemma grid_no_crossing_interleaved_col0 {n : ℕ} {S₀ S₁ : Finset (Fin 4 × Fin (n + 1))}
    (hdisj : Disjoint S₀ S₁)
    (h00 : (0, 0) ∈ S₁) (h20 : (2, 0) ∈ S₁)
    (h10 : (1, 0) ∈ S₀) (h30 : (3, 0) ∈ S₀) :
    ¬ (((rectGridGraph 4 (n + 1)).induce (S₀ : Set _)).Connected ∧
       ((rectGridGraph 4 (n + 1)).induce (S₁ : Set _)).Connected) := by
  rintro ⟨hconn0, hconn1⟩
  obtain ⟨w₁⟩ := hconn1 ⟨(0, 0), h00⟩ ⟨(2, 0), h20⟩
  obtain ⟨w₀⟩ := hconn0 ⟨(1, 0), h10⟩ ⟨(3, 0), h30⟩
  obtain ⟨p₀, rest₁, _, hp₀, hlast₁, hc₁, hmem₁⟩ := walkSupportZ2_props w₁
  obtain ⟨q₀, rest₀', _, hq₀, hlast₀, hc₀, hmem₀⟩ := walkSupportZ2_props w₀
  have hp₀' : p₀ = (0, 0) := by simpa using hp₀
  have hlast₁' : chainLast p₀ rest₁ = (2, 0) := by simpa using hlast₁
  have hq₀' : q₀ = (1, 0) := by simpa using hq₀
  have hlast₀' : chainLast q₀ rest₀' = (3, 0) := by simpa using hlast₀
  subst hp₀' hq₀'
  obtain ⟨pref, hpref⟩ := split_at_chainLast (0, 0) rest₁
  rw [hlast₁'] at hpref
  let tailPts : List (ℤ × ℤ) := [(2, -1), (1, -1), (0, -1), (0, 0)]
  let loop : List (ℤ × ℤ) := ((0, 0) :: rest₁) ++ tailPts
  have hjoin : loop = pref ++ (2, 0) :: tailPts := by
    simp only [loop, hpref, List.append_assoc, List.singleton_append]
  have hloop_chain : IsLatticeChain loop := by
    rw [hjoin]
    refine isLatticeChain_append pref tailPts (hpref ▸ hc₁) ?_
    simp [tailPts, IsLatticeChain, IsLatticeStep]
  have hloop_last : chainLast (0, 0) (rest₁ ++ tailPts) = (0, 0) := by
    change chainLast (0, 0) loop = (0, 0)
    rw [hjoin, chainLast_append_cons]
    rfl
  have hmem_loop : ∀ z ∈ loop,
      (∃ x ∈ S₁, ((x.1 : ℤ), (x.2 : ℤ)) = z) ∨
        z ∈ ([(2, -1), (1, -1), (0, -1)] : List (ℤ × ℤ)) := by
    intro z hz
    rcases List.mem_append.mp hz with hz1 | hz2
    · exact Or.inl (hmem₁ z hz1)
    · simp only [tailPts, List.mem_cons, List.not_mem_nil, or_false] at hz2
      rcases hz2 with rfl | rfl | rfl | rfl <;> simp [h00]
  have havoid_S₀ : ∀ x ∈ S₀, ∀ z ∈ loop, ((x.1 : ℤ), (x.2 : ℤ)) ≠ z := by
    intro x hx z hz heq
    rcases hmem_loop z hz with ⟨y, hy, hyz⟩ | hneg
    · have hxy : x = y := Prod.ext (Fin.ext (by
          have := congrArg Prod.fst (heq.trans hyz.symm); omega))
        (Fin.ext (by have := congrArg Prod.snd (heq.trans hyz.symm); omega))
      exact Finset.disjoint_left.mp hdisj (hxy ▸ hx) hy
    · have hsnd : (x.2 : ℤ) ≥ 0 := Int.natCast_nonneg _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
      rcases hneg with rfl | rfl | rfl <;>
        (simp only [Prod.mk.injEq] at heq; omega)
  have hstart_end : pathLeftCross loop (1, 0) = pathLeftCross loop (3, 0) := by
    rw [← hlast₀']
    refine pathLeftCross_inv_walk (rest₁ ++ tailPts) (0, 0) hloop_chain hloop_last
      rest₀' (1, 0) hc₀ fun z hz w hw ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hmem₀ z hz
    exact havoid_S₀ x hx w hw
  have hout1 : pathLeftCross loop (3, 0) = pathLeftCross loop (3, -1) := by
    have hstep : IsLatticeStep (3, 0) (3, -1) := Or.inl ⟨rfl, Or.inl (by omega)⟩
    refine pathLeftCross_closed_step hstep
      (rest₁ ++ tailPts) (0, 0) hloop_chain hloop_last fun w hw ↦ ⟨?_, ?_⟩
    · exact (havoid_S₀ (3, 0) h30 w hw).symm
    · intro heq
      rcases hmem_loop w hw with ⟨y, _, rfl⟩ | hneg
      · have hsnd : (y.2 : ℤ) ≥ 0 := Int.natCast_nonneg _
        simp only [Prod.mk.injEq] at heq; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
        rcases hneg with rfl | rfl | rfl <;> cases heq
  have hout2 : pathLeftCross loop (3, -1) = pathLeftCross loop (3, -2) := by
    have hstep : IsLatticeStep (3, -1) (3, -2) := Or.inl ⟨rfl, Or.inl (by omega)⟩
    refine pathLeftCross_closed_step hstep
      (rest₁ ++ tailPts) (0, 0) hloop_chain hloop_last fun w hw ↦ ⟨?_, ?_⟩
    · intro heq
      rcases hmem_loop w hw with ⟨y, _, rfl⟩ | hneg
      · have hsnd : (y.2 : ℤ) ≥ 0 := Int.natCast_nonneg _
        simp only [Prod.mk.injEq] at heq; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
        rcases hneg with rfl | rfl | rfl <;> cases heq
    · intro heq
      rcases hmem_loop w hw with ⟨y, _, rfl⟩ | hneg
      · have hsnd : (y.2 : ℤ) ≥ 0 := Int.natCast_nonneg _
        simp only [Prod.mk.injEq] at heq; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
        rcases hneg with rfl | rfl | rfl <;> cases heq
  have houtside : pathLeftCross loop (3, -2) = false := by
    have hall : ∀ (l : List (ℤ × ℤ)), (∀ z ∈ l, (-1 : ℤ) ≤ z.2) →
        pathLeftCross l (3, -2) = false := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a l ih =>
        intro hl
        cases l with
        | nil => rfl
        | cons b l' =>
          have ha := hl a List.mem_cons_self
          have hb := hl b (List.mem_cons_of_mem a List.mem_cons_self)
          have hlc : leftCross (a, b) (3, -2) = false := by
            simp only [leftCross, decide_eq_false_iff_not]; omega
          simp [pathLeftCross, hlc, ih (fun z hz ↦ hl z (List.mem_cons_of_mem a hz))]
    refine hall loop fun z hz ↦ ?_
    rcases hmem_loop z hz with ⟨y, _, rfl⟩ | hneg
    · have := Int.natCast_nonneg (y.2 : ℕ); omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
      rcases hneg with rfl | rfl | rfl <;> decide
  have hpos1 : pathLeftCross loop (1, 0) = true := by
    rw [hjoin, pathLeftCross_append]
    have hfront : pathLeftCross (pref ++ [(2, 0)]) (1, 0) = false := by
      refine pathLeftCross_false_of_forall_snd_ge (1, 0) le_rfl _ fun z hz ↦ ?_
      obtain ⟨y, _, rfl⟩ := hmem₁ z (hpref ▸ hz)
      exact Int.natCast_nonneg _
    have hback : pathLeftCross ((2, 0) :: tailPts) (1, 0) = true := by
      simp [tailPts, pathLeftCross, leftCross]
    rw [hfront, hback]
    rfl
  rw [hpos1, hout1, hout2, houtside] at hstart_end
  exact Bool.noConfusion hstart_end

private lemma fin2_val_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma stipulatedGraham_col0_start {n : ℕ} {M : Matrix (Fin 4) (Fin (n + 1)) (Fin 2)}
    (hM : IsStipulatedGrahamMatrix M) :
    (fun i : Fin 4 ↦ M i 0) = ![0, 0, 0, 0] ∨
      (fun i : Fin 4 ↦ M i 0) = ![1, 0, 0, 0] ∨
      (fun i : Fin 4 ↦ M i 0) = ![1, 1, 0, 0] := by
  obtain ⟨⟨hcs, hconn0, hconn1⟩, hbot, hmaj⟩ := hM
  have hm30 : M 3 0 = 0 := hbot 0 (by simp)
  have hm0n : M 0 (Fin.last n) = 1 := by
    have h := hcs 0 (Fin.last n)
    have hrev3 : (0 : Fin 4).rev = 3 := rfl
    have hrevn : (Fin.last n).rev = 0 := by ext; simp
    rw [hrev3, hrevn, hm30] at h
    simpa using h
  have hdisj := disjoint_zeroCells_oneCells M
  rcases fin2_val_cases (M 0 0) with h0 | h0 <;>
    rcases fin2_val_cases (M 1 0) with h1 | h1 <;>
    rcases fin2_val_cases (M 2 0) with h2 | h2
  · left; ext i; fin_cases i <;> simp [h0, h1, h2, hm30]
  · exfalso
    exact grid_no_crossing_top_bottom hdisj (mem_zeroCells.mpr h0) (mem_zeroCells.mpr hm30)
      (r := 2) (Or.inr rfl) (mem_oneCells.mpr h2) (mem_oneCells.mpr hm0n) ⟨hconn0, hconn1⟩
  · exfalso
    exact grid_no_crossing_top_bottom hdisj (mem_zeroCells.mpr h0) (mem_zeroCells.mpr hm30)
      (r := 1) (Or.inl rfl) (mem_oneCells.mpr h1) (mem_oneCells.mpr hm0n) ⟨hconn0, hconn1⟩
  · exfalso
    exact grid_no_crossing_top_bottom hdisj (mem_zeroCells.mpr h0) (mem_zeroCells.mpr hm30)
      (r := 1) (Or.inl rfl) (mem_oneCells.mpr h1) (mem_oneCells.mpr hm0n) ⟨hconn0, hconn1⟩
  · right; left; ext i; fin_cases i <;> simp [h0, h1, h2, hm30]
  · exfalso
    exact grid_no_crossing_interleaved_col0 hdisj (mem_oneCells.mpr h0) (mem_oneCells.mpr h2)
      (mem_zeroCells.mpr h1) (mem_zeroCells.mpr hm30) ⟨hconn0, hconn1⟩
  · right; right; ext i; fin_cases i <;> simp [h0, h1, h2, hm30]
  · exfalso
    have hcount := hmaj 0 rfl
    have h1_card : #(Finset.univ.filter fun i : Fin 4 ↦ M i 0 = 1) = 3 := by
      have : (Finset.univ.filter fun i : Fin 4 ↦ M i 0 = 1) = {0, 1, 2} := by
        ext i; fin_cases i <;> simp [h0, h1, h2, hm30]
      rw [this]; decide
    have h0_card : #(Finset.univ.filter fun i : Fin 4 ↦ M i 0 = 0) = 1 := by
      have : (Finset.univ.filter fun i : Fin 4 ↦ M i 0 = 0) = {3} := by
        ext i; fin_cases i <;> simp [h0, h1, h2, hm30]
      rw [this]; decide
    omega

end PlanarCrossing

end Papers.arxiv_2510_16153
