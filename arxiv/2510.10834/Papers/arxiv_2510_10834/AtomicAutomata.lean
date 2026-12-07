module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "The Tribonacci constant
   and finite automata", arXiv:2510.10834 (v2), https://arxiv.org/abs/2510.10834v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10834.TribonacciAutomata

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Atomic Tribonacci Relation Automata ($=$, $0$, $1$, and $V'$)

This module constructs explicit finite-state DFAs over canonical `Bool`-track alphabets for the
atomic relations used in Sections 3–5 of Jeffrey Shallit, *The Tribonacci constant and finite
automata* (`arXiv:2510.10834v2`):

1. **Equality $x = y$** (`rawTribEqDFA`, `tribEqDFA`, `isTribonacciRecognizable_eq`),
2. **Constants $x = 0$ and $x = 1$** (`rawTribZeroDFA`, `tribZeroDFA`,
   `isTribonacciRecognizable_zero`, `rawTribOneDFA`, `tribOneDFA`, `isTribonacciRecognizable_one`),
3. **Smallest Tribonacci summand $V'(x) = y$** (`rawTribVpDFA`, `tribVpDFA`,
   `isTribonacciRecognizable_tribValuation`).

## Source correspondence

* `trib2.tex`, Section 3 (lines 134–159) and Section 5
  (lines 284–304, `arXiv:2510.10834v2`).
-/

public section

namespace Papers.arxiv_2510_10834

/-! ### 1. Equality DFA (`tribEqDFA`) -/

/-- Raw 2-state DFA checking digitwise equality of two tracks over `Fin 2 → Bool`. -/
def rawTribEqDFA : DFA (Fin 2 → Bool) Bool where
  step q a := q && (a 0 == a 1)
  start := true
  accept := {true}

private lemma rawTribEqDFA_evalFrom_false (w : List (Fin 2 → Bool)) :
    rawTribEqDFA.evalFrom false w = false := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    have hstep : rawTribEqDFA.step false a = false := rfl
    simpa [DFA.evalFrom_cons, hstep] using ih

private lemma rawTribEqDFA_evalFrom_true_iff (w : List (Fin 2 → Bool)) :
    rawTribEqDFA.evalFrom true w = true ↔ w.map (· 0) = w.map (· 1) := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [DFA.evalFrom_cons, List.map_cons, List.map_cons, List.cons.injEq]
    by_cases h : a 0 = a 1
    · have hstep : rawTribEqDFA.step true a = true := by simp [rawTribEqDFA, h]
      simp [hstep, h, ih]
    · have hstep : rawTribEqDFA.step true a = false := by simp [rawTribEqDFA, h]
      simp [hstep, h, rawTribEqDFA_evalFrom_false]

/-- Explicit DFA recognizing `tribTupleLanguage {v : Fin 2 → ℕ | v 0 = v 1}`. -/
def tribEqDFA : DFA (Fin 2 → Bool) (Bool × (Fin 2 → Fin 4)) :=
  rawTribEqDFA.prodInter (tribTupleValidDFA 2)

/-- `tribEqDFA` accepts precisely the componentwise valid 2-track words whose evaluated components
are equal. -/
@[simp]
theorem tribEqDFA_accepts :
    tribEqDFA.accepts = tribTupleLanguage {v : Fin 2 → ℕ | v 0 = v 1} := by
  ext w
  rw [tribEqDFA, DFA.mem_prodInter_accepts_iff, tribTupleValidDFA_accepts,
    mem_tribTupleLanguage_iff]
  change (rawTribEqDFA.evalFrom true w = true) ∧ IsTribTupleValid w ↔
    IsTribTupleValid w ∧ evalTribTuple w 0 = evalTribTuple w 1
  rw [rawTribEqDFA_evalFrom_true_iff]
  constructor
  · rintro ⟨heq, hval⟩
    exact ⟨hval, by simp [evalTribTuple_apply, heq]⟩
  · rintro ⟨hval, heval⟩
    rw [evalTribTuple_apply, evalTribTuple_apply] at heval
    refine ⟨?_, hval⟩
    exact eq_of_isTribValid_of_evalTribWord_eq
      (isTribTupleValid_iff.mp hval 0) (isTribTupleValid_iff.mp hval 1) (by simp) heval

/-- The equality relation $\{(x, y) \in \mathbb{N}^2 \mid x = y\}$ is Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_eq :
    IsTribonacciRecognizable {v : Fin 2 → ℕ | v 0 = v 1} := by
  rw [isTribonacciRecognizable_def]
  exact ⟨Bool × (Fin 2 → Fin 4), inferInstance, tribEqDFA, tribEqDFA_accepts⟩

/-! ### 2. Constant DFAs for $0$ and $1$ (`tribZeroDFA`, `tribOneDFA`) -/

/-- Raw 2-state DFA checking that a 1-track word consists entirely of `false` (`0`) bits. -/
def rawTribZeroDFA : DFA (Fin 1 → Bool) Bool where
  step q a := q && !(a 0)
  start := true
  accept := {true}

private lemma rawTribZeroDFA_evalFrom_false (w : List (Fin 1 → Bool)) :
    rawTribZeroDFA.evalFrom false w = false := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    have hstep : rawTribZeroDFA.step false a = false := rfl
    simpa [DFA.evalFrom_cons, hstep] using ih

private lemma rawTribZeroDFA_evalFrom_true_iff (w : List (Fin 1 → Bool)) :
    rawTribZeroDFA.evalFrom true w = true ↔ evalTribTuple w 0 = 0 := by
  induction w with
  | nil => simp [evalTribTuple_apply, evalTribWord_def, List.tribVal_nil]
  | cons a u ih =>
    rw [DFA.evalFrom_cons, evalTribTuple_apply, evalTribWord_def, List.map_cons, List.tribVal_cons,
      List.length_map]
    cases h0 : a 0
    · have hstep : rawTribZeroDFA.step true a = true := by simp [rawTribZeroDFA, h0]
      rw [hstep, ih]
      simp [evalTribTuple_apply, evalTribWord_def]
    · have hstep : rawTribZeroDFA.step true a = false := by simp [rawTribZeroDFA, h0]
      rw [hstep, rawTribZeroDFA_evalFrom_false]
      have hpos : 0 < Nat.trib (u.length + 2) := Nat.trib_pos (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      omega

/-- Explicit DFA recognizing `tribTupleLanguage {v : Fin 1 → ℕ | v 0 = 0}`. -/
def tribZeroDFA : DFA (Fin 1 → Bool) (Bool × (Fin 1 → Fin 4)) :=
  rawTribZeroDFA.prodInter (tribTupleValidDFA 1)

/-- `tribZeroDFA` accepts precisely the valid 1-track representations of $0$. -/
@[simp]
theorem tribZeroDFA_accepts :
    tribZeroDFA.accepts = tribTupleLanguage {v : Fin 1 → ℕ | v 0 = 0} := by
  ext w
  rw [tribZeroDFA, DFA.mem_prodInter_accepts_iff, tribTupleValidDFA_accepts,
    mem_tribTupleLanguage_iff]
  change (rawTribZeroDFA.evalFrom true w = true) ∧ IsTribTupleValid w ↔
    IsTribTupleValid w ∧ evalTribTuple w 0 = 0
  rw [rawTribZeroDFA_evalFrom_true_iff, and_comm]

/-- The singleton $\{0\} \subseteq \mathbb{N}^1$ is Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_zero :
    IsTribonacciRecognizable {v : Fin 1 → ℕ | v 0 = 0} := by
  rw [isTribonacciRecognizable_def]
  exact ⟨Bool × (Fin 1 → Fin 4), inferInstance, tribZeroDFA, tribZeroDFA_accepts⟩

/-- Raw 3-state DFA recognizing the pattern $0^* 1$ of binary words evaluating to $1$. -/
def rawTribOneDFA : DFA (Fin 1 → Bool) (Fin 3) where
  step q a :=
    if q = 0 then
      if a 0 then 1 else 0
    else
      2
  start := 0
  accept := {1}

private lemma rawTribOneDFA_evalFrom_two (w : List (Fin 1 → Bool)) :
    rawTribOneDFA.evalFrom 2 w = 2 := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    have hstep : rawTribOneDFA.step 2 a = 2 := rfl
    simpa [DFA.evalFrom_cons, hstep] using ih

private lemma rawTribOneDFA_evalFrom_one_iff (w : List (Fin 1 → Bool)) :
    rawTribOneDFA.evalFrom 1 w = 1 ↔ w = [] := by
  cases w with
  | nil => simp
  | cons a u =>
    have hstep : rawTribOneDFA.step 1 a = 2 := rfl
    simp [DFA.evalFrom_cons, hstep, rawTribOneDFA_evalFrom_two]

private lemma rawTribOneDFA_evalFrom_zero_iff (w : List (Fin 1 → Bool)) :
    rawTribOneDFA.evalFrom 0 w = 1 ↔ evalTribTuple w 0 = 1 := by
  induction w with
  | nil =>
    simp [evalTribTuple_apply, evalTribWord_def, List.tribVal_nil]
  | cons a u ih =>
    rw [DFA.evalFrom_cons, evalTribTuple_apply, evalTribWord_def, List.map_cons, List.tribVal_cons,
      List.length_map]
    cases h0 : a 0
    · have hstep : rawTribOneDFA.step 0 a = 0 := by simp [rawTribOneDFA, h0]
      rw [hstep, ih]
      simp [evalTribTuple_apply, evalTribWord_def]
    · have hstep : rawTribOneDFA.step 0 a = 1 := by simp [rawTribOneDFA, h0]
      rw [hstep, rawTribOneDFA_evalFrom_one_iff]
      cases u with
      | nil => simp [List.tribVal_nil]
      | cons b u' =>
        have hge : 2 ≤ Nat.trib (u'.length + 1 + 2) := by
          have := Nat.trib_mono (a := 3) (b := u'.length + 3) (by omega)
          simpa using this
        simp only [List.length_cons, ↓reduceIte, reduceCtorEq, false_iff]
        omega

/-- Explicit DFA recognizing `tribTupleLanguage {v : Fin 1 → ℕ | v 0 = 1}`. -/
def tribOneDFA : DFA (Fin 1 → Bool) (Fin 3 × (Fin 1 → Fin 4)) :=
  rawTribOneDFA.prodInter (tribTupleValidDFA 1)

/-- `tribOneDFA` accepts precisely the valid 1-track representations of $1$. -/
@[simp]
theorem tribOneDFA_accepts :
    tribOneDFA.accepts = tribTupleLanguage {v : Fin 1 → ℕ | v 0 = 1} := by
  ext w
  rw [tribOneDFA, DFA.mem_prodInter_accepts_iff, tribTupleValidDFA_accepts,
    mem_tribTupleLanguage_iff]
  change (rawTribOneDFA.evalFrom 0 w = 1) ∧ IsTribTupleValid w ↔
    IsTribTupleValid w ∧ evalTribTuple w 0 = 1
  rw [rawTribOneDFA_evalFrom_zero_iff, and_comm]

/-- The singleton $\{1\} \subseteq \mathbb{N}^1$ is Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_one :
    IsTribonacciRecognizable {v : Fin 1 → ℕ | v 0 = 1} := by
  rw [isTribonacciRecognizable_def]
  exact ⟨Fin 3 × (Fin 1 → Fin 4), inferInstance, tribOneDFA, tribOneDFA_accepts⟩

/-! ### 3. Smallest Tribonacci Summand Valuation DFA (`tribVpDFA`) -/

/-- Raw 4-state DFA checking that the second track singles out the least significant `true` (`1`)
of the first track (or is all `false`s if the first track is all `false`s). -/
def rawTribVpDFA : DFA (Fin 2 → Bool) (Fin 4) where
  step q a :=
    if q = 0 then
      if !a 0 && !a 1 then 0
      else if a 0 && !a 1 then 1
      else if a 0 && a 1 then 2
      else 3
    else if q = 1 then
      if !a 1 then 1
      else if a 0 then 2
      else 3
    else if q = 2 then
      if !a 0 && !a 1 then 2 else 3
    else
      3
  start := 0
  accept := {q : Fin 4 | q = 0 ∨ q = 2}

private lemma rawTribVpDFA_evalFrom_three (w : List (Fin 2 → Bool)) :
    rawTribVpDFA.evalFrom 3 w = 3 := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    have hstep : rawTribVpDFA.step 3 a = 3 := rfl
    simpa [DFA.evalFrom_cons, hstep] using ih

private lemma rawTribVpDFA_three_not_mem_accept :
    (3 : Fin 4) ∉ rawTribVpDFA.accept := by
  change ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 2)
  decide

private lemma rawTribVpDFA_evalFrom_two_iff (w : List (Fin 2 → Bool)) :
    rawTribVpDFA.evalFrom 2 w ∈ rawTribVpDFA.accept ↔
      evalTribTuple w 0 = 0 ∧ evalTribTuple w 1 = 0 := by
  induction w with
  | nil => simp [rawTribVpDFA, evalTribTuple_apply, evalTribWord_def, List.tribVal_nil]
  | cons a u ih =>
    have hpos : 0 < Nat.trib (u.length + 2) := Nat.trib_pos (by omega)
    simp only [DFA.evalFrom_cons, evalTribTuple_apply, evalTribWord_def, List.map_cons,
      List.tribVal_cons, List.length_map]
    cases h0 : a 0 <;> cases h1 : a 1
    · have hstep : rawTribVpDFA.step 2 a = 2 := by simp [rawTribVpDFA, h0, h1]
      rw [hstep]
      simpa [evalTribTuple_apply, evalTribWord_def] using ih
    · have hstep : rawTribVpDFA.step 2 a = 3 := by simp [rawTribVpDFA, h0, h1]
      rw [hstep, rawTribVpDFA_evalFrom_three]
      simp only [rawTribVpDFA_three_not_mem_accept, ↓reduceIte, false_iff, not_and]
      omega
    · have hstep : rawTribVpDFA.step 2 a = 3 := by simp [rawTribVpDFA, h0, h1]
      rw [hstep, rawTribVpDFA_evalFrom_three]
      simp only [rawTribVpDFA_three_not_mem_accept, ↓reduceIte, false_iff, not_and]
      omega
    · have hstep : rawTribVpDFA.step 2 a = 3 := by simp [rawTribVpDFA, h0, h1]
      rw [hstep, rawTribVpDFA_evalFrom_three]
      simp only [rawTribVpDFA_three_not_mem_accept, ↓reduceIte, false_iff, not_and]
      omega

private lemma rawTribVpDFA_evalFrom_zero_and_one_iff (w : List (Fin 2 → Bool))
    (hw1 : IsTribValid (w.map (· 1))) :
    (rawTribVpDFA.evalFrom 0 w ∈ rawTribVpDFA.accept ↔
      wordTribValuation (w.map (· 0)) = evalTribTuple w 1) ∧
    (rawTribVpDFA.evalFrom 1 w ∈ rawTribVpDFA.accept ↔
      0 < evalTribTuple w 0 ∧ wordTribValuation (w.map (· 0)) = evalTribTuple w 1) := by
  induction w with
  | nil => simp [rawTribVpDFA, evalTribTuple_apply, evalTribWord_def, List.tribVal_nil]
  | cons a u ih =>
    have hu1 : IsTribValid (u.map (· 1)) := hw1.of_cons
    obtain ⟨ih0, ih1⟩ := ih hu1
    have hpos : 0 < Nat.trib (u.length + 2) := Nat.trib_pos (by omega)
    have hval_lt : wordTribValuation (u.map (· 0)) < Nat.trib (u.length + 2) := by
      simpa using wordTribValuation_lt_tribonacci (u.map (· 0))
    have heval1_lt : evalTribTuple u 1 < Nat.trib (u.length + 2) := by
      simpa [evalTribTuple_apply] using evalTribWord_lt_of_isTribValid hu1
    have hval0 : wordTribValuation (u.map (· 0)) = 0 ↔ evalTribTuple u 0 = 0 := by
      simp [evalTribTuple_apply]
    simp only [DFA.evalFrom_cons, List.map_cons, wordTribValuation_cons, evalTribTuple_apply,
      evalTribWord_def, List.tribVal_cons, List.length_map, tribonacci_def]
      at ih0 ih1 hval0 heval1_lt ⊢
    cases h0 : a 0 <;> cases h1 : a 1
    · have hs0 : rawTribVpDFA.step 0 a = 0 := by simp [rawTribVpDFA, h0, h1]
      have hs1 : rawTribVpDFA.step 1 a = 1 := by simp [rawTribVpDFA, h1]
      rw [hs0, hs1, ih0, ih1]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      split_ifs with hu0
      · rw [hval0.mpr hu0]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · exact ⟨Iff.rfl, Iff.rfl⟩
    · have hs0 : rawTribVpDFA.step 0 a = 3 := by simp [rawTribVpDFA, h0, h1]
      have hs1 : rawTribVpDFA.step 1 a = 3 := by simp [rawTribVpDFA, h0, h1]
      rw [hs0, hs1, rawTribVpDFA_evalFrom_three]
      simp only [rawTribVpDFA_three_not_mem_accept, Bool.false_eq_true, ↓reduceIte, zero_add,
        false_iff, not_and]
      split_ifs <;> constructor <;> omega
    · have hs0 : rawTribVpDFA.step 0 a = 1 := by simp [rawTribVpDFA, h0, h1]
      have hs1 : rawTribVpDFA.step 1 a = 1 := by simp [rawTribVpDFA, h1]
      rw [hs0, hs1, ih1]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      split_ifs with hu0 <;> constructor <;> omega
    · have hs0 : rawTribVpDFA.step 0 a = 2 := by simp [rawTribVpDFA, h0, h1]
      have hs1 : rawTribVpDFA.step 1 a = 2 := by simp [rawTribVpDFA, h0, h1]
      rw [hs0, hs1, rawTribVpDFA_evalFrom_two_iff]
      simp only [evalTribTuple_apply, evalTribWord_def, ↓reduceIte]
      split_ifs with hu0 <;> constructor <;> omega

/-- Explicit DFA recognizing `tribTupleLanguage {v : Fin 2 → ℕ | tribValuation (v 0) = v 1}`. -/
def tribVpDFA : DFA (Fin 2 → Bool) (Fin 4 × (Fin 2 → Fin 4)) :=
  rawTribVpDFA.prodInter (tribTupleValidDFA 2)

/-- `tribVpDFA` accepts precisely the componentwise valid 2-track words whose evaluated pair
$(x, y)$ satisfies $V'(x) = y$. -/
@[simp]
theorem tribVpDFA_accepts :
    tribVpDFA.accepts = tribTupleLanguage {v : Fin 2 → ℕ | tribValuation (v 0) = v 1} := by
  ext w
  rw [tribVpDFA, DFA.mem_prodInter_accepts_iff, tribTupleValidDFA_accepts,
    mem_tribTupleLanguage_iff]
  change (rawTribVpDFA.evalFrom 0 w ∈ rawTribVpDFA.accept) ∧ IsTribTupleValid w ↔
    IsTribTupleValid w ∧ tribValuation (evalTribTuple w 0) = evalTribTuple w 1
  constructor
  · rintro ⟨hacc, hval⟩
    have heq :=
      (rawTribVpDFA_evalFrom_zero_and_one_iff w (isTribTupleValid_iff.mp hval 1)).1.mp hacc
    rw [wordTribValuation_eq_tribValuation_of_isTribValid (isTribTupleValid_iff.mp hval 0)] at heq
    rw [evalTribTuple_apply]
    exact ⟨hval, heq⟩
  · rintro ⟨hval, heq⟩
    rw [evalTribTuple_apply] at heq
    have hvw : wordTribValuation (w.map (· 0)) = evalTribTuple w 1 := by
      rw [wordTribValuation_eq_tribValuation_of_isTribValid (isTribTupleValid_iff.mp hval 0)]
      exact heq
    exact ⟨(rawTribVpDFA_evalFrom_zero_and_one_iff w
      (isTribTupleValid_iff.mp hval 1)).1.mpr hvw, hval⟩

/-- The graph $\{(n, y) \in \mathbb{N}^2 \mid V'(n) = y\}$ of the smallest Tribonacci summand
$V'(n)$ is Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_tribValuation :
    IsTribonacciRecognizable {v : Fin 2 → ℕ | tribValuation (v 0) = v 1} := by
  rw [isTribonacciRecognizable_def]
  exact ⟨Fin 4 × (Fin 2 → Fin 4), inferInstance, tribVpDFA, tribVpDFA_accepts⟩

end Papers.arxiv_2510_10834
