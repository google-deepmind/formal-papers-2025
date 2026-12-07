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

public import Mathlib.Computability.DFA
public import Papers.arxiv_2510_10834.Tribonacci

import Mathlib.Data.Fintype.Pi

/-!
# Carlitz–Scoville–Hoggatt Tribonacci Representation and Valuation $V'(n)$

This module formalizes the Carlitz–Scoville–Hoggatt Tribonacci numeration system, the smallest
Tribonacci summand valuation $V'(n)$, and the validity automata used in Sections 3–5 of Jeffrey
Shallit, *The Tribonacci constant and finite automata* (`arXiv:2510.10834v2`), building directly
on the canonical `Bool`-word Tribonacci representation in `PaperLib.Data.Nat.Tribonacci`
(`List.tribVal`, `List.No111`, `List.IsTribRep`, `Nat.tribRep`):

1. **Carlitz–Scoville–Hoggatt valid and canonical Tribonacci words** (`evalTribWord`,
   `IsTribValid`, `IsCanonicalTribWord`, `tribWord`, `stripLeadingZeros`): transparent aliases
   for `List.tribVal`, `List.No111`, `List.IsTribRep`, and `Nat.tribRep`, together with
   same-length injectivity (`eq_of_isTribValid_of_evalTribWord_eq`) and leading-zero stripping.
2. **The smallest Tribonacci summand $V'(n)$** (`wordTribValuation`, `tribValuation`): the least
   Tribonacci number $T_i$ appearing with coefficient $1$ in the canonical Tribonacci
   representation of $n$ (with $V'(0) = 0$).
3. **Validity DFAs** (`tribValidDFA`, `tribTupleValidDFA`): the 4-state DFA checking avoidance of
   `111` on `Bool` words and its $k$-track product.

## Source correspondence

* `trib2.tex`, Section 3 (lines 134–146) and Section 5
  (lines 284–293, `arXiv:2510.10834v2`).
-/

public section

namespace Papers.arxiv_2510_10834

/-! ### 1. Carlitz–Scoville–Hoggatt Tribonacci Representation (on Canonical `Bool`) -/

/-- MSB-first Tribonacci evaluation of a binary word $w = e_t e_{t-1} \cdots e_2 \in \{0, 1\}^*$,
reusing the canonical shared carrier `List.tribVal`. -/
abbrev evalTribWord : List Bool → ℕ := List.tribVal

theorem evalTribWord_def (w : List Bool) : evalTribWord w = w.tribVal := by rfl

/-- A binary word is a valid Tribonacci word (Carlitz–Scoville–Hoggatt) if it never uses three
consecutive $1$s, reusing `List.No111`. -/
abbrev IsTribValid : List Bool → Prop := List.No111

/-- A binary word is a canonical Tribonacci word if it avoids $111$ and has no leading $0$,
reusing `List.IsTribRep`. -/
abbrev IsCanonicalTribWord : List Bool → Prop := List.IsTribRep

/-- The canonical (leading-zero-free, $111$-free) MSB-first Tribonacci representation of a natural
number $n \in \mathbb{N}$, reusing `Nat.tribRep`. -/
abbrev tribWord : ℕ → List Bool := Nat.tribRep

/-- **Carlitz–Scoville–Hoggatt upper bound**: every valid Tribonacci word $w$ of length $m$
evaluates to a natural number strictly smaller than $T_{m+2}$. -/
theorem evalTribWord_lt_of_isTribValid {w : List Bool} (hw : IsTribValid w) :
    evalTribWord w < tribonacci (w.length + 2) :=
  List.tribVal_lt_trib_length_add_two hw

/-- **Same-length injectivity of Tribonacci evaluation**: two valid Tribonacci words of equal
length with the same value are equal. -/
theorem eq_of_isTribValid_of_evalTribWord_eq {w₁ w₂ : List Bool}
    (h₁ : IsTribValid w₁) (h₂ : IsTribValid w₂)
    (hlen : w₁.length = w₂.length) (heval : evalTribWord w₁ = evalTribWord w₂) :
    w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a₁ u₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons a₂ u₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hu₁ : IsTribValid u₁ := h₁.of_cons
      have hu₂ : IsTribValid u₂ := h₂.of_cons
      have hlt₁ : u₁.tribVal < Nat.trib (u₁.length + 2) :=
        evalTribWord_lt_of_isTribValid hu₁
      have hlt₂ : u₂.tribVal < Nat.trib (u₁.length + 2) := by
        rw [hlen]; exact evalTribWord_lt_of_isTribValid hu₂
      dsimp only [evalTribWord] at heval
      simp only [List.tribVal_cons, ← hlen] at heval
      have ha : a₁ = a₂ := by
        cases a₁ <;> cases a₂ <;> simp at heval ⊢ <;> omega
      subst ha
      rw [ih hu₁ hu₂ hlen (by cases a₁ <;> simp at heval <;> omega)]

/-- Strips all leading `false` (`0`) bits from a binary word. -/
def stripLeadingZeros : List Bool → List Bool
  | [] => []
  | false :: u => stripLeadingZeros u
  | true :: u => true :: u

@[simp, grind =] theorem stripLeadingZeros_nil : stripLeadingZeros [] = [] := by rfl

@[simp, grind =]
theorem stripLeadingZeros_false_cons (u : List Bool) :
    stripLeadingZeros (false :: u) = stripLeadingZeros u := by rfl

@[simp, grind =]
theorem stripLeadingZeros_true_cons (u : List Bool) :
    stripLeadingZeros (true :: u) = true :: u := by rfl

@[simp, grind =]
theorem evalTribWord_stripLeadingZeros (w : List Bool) :
    evalTribWord (stripLeadingZeros w) = evalTribWord w := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    cases a
    · simpa [List.tribVal_false_cons] using ih
    · rfl

theorem isTribValid_stripLeadingZeros {w : List Bool} (hw : IsTribValid w) :
    IsTribValid (stripLeadingZeros w) := by
  induction w with
  | nil => exact List.no111_nil
  | cons a u ih =>
    cases a
    · exact ih ((List.no111_cons_false u).mp hw)
    · exact hw

theorem head?_stripLeadingZeros_ne_false (w : List Bool) :
    (stripLeadingZeros w).head? ≠ some false := by
  induction w with
  | nil => simp
  | cons a v ih =>
    cases a
    · exact ih
    · simp

theorem isCanonicalTribWord_stripLeadingZeros {w : List Bool} (hw : IsTribValid w) :
    IsCanonicalTribWord (stripLeadingZeros w) := by
  change List.IsTribRep (stripLeadingZeros w)
  rw [List.isTribRep_def]
  exact ⟨isTribValid_stripLeadingZeros hw, head?_stripLeadingZeros_ne_false w⟩

theorem exists_replicate_false_append_stripLeadingZeros (w : List Bool) :
    ∃ p : ℕ, w = List.replicate p false ++ stripLeadingZeros w := by
  induction w with
  | nil => exact ⟨0, rfl⟩
  | cons a u ih =>
    cases a
    · obtain ⟨p, hp⟩ := ih
      exact ⟨p + 1, by simp [List.replicate_succ, ← hp]⟩
    · exact ⟨0, rfl⟩

/-- `tribWord n` is a canonical Tribonacci word for every $n \in \mathbb{N}$. -/
theorem isCanonicalTribWord_tribWord (n : ℕ) : IsCanonicalTribWord (tribWord n) :=
  Nat.isTribRep_tribRep n

/-- `tribWord n` is a valid Tribonacci word for every $n \in \mathbb{N}$. -/
theorem isTribValid_tribWord (n : ℕ) : IsTribValid (tribWord n) :=
  Nat.no111_tribRep n

/-- Evaluating `tribWord n` recovers $n$. -/
theorem evalTribWord_tribWord (n : ℕ) : evalTribWord (tribWord n) = n :=
  Nat.tribVal_tribRep n

/-- **Uniqueness of canonical Tribonacci representation**: every canonical Tribonacci word $w$
coincides with `tribWord (evalTribWord w)`. -/
theorem eq_tribWord_of_isCanonicalTribWord {w : List Bool} (hw : IsCanonicalTribWord w) :
    w = tribWord (evalTribWord w) :=
  (Nat.tribRep_tribVal hw).symm

theorem stripLeadingZeros_eq_tribWord_of_isTribValid {w : List Bool} (hw : IsTribValid w) :
    stripLeadingZeros w = tribWord (evalTribWord w) := by
  simpa using eq_tribWord_of_isCanonicalTribWord (isCanonicalTribWord_stripLeadingZeros hw)

/-- The canonical Tribonacci representation of $T_{i+2}$ is $1 0^i$. -/
theorem tribWord_tribonacci (i : ℕ) :
    tribWord (tribonacci (i + 2)) = true :: List.replicate i false := by
  simpa using Nat.tribRep_trib (k := i + 2) (by omega)

/-- A binary word $w$ is a valid Tribonacci word evaluating to $n$ if and only if $w$ is obtained
from `tribWord n` by prepending a prefix of leading $0$s. -/
theorem isTribValid_and_evalTribWord_eq_iff (w : List Bool) (n : ℕ) :
    IsTribValid w ∧ evalTribWord w = n ↔ ∃ p : ℕ, w = List.replicate p false ++ tribWord n := by
  constructor
  · rintro ⟨hw, rfl⟩
    obtain ⟨p, hp⟩ := exists_replicate_false_append_stripLeadingZeros w
    exact ⟨p, by rwa [stripLeadingZeros_eq_tribWord_of_isTribValid hw] at hp⟩
  · rintro ⟨p, rfl⟩
    refine ⟨(List.no111_replicate_false_append p _).mpr (isTribValid_tribWord n), ?_⟩
    change (List.replicate p false ++ Nat.tribRep n).tribVal = n
    rw [List.tribVal_replicate_false_append, Nat.tribVal_tribRep]

/-! ### 2. The Smallest Tribonacci Summand $V'(n)$ (`tribValuation`) -/

/-- The smallest Tribonacci number $T_i$ appearing with coefficient $1$ in a binary word $w$
(or $0$ if $w$ evaluates to $0$). -/
def wordTribValuation : List Bool → ℕ
  | [] => 0
  | a :: u =>
    if evalTribWord u = 0 then (if a then tribonacci (u.length + 2) else 0)
    else wordTribValuation u

@[simp, grind =] theorem wordTribValuation_nil : wordTribValuation [] = 0 := by rfl

theorem wordTribValuation_cons (a : Bool) (u : List Bool) :
    wordTribValuation (a :: u) =
      if evalTribWord u = 0 then (if a then tribonacci (u.length + 2) else 0)
      else wordTribValuation u := by rfl

@[simp, grind =]
theorem wordTribValuation_eq_zero_iff (w : List Bool) :
    wordTribValuation w = 0 ↔ evalTribWord w = 0 := by
  induction w with
  | nil => simp [evalTribWord, List.tribVal_nil]
  | cons a u ih =>
    rw [wordTribValuation_cons]
    dsimp only [evalTribWord] at ih ⊢
    rw [List.tribVal_cons]
    split_ifs with hu ha
    · have hpos : 0 < tribonacci (u.length + 2) := tribonacci_pos (by omega)
      rw [tribonacci_def] at hpos ⊢
      omega
    · simp [hu]
    · have hne : wordTribValuation u ≠ 0 := mt ih.mp hu
      exact ⟨fun h ↦ False.elim (hne h), fun h ↦ False.elim (hu (by omega))⟩
    · have hne : wordTribValuation u ≠ 0 := mt ih.mp hu
      exact ⟨fun h ↦ False.elim (hne h), fun h ↦ False.elim (hu (by omega))⟩

@[simp, grind =]
theorem wordTribValuation_false_cons (u : List Bool) :
    wordTribValuation (false :: u) = wordTribValuation u := by
  rw [wordTribValuation_cons]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with hu
  · exact ((wordTribValuation_eq_zero_iff u).mpr hu).symm
  · rfl

@[simp, grind =]
theorem wordTribValuation_append_replicate_false_left (k : ℕ) (u : List Bool) :
    wordTribValuation (List.replicate k false ++ u) = wordTribValuation u := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ] using ih

/-- For every binary word $v$, `wordTribValuation v` is strictly bounded by $T_{|v|+2}$. -/
theorem wordTribValuation_lt_tribonacci (v : List Bool) :
    wordTribValuation v < tribonacci (v.length + 2) := by
  induction v with
  | nil => exact tribonacci_pos (by omega)
  | cons a u ih =>
    rw [wordTribValuation_cons, List.length_cons]
    have hlt : tribonacci (u.length + 2) < tribonacci (u.length + 1 + 2) :=
      tribonacci_lt_succ (by omega)
    have hpos : 0 < tribonacci (u.length + 1 + 2) := tribonacci_pos (by omega)
    split_ifs <;> omega

/-- The smallest Tribonacci number $V'(n)$ appearing in the canonical Tribonacci representation of
$n$ (Section 5, lines 287–289 of `arXiv:2510.10834v2`), with $V'(0) = 0$. -/
def tribValuation (n : ℕ) : ℕ := wordTribValuation (tribWord n)

/-- Definitional unfolding of `tribValuation`. -/
theorem tribValuation_def (n : ℕ) : tribValuation n = wordTribValuation (tribWord n) := by rfl

/-- For every valid Tribonacci word $w$, `wordTribValuation w` depends only on `evalTribWord w` and
coincides with `tribValuation (evalTribWord w)`. -/
theorem wordTribValuation_eq_tribValuation_of_isTribValid {w : List Bool}
    (hw : IsTribValid w) : wordTribValuation w = tribValuation (evalTribWord w) := by
  obtain ⟨p, hp⟩ := (isTribValid_and_evalTribWord_eq_iff w (evalTribWord w)).mp ⟨hw, rfl⟩
  conv_lhs => rw [hp]
  rw [wordTribValuation_append_replicate_false_left, tribValuation_def]

@[simp, grind =]
theorem tribValuation_zero : tribValuation 0 = 0 := by
  rw [tribValuation_def]
  change wordTribValuation (Nat.tribRep 0) = 0
  rw [Nat.tribRep_zero, wordTribValuation_nil]

/-- On every Tribonacci number $T_{i+2}$, the smallest Tribonacci summand is
$V'(T_{i+2}) = T_{i+2}$. -/
@[simp, grind =]
theorem tribValuation_tribonacci (i : ℕ) :
    tribValuation (tribonacci (i + 2)) = tribonacci (i + 2) := by
  rw [tribValuation_def, tribWord_tribonacci, wordTribValuation_cons]
  simp [evalTribWord, List.tribVal_replicate_false]

private lemma true_mem_of_evalTribWord_ne_zero {w : List Bool}
    (hw : evalTribWord w ≠ 0) : true ∈ w := by
  induction w with
  | nil => exact absurd rfl hw
  | cons a u ih =>
    cases a
    · rw [evalTribWord_def, List.tribVal_false_cons] at hw
      exact List.mem_cons.mpr (Or.inr (ih hw))
    · exact List.mem_cons.mpr (Or.inl rfl)

private lemma exists_replicate_false_cons_true_of_mem {v : List Bool} (hv : true ∈ v) :
    ∃ r : List Bool, v = List.replicate v.leadingZeros false ++ true :: r := by
  induction v with
  | nil => cases hv
  | cons a s ih =>
    cases a
    · rcases List.mem_cons.mp hv with h | hs
      · cases h
      · obtain ⟨r, hr⟩ := ih hs
        refine ⟨r, ?_⟩
        rw [List.leadingZeros_cons_false, List.replicate_succ, List.cons_append, ← hr]
    · exact ⟨s, by rw [List.leadingZeros_cons_true, List.replicate_zero, List.nil_append]⟩

private lemma exists_append_true_replicate_false_of_mem {w : List Bool} (hw : true ∈ w) :
    ∃ u : List Bool, w = u ++ true :: List.replicate w.trailingZeros false := by
  obtain ⟨r, hr⟩ := exists_replicate_false_cons_true_of_mem (List.mem_reverse.mpr hw)
  refine ⟨r.reverse, ?_⟩
  have hrev : w = (List.replicate w.reverse.leadingZeros false ++ true :: r).reverse := by
    rw [← hr, List.reverse_reverse]
  conv_lhs =>
    rw [hrev, List.reverse_append, List.reverse_cons, List.reverse_replicate,
      ← List.trailingZeros_def, List.append_assoc]
  rfl

private lemma wordTribValuation_append_of_evalTribWord_ne_zero (u : List Bool) {v : List Bool}
    (hv : evalTribWord v ≠ 0) :
    wordTribValuation (u ++ v) = wordTribValuation v := by
  induction u with
  | nil => rfl
  | cons a u' ih =>
    rw [List.cons_append, wordTribValuation_cons]
    have hne : evalTribWord (u' ++ v) ≠ 0 := by
      rw [evalTribWord_def, List.tribVal_append]
      intro h0
      exact hv (by rw [evalTribWord_def]; omega)
    simp only [hne, ↓reduceIte]
    exact ih

private lemma wordTribValuation_true_cons_replicate_false (k : ℕ) :
    wordTribValuation (true :: List.replicate k false) = tribonacci (k + 2) := by
  rw [wordTribValuation_cons, evalTribWord_def, List.tribVal_replicate_false]
  simp

/-- For every binary word $w$ with nonzero Tribonacci value, `wordTribValuation w` equals
$T_{z+2}$, where $z$ is the number of trailing `false` bits of $w$. -/
theorem wordTribValuation_eq_tribonacci_trailingZeros {w : List Bool}
    (hw : evalTribWord w ≠ 0) :
    wordTribValuation w = tribonacci (w.trailingZeros + 2) := by
  obtain ⟨u, hu⟩ := exists_append_true_replicate_false_of_mem (true_mem_of_evalTribWord_ne_zero hw)
  have hv : evalTribWord (true :: List.replicate w.trailingZeros false) ≠ 0 := by
    rw [evalTribWord_def, List.tribVal_true_append_replicate_false]
    exact (Nat.trib_pos (by omega)).ne'
  conv_lhs => rw [hu]
  rw [wordTribValuation_append_of_evalTribWord_ne_zero u hv,
    wordTribValuation_true_cons_replicate_false]

/-- For every $n > 0$, $V'(n) = T_{z+2}$ where $z$ is the number of trailing zeros of the canonical
Tribonacci representation `tribWord n`. -/
theorem tribValuation_eq_tribonacci_trailingZeros {n : ℕ} (hn : 0 < n) :
    tribValuation n = tribonacci ((tribWord n).trailingZeros + 2) := by
  rw [tribValuation_def]
  exact wordTribValuation_eq_tribonacci_trailingZeros (by rw [evalTribWord_tribWord]; omega)

/-- Positivity characterization of $V'(n)$: $0 < V'(n)$ if and only if $0 < n$. -/
theorem tribValuation_pos_iff {n : ℕ} : 0 < tribValuation n ↔ 0 < n := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, not_iff_not, tribValuation_def,
    wordTribValuation_eq_zero_iff, evalTribWord_tribWord]

/-- For every $n > 0$, `tribValuation n` is the smallest Tribonacci summand $T_i$ ($i \ge 2$)
appearing with coefficient $1$ in the canonical Tribonacci representation `tribWord n`
(Section 5, lines 287–289 of `arXiv:2510.10834v2`). -/
theorem tribValuation_is_least_summand {n : ℕ} (hn : 0 < n) :
    ∃ i : Fin (tribWord n).length,
      (tribWord n)[i] = true ∧
      tribValuation n = tribonacci ((tribWord n).length + 1 - i) ∧
      ∀ j : Fin (tribWord n).length, (tribWord n)[j] = true →
        tribValuation n ≤ tribonacci ((tribWord n).length + 1 - j) := by
  have heval : evalTribWord (tribWord n) ≠ 0 := by rw [evalTribWord_tribWord]; omega
  obtain ⟨u, hu⟩ :=
    exists_append_true_replicate_false_of_mem (true_mem_of_evalTribWord_ne_zero heval)
  set k := (tribWord n).trailingZeros
  have hlen : (tribWord n).length = u.length + 1 + k := by
    conv_lhs => rw [hu]
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  have hi_lt : u.length < (tribWord n).length := by omega
  refine ⟨⟨u.length, hi_lt⟩, ?_, ?_, ?_⟩
  · have hopt : some (tribWord n)[(⟨u.length, hi_lt⟩ : Fin (tribWord n).length)] = some true := by
      rw [Fin.getElem_fin, ← List.getElem?_eq_getElem hi_lt]
      conv_lhs => rw [hu]
      rw [List.getElem?_append_right (le_refl u.length), Nat.sub_self]
      rfl
    exact Option.some.inj hopt
  · dsimp only
    rw [tribValuation_eq_tribonacci_trailingZeros hn, hlen]
    congr 1
    omega
  · intro ⟨m, hm⟩ hj
    have hle : m ≤ u.length := by
      by_contra hgt
      have hsub : m - u.length = (m - u.length - 1) + 1 := by omega
      have hlt_rep : m - u.length - 1 < k := by omega
      have hopt : (tribWord n)[m]? = some false := by
        conv_lhs => rw [hu]
        rw [List.getElem?_append_right (by omega), hsub]
        simp [hlt_rep]
      rw [Fin.getElem_fin] at hj
      rw [List.getElem?_eq_getElem hm, hj] at hopt
      cases hopt
    dsimp only
    rw [tribValuation_eq_tribonacci_trailingZeros hn]
    exact tribonacci_mono (by omega)

/-! ### 3. Validity DFAs (`tribValidDFA`, `tribTupleValidDFA`) -/

/-- Componentwise evaluation of a word $w \in (\{0, 1\}^k)^*$ of $k$-tuples of bits as a $k$-tuple
of natural numbers in MSB-first Tribonacci representation. -/
def evalTribTuple {k : ℕ} (w : List (Fin k → Bool)) (j : Fin k) : ℕ :=
  evalTribWord (w.map (· j))

@[simp]
theorem evalTribTuple_apply {k : ℕ} (w : List (Fin k → Bool)) (j : Fin k) :
    evalTribTuple w j = evalTribWord (w.map (· j)) := by rfl

/-- A word of $k$-tuples of bits is componentwise Tribonacci-valid if each of its $k$ tracks avoids
$111$. -/
def IsTribTupleValid {k : ℕ} (w : List (Fin k → Bool)) : Prop :=
  ∀ j : Fin k, IsTribValid (w.map (· j))

@[simp]
theorem isTribTupleValid_iff {k : ℕ} {w : List (Fin k → Bool)} :
    IsTribTupleValid w ↔ ∀ j : Fin k, IsTribValid (w.map (· j)) := by rfl

/-- The 4-state DFA over `Bool` recognizing `{w | IsTribValid w}`: states `0, 1, 2` record the
number of trailing consecutive `true` (`1`) bits seen so far, and state `3` is the rejecting sink
state for words containing `111`. -/
def tribValidDFA : DFA Bool (Fin 4) where
  step q a :=
    if q = 3 then 3
    else if !a then 0
    else if q = 0 then 1
    else if q = 1 then 2
    else 3
  start := 0
  accept := {q : Fin 4 | q ≠ 3}

private lemma tribValidDFA_evalFrom_three (w : List Bool) :
    tribValidDFA.evalFrom 3 w = 3 := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    have hstep : tribValidDFA.step 3 a = 3 := rfl
    simpa [DFA.evalFrom_cons, hstep] using ih

private lemma tribValidDFA_eval_ne_three_iff (w : List Bool) :
    tribValidDFA.eval w ≠ 3 ↔ IsTribValid w := by
  suffices ∀ m : ℕ, ∀ v : List Bool, v.length = m →
      (tribValidDFA.eval v ≠ 3 ↔ List.No111 v) from this w.length w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v hlen
    rcases v with _ | ⟨a, u⟩
    · exact ⟨fun _ ↦ List.no111_nil, fun _ ↦ by decide⟩
    · cases a
      · have h0 : tribValidDFA.eval (false :: u) = tribValidDFA.eval u := rfl
        rw [h0, List.no111_cons_false]
        exact ih u.length (by simp [← hlen]) u rfl
      · rcases u with _ | ⟨b, u'⟩
        · exact ⟨fun _ ↦ List.no111_singleton true, fun _ ↦ by decide⟩
        · cases b
          · have h10 : tribValidDFA.eval (true :: false :: u') = tribValidDFA.eval u' := rfl
            rw [h10, List.no111_cons_true_false]
            exact ih u'.length (by simp [← hlen]) u' rfl
          · rcases u' with _ | ⟨c, u''⟩
            · exact ⟨fun _ ↦ List.no111_pair true true, fun _ ↦ by decide⟩
            · cases c
              · have h110 :
                    tribValidDFA.eval (true :: true :: false :: u'') = tribValidDFA.eval u'' := rfl
                have hlt : u''.length < m := by simp only [List.length_cons] at hlen; omega
                rw [h110, List.no111_cons_true_true_false]
                exact ih u''.length hlt u'' rfl
              · have h111 : tribValidDFA.eval (true :: true :: true :: u'') = 3 :=
                  tribValidDFA_evalFrom_three u''
                simp [h111, List.no111_cons_true_true_true]

/-- The 4-state automaton `tribValidDFA` accepts precisely the valid Tribonacci words. -/
@[simp]
theorem tribValidDFA_accepts : tribValidDFA.accepts = {w : List Bool | IsTribValid w} := by
  ext w; exact tribValidDFA_eval_ne_three_iff w

/-- The $k$-track product validity DFA over `Fin k → Bool` with state space `Fin k → Fin 4`,
running `tribValidDFA` independently on each coordinate. -/
def tribTupleValidDFA (k : ℕ) : DFA (Fin k → Bool) (Fin k → Fin 4) where
  step q a j := tribValidDFA.step (q j) (a j)
  start _ := tribValidDFA.start
  accept := {q | ∀ j : Fin k, q j ∈ tribValidDFA.accept}

@[simp]
theorem tribTupleValidDFA_evalFrom (k : ℕ) (q : Fin k → Fin 4)
    (w : List (Fin k → Bool)) (j : Fin k) :
    (tribTupleValidDFA k).evalFrom q w j = tribValidDFA.evalFrom (q j) (w.map (· j)) := by
  induction w generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (fun i ↦ tribValidDFA.step (q i) (a i))

@[simp]
theorem tribTupleValidDFA_eval (k : ℕ) (w : List (Fin k → Bool)) (j : Fin k) :
    (tribTupleValidDFA k).eval w j = tribValidDFA.eval (w.map (· j)) :=
  tribTupleValidDFA_evalFrom k _ w j

/-- The $k$-track validity automaton `tribTupleValidDFA k` accepts precisely the componentwise valid
words `{w | IsTribTupleValid w}`. -/
@[simp]
theorem tribTupleValidDFA_accepts (k : ℕ) :
    (tribTupleValidDFA k).accepts = {w : List (Fin k → Bool) | IsTribTupleValid w} := by
  ext w
  change (∀ j : Fin k, (tribTupleValidDFA k).eval w j ≠ 3) ↔ IsTribTupleValid w
  simp [IsTribTupleValid, tribValidDFA_eval_ne_three_iff]

end Papers.arxiv_2510_10834
