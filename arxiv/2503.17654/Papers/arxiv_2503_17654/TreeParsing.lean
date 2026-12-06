module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Ding, Abhiram Gorle, Sagnik
   Bhattacharya, Divija Hasteer, Naomi Sagan, Tsachy Weissman, "LZMidi: Compression-Based
   Symbolic Music Generation", arXiv:2503.17654 (v1), https://arxiv.org/abs/2503.17654v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# LZ78 Prefix-Tree Parsing and Visit-Count Sandwich Bounds

This module formalizes the discrete MIDI alphabet, incremental LZ78 prefix-tree construction,
and deterministic visit-count bounds from Connor Ding, Abhiram Gorle, Sagnik Bhattacharya,
Divija Hasteer, Naomi Sagan, and Tsachy Weissman, *LZMidi: Compression-Based Symbolic Music
Generation* (`arXiv:2503.17654v1`).

## Main declarations

- `MidiSymbol`, `midiRest`, `midiContinuation`, `isMidiPitch`: 90-symbol discrete MIDI encoding
  with rest (`0`), note continuation (`1`), and pitch values (`2..89`).
- `prefixList`, `seqPrefix`, `symbolCount`, `prefixSampleCount`: finite- and infinite-sequence
  prefixes, symbol counts $\mathcal{C}(a \mid s)$, and empirical prefix counts $\mathcal{C}_m(w)$
  across $m$ sequences of length $n$.
- `LZ78State`, `LZ78State.empty`, `LZ78State.counts`, `LZ78State.nodeVisits`, `LZ78State.step`,
  `LZ78State.parseFrom`, `LZ78State.parseSeq`, `LZ78State.trainCorpus`, `LZ78State.traceNode`:
  LZ78 prefix-tree state tracking node symbol histories $\mathcal{S}(u)$, incremental phrase
  parsing, corpus training, and test-time traversal $z_t^m$.
- `IsValidTree`, `isValidTree_trainCorpus`: prefix closure and depth bound ($\le n$) for trees
  trained on length-$n$ sequences.
- `maxTreeNodes`, `tree_card_le_maxTreeNodes`: deterministic cardinality bound
  $\sum_{k=0}^n |\mathcal{A}|^k$ on trained LZ78 trees.
- `prefix_mem_tree_of_le_prefixSampleCount`, `traceNode_eq_prefixList`: sufficient empirical
  prefix frequency guarantees tree membership and exact depth-$t$ context identification.
- `counts_sandwich_bounds`, `nodeVisits_sandwich_bounds`: deterministic upper and lower bounds
  relating transition counts and node visits $\ell(w)$ to empirical prefix frequencies
  $\mathcal{C}_m(w \cdot a)$ and $\mathcal{C}_m(w)$.

## Source correspondence

- `Methods.tex` (Section IV-A, `Data Structure`): `MidiSymbol`, `midiRest`, `midiContinuation`,
  `isMidiPitch`.
- `Appendix.tex`: `prefixList`, `symbolCount`,
  `prefixSampleCount`, `LZ78State`, `isValidTree_trainCorpus` (Remark B.2),
  `tree_card_le_maxTreeNodes`, `prefix_mem_tree_of_le_prefixSampleCount`,
  `traceNode_eq_prefixList`, `counts_sandwich_bounds`, and `nodeVisits_sandwich_bounds`
  (Fact B.5).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_17654

/-! ### MIDI Symbol Alphabet (Section IV-A) -/

/-- Discrete 90-symbol MIDI alphabet $\mathcal{X} = \{0, 1, \dots, 89\}$. -/
@[nolint defsWithUnderscore]
abbrev MidiSymbol := Fin 90

/-- Symbol `0` representing a musical rest. -/
@[nolint defsWithUnderscore]
def midiRest : MidiSymbol := 0

/-- Symbol `1` representing consecutive note continuation. -/
@[nolint defsWithUnderscore]
def midiContinuation : MidiSymbol := 1

/-- Predicate identifying actual note pitch symbols (`2` through `89`). -/
@[nolint defsWithUnderscore]
def isMidiPitch (a : MidiSymbol) : Prop := 2 ≤ a.val

@[nolint defsWithUnderscore]
instance instDecidablePredIsMidiPitch : DecidablePred isMidiPitch :=
  fun a ↦ inferInstanceAs (Decidable (2 ≤ a.val))

@[simp, grind =]
theorem isMidiPitch_iff (a : MidiSymbol) : isMidiPitch a ↔ 2 ≤ a.val := Iff.rfl

/-- Rest (`0`) is not a MIDI pitch symbol. -/
theorem not_isMidiPitch_midiRest : ¬ isMidiPitch midiRest := by
  decide

/-- Continuation (`1`) is not a MIDI pitch symbol. -/
theorem not_isMidiPitch_midiContinuation : ¬ isMidiPitch midiContinuation := by
  decide

/-- Rest (`0`) and continuation (`1`) are distinct MIDI control symbols. -/
theorem midiRest_ne_midiContinuation : midiRest ≠ midiContinuation := by
  decide

/-- Every symbol with value in `[2, 89]` is a MIDI pitch symbol. -/
theorem isMidiPitch_of_mem_Icc {a : MidiSymbol} (h : a.val ∈ Finset.Icc 2 89) :
    isMidiPitch a :=
  (Finset.mem_Icc.mp h).1

/-- Trichotomy on `MidiSymbol`: rest, continuation, or pitch (`2..89`). -/
theorem midiSymbol_trichotomy (a : MidiSymbol) :
    a = midiRest ∨ a = midiContinuation ∨ isMidiPitch a := by
  rcases a with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | k + 2 =>
    right
    right
    simp [isMidiPitch]

/-- The MIDI alphabet has cardinality `90`. -/
theorem card_midiSymbol : Fintype.card MidiSymbol = 90 :=
  Fintype.card_fin 90

/-- Boundary check: symbol `2` is the lowest MIDI pitch value. -/
theorem isMidiPitch_two : isMidiPitch ⟨2, by omega⟩ := by
  decide

/-- Boundary check: symbol `89` is the highest MIDI pitch value. -/
theorem isMidiPitch_eightyNine : isMidiPitch ⟨89, by omega⟩ := by
  decide

/-! ### Sequence Prefixes and Empirical Symbol Counts -/

/-- The length-`k` prefix list $x^k = (x_0, \dots, x_{k-1})$ of a finite sequence
`x : Fin n → α`. -/
@[nolint defsWithUnderscore]
def prefixList {α : Type*} {n : ℕ} (x : Fin n → α) (k : ℕ) : List α :=
  (List.ofFn x).take k

theorem prefixList_def {α : Type*} {n : ℕ} (x : Fin n → α) (k : ℕ) :
    prefixList x k = (List.ofFn x).take k := by rfl

@[simp, grind =]
theorem prefixList_zero {α : Type*} {n : ℕ} (x : Fin n → α) :
    prefixList x 0 = [] := by
  simp [prefixList]

@[simp, grind =]
theorem prefixList_length {α : Type*} {n : ℕ} (x : Fin n → α) (k : ℕ) :
    (prefixList x k).length = min k n := by
  simp [prefixList]

/-- When `k ≤ n`, `prefixList x k` has exact length `k`. -/
theorem prefixList_length_of_le {α : Type*} {n : ℕ} (x : Fin n → α) {k : ℕ} (hk : k ≤ n) :
    (prefixList x k).length = k := by
  simp [hk]

/-- Taking `j` elements of `prefixList x k` gives `prefixList x (min k j)`. -/
theorem prefixList_take {α : Type*} {n : ℕ} (x : Fin n → α) (k j : ℕ) :
    (prefixList x k).take j = prefixList x (min k j) := by
  simp [prefixList, List.take_take, Nat.min_comm]

/-- For `k ≥ n`, `prefixList x k` equals the full list `List.ofFn x`. -/
theorem prefixList_eq_ofFn_of_le {α : Type*} {n : ℕ} (x : Fin n → α) {k : ℕ} (hk : n ≤ k) :
    prefixList x k = List.ofFn x := by
  simp [prefixList, hk]

/-- Extending a prefix from `k` to `k + 1` (for `k < n`) appends `x ⟨k, hk⟩`. -/
theorem prefixList_succ {α : Type*} {n : ℕ} (x : Fin n → α) {k : ℕ} (hk : k < n) :
    prefixList x (k + 1) = prefixList x k ++ [x ⟨k, hk⟩] := by
  simp [prefixList, List.take_add_one, hk]

/-- Two sequences agree on their length-`k` prefixes (`k ≤ n`) iff they agree at all `i < k`. -/
theorem prefixList_eq_iff {α : Type*} {n : ℕ} (x y : Fin n → α) {k : ℕ} (hk : k ≤ n) :
    prefixList x k = prefixList y k ↔
      ∀ (i : ℕ) (hi : i < k),
        x ⟨i, Nat.lt_of_lt_of_le hi hk⟩ = y ⟨i, Nat.lt_of_lt_of_le hi hk⟩ := by
  constructor
  · intro h i hi
    have hget := congrArg (fun l ↦ l[i]?) h
    have hin : i < n := Nat.lt_of_lt_of_le hi hk
    simp only [prefixList, List.getElem?_take, hi, ↓reduceIte, List.getElem?_ofFn, hin] at hget
    exact Option.some.inj hget
  · intro h
    apply List.ext_getElem
    · simp [hk]
    · intro i hi1 hi2
      have hik : i < k := by
        simpa [hk] using hi1
      simp [prefixList, h i hik]

/-- Length-`m` prefix $(y_0, \dots, y_{m-1})$ of an infinite sequence `y : ℕ → α`. -/
@[nolint defsWithUnderscore]
def seqPrefix {α : Type*} (y : ℕ → α) (m : ℕ) : List α :=
  List.ofFn fun i : Fin m ↦ y i

@[simp, grind =]
theorem seqPrefix_zero {α : Type*} (y : ℕ → α) :
    seqPrefix y 0 = [] := by
  simp [seqPrefix]

@[simp, grind =]
theorem seqPrefix_length {α : Type*} (y : ℕ → α) (m : ℕ) :
    (seqPrefix y m).length = m := by
  simp [seqPrefix]

@[simp]
theorem seqPrefix_getElem {α : Type*} (y : ℕ → α) (m : ℕ) {i : ℕ}
    (hi : i < (seqPrefix y m).length) :
    (seqPrefix y m)[i] = y i := by
  simp [seqPrefix]

/-- Symbol count $\mathcal{C}(a \mid s)$: number of occurrences of `a` in list `s`. -/
@[nolint defsWithUnderscore]
def symbolCount {α : Type*} [DecidableEq α] (a : α) (s : List α) : ℕ :=
  s.count a

theorem symbolCount_def {α : Type*} [DecidableEq α] (a : α) (s : List α) :
    symbolCount a s = s.count a := by rfl

@[simp, grind =]
theorem symbolCount_nil {α : Type*} [DecidableEq α] (a : α) :
    symbolCount a [] = 0 := by rfl

@[simp, grind =]
theorem symbolCount_append {α : Type*} [DecidableEq α] (a : α) (s t : List α) :
    symbolCount a (s ++ t) = symbolCount a s + symbolCount a t :=
  List.count_append

@[simp, grind =]
theorem symbolCount_singleton {α : Type*} [DecidableEq α] (a b : α) :
    symbolCount a [b] = if b = a then 1 else 0 := by
  by_cases h : b = a <;> simp [symbolCount, h]

theorem symbolCount_le_length {α : Type*} [DecidableEq α] (a : α) (s : List α) :
    symbolCount a s ≤ s.length :=
  List.count_le_length

/-- Summing `symbolCount a s` over all `a : α` recovers the list length `s.length`. -/
theorem sum_symbolCount_eq_length {α : Type*} [Fintype α] [DecidableEq α] (s : List α) :
    ∑ a : α, symbolCount a s = s.length := by
  induction s with
  | nil => simp
  | cons b s ih =>
    simp only [symbolCount, List.count_cons, Finset.sum_add_distrib, List.length_cons]
    have h1 : (∑ a : α, if b == a then 1 else 0) = 1 := by
      simp [beq_iff_eq]
    have hih : ∑ a : α, s.count a = s.length := ih
    omega

/-- Empirical count $\mathcal{C}_m(w)$ of training sequences among `X 0, ..., X (m - 1)` whose
length-`|w|` prefix equals `w`. -/
@[nolint defsWithUnderscore]
def prefixSampleCount {α : Type*} [DecidableEq α] {n : ℕ}
    (X : ℕ → Fin n → α) (m : ℕ) (w : List α) : ℕ :=
  ((Finset.range m).filter fun i ↦ prefixList (X i) w.length = w).card

@[simp, grind =]
theorem prefixSampleCount_zero {α : Type*} [DecidableEq α] {n : ℕ}
    (X : ℕ → Fin n → α) (w : List α) :
    prefixSampleCount X 0 w = 0 := by
  simp [prefixSampleCount]

/-- One-step recurrence for $\mathcal{C}_{m+1}(w)$ upon adding sample `X m`. -/
theorem prefixSampleCount_succ {α : Type*} [DecidableEq α] {n : ℕ}
    (X : ℕ → Fin n → α) (m : ℕ) (w : List α) :
    prefixSampleCount X (m + 1) w =
      prefixSampleCount X m w + if prefixList (X m) w.length = w then 1 else 0 := by
  simp only [prefixSampleCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem, Nat.add_comm]
    simp
  · simp

/-- $\mathcal{C}_m(w)$ never exceeds the sample count `m`. -/
theorem prefixSampleCount_le {α : Type*} [DecidableEq α] {n : ℕ}
    (X : ℕ → Fin n → α) (m : ℕ) (w : List α) :
    prefixSampleCount X m w ≤ m := by
  calc
    prefixSampleCount X m w ≤ (Finset.range m).card := Finset.card_filter_le _ _
    _ = m := Finset.card_range m

/-- Extending a target prefix from `w` to `w ++ [a]` cannot increase $\mathcal{C}_m$. -/
theorem prefixSampleCount_append_singleton_le {α : Type*} [DecidableEq α] {n : ℕ}
    (X : ℕ → Fin n → α) (m : ℕ) (w : List α) (a : α) :
    prefixSampleCount X m (w ++ [a]) ≤ prefixSampleCount X m w := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range, List.length_append, List.length_singleton] at hi ⊢
  refine ⟨hi.1, ?_⟩
  have htake := congrArg (fun l ↦ l.take w.length) hi.2
  rw [prefixList_take, Nat.min_eq_right (Nat.le_succ _), List.take_left] at htake
  exact htake

/-! ### LZ78 Prefix-Tree State and Incremental Parsing -/

/-- State of an LZ78 prefix tree: finite set of phrase nodes `tree` and ordered subsequence
`history u` ($\mathcal{S}(u)$) of symbols observed at context node `u`. -/
@[ext]
structure LZ78State (α : Type*) where
  /-- Set of phrase nodes currently in the prefix tree. -/
  tree : Finset (List α)
  /-- Ordered subsequence $\mathcal{S}(u)$ of symbols observed following context node `u`. -/
  history : List α → List α

attribute [nolint defsWithUnderscore] LZ78State.tree LZ78State.history

/-- Transition count $N(a \mid u) = \mathcal{C}(a \mid \mathcal{S}(u))$ of symbol `a` following
context node `u`. -/
@[nolint defsWithUnderscore]
def LZ78State.counts {α : Type*} [DecidableEq α] (st : LZ78State α) (u : List α) (a : α) : ℕ :=
  symbolCount a (st.history u)

theorem LZ78State.counts_def {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (a : α) :
    st.counts u a = symbolCount a (st.history u) := by rfl

/-- Initial LZ78 state containing only the root phrase `[]` and empty node histories. -/
@[nolint defsWithUnderscore]
def LZ78State.empty (α : Type*) : LZ78State α where
  tree := {[]}
  history := fun _ ↦ []

@[simp]
theorem LZ78State.empty_tree (α : Type*) : (LZ78State.empty α).tree = {[]} := by rfl

@[simp]
theorem LZ78State.empty_history (α : Type*) (u : List α) :
    (LZ78State.empty α).history u = [] := by rfl

@[simp]
theorem LZ78State.empty_counts {α : Type*} [DecidableEq α] (u : List α) (a : α) :
    (LZ78State.empty α).counts u a = 0 := by rfl

/-- Total visit count $\ell(u) = \sum_{a \in \mathcal{A}} N(a \mid u)$ of node `u`. -/
@[nolint defsWithUnderscore]
def LZ78State.nodeVisits {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (u : List α) : ℕ :=
  ∑ a : α, st.counts u a

theorem LZ78State.nodeVisits_eq_length_history {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (u : List α) :
    st.nodeVisits u = (st.history u).length :=
  sum_symbolCount_eq_length (st.history u)

@[simp]
theorem LZ78State.empty_nodeVisits (α : Type*) [Fintype α] [DecidableEq α] (u : List α) :
    (LZ78State.empty α).nodeVisits u = 0 := by
  simp [LZ78State.nodeVisits]

/-- Single incremental LZ78 parsing step at current node `u` reading symbol `a`:
appends `a` to `history u`, advances to `u ++ [a]` if already in `tree`, and otherwise inserts
`u ++ [a]` into `tree` and returns to the root `[]`. -/
@[nolint defsWithUnderscore]
def LZ78State.step {α : Type*} [DecidableEq α] (st : LZ78State α) (u : List α) (a : α) :
    LZ78State α × List α :=
  let history' : List α → List α :=
    fun v ↦ if v = u then st.history v ++ [a] else st.history v
  if u ++ [a] ∈ st.tree then
    ({ tree := st.tree, history := history' }, u ++ [a])
  else
    ({ tree := insert (u ++ [a]) st.tree, history := history' }, [])

@[simp]
theorem LZ78State.step_history {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (a : α) (v : List α) :
    (st.step u a).1.history v = if v = u then st.history v ++ [a] else st.history v := by
  by_cases hmem : u ++ [a] ∈ st.tree <;> simp [LZ78State.step, hmem]

@[simp]
theorem LZ78State.step_counts {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (a : α) (v : List α) (b : α) :
    (st.step u a).1.counts v b =
      st.counts v b + if v = u ∧ b = a then 1 else 0 := by
  simp only [LZ78State.counts, LZ78State.step_history]
  split_ifs with hvu hba <;> simp_all [eq_comm]

@[simp]
theorem LZ78State.step_nodeVisits {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (u : List α) (a : α) (v : List α) :
    (st.step u a).1.nodeVisits v = st.nodeVisits v + if v = u then 1 else 0 := by
  simp only [LZ78State.nodeVisits, LZ78State.step_counts st u a, Finset.sum_add_distrib]
  congr 1
  by_cases hvu : v = u
  · subst hvu
    simp only [true_and, ← Finset.sum_filter, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_singleton]
  · simp [hvu]

theorem LZ78State.step_tree_of_mem {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (a : α) (h : u ++ [a] ∈ st.tree) :
    (st.step u a).1.tree = st.tree ∧ (st.step u a).2 = u ++ [a] := by
  cases st
  simp [LZ78State.step, h]

theorem LZ78State.step_tree_of_notMem {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (a : α) (h : u ++ [a] ∉ st.tree) :
    (st.step u a).1.tree = insert (u ++ [a]) st.tree ∧ (st.step u a).2 = [] := by
  cases st
  simp [LZ78State.step, h]

theorem LZ78State.subset_step_tree {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (a : α) :
    st.tree ⊆ (st.step u a).1.tree := by
  cases st
  dsimp [LZ78State.step]
  split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert _ _

theorem LZ78State.history_isPrefix_step {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (a : α) (v : List α) :
    st.history v <+: (st.step u a).1.history v := by
  rw [LZ78State.step_history]
  split_ifs
  · exact List.prefix_append _ _
  · exact List.prefix_rfl

/-- Parse a list of symbols starting from state `st` and current tree node `u`. -/
@[nolint defsWithUnderscore]
def LZ78State.parseFrom {α : Type*} [DecidableEq α] (st : LZ78State α) (u : List α) :
    List α → LZ78State α × List α
  | [] => (st, u)
  | a :: xs =>
    let res := st.step u a
    res.1.parseFrom res.2 xs

@[simp]
theorem LZ78State.parseFrom_nil {α : Type*} [DecidableEq α] (st : LZ78State α) (u : List α) :
    st.parseFrom u [] = (st, u) := by rfl

@[simp]
theorem LZ78State.parseFrom_cons {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (a : α) (xs : List α) :
    st.parseFrom u (a :: xs) = (st.step u a).1.parseFrom (st.step u a).2 xs := by rfl

theorem LZ78State.parseFrom_append {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (xs ys : List α) :
    st.parseFrom u (xs ++ ys) =
      let res := st.parseFrom u xs
      res.1.parseFrom res.2 ys := by
  induction xs generalizing st u with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem LZ78State.history_isPrefix_parseFrom {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (xs : List α) (v : List α) :
    st.history v <+: (st.parseFrom u xs).1.history v := by
  induction xs generalizing st u with
  | nil => exact List.prefix_rfl
  | cons b xs ih => exact (st.history_isPrefix_step u b v).trans (ih _ _)

/-- Parse a fixed-length sequence `x : Fin n → α` starting at the root node `[]`. -/
@[nolint defsWithUnderscore]
def LZ78State.parseSeq {α : Type*} [DecidableEq α] {n : ℕ}
    (st : LZ78State α) (x : Fin n → α) : LZ78State α :=
  (st.parseFrom [] (List.ofFn x)).1

theorem LZ78State.history_isPrefix_parseSeq {α : Type*} [DecidableEq α] {n : ℕ}
    (st : LZ78State α) (x : Fin n → α) (v : List α) :
    st.history v <+: (st.parseSeq x).history v :=
  st.history_isPrefix_parseFrom [] (List.ofFn x) v

/-- Train an LZ78 prefix tree sequentially over the first `m` sequences `X 0, ..., X (m - 1)`. -/
@[nolint defsWithUnderscore]
def LZ78State.trainCorpus {α : Type*} [DecidableEq α] {n : ℕ}
    (X : ℕ → Fin n → α) : ℕ → LZ78State α
  | 0 => LZ78State.empty α
  | m + 1 => (LZ78State.trainCorpus X m).parseSeq (X m)

@[simp]
theorem LZ78State.trainCorpus_zero {α : Type*} [DecidableEq α] {n : ℕ}
    (X : ℕ → Fin n → α) :
    LZ78State.trainCorpus X 0 = LZ78State.empty α := by rfl

@[simp]
theorem LZ78State.trainCorpus_succ {α : Type*} [DecidableEq α] {n : ℕ}
    (X : ℕ → Fin n → α) (m : ℕ) :
    LZ78State.trainCorpus X (m + 1) = (LZ78State.trainCorpus X m).parseSeq (X m) := by rfl

theorem LZ78State.history_isPrefix_trainCorpus {α : Type*} [DecidableEq α] {n : ℕ}
    (X : ℕ → Fin n → α) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (v : List α) :
    (LZ78State.trainCorpus X m₁).history v <+: (LZ78State.trainCorpus X m₂).history v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => exact List.prefix_rfl
  | succ k ih =>
    exact ih.trans ((LZ78State.trainCorpus X (m₁ + k)).history_isPrefix_parseSeq (X (m₁ + k)) v)

/-- Traverse `st.tree` without mutating it from node `u` along a list of symbols. -/
@[nolint defsWithUnderscore]
def LZ78State.traceList {α : Type*} [DecidableEq α] (st : LZ78State α) (u : List α) :
    List α → List α
  | [] => u
  | a :: xs =>
    let u' := if u ++ [a] ∈ st.tree then u ++ [a] else []
    st.traceList u' xs

@[simp]
theorem LZ78State.traceList_nil {α : Type*} [DecidableEq α] (st : LZ78State α) (u : List α) :
    st.traceList u [] = u := by rfl

@[simp]
theorem LZ78State.traceList_cons {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (a : α) (xs : List α) :
    st.traceList u (a :: xs) =
      st.traceList (if u ++ [a] ∈ st.tree then u ++ [a] else []) xs := by rfl

theorem LZ78State.traceList_append_singleton {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (xs : List α) (a : α) :
    st.traceList u (xs ++ [a]) =
      let u' := st.traceList u xs
      if u' ++ [a] ∈ st.tree then u' ++ [a] else [] := by
  induction xs generalizing u with
  | nil => rfl
  | cons b xs ih => exact ih _

/-- Test-time context node $z_t^m$ reached after traversing `st.tree` from `[]` for `t.val` steps
on test sequence `y : Fin n → α`. -/
@[nolint defsWithUnderscore]
def LZ78State.traceNode {α : Type*} [DecidableEq α] {n : ℕ}
    (st : LZ78State α) (y : Fin n → α) (t : Fin n) : List α :=
  st.traceList [] (prefixList y t.val)

theorem LZ78State.traceNode_def {α : Type*} [DecidableEq α] {n : ℕ}
    (st : LZ78State α) (y : Fin n → α) (t : Fin n) :
    st.traceNode y t = st.traceList [] (prefixList y t.val) := by rfl

/-! ### Tree Invariants and Depth Bound (Remark B.2) -/

/-- A finite set of phrases `T` is a valid depth-`≤ n` prefix tree if it contains the root `[]`,
every node has length `≤ n`, and `T` is closed under taking prefixes. -/
@[nolint defsWithUnderscore]
def IsValidTree {α : Type*} (n : ℕ) (T : Finset (List α)) : Prop :=
  [] ∈ T ∧ (∀ v ∈ T, v.length ≤ n) ∧ (∀ v ∈ T, ∀ k ≤ v.length, v.take k ∈ T)

private lemma isValidTree_step {α : Type*} [DecidableEq α] {n : ℕ}
    {st : LZ78State α} {u : List α} {a : α}
    (hT : IsValidTree n st.tree) (hu : u ∈ st.tree) (hlen : u.length + 1 ≤ n) :
    IsValidTree n (st.step u a).1.tree ∧ (st.step u a).2 ∈ (st.step u a).1.tree := by
  rcases hT with ⟨hroot, hdepth, hpref⟩
  by_cases hmem : u ++ [a] ∈ st.tree
  · rw [(st.step_tree_of_mem u a hmem).1, (st.step_tree_of_mem u a hmem).2]
    exact ⟨⟨hroot, hdepth, hpref⟩, hmem⟩
  · rw [(st.step_tree_of_notMem u a hmem).1, (st.step_tree_of_notMem u a hmem).2]
    refine ⟨⟨Finset.mem_insert_of_mem hroot, ?_, ?_⟩, Finset.mem_insert_of_mem hroot⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · simpa using hlen
      · exact hdepth v hv
    · intro v hv k hk
      rcases Finset.mem_insert.mp hv with rfl | hv
      · simp only [List.length_append, List.length_singleton] at hk
        by_cases hkeq : k = u.length + 1
        · subst hkeq
          have hlen_ua : (u ++ [a]).length = u.length + 1 := by simp
          rw [← hlen_ua, List.take_length]
          exact Finset.mem_insert_self _ _
        · have hkle : k ≤ u.length := by omega
          rw [List.take_append_of_le_length hkle]
          exact Finset.mem_insert_of_mem (hpref u hu k hkle)
      · exact Finset.mem_insert_of_mem (hpref v hv k hk)

private lemma isValidTree_parseFrom {α : Type*} [DecidableEq α] {n : ℕ}
    (st : LZ78State α) (u : List α) (xs : List α)
    (hT : IsValidTree n st.tree) (hu : u ∈ st.tree) (hlen : u.length + xs.length ≤ n) :
    IsValidTree n (st.parseFrom u xs).1.tree ∧
      (st.parseFrom u xs).2 ∈ (st.parseFrom u xs).1.tree := by
  induction xs generalizing st u with
  | nil => exact ⟨hT, hu⟩
  | cons a xs ih =>
    have hstep := isValidTree_step (a := a) hT hu (by simp at hlen; omega)
    refine ih (st.step u a).1 (st.step u a).2 hstep.1 hstep.2 ?_
    dsimp [LZ78State.step]
    split_ifs <;> simp at hlen ⊢ <;> omega

/-- Every LZ78 tree trained on sequences of length `n` is prefix-closed and has depth `≤ n`
(Remark B.2). -/
theorem isValidTree_trainCorpus {α : Type*} [DecidableEq α] {n : ℕ}
    (X : ℕ → Fin n → α) (m : ℕ) :
    IsValidTree n (LZ78State.trainCorpus X m).tree := by
  induction m with
  | zero =>
    refine ⟨by simp, ?_, ?_⟩
    · intro v hv
      simp only [LZ78State.trainCorpus_zero, LZ78State.empty_tree, Finset.mem_singleton] at hv
      subst hv
      simp
    · intro v hv k hk
      simp only [LZ78State.trainCorpus_zero, LZ78State.empty_tree, Finset.mem_singleton] at hv
      subst hv
      simp
  | succ m ih =>
    exact (isValidTree_parseFrom _ [] (List.ofFn (X m)) ih ih.1 (by simp)).1

/-! ### Deterministic Tree Cardinality Bound -/

/-- Maximum number of nodes $\sum_{k=0}^n A^k$ in a prefix tree of depth `≤ n` over an alphabet
of size `A`. -/
@[nolint defsWithUnderscore]
def maxTreeNodes (A n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), A ^ k

/-- Any LZ78 tree trained on length-`n` sequences over a finite alphabet `α` has at most
`maxTreeNodes (Fintype.card α) n` nodes. -/
theorem tree_card_le_maxTreeNodes {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (X : ℕ → Fin n → α) (m : ℕ) :
    (LZ78State.trainCorpus X m).tree.card ≤ maxTreeNodes (Fintype.card α) n := by
  classical
  set T := (LZ78State.trainCorpus X m).tree
  have hvalid := isValidTree_trainCorpus X m
  have hsub : T ⊆ (Finset.range (n + 1)).biUnion (fun k ↦ T.filter fun v ↦ v.length = k) := by
    intro v hv
    refine Finset.mem_biUnion.mpr ⟨v.length, ?_, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hvalid.2.1 v hv))
  calc
    T.card ≤ ((Finset.range (n + 1)).biUnion (fun k ↦ T.filter fun v ↦ v.length = k)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (n + 1), (T.filter fun v ↦ v.length = k).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (n + 1), (Fintype.card α) ^ k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have himg : T.filter (fun v ↦ v.length = k) ⊆
          (Finset.univ : Finset (Fin k → α)).image List.ofFn := by
        intro v hv
        obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hv
        refine Finset.mem_image.mpr ⟨fun i ↦ v[i], Finset.mem_univ _, ?_⟩
        apply List.ext_getElem <;> simp
      calc
        (T.filter fun v ↦ v.length = k).card
            ≤ ((Finset.univ : Finset (Fin k → α)).image List.ofFn).card :=
          Finset.card_le_card himg
        _ ≤ (Finset.univ : Finset (Fin k → α)).card := Finset.card_image_le
        _ = (Fintype.card α) ^ k := by
          rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
    _ = maxTreeNodes (Fintype.card α) n := rfl

/-! ### Prefix Completeness and Test-Time Node Identification -/

private lemma subset_parseFrom_tree {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (xs : List α) :
    st.tree ⊆ (st.parseFrom u xs).1.tree := by
  induction xs generalizing st u with
  | nil => exact Finset.Subset.rfl
  | cons a xs ih =>
    exact Finset.Subset.trans (st.subset_step_tree u a) (ih _ _)

private lemma parseFrom_prefix_insert {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (pref suf : List α)
    (hu_mem : u ∈ st.tree) (hpref : u ++ pref ∉ st.tree) :
    ∃ k < pref.length,
      (u ++ pref).take (u.length + k + 1) ∉ st.tree ∧
      (u ++ pref).take (u.length + k + 1) ∈ (st.parseFrom u (pref ++ suf)).1.tree := by
  induction pref generalizing st u with
  | nil =>
    simp only [List.append_nil] at hpref
    exact False.elim (hpref hu_mem)
  | cons a pref ih =>
    by_cases hmem : u ++ [a] ∈ st.tree
    · have hst' : (st.step u a).1.tree = st.tree := (st.step_tree_of_mem u a hmem).1
      obtain ⟨k, hk, h1, h2⟩ := ih (st.step u a).1 (u ++ [a])
        (by rw [hst']; exact hmem)
        (by rw [hst']; simpa [List.append_assoc] using hpref)
      refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, ?_⟩
      · rw [hst'] at h1
        have hlen : (u ++ [a]).length + k + 1 = u.length + (k + 1) + 1 := by
          simp only [List.length_append, List.length_singleton]
          omega
        have hcat : u ++ [a] ++ pref = u ++ a :: pref := by simp
        rwa [hlen, hcat] at h1
      · simp only [List.cons_append, LZ78State.parseFrom_cons]
        rw [(st.step_tree_of_mem u a hmem).2]
        have hlen : (u ++ [a]).length + k + 1 = u.length + (k + 1) + 1 := by
          simp only [List.length_append, List.length_singleton]
          omega
        have hcat : u ++ [a] ++ pref = u ++ a :: pref := by simp
        rwa [hlen, hcat] at h2
    · refine ⟨0, Nat.zero_lt_succ _, ?_, ?_⟩
      · have htake : (u ++ a :: pref).take (u.length + 0 + 1) = u ++ [a] := by
          have hcat : u ++ a :: pref = (u ++ [a]) ++ pref := by simp
          rw [Nat.add_zero, hcat, ← List.length_singleton (a := a), ← List.length_append,
            List.take_left]
        rwa [htake]
      · simp only [List.cons_append, LZ78State.parseFrom_cons, Nat.add_zero]
        have hins : u ++ [a] ∈ (st.step u a).1.tree := by
          rw [(st.step_tree_of_notMem u a hmem).1]
          exact Finset.mem_insert_self _ _
        have htake : (u ++ a :: pref).take (u.length + 1) = u ++ [a] := by
          have hcat : u ++ a :: pref = (u ++ [a]) ++ pref := by simp
          rw [hcat, ← List.length_singleton (a := a), ← List.length_append, List.take_left]
        rw [htake]
        exact subset_parseFrom_tree _ _ _ hins

private def prefixHitsPos {α : Type*} [DecidableEq α] (T : Finset (List α)) (w : List α) : ℕ :=
  ((Finset.range w.length).filter fun k ↦ w.take (k + 1) ∈ T).card

private lemma prefixHitsPos_mono {α : Type*} [DecidableEq α] {T₁ T₂ : Finset (List α)}
    (h : T₁ ⊆ T₂) (w : List α) :
    prefixHitsPos T₁ w ≤ prefixHitsPos T₂ w := by
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  exact ⟨hk.1, h hk.2⟩

private lemma prefixHitsPos_le {α : Type*} [DecidableEq α] (T : Finset (List α)) (w : List α) :
    prefixHitsPos T w ≤ w.length := by
  calc
    prefixHitsPos T w ≤ (Finset.range w.length).card := Finset.card_filter_le _ _
    _ = w.length := Finset.card_range w.length

private lemma prefixHitsPos_succ_of_match {α : Type*} [DecidableEq α] {n : ℕ}
    (st : LZ78State α) (x : Fin n → α) {w : List α}
    (hmatch : prefixList x w.length = w) (hnot : w ∉ st.tree)
    (hroot : [] ∈ st.tree) :
    prefixHitsPos st.tree w + 1 ≤ prefixHitsPos (st.parseSeq x).tree w := by
  have hdecomp : List.ofFn x = w ++ (List.ofFn x).drop w.length := by
    have htd := List.take_append_drop w.length (List.ofFn x)
    rw [← prefixList_def, hmatch] at htd
    exact htd.symm
  obtain ⟨k, hk, h1, h2⟩ := parseFrom_prefix_insert st [] w ((List.ofFn x).drop w.length)
    hroot (by simpa using hnot)
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at h1 h2
  have hsub : insert k ((Finset.range w.length).filter fun j ↦ w.take (j + 1) ∈ st.tree) ⊆
      (Finset.range w.length).filter fun j ↦ w.take (j + 1) ∈ (st.parseSeq x).tree := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩
      rw [LZ78State.parseSeq, hdecomp]
      exact h2
    · simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨hj.1, subset_parseFrom_tree _ _ _ hj.2⟩
  have hnotmem : k ∉ (Finset.range w.length).filter fun j ↦ w.take (j + 1) ∈ st.tree := by
    simp [h1]
  have hins_card :
      (insert k ((Finset.range w.length).filter fun j ↦ w.take (j + 1) ∈ st.tree)).card =
        prefixHitsPos st.tree w + 1 :=
    Finset.card_insert_of_notMem hnotmem
  exact hins_card ▸ Finset.card_le_card hsub

/-- If prefix `w` (`w.length ≤ n`) occurs at least `w.length` times as a prefix in
`X 0, ..., X (m-1)`, then `w` is a node in `(LZ78State.trainCorpus X m).tree`. -/
theorem prefix_mem_tree_of_le_prefixSampleCount {α : Type*} [DecidableEq α] {n : ℕ}
    (X : ℕ → Fin n → α) (m : ℕ) {w : List α} (_hw : w.length ≤ n)
    (hcnt : w.length ≤ prefixSampleCount X m w) :
    w ∈ (LZ78State.trainCorpus X m).tree := by
  by_contra hnot
  have hinv : ∀ r : ℕ, w ∉ (LZ78State.trainCorpus X r).tree →
      prefixSampleCount X r w ≤ prefixHitsPos (LZ78State.trainCorpus X r).tree w := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hnot_succ
      have hnot_r : w ∉ (LZ78State.trainCorpus X r).tree := fun hmem ↦
        hnot_succ (subset_parseFrom_tree _ [] _ hmem)
      have hih := ih hnot_r
      rw [prefixSampleCount_succ]
      split_ifs with hmatch
      · have hroot := (isValidTree_trainCorpus X r).1
        have hstep := prefixHitsPos_succ_of_match (LZ78State.trainCorpus X r) (X r)
          hmatch hnot_r hroot
        exact (Nat.add_le_add_right hih 1).trans hstep
      · exact hih.trans (prefixHitsPos_mono (subset_parseFrom_tree _ [] _) w)
  have hle1 := hinv m hnot
  have hle2 : prefixHitsPos (LZ78State.trainCorpus X m).tree w < w.length := by
    have hwpos : 0 < w.length := by
      by_contra hzero
      have hnil : w = [] := List.length_eq_zero_iff.mp (by omega)
      subst hnil
      exact hnot (isValidTree_trainCorpus X m).1
    have hsub : ((Finset.range w.length).filter fun k ↦
        w.take (k + 1) ∈ (LZ78State.trainCorpus X m).tree) ⊆
        Finset.range (w.length - 1) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      have hne : k ≠ w.length - 1 := by
        rintro rfl
        have hk1 : w.length - 1 + 1 = w.length := Nat.sub_add_cancel hwpos
        rw [hk1, List.take_length] at hk
        exact hnot hk.2
      omega
    calc
      prefixHitsPos (LZ78State.trainCorpus X m).tree w
          ≤ (Finset.range (w.length - 1)).card := Finset.card_le_card hsub
      _ = w.length - 1 := Finset.card_range _
      _ < w.length := Nat.sub_lt hwpos Nat.one_pos
  omega

/-- When `t.val ≤ prefixSampleCount X m (prefixList y t.val)`, traversing the trained LZ78 tree
from the root for `t.val` steps on `y` reaches `prefixList y t.val` without returning to the
root. -/
theorem traceNode_eq_prefixList {α : Type*} [DecidableEq α] {n : ℕ}
    (X : ℕ → Fin n → α) (m : ℕ) (y : Fin n → α) (t : Fin n)
    (hcnt : t.val ≤ prefixSampleCount X m (prefixList y t.val)) :
    (LZ78State.trainCorpus X m).traceNode y t = prefixList y t.val := by
  have hvalid := isValidTree_trainCorpus X m
  have hmem_t : prefixList y t.val ∈ (LZ78State.trainCorpus X m).tree := by
    refine prefix_mem_tree_of_le_prefixSampleCount X m ?_ ?_
    · rw [prefixList_length_of_le y (Nat.le_of_lt t.isLt)]
      exact Nat.le_of_lt t.isLt
    · rw [prefixList_length_of_le y (Nat.le_of_lt t.isLt)]
      exact hcnt
  have htrace : ∀ k ≤ t.val,
      (LZ78State.trainCorpus X m).traceList [] (prefixList y k) = prefixList y k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt_n : k < n := Nat.lt_of_lt_of_le hk (Nat.le_of_lt t.isLt)
      rw [prefixList_succ y hk_lt_n, LZ78State.traceList_append_singleton,
        ih (Nat.le_of_succ_le hk)]
      dsimp only
      rw [← prefixList_succ y hk_lt_n]
      have hpref_mem : prefixList y (k + 1) ∈ (LZ78State.trainCorpus X m).tree := by
        have htake : (prefixList y t.val).take (k + 1) = prefixList y (k + 1) := by
          rw [prefixList_take, Nat.min_eq_right hk]
        rw [← htake]
        apply hvalid.2.2 _ hmem_t
        rw [prefixList_length_of_le y (Nat.le_of_lt t.isLt)]
        exact hk
      simp [hpref_mem]
  exact htrace t.val (Nat.le_refl _)

/-! ### Deterministic Visit-Count Sandwich Bounds (Fact B.5) -/

private lemma counts_le_parseFrom {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (xs : List α) (w : List α) (a : α) :
    st.counts w a ≤ (st.parseFrom u xs).1.counts w a := by
  induction xs generalizing st u with
  | nil => exact le_rfl
  | cons b xs ih =>
    simp only [LZ78State.parseFrom_cons]
    exact (Nat.le_add_right _ _).trans (by
      rw [← LZ78State.step_counts]
      exact ih _ _)

private lemma nodeVisits_le_parseFrom {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (u : List α) (xs : List α) (w : List α) :
    st.nodeVisits w ≤ (st.parseFrom u xs).1.nodeVisits w := by
  induction xs generalizing st u with
  | nil => exact le_rfl
  | cons b xs ih =>
    simp only [LZ78State.parseFrom_cons]
    exact (Nat.le_add_right _ _).trans (by
      rw [← LZ78State.step_nodeVisits]
      exact ih _ _)

private lemma parseFrom_of_all_prefixes_mem {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (pref : List α)
    (hmem : ∀ k ≤ pref.length, u ++ pref.take k ∈ st.tree) :
    (st.parseFrom u pref).1.tree = st.tree ∧ (st.parseFrom u pref).2 = u ++ pref := by
  induction pref generalizing st u with
  | nil => simp
  | cons a pref ih =>
    have ha : u ++ [a] ∈ st.tree := by
      simpa using hmem 1 (Nat.succ_le_succ (Nat.zero_le _))
    have hstep := st.step_tree_of_mem u a ha
    have hmem' : ∀ k ≤ pref.length, (u ++ [a]) ++ pref.take k ∈ (st.step u a).1.tree := by
      intro k hk
      rw [hstep.1]
      have hcat : (u ++ [a]) ++ pref.take k = u ++ (a :: pref).take (k + 1) := by simp
      rw [hcat]
      exact hmem (k + 1) (Nat.succ_le_succ hk)
    obtain ⟨htree, hcur⟩ := ih (st.step u a).1 (u ++ [a]) hmem'
    rw [hstep.1] at htree
    simp only [LZ78State.parseFrom_cons, hstep.2]
    exact ⟨htree, by simpa [List.append_assoc] using hcur⟩

private lemma parseSeq_counts_succ_of_mem {α : Type*} [DecidableEq α] {n : ℕ}
    (st : LZ78State α) (x : Fin n → α) {w : List α} (_hw : w.length < n) (a : α)
    (hvalid : IsValidTree n st.tree) (hw_mem : w ∈ st.tree)
    (hmatch : prefixList x (w.length + 1) = w ++ [a]) :
    st.counts w a + 1 ≤ (st.parseSeq x).counts w a := by
  have hdecomp : List.ofFn x = w ++ a :: (List.ofFn x).drop (w.length + 1) := by
    have htd := List.take_append_drop (w.length + 1) (List.ofFn x)
    rw [← prefixList_def, hmatch, List.append_assoc, List.singleton_append] at htd
    exact htd.symm
  have hprefs : ∀ k ≤ w.length, [] ++ w.take k ∈ st.tree := by
    intro k hk
    simpa using hvalid.2.2 w hw_mem k hk
  obtain ⟨_, hcur⟩ := parseFrom_of_all_prefixes_mem st [] w hprefs
  rw [List.nil_append] at hcur
  rw [LZ78State.parseSeq, hdecomp, LZ78State.parseFrom_append]
  dsimp only
  rw [hcur, LZ78State.parseFrom_cons]
  have h1 : st.counts w a ≤ (st.parseFrom [] w).1.counts w a :=
    counts_le_parseFrom st [] w w a
  have h2 : (st.parseFrom [] w).1.counts w a + 1 ≤
      ((st.parseFrom [] w).1.step w a).1.counts w a := by
    simp
  exact (Nat.add_le_add_right h1 1).trans (h2.trans (counts_le_parseFrom _ _ _ w a))

private lemma parseSeq_nodeVisits_succ_of_mem {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (st : LZ78State α) (x : Fin n → α) {w : List α} (hw : w.length < n)
    (hvalid : IsValidTree n st.tree) (hw_mem : w ∈ st.tree)
    (hmatch : prefixList x w.length = w) :
    st.nodeVisits w + 1 ≤ (st.parseSeq x).nodeVisits w := by
  have hdecomp : List.ofFn x = w ++ x ⟨w.length, hw⟩ :: (List.ofFn x).drop (w.length + 1) := by
    have hmatch' := prefixList_succ x hw
    rw [hmatch] at hmatch'
    have htd := List.take_append_drop (w.length + 1) (List.ofFn x)
    rw [← prefixList_def, hmatch', List.append_assoc, List.singleton_append] at htd
    exact htd.symm
  have hprefs : ∀ k ≤ w.length, [] ++ w.take k ∈ st.tree := by
    intro k hk
    simpa using hvalid.2.2 w hw_mem k hk
  obtain ⟨_, hcur⟩ := parseFrom_of_all_prefixes_mem st [] w hprefs
  rw [List.nil_append] at hcur
  rw [LZ78State.parseSeq, hdecomp, LZ78State.parseFrom_append]
  dsimp only
  rw [hcur, LZ78State.parseFrom_cons]
  have h1 : st.nodeVisits w ≤ (st.parseFrom [] w).1.nodeVisits w :=
    nodeVisits_le_parseFrom st [] w w
  have h2 : (st.parseFrom [] w).1.nodeVisits w + 1 ≤
      ((st.parseFrom [] w).1.step w (x ⟨w.length, hw⟩)).1.nodeVisits w := by
    simp
  exact (Nat.add_le_add_right h1 1).trans (h2.trans (nodeVisits_le_parseFrom _ _ _ w))

private lemma parseFrom_counts_le_add_length {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (xs : List α) (w : List α) (a : α) :
    (st.parseFrom u xs).1.counts w a ≤ st.counts w a + xs.length := by
  induction xs generalizing st u with
  | nil => simp
  | cons b xs ih =>
    simp only [LZ78State.parseFrom_cons, List.length_cons]
    calc
      ((st.step u b).1.parseFrom (st.step u b).2 xs).1.counts w a
          ≤ (st.step u b).1.counts w a + xs.length := ih _ _
      _ ≤ (st.counts w a + 1) + xs.length := by
          rw [LZ78State.step_counts]
          split_ifs <;> omega
      _ = st.counts w a + (xs.length + 1) := by omega

private lemma parseFrom_nodeVisits_le_add_length {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (u : List α) (xs : List α) (w : List α) :
    (st.parseFrom u xs).1.nodeVisits w ≤ st.nodeVisits w + xs.length := by
  induction xs generalizing st u with
  | nil => simp
  | cons b xs ih =>
    simp only [LZ78State.parseFrom_cons, List.length_cons]
    calc
      ((st.step u b).1.parseFrom (st.step u b).2 xs).1.nodeVisits w
          ≤ (st.step u b).1.nodeVisits w + xs.length := ih _ _
      _ ≤ (st.nodeVisits w + 1) + xs.length := by
          rw [LZ78State.step_nodeVisits]
          split_ifs <;> omega
      _ = st.nodeVisits w + (xs.length + 1) := by omega

private lemma card_filter_range_succ (P : ℕ → Prop) [DecidablePred P] (m : ℕ) :
    ((Finset.range (m + 1)).filter P).card =
      (if P 0 then 1 else 0) + ((Finset.range m).filter fun k ↦ P (k + 1)).card := by
  induction m with
  | zero =>
    rw [Finset.range_one, Finset.filter_singleton]
    split_ifs <;> simp
  | succ m ih =>
    have hlhs : ((Finset.range (m + 1 + 1)).filter P).card =
        (if P (m + 1) then 1 else 0) + ((Finset.range (m + 1)).filter P).card := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hm
      · rw [Finset.card_insert_of_notMem (by simp), Nat.add_comm]
      · simp
    have hrhs : ((Finset.range (m + 1)).filter fun k ↦ P (k + 1)).card =
        (if P (m + 1) then 1 else 0) + ((Finset.range m).filter fun k ↦ P (k + 1)).card := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hm
      · rw [Finset.card_insert_of_notMem (by simp), Nat.add_comm]
      · simp
    omega

private lemma parseFrom_counts_of_card_eq {α : Type*} [DecidableEq α]
    (st : LZ78State α) (u : List α) (xs : List α) (w : List α) (a : α)
    (hcard : (st.parseFrom u xs).1.tree.card = st.tree.card) :
    (st.parseFrom u xs).1.counts w a ≤
      st.counts w a + ((Finset.range xs.length).filter fun j ↦
        u ++ xs.take j = w ∧ xs[j]? = some a).card := by
  induction xs generalizing st u with
  | nil => simp
  | cons b xs ih =>
    have hsub1 : st.tree ⊆ (st.step u b).1.tree := st.subset_step_tree u b
    have hsub2 : (st.step u b).1.tree ⊆ ((st.step u b).1.parseFrom (st.step u b).2 xs).1.tree :=
      subset_parseFrom_tree _ _ _
    have hcard_step : (st.step u b).1.tree.card = st.tree.card :=
      le_antisymm (hcard ▸ Finset.card_le_card hsub2) (Finset.card_le_card hsub1)
    have hmem : u ++ [b] ∈ st.tree := by
      by_contra hnot
      rw [(st.step_tree_of_notMem u b hnot).1, Finset.card_insert_of_notMem hnot] at hcard_step
      omega
    have hstep := st.step_tree_of_mem u b hmem
    have hcard_tail : ((st.step u b).1.parseFrom (u ++ [b]) xs).1.tree.card =
        (st.step u b).1.tree.card := by
      simpa [LZ78State.parseFrom_cons, hstep.2, hcard_step] using hcard
    have hih := ih (st.step u b).1 (u ++ [b]) hcard_tail
    simp only [LZ78State.parseFrom_cons, hstep.2]
    rw [LZ78State.step_counts] at hih
    have hfilter : ((Finset.range (b :: xs).length).filter fun j ↦
        u ++ (b :: xs).take j = w ∧ (b :: xs)[j]? = some a).card =
        (if w = u ∧ a = b then 1 else 0) +
          ((Finset.range xs.length).filter fun j ↦
            (u ++ [b]) ++ xs.take j = w ∧ xs[j]? = some a).card := by
      rw [List.length_cons, card_filter_range_succ]
      congr 1
      · simp [eq_comm]
      · congr 1
        ext j
        rw [Finset.mem_filter, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
        simp [List.append_assoc]
    omega

private lemma parseFrom_nodeVisits_of_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (u : List α) (xs : List α) (w : List α)
    (hcard : (st.parseFrom u xs).1.tree.card = st.tree.card) :
    (st.parseFrom u xs).1.nodeVisits w ≤
      st.nodeVisits w + ((Finset.range xs.length).filter fun j ↦
        u ++ xs.take j = w).card := by
  induction xs generalizing st u with
  | nil => simp
  | cons b xs ih =>
    have hsub1 : st.tree ⊆ (st.step u b).1.tree := st.subset_step_tree u b
    have hsub2 : (st.step u b).1.tree ⊆ ((st.step u b).1.parseFrom (st.step u b).2 xs).1.tree :=
      subset_parseFrom_tree _ _ _
    have hcard_step : (st.step u b).1.tree.card = st.tree.card :=
      le_antisymm (hcard ▸ Finset.card_le_card hsub2) (Finset.card_le_card hsub1)
    have hmem : u ++ [b] ∈ st.tree := by
      by_contra hnot
      rw [(st.step_tree_of_notMem u b hnot).1, Finset.card_insert_of_notMem hnot] at hcard_step
      omega
    have hstep := st.step_tree_of_mem u b hmem
    have hcard_tail : ((st.step u b).1.parseFrom (u ++ [b]) xs).1.tree.card =
        (st.step u b).1.tree.card := by
      simpa [LZ78State.parseFrom_cons, hstep.2, hcard_step] using hcard
    have hih := ih (st.step u b).1 (u ++ [b]) hcard_tail
    simp only [LZ78State.parseFrom_cons, hstep.2]
    rw [LZ78State.step_nodeVisits] at hih
    have hfilter : ((Finset.range (b :: xs).length).filter fun j ↦
        u ++ (b :: xs).take j = w).card =
        (if w = u then 1 else 0) +
          ((Finset.range xs.length).filter fun j ↦
            (u ++ [b]) ++ xs.take j = w).card := by
      rw [List.length_cons, card_filter_range_succ]
      congr 1
      · simp [eq_comm]
      · congr 1
        ext j
        rw [Finset.mem_filter, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
        simp [List.append_assoc]
    omega

private lemma parseSeq_counts_of_card_eq {α : Type*} [DecidableEq α] {n : ℕ}
    (st : LZ78State α) (x : Fin n → α) {w : List α} (_hw : w.length < n) (a : α)
    (hcard : (st.parseSeq x).tree.card = st.tree.card) :
    (st.parseSeq x).counts w a ≤
      st.counts w a + if prefixList x (w.length + 1) = w ++ [a] then 1 else 0 := by
  have hbase := parseFrom_counts_of_card_eq st [] (List.ofFn x) w a hcard
  have hcard_le : ((Finset.range (List.ofFn x).length).filter fun j ↦
      [] ++ (List.ofFn x).take j = w ∧ (List.ofFn x)[j]? = some a).card ≤
      if prefixList x (w.length + 1) = w ++ [a] then 1 else 0 := by
    split_ifs with hmatch
    · have hsub : ((Finset.range (List.ofFn x).length).filter fun j ↦
          [] ++ (List.ofFn x).take j = w ∧ (List.ofFn x)[j]? = some a) ⊆ {w.length} := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range, List.length_ofFn, List.nil_append] at hj
        have hlen := congrArg List.length hj.2.1
        simp only [List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt hj.1)] at hlen
        exact Finset.mem_singleton.mpr hlen
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hemp : ((Finset.range (List.ofFn x).length).filter fun j ↦
          [] ++ (List.ofFn x).take j = w ∧ (List.ofFn x)[j]? = some a) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, List.length_ofFn, List.nil_append,
          Finset.notMem_empty, iff_false, not_and]
        intro hj htake hget
        have hlen := congrArg List.length htake
        simp only [List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt hj)] at hlen
        subst hlen
        simp only [List.getElem?_ofFn, hj, ↓reduceDIte, Option.some.injEq] at hget
        apply hmatch
        rw [prefixList_succ x hj, prefixList_def, htake, hget]
      rw [hemp, Finset.card_empty]
  exact hbase.trans (Nat.add_le_add_left hcard_le _)

private lemma parseSeq_nodeVisits_of_card_eq {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (st : LZ78State α) (x : Fin n → α) {w : List α} (_hw : w.length < n)
    (hcard : (st.parseSeq x).tree.card = st.tree.card) :
    (st.parseSeq x).nodeVisits w ≤
      st.nodeVisits w + if prefixList x w.length = w then 1 else 0 := by
  have hbase := parseFrom_nodeVisits_of_card_eq st [] (List.ofFn x) w hcard
  have hcard_le : ((Finset.range (List.ofFn x).length).filter fun j ↦
      [] ++ (List.ofFn x).take j = w).card ≤
      if prefixList x w.length = w then 1 else 0 := by
    split_ifs with hmatch
    · have hsub : ((Finset.range (List.ofFn x).length).filter fun j ↦
          [] ++ (List.ofFn x).take j = w) ⊆ {w.length} := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range, List.length_ofFn, List.nil_append] at hj
        have hlen := congrArg List.length hj.2
        simp only [List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt hj.1)] at hlen
        exact Finset.mem_singleton.mpr hlen
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hemp : ((Finset.range (List.ofFn x).length).filter fun j ↦
          [] ++ (List.ofFn x).take j = w) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, List.length_ofFn, List.nil_append,
          Finset.notMem_empty, iff_false, not_and]
        intro hj htake
        have hlen := congrArg List.length htake
        simp only [List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt hj)] at hlen
        subst hlen
        exact hmatch htake
      rw [hemp, Finset.card_empty]
  exact hbase.trans (Nat.add_le_add_left hcard_le _)

/-- Deterministic lower and upper sandwich bounds on transition counts $N(a \mid w)$ in terms of
the empirical prefix count $\mathcal{C}_m(w \cdot a)$ (Fact B.5). -/
theorem counts_sandwich_bounds {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (X : ℕ → Fin n → α) (m : ℕ) {w : List α} (hw : w.length < n) (a : α) :
    prefixSampleCount X m (w ++ [a]) ≤ (LZ78State.trainCorpus X m).counts w a + w.length ∧
      (LZ78State.trainCorpus X m).counts w a ≤
        prefixSampleCount X m (w ++ [a]) + n * maxTreeNodes (Fintype.card α) n := by
  constructor
  · have hinv : ∀ r : ℕ,
        prefixSampleCount X r (w ++ [a]) ≤
          (LZ78State.trainCorpus X r).counts w a +
            prefixHitsPos (LZ78State.trainCorpus X r).tree w := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [prefixSampleCount_succ]
        have hlen_wa : (w ++ [a]).length = w.length + 1 := by simp
        rw [hlen_wa]
        split_ifs with hmatch
        · by_cases hw_mem : w ∈ (LZ78State.trainCorpus X r).tree
          · have hcnt_step := parseSeq_counts_succ_of_mem (LZ78State.trainCorpus X r) (X r)
              hw a (isValidTree_trainCorpus X r) hw_mem hmatch
            have hhits_step := prefixHitsPos_mono
              (subset_parseFrom_tree (LZ78State.trainCorpus X r) [] (List.ofFn (X r))) w
            change prefixSampleCount X r (w ++ [a]) + 1 ≤
              ((LZ78State.trainCorpus X r).parseSeq (X r)).counts w a +
                prefixHitsPos ((LZ78State.trainCorpus X r).parseSeq (X r)).tree w
            have h1 : prefixSampleCount X r (w ++ [a]) + 1 ≤
                ((LZ78State.trainCorpus X r).counts w a + 1) +
                  prefixHitsPos (LZ78State.trainCorpus X r).tree w := by
              omega
            exact h1.trans (Nat.add_le_add hcnt_step hhits_step)
          · have hmatch_w : prefixList (X r) w.length = w := by
              have htake := congrArg (fun l ↦ l.take w.length) hmatch
              rw [prefixList_take, Nat.min_eq_right (Nat.le_succ _), List.take_left] at htake
              exact htake
            have hhits_step := prefixHitsPos_succ_of_match (LZ78State.trainCorpus X r) (X r)
              hmatch_w hw_mem (isValidTree_trainCorpus X r).1
            have hcnt_step := counts_le_parseFrom (LZ78State.trainCorpus X r) []
              (List.ofFn (X r)) w a
            change prefixSampleCount X r (w ++ [a]) + 1 ≤
              ((LZ78State.trainCorpus X r).parseSeq (X r)).counts w a +
                prefixHitsPos ((LZ78State.trainCorpus X r).parseSeq (X r)).tree w
            have h1 : prefixSampleCount X r (w ++ [a]) + 1 ≤
                (LZ78State.trainCorpus X r).counts w a +
                  (prefixHitsPos (LZ78State.trainCorpus X r).tree w + 1) := by
              omega
            exact h1.trans (Nat.add_le_add hcnt_step hhits_step)
        · have hcnt_step := counts_le_parseFrom (LZ78State.trainCorpus X r) []
            (List.ofFn (X r)) w a
          have hhits_step := prefixHitsPos_mono
            (subset_parseFrom_tree (LZ78State.trainCorpus X r) [] (List.ofFn (X r))) w
          change prefixSampleCount X r (w ++ [a]) + 0 ≤
            ((LZ78State.trainCorpus X r).parseSeq (X r)).counts w a +
              prefixHitsPos ((LZ78State.trainCorpus X r).parseSeq (X r)).tree w
          exact (Nat.add_zero _ ▸ ih).trans (Nat.add_le_add hcnt_step hhits_step)
    exact (hinv m).trans (Nat.add_le_add_left (prefixHitsPos_le _ w) _)
  · have hinv : ∀ r : ℕ,
        (LZ78State.trainCorpus X r).counts w a + n ≤
          prefixSampleCount X r (w ++ [a]) + n * (LZ78State.trainCorpus X r).tree.card := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hsub : (LZ78State.trainCorpus X r).tree ⊆
            ((LZ78State.trainCorpus X r).parseSeq (X r)).tree :=
          subset_parseFrom_tree _ [] _
        have hcard_le : (LZ78State.trainCorpus X r).tree.card ≤
            ((LZ78State.trainCorpus X r).parseSeq (X r)).tree.card :=
          Finset.card_le_card hsub
        by_cases hcard_eq :
            ((LZ78State.trainCorpus X r).parseSeq (X r)).tree.card =
              (LZ78State.trainCorpus X r).tree.card
        · have hstep := parseSeq_counts_of_card_eq
            (LZ78State.trainCorpus X r) (X r) hw a hcard_eq
          have hlen_wa : (w ++ [a]).length = w.length + 1 := by simp
          rw [LZ78State.trainCorpus_succ, prefixSampleCount_succ, hlen_wa, hcard_eq]
          omega
        · have hcard_lt : (LZ78State.trainCorpus X r).tree.card + 1 ≤
              ((LZ78State.trainCorpus X r).parseSeq (X r)).tree.card := by omega
          have hstep : ((LZ78State.trainCorpus X r).parseSeq (X r)).counts w a ≤
              (LZ78State.trainCorpus X r).counts w a + n := by
            simpa [LZ78State.parseSeq] using parseFrom_counts_le_add_length
              (LZ78State.trainCorpus X r) [] (List.ofFn (X r)) w a
          have hmul : n * ((LZ78State.trainCorpus X r).tree.card + 1) ≤
              n * ((LZ78State.trainCorpus X r).parseSeq (X r)).tree.card :=
            Nat.mul_le_mul_left n hcard_lt
          have hmul_add : n * ((LZ78State.trainCorpus X r).tree.card + 1) =
              n * (LZ78State.trainCorpus X r).tree.card + n := by
            rw [Nat.mul_add, Nat.mul_one]
          rw [LZ78State.trainCorpus_succ, prefixSampleCount_succ]
          omega
    have htree := tree_card_le_maxTreeNodes X m
    have hmul : n * (LZ78State.trainCorpus X m).tree.card ≤
        n * maxTreeNodes (Fintype.card α) n :=
      Nat.mul_le_mul_left n htree
    have hm := hinv m
    omega

/-- Deterministic lower and upper sandwich bounds on node visit counts $\ell(w)$ in terms of
the empirical prefix count $\mathcal{C}_m(w)$ (Fact B.5). -/
theorem nodeVisits_sandwich_bounds {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (X : ℕ → Fin n → α) (m : ℕ) {w : List α} (hw : w.length < n) :
    prefixSampleCount X m w ≤ (LZ78State.trainCorpus X m).nodeVisits w + w.length ∧
      (LZ78State.trainCorpus X m).nodeVisits w ≤
        prefixSampleCount X m w + n * maxTreeNodes (Fintype.card α) n := by
  constructor
  · have hinv : ∀ r : ℕ,
        prefixSampleCount X r w ≤
          (LZ78State.trainCorpus X r).nodeVisits w +
            prefixHitsPos (LZ78State.trainCorpus X r).tree w := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [prefixSampleCount_succ]
        split_ifs with hmatch
        · by_cases hw_mem : w ∈ (LZ78State.trainCorpus X r).tree
          · have hvis_step := parseSeq_nodeVisits_succ_of_mem (LZ78State.trainCorpus X r) (X r)
              hw (isValidTree_trainCorpus X r) hw_mem hmatch
            have hhits_step := prefixHitsPos_mono
              (subset_parseFrom_tree (LZ78State.trainCorpus X r) [] (List.ofFn (X r))) w
            change prefixSampleCount X r w + 1 ≤
              ((LZ78State.trainCorpus X r).parseSeq (X r)).nodeVisits w +
                prefixHitsPos ((LZ78State.trainCorpus X r).parseSeq (X r)).tree w
            have h1 : prefixSampleCount X r w + 1 ≤
                ((LZ78State.trainCorpus X r).nodeVisits w + 1) +
                  prefixHitsPos (LZ78State.trainCorpus X r).tree w := by
              omega
            exact h1.trans (Nat.add_le_add hvis_step hhits_step)
          · have hhits_step := prefixHitsPos_succ_of_match (LZ78State.trainCorpus X r) (X r)
              hmatch hw_mem (isValidTree_trainCorpus X r).1
            have hvis_step := nodeVisits_le_parseFrom (LZ78State.trainCorpus X r) []
              (List.ofFn (X r)) w
            change prefixSampleCount X r w + 1 ≤
              ((LZ78State.trainCorpus X r).parseSeq (X r)).nodeVisits w +
                prefixHitsPos ((LZ78State.trainCorpus X r).parseSeq (X r)).tree w
            have h1 : prefixSampleCount X r w + 1 ≤
                (LZ78State.trainCorpus X r).nodeVisits w +
                  (prefixHitsPos (LZ78State.trainCorpus X r).tree w + 1) := by
              omega
            exact h1.trans (Nat.add_le_add hvis_step hhits_step)
        · have hvis_step := nodeVisits_le_parseFrom (LZ78State.trainCorpus X r) []
            (List.ofFn (X r)) w
          have hhits_step := prefixHitsPos_mono
            (subset_parseFrom_tree (LZ78State.trainCorpus X r) [] (List.ofFn (X r))) w
          change prefixSampleCount X r w + 0 ≤
            ((LZ78State.trainCorpus X r).parseSeq (X r)).nodeVisits w +
              prefixHitsPos ((LZ78State.trainCorpus X r).parseSeq (X r)).tree w
          exact (Nat.add_zero _ ▸ ih).trans (Nat.add_le_add hvis_step hhits_step)
    exact (hinv m).trans (Nat.add_le_add_left (prefixHitsPos_le _ w) _)
  · have hinv : ∀ r : ℕ,
        (LZ78State.trainCorpus X r).nodeVisits w + n ≤
          prefixSampleCount X r w + n * (LZ78State.trainCorpus X r).tree.card := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hsub : (LZ78State.trainCorpus X r).tree ⊆
            ((LZ78State.trainCorpus X r).parseSeq (X r)).tree :=
          subset_parseFrom_tree _ [] _
        have hcard_le : (LZ78State.trainCorpus X r).tree.card ≤
            ((LZ78State.trainCorpus X r).parseSeq (X r)).tree.card :=
          Finset.card_le_card hsub
        by_cases hcard_eq :
            ((LZ78State.trainCorpus X r).parseSeq (X r)).tree.card =
              (LZ78State.trainCorpus X r).tree.card
        · have hstep := parseSeq_nodeVisits_of_card_eq
            (LZ78State.trainCorpus X r) (X r) hw hcard_eq
          rw [LZ78State.trainCorpus_succ, prefixSampleCount_succ, hcard_eq]
          omega
        · have hcard_lt : (LZ78State.trainCorpus X r).tree.card + 1 ≤
              ((LZ78State.trainCorpus X r).parseSeq (X r)).tree.card := by omega
          have hstep : ((LZ78State.trainCorpus X r).parseSeq (X r)).nodeVisits w ≤
              (LZ78State.trainCorpus X r).nodeVisits w + n := by
            simpa [LZ78State.parseSeq] using parseFrom_nodeVisits_le_add_length
              (LZ78State.trainCorpus X r) [] (List.ofFn (X r)) w
          have hmul : n * ((LZ78State.trainCorpus X r).tree.card + 1) ≤
              n * ((LZ78State.trainCorpus X r).parseSeq (X r)).tree.card :=
            Nat.mul_le_mul_left n hcard_lt
          have hmul_add : n * ((LZ78State.trainCorpus X r).tree.card + 1) =
              n * (LZ78State.trainCorpus X r).tree.card + n := by
            rw [Nat.mul_add, Nat.mul_one]
          rw [LZ78State.trainCorpus_succ, prefixSampleCount_succ]
          omega
    have htree := tree_card_le_maxTreeNodes X m
    have hmul : n * (LZ78State.trainCorpus X m).tree.card ≤
        n * maxTreeNodes (Fintype.card α) n :=
      Nat.mul_le_mul_left n htree
    have hm := hinv m
    omega

end Papers.arxiv_2503_17654
end
