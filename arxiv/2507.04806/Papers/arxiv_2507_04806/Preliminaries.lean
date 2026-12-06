module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Gennian Ge, "On the Maximum Size of
   Codes Under the Damerau-Levenshtein Metric", arXiv:2507.04806 (v1),
   https://arxiv.org/abs/2507.04806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Sublists

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Deletion Balls, Adjacent Transpositions, and Deletion-Transposition Balls

This module formalizes Section II (words, subsequences, substrings, $s$-deletion balls, adjacent
transpositions, $t$-transposition balls, simultaneous transpositions, Example II.1, the
$s$-deletion-$t$-transposition ball $\mathcal{B}_{s,t}(\mathbf{x})$, and Lemma II.1) of Zuo Ye and
Gennian Ge, "On the Maximum Size of Codes Under the Damerau-Levenshtein Metric"
(`arXiv:2507.04806v1`), under standard Lean axioms.

## Main declarations

- **Words, subsequences, substrings, and $s$-deletion balls**:
  `wordsOfLength`, `mem_wordsOfLength`, `card_wordsOfLength`, `subseqByIndices`, `substring1`,
  `delBall`, `mem_delBall`, `delBall_zero`, `mem_delBall_one_iff_exists_eraseIdx`, `delBall_add`,
  `delBallSet`.
- **Adjacent transpositions, $t$-transposition balls, and simultaneous transpositions**:
  `transpose0`, `transpose1`, `CanTranspose0`, `CanTranspose1`, `length_transpose0`,
  `getElem_transpose0_left`, `getElem_transpose0_right`, `getElem_transpose0_of_ne`,
  `transpose0_transpose0`, `transSphere1`, `mem_transSphere1_iff`, `mem_transSphere1_iff_append`,
  `transSphere`, `transBall`, `transBallSet`, `self_mem_transBall`, `transBall_zero`,
  `transBall_one_eq`, `transBall_add_subset`, `transBall_biUnion_transBall`, `simulTranspose`,
  `simulTransSphere`, `simulTransSphereStrict`, `simulTransSphere_subset_transSphere`,
  `example_simulTransSphere`.
- **The $s$-deletion-$t$-transposition ball $\mathcal{B}_{s,t}(\mathbf{x})$ and commutation of
  deletions and transpositions (Lemma II.1)**:
  `HasDelTransSeq`, `delTransSphere`, `delTransBall`, `delTransBall_eq_transBallSet_delBall`,
  `delBallSet_transBall_subset_transBallSet_delBall`,
  `transBallSet_delBall_eq_delBallSet_transBall_fin_two`, `lem_order_counterexample_012`,
  `lem_order_ii_counterexample_const`, `exists_delBallSet_transBall_ssubset`.

## Source correspondence

- Section II (`\label{sec_preliminary}`, lines 118–160):
  - Words, subsequences, substrings, and $\mathcal{D}_s(\mathbf{x})$: `wordsOfLength`,
    `subseqByIndices`, `substring1`, `delBall`, `delBallSet`.
  - Adjacent transpositions $T(\mathbf{x}, k)$, $\mathcal{T}_t(\mathbf{x})$, and
    $\mathcal{T}_{\le t}(\mathbf{x})$: `transpose0`, `transpose1`, `CanTranspose0`, `CanTranspose1`,
    `transSphere1`, `transSphere`, `transBall`, `transBallSet`.
  - Simultaneous transpositions and Example II.1 (lines 127–130): `simulTranspose`,
    `simulTransSphere`, `simulTransSphereStrict`, `example_simulTransSphere`.
  - $\mathcal{B}_{s,t}(\mathbf{x})$ and Lemma II.1 (`\label{lem_order}`, lines 133–160):
    `HasDelTransSeq`, `delTransBall`, `delTransBall_eq_transBallSet_delBall`,
    `delBallSet_transBall_subset_transBallSet_delBall`,
    `transBallSet_delBall_eq_delBallSet_transBall_fin_two`, `lem_order_counterexample_012`,
    `lem_order_ii_counterexample_const`, `exists_delBallSet_transBall_ssubset`.

## Formalization notes

- In Lemma II.1(ii) (`\label{lem_order}`, line 149), the statement writes
  "if $q > 2$, it holds that $\mathcal{D}_s(\mathcal{T}_{\le t}(\mathbf{x})) \subsetneq
  \mathcal{T}_{\le t}(\mathcal{D}_s(\mathbf{x}))$" after introducing universally quantified
  $\mathbf{x} \in \Sigma_q^n$. As shown by the proof of Lemma II.1(ii) (lines 159–160: "When
  $q > 2$, it is not necessary that $\mathcal{T}_{\le t}(\mathcal{D}_s(\mathbf{x})) \subseteq
  \mathcal{D}_s(\mathcal{T}_{\le t}(\mathbf{x}))$. For a counterexample, let $\mathbf{x} = 012$
  and $\mathbf{y} = 20 \in \mathcal{T}_{\le 1}(\mathcal{D}_1(\mathbf{x}))$"), the universal
  inclusion $\mathcal{D}_s(\mathcal{T}_{\le t}(\mathbf{x})) \subseteq
  \mathcal{T}_{\le t}(\mathcal{D}_s(\mathbf{x}))$ holds for all $\mathbf{x}$
  (`delBallSet_transBall_subset_transBallSet_delBall`), whereas strictness holds existentially
  (`lem_order_counterexample_012`, `exists_delBallSet_transBall_ssubset`) and does not hold for
  constant words $\mathbf{x} = a^n$ (`lem_order_ii_counterexample_const`).
-/

@[expose] public section

open scoped Finset BigOperators List

namespace Papers.arxiv_2507_04806

/-! ### Section 1: Alphabet, words, subsequences, substrings, and $s$-deletion balls -/

/-- The finite set $\Sigma_q^n$ of all $q$-ary words of length $n$ over $\mathrm{Fin}\ q$. -/
def wordsOfLength (q : ℕ) : ℕ → Finset (List (Fin q))
  | 0 => {[]}
  | n + 1 =>
    (Finset.univ : Finset (Fin q)).biUnion fun a ↦
      (wordsOfLength q n).image (List.cons a)

/-- Definitional unfolding of `wordsOfLength`. -/
theorem wordsOfLength_def (q n : ℕ) :
    wordsOfLength q n = match n with
      | 0 => {[]}
      | m + 1 =>
        (Finset.univ : Finset (Fin q)).biUnion fun a ↦
          (wordsOfLength q m).image (List.cons a) := by
  cases n <;> rfl

@[simp, grind =]
theorem wordsOfLength_zero (q : ℕ) : wordsOfLength q 0 = {[]} := rfl

@[simp, grind =]
theorem mem_wordsOfLength {q n : ℕ} {x : List (Fin q)} :
    x ∈ wordsOfLength q n ↔ x.length = n := by
  induction n generalizing x with
  | zero =>
    simp [wordsOfLength]
  | succ n ih =>
    cases x with
    | nil =>
      simp [wordsOfLength]
    | cons a xs =>
      simp [wordsOfLength, ih]

@[simp, grind =]
theorem card_wordsOfLength (q n : ℕ) : #(wordsOfLength q n) = q ^ n := by
  induction n with
  | zero =>
    simp [wordsOfLength]
  | succ n ih =>
    rw [wordsOfLength_def, Finset.card_biUnion]
    · have hcard : ∀ a : Fin q,
          #((wordsOfLength q n).image (List.cons a)) = #(wordsOfLength q n) :=
        fun a ↦ Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
      simp [hcard, ih, pow_succ, Nat.mul_comm]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxa hxb
      rcases Finset.mem_image.mp hxa with ⟨xs, _, rfl⟩
      rcases Finset.mem_image.mp hxb with ⟨ys, _, hEq⟩
      exact hab (List.cons.inj hEq).1.symm

/-- The subsequence $\mathbf{x}_I$ of $\mathbf{x}$ at 1-indexed positions in
$I \subseteq \mathbb{N}$ taken in increasing order. -/
def subseqByIndices {α : Type*} (x : List α) (I : Finset ℕ) : List α :=
  ((List.finRange x.length).filter (fun i : Fin x.length ↦ decide (i.val + 1 ∈ I))).map
    (fun i : Fin x.length ↦ x[i.val])

/-- Definitional unfolding of `subseqByIndices`. -/
theorem subseqByIndices_def {α : Type*} (x : List α) (I : Finset ℕ) :
    subseqByIndices x I =
      ((List.finRange x.length).filter (fun i : Fin x.length ↦ decide (i.val + 1 ∈ I))).map
        (fun i : Fin x.length ↦ x[i.val]) := rfl

/-- Any indexed subsequence $\mathbf{x}_I$ is a sublist of $\mathbf{x}$. -/
theorem subseqByIndices_sublist {α : Type*} (x : List α) (I : Finset ℕ) :
    subseqByIndices x I <+ x := by
  have hmap : (List.finRange x.length).map (fun i : Fin x.length ↦ x[i.val]) = x := by
    apply List.ext_getElem
    · simp
    · intro idx _ _
      simp
  calc
    subseqByIndices x I <+ (List.finRange x.length).map (fun i : Fin x.length ↦ x[i.val]) :=
      List.filter_sublist.map _
    _ = x := hmap

/-- The 1-indexed contiguous substring $\mathbf{x}_{[i,j]}$ of $\mathbf{x}$, returning `[]` when
$j = i - 1$ for $i \ge 1$. -/
def substring1 {α : Type*} (x : List α) (i j : ℕ) : List α :=
  (x.drop (i - 1)).take (j + 1 - i)

/-- Definitional unfolding of `substring1`. -/
theorem substring1_def {α : Type*} (x : List α) (i j : ℕ) :
    substring1 x i j = (x.drop (i - 1)).take (j + 1 - i) := rfl

/-- When $j = i - 1$ (with $i \ge 1$), $\mathbf{x}_{[i, i-1]}$ is the empty sequence $\epsilon$. -/
@[simp, grind =]
theorem substring1_self_sub_one {α : Type*} (x : List α) {i : ℕ} (hi : 1 ≤ i) :
    substring1 x i (i - 1) = [] := by
  have hzero : i - 1 + 1 - i = 0 := by omega
  simp [substring1, hzero]

/-- Any contiguous substring $\mathbf{x}_{[i,j]}$ is a sublist of $\mathbf{x}$. -/
theorem substring1_sublist {α : Type*} (x : List α) (i j : ℕ) :
    substring1 x i j <+ x :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

/-- The $s$-deletion ball $\mathcal{D}_s(\mathbf{x})$ centered at $\mathbf{x}$, consisting of all
subsequences of $\mathbf{x}$ obtained by deleting exactly $s$ symbols. -/
def delBall {α : Type*} [DecidableEq α] (s : ℕ) (x : List α) : Finset (List α) :=
  x.sublists.toFinset.filter (fun y ↦ y.length + s = x.length)

/-- Definitional unfolding of `delBall`. -/
theorem delBall_def {α : Type*} [DecidableEq α] (s : ℕ) (x : List α) :
    delBall s x = x.sublists.toFinset.filter (fun y ↦ y.length + s = x.length) := rfl

@[simp, grind =]
theorem mem_delBall {α : Type*} [DecidableEq α] {s : ℕ} {x y : List α} :
    y ∈ delBall s x ↔ y <+ x ∧ y.length + s = x.length := by
  simp [delBall]

@[simp, grind =]
theorem delBall_zero {α : Type*} [DecidableEq α] (x : List α) :
    delBall 0 x = {x} := by
  ext y
  simp only [mem_delBall, Finset.mem_singleton]
  exact ⟨fun ⟨hsub, hlen⟩ ↦ hsub.eq_of_length hlen,
    fun h ↦ by subst h; exact ⟨List.Sublist.refl _, rfl⟩⟩

@[simp, grind =]
theorem delBall_one_nil {α : Type*} [DecidableEq α] :
    delBall 1 ([] : List α) = ∅ := by
  ext y
  simp

/-- Structural characterization of $1$-deletion on a non-empty list `a :: x`. -/
theorem mem_delBall_one_cons_iff {α : Type*} [DecidableEq α] {a : α} {x y : List α} :
    y ∈ delBall 1 (a :: x) ↔ y = x ∨ ∃ y' ∈ delBall 1 x, y = a :: y' := by
  rw [mem_delBall]
  constructor
  · rintro ⟨hsub, hlen⟩
    cases hsub with
    | cons _ h =>
      simp only [List.length_cons] at hlen
      exact Or.inl (h.eq_of_length (by omega))
    | @cons_cons y' _ _ h =>
      simp only [List.length_cons] at hlen
      exact Or.inr ⟨y', mem_delBall.mpr ⟨h, by omega⟩, rfl⟩
  · rintro (rfl | ⟨y', hy', rfl⟩)
    · exact ⟨List.sublist_cons_self a y, rfl⟩
    · rcases mem_delBall.mp hy' with ⟨hsub, hlen⟩
      exact ⟨hsub.cons_cons a, by simp [hlen]⟩

/-- A word $\mathbf{y}$ belongs to $\mathcal{D}_1(\mathbf{x})$ if and only if $\mathbf{y}$ is
obtained by erasing a single index $i < |\mathbf{x}|$ from $\mathbf{x}$. -/
theorem mem_delBall_one_iff_exists_eraseIdx {α : Type*} [DecidableEq α] {x y : List α} :
    y ∈ delBall 1 x ↔ ∃ i < x.length, y = x.eraseIdx i := by
  induction x generalizing y with
  | nil =>
    simp
  | cons a xs ih =>
    rw [mem_delBall_one_cons_iff]
    constructor
    · rintro (rfl | ⟨y', hy', rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · rcases ih.mp hy' with ⟨i, hi, rfl⟩
        exact ⟨i + 1, by simp [hi], rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero =>
        exact Or.inl rfl
      | succ i =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
        exact Or.inr ⟨xs.eraseIdx i, ih.mpr ⟨i, hi, rfl⟩, rfl⟩

/-- Single deletion characterized by splitting $\mathbf{x} = \mathbf{l} ++ c :: \mathbf{r}$ and
$\mathbf{y} = \mathbf{l} ++ \mathbf{r}$. -/
theorem mem_delBall_one_iff_insert {α : Type*} [DecidableEq α] {x y : List α} :
    y ∈ delBall 1 x ↔ ∃ l r : List α, ∃ c : α, y = l ++ r ∧ x = l ++ c :: r := by
  induction x generalizing y with
  | nil =>
    simp
  | cons a xs ih =>
    rw [mem_delBall_one_cons_iff]
    constructor
    · rintro (hEq | ⟨y', hy', rfl⟩)
      · exact ⟨[], xs, a, hEq, rfl⟩
      · rcases ih.mp hy' with ⟨l, r, c, rfl, rfl⟩
        exact ⟨a :: l, r, c, rfl, rfl⟩
    · rintro ⟨l, r, c, hy, hx⟩
      cases l with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hy hx
        rcases hx with ⟨rfl, rfl⟩
        exact Or.inl hy
      | cons d l =>
        simp only [List.cons_append, List.cons.injEq] at hy hx
        rcases hx with ⟨rfl, rfl⟩
        subst hy
        exact Or.inr ⟨l ++ r, ih.mpr ⟨l, r, c, rfl, rfl⟩, rfl⟩

/-- Single deletion on a concatenation $\mathbf{u} ++ \mathbf{v}$ deletes a symbol from either
$\mathbf{u}$ or $\mathbf{v}$. -/
theorem mem_delBall_one_append_iff {α : Type*} [DecidableEq α] {u v z : List α} :
    z ∈ delBall 1 (u ++ v) ↔
      (∃ u' ∈ delBall 1 u, z = u' ++ v) ∨ (∃ v' ∈ delBall 1 v, z = u ++ v') := by
  induction u generalizing z with
  | nil =>
    simp
  | cons a us ih =>
    rw [List.cons_append, mem_delBall_one_cons_iff]
    constructor
    · rintro (rfl | ⟨z', hz', rfl⟩)
      · exact Or.inl ⟨us, mem_delBall_one_cons_iff.mpr (Or.inl rfl), rfl⟩
      · rcases ih.mp hz' with (⟨u', hu', rfl⟩ | ⟨v', hv', rfl⟩)
        · exact Or.inl ⟨a :: u', mem_delBall_one_cons_iff.mpr (Or.inr ⟨u', hu', rfl⟩), rfl⟩
        · exact Or.inr ⟨v', hv', rfl⟩
    · rintro (⟨u', hu', rfl⟩ | ⟨v', hv', rfl⟩)
      · rcases mem_delBall_one_cons_iff.mp hu' with (rfl | ⟨u'', hu'', rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨u'' ++ v, ih.mpr (Or.inl ⟨u'', hu'', rfl⟩), rfl⟩
      · exact Or.inr ⟨us ++ v', ih.mpr (Or.inr ⟨v', hv', rfl⟩), rfl⟩

/-- Sequential composition of deletion balls: $\mathcal{D}_{s_1 + s_2}(\mathbf{x}) =
\bigcup_{\mathbf{z} \in \mathcal{D}_{s_1}(\mathbf{x})} \mathcal{D}_{s_2}(\mathbf{z})$. -/
theorem delBall_add {α : Type*} [DecidableEq α] (s₁ s₂ : ℕ) (x : List α) :
    delBall (s₁ + s₂) x = (delBall s₁ x).biUnion (delBall s₂) := by
  ext y
  simp only [mem_delBall, Finset.mem_biUnion]
  constructor
  · rintro ⟨hsub, hlen⟩
    have hex :
        ∃ z : List α,
          (z <+ x ∧ z.length + s₁ = x.length) ∧ y <+ z ∧ y.length + s₂ = z.length := by
      induction hsub generalizing s₁ s₂ with
      | slnil =>
        have hs1 : s₁ = 0 := by omega
        have hs2 : s₂ = 0 := by omega
        subst hs1 hs2
        exact ⟨[], ⟨List.Sublist.slnil, rfl⟩, List.Sublist.slnil, rfl⟩
      | @cons ys xs a hsub ih =>
        simp only [List.length_cons] at hlen
        cases s₁ with
        | zero =>
          exact ⟨a :: xs, ⟨List.Sublist.refl _, rfl⟩, hsub.cons a, by simp; omega⟩
        | succ s₁ =>
          rcases ih s₁ s₂ (by omega) with ⟨z, ⟨hzx, hzlen⟩, hyz, hylen⟩
          exact ⟨z, ⟨hzx.cons a, by simp; omega⟩, hyz, hylen⟩
      | @cons_cons ys xs a hsub ih =>
        simp only [List.length_cons] at hlen
        rcases ih s₁ s₂ (by omega) with ⟨z, ⟨hzx, hzlen⟩, hyz, hylen⟩
        exact ⟨a :: z, ⟨hzx.cons_cons a, by simp; omega⟩, hyz.cons_cons a, by simp; omega⟩
    exact hex
  · rintro ⟨z, ⟨hzx, hzlen⟩, hyz, hylen⟩
    exact ⟨hyz.trans hzx, by omega⟩

/-- The $s$-deletion neighborhood $\mathcal{D}_s(\mathcal{S}) = \bigcup_{\mathbf{x} \in \mathcal{S}}
\mathcal{D}_s(\mathbf{x})$ of a finite set of words $\mathcal{S}$. -/
def delBallSet {α : Type*} [DecidableEq α] (s : ℕ) (S : Finset (List α)) : Finset (List α) :=
  S.biUnion (delBall s)

/-- Definitional unfolding of `delBallSet`. -/
theorem delBallSet_def {α : Type*} [DecidableEq α] (s : ℕ) (S : Finset (List α)) :
    delBallSet s S = S.biUnion (delBall s) := rfl

@[simp, grind =]
theorem mem_delBallSet {α : Type*} [DecidableEq α] {s : ℕ} {S : Finset (List α)} {y : List α} :
    y ∈ delBallSet s S ↔ ∃ x ∈ S, y ∈ delBall s x :=
  Finset.mem_biUnion

@[simp, grind =]
theorem delBallSet_singleton {α : Type*} [DecidableEq α] (s : ℕ) (x : List α) :
    delBallSet s {x} = delBall s x := by
  simp [delBallSet]

@[simp, grind =]
theorem delBallSet_zero {α : Type*} [DecidableEq α] (S : Finset (List α)) :
    delBallSet 0 S = S := by
  ext y
  simp [delBallSet]

theorem delBallSet_delBallSet {α : Type*} [DecidableEq α] (s₁ s₂ : ℕ) (S : Finset (List α)) :
    delBallSet s₂ (delBallSet s₁ S) = delBallSet (s₁ + s₂) S := by
  ext y
  simp only [delBallSet, delBall_add, Finset.mem_biUnion]
  tauto

/-! ### Section 2: Adjacent transpositions, $t$-transposition balls, and simultaneous
transpositions -/

/-- 0-indexed adjacent transposition swapping positions $i$ and $i + 1$ of $\mathbf{x}$ when
$i + 1 < |\mathbf{x}|$ (and returning $\mathbf{x}$ otherwise). -/
def transpose0 {α : Type*} (x : List α) (i : ℕ) : List α :=
  if h : i + 1 < x.length then
    x.take i ++ [x[i + 1], x[i]] ++ x.drop (i + 2)
  else
    x

/-- Definitional unfolding of `transpose0`. -/
theorem transpose0_def {α : Type*} (x : List α) (i : ℕ) :
    transpose0 x i =
      if h : i + 1 < x.length then
        x.take i ++ [x[i + 1], x[i]] ++ x.drop (i + 2)
      else
        x := rfl

/-- 1-indexed adjacent transposition $T(\mathbf{x}, k)$ swapping positions $k$ and $k + 1$
($1 \le k < |\mathbf{x}|$). -/
def transpose1 {α : Type*} (x : List α) (k : ℕ) : List α :=
  transpose0 x (k - 1)

/-- Definitional unfolding of `transpose1`. -/
theorem transpose1_def {α : Type*} (x : List α) (k : ℕ) :
    transpose1 x k = transpose0 x (k - 1) := rfl

/-- A 0-indexed position $i$ is an active adjacent transposition site in $\mathbf{x}$ if
$i + 1 < |\mathbf{x}|$ and $x_i \ne x_{i+1}$. -/
def CanTranspose0 {α : Type*} (x : List α) (i : ℕ) : Prop :=
  ∃ h : i + 1 < x.length, x[i] ≠ x[i + 1]

/-- Definitional unfolding of `CanTranspose0`. -/
theorem canTranspose0_def {α : Type*} (x : List α) (i : ℕ) :
    CanTranspose0 x i ↔ ∃ h : i + 1 < x.length, x[i] ≠ x[i + 1] := Iff.rfl

instance {α : Type*} [DecidableEq α] (x : List α) (i : ℕ) : Decidable (CanTranspose0 x i) :=
  inferInstanceAs (Decidable (∃ h : i + 1 < x.length, x[i] ≠ x[i + 1]))

/-- A 1-indexed position $k$ is an active adjacent transposition site in $\mathbf{x}$ if
$1 \le k < n$ and the $k$-th and $(k+1)$-st entries of $\mathbf{x}$ are distinct. -/
def CanTranspose1 {α : Type*} (x : List α) (k : ℕ) : Prop :=
  1 ≤ k ∧ CanTranspose0 x (k - 1)

/-- Definitional unfolding of `CanTranspose1`. -/
theorem canTranspose1_def {α : Type*} (x : List α) (k : ℕ) :
    CanTranspose1 x k ↔ 1 ≤ k ∧ CanTranspose0 x (k - 1) := Iff.rfl

instance {α : Type*} [DecidableEq α] (x : List α) (k : ℕ) : Decidable (CanTranspose1 x k) :=
  inferInstanceAs (Decidable (1 ≤ k ∧ CanTranspose0 x (k - 1)))

@[simp, grind =]
theorem length_transpose0 {α : Type*} (x : List α) (i : ℕ) :
    (transpose0 x i).length = x.length := by
  unfold transpose0
  split_ifs with h
  · simp
    omega
  · rfl

@[simp, grind =]
theorem length_transpose1 {α : Type*} (x : List α) (k : ℕ) :
    (transpose1 x k).length = x.length :=
  length_transpose0 x (k - 1)

theorem transpose0_of_not_lt {α : Type*} (x : List α) {i : ℕ} (h : ¬(i + 1 < x.length)) :
    transpose0 x i = x := by
  unfold transpose0
  split_ifs
  rfl

/-- Splitting characterization of $\mathbf{x}$ and `transpose0 x i` around indices $i$ and $i+1$. -/
theorem transpose0_eq_split {α : Type*} (x : List α) {i : ℕ} (h : i + 1 < x.length) :
    x = x.take i ++ x[i] :: x[i + 1] :: x.drop (i + 2) ∧
      transpose0 x i = x.take i ++ x[i + 1] :: x[i] :: x.drop (i + 2) := by
  constructor
  · conv_lhs => rw [← List.take_append_drop i x]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]
  · simp [transpose0, h, List.append_assoc]

/-- `transpose0` on $\mathbf{u} ++ a :: b :: \mathbf{v}$ at position $|\mathbf{u}|$ swaps $a$ and
$b$. -/
@[simp, grind =]
theorem transpose0_append_cons_cons {α : Type*} (u v : List α) (a b : α) :
    transpose0 (u ++ a :: b :: v) u.length = u ++ b :: a :: v := by
  have hlt : u.length + 1 < (u ++ a :: b :: v).length := by simp
  have htake : (u ++ a :: b :: v).take u.length = u := by simp
  have hdrop : (u ++ a :: b :: v).drop (u.length + 2) = v := by
    have : u ++ a :: b :: v = (u ++ [a, b]) ++ v := by simp
    rw [this, show u.length + 2 = (u ++ [a, b]).length by simp, List.drop_left]
  have h0 : (u ++ a :: b :: v)[u.length]'(by simp) = a := by simp
  have h1 : (u ++ a :: b :: v)[u.length + 1]'hlt = b := by
    rw [List.getElem_append_right (by omega)]
    simp
  unfold transpose0
  simp [htake, hdrop, h0, h1]

@[simp, grind =]
theorem getElem_transpose0_left {α : Type*} (x : List α) {i : ℕ} (h : i + 1 < x.length) :
    (transpose0 x i)[i]'(by simp; omega) = x[i + 1] := by
  have hsp := (transpose0_eq_split x h).2
  have hlen : (x.take i).length = i := List.length_take_of_le (by omega)
  conv_lhs =>
    arg 1
    rw [hsp]
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

@[simp, grind =]
theorem getElem_transpose0_right {α : Type*} (x : List α) {i : ℕ} (h : i + 1 < x.length) :
    (transpose0 x i)[i + 1]'(by simp; omega) = x[i] := by
  have hsp := (transpose0_eq_split x h).2
  have hlen : (x.take i).length = i := List.length_take_of_le (by omega)
  have hmin : min i x.length = i := Nat.min_eq_left (by omega)
  conv_lhs =>
    arg 1
    rw [hsp]
  rw [List.getElem_append_right (by omega)]
  simp [hmin]

theorem getElem_transpose0_of_ne {α : Type*} (x : List α) (i : ℕ) {j : ℕ}
    (hj : j < x.length) (hji : j ≠ i) (hji1 : j ≠ i + 1) :
    (transpose0 x i)[j]'(by simp [hj]) = x[j] := by
  by_cases h : i + 1 < x.length
  · have hsp := (transpose0_eq_split x h).2
    have hlen : (x.take i).length = i := List.length_take_of_le (by omega)
    have hmin : min i x.length = i := Nat.min_eq_left (by omega)
    conv_lhs =>
      arg 1
      rw [hsp]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by omega), List.getElem_take]
    · have hgt : i + 2 ≤ j := by omega
      rw [List.getElem_append_right (by omega)]
      have hidx : j - min i x.length = (j - (i + 2)) + 2 := by omega
      have hget : (x[i + 1] :: x[i] :: x.drop (i + 2))[j - min i x.length]'(by simp; omega) =
          (x.drop (i + 2))[j - (i + 2)]'(by simp; omega) := by
        simp [hidx]
      simp only [List.length_take]
      rw [hget, List.getElem_drop]
      simp [Nat.add_sub_of_le hgt]
  · simp [transpose0_of_not_lt x h]

/-- Adjacent transposition at the same position is an involution. -/
@[simp, grind =]
theorem transpose0_transpose0 {α : Type*} (x : List α) (i : ℕ) :
    transpose0 (transpose0 x i) i = x := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hj : j < x.length := by simpa using hj2
    by_cases h : i + 1 < x.length
    · have h' : i + 1 < (transpose0 x i).length := by simpa using h
      by_cases hji : j = i
      · subst hji
        rw [getElem_transpose0_left _ h', getElem_transpose0_right x h]
      · by_cases hji1 : j = i + 1
        · subst hji1
          rw [getElem_transpose0_right _ h', getElem_transpose0_left x h]
        · rw [getElem_transpose0_of_ne _ i (by simpa using hj) hji hji1,
            getElem_transpose0_of_ne x i hj hji hji1]
    · simp [transpose0_of_not_lt _ h]

theorem transpose0_ne_self_of_canTranspose0 {α : Type*} {x : List α} {i : ℕ}
    (h : CanTranspose0 x i) : transpose0 x i ≠ x := by
  rcases h with ⟨hlt, hne⟩
  intro hEq
  have hget : (transpose0 x i)[i]'(by simp; omega) = x[i]'(by omega) := by
    simp [hEq]
  rw [getElem_transpose0_left x hlt] at hget
  exact hne hget.symm

theorem canTranspose0_transpose0 {α : Type*} {x : List α} {i : ℕ}
    (h : CanTranspose0 x i) : CanTranspose0 (transpose0 x i) i := by
  rcases h with ⟨hlt, hne⟩
  refine ⟨by simpa using hlt, ?_⟩
  rw [getElem_transpose0_left x hlt, getElem_transpose0_right x hlt]
  exact hne.symm

/-- Non-overlapping transpositions preserve validity of each other. -/
theorem canTranspose0_transpose0_of_disjoint {α : Type*} {x : List α} {i j : ℕ}
    (hdisj : i + 2 ≤ j ∨ j + 2 ≤ i) (hj : CanTranspose0 x j) :
    CanTranspose0 (transpose0 x i) j := by
  rcases hj with ⟨hlt, hne⟩
  refine ⟨by simpa using hlt, ?_⟩
  rw [getElem_transpose0_of_ne x i (by omega) (by omega) (by omega),
    getElem_transpose0_of_ne x i hlt (by omega) (by omega)]
  exact hne

/-- The $1$-transposition sphere $\mathcal{T}_1(\mathbf{x})$ of all sequences obtained from
$\mathbf{x}$ by a single active adjacent transposition. -/
def transSphere1 {α : Type*} [DecidableEq α] (x : List α) : Finset (List α) :=
  ((Finset.range (x.length - 1)).filter (CanTranspose0 x)).image (transpose0 x)

/-- Definitional unfolding of `transSphere1`. -/
theorem transSphere1_def {α : Type*} [DecidableEq α] (x : List α) :
    transSphere1 x =
      ((Finset.range (x.length - 1)).filter (CanTranspose0 x)).image (transpose0 x) := rfl

theorem mem_transSphere1_iff {α : Type*} [DecidableEq α] {x y : List α} :
    y ∈ transSphere1 x ↔ ∃ i, CanTranspose0 x i ∧ y = transpose0 x i := by
  simp only [transSphere1, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨_, hval⟩, rfl⟩
    exact ⟨i, hval, rfl⟩
  · rintro ⟨i, hval, rfl⟩
    rcases hval with ⟨hlt, hne⟩
    exact ⟨i, ⟨by omega, ⟨hlt, hne⟩⟩, rfl⟩

/-- Decomposition characterization of $\mathbf{y} \in \mathcal{T}_1(\mathbf{x})$:
$\mathbf{x} = \mathbf{u} ++ a :: b :: \mathbf{v}$ and
$\mathbf{y} = \mathbf{u} ++ b :: a :: \mathbf{v}$ with $a \ne b$. -/
theorem mem_transSphere1_iff_append {α : Type*} [DecidableEq α] {x y : List α} :
    y ∈ transSphere1 x ↔
      ∃ u v : List α, ∃ a b : α, a ≠ b ∧ x = u ++ a :: b :: v ∧ y = u ++ b :: a :: v := by
  rw [mem_transSphere1_iff]
  constructor
  · rintro ⟨i, ⟨hlt, hne⟩, rfl⟩
    rcases transpose0_eq_split x hlt with ⟨hx, htx⟩
    exact ⟨x.take i, x.drop (i + 2), x[i], x[i + 1], hne, hx, htx⟩
  · rintro ⟨u, v, a, b, hne, rfl, rfl⟩
    refine ⟨u.length, ?_, (transpose0_append_cons_cons u v a b).symm⟩
    refine ⟨by simp, ?_⟩
    have h0 : (u ++ a :: b :: v)[u.length]'(by simp) = a := by simp
    have h1 : (u ++ a :: b :: v)[u.length + 1]'(by simp) = b := by
      rw [List.getElem_append_right (by omega)]
      simp
    simpa [h0, h1] using hne

/-- Symmetry of the single-transposition sphere: $\mathbf{x} \in \mathcal{T}_1(\mathbf{y}) \iff
\mathbf{y} \in \mathcal{T}_1(\mathbf{x})$. -/
theorem mem_transSphere1_comm {α : Type*} [DecidableEq α] {x y : List α} :
    x ∈ transSphere1 y ↔ y ∈ transSphere1 x := by
  simp only [mem_transSphere1_iff_append]
  constructor <;> rintro ⟨u, v, a, b, hne, h1, h2⟩ <;> exact ⟨u, v, b, a, hne.symm, h2, h1⟩

@[simp]
theorem self_notMem_transSphere1 {α : Type*} [DecidableEq α] (x : List α) :
    x ∉ transSphere1 x := by
  rw [mem_transSphere1_iff]
  rintro ⟨i, hval, hEq⟩
  exact transpose0_ne_self_of_canTranspose0 hval hEq.symm

theorem length_eq_of_mem_transSphere1 {α : Type*} [DecidableEq α] {x y : List α}
    (h : y ∈ transSphere1 x) : y.length = x.length := by
  rcases mem_transSphere1_iff.mp h with ⟨i, _, rfl⟩
  exact length_transpose0 x i

/-- The $t$-transposition sphere $\mathcal{T}_t(\mathbf{x})$ of all sequences obtained by applying
exactly $t$ sequential adjacent transpositions to $\mathbf{x}$. -/
def transSphere {α : Type*} [DecidableEq α] : ℕ → List α → Finset (List α)
  | 0, x => {x}
  | t + 1, x => (transSphere t x).biUnion transSphere1

/-- Definitional unfolding of `transSphere`. -/
theorem transSphere_def {α : Type*} [DecidableEq α] (t : ℕ) (x : List α) :
    transSphere t x = match t with
      | 0 => {x}
      | m + 1 => (transSphere m x).biUnion transSphere1 := by
  cases t <;> rfl

@[simp, grind =]
theorem transSphere_zero {α : Type*} [DecidableEq α] (x : List α) :
    transSphere 0 x = {x} := rfl

@[simp, grind =]
theorem transSphere_succ {α : Type*} [DecidableEq α] (t : ℕ) (x : List α) :
    transSphere (t + 1) x = (transSphere t x).biUnion transSphere1 := rfl

@[grind =]
theorem transSphere_one {α : Type*} [DecidableEq α] (x : List α) :
    transSphere 1 x = transSphere1 x := by
  simp [transSphere]

theorem transSphere_add {α : Type*} [DecidableEq α] (t₁ t₂ : ℕ) (x : List α) :
    transSphere (t₁ + t₂) x = (transSphere t₁ x).biUnion (transSphere t₂) := by
  induction t₂ with
  | zero =>
    ext y
    simp
  | succ t₂ ih =>
    rw [Nat.add_succ, transSphere_succ, ih]
    ext y
    simp only [Finset.mem_biUnion, transSphere_succ]
    tauto

theorem length_eq_of_mem_transSphere {α : Type*} [DecidableEq α] {t : ℕ} {x y : List α}
    (h : y ∈ transSphere t x) : y.length = x.length := by
  induction t generalizing y with
  | zero =>
    simp only [transSphere_zero, Finset.mem_singleton] at h
    rw [h]
  | succ t ih =>
    rcases Finset.mem_biUnion.mp h with ⟨z, hz, hy⟩
    rw [length_eq_of_mem_transSphere1 hy, ih hz]

/-- The $t$-transposition ball $\mathcal{T}_{\le t}(\mathbf{x}) = \bigcup_{i=0}^t
\mathcal{T}_i(\mathbf{x})$ of all sequences obtained from $\mathbf{x}$ by at most $t$ adjacent
transpositions. -/
def transBall {α : Type*} [DecidableEq α] (t : ℕ) (x : List α) : Finset (List α) :=
  (Finset.range (t + 1)).biUnion (fun i ↦ transSphere i x)

/-- Definitional unfolding of `transBall`. -/
theorem transBall_def {α : Type*} [DecidableEq α] (t : ℕ) (x : List α) :
    transBall t x = (Finset.range (t + 1)).biUnion (fun i ↦ transSphere i x) := rfl

/-- The $t$-transposition neighborhood $\mathcal{T}_{\le t}(\mathcal{S}) =
\bigcup_{\mathbf{x} \in \mathcal{S}} \mathcal{T}_{\le t}(\mathbf{x})$ of a finite set of words
$\mathcal{S}$. -/
def transBallSet {α : Type*} [DecidableEq α] (t : ℕ) (S : Finset (List α)) : Finset (List α) :=
  S.biUnion (transBall t)

/-- Definitional unfolding of `transBallSet`. -/
theorem transBallSet_def {α : Type*} [DecidableEq α] (t : ℕ) (S : Finset (List α)) :
    transBallSet t S = S.biUnion (transBall t) := rfl

@[simp, grind =]
theorem mem_transBall {α : Type*} [DecidableEq α] {t : ℕ} {x y : List α} :
    y ∈ transBall t x ↔ ∃ i ≤ t, y ∈ transSphere i x := by
  simp only [transBall, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]

@[simp, grind =]
theorem mem_transBallSet {α : Type*} [DecidableEq α] {t : ℕ} {S : Finset (List α)} {y : List α} :
    y ∈ transBallSet t S ↔ ∃ x ∈ S, y ∈ transBall t x :=
  Finset.mem_biUnion

theorem self_mem_transBall {α : Type*} [DecidableEq α] (t : ℕ) (x : List α) :
    x ∈ transBall t x :=
  mem_transBall.mpr ⟨0, Nat.zero_le t, by simp⟩

@[simp, grind =]
theorem transBall_zero {α : Type*} [DecidableEq α] (x : List α) :
    transBall 0 x = {x} := by
  ext y
  simp [mem_transBall]

@[simp, grind =]
theorem transBallSet_zero {α : Type*} [DecidableEq α] (S : Finset (List α)) :
    transBallSet 0 S = S := by
  ext y
  simp [transBallSet]

@[simp, grind =]
theorem transBallSet_singleton {α : Type*} [DecidableEq α] (t : ℕ) (x : List α) :
    transBallSet t {x} = transBall t x := by
  simp [transBallSet]

theorem transBall_one_eq {α : Type*} [DecidableEq α] (x : List α) :
    transBall 1 x = insert x (transSphere1 x) := by
  ext y
  simp only [mem_transBall, Finset.mem_insert]
  constructor
  · rintro ⟨i, hi, hy⟩
    interval_cases i
    · left
      simpa using hy
    · right
      simpa using hy
  · rintro (rfl | hy)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simpa using hy⟩

theorem transSphere_subset_transBall {α : Type*} [DecidableEq α] {i t : ℕ} (h : i ≤ t)
    (x : List α) : transSphere i x ⊆ transBall t x := by
  intro y hy
  exact mem_transBall.mpr ⟨i, h, hy⟩

theorem transBall_mono {α : Type*} [DecidableEq α] {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (x : List α) :
    transBall t₁ x ⊆ transBall t₂ x := by
  intro y hy
  rcases mem_transBall.mp hy with ⟨i, hi, hyi⟩
  exact mem_transBall.mpr ⟨i, hi.trans h, hyi⟩

theorem transBall_add_subset {α : Type*} [DecidableEq α] (t₁ t₂ : ℕ) (x : List α) :
    (transBall t₁ x).biUnion (transBall t₂) ⊆ transBall (t₁ + t₂) x := by
  intro y hy
  rcases Finset.mem_biUnion.mp hy with ⟨z, hz, hyz⟩
  rcases mem_transBall.mp hz with ⟨i₁, hi₁, hzi₁⟩
  rcases mem_transBall.mp hyz with ⟨i₂, hi₂, hyi₂⟩
  refine mem_transBall.mpr ⟨i₁ + i₂, Nat.add_le_add hi₁ hi₂, ?_⟩
  rw [transSphere_add]
  exact Finset.mem_biUnion.mpr ⟨z, hzi₁, hyi₂⟩

theorem transBall_biUnion_transBall {α : Type*} [DecidableEq α] (t₁ t₂ : ℕ) (x : List α) :
    (transBall t₁ x).biUnion (transBall t₂) = transBall (t₁ + t₂) x := by
  apply Finset.Subset.antisymm (transBall_add_subset t₁ t₂ x)
  intro y hy
  rcases mem_transBall.mp hy with ⟨i, hi, hyi⟩
  by_cases hi1 : i ≤ t₁
  · exact Finset.mem_biUnion.mpr ⟨y, mem_transBall.mpr ⟨i, hi1, hyi⟩, self_mem_transBall t₂ y⟩
  · have hsplit : i = t₁ + (i - t₁) := by omega
    rw [hsplit, transSphere_add] at hyi
    rcases Finset.mem_biUnion.mp hyi with ⟨z, hz, hyz⟩
    exact Finset.mem_biUnion.mpr
      ⟨z, mem_transBall.mpr ⟨t₁, le_rfl, hz⟩, mem_transBall.mpr ⟨i - t₁, by omega, hyz⟩⟩

theorem transBallSet_transBallSet {α : Type*} [DecidableEq α] (t₁ t₂ : ℕ)
    (S : Finset (List α)) :
    transBallSet t₂ (transBallSet t₁ S) = transBallSet (t₁ + t₂) S := by
  ext y
  simp only [transBallSet, ← transBall_biUnion_transBall, Finset.mem_biUnion]
  tauto

theorem length_eq_of_mem_transBall {α : Type*} [DecidableEq α] {t : ℕ} {x y : List α}
    (h : y ∈ transBall t x) : y.length = x.length := by
  rcases mem_transBall.mp h with ⟨i, _, hy⟩
  exact length_eq_of_mem_transSphere hy

/-- Apply a list of 0-indexed adjacent transpositions sequentially to $\mathbf{x}$. -/
def simulTranspose {α : Type*} (x : List α) (ks : List ℕ) : List α :=
  ks.foldl transpose0 x

/-- Definitional unfolding of `simulTranspose`. -/
theorem simulTranspose_def {α : Type*} (x : List α) (ks : List ℕ) :
    simulTranspose x ks = ks.foldl transpose0 x := rfl

/-- The set of sequences obtained from $\mathbf{x}$ by $t$ mutually non-overlapping simultaneous
adjacent transpositions (gap $|k_i - k_j| \ge 2$ between distinct transposition positions so the
transposed pairs $\{k_i, k_i + 1\}$ are pairwise disjoint). -/
def simulTransSphere {α : Type*} [DecidableEq α] (t : ℕ) (x : List α) : Finset (List α) :=
  (((List.range (x.length - 1)).sublists.filter (fun ks ↦
    ks.length = t ∧ ks.Pairwise (fun a b ↦ a + 2 ≤ b) ∧
      ∀ k ∈ ks, CanTranspose0 x k)).map (simulTranspose x)).toFinset

/-- Definitional unfolding of `simulTransSphere`. -/
theorem simulTransSphere_def {α : Type*} [DecidableEq α] (t : ℕ) (x : List α) :
    simulTransSphere t x =
      (((List.range (x.length - 1)).sublists.filter (fun ks ↦
        ks.length = t ∧ ks.Pairwise (fun a b ↦ a + 2 ≤ b) ∧
          ∀ k ∈ ks, CanTranspose0 x k)).map (simulTranspose x)).toFinset := rfl

/-- The strict-gap simultaneous transposition sphere requiring $|k_i - k_j| > 2$ for $i \ne j$. -/
def simulTransSphereStrict {α : Type*} [DecidableEq α] (t : ℕ) (x : List α) :
    Finset (List α) :=
  (((List.range (x.length - 1)).sublists.filter (fun ks ↦
    ks.length = t ∧ ks.Pairwise (fun a b ↦ a + 2 < b) ∧
      ∀ k ∈ ks, CanTranspose0 x k)).map (simulTranspose x)).toFinset

/-- Definitional unfolding of `simulTransSphereStrict`. -/
theorem simulTransSphereStrict_def {α : Type*} [DecidableEq α] (t : ℕ) (x : List α) :
    simulTransSphereStrict t x =
      (((List.range (x.length - 1)).sublists.filter (fun ks ↦
        ks.length = t ∧ ks.Pairwise (fun a b ↦ a + 2 < b) ∧
          ∀ k ∈ ks, CanTranspose0 x k)).map (simulTranspose x)).toFinset := rfl

theorem simulTransSphereStrict_subset_simulTransSphere {α : Type*} [DecidableEq α]
    (t : ℕ) (x : List α) :
    simulTransSphereStrict t x ⊆ simulTransSphere t x := by
  intro y hy
  simp only [simulTransSphereStrict, simulTransSphere, List.mem_toFinset, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at hy ⊢
  rcases hy with ⟨ks, ⟨hsub, hlen, hpw, hval⟩, rfl⟩
  exact ⟨ks, ⟨hsub, hlen, hpw.imp (fun h ↦ Nat.le_of_lt h), hval⟩, rfl⟩

private theorem simulTranspose_mem_transSphere {α : Type*} [DecidableEq α]
    (ks : List ℕ) (x : List α) (hpw : ks.Pairwise (fun a b ↦ a + 2 ≤ b))
    (hval : ∀ k ∈ ks, CanTranspose0 x k) :
    simulTranspose x ks ∈ transSphere ks.length x := by
  induction ks generalizing x with
  | nil =>
    simp [simulTranspose]
  | cons k ks ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hk, hpw'⟩
    have hkval : CanTranspose0 x k := hval k List.mem_cons_self
    have hmem1 : transpose0 x k ∈ transSphere 1 x := by
      rw [transSphere_one, mem_transSphere1_iff]
      exact ⟨k, hkval, rfl⟩
    have hval' : ∀ j ∈ ks, CanTranspose0 (transpose0 x k) j := by
      intro j hj
      exact canTranspose0_transpose0_of_disjoint (Or.inl (hk j hj))
        (hval j (List.mem_cons_of_mem k hj))
    have hrec := ih (transpose0 x k) hpw' hval'
    have hlen : (k :: ks).length = 1 + ks.length := by simp [Nat.add_comm]
    rw [hlen, transSphere_add]
    exact Finset.mem_biUnion.mpr ⟨transpose0 x k, hmem1, hrec⟩

/-- Every word obtained by $t$ simultaneous transpositions belongs to
$\mathcal{T}_t(\mathbf{x})$. -/
theorem simulTransSphere_subset_transSphere {α : Type*} [DecidableEq α] (t : ℕ) (x : List α) :
    simulTransSphere t x ⊆ transSphere t x := by
  intro y hy
  simp only [simulTransSphere, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hy
  rcases hy with ⟨ks, ⟨_, rfl, hpw, hval⟩, rfl⟩
  exact simulTranspose_mem_transSphere ks x hpw hval

/-- Example II.1: for $\mathbf{x} = 01021 \in \Sigma_3^5$, $10012$ is obtained by two simultaneous
transpositions, whereas $01102 \in \mathcal{T}_2(\mathbf{x})$ cannot result from two simultaneous
transpositions. -/
theorem example_simulTransSphere :
    let x : List (Fin 3) := [0, 1, 0, 2, 1]
    ([1, 0, 0, 1, 2] : List (Fin 3)) ∈ simulTransSphereStrict 2 x ∧
      ([1, 0, 0, 1, 2] : List (Fin 3)) ∈ simulTransSphere 2 x ∧
      ([0, 1, 1, 0, 2] : List (Fin 3)) ∈ transSphere 2 x ∧
      ([0, 1, 1, 0, 2] : List (Fin 3)) ∉ simulTransSphere 2 x := by
  decide

/-! ### Section 3: The $s$-deletion-$t$-transposition ball $\mathcal{B}_{s,t}(\mathbf{x})$ and
Lemma II.1 -/

/-- `HasDelTransSeq s t x y` holds if $\mathbf{y}$ is obtained from $\mathbf{x}$ by an arbitrary
interleaved sequence of $s$ single deletions and $t$ single adjacent transpositions. -/
inductive HasDelTransSeq {α : Type*} [DecidableEq α] : ℕ → ℕ → List α → List α → Prop
  | refl (x : List α) : HasDelTransSeq 0 0 x x
  | del {s t : ℕ} {x y z : List α} :
      HasDelTransSeq s t x y → z ∈ delBall 1 y → HasDelTransSeq (s + 1) t x z
  | trans {s t : ℕ} {x y z : List α} :
      HasDelTransSeq s t x y → z ∈ transSphere1 y → HasDelTransSeq s (t + 1) x z

/-- The finset of words obtained from $\mathbf{x}$ by an arbitrary interleaved sequence of $s$
single deletions and $t$ single adjacent transpositions. -/
def delTransSphere {α : Type*} [DecidableEq α] : ℕ → ℕ → List α → Finset (List α)
  | 0, 0, x => {x}
  | s + 1, 0, x => (delTransSphere s 0 x).biUnion (delBall 1)
  | 0, t + 1, x => (delTransSphere 0 t x).biUnion transSphere1
  | s + 1, t + 1, x =>
      (delTransSphere s (t + 1) x).biUnion (delBall 1) ∪
        (delTransSphere (s + 1) t x).biUnion transSphere1

@[simp, grind =]
theorem mem_delTransSphere {α : Type*} [DecidableEq α] {s t : ℕ} {x y : List α} :
    y ∈ delTransSphere s t x ↔ HasDelTransSeq s t x y := by
  induction hp : s + t generalizing s t y with
  | zero =>
    have hs : s = 0 := by omega
    have ht : t = 0 := by omega
    subst hs ht
    simp only [delTransSphere, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact HasDelTransSeq.refl y
    · intro h
      cases h
      rfl
  | succ k ih =>
    cases s with
    | zero =>
      cases t with
      | zero => omega
      | succ t =>
        simp only [delTransSphere, Finset.mem_biUnion]
        constructor
        · rintro ⟨z, hz, hy⟩
          exact HasDelTransSeq.trans ((ih (by omega)).mp hz) hy
        · intro h
          cases h with
          | trans hseq hy =>
            exact ⟨_, (ih (by omega)).mpr hseq, hy⟩
    | succ s =>
      cases t with
      | zero =>
        simp only [delTransSphere, Finset.mem_biUnion]
        constructor
        · rintro ⟨z, hz, hy⟩
          exact HasDelTransSeq.del ((ih (by omega)).mp hz) hy
        · intro h
          cases h with
          | del hseq hy =>
            exact ⟨_, (ih (by omega)).mpr hseq, hy⟩
      | succ t =>
        simp only [delTransSphere, Finset.mem_union, Finset.mem_biUnion]
        constructor
        · rintro (⟨z, hz, hy⟩ | ⟨z, hz, hy⟩)
          · exact HasDelTransSeq.del ((ih (by omega)).mp hz) hy
          · exact HasDelTransSeq.trans ((ih (by omega)).mp hz) hy
        · intro h
          cases h with
          | del hseq hy =>
            exact Or.inl ⟨_, (ih (by omega)).mpr hseq, hy⟩
          | trans hseq hy =>
            exact Or.inr ⟨_, (ih (by omega)).mpr hseq, hy⟩

/-- The $s$-deletion-$t$-transposition ball $\mathcal{B}_{s,t}(\mathbf{x})$ of all sequences
obtained from $\mathbf{x}$ by $s$ deletions and at most $t$ adjacent transpositions in any
interleaved order. -/
def delTransBall {α : Type*} [DecidableEq α] (s t : ℕ) (x : List α) : Finset (List α) :=
  (Finset.range (t + 1)).biUnion (fun t' ↦ delTransSphere s t' x)

/-- Definitional unfolding of `delTransBall`. -/
theorem delTransBall_def {α : Type*} [DecidableEq α] (s t : ℕ) (x : List α) :
    delTransBall s t x = (Finset.range (t + 1)).biUnion (fun t' ↦ delTransSphere s t' x) := rfl

@[simp, grind =]
theorem mem_delTransBall {α : Type*} [DecidableEq α] {s t : ℕ} {x y : List α} :
    y ∈ delTransBall s t x ↔ ∃ t' ≤ t, HasDelTransSeq s t' x y := by
  simp [delTransBall]

/-- Key single-step commutation: a single adjacent transposition followed by a single deletion can
always be realized by a single deletion followed by at most one adjacent transposition
($\mathcal{D}_1(\mathcal{T}_1(\mathbf{x})) \subseteq
\mathcal{T}_{\le 1}(\mathcal{D}_1(\mathbf{x}))$). -/
theorem delBallSet_one_transSphere1_subset {α : Type*} [DecidableEq α] (x : List α) :
    delBallSet 1 (transSphere1 x) ⊆ transBallSet 1 (delBall 1 x) := by
  intro z hz
  rcases mem_delBallSet.mp hz with ⟨y, hy, hzy⟩
  rcases mem_transSphere1_iff_append.mp hy with ⟨u, v, a, b, hne, rfl, rfl⟩
  rw [mem_delBall_one_append_iff] at hzy
  rcases hzy with (⟨u', hu', rfl⟩ | ⟨w, hw, rfl⟩)
  · refine mem_transBallSet.mpr ⟨u' ++ a :: b :: v, ?_, ?_⟩
    · exact mem_delBall_one_append_iff.mpr (Or.inl ⟨u', hu', rfl⟩)
    · rw [transBall_one_eq, Finset.mem_insert]
      exact Or.inr (mem_transSphere1_iff_append.mpr ⟨u', v, a, b, hne, rfl, rfl⟩)
  · rw [mem_delBall_one_cons_iff] at hw
    rcases hw with (rfl | ⟨w', hw', rfl⟩)
    · refine mem_transBallSet.mpr ⟨u ++ a :: v, ?_, self_mem_transBall 1 _⟩
      refine mem_delBall_one_append_iff.mpr (Or.inr ⟨a :: v, ?_, rfl⟩)
      exact mem_delBall_one_cons_iff.mpr
        (Or.inr ⟨v, mem_delBall_one_cons_iff.mpr (Or.inl rfl), rfl⟩)
    · rw [mem_delBall_one_cons_iff] at hw'
      rcases hw' with (hEq | ⟨v', hv', rfl⟩)
      · subst hEq
        refine mem_transBallSet.mpr ⟨u ++ b :: w', ?_, self_mem_transBall 1 _⟩
        refine mem_delBall_one_append_iff.mpr (Or.inr ⟨b :: w', ?_, rfl⟩)
        exact mem_delBall_one_cons_iff.mpr (Or.inl rfl)
      · refine mem_transBallSet.mpr ⟨u ++ a :: b :: v', ?_, ?_⟩
        · refine mem_delBall_one_append_iff.mpr (Or.inr ⟨a :: b :: v', ?_, rfl⟩)
          refine mem_delBall_one_cons_iff.mpr (Or.inr ⟨b :: v', ?_, rfl⟩)
          exact mem_delBall_one_cons_iff.mpr (Or.inr ⟨v', hv', rfl⟩)
        · rw [transBall_one_eq, Finset.mem_insert]
          exact Or.inr (mem_transSphere1_iff_append.mpr ⟨u, v', a, b, hne, rfl, rfl⟩)

/-- $\mathcal{D}_1(\mathcal{T}_{\le t}(\mathbf{x})) \subseteq
\mathcal{T}_{\le t}(\mathcal{D}_1(\mathbf{x}))$ for any alphabet and any $t \ge 0$. -/
theorem delBallSet_one_transBall_subset {α : Type*} [DecidableEq α] (t : ℕ) (x : List α) :
    delBallSet 1 (transBall t x) ⊆ transBallSet t (delBall 1 x) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    intro z hz
    rcases mem_delBallSet.mp hz with ⟨y, hy, hzy⟩
    rw [← transBall_biUnion_transBall] at hy
    rcases Finset.mem_biUnion.mp hy with ⟨w, hw, hyw⟩
    have h1 : z ∈ delBallSet 1 (transBall 1 w) := mem_delBallSet.mpr ⟨y, hyw, hzy⟩
    have h2 : z ∈ transBallSet 1 (delBall 1 w) := by
      rw [transBall_one_eq] at h1
      rcases mem_delBallSet.mp h1 with ⟨y', hy', hzy'⟩
      rcases Finset.mem_insert.mp hy' with (rfl | hy'1)
      · exact mem_transBallSet.mpr ⟨z, hzy', self_mem_transBall 1 z⟩
      · exact delBallSet_one_transSphere1_subset w (mem_delBallSet.mpr ⟨y', hy'1, hzy'⟩)
    rcases mem_transBallSet.mp h2 with ⟨u, hu, hzu⟩
    have hu' : u ∈ transBallSet t (delBall 1 x) := ih (mem_delBallSet.mpr ⟨w, hw, hu⟩)
    have hz' : z ∈ transBallSet 1 (transBallSet t (delBall 1 x)) :=
      mem_transBallSet.mpr ⟨u, hu', hzu⟩
    rwa [transBallSet_transBallSet] at hz'

/-- Lemma II.1 inclusion: $\mathcal{D}_s(\mathcal{T}_{\le t}(\mathbf{x})) \subseteq
\mathcal{T}_{\le t}(\mathcal{D}_s(\mathbf{x}))$ for all $s, t \ge 0$. -/
theorem delBallSet_transBall_subset_transBallSet_delBall {α : Type*} [DecidableEq α]
    (s t : ℕ) (x : List α) :
    delBallSet s (transBall t x) ⊆ transBallSet t (delBall s x) := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    intro z hz
    rw [← delBallSet_delBallSet s 1] at hz
    rcases mem_delBallSet.mp hz with ⟨y, hy, hzy⟩
    rcases mem_transBallSet.mp (ih hy) with ⟨w, hw, hyw⟩
    have hz' : z ∈ delBallSet 1 (transBall t w) := mem_delBallSet.mpr ⟨y, hyw, hzy⟩
    rcases mem_transBallSet.mp (delBallSet_one_transBall_subset t w hz') with ⟨u, hu, hzu⟩
    refine mem_transBallSet.mpr ⟨u, ?_, hzu⟩
    rw [delBall_add]
    exact Finset.mem_biUnion.mpr ⟨w, hw, hu⟩

private theorem mem_transBallSet_delBall_of_hasDelTransSeq {α : Type*} [DecidableEq α]
    {s t' : ℕ} {x y : List α} (hseq : HasDelTransSeq s t' x y) :
    y ∈ transBallSet t' (delBall s x) := by
  induction hseq with
  | refl x₀ =>
    simp
  | @del s₀ t₀ x₀ y₀ z₀ _ hzy ih =>
    rcases mem_transBallSet.mp ih with ⟨w, hw, hyw⟩
    have hz' : z₀ ∈ delBallSet 1 (transBall t₀ w) := mem_delBallSet.mpr ⟨y₀, hyw, hzy⟩
    rcases mem_transBallSet.mp (delBallSet_one_transBall_subset t₀ w hz') with ⟨u, hu, hzu⟩
    refine mem_transBallSet.mpr ⟨u, ?_, hzu⟩
    rw [delBall_add]
    exact Finset.mem_biUnion.mpr ⟨w, hw, hu⟩
  | @trans s₀ t₀ x₀ y₀ z₀ _ hzy ih =>
    rcases mem_transBallSet.mp ih with ⟨w, hw, hyw⟩
    refine mem_transBallSet.mpr ⟨w, hw, ?_⟩
    rcases mem_transBall.mp hyw with ⟨i, hi, hyi⟩
    refine mem_transBall.mpr ⟨i + 1, Nat.add_le_add_right hi 1, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨y₀, hyi, hzy⟩

private theorem hasDelTransSeq_of_mem_delBall {α : Type*} [DecidableEq α]
    {s : ℕ} {x w : List α} (hw : w ∈ delBall s x) : HasDelTransSeq s 0 x w := by
  induction s generalizing w with
  | zero =>
    simp only [delBall_zero, Finset.mem_singleton] at hw
    subst hw
    exact HasDelTransSeq.refl w
  | succ s ih =>
    rw [delBall_add] at hw
    rcases Finset.mem_biUnion.mp hw with ⟨u, hu, hwu⟩
    exact HasDelTransSeq.del (ih hu) hwu

private theorem hasDelTransSeq_of_mem_transSphere {α : Type*} [DecidableEq α]
    {s t' : ℕ} {x w y : List α} (hwseq : HasDelTransSeq s 0 x w)
    (hyt' : y ∈ transSphere t' w) : HasDelTransSeq s t' x y := by
  induction t' generalizing y with
  | zero =>
    simp only [transSphere_zero, Finset.mem_singleton] at hyt'
    subst hyt'
    exact hwseq
  | succ t' iht =>
    rcases Finset.mem_biUnion.mp hyt' with ⟨z, hz, hyz⟩
    exact HasDelTransSeq.trans (iht hz) hyz

/-- Lemma II.1 main identity (`\label{lem_order}`):
$\mathcal{B}_{s,t}(\mathbf{x}) = \mathcal{T}_{\le t}(\mathcal{D}_s(\mathbf{x}))$. -/
theorem delTransBall_eq_transBallSet_delBall {α : Type*} [DecidableEq α]
    (s t : ℕ) (x : List α) :
    delTransBall s t x = transBallSet t (delBall s x) := by
  apply Finset.Subset.antisymm
  · intro y hy
    rcases mem_delTransBall.mp hy with ⟨t', ht', hseq⟩
    rcases mem_transBallSet.mp (mem_transBallSet_delBall_of_hasDelTransSeq hseq) with ⟨w, hw, hyw⟩
    exact mem_transBallSet.mpr ⟨w, hw, transBall_mono ht' w hyw⟩
  · intro y hy
    rcases mem_transBallSet.mp hy with ⟨w, hw, hyw⟩
    rcases mem_transBall.mp hyw with ⟨t', ht', hyt'⟩
    exact mem_delTransBall.mpr
      ⟨t', ht', hasDelTransSeq_of_mem_transSphere (hasDelTransSeq_of_mem_delBall hw) hyt'⟩

private theorem split_insert_around_pair {α : Type*} [DecidableEq α]
    (u v l r : List α) (a b c : α) (hsplit : u ++ a :: b :: v = l ++ r) :
    (∃ u' : List α, u ∈ delBall 1 u' ∧ l ++ c :: r = u' ++ a :: b :: v) ∨
      (l ++ c :: r = u ++ a :: c :: b :: v) ∨
      (∃ v' : List α, v ∈ delBall 1 v' ∧ l ++ c :: r = u ++ a :: b :: v') := by
  induction u generalizing l with
  | nil =>
    cases l with
    | nil =>
      simp only [List.nil_append] at hsplit
      subst hsplit
      exact Or.inl ⟨[c], by simp, rfl⟩
    | cons d l =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hsplit
      rcases hsplit with ⟨rfl, hsplit⟩
      cases l with
      | nil =>
        simp only [List.nil_append] at hsplit
        subst hsplit
        exact Or.inr (Or.inl rfl)
      | cons e l =>
        simp only [List.cons_append, List.cons.injEq] at hsplit
        rcases hsplit with ⟨rfl, rfl⟩
        exact Or.inr
          (Or.inr ⟨l ++ c :: r, mem_delBall_one_iff_insert.mpr ⟨l, r, c, rfl, rfl⟩, rfl⟩)
  | cons d us ih =>
    cases l with
    | nil =>
      simp only [List.nil_append] at hsplit
      subst hsplit
      exact Or.inl ⟨c :: d :: us, mem_delBall_one_cons_iff.mpr (Or.inl rfl), rfl⟩
    | cons e l =>
      simp only [List.cons_append, List.cons.injEq] at hsplit
      rcases hsplit with ⟨rfl, hsplit⟩
      rcases ih l hsplit with (⟨u', hu', hEq⟩ | hEq | ⟨v', hv', hEq⟩)
      · refine Or.inl ⟨d :: u', mem_delBall_one_cons_iff.mpr (Or.inr ⟨us, hu', rfl⟩), ?_⟩
        simpa using congrArg (List.cons d) hEq
      · refine Or.inr (Or.inl ?_)
        simpa using congrArg (List.cons d) hEq
      · refine Or.inr (Or.inr ⟨v', hv', ?_⟩)
        simpa using congrArg (List.cons d) hEq

/-- Binary single-step reverse commutation: for $\mathbf{x} \in \Sigma_2^n$, a single deletion
followed by a single adjacent transposition can always be realized by at most one adjacent
transposition followed by a single deletion. -/
private theorem transSphere1_delBall_one_subset_fin_two (x : List (Fin 2)) :
    (delBall 1 x).biUnion transSphere1 ⊆ delBallSet 1 (transBall 1 x) := by
  intro z hz
  rcases Finset.mem_biUnion.mp hz with ⟨w, hw, hzw⟩
  rcases mem_transSphere1_iff_append.mp hzw with ⟨u, v, a, b, hne, rfl, rfl⟩
  rw [mem_delBall_one_iff_insert] at hw
  rcases hw with ⟨l, r, c, hsplit, rfl⟩
  rcases split_insert_around_pair u v l r a b c hsplit with
    (⟨u', hu', hEq⟩ | hEq | ⟨v', hv', hEq⟩)
  · rw [hEq]
    refine mem_delBallSet.mpr ⟨u' ++ b :: a :: v, ?_, ?_⟩
    · rw [transBall_one_eq, Finset.mem_insert]
      exact Or.inr (mem_transSphere1_iff_append.mpr ⟨u', v, a, b, hne, rfl, rfl⟩)
    · exact mem_delBall_one_append_iff.mpr (Or.inl ⟨u, hu', rfl⟩)
  · rw [hEq]
    have hcab : c = a ∨ c = b := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> first | contradiction | decide
    rcases hcab with (hca | hcb)
    · subst hca
      refine mem_delBallSet.mpr ⟨(u ++ [c]) ++ b :: c :: v, ?_, ?_⟩
      · rw [transBall_one_eq, Finset.mem_insert]
        refine Or.inr (mem_transSphere1_iff_append.mpr ⟨u ++ [c], v, c, b, hne, ?_, rfl⟩)
        simp
      · simp only [List.append_assoc, List.singleton_append]
        refine mem_delBall_one_append_iff.mpr (Or.inr ⟨b :: c :: v, ?_, rfl⟩)
        exact mem_delBall_one_cons_iff.mpr (Or.inl rfl)
    · subst hcb
      refine mem_delBallSet.mpr ⟨u ++ c :: a :: c :: v, ?_, ?_⟩
      · rw [transBall_one_eq, Finset.mem_insert]
        exact Or.inr (mem_transSphere1_iff_append.mpr ⟨u, c :: v, a, c, hne, rfl, rfl⟩)
      · refine mem_delBall_one_append_iff.mpr (Or.inr ⟨c :: a :: v, ?_, rfl⟩)
        refine mem_delBall_one_cons_iff.mpr (Or.inr ⟨a :: v, ?_, rfl⟩)
        exact mem_delBall_one_cons_iff.mpr
          (Or.inr ⟨v, mem_delBall_one_cons_iff.mpr (Or.inl rfl), rfl⟩)
  · rw [hEq]
    refine mem_delBallSet.mpr ⟨u ++ b :: a :: v', ?_, ?_⟩
    · rw [transBall_one_eq, Finset.mem_insert]
      exact Or.inr (mem_transSphere1_iff_append.mpr ⟨u, v', a, b, hne, rfl, rfl⟩)
    · refine mem_delBall_one_append_iff.mpr (Or.inr ⟨b :: a :: v, ?_, rfl⟩)
      refine mem_delBall_one_cons_iff.mpr (Or.inr ⟨a :: v, ?_, rfl⟩)
      exact mem_delBall_one_cons_iff.mpr (Or.inr ⟨v, hv', rfl⟩)

private theorem transBallSet_delBall_one_subset_fin_two (t : ℕ) (x : List (Fin 2)) :
    transBallSet t (delBall 1 x) ⊆ delBallSet 1 (transBall t x) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    intro z hz
    rw [← transBallSet_transBallSet] at hz
    rcases mem_transBallSet.mp hz with ⟨y, hy, hzy⟩
    rcases mem_delBallSet.mp (ih hy) with ⟨w, hw, hyw⟩
    rw [transBall_one_eq] at hzy
    rcases Finset.mem_insert.mp hzy with (rfl | hzy1)
    · exact mem_delBallSet.mpr ⟨w, transBall_mono (Nat.le_succ t) x hw, hyw⟩
    · have hz1 : z ∈ (delBall 1 w).biUnion transSphere1 :=
        Finset.mem_biUnion.mpr ⟨y, hyw, hzy1⟩
      rcases mem_delBallSet.mp (transSphere1_delBall_one_subset_fin_two w hz1) with ⟨u, hu, hzu⟩
      refine mem_delBallSet.mpr ⟨u, ?_, hzu⟩
      rw [← transBall_biUnion_transBall]
      exact Finset.mem_biUnion.mpr ⟨w, hw, hu⟩

/-- Lemma II.1(i) (`\label{lem_order}`): for the binary alphabet $q = 2$,
$\mathcal{T}_{\le t}(\mathcal{D}_s(\mathbf{x})) = \mathcal{D}_s(\mathcal{T}_{\le t}(\mathbf{x}))$
for all $\mathbf{x} \in \Sigma_2^n$ and all $s, t \ge 0$. -/
theorem transBallSet_delBall_eq_delBallSet_transBall_fin_two (s t : ℕ) (x : List (Fin 2)) :
    transBallSet t (delBall s x) = delBallSet s (transBall t x) := by
  apply Finset.Subset.antisymm _ (delBallSet_transBall_subset_transBallSet_delBall s t x)
  induction s with
  | zero =>
    simp
  | succ s ih =>
    intro z hz
    rcases mem_transBallSet.mp hz with ⟨w, hw, hzw⟩
    rw [delBall_add] at hw
    rcases Finset.mem_biUnion.mp hw with ⟨u, hu, hwu⟩
    have hz1 : z ∈ transBallSet t (delBall 1 u) := mem_transBallSet.mpr ⟨w, hwu, hzw⟩
    rcases mem_delBallSet.mp (transBallSet_delBall_one_subset_fin_two t u hz1) with ⟨v, hv, hzv⟩
    have hv' : v ∈ delBallSet s (transBall t x) := ih (mem_transBallSet.mpr ⟨u, hu, hv⟩)
    rcases mem_delBallSet.mp hv' with ⟨y, hy, hvy⟩
    refine mem_delBallSet.mpr ⟨y, hy, ?_⟩
    rw [delBall_add]
    exact Finset.mem_biUnion.mpr ⟨v, hvy, hzv⟩

/-- Lemma II.1(ii) paper counterexample (`\label{lem_order}`, line 159): for
$\mathbf{x} = 012 \in \Sigma_3^3$, $20 \in \mathcal{T}_{\le 1}(\mathcal{D}_1(\mathbf{x})) \setminus
\mathcal{D}_1(\mathcal{T}_{\le 1}(\mathbf{x}))$, so
$\mathcal{D}_1(\mathcal{T}_{\le 1}(\mathbf{x})) \subsetneq
\mathcal{T}_{\le 1}(\mathcal{D}_1(\mathbf{x}))$. -/
theorem lem_order_counterexample_012 :
    let x : List (Fin 3) := [0, 1, 2]
    ([2, 0] : List (Fin 3)) ∈ transBallSet 1 (delBall 1 x) ∧
      ([2, 0] : List (Fin 3)) ∉ delBallSet 1 (transBall 1 x) ∧
      delBallSet 1 (transBall 1 x) ⊂ transBallSet 1 (delBall 1 x) := by
  decide

/-- For any constant word $\mathbf{x} = a^n$, $\mathcal{D}_s(\mathcal{T}_{\le t}(\mathbf{x})) =
\mathcal{T}_{\le t}(\mathcal{D}_s(\mathbf{x}))$ (establishing that strict inclusion in
Lemma II.1(ii) is existential rather than universal over all $\mathbf{x} \in \Sigma_q^n$). -/
theorem lem_order_ii_counterexample_const {α : Type*} [DecidableEq α]
    (n s t : ℕ) (a : α) :
    delBallSet s (transBall t (List.replicate n a)) =
      transBallSet t (delBall s (List.replicate n a)) := by
  have hrep_empty : ∀ m : ℕ, transSphere1 (List.replicate m a) = ∅ := by
    intro m
    ext y
    rw [mem_transSphere1_iff]
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    rintro i ⟨hlt, hne⟩ _
    exact hne (by simp)
  have hrep_ball : ∀ m k : ℕ, transBall k (List.replicate m a) = {List.replicate m a} := by
    intro m k
    ext y
    simp only [mem_transBall, Finset.mem_singleton]
    constructor
    · rintro ⟨i, _, hy⟩
      have hsub : ∀ j : ℕ, ∀ w ∈ transSphere j (List.replicate m a), w = List.replicate m a := by
        intro j
        induction j with
        | zero =>
          intro w hw
          simpa using hw
        | succ j ih =>
          intro w hw
          rcases Finset.mem_biUnion.mp hw with ⟨u, hu, hwu⟩
          rw [ih u hu, hrep_empty m] at hwu
          exact False.elim (Finset.notMem_empty w hwu)
      exact hsub i y hy
    · rintro rfl
      exact ⟨0, Nat.zero_le k, by simp⟩
  have hsub_rep :
      ∀ {y : List α} {m : ℕ}, y <+ List.replicate m a → y = List.replicate y.length a := by
    intro y m hsub
    exact List.eq_replicate_iff.mpr ⟨rfl, fun b hb ↦ List.eq_of_mem_replicate (hsub.subset hb)⟩
  rw [hrep_ball n t, delBallSet_singleton]
  ext y
  simp only [mem_transBallSet]
  constructor
  · intro hy
    exact ⟨y, hy, self_mem_transBall t y⟩
  · rintro ⟨w, hw, hyw⟩
    rcases mem_delBall.mp hw with ⟨hsub, _⟩
    have hwEq := hsub_rep hsub
    rw [hwEq, hrep_ball w.length t, Finset.mem_singleton] at hyw
    rw [hyw, ← hwEq]
    exact hw

/-- Count of ordered pairs of occurrences of $(a, b)$ in a word (`a` occurring before `b`). -/
private def pairCount {α : Type*} [DecidableEq α] (a b : α) : List α → ℕ
  | [] => 0
  | d :: ds => pairCount a b ds + if d = a then ds.count b else 0

private theorem pairCount_append {α : Type*} [DecidableEq α] (a b : α) (u v : List α) :
    pairCount a b (u ++ v) = pairCount a b u + pairCount a b v + u.count a * v.count b := by
  induction u with
  | nil =>
    simp [pairCount]
  | cons d us ih =>
    simp only [List.cons_append, pairCount, ih, List.count_append, List.count_cons, beq_iff_eq]
    split_ifs with hda <;> ring

private theorem pairCount_replicate_self {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (m : ℕ) : pairCount a b (List.replicate m a) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [List.replicate_succ, pairCount, ih, List.count_replicate, hab]

private theorem pairCount_replicate_other {α : Type*} [DecidableEq α] {a b c : α} (hca : c ≠ a)
    (m : ℕ) : pairCount a b (List.replicate m c) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [List.replicate_succ, pairCount, ih, hca]

private theorem sublist_singleton_decomp {α : Type*} {a : α} {u : List α} (h : [a] <+ u) :
    ∃ l₁ l₂ : List α, u = l₁ ++ [a] ++ l₂ := by
  induction u with
  | nil =>
    cases h
  | cons d us ih =>
    cases h with
    | cons _ hsub =>
      rcases ih hsub with ⟨l₁, l₂, rfl⟩
      exact ⟨d :: l₁, l₂, rfl⟩
    | cons_cons _ _ =>
      exact ⟨[], _, rfl⟩

private theorem sublist_pair_decomp {α : Type*} {a b : α} {u : List α} (h : [a, b] <+ u) :
    ∃ l₁ l₂ l₃ : List α, u = l₁ ++ [a] ++ l₂ ++ [b] ++ l₃ := by
  induction u with
  | nil =>
    cases h
  | cons d us ih =>
    cases h with
    | cons _ hsub =>
      rcases ih hsub with ⟨l₁, l₂, l₃, rfl⟩
      exact ⟨d :: l₁, l₂, l₃, rfl⟩
    | cons_cons _ hsub =>
      rcases sublist_singleton_decomp hsub with ⟨l₂, l₃, rfl⟩
      exact ⟨[], l₂, l₃, rfl⟩

/-- General existential strict inclusion for Lemma II.1(ii): for any $q > 2$, $1 \le t \le s$, and
$n \ge s + 2$, there exists $\mathbf{x} \in \Sigma_q^n$ such that
$\mathcal{D}_s(\mathcal{T}_{\le t}(\mathbf{x})) \subsetneq
\mathcal{T}_{\le t}(\mathcal{D}_s(\mathbf{x}))$. -/
theorem exists_delBallSet_transBall_ssubset {q s t n : ℕ}
    (hq : 2 < q) (ht : 1 ≤ t) (hts : t ≤ s) (hn : s + 2 ≤ n) :
    ∃ x : List (Fin q), x.length = n ∧
      delBallSet s (transBall t x) ⊂ transBallSet t (delBall s x) := by
  let a0 : Fin q := ⟨0, by omega⟩
  let a1 : Fin q := ⟨1, by omega⟩
  let a2 : Fin q := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fun h ↦ by simpa [a0, a1] using congrArg Fin.val h
  have h02 : a0 ≠ a2 := fun h ↦ by simpa [a0, a2] using congrArg Fin.val h
  have h12 : a1 ≠ a2 := fun h ↦ by simpa [a1, a2] using congrArg Fin.val h
  let k := n - (s + 2)
  let x : List (Fin q) := [a0] ++ List.replicate s a1 ++ [a2] ++ List.replicate k a1
  let w : List (Fin q) := [a0, a2] ++ List.replicate k a1
  let y : List (Fin q) := [a2, a0] ++ List.replicate k a1
  refine ⟨x, by simp [x, k]; omega, ?_⟩
  rw [Finset.ssubset_iff_of_subset (delBallSet_transBall_subset_transBallSet_delBall s t x)]
  refine ⟨y, ?_, ?_⟩
  · refine mem_transBallSet.mpr ⟨w, ?_, ?_⟩
    · rw [mem_delBall]
      refine ⟨?_, by simp [w, x, k]; omega⟩
      have h1 : [a0] <+ [a0] ++ List.replicate s a1 := List.sublist_append_left [a0] _
      have h2 : [a0, a2] <+ [a0] ++ List.replicate s a1 ++ [a2] :=
        h1.append (List.Sublist.refl [a2])
      exact h2.append (List.Sublist.refl (List.replicate k a1))
    · refine transBall_mono ht w ?_
      rw [transBall_one_eq, Finset.mem_insert]
      exact Or.inr
        (mem_transSphere1_iff_append.mpr ⟨[], List.replicate k a1, a0, a2, h02, rfl, rfl⟩)
  · intro hy
    rcases mem_delBallSet.mp hy with ⟨u, hu, hyu⟩
    let Φ : List (Fin q) → ℕ :=
      fun l ↦ pairCount a1 a0 l + pairCount a2 a1 l + pairCount a2 a0 l
    have hΦ_step : ∀ l₁ l₂ : List (Fin q), l₂ ∈ transSphere1 l₁ → Φ l₂ ≤ Φ l₁ + 1 := by
      intro l₁ l₂ hl
      rcases mem_transSphere1_iff_append.mp hl with ⟨p, r, c, d, hcd, rfl, rfl⟩
      have hpc : ∀ e f : Fin q,
          pairCount e f (p ++ d :: c :: r) + (if c = e ∧ d = f then 1 else 0) =
            pairCount e f (p ++ c :: d :: r) + (if d = e ∧ c = f then 1 else 0) := by
        intro e f
        simp only [pairCount_append, pairCount, List.count_cons, beq_iff_eq]
        by_cases hce : c = e <;> by_cases hcf : c = f <;>
          by_cases hde : d = e <;> by_cases hdf : d = f <;> simp_all <;> ring
      have h1 := hpc a1 a0
      have h2 := hpc a2 a1
      have h3 := hpc a2 a0
      have hsum :
          (if d = a1 ∧ c = a0 then 1 else 0) +
            (if d = a2 ∧ c = a1 then 1 else 0) +
            (if d = a2 ∧ c = a0 then 1 else 0) ≤ 1 := by
        by_cases hd1 : d = a1 <;> by_cases hc1 : c = a1 <;>
          by_cases hd2 : d = a2 <;> by_cases hc0 : c = a0 <;> simp_all
      dsimp only [Φ]
      omega
    have hΦ_sphere : ∀ m : ℕ, ∀ l ∈ transSphere m x, Φ l ≤ Φ x + m := by
      intro m
      induction m with
      | zero =>
        intro l hl
        simp only [transSphere_zero, Finset.mem_singleton] at hl
        subst hl
        omega
      | succ m ih =>
        intro l hl
        rcases Finset.mem_biUnion.mp hl with ⟨z, hz, hlz⟩
        have hstep := hΦ_step z l hlz
        have hih := ih z hz
        omega
    have hΦ_u : Φ u ≤ Φ x + t := by
      rcases mem_transBall.mp hu with ⟨m, hm, hum⟩
      exact (hΦ_sphere m u hum).trans (by omega)
    have hΦ_x : Φ x = k := by
      dsimp only [Φ, x]
      simp [pairCount_append, pairCount, pairCount_replicate_self, pairCount_replicate_other,
        h01, h01.symm, h02, h02.symm, h12, h12.symm, List.count_replicate]
    have hcnt_step : ∀ l₁ l₂ : List (Fin q), l₂ ∈ transSphere1 l₁ →
        l₂.count a1 = l₁.count a1 := by
      intro l₁ l₂ hl
      rcases mem_transSphere1_iff_append.mp hl with ⟨p, r, c, d, _, rfl, rfl⟩
      simp only [List.count_append, List.count_cons]
      omega
    have hcnt_u : u.count a1 = s + k := by
      rcases mem_transBall.mp hu with ⟨m, _, hum⟩
      have hcnt_m : ∀ j : ℕ, ∀ l ∈ transSphere j x, l.count a1 = x.count a1 := by
        intro j
        induction j with
        | zero =>
          intro l hl
          simp only [transSphere_zero, Finset.mem_singleton] at hl
          rw [hl]
        | succ j ih =>
          intro l hl
          rcases Finset.mem_biUnion.mp hl with ⟨z, hz, hlz⟩
          rw [hcnt_step z l hlz, ih z hz]
      rw [hcnt_m m u hum]
      simp [x, h01, h12.symm]
    rcases mem_delBall.mp hyu with ⟨hysub, _⟩
    have h20_sub : [a2, a0] <+ u :=
      (List.sublist_append_left [a2, a0] (List.replicate k a1)).trans hysub
    rcases sublist_pair_decomp h20_sub with ⟨l₁, l₂, l₃, huEq⟩
    have hΦ_lower : s + k + 1 ≤ Φ u := by
      have hcnt_split : l₁.count a1 + l₂.count a1 + l₃.count a1 = s + k := by
        have h := hcnt_u
        rw [huEq] at h
        simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq,
          h01, h12.symm, ↓reduceIte] at h
        omega
      have h1 : l₁.count a1 ≤ pairCount a1 a0 u := by
        rw [huEq]
        simp only [pairCount_append, pairCount, List.count_append, List.count_cons,
          List.count_nil, beq_iff_eq, h01, ↓reduceIte, add_mul]
        omega
      have h2 : l₂.count a1 + l₃.count a1 ≤ pairCount a2 a1 u := by
        rw [huEq]
        simp only [pairCount_append, pairCount, List.count_append, List.count_cons,
          List.count_nil, beq_iff_eq, h01, h12.symm, ↓reduceIte, add_mul, one_mul]
        omega
      have h3 : 1 ≤ pairCount a2 a0 u := by
        rw [huEq]
        simp only [pairCount_append, pairCount, List.count_append, List.count_cons,
          List.count_nil, beq_iff_eq, h02, h02.symm, ↓reduceIte, add_mul, one_mul]
        omega
      dsimp only [Φ]
      omega
    omega

end Papers.arxiv_2507_04806
