module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Monteiro, Vinicius dos Santos,
   "String Matching with a Dynamic Pattern", arXiv:2506.11318, https://arxiv.org/abs/2506.11318.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Papers.arxiv_2506_11318.Defs
import CslibFrontier.Foundations.Data.List.Lex

/-!
# Suffix Arrays, LCP Range Minimum Queries, and Suffix Range Operations

This module formalizes Sections 2 and 3 of Bruno Monteiro and Vinicius dos Santos,
*"String Matching with a Dynamic Pattern"* (`arXiv:2506.11318`):

## Main definitions

* `Papers.arxiv_2506_11318.rangeMin`: minimum of `f : ℕ → ℕ` over a half-open range `[lo, hi)`.
* `Papers.arxiv_2506_11318.lcpSA`: LCP between the `i`-th and `j`-th suffixes in `SA(T)`.
* `Papers.arxiv_2506_11318.BiProbeQ`: query signature for two-bisection range algorithms.
* `Papers.arxiv_2506_11318.concatRange`, `concatRangeFull`, `concatRangeQ`: repaired
  Algorithm 1 (`alg:concat`, `main.tex:391-437`) and its `Cslib.FreeM` query-monad version.
* `Papers.arxiv_2506_11318.extendSuffixRange`, `extendSuffixRangeQ`: Lemma 5 (`lem:extend_sr`,
  `main.tex:382-389`) via two binary searches over LCP RMQ queries.
* `Papers.arxiv_2506_11318.removeSuffixRange`, `removePrefixRange`: Lemma 6
  (`lem:remove_from_pattern`, `main.tex:439-448`).
* `Papers.arxiv_2506_11318.editOccurringInsert`, `editOccurringDelete`: Theorem 2
  (`th:edit`, `main.tex:452-459`) for character edits on an occurring pattern.

## Main results

* `lcp_range_ge` (`lem:lcprange`, `main.tex:271-274`).
* `lcp_sorted_eq_rangeMin`, `lcp_suffix_eq_rangeMin_lcpAdj` (`lem:lcp_query`, `main.tex:280-287`).
* `suffixRange_is_convex`, `suffixRange_is_range` (`lem:suffixrange`, `main.tex:304-307`).
* `suffixRange_append_subrange` (`lem:concat`, `main.tex:320-323`).
* `concatRange_eq_suffixRange`, `concatRangeFull_eq_suffixRange`, `concatRangeQ_queries_le`
  (`th:concat`, `main.tex:328-335`, `alg:concat`, `main.tex:391-437`).
* `alg_concat_literal_always_empty`, `fig_concat_example`: counterexample to the literal
  `if l = r` check at `main.tex:430` and verification of Figure 1 (`fig:concat_example`).
* `extendSuffixRange_eq_suffixRange`, `extendSuffixRangeQ_queries_le` (`lem:extend_sr`).
* `removeSuffixRange_eq`, `removePrefixRange_eq` (`lem:remove_from_pattern`).
* `editOccurringInsert_eq`, `editOccurringDelete_eq`, `eval_editOccurringInsertQ`,
  `eval_editOccurringDeleteQ`, `editOccurringInsertQ_queries_le`,
  `editOccurringDeleteQ_queries_le` (`th:edit`).
-/

public section

namespace Papers.arxiv_2506_11318

open Cslib (FreeM)
open Cslib.Algorithms.Lean (lowerBound lowerBound_spec)
open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Query (lowerBoundBy eval_lowerBoundBy countQueries_lowerBoundBy_le)

/-! ## Range Minimum over `[lo, hi)` -/

/-- Minimum value of `f` over the half-open integer interval `[lo, hi)` (returning `0` when
`hi ≤ lo`). -/
def rangeMin (f : ℕ → ℕ) (lo hi : ℕ) : ℕ :=
  if h : lo + 1 < hi then
    min (f lo) (rangeMin f (lo + 1) hi)
  else if lo < hi then
    f lo
  else
    0
termination_by hi - lo
decreasing_by omega

/-- On a singleton interval `[lo, lo + 1)`, `rangeMin f lo (lo + 1) = f lo`. -/
theorem rangeMin_succ (f : ℕ → ℕ) (lo : ℕ) : rangeMin f lo (lo + 1) = f lo := by
  rw [rangeMin]
  simp

/-- For `lo + 1 < hi`, `rangeMin` splits off the first element. -/
theorem rangeMin_step (f : ℕ → ℕ) {lo hi : ℕ} (h : lo + 1 < hi) :
    rangeMin f lo hi = min (f lo) (rangeMin f (lo + 1) hi) := by
  rw [rangeMin, dite_eq_left h]

/-- `rangeMin f lo hi ≤ f k` for every `k ∈ [lo, hi)`. -/
theorem rangeMin_le (f : ℕ → ℕ) {lo hi k : ℕ} (hlo : lo ≤ k) (hhi : k < hi) :
    rangeMin f lo hi ≤ f k := by
  fun_induction rangeMin f lo hi with
  | case1 lo hlt ih =>
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact Nat.min_le_left _ _
    · exact (Nat.min_le_right _ _).trans (ih (by omega))
  | case2 lo hnot hlt =>
    have hk : k = lo := by omega
    subst hk; exact le_rfl
  | case3 lo _ hnot => omega

/-- If `m ≤ f k` for all `k ∈ [lo, hi)` and `lo < hi`, then `m ≤ rangeMin f lo hi`. -/
theorem le_rangeMin (f : ℕ → ℕ) {lo hi m : ℕ} (h : lo < hi)
    (hm : ∀ k, lo ≤ k → k < hi → m ≤ f k) : m ≤ rangeMin f lo hi := by
  fun_induction rangeMin f lo hi with
  | case1 lo hlt ih =>
    exact le_min (hm lo le_rfl (by omega)) (ih (by omega) fun k h1 h2 => hm k (by omega) h2)
  | case2 lo _ hlt =>
    exact hm lo le_rfl hlt
  | case3 lo _ hnot => omega

/-- On a nonempty interval `[lo, hi)`, `rangeMin f lo hi` is attained at some `k ∈ [lo, hi)`. -/
theorem exists_rangeMin_eq (f : ℕ → ℕ) {lo hi : ℕ} (h : lo < hi) :
    ∃ k, lo ≤ k ∧ k < hi ∧ rangeMin f lo hi = f k := by
  fun_induction rangeMin f lo hi with
  | case1 lo hlt ih =>
    obtain ⟨k, hk1, hk2, hfk⟩ := ih (by omega)
    rcases le_total (f lo) (rangeMin f (lo + 1) hi) with hle | hle
    · exact ⟨lo, le_rfl, by omega, min_eq_left hle⟩
    · exact ⟨k, by omega, hk2, (min_eq_right hle).trans hfk⟩
  | case2 lo _ hlt =>
    exact ⟨lo, le_rfl, hlt, rfl⟩
  | case3 lo _ hnot => omega

/-! ## Section 2: LCP Range Lemmas and Suffix Ranges -/

section Section2

variable {α : Type*} [LinearOrder α]

/-- Helper: LCP length between the `r₁`-th and `r₂`-th suffixes in `SA(T)`. -/
def lcpSA (T : List α) (r₁ r₂ : ℕ) : ℕ :=
  List.lcpLen (T.drop (suffixArray T)[r₁]!) (T.drop (suffixArray T)[r₂]!)

/-- Semantic equation for `lcpSA` on in-bounds suffix-array ranks. -/
theorem lcpSA_eq (T : List α) {r₁ r₂ : ℕ} (h₁ : r₁ < T.length) (h₂ : r₂ < T.length) :
    lcpSA T r₁ r₂ =
      List.lcpLen
        (T.drop ((suffixArray T)[r₁]'(by rw [length_sa]; exact h₁)))
        (T.drop ((suffixArray T)[r₂]'(by rw [length_sa]; exact h₂))) := by
  dsimp only [lcpSA]
  rw [getElem!_pos (suffixArray T) r₁ (by rw [length_sa]; exact h₁),
    getElem!_pos (suffixArray T) r₂ (by rw [length_sa]; exact h₂)]

/-- `lcpSA` is symmetric. -/
theorem lcpSA_comm (T : List α) (r₁ r₂ : ℕ) : lcpSA T r₁ r₂ = lcpSA T r₂ r₁ :=
  List.lcpLen_comm _ _

/-- **Lemma 1** (`lem:lcprange`, `main.tex:271-274`):
For `0 ≤ i < k < j < |S|`, any common prefix of length `ℓ` shared by `S_{SA[i]}` and `S_{SA[j]}`
is also shared by `S_{SA[i]}` and `S_{SA[k]}`. -/
theorem lcp_range_ge (S : List α) {i k j ℓ : ℕ} (hik : i < k) (hkj : k < j) (hj : j < S.length)
    (hℓ : ℓ ≤ List.lcpLen
      (S.drop ((suffixArray S)[i]'(by rw [length_sa]; omega)))
      (S.drop ((suffixArray S)[j]'(by rw [length_sa]; exact hj)))) :
    ℓ ≤ List.lcpLen
      (S.drop ((suffixArray S)[i]'(by rw [length_sa]; omega)))
      (S.drop ((suffixArray S)[k]'(by rw [length_sa]; omega))) := by
  have h1 : S.drop ((suffixArray S)[i]'(by rw [length_sa]; omega)) ≤
      S.drop ((suffixArray S)[k]'(by rw [length_sa]; omega)) :=
    (sa_drop_lt_drop S hik (by omega)).le
  have h2 : S.drop ((suffixArray S)[k]'(by rw [length_sa]; omega)) ≤
      S.drop ((suffixArray S)[j]'(by rw [length_sa]; exact hj)) :=
    (sa_drop_lt_drop S hkj hj).le
  exact hℓ.trans (List.lcpLen_le_lcpLen_of_le_of_le_left h1 h2)

/-- Symmetric right-hand monotonicity corresponding to Lemma 1 (`lem:lcprange`). -/
theorem lcp_range_ge_right (S : List α) {i k j ℓ : ℕ} (hik : i < k) (hkj : k < j)
    (hj : j < S.length)
    (hℓ : ℓ ≤ List.lcpLen
      (S.drop ((suffixArray S)[i]'(by rw [length_sa]; omega)))
      (S.drop ((suffixArray S)[j]'(by rw [length_sa]; exact hj)))) :
    ℓ ≤ List.lcpLen
      (S.drop ((suffixArray S)[k]'(by rw [length_sa]; omega)))
      (S.drop ((suffixArray S)[j]'(by rw [length_sa]; exact hj))) := by
  have h1 : S.drop ((suffixArray S)[i]'(by rw [length_sa]; omega)) ≤
      S.drop ((suffixArray S)[k]'(by rw [length_sa]; omega)) :=
    (sa_drop_lt_drop S hik (by omega)).le
  have h2 : S.drop ((suffixArray S)[k]'(by rw [length_sa]; omega)) ≤
      S.drop ((suffixArray S)[j]'(by rw [length_sa]; exact hj)) :=
    (sa_drop_lt_drop S hkj hj).le
  exact hℓ.trans (List.lcpLen_le_lcpLen_of_le_of_le_right h1 h2)

/-- Transitivity of `m ≤ lcpLen`: if `m ≤ lcpLen u v` and `m ≤ lcpLen v w`, then
`m ≤ lcpLen u w`. -/
theorem le_lcpLen_trans {u v w : List α} {m : ℕ}
    (h1 : m ≤ List.lcpLen u v) (h2 : m ≤ List.lcpLen v w) :
    m ≤ List.lcpLen u w := by
  rw [List.le_lcpLen_iff] at h1 h2 ⊢
  exact ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

/-- **Lemma 2 (general sorted-strings form)** (`lem:lcp_query`, `main.tex:285`):
For any lexicographically sorted list of strings `ws` and `a < b < |ws|`, the LCP of `ws[a]`
and `ws[b]` equals the range minimum of adjacent LCPs over `[a, b)`. -/
theorem lcp_sorted_eq_rangeMin (ws : List (List α)) (hsorted : ws.Pairwise (· ≤ ·))
    {a b : ℕ} (hab : a < b) (hb : b < ws.length) :
    List.lcpLen ws[a] ws[b] =
      rangeMin (fun k => List.lcpLen ws[k]! ws[k + 1]!) a b := by
  have hle_get : ∀ {x y : ℕ} (hx : x < ws.length) (hy : y < ws.length),
      x ≤ y → ws[x] ≤ ws[y] := by
    intro x y hx hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsorted x y hx hy hlt
  apply le_antisymm
  · refine le_rangeMin _ hab fun k hk1 hk2 => ?_
    have hk_lt : k < ws.length := by omega
    have hk1_lt : k + 1 < ws.length := by omega
    rw [getElem!_pos ws k hk_lt, getElem!_pos ws (k + 1) hk1_lt]
    have h1 := List.lcpLen_le_lcpLen_of_le_of_le_right
      (hle_get (by omega) hk_lt hk1) (hle_get hk_lt hb (by omega))
    have h2 := List.lcpLen_le_lcpLen_of_le_of_le_left
      (hle_get hk_lt hk1_lt (Nat.le_succ k)) (hle_get hk1_lt hb (by omega))
    exact h1.trans h2
  · have hchain : ∀ (d : ℕ) (hd : a + d ≤ b),
        rangeMin (fun k => List.lcpLen ws[k]! ws[k + 1]!) a b ≤
          List.lcpLen ws[a] (ws[a + d]'(by omega)) := by
      intro d
      induction d with
      | zero =>
        intro _
        simp only [Nat.add_zero, List.lcpLen_self]
        have hstep := rangeMin_le (fun k => List.lcpLen ws[k]! ws[k + 1]!)
          (lo := a) (hi := b) le_rfl hab
        rw [getElem!_pos ws a (by omega)] at hstep
        exact hstep.trans (List.lcpLen_le_length_left _ _)
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hstep := rangeMin_le (fun k => List.lcpLen ws[k]! ws[k + 1]!)
          (lo := a) (hi := b) (k := a + d) (by omega) (by omega)
        rw [getElem!_pos ws (a + d) (by omega), getElem!_pos ws (a + d + 1) (by omega)] at hstep
        exact le_lcpLen_trans hprev hstep
    simpa only [Nat.add_sub_cancel' hab.le] using hchain (b - a) (by omega)

/-- **Lemma 2** (`lem:lcp_query`, `main.tex:280-287`):
The LCP between any two suffixes `S_i` and `S_j` with `ISA[i] < ISA[j]` equals the minimum of
`LCP[k]` over `ISA[i] ≤ k < ISA[j]`. -/
theorem lcp_suffix_eq_rangeMin_lcpAdj (S : List α) {i j : ℕ}
    (hi : i < S.length) (hj : j < S.length)
    (hlt : (isa S)[i]'(by rw [size_isa]; exact hi) <
      (isa S)[j]'(by rw [size_isa]; exact hj)) :
    List.lcpLen (S.drop i) (S.drop j) =
      rangeMin (fun k => (lcpAdj S)[k]!)
        ((isa S)[i]'(by rw [size_isa]; exact hi))
        ((isa S)[j]'(by rw [size_isa]; exact hj)) := by
  let ws : List (List α) := (suffixArray S).map fun p => S.drop p
  have hws_len : ws.length = S.length := by simp [ws]
  have hsorted : ws.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [ws, List.getElem_map]
    exact (sa_drop_lt_drop S hab (by omega)).le
  have ha : (isa S)[i]'(by rw [size_isa]; exact hi) < ws.length := by
    rw [hws_len]; exact isa_lt S hi
  have hb : (isa S)[j]'(by rw [size_isa]; exact hj) < ws.length := by
    rw [hws_len]; exact isa_lt S hj
  have hmain := lcp_sorted_eq_rangeMin ws hsorted hlt hb
  have hwa : ws[(isa S)[i]'(by rw [size_isa]; exact hi)]'ha = S.drop i := by
    simp only [ws, List.getElem_map, sa_isa S hi]
  have hwb : ws[(isa S)[j]'(by rw [size_isa]; exact hj)]'hb = S.drop j := by
    simp only [ws, List.getElem_map, sa_isa S hj]
  rw [hwa, hwb] at hmain
  rw [hmain]
  have hcongr : ∀ {lo hi' : ℕ} (hhi' : hi' < S.length),
      rangeMin (fun k => List.lcpLen ws[k]! ws[k + 1]!) lo hi' =
        rangeMin (fun k => (lcpAdj S)[k]!) lo hi' := by
    intro lo hi' hhi'
    fun_induction rangeMin (fun k => List.lcpLen ws[k]! ws[k + 1]!) lo hi' with
    | case1 lo hstep ih =>
      rw [rangeMin_step _ hstep, ih]
      congr 1
      have hlo1 : lo + 1 < S.length := by omega
      rw [getElem!_pos ws lo (by omega), getElem!_pos ws (lo + 1) (by omega),
        getElem!_pos (lcpAdj S) lo (by rw [length_lcpAdj]; omega), getElem_lcpAdj S hlo1]
      simp [ws]
    | case2 lo hnot hstep =>
      rw [rangeMin, dite_eq_right hnot, ite_eq_left hstep]
      have hlo1 : lo + 1 < S.length := by omega
      rw [getElem!_pos ws lo (by omega), getElem!_pos ws (lo + 1) (by omega),
        getElem!_pos (lcpAdj S) lo (by rw [length_lcpAdj]; omega), getElem_lcpAdj S hlo1]
      simp [ws]
    | case3 lo hnot1 hnot2 =>
      rw [rangeMin, dite_eq_right hnot1, ite_eq_right hnot2]
  exact hcongr (isa_lt S hj)

/-- Monotonicity of `lcpSA T · i` on `[0, i]` (`main.tex:388`). -/
theorem lcpSA_mono_left (T : List α) {k j i : ℕ} (hkj : k ≤ j) (hji : j ≤ i) (hi : i < T.length) :
    lcpSA T k i ≤ lcpSA T j i := by
  dsimp only [lcpSA]
  rw [getElem!_pos (suffixArray T) k (by rw [length_sa]; omega),
    getElem!_pos (suffixArray T) j (by rw [length_sa]; omega),
    getElem!_pos (suffixArray T) i (by rw [length_sa]; exact hi)]
  rcases eq_or_lt_of_le hkj with rfl | hlt1
  · exact le_rfl
  · rcases eq_or_lt_of_le hji with rfl | hlt2
    · rw [List.lcpLen_self]
      exact List.lcpLen_le_length_right _ _
    · exact lcp_range_ge_right T hlt1 hlt2 hi le_rfl

/-- Antitonicity of `lcpSA T i ·` on `[i, |T|)` (`main.tex:388`). -/
theorem lcpSA_anti_right (T : List α) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hk : k < T.length) :
    lcpSA T i k ≤ lcpSA T i j := by
  dsimp only [lcpSA]
  rw [getElem!_pos (suffixArray T) i (by rw [length_sa]; omega),
    getElem!_pos (suffixArray T) j (by rw [length_sa]; omega),
    getElem!_pos (suffixArray T) k (by rw [length_sa]; exact hk)]
  rcases eq_or_lt_of_le hjk with rfl | hlt2
  · exact le_rfl
  · rcases eq_or_lt_of_le hij with rfl | hlt1
    · rw [List.lcpLen_self]
      exact List.lcpLen_le_length_left _ _
    · exact lcp_range_ge T hlt1 hlt2 hk le_rfl

/-- **Lemma 3 (convexity form)** (`lem:suffixrange`, `main.tex:304-311`):
If `i < k < j < |T|` and both `T_{SA[i]}` and `T_{SA[j]}` start with `P`, then so does
`T_{SA[k]}`. -/
theorem suffixRange_is_convex (T P : List α) {i k j : ℕ} (hik : i < k) (hkj : k < j)
    (hj : j < T.length)
    (hiP : P <+: T.drop ((suffixArray T)[i]'(by rw [length_sa]; omega)))
    (hjP : P <+: T.drop ((suffixArray T)[j]'(by rw [length_sa]; exact hj))) :
    P <+: T.drop ((suffixArray T)[k]'(by rw [length_sa]; omega)) := by
  have h1 : P.length ≤ List.lcpLen
      (T.drop ((suffixArray T)[i]'(by rw [length_sa]; omega)))
      (T.drop ((suffixArray T)[j]'(by rw [length_sa]; exact hj))) := by
    rw [List.le_lcpLen_iff]
    refine ⟨hiP.length_le, hjP.length_le, ?_⟩
    rw [← List.prefix_iff_eq_take.mp hiP, ← List.prefix_iff_eq_take.mp hjP]
  have h2 := lcp_range_ge T hik hkj hj h1
  rw [List.le_lcpLen_iff] at h2
  rw [List.prefix_iff_eq_take] at hiP ⊢
  exact hiP.trans h2.2.2

/-- **Lemma 3** (`lem:suffixrange`, `main.tex:304-307`):
If `P` occurs in `T`, then `SR(P, T)` is a nonempty contiguous range `[l, r)` of indices. -/
theorem suffixRange_is_range (T P : List α) (h : Occurs P T) :
    ∃ l r, l < r ∧ r ≤ T.length ∧
      ∀ (k : ℕ) (hk : k < T.length),
        P <+: T.drop ((suffixArray T)[k]'(by rw [length_sa]; exact hk)) ↔ l ≤ k ∧ k < r := by
  obtain ⟨_, h2, hspec⟩ := suffixRange_spec T P
  exact ⟨(suffixRange T P).1, (suffixRange T P).2, (occurs_iff_suffixRange_lt T P).mp h, h2, hspec⟩

end Section2

/-! ## Section 3: Suffix Range Concatenation, Extension, Removal, and Editing -/

section Section3

variable {α : Type*} [LinearOrder α]

/-- Query signature for algorithms performing two threshold bisections (lower and upper). -/
inductive BiProbeQ : Type → Type where
  /-- Threshold probe for the first (lower) bisection. -/
  | probeLo (m : ℕ) : BiProbeQ Bool
  /-- Threshold probe for the second (upper) bisection. -/
  | probeHi (m : ℕ) : BiProbeQ Bool

/-- **Lemma 4** (`lem:concat`, `main.tex:320-326`):
If `A ++ B` occurs in `T`, then `SR(A ++ B, T)` is a sub-range of `SR(A, T)`. -/
theorem suffixRange_append_subrange (T A B : List α) (h : Occurs (A ++ B) T) :
    (suffixRange T A).1 ≤ (suffixRange T (A ++ B)).1 ∧
      (suffixRange T (A ++ B)).1 < (suffixRange T (A ++ B)).2 ∧
      (suffixRange T (A ++ B)).2 ≤ (suffixRange T A).2 := by
  obtain ⟨_, h2AB, hspecAB⟩ := suffixRange_spec T (A ++ B)
  obtain ⟨_, _, hspecA⟩ := suffixRange_spec T A
  have hltAB : (suffixRange T (A ++ B)).1 < (suffixRange T (A ++ B)).2 :=
    (occurs_iff_suffixRange_lt T (A ++ B)).mp h
  have hfirst : (suffixRange T A).1 ≤ (suffixRange T (A ++ B)).1 := by
    have hk : (suffixRange T (A ++ B)).1 < T.length := by omega
    have hAB := (hspecAB _ hk).mpr ⟨le_rfl, hltAB⟩
    exact ((hspecA _ hk).mp ((List.prefix_append A B).trans hAB)).1
  have hlast : (suffixRange T (A ++ B)).2 ≤ (suffixRange T A).2 := by
    have hk : (suffixRange T (A ++ B)).2 - 1 < T.length := by omega
    have hAB := (hspecAB _ hk).mpr ⟨by omega, by omega⟩
    have hA := ((hspecA _ hk).mp ((List.prefix_append A B).trans hAB)).2
    omega
  exact ⟨hfirst, hltAB, hlast⟩

omit [LinearOrder α] in
/-- Helper: splitting `T.drop pos` when `A <+: T.drop pos`. -/
private theorem drop_eq_append_of_prefix {T A : List α} {pos : ℕ} (hA : A <+: T.drop pos) :
    T.drop pos = A ++ T.drop (pos + A.length) := by
  have h := (List.take_append_drop A.length (T.drop pos)).symm
  rw [← List.prefix_iff_eq_take.mp hA, List.drop_drop] at h
  exact h

/-- Key order-preservation property for Theorem 1 (`th:concat`, `main.tex:334`):
within `SR(A, T)`, skipping `|A|` characters preserves strict suffix-array order. -/
theorem sa_shift_order_mono (T A : List α) {m₁ m₂ : ℕ}
    (hm₁ : m₁ < T.length) (hm₂ : m₂ < T.length) (hlt : m₁ < m₂)
    (hA₁ : A <+: T.drop ((suffixArray T)[m₁]'(by rw [length_sa]; exact hm₁)))
    (hA₂ : A <+: T.drop ((suffixArray T)[m₂]'(by rw [length_sa]; exact hm₂)))
    (hp₁ : (suffixArray T)[m₁]'(by rw [length_sa]; exact hm₁) + A.length < T.length)
    (hp₂ : (suffixArray T)[m₂]'(by rw [length_sa]; exact hm₂) + A.length < T.length) :
    (isa T)[(suffixArray T)[m₁]'(by rw [length_sa]; exact hm₁) + A.length]'(by
        rw [size_isa]; exact hp₁) <
      (isa T)[(suffixArray T)[m₂]'(by rw [length_sa]; exact hm₂) + A.length]'(by
        rw [size_isa]; exact hp₂) := by
  rw [isa_lt_iff_drop_lt T hp₁ hp₂]
  have hdrop := sa_drop_lt_drop T hlt hm₂
  rw [drop_eq_append_of_prefix hA₁, drop_eq_append_of_prefix hA₂] at hdrop
  have cancel_left : ∀ (p u v : List α), p ++ u < p ++ v → u < v := by
    intro p u v h
    induction p with
    | nil => simpa using h
    | cons c cs ih => exact ih (List.lex_cons_iff.mp h)
  exact cancel_left A _ _ hdrop

/-- Within `SR(A, T)`, if a suffix ends right after `A` (`SA[m₂] + |A| = |T|`), it cannot
follow another suffix in `SR(A, T)` (`m₁ < m₂` is impossible). -/
theorem sa_shift_eq_len_first (T A : List α) {m₁ m₂ : ℕ}
    (hm₁ : m₁ < T.length) (hm₂ : m₂ < T.length) (hlt : m₁ < m₂)
    (hA₁ : A <+: T.drop ((suffixArray T)[m₁]'(by rw [length_sa]; exact hm₁)))
    (hA₂ : A <+: T.drop ((suffixArray T)[m₂]'(by rw [length_sa]; exact hm₂))) :
    (suffixArray T)[m₂]'(by rw [length_sa]; exact hm₂) + A.length < T.length := by
  have hsa2 : (suffixArray T)[m₂]'(by rw [length_sa]; exact hm₂) < T.length := sa_getElem_lt T hm₂
  have hle : (suffixArray T)[m₂]'(by rw [length_sa]; exact hm₂) + A.length ≤ T.length := by
    have := hA₂.length_le
    simp only [List.length_drop] at this
    omega
  by_contra hnot
  have heq : (suffixArray T)[m₂]'(by rw [length_sa]; exact hm₂) + A.length = T.length := by omega
  have hd2 : T.drop ((suffixArray T)[m₂]'(by rw [length_sa]; exact hm₂)) = A := by
    have htake := List.prefix_iff_eq_take.mp hA₂
    have hlen :
        (T.drop ((suffixArray T)[m₂]'(by rw [length_sa]; exact hm₂))).length = A.length := by
      simp only [List.length_drop]; omega
    rw [← hlen, List.take_length] at htake
    exact htake.symm
  have hdrop := sa_drop_lt_drop T hlt hm₂
  rw [hd2] at hdrop
  exact not_lt_of_ge (List.isPrefix_le hA₁) hdrop

/-- Binary-search probe for Algorithm 1 (`alg:concat`, `main.tex:407,420`):
returns `true` iff `SA[m] + |A| ≥ |T|` or `ISA[SA[m] + |A|] < bound`. -/
def concatProbe (T : List α) (lenA bound : ℕ) (m : ℕ) : Bool :=
  let pos := (suffixArray T)[m]! + lenA
  decide (T.length ≤ pos ∨ (isa T)[pos]! < bound)

/-- Repaired Algorithm 1 (`alg:concat`, `main.tex:391-437`):
given `|A|`, `SR(A, T)`, and `SR(B, T)`, computes `SR(A ++ B, T)` (for nonempty `B`) via two
binary searches on `SR(A, T)`, using the repaired emptiness test `if first = last` instead of
the literal `if l = r` at `main.tex:430`. -/
def concatRange (T : List α) (lenA : ℕ) (srA srB : ℕ × ℕ) : ℕ × ℕ :=
  let first := lowerBound (concatProbe T lenA srB.1) srA.1 srA.2
  let last := lowerBound (concatProbe T lenA srB.2) srA.1 srA.2
  if first = last then (0, 0) else (first, last)

/-- Full concatenation algorithm handling both empty and nonempty `B` (`th:concat`). -/
def concatRangeFull (T : List α) (lenA lenB : ℕ) (srA srB : ℕ × ℕ) : ℕ × ℕ :=
  if lenB = 0 then srA else concatRange T lenA srA srB

/-- `concatProbe T A.length bound` is antitone on `SR(A, T)`. -/
private theorem concatProbe_antitone (T A : List α) (bound : ℕ) :
    ∀ m m', (suffixRange T A).1 ≤ m → m ≤ m' → m' < (suffixRange T A).2 →
      concatProbe T A.length bound m' = true → concatProbe T A.length bound m = true := by
  intro m m' hm hmm' hm' htrue
  rcases eq_or_lt_of_le hmm' with rfl | hlt
  · exact htrue
  · obtain ⟨_, h2A, hspecA⟩ := suffixRange_spec T A
    have hm_lt : m < T.length := by omega
    have hm'_lt : m' < T.length := by omega
    have hAm : A <+: T.drop ((suffixArray T)[m]'(by rw [length_sa]; exact hm_lt)) :=
      (hspecA m hm_lt).mpr ⟨hm, by omega⟩
    have hAm' : A <+: T.drop ((suffixArray T)[m']'(by rw [length_sa]; exact hm'_lt)) :=
      (hspecA m' hm'_lt).mpr ⟨by omega, hm'⟩
    have hp' : (suffixArray T)[m']'(by rw [length_sa]; exact hm'_lt) + A.length < T.length :=
      sa_shift_eq_len_first T A hm_lt hm'_lt hlt hAm hAm'
    dsimp only [concatProbe] at htrue ⊢
    rw [decide_eq_true_eq, getElem!_pos (suffixArray T) m' (by rw [length_sa]; exact hm'_lt)]
      at htrue
    rw [decide_eq_true_eq, getElem!_pos (suffixArray T) m (by rw [length_sa]; exact hm_lt)]
    rcases htrue with hge | hisa'
    · omega
    · by_cases hp : (suffixArray T)[m]'(by rw [length_sa]; exact hm_lt) + A.length < T.length
      · right
        rw [getElem!_pos (isa T) _ (by rw [size_isa]; exact hp')] at hisa'
        rw [getElem!_pos (isa T) _ (by rw [size_isa]; exact hp)]
        exact (sa_shift_order_mono T A hm_lt hm'_lt hlt hAm hAm' hp hp').trans hisa'
      · left; omega

/-- **Theorem 1 (correctness of repaired Algorithm 1)** (`th:concat`, `alg:concat`,
`main.tex:328-335, 391-437`):
For any `A` and nonempty `B`, `concatRange T |A| (SR(A, T)) (SR(B, T)) = SR(A ++ B, T)`. -/
theorem concatRange_eq_suffixRange (T A B : List α) (hB : B ≠ []) :
    concatRange T A.length (suffixRange T A) (suffixRange T B) = suffixRange T (A ++ B) := by
  obtain ⟨h1A, h2A, hspecA⟩ := suffixRange_spec T A
  obtain ⟨h1B, h2B, hspecB⟩ := suffixRange_spec T B
  have hs1 := lowerBound_spec (concatProbe T A.length (suffixRange T B).1)
    (lo := (suffixRange T A).1) (hi := (suffixRange T A).2)
    (concatProbe_antitone T A (suffixRange T B).1)
  have hs2 := lowerBound_spec (concatProbe T A.length (suffixRange T B).2)
    (lo := (suffixRange T A).1) (hi := (suffixRange T A).2)
    (concatProbe_antitone T A (suffixRange T B).2)
  set first := lowerBound (concatProbe T A.length (suffixRange T B).1)
    (suffixRange T A).1 (suffixRange T A).2
  set last := lowerBound (concatProbe T A.length (suffixRange T B).2)
    (suffixRange T A).1 (suffixRange T A).2
  have hmaxA : max (suffixRange T A).1 (suffixRange T A).2 = (suffixRange T A).2 :=
    max_eq_right h1A
  rw [hmaxA] at hs1 hs2
  have hchar : ∀ (k : ℕ) (hk : k < T.length),
      A ++ B <+: T.drop ((suffixArray T)[k]'(by rw [length_sa]; exact hk)) ↔
        first ≤ k ∧ k < last := by
    intro k hk
    constructor
    · intro hAB
      have hA : A <+: T.drop ((suffixArray T)[k]'(by rw [length_sa]; exact hk)) :=
        (List.prefix_append A B).trans hAB
      obtain ⟨hk1, hk2⟩ := (hspecA k hk).mp hA
      have hpos_lt : (suffixArray T)[k]'(by rw [length_sa]; exact hk) + A.length < T.length := by
        have hlen := hAB.length_le
        have hBpos : 0 < B.length := List.length_pos_of_ne_nil hB
        simp only [List.length_append, List.length_drop] at hlen
        omega
      have hBpre : B <+: T.drop ((suffixArray T)[k]'(by rw [length_sa]; exact hk) + A.length) := by
        obtain ⟨s, hs⟩ := hAB
        refine ⟨s, ?_⟩
        have := congrArg (List.drop A.length) hs
        simpa only [List.append_assoc, List.drop_left, List.drop_drop, Nat.add_comm] using this
      have hisa_mem : (suffixRange T B).1 ≤
            (isa T)[(suffixArray T)[k]'(by rw [length_sa]; exact hk) + A.length]'(by
              rw [size_isa]; exact hpos_lt) ∧
          (isa T)[(suffixArray T)[k]'(by rw [length_sa]; exact hk) + A.length]'(by
            rw [size_isa]; exact hpos_lt) < (suffixRange T B).2 :=
        (hspecB _ (isa_lt T hpos_lt)).mp (by rwa [sa_isa T hpos_lt])
      have hprobe1 : concatProbe T A.length (suffixRange T B).1 k = false := by
        dsimp only [concatProbe]
        rw [decide_eq_false_iff_not, getElem!_pos (suffixArray T) k (by rw [length_sa]; exact hk),
          getElem!_pos (isa T) _ (by rw [size_isa]; exact hpos_lt)]
        omega
      have hprobe2 : concatProbe T A.length (suffixRange T B).2 k = true := by
        dsimp only [concatProbe]
        rw [decide_eq_true_eq, getElem!_pos (suffixArray T) k (by rw [length_sa]; exact hk),
          getElem!_pos (isa T) _ (by rw [size_isa]; exact hpos_lt)]
        exact Or.inr hisa_mem.2
      constructor
      · by_contra hlt
        have := hs1.2.2.1 k hk1 (by omega)
        rw [hprobe1] at this; cases this
      · by_contra hge
        have := hs2.2.2.2 k (by omega) hk2
        rw [hprobe2] at this; cases this
    · rintro ⟨hk1, hk2⟩
      have hA_mem : (suffixRange T A).1 ≤ k ∧ k < (suffixRange T A).2 := ⟨by omega, by omega⟩
      have hA : A <+: T.drop ((suffixArray T)[k]'(by rw [length_sa]; exact hk)) :=
        (hspecA k hk).mpr hA_mem
      have hprobe1 : concatProbe T A.length (suffixRange T B).1 k = false :=
        hs1.2.2.2 k hk1 hA_mem.2
      have hprobe2 : concatProbe T A.length (suffixRange T B).2 k = true :=
        hs2.2.2.1 k hA_mem.1 hk2
      dsimp only [concatProbe] at hprobe1 hprobe2
      rw [decide_eq_false_iff_not, getElem!_pos (suffixArray T) k (by rw [length_sa]; exact hk)]
        at hprobe1
      rw [decide_eq_true_eq, getElem!_pos (suffixArray T) k (by rw [length_sa]; exact hk)]
        at hprobe2
      have hpos_lt : (suffixArray T)[k]'(by rw [length_sa]; exact hk) + A.length < T.length := by
        omega
      rw [getElem!_pos (isa T) _ (by rw [size_isa]; exact hpos_lt)] at hprobe1 hprobe2
      have hisa_mem : (suffixRange T B).1 ≤
            (isa T)[(suffixArray T)[k]'(by rw [length_sa]; exact hk) + A.length]'(by
              rw [size_isa]; exact hpos_lt) ∧
          (isa T)[(suffixArray T)[k]'(by rw [length_sa]; exact hk) + A.length]'(by
            rw [size_isa]; exact hpos_lt) < (suffixRange T B).2 := by
        omega
      have hBpre : B <+: T.drop ((suffixArray T)[k]'(by rw [length_sa]; exact hk) + A.length) := by
        have := (hspecB _ (isa_lt T hpos_lt)).mpr hisa_mem
        rwa [sa_isa T hpos_lt] at this
      rw [drop_eq_append_of_prefix hA]
      exact (List.prefix_append_right_inj A).mpr hBpre
  have hfl : first ≤ last := by
    by_contra hgt
    have hlt : last < (suffixRange T A).2 := by omega
    have h1 := hs1.2.2.1 last (by omega) (by omega)
    have h2 := hs2.2.2.2 last le_rfl hlt
    dsimp only [concatProbe] at h1 h2
    rw [decide_eq_true_eq] at h1
    rw [decide_eq_false_iff_not] at h2
    omega
  dsimp only [concatRange]
  change (if first = last then (0, 0) else (first, last)) = suffixRange T (A ++ B)
  split_ifs with heq
  · symm
    apply suffixRange_eq_zero_of_not_occurs
    intro hocc
    obtain ⟨i, hi, hpre⟩ := occurs_iff.mp hocc
    have hr := isa_lt T hi
    have hmem := (hchar _ hr).mp (by rwa [sa_isa T hi])
    omega
  · exact (suffixRange_eq_of_spec (by omega) (by omega) hchar).symm

/-- **Theorem 1 (general form)** (`th:concat`, `main.tex:328-331`):
`concatRangeFull` computes `SR(A ++ B, T)` for all strings `A` and `B` (including `B = []`). -/
theorem concatRangeFull_eq_suffixRange (T A B : List α) :
    concatRangeFull T A.length B.length (suffixRange T A) (suffixRange T B) =
      suffixRange T (A ++ B) := by
  dsimp only [concatRangeFull]
  split_ifs with h0
  · have hB : B = [] := List.eq_nil_of_length_eq_zero h0
    subst hB
    simp
  · exact concatRange_eq_suffixRange T A B (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero h0))

/-- Query-monad version of Algorithm 1 (`alg:concat`) performing two `lowerBoundBy` bisections
over `BiProbeQ`. -/
def concatRangeQ (srA : ℕ × ℕ) : FreeM BiProbeQ (ℕ × ℕ) := do
  let first ← lowerBoundBy (fun m => FreeM.lift (.probeLo m)) srA.1 srA.2
  let last ← lowerBoundBy (fun m => FreeM.lift (.probeHi m)) srA.1 srA.2
  pure (if first = last then (0, 0) else (first, last))

/-- Evaluating `concatRangeQ` against the two `concatProbe` oracles reproduces `concatRange`. -/
theorem eval_concatRangeQ (T : List α) (lenA : ℕ) (srA srB : ℕ × ℕ) :
    (concatRangeQ srA).eval (fun
      | .probeLo m => concatProbe T lenA srB.1 m
      | .probeHi m => concatProbe T lenA srB.2 m) =
      concatRange T lenA srA srB := by
  simp only [concatRangeQ, FreeM.eval_bind, FreeM.eval_pure, eval_lowerBoundBy, FreeM.eval_lift]
  rfl

/-- **Theorem 1 (query complexity bound)** (`th:concat`, `main.tex:328-331`):
`concatRangeQ` performs at most `2 * (Nat.log 2 |T| + 1)` suffix-array/ISA probes
(`O(log |T|)` time). -/
theorem concatRangeQ_queries_le {n : ℕ} {srA : ℕ × ℕ} (hhi : srA.2 ≤ n)
    (oracle : {ι : Type} → BiProbeQ ι → ι) :
    (concatRangeQ srA).countQueries oracle ≤ 2 * (Nat.log 2 n + 1) := by
  simp only [concatRangeQ, FreeM.countQueries_bind, FreeM.countQueries_pure]
  have h1 := countQueries_lowerBoundBy_le oracle (fun m => FreeM.lift (.probeLo m))
    (c := 1) (lo := srA.1) (hi := srA.2) (fun _ _ _ => by simp)
  have h2 := countQueries_lowerBoundBy_le oracle (fun m => FreeM.lift (.probeHi m))
    (c := 1) (lo := srA.1) (hi := srA.2) (fun _ _ _ => by simp)
  have hlog : Nat.log 2 (srA.2 - srA.1) ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
  omega

/-- Literal two-variable `while l < r` binary-search loop returning the final `(l, r)` pair on
termination (`alg:concat`, `main.tex:405-412, 418-425`). -/
def lowerBoundPair (t : ℕ → Bool) (l r : ℕ) : ℕ × ℕ :=
  if _ : l < r then
    let m := (l + r) / 2
    if t m then lowerBoundPair t (m + 1) r else lowerBoundPair t l m
  else
    (l, r)
termination_by r - l
decreasing_by all_goals omega

/-- When `r ≤ l`, `lowerBoundPair` terminates immediately returning `(l, r)`. -/
theorem lowerBoundPair_of_ge (t : ℕ → Bool) {l r : ℕ} (hle : r ≤ l) :
    lowerBoundPair t l r = (l, r) := by
  rw [lowerBoundPair, dite_eq_right (Nat.not_lt.mpr hle)]

/-- Whenever `l ≤ r` initially, the `while l < r` loop terminates with `l = r`. -/
theorem lowerBoundPair_eq_of_le (t : ℕ → Bool) {l r : ℕ} (hlr : l ≤ r) :
    (lowerBoundPair t l r).1 = (lowerBoundPair t l r).2 := by
  fun_induction lowerBoundPair t l r with
  | case1 _ _ _ _ _ ihR => exact ihR (by omega)
  | case2 _ _ _ _ _ ihL => exact ihL (by omega)
  | case3 _ _ _ => omega

/-- Literal transcription of Algorithm 1 (`alg:concat`, `main.tex:404-434`), executing both
two-variable `while l < r` loops and checking the literal final test `if l = r` at
`main.tex:430` on the final `(l, r)` pair from the second `while l < r` loop. -/
def concatRangeLiteral (T : List α) (lenA : ℕ) (srA srB : ℕ × ℕ) : ℕ × ℕ :=
  let first := (lowerBoundPair (concatProbe T lenA srB.1) srA.1 srA.2).1
  let (l, r) := lowerBoundPair (concatProbe T lenA srB.2) srA.1 srA.2
  let last := l
  if l = r then (0, 0) else (first, last)

/-- Unfolding equation for `concatRangeLiteral`. -/
theorem concatRangeLiteral_eq (T : List α) (lenA : ℕ) (srA srB : ℕ × ℕ) :
    concatRangeLiteral T lenA srA srB =
      let first := (lowerBoundPair (concatProbe T lenA srB.1) srA.1 srA.2).1
      let (l, r) := lowerBoundPair (concatProbe T lenA srB.2) srA.1 srA.2
      if l = r then (0, 0) else (first, l) := by rfl

/-- Counterexample lemma for `alg:concat:430`: whenever `srA.1 ≤ srA.2` initially, the second
`while l < r` loop terminates with `l = r`, so the literal test `if l = r` evaluates to `true`
and returns `(0, 0)` even when `A ++ B` occurs in `T`. -/
theorem alg_concat_literal_always_empty (T : List α) (lenA : ℕ) {srA : ℕ × ℕ}
    (hsrA : srA.1 ≤ srA.2) (srB : ℕ × ℕ) :
    concatRangeLiteral T lenA srA srB = (0, 0) := by
  dsimp only [concatRangeLiteral]
  rw [ite_eq_left (lowerBoundPair_eq_of_le (concatProbe T lenA srB.2) hsrA)]

/-- Worked example from Figure 1 (`fig:concat_example`, `main.tex:339-378`):
encoding `'a' ↦ 0, 'b' ↦ 1, 'c' ↦ 2` for `S = "abacabababaaca"`, we verify the exact 14-entry
suffix array from Figure 1, `SR("aba", S) = [2, 6)`, `SR("ba", S) = [8, 12)`,
`SR("ababa", S) = [3, 5)`, that `concatRange` returns `(3, 5)`, and that literal
`alg:concat:430` disagrees with `SR("ababa", S)`. -/
theorem fig_concat_example :
    let T : List ℕ := [0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 2, 0]
    let A : List ℕ := [0, 1, 0]
    let B : List ℕ := [1, 0]
    suffixArray T = [13, 10, 8, 6, 4, 0, 11, 2, 9, 7, 5, 1, 12, 3] ∧
      suffixRange T A = (2, 6) ∧
      suffixRange T B = (8, 12) ∧
      suffixRange T (A ++ B) = (3, 5) ∧
      concatRange T A.length (2, 6) (8, 12) = (3, 5) ∧
      concatRangeLiteral T A.length (2, 6) (8, 12) ≠ suffixRange T (A ++ B) := by
  let T : List ℕ := [0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 2, 0]
  let A : List ℕ := [0, 1, 0]
  let B : List ℕ := [1, 0]
  let saExp : List ℕ := [13, 10, 8, 6, 4, 0, 11, 2, 9, 7, 5, 1, 12, 3]
  have hsa_exp : IsSuffixArray T saExp := by decide
  have hsa_eq : suffixArray T = saExp :=
    suffixArray_unique (isSuffixArray_sa T) hsa_exp
  have hsrA : suffixRange T A = (2, 6) := by
    refine suffixRange_eq_of_spec (by omega) (by decide) fun k hk => ?_
    have hcheck : ∀ k : Fin 14, A <+: T.drop saExp[k.1] ↔ 2 ≤ k.1 ∧ k.1 < 6 := by decide
    simpa only [hsa_eq] using hcheck ⟨k, hk⟩
  have hsrB : suffixRange T B = (8, 12) := by
    refine suffixRange_eq_of_spec (by omega) (by decide) fun k hk => ?_
    have hcheck : ∀ k : Fin 14, B <+: T.drop saExp[k.1] ↔ 8 ≤ k.1 ∧ k.1 < 12 := by decide
    simpa only [hsa_eq] using hcheck ⟨k, hk⟩
  have hsrAB : suffixRange T (A ++ B) = (3, 5) := by
    refine suffixRange_eq_of_spec (by omega) (by decide) fun k hk => ?_
    have hcheck : ∀ k : Fin 14, A ++ B <+: T.drop saExp[k.1] ↔ 3 ≤ k.1 ∧ k.1 < 5 := by decide
    simpa only [hsa_eq] using hcheck ⟨k, hk⟩
  have hcat : concatRange T A.length (2, 6) (8, 12) = (3, 5) := by
    rw [← hsrA, ← hsrB, concatRange_eq_suffixRange T A B (by decide), hsrAB]
  refine ⟨hsa_eq, hsrA, hsrB, hsrAB, hcat, ?_⟩
  rw [alg_concat_literal_always_empty T A.length (by decide) (8, 12), hsrAB]
  decide

/-! ## Lemma 5: Extending a Suffix Range from a Single Index (`lem:extend_sr`) -/

/-- **Algorithm for Lemma 5** (`lem:extend_sr`, `main.tex:382-389`):
given any index `i ∈ SR(P, T)` and length `|P|`, compute `SR(P, T) = [l, r)` via two binary
searches using LCP queries `lcpSA T · i` and `lcpSA T i ·`. -/
def extendSuffixRange (T : List α) (i lenP : ℕ) : ℕ × ℕ :=
  let l := lowerBound (fun j => decide (lcpSA T j i < lenP)) 0 i
  let r := lowerBound (fun j => decide (lenP ≤ lcpSA T i j)) (i + 1) T.length
  (l, r)

/-- **Lemma 5 (correctness)** (`lem:extend_sr`, `main.tex:382-389`):
Given any rank `i < |T|` whose suffix `T_{SA[i]}` has `P` as a prefix,
`extendSuffixRange T i |P| = SR(P, T)`. -/
theorem extendSuffixRange_eq_suffixRange (T P : List α) {i : ℕ} (hi : i < T.length)
    (hiP : P <+: T.drop ((suffixArray T)[i]'(by rw [length_sa]; exact hi))) :
    extendSuffixRange T i P.length = suffixRange T P := by
  have hl_anti : ∀ m m', 0 ≤ m → m ≤ m' → m' < i →
      decide (lcpSA T m' i < P.length) = true → decide (lcpSA T m i < P.length) = true := by
    intro m m' _ hmm' hm' htrue
    rw [decide_eq_true_eq] at htrue ⊢
    exact lt_of_le_of_lt (lcpSA_mono_left T hmm' hm'.le hi) htrue
  have hr_anti : ∀ m m', i + 1 ≤ m → m ≤ m' → m' < T.length →
      decide (P.length ≤ lcpSA T i m') = true → decide (P.length ≤ lcpSA T i m) = true := by
    intro m m' hm hmm' hm' htrue
    rw [decide_eq_true_eq] at htrue ⊢
    exact htrue.trans (lcpSA_anti_right T (by omega) hmm' hm')
  have hsL := lowerBound_spec (fun j => decide (lcpSA T j i < P.length)) (lo := 0) (hi := i)
    hl_anti
  have hsR := lowerBound_spec (fun j => decide (P.length ≤ lcpSA T i j))
    (lo := i + 1) (hi := T.length) hr_anti
  set l := lowerBound (fun j => decide (lcpSA T j i < P.length)) 0 i
  set r := lowerBound (fun j => decide (P.length ≤ lcpSA T i j)) (i + 1) T.length
  have hmaxL : max 0 i = i := max_eq_right (Nat.zero_le i)
  have hmaxR : max (i + 1) T.length = T.length := max_eq_right hi
  rw [hmaxL] at hsL
  rw [hmaxR] at hsR
  have hpre_iff_lcp : ∀ (k : ℕ) (hk : k < T.length),
      P <+: T.drop ((suffixArray T)[k]'(by rw [length_sa]; exact hk)) ↔
        P.length ≤ lcpSA T i k := by
    intro k hk
    dsimp only [lcpSA]
    rw [getElem!_pos (suffixArray T) i (by rw [length_sa]; exact hi),
      getElem!_pos (suffixArray T) k (by rw [length_sa]; exact hk),
      List.le_lcpLen_iff, List.prefix_iff_eq_take]
    have htake_i := List.prefix_iff_eq_take.mp hiP
    constructor
    · intro hkP
      refine ⟨hiP.length_le, ?_, htake_i.symm.trans hkP⟩
      have := congrArg List.length hkP
      rw [List.length_take] at this
      omega
    · rintro ⟨_, _, heq⟩
      exact htake_i.trans heq
  symm
  refine suffixRange_eq_of_spec (by omega) hsR.2.1 fun k hk => ?_
  rw [hpre_iff_lcp k hk]
  rcases lt_trichotomy k i with hki | hki | hik
  · rw [lcpSA_comm T i k]
    constructor
    · intro hge
      refine ⟨?_, by omega⟩
      by_contra hlt
      have htrue := hsL.2.2.1 k (Nat.zero_le _) (by omega)
      rw [decide_eq_true_eq] at htrue
      omega
    · rintro ⟨hlk, _⟩
      have hfalse := hsL.2.2.2 k hlk hki
      rw [decide_eq_false_iff_not] at hfalse
      omega
  · subst hki
    constructor
    · intro _; omega
    · intro _
      exact (hpre_iff_lcp k hi).mp hiP
  · constructor
    · intro hge
      refine ⟨by omega, ?_⟩
      by_contra hnot
      have hfalse := hsR.2.2.2 k (by omega) hk
      rw [decide_eq_false_iff_not] at hfalse
      exact hfalse hge
    · rintro ⟨_, hkr⟩
      have htrue := hsR.2.2.1 k (by omega) hkr
      rwa [decide_eq_true_eq] at htrue

/-- Query-monad version of Lemma 5 (`lem:extend_sr`), performing two `lowerBoundBy` bisections
over LCP RMQ probes. -/
def extendSuffixRangeQ (n i : ℕ) : FreeM BiProbeQ (ℕ × ℕ) := do
  let l ← lowerBoundBy (fun j => FreeM.lift (.probeLo j)) 0 i
  let r ← lowerBoundBy (fun j => FreeM.lift (.probeHi j)) (i + 1) n
  pure (l, r)

/-- Evaluating `extendSuffixRangeQ` against LCP RMQ oracles reproduces `extendSuffixRange`. -/
theorem eval_extendSuffixRangeQ (T : List α) (i lenP : ℕ) :
    (extendSuffixRangeQ T.length i).eval (fun
      | .probeLo j => decide (lcpSA T j i < lenP)
      | .probeHi j => decide (lenP ≤ lcpSA T i j)) =
      extendSuffixRange T i lenP := by
  simp only [extendSuffixRangeQ, FreeM.eval_bind, FreeM.eval_pure, eval_lowerBoundBy,
    FreeM.eval_lift]
  rfl

/-- **Lemma 5 (query complexity bound)** (`lem:extend_sr`, `main.tex:382-385`):
`extendSuffixRangeQ` makes at most `2 * (Nat.log 2 |T| + 1)` LCP RMQ queries (`O(log |T|)`). -/
theorem extendSuffixRangeQ_queries_le {n i : ℕ} (hi : i < n)
    (oracle : {ι : Type} → BiProbeQ ι → ι) :
    (extendSuffixRangeQ n i).countQueries oracle ≤ 2 * (Nat.log 2 n + 1) := by
  simp only [extendSuffixRangeQ, FreeM.countQueries_bind, FreeM.countQueries_pure]
  have h1 := countQueries_lowerBoundBy_le oracle (fun j => FreeM.lift (.probeLo j))
    (c := 1) (lo := 0) (hi := i) (fun _ _ _ => by simp)
  have h2 := countQueries_lowerBoundBy_le oracle (fun j => FreeM.lift (.probeHi j))
    (c := 1) (lo := i + 1) (hi := n) (fun _ _ _ => by simp)
  have hlog1 : Nat.log 2 (i - 0) ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
  have hlog2 : Nat.log 2 (n - (i + 1)) ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
  omega

/-! ## Lemma 6: Removing Characters from the Beginning or End (`lem:remove_from_pattern`) -/

/-- Remove `k` characters from the end of an occurring pattern `P` given `SR(P, T)` and `|P|`
(`lem:remove_from_pattern`, `main.tex:439-448`). -/
def removeSuffixRange (T : List α) (srP : ℕ × ℕ) (lenP k : ℕ) : ℕ × ℕ :=
  extendSuffixRange T srP.1 (lenP - k)

/-- Remove `k` characters from the beginning of an occurring pattern `P` given `SR(P, T)` and
`|P|` (`lem:remove_from_pattern`, `main.tex:439-448`). -/
def removePrefixRange (T : List α) (srP : ℕ × ℕ) (lenP k : ℕ) : ℕ × ℕ :=
  extendSuffixRange T (isa T)[(suffixArray T)[srP.1]! + k]! (lenP - k)

/-- **Lemma 6 (removing `k < |P|` characters from the end)** (`lem:remove_from_pattern`,
`main.tex:439-448`). -/
theorem removeSuffixRange_eq (T P : List α) (hP : Occurs P T) {k : ℕ} (hk : k < P.length) :
    removeSuffixRange T (suffixRange T P) P.length k =
      suffixRange T (P.take (P.length - k)) := by
  obtain ⟨_, h2, hspec⟩ := suffixRange_spec T P
  have hlt : (suffixRange T P).1 < (suffixRange T P).2 := (occurs_iff_suffixRange_lt T P).mp hP
  have hidx : (suffixRange T P).1 < T.length := by omega
  have hpre : P <+: T.drop ((suffixArray T)[(suffixRange T P).1]'(by rw [length_sa]; exact hidx)) :=
    (hspec _ hidx).mpr ⟨le_rfl, hlt⟩
  have hpre' : P.take (P.length - k) <+:
      T.drop ((suffixArray T)[(suffixRange T P).1]'(by rw [length_sa]; exact hidx)) :=
    (List.take_prefix _ P).trans hpre
  have hlen : (P.take (P.length - k)).length = P.length - k :=
    List.length_take_of_le (by omega)
  dsimp only [removeSuffixRange]
  have hmain := extendSuffixRange_eq_suffixRange T (P.take (P.length - k)) hidx hpre'
  rwa [hlen] at hmain

/-- **Lemma 6 (removing `k < |P|` characters from the beginning)** (`lem:remove_from_pattern`,
`main.tex:439-448`). -/
theorem removePrefixRange_eq (T P : List α) (hP : Occurs P T) {k : ℕ} (hk : k < P.length) :
    removePrefixRange T (suffixRange T P) P.length k =
      suffixRange T (P.drop k) := by
  obtain ⟨_, h2, hspec⟩ := suffixRange_spec T P
  have hlt : (suffixRange T P).1 < (suffixRange T P).2 := (occurs_iff_suffixRange_lt T P).mp hP
  have hidx : (suffixRange T P).1 < T.length := by omega
  have hpre : P <+: T.drop ((suffixArray T)[(suffixRange T P).1]'(by rw [length_sa]; exact hidx)) :=
    (hspec _ hidx).mpr ⟨le_rfl, hlt⟩
  have hpos_lt : (suffixArray T)[(suffixRange T P).1]'(by rw [length_sa]; exact hidx) + k <
      T.length := by
    have := hpre.length_le
    simp only [List.length_drop] at this
    omega
  have hdrop_pre : P.drop k <+:
      T.drop ((suffixArray T)[(suffixRange T P).1]'(by rw [length_sa]; exact hidx) + k) := by
    obtain ⟨s, hs⟩ := hpre
    refine ⟨s, ?_⟩
    have h1 := congrArg (List.drop k) hs
    rw [List.drop_append_of_le_length hk.le, List.drop_drop] at h1
    exact h1
  have hlen : (P.drop k).length = P.length - k := List.length_drop
  dsimp only [removePrefixRange]
  rw [getElem!_pos (suffixArray T) _ (by rw [length_sa]; exact hidx),
    getElem!_pos (isa T) _ (by rw [size_isa]; exact hpos_lt)]
  have hmain := extendSuffixRange_eq_suffixRange T (P.drop k) (isa_lt T hpos_lt)
    (by rwa [sa_isa T hpos_lt])
  rwa [hlen] at hmain

/-! ## Theorem 2: Editing a Character in an Occurring Pattern (`th:edit`) -/

/-- First-character comparison probe for single-character suffix range binary search,
requiring no `Inhabited α`. -/
def charProbeLt (T : List α) (c : α) (r : ℕ) : Bool :=
  match T[(suffixArray T)[r]!]? with
  | some x => decide (x < c)
  | none => false

/-- First-character `≤` probe for single-character suffix range binary search. -/
def charProbeLe (T : List α) (c : α) (r : ℕ) : Bool :=
  match T[(suffixArray T)[r]!]? with
  | some x => decide (x ≤ c)
  | none => false

/-- Binary-search computation of `SR([c], T)` in `O(log |T|)` character comparisons. -/
def charSuffixRange (T : List α) (c : α) : ℕ × ℕ :=
  let lo := lowerBound (charProbeLt T c) 0 T.length
  let hi := lowerBound (charProbeLe T c) 0 T.length
  if lo = hi then (0, 0) else (lo, hi)

/-- Query-monad version of `charSuffixRange` (`≤ 2 * (Nat.log 2 |T| + 1)` character probes). -/
def charSuffixRangeQ (n : ℕ) : FreeM BiProbeQ (ℕ × ℕ) := do
  let lo ← lowerBoundBy (fun r => FreeM.lift (.probeLo r)) 0 n
  let hi ← lowerBoundBy (fun r => FreeM.lift (.probeHi r)) 0 n
  pure (if lo = hi then (0, 0) else (lo, hi))

/-- `charSuffixRangeQ` makes at most `2 * (Nat.log 2 |T| + 1)` probes. -/
theorem charSuffixRangeQ_queries_le (n : ℕ) (oracle : {ι : Type} → BiProbeQ ι → ι) :
    (charSuffixRangeQ n).countQueries oracle ≤ 2 * (Nat.log 2 n + 1) := by
  simp only [charSuffixRangeQ, FreeM.countQueries_bind, FreeM.countQueries_pure]
  have h1 := countQueries_lowerBoundBy_le oracle (fun r => FreeM.lift (.probeLo r))
    (c := 1) (lo := 0) (hi := n) (fun _ _ _ => by simp)
  have h2 := countQueries_lowerBoundBy_le oracle (fun r => FreeM.lift (.probeHi r))
    (c := 1) (lo := 0) (hi := n) (fun _ _ _ => by simp)
  simp only [Nat.sub_zero, one_mul] at h1 h2
  omega

/-- `charSuffixRange T c` equals `suffixRange T [c]`. -/
theorem charSuffixRange_eq_suffixRange (T : List α) (c : α) :
    charSuffixRange T c = suffixRange T [c] := by
  have head_mono : ∀ {m m' : ℕ} (hm : m < T.length) (hm' : m' < T.length), m ≤ m' →
      T[(suffixArray T)[m]'(by rw [length_sa]; exact hm)]'(sa_getElem_lt T hm) ≤
        T[(suffixArray T)[m']'(by rw [length_sa]; exact hm')]'(sa_getElem_lt T hm') := by
    intro m m' hm hm' hmm'
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact le_rfl
    · have hdrop := sa_drop_lt_drop T hlt hm'
      rw [List.drop_eq_getElem_cons (sa_getElem_lt T hm),
        List.drop_eq_getElem_cons (sa_getElem_lt T hm')] at hdrop
      rcases List.cons_le_cons_iff'.mp hdrop.le with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
  have hlt_eval : ∀ (r : ℕ) (hr : r < T.length),
      charProbeLt T c r =
        decide (T[(suffixArray T)[r]'(by rw [length_sa]; exact hr)]'(sa_getElem_lt T hr) < c) := by
    intro r hr
    dsimp only [charProbeLt]
    rw [getElem!_pos (suffixArray T) r (by rw [length_sa]; exact hr),
      List.getElem?_eq_getElem (sa_getElem_lt T hr)]
  have hle_eval : ∀ (r : ℕ) (hr : r < T.length),
      charProbeLe T c r =
        decide (T[(suffixArray T)[r]'(by rw [length_sa]; exact hr)]'(sa_getElem_lt T hr) ≤ c) := by
    intro r hr
    dsimp only [charProbeLe]
    rw [getElem!_pos (suffixArray T) r (by rw [length_sa]; exact hr),
      List.getElem?_eq_getElem (sa_getElem_lt T hr)]
  have hlo_anti : ∀ m m', 0 ≤ m → m ≤ m' → m' < T.length →
      charProbeLt T c m' = true → charProbeLt T c m = true := by
    intro m m' _ hmm' hm' htrue
    rw [hlt_eval m' hm', decide_eq_true_eq] at htrue
    rw [hlt_eval m (by omega), decide_eq_true_eq]
    exact lt_of_le_of_lt (head_mono (by omega) hm' hmm') htrue
  have hhi_anti : ∀ m m', 0 ≤ m → m ≤ m' → m' < T.length →
      charProbeLe T c m' = true → charProbeLe T c m = true := by
    intro m m' _ hmm' hm' htrue
    rw [hle_eval m' hm', decide_eq_true_eq] at htrue
    rw [hle_eval m (by omega), decide_eq_true_eq]
    exact (head_mono (by omega) hm' hmm').trans htrue
  have hsLo := lowerBound_spec (charProbeLt T c) (lo := 0) (hi := T.length) hlo_anti
  have hsHi := lowerBound_spec (charProbeLe T c) (lo := 0) (hi := T.length) hhi_anti
  set lo := lowerBound (charProbeLt T c) 0 T.length
  set hi := lowerBound (charProbeLe T c) 0 T.length
  have hmax : max 0 T.length = T.length := max_eq_right (Nat.zero_le _)
  rw [hmax] at hsLo hsHi
  have hchar : ∀ (k : ℕ) (hk : k < T.length),
      [c] <+: T.drop ((suffixArray T)[k]'(by rw [length_sa]; exact hk)) ↔ lo ≤ k ∧ k < hi := by
    intro k hk
    rw [List.drop_eq_getElem_cons (sa_getElem_lt T hk)]
    have hpre_iff :
        ([c] <+: T[(suffixArray T)[k]'(by rw [length_sa]; exact hk)]'(sa_getElem_lt T hk)
          :: T.drop ((suffixArray T)[k]'(by rw [length_sa]; exact hk) + 1)) ↔
        T[(suffixArray T)[k]'(by rw [length_sa]; exact hk)]'(sa_getElem_lt T hk) = c := by
      constructor
      · rintro ⟨s, hs⟩; exact (List.cons.inj hs).1.symm
      · intro heq; exact ⟨_, by rw [heq]; rfl⟩
    rw [hpre_iff]
    constructor
    · intro heq
      constructor
      · by_contra hlt
        have htrue := hsLo.2.2.1 k (Nat.zero_le _) (by omega)
        rw [hlt_eval k hk, decide_eq_true_eq, heq] at htrue
        exact lt_irrefl c htrue
      · by_contra hge
        have hfalse := hsHi.2.2.2 k (by omega) hk
        rw [hle_eval k hk, decide_eq_false_iff_not, heq] at hfalse
        exact hfalse le_rfl
    · rintro ⟨hk1, hk2⟩
      have h1 := hsLo.2.2.2 k hk1 hk
      have h2 := hsHi.2.2.1 k (Nat.zero_le _) hk2
      rw [hlt_eval k hk, decide_eq_false_iff_not] at h1
      rw [hle_eval k hk, decide_eq_true_eq] at h2
      exact le_antisymm h2 (not_lt.mp h1)
  have hlohi : lo ≤ hi := by
    by_contra hgt
    have hhi_lt : hi < T.length := by omega
    have h1 := hsLo.2.2.1 hi (Nat.zero_le _) (by omega)
    have h2 := hsHi.2.2.2 hi le_rfl hhi_lt
    rw [hlt_eval hi hhi_lt, decide_eq_true_eq] at h1
    rw [hle_eval hi hhi_lt, decide_eq_false_iff_not] at h2
    exact h2 h1.le
  dsimp only [charSuffixRange]
  change (if lo = hi then (0, 0) else (lo, hi)) = suffixRange T [c]
  split_ifs with heq
  · symm
    apply suffixRange_eq_zero_of_not_occurs
    intro hocc
    obtain ⟨i, hi', hpre⟩ := occurs_iff.mp hocc
    have hmem := (hchar _ (isa_lt T hi')).mp (by rwa [sa_isa T hi'])
    omega
  · exact (suffixRange_eq_of_spec (by omega) hsHi.2.1 hchar).symm

/-- **Theorem 2 (character insertion)** (`th:edit`, `main.tex:452-459`):
given `SR(P, T)` and `|P|` for an occurring pattern `P`, compute `SR(P', T)` after inserting
character `c` at position `i ≤ |P|`. -/
def editOccurringInsert (T : List α) (lenP : ℕ) (srP : ℕ × ℕ) (i : ℕ) (c : α) : ℕ × ℕ :=
  let srC := charSuffixRange T c
  if i = 0 then
    concatRangeFull T 1 lenP srC srP
  else if i = lenP then
    concatRangeFull T lenP 1 srP srC
  else
    let srLeft := removeSuffixRange T srP lenP (lenP - i)
    let srRight := removePrefixRange T srP lenP i
    let srLeftC := concatRangeFull T i 1 srLeft srC
    concatRangeFull T (i + 1) (lenP - i) srLeftC srRight

/-- **Theorem 2 (character deletion)** (`th:edit`, `main.tex:452-459`):
given `SR(P, T)` and `|P|` for an occurring pattern `P`, compute `SR(P', T)` after deleting the
character at position `i < |P|`. -/
def editOccurringDelete (T : List α) (lenP : ℕ) (srP : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  if lenP = 1 then
    (0, T.length)
  else if i = 0 then
    removePrefixRange T srP lenP 1
  else if i + 1 = lenP then
    removeSuffixRange T srP lenP 1
  else
    let srLeft := removeSuffixRange T srP lenP (lenP - i)
    let srRight := removePrefixRange T srP lenP (i + 1)
    concatRangeFull T i (lenP - (i + 1)) srLeft srRight

/-- **Theorem 2 (insertion correctness)** (`th:edit`, `main.tex:452-459`):
`editOccurringInsert` computes `SR(P.take i ++ [c] ++ P.drop i, T)`. -/
theorem editOccurringInsert_eq (T P : List α) (hP : Occurs P T) {i : ℕ} (hi : i ≤ P.length)
    (c : α) :
    editOccurringInsert T P.length (suffixRange T P) i c =
      suffixRange T (applyPatternOp P (.insertChar i c)) := by
  dsimp only [editOccurringInsert]
  rw [applyPatternOp_insertChar, charSuffixRange_eq_suffixRange]
  split_ifs with h0 hlen
  · subst h0
    simpa only [List.take_zero, List.nil_append, List.drop_zero, List.length_singleton] using
      concatRangeFull_eq_suffixRange T [c] P
  · subst hlen
    simpa only [List.take_length, List.drop_length, List.append_nil, List.length_singleton] using
      concatRangeFull_eq_suffixRange T P [c]
  · have hlt1 : P.length - i < P.length := by omega
    have hlt2 : i < P.length := by omega
    rw [removeSuffixRange_eq T P hP hlt1, removePrefixRange_eq T P hP hlt2]
    have hsub : P.length - (P.length - i) = i := by omega
    rw [hsub]
    have hlenL : (P.take i).length = i := List.length_take_of_le hi
    have hlenR : (P.drop i).length = P.length - i := List.length_drop
    have hlenLC : (P.take i ++ [c]).length = i + 1 := by simp [hlenL]
    have h1 := concatRangeFull_eq_suffixRange T (P.take i) [c]
    rw [hlenL, List.length_singleton] at h1
    rw [h1]
    have h2 := concatRangeFull_eq_suffixRange T (P.take i ++ [c]) (P.drop i)
    rw [hlenLC, hlenR] at h2
    exact h2

/-- **Theorem 2 (deletion correctness)** (`th:edit`, `main.tex:452-459`):
`editOccurringDelete` computes `SR(P.take i ++ P.drop (i + 1), T)`. -/
theorem editOccurringDelete_eq (T P : List α) (hP : Occurs P T) {i : ℕ} (hi : i < P.length) :
    editOccurringDelete T P.length (suffixRange T P) i =
      suffixRange T (applyPatternOp P (.deleteChar i)) := by
  dsimp only [editOccurringDelete]
  rw [applyPatternOp_deleteChar]
  split_ifs with h1 h0 hlast
  · have hi0 : i = 0 := by omega
    subst hi0
    have hnil : P.take 0 ++ P.drop 1 = [] := by
      simp [List.drop_eq_nil_of_le (by omega : P.length ≤ 1)]
    rw [hnil, suffixRange_nil]
  · subst h0
    simpa only [List.take_zero, List.nil_append] using
      removePrefixRange_eq T P hP (by omega)
  · have hdrop : P.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop, List.append_nil, show i = P.length - 1 by omega]
    exact removeSuffixRange_eq T P hP (by omega)
  · have hlt1 : P.length - i < P.length := by omega
    have hlt2 : i + 1 < P.length := by omega
    rw [removeSuffixRange_eq T P hP hlt1, removePrefixRange_eq T P hP hlt2]
    have hsub : P.length - (P.length - i) = i := by omega
    rw [hsub]
    have hlenL : (P.take i).length = i := List.length_take_of_le hi.le
    have hlenR : (P.drop (i + 1)).length = P.length - (i + 1) := List.length_drop
    have hcat := concatRangeFull_eq_suffixRange T (P.take i) (P.drop (i + 1))
    rw [hlenL, hlenR] at hcat
    exact hcat

/-- Query-monad cost model for Theorem 2 (`th:edit`): tags the up to five double-bisection
calls (char lookup, prefix/suffix extension, and up to two concatenations). -/
inductive EditQ : Type → Type where
  /-- Probe belonging to step `stage ∈ Fin 5` of the edit algorithm. -/
  | step (stage : Fin 5) (q : BiProbeQ Bool) : EditQ Bool

/-- Lift a `BiProbeQ` program into stage `stage` of `EditQ` via `FreeM.liftM`. -/
private def liftStage (stage : Fin 5) (p : FreeM BiProbeQ (ℕ × ℕ)) : FreeM EditQ (ℕ × ℕ) :=
  p.liftM fun
    | .probeLo m => FreeM.lift (.step stage (.probeLo m))
    | .probeHi m => FreeM.lift (.step stage (.probeHi m))

private theorem countQueries_liftStage (stage : Fin 5) (oracle : {ι : Type} → EditQ ι → ι)
    (p : FreeM BiProbeQ (ℕ × ℕ)) :
    (liftStage stage p).countQueries oracle =
      p.countQueries (fun
        | .probeLo m => oracle (.step stage (.probeLo m))
        | .probeHi m => oracle (.step stage (.probeHi m))) := by
  induction p with
  | pure a =>
    change (pure a : FreeM EditQ (ℕ × ℕ)).countQueries oracle = 0
    rfl
  | lift_bind q k ih =>
    cases q with
    | probeLo m =>
      change (liftStage stage (FreeM.lift (.probeLo m) >>= k)).countQueries oracle =
        (FreeM.lift (.probeLo m) >>= k).countQueries _
      have h1 : liftStage stage (FreeM.lift (.probeLo m) >>= k) =
          FreeM.lift (.step stage (.probeLo m)) >>= fun b => liftStage stage (k b) := by
        simp only [liftStage, FreeM.liftM_bind, FreeM.liftM_lift]
      rw [h1, FreeM.countQueries_liftBind, FreeM.countQueries_liftBind, ih]
    | probeHi m =>
      change (liftStage stage (FreeM.lift (.probeHi m) >>= k)).countQueries oracle =
        (FreeM.lift (.probeHi m) >>= k).countQueries _
      have h1 : liftStage stage (FreeM.lift (.probeHi m) >>= k) =
          FreeM.lift (.step stage (.probeHi m)) >>= fun b => liftStage stage (k b) := by
        simp only [liftStage, FreeM.liftM_bind, FreeM.liftM_lift]
      rw [h1, FreeM.countQueries_liftBind, FreeM.countQueries_liftBind, ih]

private theorem eval_liftStage (stage : Fin 5) (oracle : {ι : Type} → EditQ ι → ι)
    (p : FreeM BiProbeQ (ℕ × ℕ)) :
    (liftStage stage p).eval oracle =
      p.eval (fun
        | .probeLo m => oracle (.step stage (.probeLo m))
        | .probeHi m => oracle (.step stage (.probeHi m))) := by
  induction p with
  | pure a =>
    change (pure a : FreeM EditQ (ℕ × ℕ)).eval oracle = a
    rfl
  | lift_bind q k ih =>
    cases q with
    | probeLo m =>
      change (liftStage stage (FreeM.lift (.probeLo m) >>= k)).eval oracle =
        (FreeM.lift (.probeLo m) >>= k).eval _
      have h1 : liftStage stage (FreeM.lift (.probeLo m) >>= k) =
          FreeM.lift (.step stage (.probeLo m)) >>= fun b => liftStage stage (k b) := by
        simp only [liftStage, FreeM.liftM_bind, FreeM.liftM_lift]
      rw [h1, FreeM.eval_liftBind, FreeM.eval_liftBind, ih]
    | probeHi m =>
      change (liftStage stage (FreeM.lift (.probeHi m) >>= k)).eval oracle =
        (FreeM.lift (.probeHi m) >>= k).eval _
      have h1 : liftStage stage (FreeM.lift (.probeHi m) >>= k) =
          FreeM.lift (.step stage (.probeHi m)) >>= fun b => liftStage stage (k b) := by
        simp only [liftStage, FreeM.liftM_bind, FreeM.liftM_lift]
      rw [h1, FreeM.eval_liftBind, FreeM.eval_liftBind, ih]

/-- Evaluating `charSuffixRangeQ` against `charProbeLt`/`charProbeLe` reproduces
`charSuffixRange`. -/
theorem eval_charSuffixRangeQ (T : List α) (c : α) :
    (charSuffixRangeQ T.length).eval (fun
      | .probeLo r => charProbeLt T c r
      | .probeHi r => charProbeLe T c r) =
      charSuffixRange T c := by
  simp only [charSuffixRangeQ, FreeM.eval_bind, FreeM.eval_pure, eval_lowerBoundBy, FreeM.eval_lift]
  rfl

/-- Query-monad program for character insertion (`th:edit`, `main.tex:458`). -/
def editOccurringInsertQ (n lenP i idxL idxR : ℕ) (srP : ℕ × ℕ) : FreeM EditQ (ℕ × ℕ) := do
  let srC ← liftStage 0 (charSuffixRangeQ n)
  if i = 0 then
    if lenP = 0 then pure srC else liftStage 1 (concatRangeQ srC)
  else if i = lenP then
    liftStage 1 (concatRangeQ srP)
  else
    let srLeft ← liftStage 1 (extendSuffixRangeQ n idxL)
    let _srRight ← liftStage 2 (extendSuffixRangeQ n idxR)
    let srLeftC ← liftStage 3 (concatRangeQ srLeft)
    liftStage 4 (concatRangeQ srLeftC)

/-- **Theorem 2 (query complexity bound for insertion)** (`th:edit`, `main.tex:452-459`):
`editOccurringInsertQ` performs at most `10 * (Nat.log 2 |T| + 1)` probes (`O(log |T|)`). -/
theorem editOccurringInsertQ_queries_le {n lenP i idxL idxR : ℕ} {srP : ℕ × ℕ}
    (hidxL : idxL < n) (hidxR : idxR < n) (hsrP : srP.2 ≤ n)
    (oracle : {ι : Type} → EditQ ι → ι) :
    (editOccurringInsertQ n lenP i idxL idxR srP).countQueries oracle ≤
      10 * (Nat.log 2 n + 1) := by
  have eval_lift_le : ∀ (s : Fin 5) (p : FreeM BiProbeQ (ℕ × ℕ)),
      (∀ o : {ι : Type} → BiProbeQ ι → ι, p.countQueries o ≤ 2 * (Nat.log 2 n + 1)) →
      (liftStage s p).countQueries oracle ≤ 2 * (Nat.log 2 n + 1) := fun s p hp => by
    rw [countQueries_liftStage]
    exact hp _
  have eval_bound_char : ((liftStage 0 (charSuffixRangeQ n)).eval oracle).2 ≤ n := by
    rw [eval_liftStage]
    simp only [charSuffixRangeQ, FreeM.eval_bind, FreeM.eval_pure, eval_lowerBoundBy,
      FreeM.eval_lift]
    split_ifs
    · exact Nat.zero_le n
    · have hb := (Cslib.Algorithms.Lean.lowerBound_bounds
        (fun m => oracle (.step 0 (.probeHi m))) 0 n).2
      simpa only [Nat.zero_max] using hb
  have eval_bound_ext : ∀ (s : Fin 5) (idx : ℕ), idx < n →
      ((liftStage s (extendSuffixRangeQ n idx)).eval oracle).2 ≤ n := by
    intro s idx hidx
    rw [eval_liftStage]
    simp only [extendSuffixRangeQ, FreeM.eval_bind, FreeM.eval_pure, eval_lowerBoundBy,
      FreeM.eval_lift]
    have hb := (Cslib.Algorithms.Lean.lowerBound_bounds
      (fun m => oracle (.step s (.probeHi m))) (idx + 1) n).2
    simpa only [max_eq_right (Nat.succ_le_of_lt hidx)] using hb
  have eval_bound_cat : ∀ (s : Fin 5) (sr : ℕ × ℕ), sr.2 ≤ n →
      ((liftStage s (concatRangeQ sr)).eval oracle).2 ≤ n := by
    intro s sr hsr
    rw [eval_liftStage]
    simp only [concatRangeQ, FreeM.eval_bind, FreeM.eval_pure, eval_lowerBoundBy, FreeM.eval_lift]
    split_ifs
    · exact Nat.zero_le n
    · have hb := (Cslib.Algorithms.Lean.lowerBound_bounds
        (fun m => oracle (.step s (.probeHi m))) sr.1 sr.2).2
      have hsr1 : sr.1 ≤ n := by
        by_contra h
        have hlo := Cslib.Algorithms.Lean.lowerBound_of_le
          (fun m => oracle (.step s (.probeLo m))) (by omega : sr.2 ≤ sr.1)
        have hhi := Cslib.Algorithms.Lean.lowerBound_of_le
          (fun m => oracle (.step s (.probeHi m))) (by omega : sr.2 ≤ sr.1)
        omega
      omega
  dsimp only [editOccurringInsertQ]
  simp only [FreeM.countQueries_bind]
  have hc0 := eval_lift_le 0 (charSuffixRangeQ n) (charSuffixRangeQ_queries_le n)
  split_ifs with h0 hlen0 hlen
  · simp only [FreeM.countQueries_pure]
    omega
  · have hc1 := eval_lift_le 1 (concatRangeQ _) (concatRangeQ_queries_le eval_bound_char)
    omega
  · have hc1 := eval_lift_le 1 (concatRangeQ srP) (concatRangeQ_queries_le hsrP)
    omega
  · simp only [FreeM.countQueries_bind]
    have hc1 := eval_lift_le 1 (extendSuffixRangeQ n idxL) (extendSuffixRangeQ_queries_le hidxL)
    have hc2 := eval_lift_le 2 (extendSuffixRangeQ n idxR) (extendSuffixRangeQ_queries_le hidxR)
    have hc3 := eval_lift_le 3 (concatRangeQ _)
      (concatRangeQ_queries_le (eval_bound_ext 1 idxL hidxL))
    have hc4 := eval_lift_le 4 (concatRangeQ _)
      (concatRangeQ_queries_le (eval_bound_cat 3 _ (eval_bound_ext 1 idxL hidxL)))
    omega

/-- Concrete `EditQ` oracle realizing `editOccurringInsert T lenP srP i c`. -/
def editInsertOracle (T : List α) (lenP i : ℕ) (srP : ℕ × ℕ) (c : α) :
    {ι : Type} → EditQ ι → ι :=
  fun
  | .step 0 (.probeLo r) => charProbeLt T c r
  | .step 0 (.probeHi r) => charProbeLe T c r
  | .step 1 (.probeLo m) =>
    if i = 0 then concatProbe T 1 srP.1 m
    else if i = lenP then concatProbe T lenP (charSuffixRange T c).1 m
    else decide (lcpSA T m srP.1 < i)
  | .step 1 (.probeHi m) =>
    if i = 0 then concatProbe T 1 srP.2 m
    else if i = lenP then concatProbe T lenP (charSuffixRange T c).2 m
    else decide (i ≤ lcpSA T srP.1 m)
  | .step 2 (.probeLo m) => decide (lcpSA T m (isa T)[(suffixArray T)[srP.1]! + i]! < lenP - i)
  | .step 2 (.probeHi m) => decide (lenP - i ≤ lcpSA T (isa T)[(suffixArray T)[srP.1]! + i]! m)
  | .step 3 (.probeLo m) => concatProbe T i (charSuffixRange T c).1 m
  | .step 3 (.probeHi m) => concatProbe T i (charSuffixRange T c).2 m
  | .step 4 (.probeLo m) => concatProbe T (i + 1) (removePrefixRange T srP lenP i).1 m
  | .step 4 (.probeHi m) => concatProbe T (i + 1) (removePrefixRange T srP lenP i).2 m

/-- **Theorem 2 (top-level `eval` bridge for insertion)** (`th:edit`, `main.tex:452-459`):
evaluating `editOccurringInsertQ` against `editInsertOracle` reproduces
`editOccurringInsert T lenP srP i c` for all `i ≤ lenP`. -/
theorem eval_editOccurringInsertQ (T : List α) {lenP i : ℕ} (hi : i ≤ lenP) (srP : ℕ × ℕ)
    (c : α) :
    (editOccurringInsertQ T.length lenP i srP.1
      (isa T)[(suffixArray T)[srP.1]! + i]! srP).eval
      (editInsertOracle T lenP i srP c) = editOccurringInsert T lenP srP i c := by
  dsimp only [editOccurringInsertQ, editOccurringInsert]
  rw [FreeM.eval_bind, eval_liftStage]
  have h0 : (charSuffixRangeQ T.length).eval (fun
        | .probeLo m => editInsertOracle T lenP i srP c (.step 0 (.probeLo m))
        | .probeHi m => editInsertOracle T lenP i srP c (.step 0 (.probeHi m))) =
      charSuffixRange T c := by simpa [editInsertOracle] using eval_charSuffixRangeQ T c
  rw [h0]
  split_ifs with hi0 hlen0 hilen
  · simp [concatRangeFull, hlen0]
  · rw [eval_liftStage]
    have hcat := eval_concatRangeQ T 1 (charSuffixRange T c) srP
    have hcat' : (concatRangeQ (charSuffixRange T c)).eval (fun
          | .probeLo m => editInsertOracle T lenP i srP c (.step 1 (.probeLo m))
          | .probeHi m => editInsertOracle T lenP i srP c (.step 1 (.probeHi m))) =
        concatRange T 1 (charSuffixRange T c) srP := by simpa [editInsertOracle, hi0] using hcat
    simp [hcat', concatRangeFull, hlen0]
  · rw [eval_liftStage]
    subst hilen
    have hcat := eval_concatRangeQ T i srP (charSuffixRange T c)
    have hcat' : (concatRangeQ srP).eval (fun
          | .probeLo m => editInsertOracle T i i srP c (.step 1 (.probeLo m))
          | .probeHi m => editInsertOracle T i i srP c (.step 1 (.probeHi m))) =
        concatRange T i srP (charSuffixRange T c) := by simpa [editInsertOracle, hi0] using hcat
    simp [hcat', concatRangeFull]
  · simp only [FreeM.eval_bind, eval_liftStage]
    have hsub : lenP - (lenP - i) = i := by omega
    have hextL : (extendSuffixRangeQ T.length srP.1).eval (fun
          | .probeLo m => editInsertOracle T lenP i srP c (.step 1 (.probeLo m))
          | .probeHi m => editInsertOracle T lenP i srP c (.step 1 (.probeHi m))) =
        removeSuffixRange T srP lenP (lenP - i) := by
      simpa [editInsertOracle, hi0, hilen, removeSuffixRange, hsub] using
        eval_extendSuffixRangeQ T srP.1 i
    rw [hextL]
    have h1 : (concatRangeQ (removeSuffixRange T srP lenP (lenP - i))).eval (fun
          | .probeLo m => editInsertOracle T lenP i srP c (.step 3 (.probeLo m))
          | .probeHi m => editInsertOracle T lenP i srP c (.step 3 (.probeHi m))) =
        concatRange T i (removeSuffixRange T srP lenP (lenP - i)) (charSuffixRange T c) := by
      simpa [editInsertOracle] using
        eval_concatRangeQ T i (removeSuffixRange T srP lenP (lenP - i)) (charSuffixRange T c)
    have hcat1 : (concatRangeQ (removeSuffixRange T srP lenP (lenP - i))).eval (fun
          | .probeLo m => editInsertOracle T lenP i srP c (.step 3 (.probeLo m))
          | .probeHi m => editInsertOracle T lenP i srP c (.step 3 (.probeHi m))) =
        concatRangeFull T i 1 (removeSuffixRange T srP lenP (lenP - i)) (charSuffixRange T c) := by
      simp [h1, concatRangeFull]
    rw [hcat1]
    have h2 : (concatRangeQ (concatRangeFull T i 1 (removeSuffixRange T srP lenP (lenP - i))
          (charSuffixRange T c))).eval (fun
          | .probeLo m => editInsertOracle T lenP i srP c (.step 4 (.probeLo m))
          | .probeHi m => editInsertOracle T lenP i srP c (.step 4 (.probeHi m))) =
        concatRange T (i + 1)
          (concatRangeFull T i 1 (removeSuffixRange T srP lenP (lenP - i)) (charSuffixRange T c))
          (removePrefixRange T srP lenP i) := by
      simpa [editInsertOracle] using eval_concatRangeQ T (i + 1)
        (concatRangeFull T i 1 (removeSuffixRange T srP lenP (lenP - i)) (charSuffixRange T c))
        (removePrefixRange T srP lenP i)
    have hne : lenP - i ≠ 0 := by omega
    simp only [concatRangeFull, hne, ite_false]
    exact h2

/-- End-to-end **Theorem 2** (`th:edit`) bridge for insertion: on any occurring pattern `P` and
`i ≤ |P|`, evaluating `editOccurringInsertQ` yields `SR(applyPatternOp P (.insertChar i c), T)`
while incurring at most `10 * (Nat.log 2 |T| + 1)` probes (`4 * (log₂ |T| + 1)` at endpoints). -/
theorem eval_editOccurringInsertQ_eq_suffixRange (T P : List α) (hP : Occurs P T)
    {i : ℕ} (hi : i ≤ P.length) (c : α) :
    (editOccurringInsertQ T.length P.length i (suffixRange T P).1
      (isa T)[(suffixArray T)[(suffixRange T P).1]! + i]! (suffixRange T P)).eval
      (editInsertOracle T P.length i (suffixRange T P) c) =
      suffixRange T (applyPatternOp P (.insertChar i c)) := by
  rw [eval_editOccurringInsertQ T hi (suffixRange T P) c]
  exact editOccurringInsert_eq T P hP hi c

/-- Query-monad program for character deletion (`th:edit`, `main.tex:458`). -/
def editOccurringDeleteQ (n lenP i idxL idxR : ℕ) : FreeM EditQ (ℕ × ℕ) :=
  if lenP = 1 then
    pure (0, n)
  else if i = 0 then
    liftStage 0 (extendSuffixRangeQ n idxR)
  else if i + 1 = lenP then
    liftStage 0 (extendSuffixRangeQ n idxL)
  else do
    let srLeft ← liftStage 0 (extendSuffixRangeQ n idxL)
    let _srRight ← liftStage 1 (extendSuffixRangeQ n idxR)
    liftStage 2 (concatRangeQ srLeft)

/-- **Theorem 2 (query complexity bound for deletion)** (`th:edit`, `main.tex:452-459`):
`editOccurringDeleteQ` performs at most `6 * (Nat.log 2 |T| + 1)` probes (`O(log |T|)`). -/
theorem editOccurringDeleteQ_queries_le {n lenP i idxL idxR : ℕ}
    (hidxL : idxL < n) (hidxR : idxR < n) (oracle : {ι : Type} → EditQ ι → ι) :
    (editOccurringDeleteQ n lenP i idxL idxR).countQueries oracle ≤
      6 * (Nat.log 2 n + 1) := by
  have eval_lift_le : ∀ (s : Fin 5) (p : FreeM BiProbeQ (ℕ × ℕ)),
      (∀ o : {ι : Type} → BiProbeQ ι → ι, p.countQueries o ≤ 2 * (Nat.log 2 n + 1)) →
      (liftStage s p).countQueries oracle ≤ 2 * (Nat.log 2 n + 1) := fun s p hp => by
    rw [countQueries_liftStage]
    exact hp _
  have eval_bound_ext : ((liftStage 0 (extendSuffixRangeQ n idxL)).eval oracle).2 ≤ n := by
    rw [eval_liftStage]
    simp only [extendSuffixRangeQ, FreeM.eval_bind, FreeM.eval_pure, eval_lowerBoundBy,
      FreeM.eval_lift]
    have hb := (Cslib.Algorithms.Lean.lowerBound_bounds
      (fun m => oracle (.step 0 (.probeHi m))) (idxL + 1) n).2
    simpa only [max_eq_right (Nat.succ_le_of_lt hidxL)] using hb
  dsimp only [editOccurringDeleteQ]
  split_ifs
  · simp only [FreeM.countQueries_pure, Nat.zero_le]
  · have hc0 := eval_lift_le 0 (extendSuffixRangeQ n idxR) (extendSuffixRangeQ_queries_le hidxR)
    omega
  · have hc0 := eval_lift_le 0 (extendSuffixRangeQ n idxL) (extendSuffixRangeQ_queries_le hidxL)
    omega
  · simp only [FreeM.countQueries_bind]
    have hc0 := eval_lift_le 0 (extendSuffixRangeQ n idxL) (extendSuffixRangeQ_queries_le hidxL)
    have hc1 := eval_lift_le 1 (extendSuffixRangeQ n idxR) (extendSuffixRangeQ_queries_le hidxR)
    have hc2 := eval_lift_le 2 (concatRangeQ _) (concatRangeQ_queries_le eval_bound_ext)
    omega

/-- Concrete `EditQ` oracle realizing `editOccurringDelete T lenP srP i`. -/
def editDeleteOracle (T : List α) (lenP : ℕ) (srP : ℕ × ℕ) (i : ℕ) :
    {ι : Type} → EditQ ι → ι :=
  fun
  | .step 0 (.probeLo m) =>
    if i = 0 then
      decide (lcpSA T m (isa T)[(suffixArray T)[srP.1]! + 1]! < lenP - 1)
    else if i + 1 = lenP then
      decide (lcpSA T m srP.1 < lenP - 1)
    else
      decide (lcpSA T m srP.1 < i)
  | .step 0 (.probeHi m) =>
    if i = 0 then
      decide (lenP - 1 ≤ lcpSA T (isa T)[(suffixArray T)[srP.1]! + 1]! m)
    else if i + 1 = lenP then
      decide (lenP - 1 ≤ lcpSA T srP.1 m)
    else
      decide (i ≤ lcpSA T srP.1 m)
  | .step 1 (.probeLo m) =>
    decide (lcpSA T m (isa T)[(suffixArray T)[srP.1]! + (i + 1)]! < lenP - (i + 1))
  | .step 1 (.probeHi m) =>
    decide (lenP - (i + 1) ≤ lcpSA T (isa T)[(suffixArray T)[srP.1]! + (i + 1)]! m)
  | .step 2 (.probeLo m) => concatProbe T i (removePrefixRange T srP lenP (i + 1)).1 m
  | .step 2 (.probeHi m) => concatProbe T i (removePrefixRange T srP lenP (i + 1)).2 m
  | .step _ _ => false

/-- **Theorem 2 (top-level `eval` bridge for deletion)** (`th:edit`, `main.tex:452-459`):
evaluating `editOccurringDeleteQ` against `editDeleteOracle` reproduces
`editOccurringDelete T lenP srP i` for all `i < lenP`. -/
theorem eval_editOccurringDeleteQ (T : List α) {lenP i : ℕ} (hi : i < lenP) (srP : ℕ × ℕ) :
    (editOccurringDeleteQ T.length lenP i srP.1
      (isa T)[(suffixArray T)[srP.1]! + (if i = 0 then 1 else i + 1)]!).eval
      (editDeleteOracle T lenP srP i) =
      editOccurringDelete T lenP srP i := by
  dsimp only [editOccurringDeleteQ, editOccurringDelete]
  split_ifs with h1 hi0 hlast
  · rfl
  · rw [eval_liftStage]
    simpa [editDeleteOracle, hi0, removePrefixRange] using
      eval_extendSuffixRangeQ T (isa T)[(suffixArray T)[srP.1]! + 1]! (lenP - 1)
  · rw [eval_liftStage]
    simpa [editDeleteOracle, hi0, hlast, removeSuffixRange] using
      eval_extendSuffixRangeQ T srP.1 (lenP - 1)
  · simp only [FreeM.eval_bind, eval_liftStage]
    have hsub : lenP - (lenP - i) = i := by omega
    have hextL : (extendSuffixRangeQ T.length srP.1).eval (fun
          | .probeLo m => editDeleteOracle T lenP srP i (.step 0 (.probeLo m))
          | .probeHi m => editDeleteOracle T lenP srP i (.step 0 (.probeHi m))) =
        removeSuffixRange T srP lenP (lenP - i) := by
      simpa [editDeleteOracle, hi0, hlast, removeSuffixRange, hsub] using
        eval_extendSuffixRangeQ T srP.1 i
    rw [hextL]
    have hc : (concatRangeQ (removeSuffixRange T srP lenP (lenP - i))).eval (fun
          | .probeLo m => editDeleteOracle T lenP srP i (.step 2 (.probeLo m))
          | .probeHi m => editDeleteOracle T lenP srP i (.step 2 (.probeHi m))) =
        concatRange T i (removeSuffixRange T srP lenP (lenP - i))
          (removePrefixRange T srP lenP (i + 1)) := by
      simpa [editDeleteOracle] using eval_concatRangeQ T i
        (removeSuffixRange T srP lenP (lenP - i)) (removePrefixRange T srP lenP (i + 1))
    have hne : lenP - (i + 1) ≠ 0 := by omega
    simp [hc, concatRangeFull, hne]

/-- End-to-end **Theorem 2** (`th:edit`) bridge for deletion: on any occurring pattern `P` and
`i < |P|`, evaluating `editOccurringDeleteQ` yields `SR(applyPatternOp P (.deleteChar i), T)`. -/
theorem eval_editOccurringDeleteQ_eq_suffixRange (T P : List α) (hP : Occurs P T)
    {i : ℕ} (hi : i < P.length) :
    (editOccurringDeleteQ T.length P.length i (suffixRange T P).1
      (isa T)[(suffixArray T)[(suffixRange T P).1]! + (if i = 0 then 1 else i + 1)]!).eval
      (editDeleteOracle T P.length (suffixRange T P) i) =
      suffixRange T (applyPatternOp P (.deleteChar i)) := by
  rw [eval_editOccurringDeleteQ T hi (suffixRange T P)]
  exact editOccurringDelete_eq T P hP hi

end Section3
end Papers.arxiv_2506_11318
