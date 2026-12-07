module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Kucherov, Yakov Nekrich, "Online
   computation of normalized substring complexity", arXiv:2510.16454,
   https://arxiv.org/abs/2510.16454. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16454.OnlineUpdate
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic

import Mathlib.Data.List.Lex
import Mathlib.Tactic.Linarith

/-!
# Online Compressed Prefix Array (CPA), BWT, and LCS Recurrence (`CpaCore`)

This module formalizes the combinatorial core of Section 5.1 (`sec:alphai`) of Kucherov and Nekrich
(`arXiv:2510.16454`): the exact online update recurrence for the Compressed Prefix Array (suffix
array of the reversed string with an empty prefix sentinel), its BWT column, its LCS (LCP of
reversed prefixes) array, and $\alpha(wc) = 1 + \max(\mathrm{lcp}_L, \mathrm{lcp}_R)$.

The static CPA is constructed directly from `Cslib.Algorithms.Lean.SuffixArray.suffixArray` on
`w.reverse` and `List.lcpLen` from `CslibFrontier.Foundations.Data.List.CommonPrefix`.

## Main definitions

* `Papers.«arxiv-2510.16454».revPrefix`: reversed length-`t` prefix `(w.take t).reverse`.
* `Papers.«arxiv-2510.16454».IsCpa`, `cpa`: sorted permutation of `0, …, |w|` by `revPrefix w`.
* `Papers.«arxiv-2510.16454».cpaBwt`, `cpaLcp`, `activeRank`: online BWT column, LCS array, and
  rank of the full reversed word `revPrefix w |w|`.
* `Papers.«arxiv-2510.16454».rangeMin`: range minimum on a `List ℕ` over `[lo .. hi]`.

## Main results

* `Papers.«arxiv-2510.16454».isCpa_cpa`: `cpa w` is the unique CPA of `w`.
* `Papers.«arxiv-2510.16454».lcpLen_eq_rangeMin`: RMQ characterization of `List.lcpLen` between
  any two CPA entries.
* `Papers.«arxiv-2510.16454».alpha_eq_succ_max_lcpLen`: $\alpha(wc) - 1$ equals the maximum LCP of
  `c :: w.reverse` with earlier reversed prefixes.
* `Papers.«arxiv-2510.16454».cpa_step_correct`: exact online update equations for `cpa`,
  `activeRank`, `cpaBwt`, `cpaLcp`, and `alpha (w ++ [c])`.

## References

* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454, Section 5.1.
* D. Okanohara and K. Sadakane, *An Online Algorithm for Finding the Longest Previous Factors*,
  ESA 2008.
-/

public section

namespace Papers.arxiv_2510_16454

open Cslib.Algorithms.Lean.SuffixArray

variable {α : Type*}

/-! ### Reversed Prefixes and Lexicographic `List.lcpLen` Properties -/

/-- The `t`-th reversed prefix of `w`: `(w.take t).reverse`. -/
@[expose] def revPrefix (w : List α) (t : ℕ) : List α :=
  (w.take t).reverse

lemma revPrefix_zero (w : List α) : revPrefix w 0 = [] := rfl

lemma revPrefix_length {w : List α} {t : ℕ} (ht : t ≤ w.length) :
    (revPrefix w t).length = t := by
  simp [revPrefix, ht]

lemma revPrefix_append_of_le {w : List α} (c : α) {t : ℕ} (ht : t ≤ w.length) :
    revPrefix (w ++ [c]) t = revPrefix w t := by
  simp [revPrefix, List.take_append_of_le_length ht]

lemma revPrefix_append_succ (w : List α) (c : α) :
    revPrefix (w ++ [c]) (w.length + 1) = c :: revPrefix w w.length := by
  simp [revPrefix]

lemma revPrefix_succ {w : List α} {t : ℕ} (ht : t < w.length) :
    revPrefix w (t + 1) = w[t] :: revPrefix w t := by
  simp only [revPrefix, List.take_succ_eq_append_getElem ht, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]

lemma revPrefix_eq_reverse_drop {w : List α} {k : ℕ} :
    revPrefix w (w.length - k) = w.reverse.drop k := by
  have h1 : (w.reverse.drop k).reverse = w.take (w.length - k) := by
    rw [List.reverse_drop, List.reverse_reverse, List.length_reverse]
  rw [revPrefix, ← h1, List.reverse_reverse]

lemma revPrefix_ne_of_ne {w : List α} {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length)
    (hij : i ≠ j) : revPrefix w i ≠ revPrefix w j := by
  intro heq
  have := congrArg List.length heq
  rw [revPrefix_length hi, revPrefix_length hj] at this
  exact hij this

/-- For any three lists `u < v < x` in lexicographic order,
`lcpLen u x = min (lcpLen u v) (lcpLen v x)`. -/
lemma lcpLen_lt_lt [LinearOrder α] :
    ∀ {u v x : List α}, u < v → v < x →
      List.lcpLen u x = min (List.lcpLen u v) (List.lcpLen v x)
  | [], [], _, huv, _ => absurd huv (lt_irrefl _)
  | [], _ :: _, [], _, hvx => by cases hvx
  | [], _ :: _, _ :: _, _, _ => by simp only [List.lcpLen_nil_left, Nat.zero_min]
  | _ :: _, [], _, huv, _ => by cases huv
  | a :: u, b :: v, [], _, hvx => by cases hvx
  | a :: u, b :: v, c :: x, huv, hvx => by
    have hab : a ≤ b := by
      cases huv with
      | rel h => exact le_of_lt h
      | cons _ => exact le_rfl
    have hbc : b ≤ c := by
      cases hvx with
      | rel h => exact le_of_lt h
      | cons _ => exact le_rfl
    by_cases h1 : a = b
    · subst h1
      have huv' : u < v := by
        cases huv with
        | rel h => exact absurd h (lt_irrefl _)
        | cons h => exact h
      by_cases h2 : a = c
      · subst h2
        have hvx' : v < x := by
          cases hvx with
          | rel h => exact absurd h (lt_irrefl _)
          | cons h => exact h
        rw [List.lcpLen_cons_cons_self, List.lcpLen_cons_cons_self, List.lcpLen_cons_cons_self,
          lcpLen_lt_lt huv' hvx']
        omega
      · rw [List.lcpLen_cons_cons, List.lcpLen_cons_cons_self, List.lcpLen_cons_cons]
        simp only [h2, ↓reduceIte]
        omega
    · have hne_ac : a ≠ c := ne_of_lt (lt_of_lt_of_le (lt_of_le_of_ne hab h1) hbc)
      rw [List.lcpLen_cons_cons, List.lcpLen_cons_cons]
      simp only [h1, hne_ac, ↓reduceIte]
      omega

lemma lcpLen_le_of_lt_lt [LinearOrder α] {u v x : List α} (huv : u < v) (hvx : v < x) :
    List.lcpLen u x ≤ List.lcpLen u v ∧ List.lcpLen u x ≤ List.lcpLen v x := by
  rw [lcpLen_lt_lt huv hvx]
  exact ⟨min_le_left _ _, min_le_right _ _⟩

private lemma lcpLen_cons_ne [DecidableEq α] {a b : α} (h : a ≠ b) (u v : List α) :
    List.lcpLen (a :: u) (b :: v) = 0 := by
  simp only [List.lcpLen_cons_cons, h, ↓reduceIte]

/-! ### Compressed Prefix Array (`cpa`), BWT, LCS, and Range Minimum -/

/-- `sa` is the Compressed Prefix Array of `w`: the unique permutation of `0, …, |w|` listing the
reversed prefixes `revPrefix w t` in strictly increasing lexicographic order. -/
structure IsCpa [LinearOrder α] (w : List α) (sa : List ℕ) : Prop where
  perm : sa.Perm (List.range (w.length + 1))
  sorted : sa.Pairwise fun i j => revPrefix w i < revPrefix w j

/-- Reference CPA constructed directly from `Cslib.Algorithms.Lean.SuffixArray.suffixArray` on
`w.reverse`, prepending the empty-prefix sentinel `0`. -/
@[expose] def cpa [LinearOrder α] (w : List α) : List ℕ :=
  0 :: (suffixArray w.reverse).map (fun k => w.length - k)

lemma isCpa_cpa [LinearOrder α] (w : List α) : IsCpa w (cpa w) := by
  have hsa := isSuffixArray_suffixArray w.reverse
  have hlen_rev : w.reverse.length = w.length := List.length_reverse
  have hperm_map : ((suffixArray w.reverse).map (fun k => w.length - k)).Perm
      ((List.range w.length).map (fun k => w.length - k)) := by
    rw [← hlen_rev]; exact hsa.perm.map _
  have hrange_eq : (List.range w.length).map (fun k => w.length - k) =
      (List.range' 1 w.length).reverse := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range',
      List.getElem_range']
    simp only [List.length_map, List.length_range] at hi1
    omega
  have hperm_full : (cpa w).Perm (List.range (w.length + 1)) := by
    unfold cpa
    have h0 : List.range (w.length + 1) = 0 :: List.range' 1 w.length := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      cases i with
      | zero => simp
      | succ j => simp; omega
    rw [h0]
    exact (hperm_map.trans (hrange_eq ▸ List.reverse_perm _)).cons 0
  refine ⟨hperm_full, ?_⟩
  unfold cpa
  rw [List.pairwise_cons]
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [List.mem_map] at hj
    rcases hj with ⟨k, hk, rfl⟩
    have hklt : k < w.length := by rw [← hlen_rev]; exact hsa.mem_iff.mp hk
    rw [revPrefix_zero, revPrefix_eq_reverse_drop]
    cases h : w.reverse.drop k with
    | nil =>
      have := congrArg List.length h; simp at this; omega
    | cons _ _ => exact List.Lex.nil
  · rw [List.pairwise_map]
    refine hsa.sorted.imp_of_mem fun {i j} hi hj hij => ?_
    have hilt : i < w.length := by rw [← hlen_rev]; exact hsa.mem_iff.mp hi
    have hjlt : j < w.length := by rw [← hlen_rev]; exact hsa.mem_iff.mp hj
    rw [revPrefix_eq_reverse_drop, revPrefix_eq_reverse_drop]
    exact hij

namespace IsCpa

variable [LinearOrder α] {w : List α} {sa : List ℕ}

lemma length_eq (h : IsCpa w sa) : sa.length = w.length + 1 := by
  rw [h.perm.length_eq, List.length_range]

lemma nodup (h : IsCpa w sa) : sa.Nodup :=
  h.perm.nodup_iff.mpr List.nodup_range

lemma mem_iff (h : IsCpa w sa) {i : ℕ} : i ∈ sa ↔ i ≤ w.length := by
  rw [h.perm.mem_iff, List.mem_range]; omega

lemma getElem_le (h : IsCpa w sa) {r : ℕ} (hr : r < sa.length) : sa[r] ≤ w.length :=
  h.mem_iff.mp (List.getElem_mem hr)

lemma lt_iff_revPrefix_lt (h : IsCpa w sa) {r r' : ℕ} (hr : r < sa.length)
    (hr' : r' < sa.length) : r < r' ↔ revPrefix w sa[r] < revPrefix w sa[r'] := by
  refine ⟨fun hlt => List.pairwise_iff_getElem.mp h.sorted r r' hr hr' hlt, fun hlt => ?_⟩
  by_contra hge
  have hle : r' ≤ r := Nat.le_of_not_lt hge
  rcases hle.eq_or_lt with rfl | hgt
  · exact lt_irrefl _ hlt
  · exact lt_asymm hlt (List.pairwise_iff_getElem.mp h.sorted r' r hr' hr hgt)

lemma unique {sa' : List ℕ} (h : IsCpa w sa) (h' : IsCpa w sa') : sa = sa' :=
  List.Perm.eq_of_pairwise (le := fun i j => revPrefix w i < revPrefix w j)
    (fun _ _ _ _ hab hba => absurd (lt_trans hab hba) (lt_irrefl _))
    h.sorted h'.sorted (h.perm.trans h'.perm.symm)

end IsCpa

/-- Online BWT column of the CPA of `w`: `some w[t]` when `t = sa[r] < |w|`, and `none` for the
unique active rank where `sa[r] = |w|`. -/
@[expose] def cpaBwt [LinearOrder α] (w : List α) : List (Option α) :=
  (cpa w).map fun t => w[t]?

/-- Online LCS (LCP of reversed prefixes) array of `w`: entry `0` is `0`, and entry `r ≥ 1` is
`List.lcpLen (revPrefix w sa[r - 1]) (revPrefix w sa[r])`. -/
@[expose] def cpaLcp [LinearOrder α] (w : List α) : List ℕ :=
  let sa := cpa w
  (List.range sa.length).map fun r =>
    if h : 0 < r ∧ r < sa.length then
      List.lcpLen (revPrefix w (sa[r - 1]'(by omega))) (revPrefix w (sa[r]'h.2))
    else 0

/-- Rank of the full reversed word `w.length` inside `cpa w`. -/
@[expose] def activeRank [LinearOrder α] (w : List α) : ℕ :=
  (cpa w).idxOf w.length

lemma cpaBwt_eq_map [LinearOrder α] (w : List α) :
    cpaBwt w = (cpa w).map fun t => w[t]? := rfl

lemma cpaBwt_nil [LinearOrder α] : cpaBwt ([] : List α) = [none] := by
  have hcpa0 : cpa ([] : List α) = [0] := by
    have hp := (isCpa_cpa ([] : List α)).perm
    exact List.perm_singleton.mp (by simpa using hp)
  simp [cpaBwt, hcpa0]

lemma cpaLcp_nil [LinearOrder α] : cpaLcp ([] : List α) = [0] := by
  have hcpa0 : cpa ([] : List α) = [0] := by
    have hp := (isCpa_cpa ([] : List α)).perm
    exact List.perm_singleton.mp (by simpa using hp)
  simp [cpaLcp, hcpa0]

lemma activeRank_nil [LinearOrder α] : activeRank ([] : List α) = 0 := by
  have hcpa0 : cpa ([] : List α) = [0] := by
    have hp := (isCpa_cpa ([] : List α)).perm
    exact List.perm_singleton.mp (by simpa using hp)
  simp [activeRank, hcpa0]

/-- Inclusive range minimum over `xs[lo .. hi]` (valid when `lo ≤ hi < xs.length`). -/
@[expose] def rangeMin (xs : List ℕ) (lo hi : ℕ) : ℕ :=
  match xs.drop lo |>.take (hi + 1 - lo) with
  | [] => 0
  | v :: rest => rest.foldl min v

lemma rangeMin_eq_foldl_of_cons {xs : List ℕ} {lo hi v : ℕ} {rest : List ℕ}
    (h : (xs.drop lo).take (hi + 1 - lo) = v :: rest) :
    rangeMin xs lo hi = rest.foldl min v := by
  unfold rangeMin; rw [h]

lemma foldl_min_le_init : ∀ (xs : List ℕ) (a : ℕ), xs.foldl min a ≤ a
  | [], _ => le_rfl
  | x :: xs, a => le_trans (foldl_min_le_init xs (min a x)) (min_le_left _ _)

lemma foldl_min_le_of_mem : ∀ (xs : List ℕ) (a x : ℕ), x ∈ xs → xs.foldl min a ≤ x
  | [], _, _, h => by cases h
  | y :: xs, a, x, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_trans (foldl_min_le_init xs (min a x)) (min_le_right _ _)
    · exact foldl_min_le_of_mem xs (min a y) x h'

lemma le_foldl_min : ∀ (xs : List ℕ) (a m : ℕ),
    m ≤ a → (∀ x ∈ xs, m ≤ x) → m ≤ xs.foldl min a
  | [], _, _, hma, _ => hma
  | y :: xs, a, m, hma, hxs =>
    le_foldl_min xs (min a y) m (le_min hma (hxs y (by simp)))
      (fun x hx => hxs x (List.mem_cons_of_mem _ hx))

lemma rangeMin_eq_singleton {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    rangeMin xs i i = xs[i] := by
  unfold rangeMin
  have h1 : (xs.drop i).take (i + 1 - i) = [xs[i]] := by
    refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
    simp only [List.length_singleton, Nat.lt_one_iff] at hj2
    subst hj2
    simp
  rw [h1]; rfl

lemma rangeMin_succ_right {xs : List ℕ} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi + 1 < xs.length) :
    rangeMin xs lo (hi + 1) = min (rangeMin xs lo hi) xs[hi + 1] := by
  unfold rangeMin
  have htake : (xs.drop lo).take (hi + 1 + 1 - lo) =
      (xs.drop lo).take (hi + 1 - lo) ++ [xs[hi + 1]] := by
    have h1 : hi + 1 + 1 - lo = (hi + 1 - lo) + 1 := by omega
    rw [h1, List.take_succ_eq_append_getElem (by simp; omega)]
    simp [Nat.add_sub_cancel' (by omega : lo ≤ hi + 1)]
  rw [htake]
  cases h : (xs.drop lo).take (hi + 1 - lo) with
  | nil =>
    have := congrArg List.length h; simp at this; omega
  | cons v rest =>
    simp [List.foldl_append]

lemma cpaLcp_length [LinearOrder α] (w : List α) : (cpaLcp w).length = w.length + 1 := by
  simp [cpaLcp, (isCpa_cpa w).length_eq]

lemma cpaLcp_getElem [LinearOrder α] (w : List α) {r : ℕ} (hr0 : 0 < r)
    (hr : r < (cpa w).length) :
    (cpaLcp w)[r]'(by rw [cpaLcp_length, ← (isCpa_cpa w).length_eq]; exact hr) =
      List.lcpLen (revPrefix w ((cpa w)[r - 1]'(by omega))) (revPrefix w (cpa w)[r]) := by
  simp [cpaLcp, hr0, hr]

/-- **RMQ Characterization of `List.lcpLen` on `cpaLcp`**: for any `a < b < (cpa w).length`,
`List.lcpLen (revPrefix w sa[a]) (revPrefix w sa[b]) = rangeMin (cpaLcp w) (a + 1) b`. -/
theorem lcpLen_eq_rangeMin [LinearOrder α] (w : List α) {a b : ℕ} (hab : a < b)
    (hb : b < (cpa w).length) :
    List.lcpLen (revPrefix w ((cpa w)[a]'(by omega))) (revPrefix w (cpa w)[b]) =
      rangeMin (cpaLcp w) (a + 1) b := by
  have hcpa := isCpa_cpa w
  have hlen : (cpaLcp w).length = (cpa w).length := by rw [cpaLcp_length, hcpa.length_eq]
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hEq : a = b
    · subst hEq
      rw [rangeMin_eq_singleton (by omega), cpaLcp_getElem w (by omega) hb]
      rfl
    · have hab' : a < b := by omega
      have hb' : b < (cpa w).length := by omega
      have hlt1 : revPrefix w ((cpa w)[a]'(by omega)) < revPrefix w ((cpa w)[b]'hb') :=
        (hcpa.lt_iff_revPrefix_lt (by omega) hb').mp hab'
      have hlt2 : revPrefix w ((cpa w)[b]'hb') < revPrefix w ((cpa w)[b + 1]'hb) :=
        (hcpa.lt_iff_revPrefix_lt hb' hb).mp (by omega)
      rw [lcpLen_lt_lt hlt1 hlt2, ih hab' hb', rangeMin_succ_right (by omega) (by omega),
        cpaLcp_getElem w (by omega) hb]
      rfl

/-! ### Exact Characterization of `alpha (w ++ [c])` via Reversed Prefixes -/

/-- Exact characterization of `alpha (w ++ [c])`: `alpha (w ++ [c]) - 1` is the maximum
`List.lcpLen (c :: revPrefix w w.length) (revPrefix w t)` over all `0 ≤ t ≤ w.length`. -/
theorem alpha_eq_succ_max_lcpLen [DecidableEq α] (w : List α) (c : α) :
    ∀ k : ℕ,
      (k < alpha (w ++ [c]) ↔
        ∃ t ≤ w.length, k ≤ List.lcpLen (c :: revPrefix w w.length) (revPrefix w t)) := by
  intro k
  have hlen : (w ++ [c]).length = w.length + 1 := by simp
  have htake : (w ++ [c]).take ((w ++ [c]).length - 1) = w := by simp
  have hmem_iff : ∀ (m : ℕ), 1 ≤ m → m ≤ w.length + 1 →
      ((w ++ [c]).drop (w.length + 1 - m) ∈ substrSet w m ↔
        ∃ t ≤ w.length, m ≤ List.lcpLen (c :: revPrefix w w.length) (revPrefix w t)) := by
    intro m hm1 hml
    rw [mem_substrSet_iff]
    constructor
    · rintro ⟨i, hi, heq⟩
      refine ⟨i + m, by omega, ?_⟩
      rw [List.le_lcpLen_iff]
      refine ⟨by simp [revPrefix]; omega, by rw [revPrefix_length (by omega)]; omega, ?_⟩
      have hrev1 : ((c :: revPrefix w w.length).take m) =
          ((w ++ [c]).drop (w.length + 1 - m)).reverse := by
        have hfull : (w ++ [c]).take (w.length + 1) = w ++ [c] := List.take_of_length_le (by simp)
        rw [← revPrefix_append_succ, revPrefix, hfull]
        have hm1' : m = (w ++ [c]).length - (w.length + 1 - m) := by simp; omega
        conv_lhs => rw [hm1']
        rw [← List.reverse_drop]
      have hrev2 : (revPrefix w (i + m)).take m = (substrAt w i m).reverse := by
        have h := List.reverse_drop (l := w.take (i + m)) (i := i)
        rw [List.drop_take, List.length_take, Nat.min_eq_left hi, Nat.add_sub_cancel_left] at h
        exact h.symm
      rw [hrev1, hrev2, heq]
    · rintro ⟨t, ht, hle⟩
      rw [List.le_lcpLen_iff] at hle
      rcases hle with ⟨_, htm, hteq⟩
      rw [revPrefix_length ht] at htm
      refine ⟨t - m, by omega, ?_⟩
      have hrev1 : ((c :: revPrefix w w.length).take m) =
          ((w ++ [c]).drop (w.length + 1 - m)).reverse := by
        have hfull : (w ++ [c]).take (w.length + 1) = w ++ [c] := List.take_of_length_le (by simp)
        rw [← revPrefix_append_succ, revPrefix, hfull]
        have hm1' : m = (w ++ [c]).length - (w.length + 1 - m) := by simp; omega
        conv_lhs => rw [hm1']
        rw [← List.reverse_drop]
      have hrev2 : (revPrefix w t).take m = (substrAt w (t - m) m).reverse := by
        have h := List.reverse_drop (l := w.take t) (i := t - m)
        rw [List.drop_take, List.length_take, Nat.min_eq_left ht, Nat.sub_sub_self htm] at h
        exact h.symm
      rw [hrev1, hrev2] at hteq
      exact List.reverse_injective hteq.symm
  cases k with
  | zero =>
    constructor
    · intro _; exact ⟨0, Nat.zero_le _, Nat.zero_le _⟩
    · intro _; exact alpha_pos (by simp)
  | succ k =>
    constructor
    · intro hk
      have hle : k + 1 ≤ w.length + 1 := by
        have := alpha_le_length (w ++ [c]); omega
      have hmem := mem_substrSet_take_pred_of_lt_alpha hk
      rw [htake, hlen] at hmem
      exact (hmem_iff (k + 1) (by omega) hle).mp hmem
    · rintro ⟨t, ht, hle⟩
      have hkl : k + 1 ≤ w.length + 1 := by
        have := (List.le_lcpLen_iff.mp hle).2.1
        rw [revPrefix_length ht] at this; omega
      have hmem := (hmem_iff (k + 1) (by omega) hkl).mpr ⟨t, ht, hle⟩
      by_contra hge
      have hα_le : alpha (w ++ [c]) ≤ k + 1 := Nat.le_of_not_lt hge
      have hnot := suffix_notMem_take_pred_of_alpha_le (w := w ++ [c]) le_rfl
        (alpha_le_length _) (by simp)
      rw [htake, hlen] at hnot
      -- If suffix of length `k + 1` occurs in `w`, its suffix of length `alpha` also occurs in `w`.
      have hα1 : 1 ≤ alpha (w ++ [c]) := alpha_pos (by simp)
      have hα_len : alpha (w ++ [c]) ≤ w.length + 1 := by
        have := alpha_le_length (w ++ [c]); omega
      have hle' : alpha (w ++ [c]) ≤ List.lcpLen (c :: revPrefix w w.length) (revPrefix w t) :=
        le_trans hα_le hle
      exact hnot ((hmem_iff (alpha (w ++ [c])) hα1 hα_len).mpr ⟨t, ht, hle'⟩)

/-! ### Exact Online CPA / BWT / LCS Step Recurrence -/

lemma activeRank_lt [LinearOrder α] (w : List α) : activeRank w < (cpa w).length := by
  unfold activeRank
  exact List.idxOf_lt_length_iff.mpr ((isCpa_cpa w).mem_iff.mpr le_rfl)

lemma cpa_getElem_activeRank [LinearOrder α] (w : List α) :
    (cpa w)[activeRank w]'(activeRank_lt w) = w.length :=
  List.getElem_idxOf (activeRank_lt w)

lemma cpaBwt_length [LinearOrder α] (w : List α) : (cpaBwt w).length = w.length + 1 := by
  simp [cpaBwt, (isCpa_cpa w).length_eq]

lemma cpaBwt_getElem [LinearOrder α] (w : List α) {r : ℕ} (hr : r < (cpa w).length) :
    (cpaBwt w)[r]'(by rw [cpaBwt_length, ← (isCpa_cpa w).length_eq]; exact hr) =
      w[(cpa w)[r]]? := by
  simp [cpaBwt]

lemma cpaBwt_eq_none_iff [LinearOrder α] (w : List α) {r : ℕ} (hr : r < (cpa w).length) :
    (cpaBwt w)[r]'(by rw [cpaBwt_length, ← (isCpa_cpa w).length_eq]; exact hr) = none ↔
      r = activeRank w := by
  rw [cpaBwt_getElem w hr, List.getElem?_eq_none_iff]
  have hcpa := isCpa_cpa w
  have hle := hcpa.getElem_le hr
  constructor
  · intro hge
    have heq : (cpa w)[r] = w.length := by omega
    have hact := cpa_getElem_activeRank w
    exact (hcpa.nodup.getElem_inj_iff (i := r) (j := activeRank w) (hi := hr)
      (hj := activeRank_lt w)).mp (heq.trans hact.symm)
  · rintro rfl; rw [cpa_getElem_activeRank w]

/-- Character-prepending comparison lemma: `revPrefix w (t + 1) < c :: revPrefix w w.length`
iff either `w[t] < c`, or `w[t] = c` and `rank(t) < activeRank w`. -/
private lemma revPrefix_succ_lt_new_iff [LinearOrder α] (w : List α) (c : α) {r : ℕ}
    (hr : r < (cpa w).length) (hne : r ≠ activeRank w) :
    let t := (cpa w)[r]
    have ht : t < w.length := by
      have hle := (isCpa_cpa w).getElem_le hr
      have hne_t : t ≠ w.length := by
        intro heq
        have hact := cpa_getElem_activeRank w
        exact hne ((isCpa_cpa w).nodup.getElem_inj_iff (hi := hr)
          (hj := activeRank_lt w) |>.mp (heq.trans hact.symm))
      omega
    revPrefix w (t + 1) < c :: revPrefix w w.length ↔
      w[t] < c ∨ (w[t] = c ∧ r < activeRank w) := by
  intro t ht
  rw [revPrefix_succ ht]
  have hcpa := isCpa_cpa w
  have hact := cpa_getElem_activeRank w
  constructor
  · intro hlt
    cases hlt with
    | rel h => exact Or.inl h
    | cons h =>
      refine Or.inr ⟨rfl, (hcpa.lt_iff_revPrefix_lt hr (activeRank_lt w)).mpr ?_⟩
      simpa [t, hact] using h
  · rintro (hlt | ⟨heq, hrlt⟩)
    · exact List.Lex.rel hlt
    · rw [heq]
      refine List.Lex.cons ?_
      have h1 := (hcpa.lt_iff_revPrefix_lt hr (activeRank_lt w)).mp hrlt
      simpa [t, hact] using h1

/-- Exact count of positions in `cpa w` whose reversed prefix is strictly less than
`c :: revPrefix w w.length`: equals `1 + cLt + cnt`. -/
private lemma count_lt_new_eq [LinearOrder α] (w : List α) (c : α) :
    let sa := cpa w
    let bwt := cpaBwt w
    let rStar := activeRank w
    let cLt := bwt.countP (fun o => match o with | some d => decide (d < c) | none => false)
    let cnt := (bwt.take rStar).count (some c)
    (sa.countP (fun t => decide (revPrefix w t < c :: revPrefix w w.length))) = 1 + cLt + cnt := by
  intro sa bwt rStar cLt cnt
  have hcpa := isCpa_cpa w
  have hsalen : sa.length = w.length + 1 := hcpa.length_eq
  have hrStar_lt : rStar < sa.length := activeRank_lt w
  -- Split `sa` into `0` plus nonzero `t + 1` (bijecting via `r ≠ rStar` with `cpa w`!).
  have hperm : sa.Perm (0 :: (List.range w.length).map (· + 1)) := by
    refine hcpa.perm.trans ?_
    have h1 : List.range (w.length + 1) = 0 :: (List.range w.length).map (· + 1) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      cases i <;> simp
    rw [h1]
  have h1 : sa.countP (fun t => decide (revPrefix w t < c :: revPrefix w w.length)) =
      1 + ((List.range w.length).map (· + 1)).countP
        (fun t => decide (revPrefix w t < c :: revPrefix w w.length)) := by
    rw [hperm.countP_eq, List.countP_cons]
    have h0 : revPrefix w 0 < c :: revPrefix w w.length := by
      rw [revPrefix_zero]; exact List.Lex.nil
    simp [h0]; omega
  -- Now reindex `t ∈ List.range w.length` by `r ∈ List.range sa.length` with `r ≠ rStar`!
  have hperm_t : (List.range w.length).Perm ((List.range sa.length).erase rStar |>.map
      (fun r => sa.getD r 0)) := by
    have hmap_all : ((List.range sa.length).map (fun r => sa.getD r 0)) = sa := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp [List.getElem?_eq_getElem hi2]
    have hnodup_r : (List.range sa.length).Nodup := List.nodup_range
    have hr_mem : rStar ∈ List.range sa.length := List.mem_range.mpr hrStar_lt
    have hperm_r : (rStar :: (List.range sa.length).erase rStar).Perm (List.range sa.length) :=
      (List.perm_cons_erase hr_mem).symm
    have hperm_s :
        (w.length :: ((List.range sa.length).erase rStar).map (fun r => sa.getD r 0)).Perm
        (w.length :: List.range w.length) := by
      have hget : sa.getD rStar 0 = w.length := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrStar_lt, Option.getD_some]
        exact cpa_getElem_activeRank w
      have hl : (rStar :: (List.range sa.length).erase rStar).map (fun r => sa.getD r 0) =
          w.length :: ((List.range sa.length).erase rStar).map (fun r => sa.getD r 0) := by
        rw [List.map_cons, hget]
      rw [← hl]
      refine (hperm_r.map _).trans ?_
      rw [hmap_all]
      refine hcpa.perm.trans ?_
      rw [List.range_succ]
      exact List.perm_append_singleton w.length (List.range w.length)
    exact ((List.perm_cons w.length).mp hperm_s).symm
  -- Count over `r ∈ (List.range sa.length).erase rStar` using `revPrefix_succ_lt_new_iff`!
  have hcount_eq :
      ((List.range w.length).map (· + 1)).countP
          (fun t => decide (revPrefix w t < c :: revPrefix w w.length)) =
        ((List.range sa.length).erase rStar).countP (fun r =>
          match bwt[r]? with
          | some (some d) => decide (d < c ∨ (d = c ∧ r < rStar))
          | _ => false) := by
    rw [(hperm_t.map _).countP_eq, List.countP_map, List.countP_map]
    refine List.countP_congr fun r hr => ?_
    have hr_ne : r ≠ rStar := (List.nodup_range.mem_erase_iff.mp hr).1
    have hr_lt : r < sa.length := List.mem_range.mp (List.mem_of_mem_erase hr)
    have hget : sa.getD r 0 = sa[r] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt]
    have ht_lt : sa[r] < w.length := by
      have hle : sa[r] ≤ w.length := hcpa.getElem_le hr_lt
      have hne_t : sa[r] ≠ w.length := by
        intro heq
        exact hr_ne ((hcpa.nodup.getElem_inj_iff (i := r) (j := rStar) (hi := hr_lt)
          (hj := hrStar_lt)).mp (heq.trans (cpa_getElem_activeRank w).symm))
      omega
    have hbwt_r : bwt[r]? = some (some w[sa[r]]) := by
      rw [List.getElem?_eq_getElem (by rw [cpaBwt_length]; omega),
        cpaBwt_getElem w hr_lt, List.getElem?_eq_getElem ht_lt]
    simp only [Function.comp_apply, hget, hbwt_r, decide_eq_true_eq]
    exact revPrefix_succ_lt_new_iff w c hr_lt hr_ne
  -- Split `countP (d < c ∨ (d = c ∧ r < rStar))` into `cLt + cnt`!
  have hbwt_rStar : bwt[rStar]? = some none := by
    rw [List.getElem?_eq_getElem (by rw [cpaBwt_length]; omega)]
    exact congrArg some ((cpaBwt_eq_none_iff w hrStar_lt).mpr rfl)
  have hadd_all :
      ((List.range sa.length).erase rStar).countP (fun r =>
          match bwt[r]? with
          | some (some d) => decide (d < c ∨ (d = c ∧ r < rStar))
          | _ => false) =
      (List.range sa.length).countP (fun r =>
          match bwt[r]? with
          | some (some d) => decide (d < c ∨ (d = c ∧ r < rStar))
          | _ => false) := by
    have hperm_r : (rStar :: (List.range sa.length).erase rStar).Perm (List.range sa.length) :=
      (List.perm_cons_erase (List.mem_range.mpr hrStar_lt)).symm
    rw [← hperm_r.countP_eq, List.countP_cons, hbwt_rStar]
    simp
  have hsplit : ∀ (xs : List ℕ),
      xs.countP (fun r =>
          match bwt[r]? with
          | some (some d) => decide (d < c ∨ (d = c ∧ r < rStar))
          | _ => false) =
      xs.countP (fun r =>
          match bwt[r]? with
          | some (some d) => decide (d < c)
          | _ => false) +
      xs.countP (fun r =>
          match bwt[r]? with
          | some (some d) => decide (d = c ∧ r < rStar)
          | _ => false) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.countP_cons, ih]
      cases bwt[r]? with
      | none => simp
      | some o =>
        cases o with
        | none => simp
        | some d =>
          rcases lt_trichotomy d c with hlt | rfl | hgt
          · have hne : ¬ (d = c) := ne_of_lt hlt
            simp [hlt, hne]; omega
          · by_cases hr : r < rStar <;> simp [hr]; omega
          · have hnl : ¬ (d < c) := not_lt_of_gt hgt
            have hne : ¬ (d = c) := ne_of_gt hgt
            simp [hnl, hne]
  have hcLt_eq :
      (List.range sa.length).countP (fun r =>
          match bwt[r]? with
          | some (some d) => decide (d < c)
          | _ => false) = cLt := by
    have hzip : bwt = (List.range sa.length).map (fun r => bwt.getD r none) := by
      refine List.ext_getElem (by simp [bwt, cpaBwt_length, hsalen]) fun i hi1 hi2 => ?_
      simp [List.getElem?_eq_getElem hi1]
    have hcLt_def : cLt = bwt.countP (fun o =>
        match o with | some d => decide (d < c) | none => false) := rfl
    conv_rhs => rw [hcLt_def, hzip, List.countP_map]
    refine List.countP_congr fun r hr => ?_
    have hr_lt : r < bwt.length := by rw [cpaBwt_length, ← hsalen]; exact List.mem_range.mp hr
    simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt,
      Option.getD_some]
    cases bwt[r] <;> rfl
  have hcnt_eq :
      (List.range sa.length).countP (fun r =>
          match bwt[r]? with
          | some (some d) => decide (d = c ∧ r < rStar)
          | _ => false) = cnt := by
    have hsplit_r : List.range sa.length =
        List.range rStar ++ (List.range (sa.length - rStar)).map (· + rStar) := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
      by_cases hi : i < rStar
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    rw [hsplit_r, List.countP_append]
    have hright0 :
        ((List.range (sa.length - rStar)).map (· + rStar)).countP (fun r =>
          match bwt[r]? with
          | some (some d) => decide (d = c ∧ r < rStar)
          | _ => false) = 0 := by
      rw [List.countP_eq_zero]
      intro r hr
      simp only [List.mem_map] at hr
      rcases hr with ⟨k, _, rfl⟩
      cases bwt[k + rStar]? with
      | none => simp
      | some o => cases o <;> simp
    rw [hright0, Nat.add_zero]
    have htake_eq : bwt.take rStar = (List.range rStar).map (fun r => bwt.getD r none) := by
      refine List.ext_getElem (by simp [bwt, cpaBwt_length, ← hsalen]; omega) fun i hi1 hi2 => ?_
      have hilt : i < bwt.length := by
        simp [bwt, cpaBwt_length, ← hsalen] at hi1 ⊢; omega
      simp [List.getElem?_eq_getElem hilt]
    rw [show cnt = (bwt.take rStar).count (some c) from rfl, htake_eq, List.count_eq_countP,
      List.countP_map]
    refine List.countP_congr fun r hr => ?_
    have hr_lt : r < rStar := List.mem_range.mp hr
    have hr_bwt : r < bwt.length := by rw [cpaBwt_length, ← hsalen]; omega
    simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_bwt,
      hr_lt, and_true]
    cases bwt[r]'hr_bwt <;> simp [beq_iff_eq]
  rw [h1, hcount_eq, hadd_all, hsplit, hcLt_eq, hcnt_eq]
  omega

/-- **Master Online CPA / BWT / LCS / $\alpha$ Step Recurrence (`cpa_step_correct`)**:
Given `w : List α` and `c : α`, let `sa = cpa w`, `bwt = cpaBwt w`, `lcp = cpaLcp w`,
`rStar = activeRank w`, `bwt1 = bwt.set rStar (some c)`,
`cLt = bwt.countP (· < some c)`, `cnt = (bwt.take rStar).count (some c)`, and
`rNew = 1 + cLt + cnt`.
Suppose `pred?` is the largest index `< rStar` with `bwt[p] = some c` (if any) and `succ?` is the
smallest index `> rStar` with `bwt[q] = some c` (if any). Define:
* `lcpL := match pred? with | none => 0 | some p => 1 + rangeMin lcp (p + 1) rStar`,
* `lcpR := match succ? with | none => 0 | some q => 1 + rangeMin lcp (rStar + 1) q`.

Then:
1. `cpa (w ++ [c]) = sa.take rNew ++ [w.length + 1] ++ sa.drop rNew`,
2. `activeRank (w ++ [c]) = rNew`,
3. `cpaBwt (w ++ [c]) = bwt1.take rNew ++ [none] ++ bwt1.drop rNew`,
4. `cpaLcp (w ++ [c]) = lcp.take rNew ++ [lcpL] ++`
   `(if rNew < lcp.length then lcpR :: lcp.drop (rNew + 1) else [])`,
5. `alpha (w ++ [c]) = 1 + max lcpL lcpR`. -/
theorem cpa_step_correct [LinearOrder α] (w : List α) (c : α)
    (pred? succ? : Option ℕ)
    (hpred : match pred? with
      | none => ∀ p < activeRank w, (cpaBwt w)[p]? ≠ some (some c)
      | some p => p < activeRank w ∧ (cpaBwt w)[p]? = some (some c) ∧
          ∀ p', p < p' → p' < activeRank w → (cpaBwt w)[p']? ≠ some (some c))
    (hsucc : match succ? with
      | none => ∀ q, activeRank w < q → (cpaBwt w)[q]? ≠ some (some c)
      | some q => activeRank w < q ∧ q < (cpa w).length ∧ (cpaBwt w)[q]? = some (some c) ∧
          ∀ q', activeRank w < q' → q' < q → (cpaBwt w)[q']? ≠ some (some c)) :
    let sa := cpa w
    let bwt := cpaBwt w
    let lcp := cpaLcp w
    let rStar := activeRank w
    let bwt1 := bwt.set rStar (some c)
    let cLt := bwt.countP (fun o => match o with | some d => decide (d < c) | none => false)
    let cnt := (bwt.take rStar).count (some c)
    let rNew := 1 + cLt + cnt
    let lcpL := match pred? with | none => 0 | some p => 1 + rangeMin lcp (p + 1) rStar
    let lcpR := match succ? with | none => 0 | some q => 1 + rangeMin lcp (rStar + 1) q
    cpa (w ++ [c]) = sa.take rNew ++ [w.length + 1] ++ sa.drop rNew ∧
    activeRank (w ++ [c]) = rNew ∧
    cpaBwt (w ++ [c]) = bwt1.take rNew ++ [none] ++ bwt1.drop rNew ∧
    cpaLcp (w ++ [c]) = lcp.take rNew ++ [lcpL] ++
      (if rNew < lcp.length then lcpR :: lcp.drop (rNew + 1) else []) ∧
    alpha (w ++ [c]) = 1 + max lcpL lcpR := by
  intro sa bwt lcp rStar bwt1 cLt cnt rNew lcpL lcpR
  have hcpa : IsCpa w sa := isCpa_cpa w
  have hcpa' := isCpa_cpa (w ++ [c])
  have hsalen : sa.length = w.length + 1 := hcpa.length_eq
  have hcpa_len : (cpa w).length = sa.length := rfl
  have hrStar_lt : rStar < sa.length := activeRank_lt w
  have hact_eq_rStar : activeRank w = rStar := rfl
  have hnew_str : revPrefix (w ++ [c]) (w.length + 1) = c :: revPrefix w w.length :=
    revPrefix_append_succ w c
  have hcount : sa.countP (fun t => decide (revPrefix w t < c :: revPrefix w w.length)) = rNew :=
    count_lt_new_eq w c
  have hrNew_le : rNew ≤ sa.length := by
    rw [← hcount]; exact List.countP_le_length
  have hrNew_pos : 1 ≤ rNew := by omega
  -- Split property: all `i < rNew` have `revPrefix w sa[i] < new`, and all `i ≥ rNew` have `new <
  -- revPrefix w sa[i]`.
  have hmono : ∀ i (hi : i < sa.length),
      (i < rNew → revPrefix w sa[i] < c :: revPrefix w w.length) ∧
      (rNew ≤ i → c :: revPrefix w w.length < revPrefix w sa[i]) := by
    -- Let `k` be the first index in `sa` where `revPrefix w sa[k] ≥ c :: revPrefix w w.length` (or
    -- `sa.length`).
    have hne_new : ∀ t ≤ w.length, revPrefix w t ≠ c :: revPrefix w w.length := by
      intro t ht heq
      have := congrArg List.length heq
      rw [revPrefix_length ht, List.length_cons, revPrefix_length le_rfl] at this
      omega
    have hdec : ∀ i j (hi : i < sa.length) (hj : j < sa.length), i < j →
        revPrefix w sa[j] < c :: revPrefix w w.length →
        revPrefix w sa[i] < c :: revPrefix w w.length := fun i j hi hj hij hlt =>
      lt_trans ((hcpa.lt_iff_revPrefix_lt hi hj).mp hij) hlt
    -- Count how many indices `< sa.length` satisfy `P i := revPrefix w sa[i] < new`.
    -- Because `P` is downward-closed on `0 .. sa.length - 1`, `P i ↔ i < rNew`!
    have hdown : ∀ (xs : List ℕ) (m : ℕ),
        xs.Pairwise (fun a b => revPrefix w a < revPrefix w b) →
        m = xs.countP (fun t => decide (revPrefix w t < c :: revPrefix w w.length)) →
        ∀ i (hi : i < xs.length),
          (i < m → revPrefix w xs[i] < c :: revPrefix w w.length) ∧
          (m ≤ i → ¬ (revPrefix w xs[i] < c :: revPrefix w w.length)) := by
      intro xs
      induction xs with
      | nil => intro _ _ _ i hi; simp at hi
      | cons a rest ih =>
        intro m hpw hm i hi
        rw [List.pairwise_cons] at hpw
        by_cases ha : revPrefix w a < c :: revPrefix w w.length
        · have hm' : m =
          rest.countP (fun t => decide (revPrefix w t < c :: revPrefix w w.length)) + 1 := by
            rw [hm, List.countP_cons, decide_eq_true ha]; simp
          cases i with
          | zero => exact ⟨fun _ => ha, fun h => by omega⟩
          | succ i =>
            obtain ⟨h1, h2⟩ := ih (m - 1) hpw.2 (by omega) i (by simp at hi; omega)
            exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
        · have hrest0 : rest.countP (fun t => decide (revPrefix w t < c :: revPrefix w w.length)) =
          0 := by
            rw [List.countP_eq_zero]
            intro b hb
            simp only [decide_eq_true_eq]
            intro hlt
            exact ha (lt_trans (hpw.1 b hb) hlt)
          have hm0 : m = 0 := by
            rw [hm, List.countP_cons, decide_eq_false ha, hrest0]; rfl
          cases i with
          | zero => exact ⟨fun h => by omega, fun _ => ha⟩
          | succ i =>
            exact ⟨fun h => by omega, fun _ hlt => ha (lt_trans (hpw.1 _ (List.getElem_mem _)) hlt)⟩
    intro i hi
    obtain ⟨h1, h2⟩ := hdown sa rNew hcpa.sorted hcount.symm i hi
    refine ⟨h1, fun hge => ?_⟩
    have hnot := h2 hge
    have hne := hne_new sa[i] (hcpa.getElem_le hi)
    exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm
  -- 1. Prove `cpa (w ++ [c]) = sa.take rNew ++ [w.length + 1] ++ sa.drop rNew`!
  set saNew := sa.take rNew ++ [w.length + 1] ++ sa.drop rNew
  have hsaNew_cpa : IsCpa (w ++ [c]) saNew := by
    refine ⟨?_, ?_⟩
    · have h1 : saNew.Perm ((w.length + 1) :: sa) := by
        have hp : (sa.take rNew ++ [w.length + 1] ++ sa.drop rNew).Perm
            ([w.length + 1] ++ (sa.take rNew ++ sa.drop rNew)) := by
          rw [List.append_assoc]
          exact (List.perm_append_comm_assoc _ _ _).symm.trans (by simp)
        simpa [saNew, List.take_append_drop] using hp
      refine h1.trans ?_
      have hr : List.range ((w ++ [c]).length + 1) =
        List.range (w.length + 1) ++ [w.length + 1] := by
        simp [List.range_succ]
      rw [hr]
      exact (hcpa.perm.cons (w.length + 1)).trans (List.perm_append_singleton _ _).symm
    · have hpw_sa : sa.Pairwise (fun i j => revPrefix (w ++ [c]) i < revPrefix (w ++ [c]) j) :=
        hcpa.sorted.imp_of_mem fun {i j} hi hj hij => by
          rw [revPrefix_append_of_le c (hcpa.mem_iff.mp hi),
            revPrefix_append_of_le c (hcpa.mem_iff.mp hj)]
          exact hij
      have hpw_take : (sa.take rNew).Pairwise
          (fun i j => revPrefix (w ++ [c]) i < revPrefix (w ++ [c]) j) := hpw_sa.take
      have hpw_drop : (sa.drop rNew).Pairwise
          (fun i j => revPrefix (w ++ [c]) i < revPrefix (w ++ [c]) j) := hpw_sa.drop
      have htake_lt : ∀ x ∈ sa.take rNew,
          revPrefix (w ++ [c]) x < revPrefix (w ++ [c]) (w.length + 1) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        simp only [List.length_take] at hi
        have hilt : i < sa.length := by omega
        have hxle : sa[i] ≤ w.length := hcpa.getElem_le hilt
        rw [List.getElem_take, revPrefix_append_of_le c hxle, hnew_str]
        exact (hmono i hilt).1 (by omega)
      have hdrop_gt : ∀ y ∈ sa.drop rNew,
          revPrefix (w ++ [c]) (w.length + 1) < revPrefix (w ++ [c]) y := by
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        simp only [List.length_drop] at hj
        have hjlt : rNew + j < sa.length := by omega
        have hyle : sa[rNew + j] ≤ w.length := hcpa.getElem_le hjlt
        rw [List.getElem_drop, revPrefix_append_of_le c hyle, hnew_str]
        exact (hmono (rNew + j) hjlt).2 (by omega)
      rw [show saNew = sa.take rNew ++ ([w.length + 1] ++ sa.drop rNew) by simp [saNew]]
      refine List.pairwise_append.mpr ⟨hpw_take,
        List.pairwise_cons.mpr ⟨hdrop_gt, hpw_drop⟩, ?_⟩
      intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact htake_lt x hx
      · exact lt_trans (htake_lt x hx) (hdrop_gt y hy')
  have hsa_eq : cpa (w ++ [c]) = saNew := hcpa'.unique hsaNew_cpa
  -- 2. Prove `activeRank (w ++ [c]) = rNew`!
  have hact_eq : activeRank (w ++ [c]) = rNew := by
    unfold activeRank
    rw [hsa_eq]
    have hnotmem : w.length + 1 ∉ sa.take rNew := by
      intro hmem
      have h1 := hcpa.mem_iff.mp (List.mem_of_mem_take hmem)
      omega
    have hlen_t : (sa.take rNew).length = rNew := by simp; omega
    simp only [saNew, List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append]
    rw [List.idxOf_append_of_notMem hnotmem, List.idxOf_cons_self, hlen_t, Nat.add_zero]
  -- 3. Prove `cpaBwt (w ++ [c]) = bwt1.take rNew ++ [none] ++ bwt1.drop rNew`!
  have hbwt_eq : cpaBwt (w ++ [c]) = bwt1.take rNew ++ [none] ++ bwt1.drop rNew := by
    have hbwt1_eq : bwt1 = sa.map (fun t => (w ++ [c])[t]?) := by
      refine List.ext_getElem (by simp [bwt1, bwt, cpaBwt_length, hsalen]) fun i hi1 hi2 => ?_
      simp only [List.length_map] at hi2
      have hi1' : i < (bwt.set rStar (some c)).length := hi1
      change (bwt.set rStar (some c))[i]'hi1' = (sa.map (fun t => (w ++ [c])[t]?))[i]
      rw [List.getElem_set]
      by_cases hir : rStar = i
      · subst hir
        simp only [↓reduceIte, List.getElem_map]
        have hact : sa[rStar]'hi2 = w.length := cpa_getElem_activeRank w
        rw [hact, List.getElem?_append_right le_rfl]
        simp
      · simp only [hir, ↓reduceIte, List.getElem_map, bwt, cpaBwt_getElem w hi2]
        have hlt : sa[i] < w.length := by
          have hle : sa[i] ≤ w.length := hcpa.getElem_le hi2
          have hne : sa[i] ≠ w.length := fun heq => hir ((hcpa.nodup.getElem_inj_iff
            (i := rStar) (j := i) (hi := hrStar_lt) (hj := hi2)).mp
            ((cpa_getElem_activeRank w).trans heq.symm))
          omega
        rw [List.getElem?_append_left hlt]
    unfold cpaBwt
    rw [hsa_eq, show saNew = sa.take rNew ++ [w.length + 1] ++ sa.drop rNew from rfl,
      List.map_append, List.map_append, List.map_singleton, List.map_take, List.map_drop,
      ← hbwt1_eq]
    have hnone : (w ++ [c])[w.length + 1]? = none := List.getElem?_eq_none (by simp)
    rw [hnone]
  -- Helper: compute `List.lcpLen (revPrefix w sa[rNew - 1]) (c :: revPrefix w w.length) = lcpL`!
  have hlcpL_eq :
      List.lcpLen (revPrefix w (sa[rNew - 1]'(by omega))) (c :: revPrefix w w.length) = lcpL := by
    have hlt_prev : revPrefix w (sa[rNew - 1]'(by omega)) < c :: revPrefix w w.length :=
      (hmono (rNew - 1) (by omega)).1 (by omega)
    dsimp only [lcpL]
    cases pred? with
    | none =>
      cases hstr : revPrefix w (sa[rNew - 1]'(by omega)) with
      | nil => exact List.lcpLen_nil_left _
      | cons d tail =>
        have hd_ne : d ≠ c := by
          intro hdc; subst d
          have ht_pos : 0 < sa[rNew - 1]'(by omega) := by
            by_contra h0; have : sa[rNew - 1]'(by omega) = 0 := by omega
            rw [this, revPrefix_zero] at hstr; cases hstr
          have ht_le : sa[rNew - 1]'(by omega) ≤ w.length := hcpa.getElem_le (by omega)
          set t0 := sa[rNew - 1]'(by omega) - 1
          have ht0_lt : t0 < w.length := by omega
          have ht0_eq : sa[rNew - 1]'(by omega) = t0 + 1 := by omega
          rw [ht0_eq, revPrefix_succ ht0_lt] at hstr
          have hwt0 : w[t0] = c := (List.cons.inj hstr).1
          obtain ⟨p, hp_lt, hp_eq⟩ :=
            List.getElem_of_mem (hcpa.mem_iff.mpr (by omega : t0 ≤ w.length))
          have hp_lt_rStar : p < rStar := by
            have htail_lt : revPrefix w t0 < revPrefix w w.length := by
              rw [ht0_eq, revPrefix_succ ht0_lt, hwt0] at hlt_prev
              cases hlt_prev with
              | rel h => exact absurd h (lt_irrefl _)
              | cons h => exact h
            rw [← hp_eq, ← cpa_getElem_activeRank w] at htail_lt
            exact (hcpa.lt_iff_revPrefix_lt hp_lt hrStar_lt).mpr htail_lt
          have hbwt_p : (cpaBwt w)[p]? = some (some c) := by
            rw [List.getElem?_eq_getElem (by rw [cpaBwt_length]; omega), cpaBwt_getElem w hp_lt,
              hp_eq, List.getElem?_eq_getElem ht0_lt, hwt0]
          exact hpred p hp_lt_rStar hbwt_p
        exact lcpLen_cons_ne hd_ne _ _
    | some p =>
      rcases hpred with ⟨hp_lt, hp_bwt, hp_max⟩
      have hp_salen : p < sa.length := by omega
      have htp_lt : sa[p] < w.length := by
        have hle : sa[p] ≤ w.length := hcpa.getElem_le hp_salen
        have hne : sa[p] ≠ w.length := fun heq => by
          have := (hcpa.nodup.getElem_inj_iff (i := p) (j := rStar)
            (hi := hp_salen) (hj := hrStar_lt)).mp
            (heq.trans (cpa_getElem_activeRank w).symm)
          omega
        omega
      have hwtp : w[sa[p]] = c := by
        rw [List.getElem?_eq_getElem (by rw [cpaBwt_length]; omega), cpaBwt_getElem w hp_salen,
          List.getElem?_eq_getElem htp_lt] at hp_bwt
        exact Option.some.inj (Option.some.inj hp_bwt)
      have hsucc_mem : sa[p] + 1 ≤ w.length := by omega
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem (hcpa.mem_iff.mpr hsucc_mem)
      have hidx_lt_rNew : idx < rNew := by
        by_contra hge
        have hgt := (hmono idx hidx_lt).2 (by omega)
        have hlt_p : revPrefix w (sa[p] + 1) < c :: revPrefix w w.length :=
          (revPrefix_succ_lt_new_iff w c hp_salen (by omega)).mpr (Or.inr ⟨hwtp, hp_lt⟩)
        rw [hidx_eq] at hgt
        exact lt_asymm hlt_p hgt
      have hidx_eq_prev : idx = rNew - 1 := by
        by_contra hne
        have hlt_idx : idx < rNew - 1 := by omega
        have h1 : revPrefix w (sa[p] + 1) < revPrefix w (sa[rNew - 1]'(by omega)) := by
          rw [← hidx_eq]; exact (hcpa.lt_iff_revPrefix_lt hidx_lt (by omega)).mp hlt_idx
        have h_start : revPrefix w (sa[p] + 1) = c :: revPrefix w sa[p] := by
          rw [revPrefix_succ htp_lt, hwtp]
        cases hstr : revPrefix w (sa[rNew - 1]'(by omega)) with
        | nil =>
          rw [h_start, hstr] at h1
          cases h1
        | cons d tail =>
          rw [h_start, hstr] at h1
          rw [hstr] at hlt_prev
          have hcd : c ≤ d := by
            cases h1 with
            | rel h => exact le_of_lt h
            | cons _ => exact le_rfl
          have hdc : d ≤ c := by
            cases hlt_prev with
            | rel h => exact le_of_lt h
            | cons _ => exact le_rfl
          have heq_d : d = c := le_antisymm hdc hcd
          subst d
          have ht_pos : 0 < sa[rNew - 1]'(by omega) := by
            by_contra h0; have : sa[rNew - 1]'(by omega) = 0 := by omega
            rw [this, revPrefix_zero] at hstr; cases hstr
          have ht_le : sa[rNew - 1]'(by omega) ≤ w.length := hcpa.getElem_le (by omega)
          set t' := sa[rNew - 1]'(by omega) - 1
          have ht'_lt : t' < w.length := by omega
          have ht'_eq : sa[rNew - 1]'(by omega) = t' + 1 := by omega
          rw [ht'_eq, revPrefix_succ ht'_lt] at hstr
          have hwt' : w[t'] = c := (List.cons.inj hstr).1
          have htail_eq : tail = revPrefix w t' := (List.cons.inj hstr).2.symm
          obtain ⟨p', hp'_lt, hp'_eq⟩ :=
            List.getElem_of_mem (hcpa.mem_iff.mpr (by omega : t' ≤ w.length))
          have hp_lt_p' : p < p' := by
            have hlt_tail : revPrefix w sa[p] < revPrefix w t' := by
              rw [← htail_eq]; cases h1 with
              | rel h => exact absurd h (lt_irrefl _)
              | cons h => exact h
            rw [← hp'_eq] at hlt_tail
            exact (hcpa.lt_iff_revPrefix_lt hp_salen hp'_lt).mpr hlt_tail
          have hp'_lt_rStar : p' < rStar := by
            have hlt_tail : revPrefix w t' < revPrefix w w.length := by
              rw [← htail_eq]; cases hlt_prev with
              | rel h => exact absurd h (lt_irrefl _)
              | cons h => exact h
            rw [← hp'_eq, ← cpa_getElem_activeRank w] at hlt_tail
            exact (hcpa.lt_iff_revPrefix_lt hp'_lt hrStar_lt).mpr hlt_tail
          have hbwt_p' : (cpaBwt w)[p']? = some (some c) := by
            rw [List.getElem?_eq_getElem (by rw [cpaBwt_length]; omega), cpaBwt_getElem w hp'_lt,
              hp'_eq, List.getElem?_eq_getElem ht'_lt, hwt']
          exact hp_max p' hp_lt_p' hp'_lt_rStar hbwt_p'
      have hprev_eq : sa[rNew - 1]'(by omega) = sa[p] + 1 := by
        simp only [hidx_eq_prev] at hidx_eq; exact hidx_eq
      rw [hprev_eq, revPrefix_succ htp_lt, hwtp, List.lcpLen_cons_cons_self,
        ← cpa_getElem_activeRank w, lcpLen_eq_rangeMin w hp_lt hrStar_lt]
      dsimp only [lcp, rStar]; omega
  -- Helper: when `rNew < sa.length`, compute `List.lcpLen (c :: revPrefix w w.length) (revPrefix w
  -- sa[rNew]) = lcpR`!
  -- And when `rNew = sa.length`, prove `succ? = none` (hence `lcpR = 0`)!
  have hlcpR_spec :
      (∀ (hr : rNew < sa.length),
        List.lcpLen (c :: revPrefix w w.length) (revPrefix w sa[rNew]) = lcpR) ∧
      (rNew = sa.length → lcpR = 0) := by
    dsimp only [lcpR]
    cases succ? with
    | none =>
      refine ⟨fun hr => ?_, fun _ => rfl⟩
      have hgt_new : c :: revPrefix w w.length < revPrefix w sa[rNew] := (hmono rNew hr).2 le_rfl
      cases hstr : revPrefix w sa[rNew] with
      | nil => rw [hstr] at hgt_new; cases hgt_new
      | cons d tail =>
        have hd_ne : c ≠ d := by
          intro hcd; subst d
          have ht_pos : 0 < sa[rNew] := by
            by_contra h0; have : sa[rNew] = 0 := by omega
            rw [this, revPrefix_zero] at hstr; cases hstr
          have ht_le : sa[rNew] ≤ w.length := hcpa.getElem_le hr
          set t' := sa[rNew] - 1
          have ht'_lt : t' < w.length := by omega
          have ht'_eq : sa[rNew] = t' + 1 := by omega
          rw [ht'_eq, revPrefix_succ ht'_lt] at hstr
          have hwt' : w[t'] = c := (List.cons.inj hstr).1
          have htail_eq : tail = revPrefix w t' := (List.cons.inj hstr).2.symm
          obtain ⟨q', hq'_lt, hq'_eq⟩ :=
            List.getElem_of_mem (hcpa.mem_iff.mpr (by omega : t' ≤ w.length))
          have hrStar_lt_q' : rStar < q' := by
            have hlt_tail : revPrefix w w.length < revPrefix w t' := by
              rw [ht'_eq, revPrefix_succ ht'_lt, hwt'] at hgt_new
              cases hgt_new with
              | rel h => exact absurd h (lt_irrefl _)
              | cons h => exact h
            rw [← hq'_eq, ← cpa_getElem_activeRank w] at hlt_tail
            exact (hcpa.lt_iff_revPrefix_lt hrStar_lt hq'_lt).mpr hlt_tail
          have hbwt_q' : (cpaBwt w)[q']? = some (some c) := by
            rw [List.getElem?_eq_getElem (by rw [cpaBwt_length]; omega), cpaBwt_getElem w hq'_lt,
              hq'_eq, List.getElem?_eq_getElem ht'_lt, hwt']
          exact hsucc q' hrStar_lt_q' hbwt_q'
        exact lcpLen_cons_ne hd_ne _ _
    | some q =>
      rcases hsucc with ⟨hq_gt, hq_lt, hq_bwt, hq_min⟩
      have hq_salen : q < sa.length := hq_lt
      have htq_lt : sa[q] < w.length := by
        have hle : sa[q] ≤ w.length := hcpa.getElem_le hq_salen
        have hne : sa[q] ≠ w.length := fun heq => by
          have := (hcpa.nodup.getElem_inj_iff (i := q) (j := rStar)
            (hi := hq_salen) (hj := hrStar_lt)).mp
            (heq.trans (cpa_getElem_activeRank w).symm)
          omega
        omega
      have hwtq : w[sa[q]] = c := by
        rw [List.getElem?_eq_getElem (by rw [cpaBwt_length]; omega), cpaBwt_getElem w hq_salen,
          List.getElem?_eq_getElem htq_lt] at hq_bwt
        exact Option.some.inj (Option.some.inj hq_bwt)
      obtain ⟨idx, hidx_lt, hidx_eq⟩ :=
        List.getElem_of_mem (hcpa.mem_iff.mpr (by omega : sa[q] + 1 ≤ w.length))
      have hidx_ge_rNew : rNew ≤ idx := by
        by_contra hlt
        have h1 := (hmono idx hidx_lt).1 (by omega)
        rw [hidx_eq] at h1
        have hnot := (revPrefix_succ_lt_new_iff w c hq_salen (by omega)).mp h1
        rcases hnot with hltc | ⟨_, hqltr⟩
        · rw [hwtq] at hltc; exact lt_irrefl _ hltc
        · omega
      have hrNew_lt : rNew < sa.length := by omega
      refine ⟨fun hr => ?_, fun heq => by omega⟩
      have hidx_eq_rNew : idx = rNew := by
        by_contra hne
        have hgt_idx : rNew < idx := by omega
        have hgt_new : c :: revPrefix w w.length < revPrefix w sa[rNew] := (hmono rNew hr).2 le_rfl
        have hlt_q : revPrefix w sa[rNew] < revPrefix w (sa[q] + 1) := by
          rw [← hidx_eq]; exact (hcpa.lt_iff_revPrefix_lt hr hidx_lt).mp hgt_idx
        have h_start : revPrefix w (sa[q] + 1) = c :: revPrefix w sa[q] := by
          rw [revPrefix_succ htq_lt, hwtq]
        cases hstr : revPrefix w sa[rNew] with
        | nil => rw [hstr] at hgt_new; cases hgt_new
        | cons d tail =>
          rw [hstr] at hgt_new
          rw [hstr, h_start] at hlt_q
          have hcd : c ≤ d := by
            cases hgt_new with | rel h => exact le_of_lt h | cons _ => exact le_rfl
          have hdc : d ≤ c := by
            cases hlt_q with | rel h => exact le_of_lt h | cons _ => exact le_rfl
          have heq_d : d = c := le_antisymm hdc hcd
          subst d
          have ht_pos : 0 < sa[rNew] := by
            by_contra h0; have : sa[rNew] = 0 := by omega
            rw [this, revPrefix_zero] at hstr; cases hstr
          have ht_le : sa[rNew] ≤ w.length := hcpa.getElem_le hr
          set t' := sa[rNew] - 1
          have ht'_lt : t' < w.length := by omega
          have ht'_eq : sa[rNew] = t' + 1 := by omega
          rw [ht'_eq, revPrefix_succ ht'_lt] at hstr
          have hwt' : w[t'] = c := (List.cons.inj hstr).1
          have htail_eq : tail = revPrefix w t' := (List.cons.inj hstr).2.symm
          obtain ⟨q', hq'_lt, hq'_eq⟩ :=
            List.getElem_of_mem (hcpa.mem_iff.mpr (by omega : t' ≤ w.length))
          have hrStar_lt_q' : rStar < q' := by
            have hlt_tail : revPrefix w w.length < revPrefix w t' := by
              rw [← htail_eq]; cases hgt_new with
              | rel h => exact absurd h (lt_irrefl _)
              | cons h => exact h
            rw [← hq'_eq, ← cpa_getElem_activeRank w] at hlt_tail
            exact (hcpa.lt_iff_revPrefix_lt hrStar_lt hq'_lt).mpr hlt_tail
          have hq'_lt_q : q' < q := by
            have hlt_tail : revPrefix w t' < revPrefix w sa[q] := by
              rw [← htail_eq]; cases hlt_q with
              | rel h => exact absurd h (lt_irrefl _)
              | cons h => exact h
            rw [← hq'_eq] at hlt_tail
            exact (hcpa.lt_iff_revPrefix_lt hq'_lt hq_salen).mpr hlt_tail
          have hbwt_q' : (cpaBwt w)[q']? = some (some c) := by
            rw [List.getElem?_eq_getElem (by rw [cpaBwt_length]; omega), cpaBwt_getElem w hq'_lt,
              hq'_eq, List.getElem?_eq_getElem ht'_lt, hwt']
          exact hq_min q' hrStar_lt_q' hq'_lt_q hbwt_q'
      have hnext_eq : sa[rNew] = sa[q] + 1 := by
        simp only [hidx_eq_rNew] at hidx_eq; exact hidx_eq
      rw [hnext_eq, revPrefix_succ htq_lt, hwtq, List.lcpLen_cons_cons_self,
        ← cpa_getElem_activeRank w, lcpLen_eq_rangeMin w hq_gt hq_salen]
      dsimp only [lcp, rStar]; omega
  -- 4. Prove `cpaLcp (w ++ [c]) = ...`!
  have hlcp_len : lcp.length = sa.length := by rw [cpaLcp_length, hsalen]
  have hlcp_eq : cpaLcp (w ++ [c]) = lcp.take rNew ++ [lcpL] ++
      (if rNew < lcp.length then lcpR :: lcp.drop (rNew + 1) else []) := by
    have hlen_rhs : (lcp.take rNew ++ [lcpL] ++
        (if rNew < lcp.length then lcpR :: lcp.drop (rNew + 1) else [])).length =
          sa.length + 1 := by
      by_cases hr : rNew < lcp.length
      · simp only [hr, ↓reduceIte]
        simp only [List.length_append, List.length_take, List.length_cons,
          List.length_nil, List.length_drop, hlcp_len]; omega
      · simp only [hr, ↓reduceIte]
        simp only [List.length_append, List.length_take, List.length_cons,
          List.length_nil, hlcp_len]; omega
    refine List.ext_getElem (by rw [cpaLcp_length, hlen_rhs, hsalen]; simp) fun r hr1 hr2 => ?_
    have hr_sa' : r < (cpa (w ++ [c])).length := by
      rw [hcpa'.length_eq]; rw [cpaLcp_length] at hr1; exact hr1
    cases r with
    | zero =>
      simp only [cpaLcp, List.getElem_map, List.getElem_range, lt_self_iff_false, false_and,
        ↓reduceDIte]
      rw [List.getElem_append_left (by simp [hlcp_len]),
        List.getElem_append_left (by simp [hlcp_len]; omega), List.getElem_take]
      simp [lcp, cpaLcp]
    | succ k =>
      rw [cpaLcp_getElem (w ++ [c]) (by omega) hr_sa']
      have hget_saNew : ∀ j (hj : j < saNew.length),
          saNew[j] = if h1 : j < rNew then sa[j]'(by omega)
            else if j = rNew then w.length + 1
            else sa[j - 1]'(by simp [saNew] at hj; omega) := by
        intro j hj
        by_cases h1 : j < rNew
        · simp only [h1, ↓reduceDIte, saNew]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_take]
        · by_cases h2 : j = rNew
          · subst h2
            simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte, saNew]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp)]
            simp
          · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, saNew]
            rw [List.getElem_append_right (by simp; omega)]
            have hlen_l : (sa.take rNew ++ [w.length + 1]).length = rNew + 1 := by simp; omega
            rw [List.getElem_drop]
            congr 1; omega
      have hsa_len_new : saNew.length = sa.length + 1 := by simp [saNew]; omega
      have hk_lt_sa : k < sa.length := by rw [hsa_eq, hsa_len_new] at hr_sa'; omega
      rcases lt_trichotomy (k + 1) rNew with hlt | heq | hgt
      · -- `k + 1 < rNew`: unchanged prefix!
        have h1 : (cpa (w ++ [c]))[k]'(by omega) = sa[k]'(by omega) := by
          simp only [hsa_eq]; rw [hget_saNew k (by omega)]; simp [show k < rNew by omega]
        have h2 : (cpa (w ++ [c]))[k + 1]'hr_sa' = sa[k + 1]'(by omega) := by
          simp only [hsa_eq]; rw [hget_saNew (k + 1) (by omega)]; simp [hlt]
        simp only [Nat.add_sub_cancel, h1, h2]
        rw [revPrefix_append_of_le c (hcpa.getElem_le (by omega)),
          revPrefix_append_of_le c (hcpa.getElem_le (by omega))]
        rw [List.getElem_append_left (by simp [hlcp_len]; omega),
          List.getElem_append_left (by simp [hlcp_len]; omega),
          List.getElem_take]
        exact (cpaLcp_getElem w (Nat.succ_pos k)
          (hcpa_len.symm ▸ Nat.lt_of_lt_of_le hlt hrNew_le)).symm
      · -- `k + 1 = rNew`: equals `lcpL`!
        have hk_eq : k = rNew - 1 := by omega
        have h1 : (cpa (w ++ [c]))[k]'(by omega) = sa[rNew - 1]'(by omega) := by
          simp only [hsa_eq]; rw [hget_saNew k (by omega)]
          simp only [show k < rNew by omega, ↓reduceDIte]
          congr 1
        have h2 : (cpa (w ++ [c]))[k + 1]'hr_sa' = w.length + 1 := by
          simp only [hsa_eq]; rw [hget_saNew (k + 1) (by omega)]; simp [heq]
        simp only [Nat.add_sub_cancel, h1, h2]
        rw [revPrefix_append_of_le c (hcpa.getElem_le (by omega)), hnew_str, hlcpL_eq]
        rw [List.getElem_append_left (by simp [hlcp_len]; omega),
          List.getElem_append_right (by simp [hlcp_len]; omega)]
        simp
      · -- `k + 1 > rNew`: `rNew < lcp.length`!
        have hrNew_lt_lcp : rNew < lcp.length := by omega
        by_cases heq2 : k = rNew
        · -- `k + 1 = rNew + 1`: equals `lcpR`!
          have h1 : (cpa (w ++ [c]))[k]'(by omega) = w.length + 1 := by
            simp only [hsa_eq]; rw [hget_saNew k (by omega)]; simp [heq2]
          have h2 : (cpa (w ++ [c]))[k + 1]'hr_sa' = sa[rNew]'(by omega) := by
            simp only [hsa_eq]; rw [hget_saNew (k + 1) (by omega)]
            simp only [show ¬ (k + 1 < rNew) by omega, ↓reduceDIte, show k + 1 ≠ rNew by omega,
              ↓reduceIte, Nat.add_sub_cancel]
            congr 1
          simp only [Nat.add_sub_cancel, h1, h2]
          rw [hnew_str, revPrefix_append_of_le c (hcpa.getElem_le (by omega)),
            hlcpR_spec.1 (by omega)]
          rw [List.getElem_append_right (by simp [hlcp_len]; omega)]
          simp only [hrNew_lt_lcp, ↓reduceIte]
          have hidx0 : k + 1 - (lcp.take rNew ++ [lcpL]).length = 0 := by simp [hlcp_len]; omega
          simp only [hidx0, List.getElem_cons_zero]
        · -- `k + 1 > rNew + 1`: unchanged suffix `lcp[k]`!
          have h1 : (cpa (w ++ [c]))[k]'(by omega) = sa[k - 1]'(by omega) := by
            simp only [hsa_eq]; rw [hget_saNew k (by omega)]
            simp [show ¬ (k < rNew) by omega, heq2]
          have h2 : (cpa (w ++ [c]))[k + 1]'hr_sa' = sa[k]'(by omega) := by
            simp only [hsa_eq]; rw [hget_saNew (k + 1) (by omega)]
            simp [show ¬ (k + 1 < rNew) by omega, show k + 1 ≠ rNew by omega]
          simp only [Nat.add_sub_cancel, h1, h2]
          rw [revPrefix_append_of_le c (hcpa.getElem_le (by omega)),
            revPrefix_append_of_le c (hcpa.getElem_le (by omega))]
          rw [List.getElem_append_right (by simp [hlcp_len]; omega)]
          simp only [hrNew_lt_lcp, ↓reduceIte]
          have hpos : k + 1 - (lcp.take rNew ++ [lcpL]).length = (k - rNew - 1) + 1 := by
            simp [hlcp_len]; omega
          simp only [hpos, List.getElem_cons_succ, List.getElem_drop]
          have hidx_k : rNew + 1 + (k - rNew - 1) = k := by omega
          simp only [hidx_k]
          exact (cpaLcp_getElem w (by omega) (hcpa_len.symm ▸ hk_lt_sa)).symm
  -- 5. Prove `alpha (w ++ [c]) = 1 + max lcpL lcpR`!
  have halpha_eq : alpha (w ++ [c]) = 1 + max lcpL lcpR := by
    have hiff : ∀ k, k < alpha (w ++ [c]) ↔ k < 1 + max lcpL lcpR := by
      intro k
      rw [alpha_eq_succ_max_lcpLen]
      constructor
      · rintro ⟨t, ht, hle⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem (hcpa.mem_iff.mpr ht)
        rw [← hidx_eq] at hle
        by_cases hlt : idx < rNew
        · have hbound : List.lcpLen (c :: revPrefix w w.length) (revPrefix w sa[idx]) ≤ lcpL := by
            rw [List.lcpLen_comm, ← hlcpL_eq]
            by_cases hEq : idx = rNew - 1
            · subst hEq; exact le_rfl
            · have h1 := (hcpa.lt_iff_revPrefix_lt hidx_lt (by omega)).mp (by omega : idx < rNew -
              1)
              have h2 := (hmono (rNew - 1) (by omega)).1 (by omega)
              exact (lcpLen_le_of_lt_lt h1 h2).2
          have hle_max : lcpL ≤ max lcpL lcpR := le_max_left _ _
          omega
        · have hrNew_lt : rNew < sa.length := by omega
          have hbound : List.lcpLen (c :: revPrefix w w.length) (revPrefix w sa[idx]) ≤ lcpR := by
            rw [← hlcpR_spec.1 hrNew_lt]
            by_cases hEq : idx = rNew
            · subst hEq; exact le_rfl
            · have h1 := (hmono rNew hrNew_lt).2 le_rfl
              have h2 := (hcpa.lt_iff_revPrefix_lt hrNew_lt hidx_lt).mp (by omega : rNew < idx)
              exact (lcpLen_le_of_lt_lt h1 h2).1
          have hle_max : lcpR ≤ max lcpL lcpR := le_max_right _ _
          omega
      · intro hk
        by_cases hside : lcpR ≤ lcpL
        · have hmax : max lcpL lcpR = lcpL := max_eq_left hside
          refine ⟨sa[rNew - 1]'(by omega), hcpa.getElem_le (by omega), ?_⟩
          rw [List.lcpLen_comm, hlcpL_eq]; omega
        · have hmax : max lcpL lcpR = lcpR := max_eq_right (le_of_not_ge hside)
          have hrNew_lt : rNew < sa.length := by
            by_contra hge
            have h0 := hlcpR_spec.2 (by omega)
            omega
          refine ⟨sa[rNew]'hrNew_lt, hcpa.getElem_le hrNew_lt, ?_⟩
          rw [hlcpR_spec.1 hrNew_lt]; omega
    have hle1 : alpha (w ++ [c]) ≤ 1 + max lcpL lcpR := by
      by_contra hgt
      have := (hiff (1 + max lcpL lcpR)).mp (by omega)
      omega
    have hle2 : 1 + max lcpL lcpR ≤ alpha (w ++ [c]) := by
      by_contra hgt
      have := (hiff (alpha (w ++ [c]))).mpr (by omega)
      omega
    omega
  exact ⟨hsa_eq, hact_eq, hbwt_eq, hlcp_eq, halpha_eq⟩

end Papers.arxiv_2510_16454

end
