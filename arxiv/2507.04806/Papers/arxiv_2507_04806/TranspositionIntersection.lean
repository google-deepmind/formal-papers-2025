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

public import Papers.arxiv_2507_04806.FrameworkAndRuns

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Intersection of Two Single-Transposition Balls

This module formalizes Subsection III.A (Claims III.1–III.5 and Theorem III.1, characterizing the
intersection of two distinct $1$-transposition balls $\mathcal{T}_{\le 1}(\mathbf{x}) \cap
\mathcal{T}_{\le 1}(\mathbf{y})$ and the resulting Hamming-distance bounds) of Zuo Ye and
Gennian Ge, "On the Maximum Size of Codes Under the Damerau-Levenshtein Metric"
(`arXiv:2507.04806v1`), under standard Lean axioms.

## Main declarations

- **Claims III.1–III.2 (`\label{clm_inclusion}`, `\label{clm_matching}`)**:
  `mem_transSphere1_symm`, `exists_canTranspose0_eq_iff`, `ne_of_transpose0_eq_transpose0`,
  `ne_of_transpose1_eq_transpose1`, `getElem_of_transpose0_eq_transpose0_of_lt`,
  `getElem_of_transpose1_eq_transpose1_of_lt`,
  `getElem_of_transpose0_eq_transpose0_of_add_one_lt`,
  `getElem_of_transpose0_eq_transpose0_of_succ_eq`.
- **Structural decompositions**: `exists_append_triple_of_transpose0_eq_succ` (Eq. (6)),
  `exists_append_double_pair_of_transpose0_eq_of_add_one_lt` (Eq. (5)).
- **Claims III.3–III.5 (`\label{clm_in}`, `\label{clm_notin}`, `\label{clm_intersection2}`)**:
  `transBall_one_inter_eq_pair_of_mem`,
  `transBall_one_inter_eq_transSphere1_inter_of_notMem`, `transSphere1_inter_of_two_matches`.
- **Theorem III.1 (`\label{thm_intersection}`, Eqs. (4)–(6))**:
  `card_transBall_one_inter_le_two`, `card_transBall_one_inter_eq_two_iff`,
  `card_transBall_one_inter_eq_one_iff`,
  `wordHammingDist_mem_of_transBall_one_inter_nonempty`,
  `wordHammingDist_mem_of_transBall_one_inter_nonempty_fin_two`.
-/

@[expose] public section

open scoped Finset List

namespace Papers.arxiv_2507_04806

/-! ### Section 1: Symmetry and matching indices of single transpositions (Claims III.1–III.2) -/

private lemma length_eq_of_transpose0_eq {α : Type*} {x y : List α} {i j : ℕ}
    (hEq : transpose0 x i = transpose0 y j) : x.length = y.length := by
  simpa [length_transpose0] using congrArg List.length hEq

/-- Claim III.1 (`\label{clm_inclusion}`): if $\mathbf{x} \in \mathcal{T}_1(\mathbf{y})$, then
$\mathbf{y} \in \mathcal{T}_1(\mathbf{x})$. -/
theorem mem_transSphere1_symm {α : Type*} [DecidableEq α] {x y : List α}
    (h : x ∈ transSphere1 y) : y ∈ transSphere1 x :=
  mem_transSphere1_comm.mp h

/-- Index-witness formulation of Claim III.1 (`\label{clm_inclusion}`): $\mathbf{y}$ arises from
$\mathbf{x}$ by an active adjacent transposition if and only if $\mathbf{x}$ arises from
$\mathbf{y}$ by an active adjacent transposition. -/
theorem exists_canTranspose0_eq_iff {α : Type*} {x y : List α} :
    (∃ i, CanTranspose0 x i ∧ y = transpose0 x i) ↔
      (∃ j, CanTranspose0 y j ∧ x = transpose0 y j) := by
  constructor <;> rintro ⟨k, hk, rfl⟩ <;>
    exact ⟨k, canTranspose0_transpose0 hk, (transpose0_transpose0 _ k).symm⟩

/-- Claim III.2 (`\label{clm_matching}`, first part): if $\mathbf{x} \ne \mathbf{y}$ and
$T(\mathbf{x}, i) = T(\mathbf{y}, j)$ for 0-indexed positions $i, j$, then $i \ne j$. -/
theorem ne_of_transpose0_eq_transpose0 {α : Type*} {x y : List α} (hne : x ≠ y)
    {i j : ℕ} (hEq : transpose0 x i = transpose0 y j) : i ≠ j := by
  rintro rfl
  exact hne ((transpose0_transpose0 x i).symm.trans ((congrArg (transpose0 · i) hEq).trans
    (transpose0_transpose0 y i)))

/-- Claim III.2 (`\label{clm_matching}`, first part, 1-indexed): if $\mathbf{x} \ne \mathbf{y}$
and $T(\mathbf{x}, i) = T(\mathbf{y}, j)$, then $i \ne j$. -/
theorem ne_of_transpose1_eq_transpose1 {α : Type*} {x y : List α} (hne : x ≠ y)
    {i j : ℕ} (hEq : transpose1 x i = transpose1 y j) : i ≠ j := by
  have := ne_of_transpose0_eq_transpose0 hne hEq; omega

/-- Claim III.2 (`\label{clm_matching}`, second part): if $T(\mathbf{x}, i) = T(\mathbf{y}, j)$
at active 0-indexed positions with $i < j$, then $x_{i+1} = y_i$, $x_{j+1} = y_j$, and
$x_k = y_k$ for all $k \notin \{i, i+1, j, j+1\}$. -/
theorem getElem_of_transpose0_eq_transpose0_of_lt {α : Type*} {x y : List α}
    {i j : ℕ} (hi : CanTranspose0 x i) (hj : CanTranspose0 y j)
    (hEq : transpose0 x i = transpose0 y j) (hij : i < j) :
    x[i + 1]'(hi.1) = y[i]'(by have := hj.1; omega) ∧
      x[j + 1]'(by have := length_eq_of_transpose0_eq hEq; have := hj.1; omega) =
        y[j]'(by have := hj.1; omega) ∧
      ∀ k (hk : k < x.length), k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
        x[k]'hk = y[k]'(by have := length_eq_of_transpose0_eq hEq; omega) := by
  have hlen := length_eq_of_transpose0_eq hEq
  rcases hi with ⟨hi_lt, _⟩; rcases hj with ⟨hj_lt, _⟩
  refine ⟨?_, ?_, ?_⟩
  · have hget : (transpose0 x i)[i]'(by simp; omega) =
        (transpose0 y j)[i]'(by simp; omega) := by simp [hEq]
    rwa [getElem_transpose0_left x hi_lt,
      getElem_transpose0_of_ne y j (by omega) (by omega) (by omega)] at hget
  · have hget :
        (transpose0 x i)[j + 1]'(by simp; omega) = (transpose0 y j)[j + 1]'(by simp; omega) := by
      simp [hEq]
    rwa [getElem_transpose0_of_ne x i (by omega) (by omega) (by omega),
      getElem_transpose0_right y hj_lt] at hget
  · intro k hk hki hki1 hkj hkj1
    have hget : (transpose0 x i)[k]'(by simp [hk]) =
        (transpose0 y j)[k]'(by simp; omega) := by simp [hEq]
    rwa [getElem_transpose0_of_ne x i hk hki hki1,
      getElem_transpose0_of_ne y j (by omega) hkj hkj1] at hget

/-- Claim III.2 (`\label{clm_matching}`, 1-indexed): if $T(\mathbf{x}, i) = T(\mathbf{y}, j)$ at
active 1-indexed positions $1 \le i < j$, then $x_{i+1} = y_i$, $x_{j+1} = y_j$, and
$x_k = y_k$ for all $1 \le k \le |\mathbf{x}|$ with $k \notin \{i, i+1, j, j+1\}$. -/
theorem getElem_of_transpose1_eq_transpose1_of_lt {α : Type*} {x y : List α}
    {i j : ℕ} (hi : CanTranspose1 x i) (hj : CanTranspose1 y j)
    (hEq : transpose1 x i = transpose1 y j) (hij : i < j) :
    x[i]'(by rcases hi with ⟨_, hlt, _⟩; omega) =
        y[i - 1]'(by rcases hi with ⟨hi1, _, _⟩; rcases hj with ⟨_, hj_lt, _⟩; omega) ∧
      x[j]'(by have := length_eq_of_transpose0_eq hEq; rcases hj with ⟨_, hj_lt, _⟩; omega) =
        y[j - 1]'(by rcases hj with ⟨_, hj_lt, _⟩; omega) ∧
      ∀ k (hk1 : 1 ≤ k) (hk : k ≤ x.length), k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
        x[k - 1]'(by omega) = y[k - 1]'(by have := length_eq_of_transpose0_eq hEq; omega) := by
  rcases hi with ⟨hi1, hi0⟩; rcases hj with ⟨hj1, hj0⟩
  have hmain := getElem_of_transpose0_eq_transpose0_of_lt hi0 hj0 hEq (by omega)
  refine ⟨?_, ?_, ?_⟩
  · convert hmain.1 using 2; omega
  · convert hmain.2.1 using 2; omega
  · intro k hk1 hk hki hki1 hkj hkj1
    exact hmain.2.2 (k - 1) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Refinement of Claim III.2 when the two active transposition sites are non-overlapping
($i + 1 < j$): the swapped pairs satisfy $x_i = y_{i+1}$, $x_{i+1} = y_i$, $x_j = y_{j+1}$, and
$x_{j+1} = y_j$. -/
theorem getElem_of_transpose0_eq_transpose0_of_add_one_lt {α : Type*} {x y : List α}
    {i j : ℕ} (hi : CanTranspose0 x i) (hj : CanTranspose0 y j)
    (hEq : transpose0 x i = transpose0 y j) (hij : i + 1 < j) :
    x[i]'(by have := hi.1; omega) = y[i + 1]'(by have := hj.1; omega) ∧
      x[i + 1]'(hi.1) = y[i]'(by have := hj.1; omega) ∧
      x[j]'(by have := length_eq_of_transpose0_eq hEq; have := hj.1; omega) = y[j + 1]'(hj.1) ∧
      x[j + 1]'(by have := length_eq_of_transpose0_eq hEq; have := hj.1; omega) =
        y[j]'(by have := hj.1; omega) := by
  have hlen := length_eq_of_transpose0_eq hEq
  have hbase := getElem_of_transpose0_eq_transpose0_of_lt hi hj hEq (by omega)
  rcases hi with ⟨hi_lt, _⟩; rcases hj with ⟨hj_lt, _⟩
  refine ⟨?_, hbase.1, ?_, hbase.2.1⟩
  · have hget :
        (transpose0 x i)[i + 1]'(by simp; omega) = (transpose0 y j)[i + 1]'(by simp; omega) := by
      simp [hEq]
    rwa [getElem_transpose0_right x hi_lt,
      getElem_transpose0_of_ne y j (by omega) (by omega) (by omega)] at hget
  · have hget : (transpose0 x i)[j]'(by simp; omega) =
        (transpose0 y j)[j]'(by simp; omega) := by simp [hEq]
    rwa [getElem_transpose0_of_ne x i (by omega) (by omega) (by omega),
      getElem_transpose0_left y hj_lt] at hget

/-- Refinement of Claim III.2 when the two active transposition sites are adjacent ($j = i + 1$):
$x_i = y_{i+2}$, $x_{i+1} = y_i$, $x_{i+2} = y_{i+1}$, and $x_k = y_k$ for all
$k \notin \{i, i+1, i+2\}$. -/
theorem getElem_of_transpose0_eq_transpose0_of_succ_eq {α : Type*} {x y : List α}
    {i : ℕ} (hi : CanTranspose0 x i) (hj : CanTranspose0 y (i + 1))
    (hEq : transpose0 x i = transpose0 y (i + 1)) :
    x[i]'(by have := hi.1; omega) = y[i + 2]'(hj.1) ∧
      x[i + 1]'(hi.1) = y[i]'(by have := hj.1; omega) ∧
      x[i + 2]'(by have := length_eq_of_transpose0_eq hEq; have := hj.1; omega) =
        y[i + 1]'(by have := hj.1; omega) ∧
      ∀ k (hk : k < x.length), k ≠ i → k ≠ i + 1 → k ≠ i + 2 →
        x[k]'hk = y[k]'(by have := length_eq_of_transpose0_eq hEq; omega) := by
  have hbase := getElem_of_transpose0_eq_transpose0_of_lt hi hj hEq (Nat.lt_succ_self i)
  rcases hi with ⟨hi_lt, _⟩; rcases hj with ⟨hj_lt, _⟩
  refine ⟨?_, hbase.1, hbase.2.1, fun k hk hki hki1 hki2 ↦ hbase.2.2 k hk hki hki1 hki1 hki2⟩
  have hget : (transpose0 x i)[i + 1]'(by simp; omega) =
      (transpose0 y (i + 1))[i + 1]'(by simp; omega) := by simp [hEq]
  rwa [getElem_transpose0_right x hi_lt, getElem_transpose0_left y hj_lt] at hget

/-! ### Section 2: Structural decompositions from matching transpositions -/

/-- When $T(\mathbf{x}, i) = T(\mathbf{y}, i + 1)$ at active positions, $\mathbf{x}$ and
$\mathbf{y}$ decompose as $\mathbf{x} = \mathbf{u} a a' a'' \mathbf{v}$ and
$\mathbf{y} = \mathbf{u} a' a'' a \mathbf{v}$ with $a \ne a'$ and $a \ne a''$ (Equation (6)). -/
theorem exists_append_triple_of_transpose0_eq_succ {α : Type*} {x y : List α}
    {i : ℕ} (hi : CanTranspose0 x i) (hj : CanTranspose0 y (i + 1))
    (hEq : transpose0 x i = transpose0 y (i + 1)) :
    ∃ u v : List α, ∃ a a' a'' : α,
      a ≠ a' ∧ a ≠ a'' ∧ x = u ++ a :: a' :: a'' :: v ∧ y = u ++ a' :: a'' :: a :: v := by
  have hlen := length_eq_of_transpose0_eq hEq
  have hrel := getElem_of_transpose0_eq_transpose0_of_succ_eq hi hj hEq
  have hi2 : i + 2 < x.length := by rcases hj with ⟨hj_lt, _⟩; omega
  have htake : y.take i = x.take i := by
    apply List.ext_getElem (by simp [hlen]); intro k hk1 hk2; simp at hk1 hk2
    simpa using (hrel.2.2.2 k (by omega) (by omega) (by omega) (by omega)).symm
  have hdrop : y.drop (i + 3) = x.drop (i + 3) := by
    apply List.ext_getElem (by simp [hlen]); intro k hk1 hk2; simp at hk1 hk2
    simpa using (hrel.2.2.2 (i + 3 + k) (by omega) (by omega) (by omega) (by omega)).symm
  have hx_split : x = x.take i ++ x[i] :: x[i + 1] :: x[i + 2] :: x.drop (i + 3) := by
    have hsp := (transpose0_eq_split x hi.1).1; rw [List.drop_eq_getElem_cons hi2] at hsp; exact hsp
  have hy_split : y = y.take i ++ y[i] :: y[i + 1] :: y[i + 2] :: y.drop (i + 3) := by
    have hsp := (transpose0_eq_split y (by omega : i + 1 < y.length)).1
    rw [List.drop_eq_getElem_cons hj.1] at hsp; exact hsp
  refine ⟨x.take i, x.drop (i + 3), x[i], x[i + 1], x[i + 2], hi.2, ?_, hx_split, ?_⟩
  · rw [hrel.1, hrel.2.2.1]; exact hj.2.symm
  · refine hy_split.trans ?_; rw [htake, hdrop]; simp [hrel.1, hrel.2.1, hrel.2.2.1]

/-- When $T(\mathbf{x}, i) = T(\mathbf{y}, j)$ at active positions with $i + 1 < j$, $\mathbf{x}$
and $\mathbf{y}$ decompose as $\mathbf{x} = \mathbf{u} a a' \mathbf{v} b b' \mathbf{w}$ and
$\mathbf{y} = \mathbf{u} a' a \mathbf{v} b' b \mathbf{w}$ with $a \ne a'$ and $b \ne b'$
(Equation (5)). -/
theorem exists_append_double_pair_of_transpose0_eq_of_add_one_lt {α : Type*} {x y : List α}
    {i j : ℕ} (hi : CanTranspose0 x i) (hj : CanTranspose0 y j)
    (hEq : transpose0 x i = transpose0 y j) (hij : i + 1 < j) :
    ∃ u v w : List α, ∃ a a' b b' : α,
      a ≠ a' ∧ b ≠ b' ∧
        x = u ++ a :: a' :: v ++ b :: b' :: w ∧ y = u ++ a' :: a :: v ++ b' :: b :: w := by
  have hlen := length_eq_of_transpose0_eq hEq
  have hrel := getElem_of_transpose0_eq_transpose0_of_add_one_lt hi hj hEq hij
  have hbase := getElem_of_transpose0_eq_transpose0_of_lt hi hj hEq (by omega)
  have hj1 : j + 1 < x.length := by rcases hj with ⟨hj_lt, _⟩; omega
  have htake : y.take i = x.take i := by
    apply List.ext_getElem (by simp [hlen]); intro k hk1 hk2; simp at hk1 hk2
    simpa using (hbase.2.2 k (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have hmid : (y.drop (i + 2)).take (j - (i + 2)) = (x.drop (i + 2)).take (j - (i + 2)) := by
    apply List.ext_getElem (by simp [hlen]); intro k hk1 hk2; simp at hk1 hk2
    simpa using (hbase.2.2 (i + 2 + k) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have hdrop : y.drop (j + 2) = x.drop (j + 2) := by
    apply List.ext_getElem (by simp [hlen]); intro k hk1 hk2; simp at hk1 hk2
    simpa using (hbase.2.2 (j + 2 + k) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have hdrop_x : x.drop (i + 2) =
      (x.drop (i + 2)).take (j - (i + 2)) ++ x[j] :: x[j + 1] :: x.drop (j + 2) := by
    conv_lhs => rw [← List.take_append_drop (j - (i + 2)) (x.drop (i + 2))]
    congr 1; rw [List.drop_drop, show i + 2 + (j - (i + 2)) = j by omega,
      List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hj1]
  have hdrop_y : y.drop (i + 2) =
      (y.drop (i + 2)).take (j - (i + 2)) ++ y[j] :: y[j + 1] :: y.drop (j + 2) := by
    conv_lhs => rw [← List.take_append_drop (j - (i + 2)) (y.drop (i + 2))]
    congr 1; rw [List.drop_drop, show i + 2 + (j - (i + 2)) = j by omega,
      List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hj.1]
  have hx_split : x = x.take i ++ x[i] :: x[i + 1] ::
      ((x.drop (i + 2)).take (j - (i + 2)) ++ x[j] :: x[j + 1] :: x.drop (j + 2)) := by
    have hsp := (transpose0_eq_split x hi.1).1; rw [hdrop_x] at hsp; exact hsp
  have hy_split : y = y.take i ++ y[i] :: y[i + 1] ::
      ((y.drop (i + 2)).take (j - (i + 2)) ++ y[j] :: y[j + 1] :: y.drop (j + 2)) := by
    have hsp := (transpose0_eq_split y (by omega : i + 1 < y.length)).1
    rw [hdrop_y] at hsp; exact hsp
  refine ⟨x.take i, (x.drop (i + 2)).take (j - (i + 2)), x.drop (j + 2),
    x[i], x[i + 1], x[j], x[j + 1], hi.2, ?_, ?_, ?_⟩
  · rw [hrel.2.2.1, hrel.2.2.2]; exact hj.2.symm
  · simpa using hx_split
  · refine hy_split.trans ?_
    rw [htake, hmid, hdrop]; simp [hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2]

private lemma ne_of_append_cons_ne {α : Type*} (u v₁ v₂ : List α) {a b : α} (hab : a ≠ b) :
    u ++ a :: v₁ ≠ u ++ b :: v₂ := fun hEq ↦
  hab (List.cons.inj (List.append_cancel_left hEq)).1

private lemma wordHammingDist_append_pair_swap {α : Type*} [DecidableEq α]
    (u v : List α) {a a' : α} (ha : a ≠ a') :
    wordHammingDist (u ++ a :: a' :: v) (u ++ a' :: a :: v) = 2 := by
  rw [wordHammingDist_append_add rfl, wordHammingDist_self, zero_add,
    wordHammingDist_cons_cons, wordHammingDist_cons_cons, wordHammingDist_self]
  simp [ha, ha.symm]

private lemma wordHammingDist_append_double_pair_swap {α : Type*} [DecidableEq α]
    (u v w : List α) {a a' b b' : α} (ha : a ≠ a') (hb : b ≠ b') :
    wordHammingDist (u ++ a :: a' :: v ++ b :: b' :: w)
      (u ++ a' :: a :: v ++ b' :: b :: w) = 4 := by
  have h1 : u ++ a :: a' :: v ++ b :: b' :: w = (u ++ a :: a' :: v) ++ (b :: b' :: w) := by simp
  have h2 : u ++ a' :: a :: v ++ b' :: b :: w = (u ++ a' :: a :: v) ++ (b' :: b :: w) := by simp
  rw [h1, h2, wordHammingDist_append_add (by simp), wordHammingDist_append_pair_swap u v ha,
    wordHammingDist_cons_cons, wordHammingDist_cons_cons, wordHammingDist_self]
  simp [hb, hb.symm]

private lemma wordHammingDist_append_triple_rot {α : Type*} [DecidableEq α]
    (u v : List α) {a a' a'' : α} (ha1 : a ≠ a') (ha2 : a ≠ a'') :
    wordHammingDist (u ++ a :: a' :: a'' :: v) (u ++ a' :: a'' :: a :: v) =
      if a' = a'' then 2 else 3 := by
  have ha2' : a'' ≠ a := ha2.symm
  rw [wordHammingDist_append_add rfl, wordHammingDist_self, zero_add,
    wordHammingDist_cons_cons, wordHammingDist_cons_cons, wordHammingDist_cons_cons,
    wordHammingDist_self]
  split_ifs with h1 h2 h3 <;> simp_all

/-! ### Section 3: Intersections of two single-transposition balls (Claims III.3–III.5) -/

private lemma mem_transSphere1_inter_iff {α : Type*} [DecidableEq α] {x y z : List α} :
    z ∈ transSphere1 x ∩ transSphere1 y ↔
      ∃ i j, CanTranspose0 x i ∧ CanTranspose0 y j ∧
        z = transpose0 x i ∧ transpose0 x i = transpose0 y j := by
  simp only [Finset.mem_inter, mem_transSphere1_iff]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, hEq⟩⟩; exact ⟨i, j, hi, hj, rfl, hEq⟩
  · rintro ⟨i, j, hi, hj, rfl, hEq⟩; exact ⟨⟨i, hi, rfl⟩, ⟨j, hj, hEq⟩⟩

private lemma disjoint_transSphere1_of_mem_transSphere1 {α : Type*} [DecidableEq α]
    {x y : List α} (hne : x ≠ y) (hx : x ∈ transSphere1 y) :
    Disjoint (transSphere1 x) (transSphere1 y) := by
  rw [Finset.disjoint_left]; intro z hz hzy
  have haux : ∀ {u v : List α} {i j : ℕ}, u ≠ v → u ∈ transSphere1 v →
      CanTranspose0 u i → CanTranspose0 v j → transpose0 u i = transpose0 v j → i < j → False := by
    intro u v i j huv hu hv_i hv_j hEq hij
    rcases mem_transSphere1_iff.mp hu with ⟨k, ⟨hk_lt, hk_ne⟩, rfl⟩
    have huv_len : (transpose0 v k).length = v.length := length_transpose0 v k
    have hmatch := getElem_of_transpose0_eq_transpose0_of_lt hv_i hv_j hEq hij
    rcases hv_i with ⟨hv_i_lt, hv_i_ne⟩; rcases hv_j with ⟨hv_j_lt, hv_j_ne⟩
    have hk_in : k ∈ ({i, i + 1, j, j + 1} : Finset ℕ) := by
      by_contra hk_not; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
      rcases hk_not with ⟨h1, h2, h3, h4⟩
      have hsame := hmatch.2.2 k (by simp [huv_len]; omega) h1 h2 h3 h4
      rw [getElem_transpose0_left v hk_lt] at hsame; exact hk_ne hsame.symm
    have hk1_in : k + 1 ∈ ({i, i + 1, j, j + 1} : Finset ℕ) := by
      by_contra hk1_not; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk1_not
      rcases hk1_not with ⟨h1, h2, h3, h4⟩
      have hsame := hmatch.2.2 (k + 1) (by simp [huv_len]; omega) h1 h2 h3 h4
      rw [getElem_transpose0_right v hk_lt] at hsame; exact hk_ne hsame
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in hk1_in; rw [huv_len] at hv_i_lt
    have hk_cases : k = i ∨ k = i + 1 ∨ k = j := by omega
    rcases hk_cases with hki | hki1 | hkj
    · subst k
      have hsame := getElem_transpose0_of_ne v i (j := j + 1) (by omega) (by omega) (by omega)
      rw [hmatch.2.1] at hsame; exact hv_j_ne hsame
    · subst k
      have hsame := getElem_transpose0_of_ne v (i + 1) (j := i) (by omega) (by omega) (by omega)
      rw [← hmatch.1] at hsame; exact hv_i_ne hsame
    · subst k
      have hsame := getElem_transpose0_of_ne v j (j := i) (by omega) (by omega) (by omega)
      rw [← hmatch.1] at hsame; exact hv_i_ne hsame
  rcases mem_transSphere1_inter_iff.mp (Finset.mem_inter.mpr ⟨hz, hzy⟩) with
    ⟨i, j, hi, hj, rfl, hEq⟩
  rcases lt_or_gt_of_ne (ne_of_transpose0_eq_transpose0 hne hEq) with hlt | hgt
  · exact haux hne hx hi hj hEq hlt
  · exact haux hne.symm (mem_transSphere1_symm hx) hj hi hEq.symm hgt

/-- Claim III.3 (`\label{clm_in}`): if $\mathbf{x} \ne \mathbf{y}$ and
$\mathbf{x} \in \mathcal{T}_1(\mathbf{y})$, then
$\mathcal{T}_{\le 1}(\mathbf{x}) \cap \mathcal{T}_{\le 1}(\mathbf{y}) = \{\mathbf{x}, \mathbf{y}\}$
and $|\mathcal{T}_{\le 1}(\mathbf{x}) \cap \mathcal{T}_{\le 1}(\mathbf{y})| = 2$. -/
theorem transBall_one_inter_eq_pair_of_mem {α : Type*} [DecidableEq α]
    {x y : List α} (hne : x ≠ y) (hx : x ∈ transSphere1 y) :
    transBall 1 x ∩ transBall 1 y = {x, y} ∧ #(transBall 1 x ∩ transBall 1 y) = 2 := by
  have hy : y ∈ transSphere1 x := mem_transSphere1_symm hx
  have hdisj := disjoint_transSphere1_of_mem_transSphere1 hne hx
  have hinter : transBall 1 x ∩ transBall 1 y = {x, y} := by
    ext z; simp only [transBall_one_eq, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl | hzx), (rfl | hzy)⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (Finset.disjoint_left.mp hdisj hzx hzy)
    · rintro (rfl | rfl) <;> [exact ⟨Or.inl rfl, Or.inr hx⟩; exact ⟨Or.inr hy, Or.inl rfl⟩]
  exact ⟨hinter, by rw [hinter, Finset.card_pair hne]⟩

/-- Claim III.4 (`\label{clm_notin}`): if $\mathbf{x} \ne \mathbf{y}$ and
$\mathbf{x} \notin \mathcal{T}_1(\mathbf{y})$, then
$\mathcal{T}_{\le 1}(\mathbf{x}) \cap \mathcal{T}_{\le 1}(\mathbf{y}) =
\mathcal{T}_1(\mathbf{x}) \cap \mathcal{T}_1(\mathbf{y})$. -/
theorem transBall_one_inter_eq_transSphere1_inter_of_notMem {α : Type*} [DecidableEq α]
    {x y : List α} (hne : x ≠ y) (hx : x ∉ transSphere1 y) :
    transBall 1 x ∩ transBall 1 y = transSphere1 x ∩ transSphere1 y := by
  have hy : y ∉ transSphere1 x := fun hyx ↦ hx (mem_transSphere1_symm hyx)
  ext z; simp only [transBall_one_eq, Finset.mem_inter, Finset.mem_insert]
  constructor
  · rintro ⟨(rfl | hzx), (rfl | hzy)⟩
    · exact False.elim (hne rfl)
    · exact False.elim (hx hzy)
    · exact False.elim (hy hzx)
    · exact ⟨hzx, hzy⟩
  · rintro ⟨hzx, hzy⟩; exact ⟨Or.inr hzx, Or.inr hzy⟩

private lemma two_matches_of_lt {α : Type*} {x y : List α} (hne : x ≠ y)
    {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : CanTranspose0 x i₁) (hj₁ : CanTranspose0 y j₁)
    (hi₂ : CanTranspose0 x i₂) (hj₂ : CanTranspose0 y j₂)
    (hEq₁ : transpose0 x i₁ = transpose0 y j₁)
    (hEq₂ : transpose0 x i₂ = transpose0 y j₂)
    (hdistinct : transpose0 x i₁ ≠ transpose0 x i₂) (hij₁ : i₁ < j₁) :
    j₂ = i₁ ∧ i₁ + 2 ≤ j₁ ∧ j₁ = i₂ := by
  have hlen := length_eq_of_transpose0_eq hEq₁
  have hi_ne : i₁ ≠ i₂ := fun h ↦ hdistinct (by rw [h])
  have hij₂_ne : i₂ ≠ j₂ := ne_of_transpose0_eq_transpose0 hne hEq₂
  have h1 := getElem_of_transpose0_eq_transpose0_of_lt hi₁ hj₁ hEq₁ hij₁
  have hj₂_lt_i₂ : j₂ < i₂ := by
    by_contra hnot
    have h2 := getElem_of_transpose0_eq_transpose0_of_lt hi₂ hj₂ hEq₂ (by omega)
    rcases hi₁ with ⟨hi₁_lt, hi₁_ne⟩; rcases hi₂ with ⟨hi₂_lt, hi₂_ne⟩
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · have hsame := h2.2.2 i₁ (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [← h1.1] at hsame; exact hi₁_ne hsame
    · have hsame := h1.2.2 i₂ (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [← h2.1] at hsame; exact hi₂_ne hsame
  have h2 := getElem_of_transpose0_eq_transpose0_of_lt hj₂ hi₂ hEq₂.symm hj₂_lt_i₂
  rcases hi₁ with ⟨hi₁_lt, hi₁_ne⟩; rcases hj₁ with ⟨hj₁_lt, hj₁_ne⟩
  rcases hi₂ with ⟨hi₂_lt, hi₂_ne⟩; rcases hj₂ with ⟨hj₂_lt, hj₂_ne⟩
  have hj₂_eq_i₁ : j₂ = i₁ := by
    have : i₁ ≤ j₂ := by
      by_contra hlt
      have hsame := h1.2.2 j₂ (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [← h2.1] at hsame; exact hj₂_ne hsame.symm
    have : j₂ ≤ i₁ := by
      by_contra hlt
      have hsame := h2.2.2 i₁ (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [← h1.1] at hsame; exact hi₁_ne hsame.symm
    omega
  have hj₁_eq_i₂ : j₁ = i₂ := by
    have : i₂ ≤ j₁ := by
      by_contra hlt
      have hsame := h1.2.2 (i₂ + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [h2.2.1] at hsame; exact hi₂_ne hsame.symm
    have : j₁ ≤ i₂ := by
      by_contra hlt
      have hsame := h2.2.2 (j₁ + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [h1.2.1] at hsame; exact hj₁_ne hsame.symm
    omega
  have hgap : i₁ + 2 ≤ j₁ := by
    by_contra hnot
    have hj₁_succ : j₁ = i₁ + 1 := by omega
    have hi₂_succ : i₂ = i₁ + 1 := by omega
    have hget : (transpose0 x i₂)[i₁ + 1]'(by simp; omega) =
        (transpose0 y j₂)[i₁ + 1]'(by simp; omega) := by simp [hEq₂]
    have hL : (transpose0 x i₂)[i₁ + 1]'(by simp; omega) = x[i₁ + 2]'(by omega) := by
      simp only [hi₂_succ]; exact getElem_transpose0_left x (by omega)
    have hR : (transpose0 y j₂)[i₁ + 1]'(by simp; omega) = y[i₁]'(by omega) := by
      simp only [hj₂_eq_i₁]; exact getElem_transpose0_right y (by omega)
    rw [hL, hR, ← h1.1] at hget
    exact (by simpa [hi₂_succ] using hi₂_ne : x[i₁ + 1]'(by omega) ≠ x[i₁ + 2]'(by omega))
      hget.symm
  exact ⟨hj₂_eq_i₁, hgap, hj₁_eq_i₂⟩

/-- Claim III.5 (`\label{clm_intersection2}`): if $\mathbf{x} \ne \mathbf{y}$ and
$T(\mathbf{x}, i_1) = T(\mathbf{y}, j_1) \ne T(\mathbf{x}, i_2) = T(\mathbf{y}, j_2)$ at active
positions, then $j_2 = i_1 < j_1 = i_2$ or $j_1 = i_2 < j_2 = i_1$,
$\mathcal{T}_1(\mathbf{x}) \cap \mathcal{T}_1(\mathbf{y}) =
\{T(\mathbf{x}, i_1), T(\mathbf{x}, i_2)\}$, and $|i_1 - j_1| = |i_2 - j_2| \ge 2$. -/
theorem transSphere1_inter_of_two_matches {α : Type*} [DecidableEq α]
    {x y : List α} (hne : x ≠ y)
    {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : CanTranspose0 x i₁) (hj₁ : CanTranspose0 y j₁)
    (hi₂ : CanTranspose0 x i₂) (hj₂ : CanTranspose0 y j₂)
    (hEq₁ : transpose0 x i₁ = transpose0 y j₁)
    (hEq₂ : transpose0 x i₂ = transpose0 y j₂)
    (hdistinct : transpose0 x i₁ ≠ transpose0 x i₂) :
    ((j₂ = i₁ ∧ i₁ < j₁ ∧ j₁ = i₂) ∨ (j₁ = i₂ ∧ i₂ < j₂ ∧ j₂ = i₁)) ∧
      transSphere1 x ∩ transSphere1 y = {transpose0 x i₁, transpose0 x i₂} ∧
      2 ≤ Int.natAbs ((i₁ : ℤ) - j₁) ∧
      Int.natAbs ((i₁ : ℤ) - j₁) = Int.natAbs ((i₂ : ℤ) - j₂) := by
  have hij₁_ne : i₁ ≠ j₁ := ne_of_transpose0_eq_transpose0 hne hEq₁
  have hpair : (j₂ = i₁ ∧ i₁ + 2 ≤ j₁ ∧ j₁ = i₂) ∨ (j₁ = i₂ ∧ i₂ + 2 ≤ j₂ ∧ j₂ = i₁) := by
    rcases lt_or_gt_of_ne hij₁_ne with hlt | hgt
    · exact Or.inl (two_matches_of_lt hne hi₁ hj₁ hi₂ hj₂ hEq₁ hEq₂ hdistinct hlt)
    · rcases two_matches_of_lt hne.symm hj₁ hi₁ hj₂ hi₂ hEq₁.symm hEq₂.symm
        (by rw [← hEq₁, ← hEq₂]; exact hdistinct) hgt with ⟨h1, h2, h3⟩
      exact Or.inr ⟨h1.symm, by omega, h3.symm⟩
  have hord : (j₂ = i₁ ∧ i₁ < j₁ ∧ j₁ = i₂) ∨ (j₁ = i₂ ∧ i₂ < j₂ ∧ j₂ = i₁) := by
    rcases hpair with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> [left; right] <;> exact ⟨h1, by omega, h3⟩
  have hgap : 2 ≤ Int.natAbs ((i₁ : ℤ) - j₁) ∧
      Int.natAbs ((i₁ : ℤ) - j₁) = Int.natAbs ((i₂ : ℤ) - j₂) := by
    rcases hpair with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
  have hj₁_eq_i₂ : j₁ = i₂ := by rcases hord with ⟨_, _, h⟩ | ⟨h, _, _⟩ <;> exact h
  have hinter : transSphere1 x ∩ transSphere1 y = {transpose0 x i₁, transpose0 x i₂} := by
    ext z; simp only [mem_transSphere1_inter_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i₃, j₃, hi₃, hj₃, rfl, hEq₃⟩
      by_cases hz1 : transpose0 x i₃ = transpose0 x i₁
      · exact Or.inl hz1
      · right; have hi₃_eq_j₁ : i₃ = j₁ := by
          rcases lt_or_gt_of_ne hij₁_ne with hlt | hgt
          · exact (two_matches_of_lt hne hi₁ hj₁ hi₃ hj₃ hEq₁ hEq₃ (Ne.symm hz1) hlt).2.2.symm
          · exact (two_matches_of_lt hne.symm hj₁ hi₁ hj₃ hi₃ hEq₁.symm hEq₃.symm
              (by rw [← hEq₁, ← hEq₃]; exact Ne.symm hz1) hgt).1
        rw [hi₃_eq_j₁, hj₁_eq_i₂]
    · rintro (rfl | rfl)
      · exact ⟨i₁, j₁, hi₁, hj₁, rfl, hEq₁⟩
      · exact ⟨i₂, j₂, hi₂, hj₂, rfl, hEq₂⟩
  exact ⟨hord, hinter, hgap⟩

/-! ### Section 4: Intersection sizes and Hamming distances (Theorem III.1) -/

/-- Theorem III.1 (cardinality upper bound): for any distinct words $\mathbf{x} \ne \mathbf{y}$,
$|\mathcal{T}_{\le 1}(\mathbf{x}) \cap \mathcal{T}_{\le 1}(\mathbf{y})| \le 2$. -/
theorem card_transBall_one_inter_le_two {α : Type*} [DecidableEq α]
    {x y : List α} (hne : x ≠ y) :
    #(transBall 1 x ∩ transBall 1 y) ≤ 2 := by
  by_cases hx : x ∈ transSphere1 y
  · rw [(transBall_one_inter_eq_pair_of_mem hne hx).2]
  · rw [transBall_one_inter_eq_transSphere1_inter_of_notMem hne hx]
    by_cases hlt : 1 < #(transSphere1 x ∩ transSphere1 y)
    · rcases Finset.one_lt_card.mp hlt with ⟨z₁, hz₁, z₂, hz₂, hdistinct⟩
      rcases mem_transSphere1_inter_iff.mp hz₁ with ⟨i₁, j₁, hi₁, hj₁, rfl, hEq₁⟩
      rcases mem_transSphere1_inter_iff.mp hz₂ with ⟨i₂, j₂, hi₂, hj₂, rfl, hEq₂⟩
      rcases transSphere1_inter_of_two_matches hne hi₁ hj₁ hi₂ hj₂ hEq₁ hEq₂ hdistinct with
        ⟨_, hinter, _⟩
      rw [hinter]; exact Nat.le_of_eq (Finset.card_pair hdistinct)
    · omega

private lemma canTranspose0_append_cons_cons {α : Type*} (u v : List α) {a b : α} (hab : a ≠ b) :
    CanTranspose0 (u ++ a :: b :: v) u.length := by
  refine ⟨by simp, ?_⟩
  have h1 : (u ++ a :: b :: v)[u.length + 1]'(by simp) = b := by
    rw [List.getElem_append_right (by omega)]; simp
  simpa [h1] using hab

private lemma card_transBall_one_inter_eq_two_of_double_pair {α : Type*} [DecidableEq α]
    (u v w : List α) {a a' b b' : α} (ha : a ≠ a') (hb : b ≠ b') :
    #(transBall 1 (u ++ a :: a' :: v ++ b :: b' :: w) ∩
      transBall 1 (u ++ a' :: a :: v ++ b' :: b :: w)) = 2 := by
  let x := u ++ a :: a' :: v ++ b :: b' :: w
  let y := u ++ a' :: a :: v ++ b' :: b :: w
  have hne : x ≠ y := by
    simpa [x, y] using ne_of_append_cons_ne u (a' :: v ++ b :: b' :: w) (a :: v ++ b' :: b :: w) ha
  have hx1 : x = u ++ a :: a' :: (v ++ b :: b' :: w) := by simp [x]
  have hy1 : y = u ++ a' :: a :: (v ++ b' :: b :: w) := by simp [y]
  have hx2 : x = (u ++ a :: a' :: v) ++ b :: b' :: w := by simp [x]
  have hy2 : y = (u ++ a' :: a :: v) ++ b' :: b :: w := by simp [y]
  let i := u.length; let j := (u ++ a :: a' :: v).length
  have hj_y_len : (u ++ a' :: a :: v).length = j := by simp [j]
  have hi_x : CanTranspose0 x i := hx1 ▸ canTranspose0_append_cons_cons u (v ++ b :: b' :: w) ha
  have hj_y : CanTranspose0 y j :=
    hy2 ▸ hj_y_len ▸ canTranspose0_append_cons_cons (u ++ a' :: a :: v) w hb.symm
  have hj_x : CanTranspose0 x j := hx2 ▸ canTranspose0_append_cons_cons (u ++ a :: a' :: v) w hb
  have hi_y : CanTranspose0 y i :=
    hy1 ▸ canTranspose0_append_cons_cons u (v ++ b' :: b :: w) ha.symm
  have hEq1 : transpose0 x i = transpose0 y j := by
    rw [hx1, hy2, ← hj_y_len]
    simpa [i] using (transpose0_append_cons_cons (u ++ a' :: a :: v) w b' b).symm
  have hEq2 : transpose0 x j = transpose0 y i := by
    rw [hx2, hy1]; simpa [i, j] using transpose0_append_cons_cons (u ++ a :: a' :: v) w b b'
  have hdist : transpose0 x i ≠ transpose0 x j := fun hsame ↦ by
    have hij := transpose0_injOn_canTranspose0 x hi_x hj_x hsame; simp [i, j] at hij
  rcases transSphere1_inter_of_two_matches hne hi_x hj_y hj_x hi_y hEq1 hEq2 hdist with
    ⟨_, hinter, _⟩
  have hsub : transSphere1 x ∩ transSphere1 y ⊆ transBall 1 x ∩ transBall 1 y := by
    intro z hz; simp only [transBall_one_eq, Finset.mem_inter, Finset.mem_insert] at hz ⊢
    exact ⟨Or.inr hz.1, Or.inr hz.2⟩
  have hge : 2 ≤ #(transBall 1 x ∩ transBall 1 y) := by
    rw [← show #(transSphere1 x ∩ transSphere1 y) = 2 by rw [hinter, Finset.card_pair hdist]]
    exact Finset.card_le_card hsub
  exact Nat.le_antisymm (card_transBall_one_inter_le_two hne) hge

/-- Theorem III.1(i) (`\label{thm_intersection}`, Equations (4) and (5), `\label{eq_size21}` and
`\label{eq_size22}`): for $\mathbf{x} \ne \mathbf{y}$,
$|\mathcal{T}_{\le 1}(\mathbf{x}) \cap \mathcal{T}_{\le 1}(\mathbf{y})| = 2$ if and only if
$\mathbf{x} = \mathbf{u} a a' \mathbf{v}$ and $\mathbf{y} = \mathbf{u} a' a \mathbf{v}$ ($a \ne a'$)
or $\mathbf{x} = \mathbf{u} a a' \mathbf{v} b b' \mathbf{w}$ and
$\mathbf{y} = \mathbf{u} a' a \mathbf{v} b' b \mathbf{w}$ ($a \ne a'$, $b \ne b'$). -/
theorem card_transBall_one_inter_eq_two_iff {α : Type*} [DecidableEq α]
    {x y : List α} (hne : x ≠ y) :
    #(transBall 1 x ∩ transBall 1 y) = 2 ↔
      (∃ u v : List α, ∃ a a' : α, a ≠ a' ∧
        x = u ++ a :: a' :: v ∧ y = u ++ a' :: a :: v) ∨
      (∃ u v w : List α, ∃ a a' b b' : α, a ≠ a' ∧ b ≠ b' ∧
        x = u ++ a :: a' :: v ++ b :: b' :: w ∧ y = u ++ a' :: a :: v ++ b' :: b :: w) := by
  constructor
  · intro hcard
    by_cases hx : x ∈ transSphere1 y
    · exact Or.inl (mem_transSphere1_iff_append.mp (mem_transSphere1_symm hx))
    · right; rw [transBall_one_inter_eq_transSphere1_inter_of_notMem hne hx] at hcard
      rcases Finset.card_eq_two.mp hcard with ⟨z₁, z₂, hdistinct, hinter⟩
      rcases mem_transSphere1_inter_iff.mp (by simp [hinter] : z₁ ∈ transSphere1 x ∩ transSphere1 y)
        with ⟨i₁, j₁, hi₁, hj₁, rfl, hEq₁⟩
      rcases mem_transSphere1_inter_iff.mp (by simp [hinter] : z₂ ∈ transSphere1 x ∩ transSphere1 y)
        with ⟨i₂, j₂, hi₂, hj₂, rfl, hEq₂⟩
      rcases transSphere1_inter_of_two_matches hne hi₁ hj₁ hi₂ hj₂ hEq₁ hEq₂ hdistinct with
        ⟨hord, _, hgap, _⟩
      rcases hord with ⟨_, hij₁, _⟩ | ⟨_, hij₂, _⟩
      · exact exists_append_double_pair_of_transpose0_eq_of_add_one_lt hi₁ hj₁ hEq₁ (by omega)
      · exact exists_append_double_pair_of_transpose0_eq_of_add_one_lt hi₂ hj₂ hEq₂ (by omega)
  · rintro (⟨u, v, a, a', ha, rfl, rfl⟩ | ⟨u, v, w, a, a', b, b', ha, hb, rfl, rfl⟩)
    · exact (transBall_one_inter_eq_pair_of_mem hne
        (mem_transSphere1_iff_append.mpr ⟨u, v, a', a, ha.symm, rfl, rfl⟩)).2
    · exact card_transBall_one_inter_eq_two_of_double_pair u v w ha hb

private lemma card_transBall_one_inter_eq_one_of_triple {α : Type*} [DecidableEq α]
    (u v : List α) {a a' a'' : α} (ha1 : a ≠ a') (ha2 : a ≠ a'') :
    #(transBall 1 (u ++ a :: a' :: a'' :: v) ∩
      transBall 1 (u ++ a' :: a'' :: a :: v)) = 1 := by
  let x := u ++ a :: a' :: a'' :: v; let y := u ++ a' :: a'' :: a :: v
  have hne : x ≠ y := ne_of_append_cons_ne u (a' :: a'' :: v) (a'' :: a :: v) ha1
  have hy' : y = (u ++ [a']) ++ a'' :: a :: v := by simp [y]
  have hlen' : (u ++ [a']).length = u.length + 1 := by simp
  have hi : CanTranspose0 x u.length := canTranspose0_append_cons_cons u (a'' :: v) ha1
  have hj : CanTranspose0 y (u.length + 1) :=
    hy' ▸ hlen' ▸ canTranspose0_append_cons_cons (u ++ [a']) v ha2.symm
  have hEq : transpose0 x u.length = transpose0 y (u.length + 1) := by
    rw [hy', ← hlen']; simpa [x] using (transpose0_append_cons_cons (u ++ [a']) v a'' a).symm
  have hx_notMem : x ∉ transSphere1 y := by
    intro hmem
    rcases mem_transSphere1_iff_append.mp hmem with ⟨u', v', c, c', hcc', hy_eq, hx_eq⟩
    have hu_len : u'.length = u.length := by
      by_contra hlen_ne
      rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
      · have h1 : x[u'.length]'(by simp [x]; omega) = y[u'.length]'(by simp [y]; omega) := by
          simp only [x, y]; rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
        have h2 : x[u'.length]'(by simp [x]; omega) = c' := by simp [hx_eq]
        have h3 : y[u'.length]'(by simp [y]; omega) = c := by simp [hy_eq]
        rw [h2, h3] at h1; exact hcc' h1.symm
      · have h1 : (u' ++ c' :: c :: v')[u.length]'(by simp [← hx_eq, x]) =
            (u' ++ c :: c' :: v')[u.length]'(by simp [← hy_eq, y]) := by
          rw [List.getElem_append_left hgt, List.getElem_append_left hgt]
        have h2 : (u' ++ c' :: c :: v')[u.length]'(by simp [← hx_eq, x]) = a := by simp [← hx_eq, x]
        have h3 : (u' ++ c :: c' :: v')[u.length]'(by simp [← hy_eq, y]) = a' := by
          simp [← hy_eq, y]
        rw [h2, h3] at h1; exact ha1 h1
    have hu_eq : u' = u := by
      have htake := congrArg (List.take u'.length) hx_eq
      rw [show x.take u'.length = u by rw [hu_len]; simp [x],
        show (u' ++ c' :: c :: v').take u'.length = u' by simp] at htake
      exact htake.symm
    subst hu_eq
    have hx_inj := List.append_cancel_left (by simpa [x] using hx_eq :
      u' ++ a :: a' :: a'' :: v = u' ++ c' :: c :: v')
    have hy_inj := List.append_cancel_left (by simpa [y] using hy_eq :
      u' ++ a' :: a'' :: a :: v = u' ++ c :: c' :: v')
    simp only [List.cons.injEq] at hx_inj hy_inj
    rcases hx_inj with ⟨rfl, rfl, _⟩; rcases hy_inj with ⟨_, rfl, _⟩; exact ha2 rfl
  have hinter : transBall 1 x ∩ transBall 1 y = {transpose0 x u.length} := by
    rw [transBall_one_inter_eq_transSphere1_inter_of_notMem hne hx_notMem]
    ext z; simp only [mem_transSphere1_inter_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨i₂, j₂, hi₂, hj₂, rfl, hEq₂⟩; by_contra hdistinct
      rcases transSphere1_inter_of_two_matches hne hi hj hi₂ hj₂ hEq hEq₂ (Ne.symm hdistinct) with
        ⟨_, _, hgap, _⟩
      omega
    · rintro rfl; exact ⟨u.length, u.length + 1, hi, hj, rfl, hEq⟩
  rw [hinter, Finset.card_singleton]

private lemma transpose0_swap_of_disjoint {α : Type*} {x y : List α}
    {i j : ℕ} (hi : CanTranspose0 x i) (hj : CanTranspose0 y j)
    (hEq : transpose0 x i = transpose0 y j) (hdisj : i + 2 ≤ j ∨ j + 2 ≤ i) :
    transpose0 x j = transpose0 y i := by
  have haux : ∀ {u v : List α} {p q : ℕ}, CanTranspose0 u p → CanTranspose0 v q →
      transpose0 u p = transpose0 v q → p + 2 ≤ q → transpose0 u q = transpose0 v p := by
    intro u v p q hp hq hpq hgap
    have hlen := length_eq_of_transpose0_eq hpq
    have hrel := getElem_of_transpose0_eq_transpose0_of_add_one_lt hp hq hpq (by omega)
    have hbase := getElem_of_transpose0_eq_transpose0_of_lt hp hq hpq (by omega)
    rcases hp with ⟨hp_lt, _⟩; rcases hq with ⟨hq_lt, _⟩
    apply List.ext_getElem (by simp [hlen]); intro k hk1 hk2
    have hku : k < u.length := by simpa using hk1
    by_cases hkp : k = p
    · subst k; rw [getElem_transpose0_of_ne u q (j := p) hku (by omega) (by omega),
        getElem_transpose0_left v (by omega)]; exact hrel.1
    · by_cases hkp1 : k = p + 1
      · subst k; rw [getElem_transpose0_of_ne u q (j := p + 1) hku (by omega) (by omega),
          getElem_transpose0_right v (by omega)]; exact hrel.2.1
      · by_cases hkq : k = q
        · subst k; rw [getElem_transpose0_left u (by omega),
            getElem_transpose0_of_ne v p (j := q) (by omega) (by omega) (by omega)]
          exact hrel.2.2.2
        · by_cases hkq1 : k = q + 1
          · subst k; rw [getElem_transpose0_right u (by omega),
              getElem_transpose0_of_ne v p (j := q + 1) (by omega) (by omega) (by omega)]
            exact hrel.2.2.1
          · rw [getElem_transpose0_of_ne u q hku hkq hkq1,
              getElem_transpose0_of_ne v p (by omega) hkp hkp1]
            exact hbase.2.2 k hku hkp hkp1 hkq hkq1
  rcases hdisj with hlt | hgt
  · exact haux hi hj hEq hlt
  · exact (haux hj hi hEq.symm hgt).symm

private lemma set_pair_eq_pair_iff {β : Type*} {x y w₁ w₂ : β} :
    ({x, y} : Set β) = {w₁, w₂} ↔ (x = w₁ ∧ y = w₂) ∨ (x = w₂ ∧ y = w₁) := by
  constructor
  · intro h
    have hx : x ∈ ({w₁, w₂} : Set β) := h ▸ by simp
    have hy : y ∈ ({w₁, w₂} : Set β) := h ▸ by simp
    have hw1 : w₁ ∈ ({x, y} : Set β) := h.symm ▸ by simp
    have hw2 : w₂ ∈ ({x, y} : Set β) := h.symm ▸ by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hw1 hw2
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rcases hw2 with h2 | h2 <;> exact Or.inl ⟨rfl, h2.symm⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases hw1 with h1 | h1 <;> exact Or.inl ⟨h1.symm, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [rfl; exact (Set.pair_comm y x).symm]

/-- Theorem III.1(ii) (`\label{thm_intersection}`, Equation (6), `\label{eq_size23}`): for
$\mathbf{x} \ne \mathbf{y}$,
$|\mathcal{T}_{\le 1}(\mathbf{x}) \cap \mathcal{T}_{\le 1}(\mathbf{y})| = 1$ if and only if
$\{\mathbf{x}, \mathbf{y}\} = \{\mathbf{u} a a' a'' \mathbf{v}, \mathbf{u} a' a'' a \mathbf{v}\}$
for some $\mathbf{u}, \mathbf{v}$ and $a \ne a'$, $a \ne a''$. -/
theorem card_transBall_one_inter_eq_one_iff {α : Type*} [DecidableEq α]
    {x y : List α} (hne : x ≠ y) :
    #(transBall 1 x ∩ transBall 1 y) = 1 ↔
      ∃ u v : List α, ∃ a a' a'' : α, a ≠ a' ∧ a ≠ a'' ∧
        ({x, y} : Set (List α)) = {u ++ a :: a' :: a'' :: v, u ++ a' :: a'' :: a :: v} := by
  constructor
  · intro hcard
    have hx : x ∉ transSphere1 y := fun hmem ↦ by
      have h2 := (transBall_one_inter_eq_pair_of_mem hne hmem).2; omega
    rw [transBall_one_inter_eq_transSphere1_inter_of_notMem hne hx] at hcard
    rcases Finset.card_eq_one.mp hcard with ⟨z, hinter⟩
    rcases mem_transSphere1_inter_iff.mp (by simp [hinter] : z ∈ transSphere1 x ∩ transSphere1 y)
      with ⟨i, j, hi, hj, rfl, hEq⟩
    have hadj : j = i + 1 ∨ i = j + 1 := by
      by_contra hnot
      have hne_ij := ne_of_transpose0_eq_transpose0 hne hEq
      have hdisj : i + 2 ≤ j ∨ j + 2 ≤ i := by omega
      have hj_x : CanTranspose0 x j := (by rw [← hEq, transpose0_transpose0] :
        x = transpose0 (transpose0 y j) i) ▸
        canTranspose0_transpose0_of_disjoint hdisj (canTranspose0_transpose0 hj)
      have hi_y : CanTranspose0 y i := (by rw [hEq, transpose0_transpose0] :
        y = transpose0 (transpose0 x i) j) ▸
        canTranspose0_transpose0_of_disjoint hdisj.symm (canTranspose0_transpose0 hi)
      have h1 : transpose0 x i ∈ transSphere1 x ∩ transSphere1 y :=
        mem_transSphere1_inter_iff.mpr ⟨i, j, hi, hj, rfl, hEq⟩
      have h2 : transpose0 x j ∈ transSphere1 x ∩ transSphere1 y :=
        mem_transSphere1_inter_iff.mpr
          ⟨j, i, hj_x, hi_y, rfl, transpose0_swap_of_disjoint hi hj hEq hdisj⟩
      rw [hinter, Finset.mem_singleton] at h1 h2
      exact hne_ij (transpose0_injOn_canTranspose0 x hi hj_x (h1.trans h2.symm))
    rcases hadj with rfl | rfl
    · rcases exists_append_triple_of_transpose0_eq_succ hi hj hEq with
        ⟨u, v, a, a', a'', ha1, ha2, hx_sp, hy_sp⟩
      exact ⟨u, v, a, a', a'', ha1, ha2, set_pair_eq_pair_iff.mpr (Or.inl ⟨hx_sp, hy_sp⟩)⟩
    · rcases exists_append_triple_of_transpose0_eq_succ hj hi hEq.symm with
        ⟨u, v, a, a', a'', ha1, ha2, hy_sp, hx_sp⟩
      exact ⟨u, v, a, a', a'', ha1, ha2, set_pair_eq_pair_iff.mpr (Or.inr ⟨hx_sp, hy_sp⟩)⟩
  · rintro ⟨u, v, a, a', a'', ha1, ha2, hpair⟩
    rcases set_pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact card_transBall_one_inter_eq_one_of_triple u v ha1 ha2
    · rw [Finset.inter_comm]; exact card_transBall_one_inter_eq_one_of_triple u v ha1 ha2

private lemma card_transBall_one_inter_eq_one_or_two {α : Type*} [DecidableEq α]
    {x y : List α} (hne : x ≠ y) (hnonempty : (transBall 1 x ∩ transBall 1 y).Nonempty) :
    #(transBall 1 x ∩ transBall 1 y) = 1 ∨ #(transBall 1 x ∩ transBall 1 y) = 2 := by
  have := Finset.card_pos.mpr hnonempty; have := card_transBall_one_inter_le_two hne; omega

/-- Theorem III.1 (Hamming distance corollary, general alphabet): if $\mathbf{x} \ne \mathbf{y}$
and $\mathcal{T}_{\le 1}(\mathbf{x}) \cap \mathcal{T}_{\le 1}(\mathbf{y}) \ne \emptyset$, then
$d_H(\mathbf{x}, \mathbf{y}) \in \{2, 3, 4\}$. -/
theorem wordHammingDist_mem_of_transBall_one_inter_nonempty {α : Type*} [DecidableEq α]
    {x y : List α} (hne : x ≠ y) (hnonempty : (transBall 1 x ∩ transBall 1 y).Nonempty) :
    wordHammingDist x y ∈ ({2, 3, 4} : Finset ℕ) := by
  rcases card_transBall_one_inter_eq_one_or_two hne hnonempty with h1 | h2
  · rcases (card_transBall_one_inter_eq_one_iff hne).mp h1 with ⟨u, v, a, a', a'', ha1, ha2, hpair⟩
    rcases set_pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [wordHammingDist_append_triple_rot u v ha1 ha2]; split_ifs <;> simp
    · rw [wordHammingDist_comm, wordHammingDist_append_triple_rot u v ha1 ha2]; split_ifs <;> simp
  · rcases (card_transBall_one_inter_eq_two_iff hne).mp h2 with
      ⟨u, v, a, a', ha, rfl, rfl⟩ | ⟨u, v, w, a, a', b, b', ha, hb, rfl, rfl⟩
    · rw [wordHammingDist_append_pair_swap u v ha]; simp
    · rw [wordHammingDist_append_double_pair_swap u v w ha hb]; simp

/-- Theorem III.1 (Hamming distance corollary, binary alphabet): for binary words
$\mathbf{x}, \mathbf{y} \in \{0, 1\}^n$ with $\mathbf{x} \ne \mathbf{y}$ and
$\mathcal{T}_{\le 1}(\mathbf{x}) \cap \mathcal{T}_{\le 1}(\mathbf{y}) \ne \emptyset$,
$d_H(\mathbf{x}, \mathbf{y}) \in \{2, 4\}$. -/
theorem wordHammingDist_mem_of_transBall_one_inter_nonempty_fin_two
    {x y : List (Fin 2)} (hne : x ≠ y) (hnonempty : (transBall 1 x ∩ transBall 1 y).Nonempty) :
    wordHammingDist x y ∈ ({2, 4} : Finset ℕ) := by
  rcases card_transBall_one_inter_eq_one_or_two hne hnonempty with h1 | h2
  · rcases (card_transBall_one_inter_eq_one_iff hne).mp h1 with ⟨u, v, a, a', a'', ha1, ha2, hpair⟩
    have ha_mid : a' = a'' := by fin_cases a <;> fin_cases a' <;> fin_cases a'' <;> simp_all
    rcases set_pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [wordHammingDist_append_triple_rot u v ha1 ha2]; simp [ha_mid]
    · rw [wordHammingDist_comm, wordHammingDist_append_triple_rot u v ha1 ha2]; simp [ha_mid]
  · rcases (card_transBall_one_inter_eq_two_iff hne).mp h2 with
      ⟨u, v, a, a', ha, rfl, rfl⟩ | ⟨u, v, w, a, a', b, b', ha, hb, rfl, rfl⟩
    · rw [wordHammingDist_append_pair_swap u v ha]; simp
    · rw [wordHammingDist_append_double_pair_swap u v w ha hb]; simp

end Papers.arxiv_2507_04806
