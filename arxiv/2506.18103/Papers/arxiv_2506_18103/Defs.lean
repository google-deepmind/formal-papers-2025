module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "A study of a family of
   self-referential sequences", arXiv:2506.18103 (v2), https://arxiv.org/abs/2506.18103.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

import Mathlib.Tactic.FinCases

/-!
# Self-Referential Sequences $S(x, y, z)$ — Definitions and Basic Properties

Formalizes Definition 1.1 (`def:sxyz`) and Remark 1.2 of Benoit Cloitre,
*A study of a family of self-referential sequences: Asymptotics, exact forms and combinatorial
connections* (`arXiv:2506.18103v2`), together with the exact telescoping identity (Step 1 of
Theorem 2.1), monotonicity, linear growth bounds, and the `CompleteKaryTree` data type with its
node, leaf, height, balance, promotion, and demotion API (Section 6.1).

## Indexing Convention

In the paper, the sequence $(a(k))_{k \ge 1}$ is indexed by positive integers $k \ge 1$.
In Lean, we define `cloitreSeq x y z : ℕ → ℤ` with the conventional value `cloitreSeq x y z 0 = x`
at `0`, initial value `cloitreSeq x y z 1 = x` at `1`, and for `k ≥ 2`:
`a(k) = a(k - 1) + y` if `(k : ℤ) ∈ {a(1), ..., a(k - 1)}` (a *hit*), and
`a(k) = a(k - 1) + z` otherwise (a *miss*).
-/

public section

namespace Papers.arxiv_2506_18103

/-- The prefix value set $\mathcal{A}_m = \{a(1), \dots, a(m)\}$ of a sequence `a : ℕ → ℤ`. -/
def prefixSet (a : ℕ → ℤ) (m : ℕ) : Finset ℤ :=
  (Finset.Icc 1 m).image a

/-- Membership in `prefixSet a m`. -/
@[simp]
theorem mem_prefixSet {a : ℕ → ℤ} {m : ℕ} {v : ℤ} :
    v ∈ prefixSet a m ↔ ∃ j ∈ Finset.Icc 1 m, a j = v := by
  simp [prefixSet]

/-- The generalized $(j, x, y, z)$-hiccup sequence (Remark 1.2 and Appendix A), where
$a(1) = x$ and for $k \ge 2$ the hit condition is $k - j \in \mathcal{A}_{k-1}$.
At `0` we set `hiccupSeq j x y z 0 = x` as a conventional sentinel. -/
def hiccupSeq (j : ℕ) (x y z : ℤ) : ℕ → ℤ
  | 0 => x
  | 1 => x
  | m + 2 =>
      let prev := hiccupSeq j x y z (m + 1)
      if ∃ i ∈ (Finset.Icc 1 (m + 1)).attach,
          hiccupSeq j x y z i.1 = ((m + 2 : ℤ) - (j : ℤ)) then
        prev + y
      else
        prev + z
termination_by k => k
decreasing_by
  · simp_wf
  · simp_wf
    have := Finset.mem_Icc.mp i.2
    omega
  · simp_wf
    have := Finset.mem_Icc.mp i.2
    omega
  · simp_wf
    have := Finset.mem_Icc.mp a.2
    omega

/-- Base value of `hiccupSeq` at `0` (conventional sentinel). -/
@[simp]
theorem hiccupSeq_zero (j : ℕ) (x y z : ℤ) : hiccupSeq j x y z 0 = x := by
  rw [hiccupSeq]

/-- Initial condition `a(1) = x` of `hiccupSeq` (Remark 1.2). -/
@[simp]
theorem hiccupSeq_one (j : ℕ) (x y z : ℤ) : hiccupSeq j x y z 1 = x := by
  rw [hiccupSeq]

/-- Recurrence relation for `hiccupSeq` at index `k + 2` (Remark 1.2). -/
theorem hiccupSeq_add_two (j : ℕ) (x y z : ℤ) (k : ℕ) :
    hiccupSeq j x y z (k + 2) =
      hiccupSeq j x y z (k + 1) +
        if ((k + 2 : ℤ) - (j : ℤ)) ∈ prefixSet (hiccupSeq j x y z) (k + 1) then y else z := by
  have hiff :
      (∃ i ∈ (Finset.Icc 1 (k + 1)).attach,
        hiccupSeq j x y z i.1 = ((k + 2 : ℤ) - (j : ℤ))) ↔
      ((k + 2 : ℤ) - (j : ℤ)) ∈ prefixSet (hiccupSeq j x y z) (k + 1) := by
    simp only [Finset.mem_attach, true_and, Subtype.exists, mem_prefixSet, Finset.mem_Icc]
    exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h⟩, fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h⟩⟩
  rw [hiccupSeq]
  simp only [hiff]
  split_ifs <;> rfl

/-- Cloitre's three-parameter self-referential sequence $S(x, y, z)$ (Definition 1.1),
defined by $a(1) = x$ and for $k \ge 2$, $a(k) = a(k-1) + y$ if $k \in \mathcal{A}_{k-1}$
and $a(k) = a(k-1) + z$ otherwise. -/
def cloitreSeq (x y z : ℤ) : ℕ → ℤ :=
  hiccupSeq 0 x y z

/-- `cloitreSeq x y z` coincides with `hiccupSeq 0 x y z`. -/
theorem cloitreSeq_eq_hiccupSeq_zero (x y z : ℤ) :
    cloitreSeq x y z = hiccupSeq 0 x y z := by
  simp [cloitreSeq]

/-- Base value at `0` (conventional sentinel). -/
@[simp]
theorem cloitreSeq_zero (x y z : ℤ) : cloitreSeq x y z 0 = x := by
  simp [cloitreSeq]

/-- Initial condition $a(1) = x$ of $S(x, y, z)$ (Definition 1.1(i)). -/
@[simp]
theorem cloitreSeq_one (x y z : ℤ) : cloitreSeq x y z 1 = x := by
  simp [cloitreSeq]

/-- Recurrence relation for $S(x, y, z)$ at index $k + 2$ (Definition 1.1(ii)). -/
theorem cloitreSeq_add_two (x y z : ℤ) (k : ℕ) :
    cloitreSeq x y z (k + 2) =
      cloitreSeq x y z (k + 1) +
        if ((k + 2 : ℕ) : ℤ) ∈ prefixSet (cloitreSeq x y z) (k + 1) then y else z := by
  have hiff :
      (∃ i ∈ (Finset.Icc 1 (k + 1)).attach,
        hiccupSeq 0 x y z i.1 = ((k + 2 : ℤ) - (0 : ℕ))) ↔
      ((k + 2 : ℕ) : ℤ) ∈ prefixSet (cloitreSeq x y z) (k + 1) := by
    simp only [cloitreSeq_eq_hiccupSeq_zero, Finset.mem_attach, true_and, Subtype.exists,
      mem_prefixSet, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, hval⟩; exact ⟨i, hi, by push_cast at hval ⊢; linarith⟩
    · rintro ⟨i, hi, hval⟩; exact ⟨i, hi, by push_cast at hval ⊢; linarith⟩
  rw [cloitreSeq_eq_hiccupSeq_zero, hiccupSeq]
  simp only [cloitreSeq_eq_hiccupSeq_zero, hiff]
  split_ifs <;> rfl

/-- Recurrence relation for $S(x, y, z)$ at any index $k \ge 2$. -/
theorem cloitreSeq_succ_of_two_le (x y z : ℤ) {k : ℕ} (hk : 2 ≤ k) :
    cloitreSeq x y z k =
      cloitreSeq x y z (k - 1) +
        if (k : ℤ) ∈ prefixSet (cloitreSeq x y z) (k - 1) then y else z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : ((m + 2 : ℕ) : ℤ) = (2 + m : ℕ) := by push_cast; ring
  rw [Nat.add_comm 2 m, cloitreSeq_add_two, h1, h2]

/-- General criterion showing that any sequence $a : \mathbb{N} \to \mathbb{Z}$ with $a(1) = x$
and the hit/miss step rule coincides with `cloitreSeq x y z` at all indices $n \ge 1$. -/
theorem eq_cloitreSeq_of_rec {x y z : ℤ} {a : ℕ → ℤ} (h1 : a 1 = x)
    (hrec : ∀ k : ℕ, 2 ≤ k →
      a k = a (k - 1) + if (k : ℤ) ∈ prefixSet a (k - 1) then y else z) :
    ∀ n : ℕ, 1 ≤ n → a n = cloitreSeq x y z n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [cloitreSeq_one]; exact h1
    · have hk : 2 ≤ n := by omega
      have hpref : prefixSet a (n - 1) = prefixSet (cloitreSeq x y z) (n - 1) := by
        ext v
        simp only [mem_prefixSet, Finset.mem_Icc]
        constructor
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          exact ⟨j, ⟨hj1, hj2⟩, (ih j (by omega) hj1).symm⟩
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          exact ⟨j, ⟨hj1, hj2⟩, ih j (by omega) hj1⟩
      rw [hrec n hk, cloitreSeq_succ_of_two_le x y z hk,
        ih (n - 1) (by omega) (by omega), hpref]

/-- The number of hits $H_n = \sum_{k=2}^n \mathbf{1}_{\{k \in \mathcal{A}_{k-1}\}}$ up to $n$. -/
def hitCount (x y z : ℤ) (n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).filter fun k ↦ (k : ℤ) ∈ prefixSet (cloitreSeq x y z) (k - 1)).card

/-- For $n \le 1$, there are no hits: $H_n = 0$. -/
theorem hitCount_eq_zero_of_le_one (x y z : ℤ) {n : ℕ} (hn : n ≤ 1) :
    hitCount x y z n = 0 := by
  have hempty : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
  simp [hitCount, hempty]

/-- Upper bound $H_n \le n$ for all $n \in \mathbb{N}$. -/
theorem hitCount_le_self (x y z : ℤ) (n : ℕ) : hitCount x y z n ≤ n := by
  dsimp [hitCount]
  calc ((Finset.Icc 2 n).filter _).card
      ≤ (Finset.Icc 2 n).card := Finset.card_filter_le _ _
    _ = n - 1 := by simp [Nat.card_Icc]
    _ ≤ n := by omega

/-- Step relation for $H_{m+1}$ when $m \ge 1$. -/
theorem hitCount_succ (x y z : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    hitCount x y z (m + 1) =
      hitCount x y z m +
        if ((m + 1 : ℕ) : ℤ) ∈ prefixSet (cloitreSeq x y z) m then 1 else 0 := by
  have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : m + 1 ∉ Finset.Icc 2 m := by simp
  simp only [hitCount, hIcc, Finset.filter_insert, Nat.add_sub_cancel]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hnotmem])]
  · rfl

/-- Exact telescoping identity (Step 1 of Theorem 2.1):
$a(n) = x + z(n - 1) + (y - z) H_n$ for all $n \ge 1$. -/
theorem cloitreSeq_eq_hitCount (x y z : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    cloitreSeq x y z n =
      x + z * ((n - 1 : ℕ) : ℤ) + (y - z) * (hitCount x y z n : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [hitCount_eq_zero_of_le_one]
  | succ m hm ih =>
    have h2 : 2 ≤ m + 1 := by omega
    rw [cloitreSeq_succ_of_two_le x y z h2, Nat.add_sub_cancel, ih, hitCount_succ x y z hm]
    have hsub : (m : ℤ) = ((m - 1 : ℕ) : ℤ) + 1 := by omega
    rw [hsub]
    split_ifs <;> push_cast <;> ring

/-- When $y > 0$ and $z > 0$, `cloitreSeq x y z` is strictly increasing on $\{n \mid 1 \le n\}$. -/
theorem cloitreSeq_strictMonoOn {x y z : ℤ} (hy : 0 < y) (hz : 0 < z) :
    StrictMonoOn (cloitreSeq x y z) (Set.Ici 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  induction b, hb using Nat.le_induction with
  | base => omega
  | succ m hm ih =>
    have hstep : cloitreSeq x y z m < cloitreSeq x y z (m + 1) := by
      have hk : 2 ≤ m + 1 := by omega
      rw [cloitreSeq_succ_of_two_le x y z hk, Nat.add_sub_cancel]
      split_ifs <;> linarith
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
    · exact lt_trans (ih hlt) hstep
    · exact hstep

/-- Linear lower and upper bounds on $S(x, y, z)$ when $z \le y$. -/
theorem cloitreSeq_bounds_of_le {x y z : ℤ} (hzy : z ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    x + z * ((n - 1 : ℕ) : ℤ) ≤ cloitreSeq x y z n ∧
      cloitreSeq x y z n ≤ x + y * ((n - 1 : ℕ) : ℤ) := by
  have hH : hitCount x y z n ≤ n - 1 := by
    calc hitCount x y z n
        ≤ (Finset.Icc 2 n).card := Finset.card_filter_le _ _
      _ = n + 1 - 2 := Nat.card_Icc 2 n
      _ = n - 1 := by omega
  have hH_nonneg : (0 : ℤ) ≤ hitCount x y z n := Nat.cast_nonneg _
  have hH_le : (hitCount x y z n : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := Nat.cast_le.mpr hH
  rw [cloitreSeq_eq_hitCount x y z hn]
  constructor
  · nlinarith
  · nlinarith

/-- Whenever $y \ge 2$ and $z \ge 2$, every term $a(k)$ for $k \ge \max(2, 3 - x)$ strictly
exceeds its index $k$. -/
theorem index_lt_cloitreSeq_of_two_le {x y z : ℤ} (hy : 2 ≤ y) (hz : 2 ≤ z)
    {k : ℕ} (hk : 2 ≤ k) (hkx : 3 - x ≤ (k : ℤ)) :
    (k : ℤ) < cloitreSeq x y z k := by
  have hH_nonneg : (0 : ℤ) ≤ hitCount x y z k := Nat.cast_nonneg _
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [cloitreSeq_eq_hitCount x y z (by omega), hk1]
  rcases le_total y z with hyz | hzy
  · have hH : hitCount x y z k ≤ k - 1 := by
      calc hitCount x y z k
          ≤ (Finset.Icc 2 k).card := Finset.card_filter_le _ _
        _ = k + 1 - 2 := Nat.card_Icc 2 k
        _ = k - 1 := by omega
    have hH_le : (hitCount x y z k : ℤ) ≤ (k : ℤ) - 1 := by
      have : (hitCount x y z k : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := Nat.cast_le.mpr hH
      linarith
    nlinarith
  · nlinarith

/-- When $y > 0$, $z = 1$, and $x \ge 2$, every term $a(k)$ for $k \ge 1$ strictly exceeds $k$. -/
theorem index_lt_cloitreSeq_of_z_eq_one {x y : ℤ} (hy : 0 < y) (hx : 2 ≤ x)
    {k : ℕ} (hk : 1 ≤ k) :
    (k : ℤ) < cloitreSeq x y 1 k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [cloitreSeq_one]
    exact_mod_cast hx
  | succ m hm ih =>
    have hk2 : 2 ≤ m + 1 := by omega
    rw [cloitreSeq_succ_of_two_le x y 1 hk2, Nat.add_sub_cancel]
    split_ifs <;> push_cast <;> omega

/-- Degenerate boundary behavior when $z = 1$ and $x \in \{0, 1\}$ (with any $y$):
no hits ever occur, and $a(n) = n - 1 + x$ for all $n \ge 1$. -/
theorem cloitreSeq_eq_of_z_eq_one_le_one {x y : ℤ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    cloitreSeq x y 1 n = (n : ℤ) - 1 + x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [cloitreSeq_one]; ring
    · have hk : 2 ≤ n := by omega
      rw [cloitreSeq_succ_of_two_le x y 1 hk]
      have hnotmem : (n : ℤ) ∉ prefixSet (cloitreSeq x y 1) (n - 1) := by
        rw [mem_prefixSet]
        rintro ⟨j, hj, hval⟩
        rw [Finset.mem_Icc] at hj
        rw [ih j (by omega) hj.1] at hval
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotmem), ih (n - 1) (by omega) (by omega)]
      omega

/-- A complete $k$-ary tree: either a single leaf or an internal node with $k$ complete $k$-ary
subtrees indexed by `Fin k`. -/
inductive CompleteKaryTree (k : ℕ) : Type
  | leaf : CompleteKaryTree k
  | node : (Fin k → CompleteKaryTree k) → CompleteKaryTree k

namespace CompleteKaryTree

/-- Total number of nodes (leaves plus internal nodes) in a complete $k$-ary tree. -/
@[expose] def nodes {k : ℕ} : CompleteKaryTree k → ℕ
  | leaf => 1
  | node f => 1 + ∑ i : Fin k, (f i).nodes

@[simp]
theorem nodes_leaf (k : ℕ) : (leaf : CompleteKaryTree k).nodes = 1 := rfl

@[simp]
theorem nodes_node {k : ℕ} (f : Fin k → CompleteKaryTree k) :
    (node f).nodes = 1 + ∑ i : Fin k, (f i).nodes := rfl

/-- Every complete $k$-ary tree has at least one node. -/
theorem one_le_nodes {k : ℕ} : ∀ t : CompleteKaryTree k, 1 ≤ t.nodes
  | leaf => le_rfl
  | node f => by simp

/-- Number of leaves in a complete $k$-ary tree. -/
@[expose] def leaves {k : ℕ} : CompleteKaryTree k → ℕ
  | leaf => 1
  | node f => ∑ i : Fin k, (f i).leaves

@[simp]
theorem leaves_leaf (k : ℕ) : (leaf : CompleteKaryTree k).leaves = 1 := rfl

@[simp]
theorem leaves_node {k : ℕ} (f : Fin k → CompleteKaryTree k) :
    (node f).leaves = ∑ i : Fin k, (f i).leaves := rfl

/-- Height of a complete $k$-ary tree (`0` for a leaf). -/
@[expose] def height {k : ℕ} : CompleteKaryTree k → ℕ
  | leaf => 0
  | node f => 1 + Finset.univ.sup fun i : Fin k ↦ (f i).height

@[simp]
theorem height_leaf (k : ℕ) : (leaf : CompleteKaryTree k).height = 0 := rfl

@[simp]
theorem height_node {k : ℕ} (f : Fin k → CompleteKaryTree k) :
    (node f).height = 1 + Finset.univ.sup fun i : Fin k ↦ (f i).height := rfl

/-- A complete $k$-ary tree is balanced if all subtrees at every internal node are balanced and
share the same height. -/
@[expose] def IsBalanced {k : ℕ} : CompleteKaryTree k → Prop
  | leaf => True
  | node f => (∀ i : Fin k, (f i).IsBalanced) ∧ (∀ i j : Fin k, (f i).height = (f j).height)

@[simp]
theorem isBalanced_leaf (k : ℕ) : (leaf : CompleteKaryTree k).IsBalanced := trivial

@[simp]
theorem isBalanced_node {k : ℕ} (f : Fin k → CompleteKaryTree k) :
    (node f).IsBalanced ↔
      (∀ i : Fin k, (f i).IsBalanced) ∧ (∀ i j : Fin k, (f i).height = (f j).height) :=
  Iff.rfl

/-- Promote a complete $k$-ary tree by placing `k` copies of it under a new root. -/
@[expose] def promote {k : ℕ} (t : CompleteKaryTree k) : CompleteKaryTree k :=
  node fun _ : Fin k ↦ t

/-- Promoting a complete $k$-ary tree increases its height by `1` when $k > 0$. -/
theorem height_promote {k : ℕ} (hk : 0 < k) (t : CompleteKaryTree k) :
    t.promote.height = t.height + 1 := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  simp only [promote, height_node, Finset.sup_const hne]
  omega

/-- Promoting a balanced complete $k$-ary tree yields a balanced tree. -/
theorem isBalanced_promote {k : ℕ} {t : CompleteKaryTree k} (ht : t.IsBalanced) :
    t.promote.IsBalanced :=
  ⟨fun _ ↦ ht, fun _ _ ↦ rfl⟩

@[simp]
theorem nodes_promote {k : ℕ} (t : CompleteKaryTree k) :
    t.promote.nodes = 1 + k * t.nodes := by
  simp [promote, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

@[simp]
theorem leaves_promote {k : ℕ} (t : CompleteKaryTree k) :
    t.promote.leaves = k * t.leaves := by
  simp [promote, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Demote a tree of positive height to its first child subtree. -/
@[expose] def demote {k : ℕ} (hk : 0 < k) : CompleteKaryTree k → CompleteKaryTree k
  | leaf => leaf
  | node f => f ⟨0, hk⟩

private lemma sup_height_eq_zero {k : ℕ} (hk : 0 < k) {f : Fin k → CompleteKaryTree k}
    (heq : ∀ i j : Fin k, (f i).height = (f j).height) :
    (Finset.univ.sup fun i : Fin k ↦ (f i).height) = (f ⟨0, hk⟩).height := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ ↦ by rw [heq i ⟨0, hk⟩]
  · exact Finset.le_sup (f := fun i : Fin k ↦ (f i).height)
      (Finset.mem_univ (⟨0, hk⟩ : Fin k))

/-- Demoting a balanced tree of positive height reduces its height by `1`. -/
theorem height_demote {k : ℕ} (hk : 0 < k) {t : CompleteKaryTree k} (ht : t.IsBalanced)
    (hpos : 1 ≤ t.height) : (t.demote hk).height + 1 = t.height := by
  cases t with
  | leaf => simp at hpos
  | node f =>
    simp only [demote, height_node, sup_height_eq_zero hk ht.2]
    omega

/-- Demoting a balanced complete $k$-ary tree yields a balanced tree. -/
theorem isBalanced_demote {k : ℕ} (hk : 0 < k) {t : CompleteKaryTree k} (ht : t.IsBalanced) :
    (t.demote hk).IsBalanced := by
  cases t with
  | leaf => trivial
  | node f => exact ht.1 ⟨0, hk⟩

/-- Exact node and leaf identities for a balanced complete $k$-ary tree of height `h`. -/
theorem balanced_nodes_and_leaves {k : ℕ} (hk : 0 < k) :
    ∀ {t : CompleteKaryTree k}, t.IsBalanced →
      (k - 1) * t.nodes + 1 = k ^ (t.height + 1) ∧ t.leaves = k ^ t.height
  | leaf, _ => by
    simp only [nodes_leaf, height_leaf, leaves_leaf, mul_one, zero_add, pow_one, pow_zero]
    exact ⟨by omega, trivial⟩
  | node f, ⟨hbal, heq⟩ => by
    have hsup := sup_height_eq_zero hk heq
    obtain ⟨ih_n, ih_l⟩ := balanced_nodes_and_leaves hk (hbal ⟨0, hk⟩)
    have hnodes_i : ∀ i : Fin k, (f i).nodes = (f ⟨0, hk⟩).nodes := by
      intro i
      obtain ⟨ih_ni, _⟩ := balanced_nodes_and_leaves hk (hbal i)
      rw [heq i ⟨0, hk⟩] at ih_ni
      rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk2
      · fin_cases i; rfl
      · have hpos : 1 ≤ k - 1 := by omega
        nlinarith
    have hleaves_i : ∀ i : Fin k, (f i).leaves = (f ⟨0, hk⟩).leaves := by
      intro i
      obtain ⟨_, ih_li⟩ := balanced_nodes_and_leaves hk (hbal i)
      rw [ih_li, heq i ⟨0, hk⟩, ih_l]
    have hsum_n : ∑ i : Fin k, (f i).nodes = k * (f ⟨0, hk⟩).nodes := by
      rw [Finset.sum_congr rfl fun i _ ↦ hnodes_i i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    have hsum_l : ∑ i : Fin k, (f i).leaves = k * (f ⟨0, hk⟩).leaves := by
      rw [Finset.sum_congr rfl fun i _ ↦ hleaves_i i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    simp only [nodes_node, leaves_node, height_node, hsup, hsum_n, hsum_l]
    constructor
    · calc (k - 1) * (1 + k * (f ⟨0, hk⟩).nodes) + 1
          = k * ((k - 1) * (f ⟨0, hk⟩).nodes + 1) := by zify [show 1 ≤ k by omega]; ring
        _ = k * k ^ ((f ⟨0, hk⟩).height + 1) := by rw [ih_n]
        _ = k ^ (1 + (f ⟨0, hk⟩).height + 1) := by
            rw [← pow_succ', show 1 + (f ⟨0, hk⟩).height + 1 = ((f ⟨0, hk⟩).height + 1) + 1 by
              omega]
    · rw [ih_l, ← pow_succ', Nat.add_comm]

/-- Node count identity for a balanced tree of positive height in terms of its demotion. -/
theorem nodes_of_demote {k : ℕ} (hk : 0 < k) {t : CompleteKaryTree k} (ht : t.IsBalanced)
    (hpos : 1 ≤ t.height) : t.nodes = 1 + k * (t.demote hk).nodes := by
  cases t with
  | leaf => simp at hpos
  | node f =>
    simp only [nodes_node, demote]
    congr 1
    have hsum : ∑ i : Fin k, (f i).nodes = ∑ _ : Fin k, (f ⟨0, hk⟩).nodes := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨ih_ni, _⟩ := balanced_nodes_and_leaves hk (ht.1 i)
      obtain ⟨ih_n0, _⟩ := balanced_nodes_and_leaves hk (ht.1 ⟨0, hk⟩)
      rw [ht.2 i ⟨0, hk⟩] at ih_ni
      rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk2
      · fin_cases i; rfl
      · have hk1 : 1 ≤ k - 1 := by omega
        nlinarith
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

/-- Fundamental relation between nodes and leaves of a balanced complete $k$-ary tree:
`t.nodes + k * t.leaves = k * t.nodes + 1`. -/
theorem balanced_nodes_add_mul_leaves {k : ℕ} (hk : 0 < k) {t : CompleteKaryTree k}
    (ht : t.IsBalanced) :
    t.nodes + k * t.leaves = k * t.nodes + 1 := by
  obtain ⟨hn, hl⟩ := balanced_nodes_and_leaves hk ht
  rw [hl]
  have hpow : k * k ^ t.height = k ^ (t.height + 1) := (pow_succ' k t.height).symm
  rw [hpow, ← hn]
  zify [show 1 ≤ k by omega]
  ring

end CompleteKaryTree

end Papers.arxiv_2506_18103
