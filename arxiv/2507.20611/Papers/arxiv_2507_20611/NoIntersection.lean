module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Leib, Till Heller, Raphael Kühn,
   "Computing an optimal single machine schedule with sequence dependent setup times using
   shortest path computations", arXiv:2507.20611 (v2), https://arxiv.org/abs/2507.20611v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20611.Blocks

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Intersecting Same-Colored Blocks (Lemma 3.3)

Formalization of Lemma 3.3 (`theoretical_results.tex`) from
Leib, Heller, and Kühn (`arXiv:2507.20611v2`).

Starting from a schedule whose maximal monochromatic blocks are internally sorted by process
temperature (Lemma 3.2(b)), any two same-colored blocks `A` and `B` whose temperature intervals
intersect (`t_{\min}(A) < t_{\min}(B) < t_{\max}(A)`) can be separated by repeatedly removing a
minimum-temperature job `p*` from `B` and inserting it into its unique strictly-monotone interior
gap in `A`, without increasing total temperature change `T(S)` or total color changes `C(S)`.

## Main declarations

- `BlocksDisjointTemp`: pairwise temperature-interval disjointness for same-colored blocks in a
  block sequence.
- `bool_blockColor_eq_iff_even_iff`, `blocksDisjointTemp_bool_iff`,
  `blocksDisjointTemp_blocks_bool_iff`: two-color (`α = Bool`) characterization in terms of block
  index parity (`Even r ↔ Even s`).
- `lemma_no_intersection_blocks`: Lemma 3.3, improving any
  schedule `S` of `P` to a schedule `S'` whose maximal blocks are internally sorted and pairwise
  disjoint in temperature within each color class.

## Source correspondence

- `theoretical_results.tex`: `BlocksDisjointTemp`,
  `blocksDisjointTemp_bool_iff`, `blocksDisjointTemp_blocks_bool_iff`,
  `lemma_no_intersection_blocks`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_20611

open Finset List

/-! ### Disjointness of Temperature Intervals Across Same-Colored Blocks -/

/-- A block sequence `Bs` has no intersecting same-colored blocks: for all `r < s < Bs.length`,
if `Bs[r]` and `Bs[s]` are
nonempty and share the same color, then either `t_{\max}(B_r) < t_{\min}(B_s)` or
`t_{\max}(B_s) < t_{\min}(B_r)`. -/
def BlocksDisjointTemp {α : Type*} (Bs : List (List (Job α))) : Prop :=
  ∀ (r s : ℕ) (hr : r < Bs.length) (hs : s < Bs.length), r < s →
    ∀ (hne_r : Bs[r] ≠ []) (hne_s : Bs[s] ≠ []),
      blockColor Bs[r] hne_r = blockColor Bs[s] hne_s →
      blockMaxTemp Bs[r] < blockMinTemp Bs[s] ∨ blockMaxTemp Bs[s] < blockMinTemp Bs[r]

lemma blocksDisjointTemp_def {α : Type*} (Bs : List (List (Job α))) :
    BlocksDisjointTemp Bs =
      ∀ (r s : ℕ) (hr : r < Bs.length) (hs : s < Bs.length), r < s →
        ∀ (hne_r : Bs[r] ≠ []) (hne_s : Bs[s] ≠ []),
          blockColor Bs[r] hne_r = blockColor Bs[s] hne_s →
          blockMaxTemp Bs[r] < blockMinTemp Bs[s] ∨ blockMaxTemp Bs[s] < blockMinTemp Bs[r] := by
  rfl

private lemma bool_blockColor_eq_zero_iff_even {Bs : List (List (Job Bool))}
    (hne : ∀ B ∈ Bs, B ≠ [])
    (hchain : Bs.IsChain
      (fun B₁ B₂ ↦ ∀ (h₁ : B₁ ≠ []) (h₂ : B₂ ≠ []), blockColor B₁ h₁ ≠ blockColor B₂ h₂)) :
    ∀ (i : ℕ) (hi : i < Bs.length) (h0 : 0 < Bs.length),
      blockColor Bs[i] (hne Bs[i] (getElem_mem hi)) =
        blockColor Bs[0] (hne Bs[0] (getElem_mem h0)) ↔ Even i
  | 0, _, _ => by simp
  | i + 1, hi, h0 => by
    have hi' : i < Bs.length := Nat.lt_of_succ_lt hi
    have ih := bool_blockColor_eq_zero_iff_even hne hchain i hi' h0
    have hadj := (List.isChain_iff_getElem.mp hchain) i hi
      (hne Bs[i] (getElem_mem hi')) (hne Bs[i + 1] (getElem_mem hi))
    have hbool :
        (blockColor Bs[i + 1] (hne Bs[i + 1] (getElem_mem hi)) =
          blockColor Bs[0] (hne Bs[0] (getElem_mem h0))) ↔
        ¬ (blockColor Bs[i] (hne Bs[i] (getElem_mem hi')) =
          blockColor Bs[0] (hne Bs[0] (getElem_mem h0))) := by
      revert hadj
      generalize blockColor Bs[i] (hne Bs[i] (getElem_mem hi')) = a
      generalize blockColor Bs[i + 1] (hne Bs[i + 1] (getElem_mem hi)) = b
      generalize blockColor Bs[0] (hne Bs[0] (getElem_mem h0)) = c
      cases a <;> cases b <;> cases c <;> simp
    rw [hbool, ih, Nat.even_add_one]

/-- For two colors (`α = Bool`), two nonempty blocks in an alternating-color chain share the same
color if and only if their indices have the same parity (`Even r ↔ Even s`). -/
theorem bool_blockColor_eq_iff_even_iff {Bs : List (List (Job Bool))}
    (hne : ∀ B ∈ Bs, B ≠ [])
    (hchain : Bs.IsChain
      (fun B₁ B₂ ↦ ∀ (h₁ : B₁ ≠ []) (h₂ : B₂ ≠ []), blockColor B₁ h₁ ≠ blockColor B₂ h₂))
    {r s : ℕ} (hr : r < Bs.length) (hs : s < Bs.length) :
    blockColor Bs[r] (hne Bs[r] (getElem_mem hr)) =
      blockColor Bs[s] (hne Bs[s] (getElem_mem hs)) ↔ (Even r ↔ Even s) := by
  have h0 : 0 < Bs.length := Nat.zero_lt_of_lt hr
  have hr0 := bool_blockColor_eq_zero_iff_even hne hchain r hr h0
  have hs0 := bool_blockColor_eq_zero_iff_even hne hchain s hs h0
  have hbool :
      (blockColor Bs[r] (hne Bs[r] (getElem_mem hr)) =
        blockColor Bs[s] (hne Bs[s] (getElem_mem hs))) ↔
      ((blockColor Bs[r] (hne Bs[r] (getElem_mem hr)) =
          blockColor Bs[0] (hne Bs[0] (getElem_mem h0))) ↔
        (blockColor Bs[s] (hne Bs[s] (getElem_mem hs)) =
          blockColor Bs[0] (hne Bs[0] (getElem_mem h0)))) := by
    generalize blockColor Bs[r] (hne Bs[r] (getElem_mem hr)) = a
    generalize blockColor Bs[s] (hne Bs[s] (getElem_mem hs)) = b
    generalize blockColor Bs[0] (hne Bs[0] (getElem_mem h0)) = c
    cases a <;> cases b <;> cases c <;> simp
  rw [hbool, hr0, hs0]

/-- Two-color (`α = Bool`) characterization of `BlocksDisjointTemp` on any alternating-color
sequence of nonempty blocks. -/
theorem blocksDisjointTemp_bool_iff {Bs : List (List (Job Bool))}
    (hne : ∀ B ∈ Bs, B ≠ [])
    (hchain : Bs.IsChain
      (fun B₁ B₂ ↦ ∀ (h₁ : B₁ ≠ []) (h₂ : B₂ ≠ []), blockColor B₁ h₁ ≠ blockColor B₂ h₂)) :
    BlocksDisjointTemp Bs ↔
      ∀ (r s : ℕ) (hr : r < Bs.length) (hs : s < Bs.length), r < s → (Even r ↔ Even s) →
        blockMaxTemp Bs[r] < blockMinTemp Bs[s] ∨ blockMaxTemp Bs[s] < blockMinTemp Bs[r] := by
  constructor
  · intro hdisj r s hr hs hrs hpar
    have hne_r := hne Bs[r] (getElem_mem hr)
    have hne_s := hne Bs[s] (getElem_mem hs)
    exact hdisj r s hr hs hrs hne_r hne_s
      ((bool_blockColor_eq_iff_even_iff hne hchain hr hs).mpr hpar)
  · intro hpar r s hr hs hrs hne_r hne_s hcol
    exact hpar r s hr hs hrs ((bool_blockColor_eq_iff_even_iff hne hchain hr hs).mp hcol)

/-- Two-color (`α = Bool`) characterization of `BlocksDisjointTemp (blocks S)` in terms of block
index parity. -/
theorem blocksDisjointTemp_blocks_bool_iff (S : List (Job Bool)) :
    BlocksDisjointTemp (blocks S) ↔
      ∀ (r s : ℕ) (hr : r < (blocks S).length) (hs : s < (blocks S).length),
        r < s → (Even r ↔ Even s) →
        blockMaxTemp (blocks S)[r] < blockMinTemp (blocks S)[s] ∨
          blockMaxTemp (blocks S)[s] < blockMinTemp (blocks S)[r] :=
  blocksDisjointTemp_bool_iff (fun _ hB ↦ blocks_mem_ne_nil hB) (blocks_isChain_color_ne S)

/-! ### Pairwise Monotone Characterization of Internal Block Sorting -/

private lemma blockMinTemp_le_of_sublist {α : Type*} {B' B : List (Job α)}
    (hsub : B'.Sublist B) (hB' : B' ≠ []) : blockMinTemp B ≤ blockMinTemp B' := by
  obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_blockMinTemp hB'
  exact hq_eq ▸ blockMinTemp_le_of_mem (hsub.mem hq_mem)

private lemma blockMaxTemp_le_of_sublist {α : Type*} {B' B : List (Job α)}
    (hsub : B'.Sublist B) (hB' : B' ≠ []) : blockMaxTemp B' ≤ blockMaxTemp B := by
  obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_blockMaxTemp hB'
  exact hq_eq ▸ le_blockMaxTemp_of_mem (hsub.mem hq_mem)

private lemma pairwise_lt_or_gt_of_totalTempChange_eq {α : Type*} :
    ∀ {B : List (Job α)},
      B.Pairwise (fun p q ↦ p.temp ≠ q.temp) →
      totalTempChange B = blockMaxTemp B - blockMinTemp B →
      B.Pairwise (fun p q ↦ p.temp < q.temp) ∨ B.Pairwise (fun p q ↦ q.temp < p.temp)
  | [], _, _ => Or.inl List.Pairwise.nil
  | [x], _, _ => Or.inl (List.pairwise_singleton _ x)
  | [x, y], hdist, _ => by
    have hxy : x.temp ≠ y.temp := (List.pairwise_cons.mp hdist).1 y List.mem_cons_self
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact Or.inl (List.pairwise_pair.mpr hlt)
    · exact Or.inr (List.pairwise_pair.mpr hgt)
  | x :: y :: z :: rest, hdist, heq => by
    let tail := y :: z :: rest
    have htail_ne : tail ≠ [] := cons_ne_nil y (z :: rest)
    have hdist_cons := List.pairwise_cons.mp hdist
    have hdist_tail : tail.Pairwise (fun p q ↦ p.temp ≠ q.temp) := hdist_cons.2
    have hxy_ne : x.temp ≠ y.temp := hdist_cons.1 y List.mem_cons_self
    have hyz_ne : y.temp ≠ z.temp :=
      (List.pairwise_cons.mp hdist_tail).1 z List.mem_cons_self
    have hlemma_a : blockMaxTemp tail - blockMinTemp tail ≤ totalTempChange tail :=
      lemma_internal_ordering_block_a htail_ne
    have hmin_tail_le : blockMinTemp (x :: tail) ≤ blockMinTemp tail :=
      blockMinTemp_le_of_sublist (List.sublist_cons_self x tail) htail_ne
    have hmax_tail_le : blockMaxTemp tail ≤ blockMaxTemp (x :: tail) :=
      blockMaxTemp_le_of_sublist (List.sublist_cons_self x tail) htail_ne
    have hT_cons : totalTempChange (x :: tail) = |y.temp - x.temp| + totalTempChange tail :=
      totalTempChange_cons_cons x y (z :: rest)
    rcases lt_or_gt_of_ne hxy_ne with hxy | hyx
    · -- `x.temp < y.temp`: `B` must be strictly increasing
      have hmax_x_le : x.temp ≤ blockMaxTemp tail :=
        hxy.le.trans (le_blockMaxTemp_of_mem List.mem_cons_self)
      have hmax_eq : blockMaxTemp (x :: tail) = blockMaxTemp tail := by
        rw [blockMaxTemp_cons_cons, max_eq_right hmax_x_le]
      have hmin_x_le : x.temp ≤ blockMinTemp tail := by
        by_contra hnot
        push Not at hnot
        have hmin_eq : blockMinTemp (x :: tail) = blockMinTemp tail := by
          rw [blockMinTemp_cons_cons, min_eq_right hnot.le]
        have habs_pos : 0 < |y.temp - x.temp| := abs_pos.mpr (sub_ne_zero.mpr hxy.ne')
        linarith
      have hmin_eq : blockMinTemp (x :: tail) = x.temp := by
        rw [blockMinTemp_cons_cons, min_eq_left hmin_x_le]
      have hy_min_le : blockMinTemp tail ≤ y.temp :=
        blockMinTemp_le_of_mem List.mem_cons_self
      have htail_eq : totalTempChange tail = blockMaxTemp tail - blockMinTemp tail := by
        rw [hT_cons, abs_of_pos (sub_pos.mpr hxy), hmax_eq, hmin_eq] at heq
        linarith
      have hy_eq_min : y.temp = blockMinTemp tail := by
        rw [hT_cons, abs_of_pos (sub_pos.mpr hxy), hmax_eq, hmin_eq] at heq
        linarith
      rcases pairwise_lt_or_gt_of_totalTempChange_eq hdist_tail htail_eq with htail_inc | htail_dec
      · refine Or.inl (List.pairwise_cons.mpr ⟨fun w hw ↦ ?_, htail_inc⟩)
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hxy
        · exact hxy.trans ((List.pairwise_cons.mp htail_inc).1 w hw')
      · exfalso
        have hzy : z.temp < y.temp :=
          (List.pairwise_cons.mp htail_dec).1 z List.mem_cons_self
        have hz_ge : blockMinTemp tail ≤ z.temp :=
          blockMinTemp_le_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
        linarith
    · -- `y.temp < x.temp`: `B` must be strictly decreasing
      have hmin_x_ge : blockMinTemp tail ≤ x.temp :=
        (blockMinTemp_le_of_mem List.mem_cons_self).trans hyx.le
      have hmin_eq : blockMinTemp (x :: tail) = blockMinTemp tail := by
        rw [blockMinTemp_cons_cons, min_eq_right hmin_x_ge]
      have hmax_x_ge : blockMaxTemp tail ≤ x.temp := by
        by_contra hnot
        push Not at hnot
        have hmax_eq : blockMaxTemp (x :: tail) = blockMaxTemp tail := by
          rw [blockMaxTemp_cons_cons, max_eq_right hnot.le]
        have habs_pos : 0 < |y.temp - x.temp| := abs_pos.mpr (sub_ne_zero.mpr hyx.ne)
        linarith
      have hmax_eq : blockMaxTemp (x :: tail) = x.temp := by
        rw [blockMaxTemp_cons_cons, max_eq_left hmax_x_ge]
      have hy_max_le : y.temp ≤ blockMaxTemp tail :=
        le_blockMaxTemp_of_mem List.mem_cons_self
      have htail_eq : totalTempChange tail = blockMaxTemp tail - blockMinTemp tail := by
        rw [hT_cons, abs_of_neg (sub_neg.mpr hyx), hmax_eq, hmin_eq] at heq
        linarith
      have hy_eq_max : y.temp = blockMaxTemp tail := by
        rw [hT_cons, abs_of_neg (sub_neg.mpr hyx), hmax_eq, hmin_eq] at heq
        linarith
      rcases pairwise_lt_or_gt_of_totalTempChange_eq hdist_tail htail_eq with htail_inc | htail_dec
      · exfalso
        have hyz : y.temp < z.temp :=
          (List.pairwise_cons.mp htail_inc).1 z List.mem_cons_self
        have hz_le : z.temp ≤ blockMaxTemp tail :=
          le_blockMaxTemp_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
        linarith
      · refine Or.inr (List.pairwise_cons.mpr ⟨fun w hw ↦ ?_, htail_dec⟩)
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hyx
        · exact ((List.pairwise_cons.mp htail_dec).1 w hw').trans hyx

private lemma pairwise_lt_or_gt_of_isInternallySorted {α : Type*} {B : List (Job α)}
    (hB : B ≠ []) (hdist : B.Pairwise (fun p q ↦ p.temp ≠ q.temp))
    (hsort : IsInternallySorted B) :
    B.Pairwise (fun p q ↦ p.temp < q.temp) ∨ B.Pairwise (fun p q ↦ q.temp < p.temp) :=
  pairwise_lt_or_gt_of_totalTempChange_eq hdist (lemma_internal_ordering_block_a_eq hB hsort)

private lemma isInternallySorted_of_pairwise_lt {α : Type*} {B : List (Job α)}
    (hB : B ≠ []) (hinc : B.Pairwise (fun p q ↦ p.temp < q.temp)) :
    IsInternallySorted B := by
  have hdist : B.Pairwise (fun p q ↦ p.temp ≠ q.temp) := hinc.imp (fun h ↦ ne_of_lt h)
  obtain ⟨X, hX_perm, hX_sort, _⟩ := exists_sort_block_blocksTempChange_le [] [] hB hdist
  have hX_ne : X ≠ [] := fun h ↦ by
    have hp := hX_perm.length_eq
    rw [h, length_nil] at hp
    exact hB (length_eq_zero_iff.mp hp.symm)
  have hX_dist : X.Pairwise (fun p q ↦ p.temp ≠ q.temp) :=
    (hX_perm.pairwise_iff (fun {_ _} h ↦ h.symm)).mpr hdist
  rcases pairwise_lt_or_gt_of_isInternallySorted hX_ne hX_dist hX_sort with hX_inc | hX_dec
  · have heq : X = B := hX_perm.eq_of_pairwise' hX_inc hinc
    rwa [← heq]
  · have hXrev_inc : X.reverse.Pairwise (fun p q ↦ p.temp < q.temp) := pairwise_reverse.mpr hX_dec
    have heq : X.reverse = B := ((reverse_perm X).trans hX_perm).eq_of_pairwise' hXrev_inc hinc
    rw [← heq]
    exact hX_sort.reverse

private lemma isInternallySorted_of_pairwise_gt {α : Type*} {B : List (Job α)}
    (hB : B ≠ []) (hdec : B.Pairwise (fun p q ↦ q.temp < p.temp)) :
    IsInternallySorted B := by
  have hrev_ne : B.reverse ≠ [] := by simpa using hB
  have hrev_sort := isInternallySorted_of_pairwise_lt hrev_ne (pairwise_reverse.mpr hdec)
  simpa using hrev_sort.reverse

/-! ### Interior Insertion into an Internally Sorted Block -/

private lemma blockMinTemp_eq_head_of_pairwise_lt {α : Type*} :
    ∀ {B : List (Job α)}, B.Pairwise (fun p q ↦ p.temp < q.temp) →
      ∀ (hB : B ≠ []), blockMinTemp B = (B.head hB).temp
  | [], _, hB => absurd rfl hB
  | [_], _, _ => by simp
  | x :: y :: rest, hinc, _ => by
    have hcons := List.pairwise_cons.mp hinc
    have ih := blockMinTemp_eq_head_of_pairwise_lt hcons.2 (cons_ne_nil y rest)
    have hxy : x.temp ≤ y.temp := (hcons.1 y List.mem_cons_self).le
    rw [blockMinTemp_cons_cons, ih]
    exact min_eq_left hxy

private lemma exists_insert_between_of_pairwise_lt {α : Type*} :
    ∀ {A : List (Job α)} {p : Job α},
      A ≠ [] →
      A.Pairwise (fun q₁ q₂ ↦ q₁.temp < q₂.temp) →
      (∀ q ∈ A, q.temp ≠ p.temp) →
      blockMinTemp A < p.temp →
      p.temp < blockMaxTemp A →
      ∃ A₁ A₂ p' p'', A = A₁ ++ p' :: p'' :: A₂ ∧ p'.temp < p.temp ∧ p.temp < p''.temp
  | [], _, hA, _, _, _, _ => absurd rfl hA
  | [x], _, _, _, _, hmin, hmax => by
    simp only [blockMinTemp_singleton, blockMaxTemp_singleton] at hmin hmax
    linarith
  | x :: y :: rest, p, _, hinc, hdist, hmin, hmax => by
    have hhead : blockMinTemp (x :: y :: rest) = x.temp :=
      blockMinTemp_eq_head_of_pairwise_lt hinc (cons_ne_nil x (y :: rest))
    have hxp : x.temp < p.temp := hhead ▸ hmin
    rcases lt_or_ge p.temp y.temp with hpy | hyp
    · exact ⟨[], rest, x, y, rfl, hxp, hpy⟩
    · have hinc_tail : (y :: rest).Pairwise (fun q₁ q₂ ↦ q₁.temp < q₂.temp) :=
        (List.pairwise_cons.mp hinc).2
      have hy_ne : y.temp ≠ p.temp := hdist y (List.mem_cons_of_mem _ List.mem_cons_self)
      have hyp_lt : y.temp < p.temp := lt_of_le_of_ne hyp hy_ne
      have hy_min : blockMinTemp (y :: rest) < p.temp := by
        rwa [blockMinTemp_eq_head_of_pairwise_lt hinc_tail (cons_ne_nil y rest)]
      have hmax_tail : blockMaxTemp (x :: y :: rest) = blockMaxTemp (y :: rest) := by
        rw [blockMaxTemp_cons_cons, max_eq_right]
        exact ((List.pairwise_cons.mp hinc).1 y List.mem_cons_self).le.trans
          (le_blockMaxTemp_of_mem List.mem_cons_self)
      obtain ⟨A₁, A₂, p', p'', heq, h1, h2⟩ :=
        exists_insert_between_of_pairwise_lt (cons_ne_nil y rest) hinc_tail
          (fun q hq ↦ hdist q (List.mem_cons_of_mem _ hq)) hy_min (hmax_tail ▸ hmax)
      exact ⟨x :: A₁, A₂, p', p'', by simp [heq], h1, h2⟩

private lemma exists_insert_between_of_pairwise_gt {α : Type*}
    {A : List (Job α)} {p : Job α}
    (hA : A ≠ [])
    (hdec : A.Pairwise (fun q₁ q₂ ↦ q₂.temp < q₁.temp))
    (hdist : ∀ q ∈ A, q.temp ≠ p.temp)
    (hmin : blockMinTemp A < p.temp)
    (hmax : p.temp < blockMaxTemp A) :
    ∃ A₁ A₂ p' p'', A = A₁ ++ p' :: p'' :: A₂ ∧ p''.temp < p.temp ∧ p.temp < p'.temp := by
  have hrev_ne : A.reverse ≠ [] := by simpa using hA
  have hrev_min : blockMinTemp A.reverse = blockMinTemp A :=
    blockMinTemp_eq_of_perm (reverse_perm A)
  have hrev_max : blockMaxTemp A.reverse = blockMaxTemp A :=
    blockMaxTemp_eq_of_perm (reverse_perm A)
  obtain ⟨R₁, R₂, q', q'', hrev_eq, h1, h2⟩ :=
    exists_insert_between_of_pairwise_lt hrev_ne (pairwise_reverse.mpr hdec)
      (fun q hq ↦ hdist q (mem_reverse.mp hq)) (hrev_min.symm ▸ hmin) (hrev_max.symm ▸ hmax)
  have heq : A = R₂.reverse ++ q'' :: q' :: R₁.reverse := by
    have h := congrArg List.reverse hrev_eq
    simpa [reverse_append, append_assoc] using h
  exact ⟨R₂.reverse, R₁.reverse, q'', q', heq, h1, h2⟩

private lemma pairwise_lt_insert_between {α : Type*}
    {A₁ A₂ : List (Job α)} {p' p p'' : Job α}
    (hinc : (A₁ ++ p' :: p'' :: A₂).Pairwise (fun q₁ q₂ ↦ q₁.temp < q₂.temp))
    (h1 : p'.temp < p.temp) (h2 : p.temp < p''.temp) :
    (A₁ ++ p' :: p :: p'' :: A₂).Pairwise (fun q₁ q₂ ↦ q₁.temp < q₂.temp) := by
  rw [pairwise_append] at hinc ⊢
  obtain ⟨hA₁, htail, hcross⟩ := hinc
  rw [List.pairwise_cons] at htail ⊢
  obtain ⟨hp'_all, hp''_tail⟩ := htail
  refine ⟨hA₁, ⟨?_, List.pairwise_cons.mpr ⟨?_, hp''_tail⟩⟩, ?_⟩
  · intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with hzp | hzp'' | hz'
    · subst hzp; exact h1
    · subst hzp''; exact h1.trans h2
    · exact hp'_all z (List.mem_cons_of_mem _ hz')
  · intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with hzp'' | hz'
    · subst hzp''; exact h2
    · exact h2.trans ((List.pairwise_cons.mp hp''_tail).1 z hz')
  · intro x hx z hz
    simp only [List.mem_cons] at hz
    rcases hz with hzp' | hzp | hzp'' | hz'
    · rw [hzp']; exact hcross x hx p' List.mem_cons_self
    · rw [hzp]; exact (hcross x hx p' List.mem_cons_self).trans h1
    · rw [hzp'']; exact hcross x hx p'' (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hcross x hx z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz'))

private lemma pairwise_gt_insert_between {α : Type*}
    {A₁ A₂ : List (Job α)} {p' p p'' : Job α}
    (hdec : (A₁ ++ p' :: p'' :: A₂).Pairwise (fun q₁ q₂ ↦ q₂.temp < q₁.temp))
    (h1 : p''.temp < p.temp) (h2 : p.temp < p'.temp) :
    (A₁ ++ p' :: p :: p'' :: A₂).Pairwise (fun q₁ q₂ ↦ q₂.temp < q₁.temp) := by
  have hrev_in :
      (A₂.reverse ++ p'' :: p' :: A₁.reverse).Pairwise (fun q₁ q₂ ↦ q₁.temp < q₂.temp) := by
    have h := pairwise_reverse.mpr hdec
    simpa [reverse_append, append_assoc] using h
  have hrev_out := pairwise_lt_insert_between hrev_in h1 h2
  have h := pairwise_reverse.mpr hrev_out
  simpa [reverse_append, append_assoc] using h

private lemma insert_between_mem_and_bounds {α : Type*}
    {A₁ A₂ : List (Job α)} {p' p p'' : Job α} {c : α}
    (hdist : (A₁ ++ p' :: p'' :: A₂).Pairwise (fun q₁ q₂ ↦ q₁.temp ≠ q₂.temp))
    (hsort : IsInternallySorted (A₁ ++ p' :: p'' :: A₂))
    (hcol : ∀ q ∈ A₁ ++ p' :: p'' :: A₂, q.color = c)
    (hp_col : p.color = c)
    (hord : (p'.temp < p.temp ∧ p.temp < p''.temp) ∨ (p''.temp < p.temp ∧ p.temp < p'.temp)) :
    let A := A₁ ++ p' :: p'' :: A₂
    let A' := A₁ ++ p' :: p :: p'' :: A₂
    A' ≠ [] ∧
    IsInternallySorted A' ∧
    (∀ q ∈ A', q.color = c) ∧
    blockMinTemp A' = blockMinTemp A ∧
    blockMaxTemp A' = blockMaxTemp A := by
  intro A A'
  have hA_ne : A ≠ [] := by simp [A]
  have hA'_ne : A' ≠ [] := by simp [A']
  have hcol' : ∀ q ∈ A', q.color = c := by
    intro q hq
    simp only [A', mem_append, List.mem_cons] at hq
    rcases hq with h1 | hqp' | hqp | hqp'' | h2
    · exact hcol q (mem_append.mpr (Or.inl h1))
    · rw [hqp']; exact hcol p' (mem_append.mpr (Or.inr List.mem_cons_self))
    · rw [hqp]; exact hp_col
    · rw [hqp'']
      exact hcol p'' (mem_append.mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact hcol q (mem_append.mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2))))
  have hp_in_A' : p ∈ A' := by simp [A']
  have hA_sub_A' : A.Sublist A' :=
    Sublist.append_left (Sublist.cons_cons p' (Sublist.cons p (Sublist.refl (p'' :: A₂)))) A₁
  have hp_ge_min : blockMinTemp A ≤ p.temp := by
    have hp'_mem : p' ∈ A := mem_append.mpr (Or.inr List.mem_cons_self)
    have hp''_mem : p'' ∈ A :=
      mem_append.mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))
    rcases hord with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (blockMinTemp_le_of_mem hp'_mem).trans h1.le
    · exact (blockMinTemp_le_of_mem hp''_mem).trans h1.le
  have hp_le_max : p.temp ≤ blockMaxTemp A := by
    have hp'_mem : p' ∈ A := mem_append.mpr (Or.inr List.mem_cons_self)
    have hp''_mem : p'' ∈ A :=
      mem_append.mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))
    rcases hord with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2.le.trans (le_blockMaxTemp_of_mem hp''_mem)
    · exact h2.le.trans (le_blockMaxTemp_of_mem hp'_mem)
  have hmin_eq : blockMinTemp A' = blockMinTemp A := by
    apply le_antisymm
    · obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_blockMinTemp hA_ne
      exact hq_eq ▸ blockMinTemp_le_of_mem (hA_sub_A'.mem hq_mem)
    · obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_blockMinTemp hA'_ne
      rw [← hq_eq]
      simp only [A', mem_append, List.mem_cons] at hq_mem
      rcases hq_mem with h1 | rfl | rfl | rfl | h2
      · exact blockMinTemp_le_of_mem (mem_append.mpr (Or.inl h1))
      · exact blockMinTemp_le_of_mem (mem_append.mpr (Or.inr List.mem_cons_self))
      · exact hp_ge_min
      · exact blockMinTemp_le_of_mem
          (mem_append.mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact blockMinTemp_le_of_mem
          (mem_append.mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2))))
  have hmax_eq : blockMaxTemp A' = blockMaxTemp A := by
    apply le_antisymm
    · obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_blockMaxTemp hA'_ne
      rw [← hq_eq]
      simp only [A', mem_append, List.mem_cons] at hq_mem
      rcases hq_mem with h1 | rfl | rfl | rfl | h2
      · exact le_blockMaxTemp_of_mem (mem_append.mpr (Or.inl h1))
      · exact le_blockMaxTemp_of_mem (mem_append.mpr (Or.inr List.mem_cons_self))
      · exact hp_le_max
      · exact le_blockMaxTemp_of_mem
          (mem_append.mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact le_blockMaxTemp_of_mem
          (mem_append.mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2))))
    · obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_blockMaxTemp hA_ne
      exact hq_eq ▸ le_blockMaxTemp_of_mem (hA_sub_A'.mem hq_mem)
  have hsort' : IsInternallySorted A' := by
    rcases pairwise_lt_or_gt_of_isInternallySorted hA_ne hdist hsort with hinc | hdec
    · have hp'p'' : p'.temp < p''.temp :=
        (List.pairwise_cons.mp (pairwise_append.mp hinc).2.1).1 p'' List.mem_cons_self
      have h1 : p'.temp < p.temp := hord.elim (fun h ↦ h.1) (fun h ↦ by linarith)
      have h2 : p.temp < p''.temp := hord.elim (fun h ↦ h.2) (fun h ↦ by linarith)
      exact isInternallySorted_of_pairwise_lt hA'_ne (pairwise_lt_insert_between hinc h1 h2)
    · have hp''p' : p''.temp < p'.temp :=
        (List.pairwise_cons.mp (pairwise_append.mp hdec).2.1).1 p'' List.mem_cons_self
      have h1 : p''.temp < p.temp := hord.elim (fun h ↦ by linarith) (fun h ↦ h.1)
      have h2 : p.temp < p'.temp := hord.elim (fun h ↦ by linarith) (fun h ↦ h.2)
      exact isInternallySorted_of_pairwise_gt hA'_ne (pairwise_gt_insert_between hdec h1 h2)
  exact ⟨hA'_ne, hsort', hcol', hmin_eq, hmax_eq⟩

/-! ### Removing a Minimum-Temperature Job and Sublist Bounds -/

private lemma exists_split_min_of_block {α : Type*} {B : List (Job α)} {c : α}
    (hB : B ≠ []) (hB_nodup : B.Nodup) (hB_col : ∀ q ∈ B, q.color = c) :
    ∃ B₁ B₂ p_min, B = B₁ ++ p_min :: B₂ ∧
      p_min.temp = blockMinTemp B ∧
      p_min.color = c ∧
      ∀ q ∈ B₁ ++ B₂, p_min.temp < q.temp := by
  obtain ⟨p_min, hp_mem, hp_eq⟩ := exists_mem_blockMinTemp hB
  obtain ⟨B₁, B₂, hsplit⟩ := List.append_of_mem hp_mem
  refine ⟨B₁, B₂, p_min, hsplit, hp_eq, hB_col p_min hp_mem, ?_⟩
  intro q hq
  have hq_B : q ∈ B := by
    rw [hsplit]
    simp only [mem_append, List.mem_cons] at hq ⊢
    rcases hq with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
  have hq_ne : q ≠ p_min := by
    intro heq
    subst heq
    rw [hsplit, nodup_append, nodup_cons] at hB_nodup
    rcases mem_append.mp hq with h1 | h2
    · exact hB_nodup.2.2 q h1 q List.mem_cons_self rfl
    · exact hB_nodup.2.1.1 h2
  have htemp_ne : p_min.temp ≠ q.temp := by
    intro htemp
    apply hq_ne
    have hcol_eq : q.2 = p_min.2 := by
      simpa [job_color_apply] using (hB_col q hq_B).trans (hB_col p_min hp_mem).symm
    exact Prod.ext (by simpa [job_temp_apply] using htemp.symm) hcol_eq
  exact lt_of_le_of_ne (hp_eq ▸ blockMinTemp_le_of_mem hq_B) htemp_ne

private lemma isInternallySorted_sublist {α : Type*} {B' B : List (Job α)}
    (hB' : B' ≠ []) (hdist : B.Pairwise (fun p q ↦ p.temp ≠ q.temp))
    (hsub : B'.Sublist B) (hsort : IsInternallySorted B) : IsInternallySorted B' := by
  have hB : B ≠ [] := fun h ↦ hB' (List.sublist_nil.mp (h ▸ hsub))
  rcases pairwise_lt_or_gt_of_isInternallySorted hB hdist hsort with hinc | hdec
  · exact isInternallySorted_of_pairwise_lt hB' (hinc.sublist hsub)
  · exact isInternallySorted_of_pairwise_gt hB' (hdec.sublist hsub)

/-! ### List Decomposition and Covering-Block Termination Measure -/

private lemma blockColor_eq_of_monochromatic {α : Type*}
    {B₁ B₂ : List (Job α)} (h₁ : B₁ ≠ []) (h₂ : B₂ ≠ []) {c : α}
    (hc₁ : ∀ p ∈ B₁, p.color = c) (hc₂ : ∀ p ∈ B₂, p.color = c) :
    blockColor B₁ h₁ = blockColor B₂ h₂ := by
  classical
  by_contra hne
  have h12 : blocks ([B₁, B₂].flatten) = [B₁, B₂] := by
    refine blocks_eq_of_flatten_eq [B₁, B₂] ?_ ?_ ?_
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl <;> assumption
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl
      · exact ⟨c, hc₁⟩
      · exact ⟨c, hc₂⟩
    · exact List.IsChain.cons_cons (fun _ _ ↦ hne) (List.IsChain.singleton _)
  have hsingle : blocks ([B₁ ++ B₂].flatten) = [B₁ ++ B₂] := by
    refine blocks_eq_of_flatten_eq [B₁ ++ B₂] ?_ ?_ (List.IsChain.singleton _)
    · intro X hX
      simp only [List.mem_singleton] at hX
      subst hX
      exact append_ne_nil_of_left_ne_nil h₁ B₂
    · intro X hX
      simp only [List.mem_singleton] at hX
      subst hX
      refine ⟨c, fun p hp ↦ ?_⟩
      rcases mem_append.mp hp with hp1 | hp2
      · exact hc₁ p hp1
      · exact hc₂ p hp2
  have hflat_eq : [B₁, B₂].flatten = [B₁ ++ B₂].flatten := by simp
  rw [hflat_eq, hsingle] at h12
  have hlen := congrArg List.length h12
  simp at hlen

private lemma list_set_middle {β : Type*} :
    ∀ (L₁ : List β) (x y : β) (L₂ : List β),
      (L₁ ++ x :: L₂).set L₁.length y = L₁ ++ y :: L₂
  | [], _, _, _ => rfl
  | a :: as, x, y, L₂ => by simp [list_set_middle as x y L₂]

private lemma list_set_middle_of_eq {β : Type*} (L₁ : List β) (x y : β) (L₂ : List β)
    {k : ℕ} (hk : L₁.length = k) :
    (L₁ ++ x :: L₂).set k y = L₁ ++ y :: L₂ :=
  hk ▸ list_set_middle L₁ x y L₂

private lemma disjoint_getElem_of_flatten_nodup {α : Type*} :
    ∀ {Bs : List (List α)}, Bs.flatten.Nodup →
      ∀ {r s : ℕ} (hr : r < Bs.length) (hs : s < Bs.length), r < s →
        List.Disjoint Bs[r] Bs[s]
  | [], _, _, _, _, hs, _ => by simp at hs
  | B :: rest, hnodup, 0, s + 1, _, hs, _ => by
    rw [flatten_cons, nodup_append] at hnodup
    exact fun x hxB hxs ↦ hnodup.2.2 x hxB x
      (mem_flatten.mpr ⟨rest[s]'(Nat.lt_of_succ_lt_succ hs), getElem_mem _, hxs⟩) rfl
  | _ :: rest, hnodup, r + 1, s + 1, hr, hs, hrs => by
    rw [flatten_cons, nodup_append] at hnodup
    exact disjoint_getElem_of_flatten_nodup hnodup.2.1 (Nat.lt_of_succ_lt_succ hr)
      (Nat.lt_of_succ_lt_succ hs) (Nat.lt_of_succ_lt_succ hrs)

private lemma split_two_indices {β : Type*} (Bs : List β) {i j : ℕ}
    (hi : i < Bs.length) (hj : j < Bs.length) (hij : i < j) :
    ∃ Bs₀ Bs₁ Bs₂,
      Bs = Bs₀ ++ Bs[i] :: Bs₁ ++ Bs[j] :: Bs₂ ∧
      Bs₀.length = i ∧
      Bs₀.length + 1 + Bs₁.length = j := by
  have hsplit1 : Bs.take i ++ Bs.drop i = Bs := List.take_append_drop i Bs
  have hdrop1 : Bs.drop i = Bs[i] :: Bs.drop (i + 1) := List.drop_eq_getElem_cons hi
  let tail := Bs.drop (i + 1)
  let d := j - (i + 1)
  have hd : d < tail.length := by
    simp only [tail, d, length_drop]
    omega
  have htail_get : tail[d] = Bs[j] := by
    simp only [tail, d, getElem_drop]
    congr 1
    omega
  have hsplit2 : tail.take d ++ tail.drop d = tail := List.take_append_drop d tail
  have hdrop2 : tail.drop d = Bs[j] :: tail.drop (d + 1) := by
    rw [List.drop_eq_getElem_cons hd, htail_get]
  refine ⟨Bs.take i, tail.take d, tail.drop (d + 1), ?_, ?_, ?_⟩
  · have htail_eq : tail.take d ++ Bs[j] :: tail.drop (d + 1) = tail := by
      rw [← hdrop2, hsplit2]
    change Bs = Bs.take i ++ (Bs[i] :: tail.take d) ++ (Bs[j] :: tail.drop (d + 1))
    simp only [cons_append, append_assoc] at htail_eq ⊢
    rw [htail_eq, ← hdrop1, hsplit1]
  · simp [length_take, Nat.min_eq_left hi.le]
  · have hlen0 : (Bs.take i).length = i := length_take_of_le hi.le
    have hlen1 : (tail.take d).length = d := length_take_of_le hd.le
    omega

private lemma isImprovement_erase_and_insert {α : Type*} [DecidableEq α]
    {P : Finset (Job α)} {S S_step : List (Job α)}
    (hS : IsSchedule P S) (pre post L₁ L₂ : List (Job α)) (p' p_min p'' : Job α)
    (hS_eq : S = pre ++ p_min :: post)
    (herase_eq : S.eraseIdx pre.length = L₁ ++ p' :: p'' :: L₂)
    (hSstep_eq : S_step = L₁ ++ p' :: p_min :: p'' :: L₂)
    (hp'_col : p'.color = p_min.color) (hp''_col : p_min.color = p''.color)
    (hord_le : (p'.temp ≤ p_min.temp ∧ p_min.temp ≤ p''.temp) ∨
      (p''.temp ≤ p_min.temp ∧ p_min.temp ≤ p'.temp)) :
    IsImprovement P S S_step := by
  have hperm_step : S_step.Perm S := by
    rw [hS_eq, hSstep_eq]
    have hmid1 : (L₁ ++ p' :: p_min :: p'' :: L₂).Perm (p_min :: (L₁ ++ p' :: p'' :: L₂)) := by
      simpa [append_assoc] using (perm_middle (l₁ := L₁ ++ [p']) (l₂ := p'' :: L₂) (a := p_min))
    have hmid2 : (pre ++ p_min :: post).Perm (p_min :: (pre ++ post)) := perm_middle
    have heq_rest : L₁ ++ p' :: p'' :: L₂ = pre ++ post := by
      rw [← herase_eq, hS_eq, List.eraseIdx_append_of_length_le le_rfl]
      simp
    exact hmid1.trans (heq_rest ▸ hmid2.symm)
  have hT_le : totalTempChange S_step ≤ totalTempChange S := by
    rw [hSstep_eq, totalTempChange_insert_between_eq L₁ L₂ p' p_min p'' hord_le, ← herase_eq]
    exact totalTempChange_eraseIdx_le S pre.length
  have hC_le : totalColorChange S_step ≤ totalColorChange S := by
    rw [hSstep_eq, totalColorChange_insert_between_eq L₁ L₂ p' p_min p'' hp'_col hp''_col,
      ← herase_eq]
    exact totalColorChange_eraseIdx_le S pre.length
  exact isImprovement_iff.mpr ⟨hS.perm hperm_step, hT_le, hC_le⟩

private def isCoveredBy {α : Type*} (Bs : List (List (Job α))) (v : ℕ) (p : Job α) : Prop :=
  ∃ (_hv : v < Bs.length),
    Bs[v] ≠ [] ∧
    (∀ q ∈ Bs[v], q.color = p.color) ∧
    blockMinTemp Bs[v] ≤ p.temp ∧
    p.temp ≤ blockMaxTemp Bs[v]

private noncomputable def coveringBlockCount {α : Type*} (Bs : List (List (Job α))) : ℕ := by
  classical
  exact ∑ v ∈ Finset.range Bs.length,
    (Bs.flatten.filter (fun p ↦ decide (isCoveredBy Bs v p))).length

private lemma length_filter_le_of_imp {β : Type*} (P Q : β → Prop)
    [DecidablePred P] [DecidablePred Q] (himp : ∀ x, P x → Q x) :
    ∀ (L : List β), (L.filter (fun x ↦ decide (P x))).length ≤
      (L.filter (fun x ↦ decide (Q x))).length
  | [] => le_rfl
  | x :: xs => by
    have ih := length_filter_le_of_imp P Q himp xs
    simp only [List.filter_cons, decide_eq_true_eq]
    split_ifs with hp hq hq
    · simp only [length_cons]; omega
    · exact absurd (himp x hp) hq
    · simp only [length_cons]; omega
    · exact ih

private lemma length_filter_lt_of_imp_of_mem {β : Type*} (P Q : β → Prop)
    [DecidablePred P] [DecidablePred Q] (himp : ∀ x, P x → Q x) :
    ∀ {L : List β} {y : β}, y ∈ L → ¬ P y → Q y →
      (L.filter (fun x ↦ decide (P x))).length <
        (L.filter (fun x ↦ decide (Q x))).length
  | [], _, hy, _, _ => by simp at hy
  | x :: xs, y, hy, hnPy, hQy => by
    simp only [List.filter_cons, decide_eq_true_eq]
    rcases List.mem_cons.mp hy with rfl | hy'
    · simp only [hnPy, ↓reduceIte, hQy, length_cons]
      have hle := length_filter_le_of_imp P Q himp xs
      omega
    · have ih := length_filter_lt_of_imp_of_mem P Q himp hy' hnPy hQy
      split_ifs with hp hq hq
      · simp only [length_cons]; omega
      · exact absurd (himp x hp) hq
      · simp only [length_cons]; omega
      · exact ih

private lemma coveringBlockCount_lt_of_step {α : Type*} {Bs Bs' : List (List (Job α))}
    (hlen : Bs'.length = Bs.length)
    (hperm : Bs'.flatten.Perm Bs.flatten)
    (hsub_cov : ∀ v (_hv : v < Bs.length) p, isCoveredBy Bs' v p → isCoveredBy Bs v p)
    {j : ℕ} (hj : j < Bs.length) {p_min : Job α} (hp_mem : p_min ∈ Bs'.flatten)
    (hcov_old : isCoveredBy Bs j p_min) (hcov_new : ¬ isCoveredBy Bs' j p_min) :
    coveringBlockCount Bs' < coveringBlockCount Bs := by
  classical
  unfold coveringBlockCount
  rw [hlen]
  apply Finset.sum_lt_sum
  · intro v hv
    have hv' : v < Bs.length := Finset.mem_range.mp hv
    have hperm_len :
        (Bs'.flatten.filter (fun p ↦ decide (isCoveredBy Bs' v p))).length =
        (Bs.flatten.filter (fun p ↦ decide (isCoveredBy Bs' v p))).length :=
      (hperm.filter _).length_eq
    rw [hperm_len]
    exact length_filter_le_of_imp _ _ (fun p hp ↦ hsub_cov v hv' p hp) Bs.flatten
  · refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
    have hperm_len :
        (Bs'.flatten.filter (fun p ↦ decide (isCoveredBy Bs' j p))).length =
        (Bs.flatten.filter (fun p ↦ decide (isCoveredBy Bs' j p))).length :=
      (hperm.filter _).length_eq
    rw [hperm_len]
    exact length_filter_lt_of_imp_of_mem _ _ (fun p hp ↦ hsub_cov j hj p hp)
      (hperm.mem_iff.mp hp_mem) hcov_new hcov_old

private lemma lex_nat_wf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) := by
  refine ⟨fun ⟨a, b⟩ ↦ ?_⟩
  induction a using Nat.strong_induction_on generalizing b with
  | ind a iha =>
    induction b using Nat.strong_induction_on with
    | ind b ihb =>
      refine Acc.intro (a, b) (fun ⟨a', b'⟩ hrel ↦ ?_)
      cases hrel with
      | left _ _ ha' => exact iha a' ha' b'
      | right _ hb' => exact ihb b' hb'

/-! ### Single-Step Transfer Between Intersecting Same-Colored Blocks -/

private lemma exists_transfer_step {α : Type*} [DecidableEq α]
    {P : Finset (Job α)} {S : List (Job α)}
    (hS : IsSchedule P S)
    (hsort : ∀ B ∈ blocks S, IsInternallySorted B)
    (hnot_disj : ¬ BlocksDisjointTemp (blocks S)) :
    ∃ S_next, IsImprovement P S S_next ∧
      (∀ B ∈ blocks S_next, IsInternallySorted B) ∧
      Prod.Lex (· < ·) (· < ·)
        ((blocks S_next).length, coveringBlockCount (blocks S_next))
        ((blocks S).length, coveringBlockCount (blocks S)) := by
  let Bs := blocks S
  have hflat : Bs.flatten = S := blocks_flatten S
  have hnodup_flat : Bs.flatten.Nodup := hflat ▸ hS.nodup
  have hne_all : ∀ B ∈ Bs, B ≠ [] := fun _ hB ↦ blocks_mem_ne_nil hB
  have hmono_all : ∀ B ∈ Bs, ∃ c, ∀ p ∈ B, p.color = c :=
    fun _ hB ↦ blocks_mem_monochromatic hB
  have hchain_all := blocks_isChain_color_ne S
  -- Extract a witness pair `r < s` of same-colored blocks with intersecting temperature intervals
  unfold BlocksDisjointTemp at hnot_disj
  push Not at hnot_disj
  obtain ⟨r, s, hr, hs, hrs, hne_r, hne_s, hcol_rs, hmax_ge_min, hmin_le_max⟩ := hnot_disj
  change Bs[r] ≠ [] at hne_r
  change Bs[s] ≠ [] at hne_s
  obtain ⟨c, hcol_r_all⟩ := hmono_all Bs[r] (getElem_mem hr)
  have hcol_s_all : ∀ q ∈ Bs[s], q.color = c := by
    obtain ⟨cs, hcs⟩ := hmono_all Bs[s] (getElem_mem hs)
    have hcs_eq : cs = c := by
      have hhead_c : (Bs[r].head hne_r).color = c := hcol_r_all _ (head_mem hne_r)
      by_contra hne_cs
      have hcs_ne : blockColor Bs[r] hne_r ≠ blockColor Bs[s] hne_s := by
        intro heq
        have hcol_r_cs : ∀ p ∈ Bs[r], p.color = cs := by
          intro p hp
          have hp_eq : p.color = c := hcol_r_all p hp
          have h2 : blockColor [p] (cons_ne_nil p []) = blockColor Bs[s] hne_s := by
            have h3 := blockColor_eq_of_monochromatic (cons_ne_nil p []) hne_r
              (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; exact hp_eq)
              hcol_r_all
            exact h3.trans heq
          have hs_col : blockColor Bs[s] hne_s = cs := by
            rw [blockColor_apply]; exact hcs _ (head_mem hne_s)
          simpa [blockColor_apply] using h2.trans hs_col
        exact hne_cs ((hcol_r_cs _ (head_mem hne_r)).symm.trans hhead_c)
      exact hcs_ne hcol_rs
    exact fun q hq ↦ (hcs q hq).trans hcs_eq
  have hdisj_rs : List.Disjoint Bs[r] Bs[s] :=
    disjoint_getElem_of_flatten_nodup hnodup_flat hr hs hrs
  have hne_temp_rs : ∀ p ∈ Bs[r], ∀ q ∈ Bs[s], p.temp ≠ q.temp := by
    intro p hp q hq htemp
    have hcol_eq : p.2 = q.2 := by
      simpa [job_color_apply] using (hcol_r_all p hp).trans (hcol_s_all q hq).symm
    have hqp : p = q := Prod.ext (by simpa [job_temp_apply] using htemp) hcol_eq
    exact hdisj_rs hp (hqp ▸ hq)
  -- Strict inequalities on min/max temperatures by uniqueness of job temperatures per color
  have hmin_r_ne_min_s : blockMinTemp Bs[r] ≠ blockMinTemp Bs[s] := by
    obtain ⟨pr, hpr, hpr_eq⟩ := exists_mem_blockMinTemp hne_r
    obtain ⟨ps, hps, hps_eq⟩ := exists_mem_blockMinTemp hne_s
    rw [← hpr_eq, ← hps_eq]
    exact hne_temp_rs pr hpr ps hps
  have hmin_r_ne_max_s : blockMinTemp Bs[r] ≠ blockMaxTemp Bs[s] := by
    obtain ⟨pr, hpr, hpr_eq⟩ := exists_mem_blockMinTemp hne_r
    obtain ⟨ps, hps, hps_eq⟩ := exists_mem_blockMaxTemp hne_s
    rw [← hpr_eq, ← hps_eq]
    exact hne_temp_rs pr hpr ps hps
  have hmin_s_ne_max_r : blockMinTemp Bs[s] ≠ blockMaxTemp Bs[r] := by
    obtain ⟨ps, hps, hps_eq⟩ := exists_mem_blockMinTemp hne_s
    obtain ⟨pr, hpr, hpr_eq⟩ := exists_mem_blockMaxTemp hne_r
    rw [← hps_eq, ← hpr_eq]
    exact fun h ↦ hne_temp_rs pr hpr ps hps h.symm
  have hmin_r_lt_max_s : blockMinTemp Bs[r] < blockMaxTemp Bs[s] :=
    lt_of_le_of_ne hmin_le_max hmin_r_ne_max_s
  have hmin_s_lt_max_r : blockMinTemp Bs[s] < blockMaxTemp Bs[r] :=
    lt_of_le_of_ne hmax_ge_min hmin_s_ne_max_r
  -- Orient `(i, j)` so `blockMinTemp Bs[i] < blockMinTemp Bs[j] < blockMaxTemp Bs[i]`
  have horient : ∃ (i j : ℕ) (hi : i < Bs.length) (hj : j < Bs.length),
      i ≠ j ∧
      (∀ q ∈ Bs[i], q.color = c) ∧
      (∀ q ∈ Bs[j], q.color = c) ∧
      blockMinTemp Bs[i] < blockMinTemp Bs[j] ∧
      blockMinTemp Bs[j] < blockMaxTemp Bs[i] := by
    rcases lt_or_gt_of_ne hmin_r_ne_min_s with hlt | hgt
    · exact ⟨r, s, hr, hs, Nat.ne_of_lt hrs, hcol_r_all, hcol_s_all, hlt, hmin_s_lt_max_r⟩
    · exact ⟨s, r, hs, hr, Nat.ne_of_gt hrs, hcol_s_all, hcol_r_all, hgt, hmin_r_lt_max_s⟩
  obtain ⟨i, j, hi, hj, hij, hcol_i, hcol_j, hmin_ij, hmin_max_ij⟩ := horient
  have hne_i : Bs[i] ≠ [] := hne_all Bs[i] (getElem_mem hi)
  have hne_j : Bs[j] ≠ [] := hne_all Bs[j] (getElem_mem hj)
  have hnodup_i : Bs[i].Nodup :=
    hnodup_flat.sublist (sublist_flatten_of_mem (getElem_mem hi))
  have hnodup_j : Bs[j].Nodup :=
    hnodup_flat.sublist (sublist_flatten_of_mem (getElem_mem hj))
  have hdist_i : Bs[i].Pairwise (fun q₁ q₂ ↦ q₁.temp ≠ q₂.temp) :=
    hnodup_i.pairwise_of_forall_ne fun p hp q hq hpq htemp ↦ by
      apply hpq
      have hcol_eq : p.2 = q.2 := by
        simpa [job_color_apply] using (hcol_i p hp).trans (hcol_i q hq).symm
      exact Prod.ext (by simpa [job_temp_apply] using htemp) hcol_eq
  have hdist_j : Bs[j].Pairwise (fun q₁ q₂ ↦ q₁.temp ≠ q₂.temp) :=
    hnodup_j.pairwise_of_forall_ne fun p hp q hq hpq htemp ↦ by
      apply hpq
      have hcol_eq : p.2 = q.2 := by
        simpa [job_color_apply] using (hcol_j p hp).trans (hcol_j q hq).symm
      exact Prod.ext (by simpa [job_temp_apply] using htemp) hcol_eq
  -- Split `Bs[j]` at its minimum-temperature job `p_min`
  obtain ⟨B₁, B₂, p_min, hBj_eq, hp_min_temp, hp_min_col, hp_min_lt_rest⟩ :=
    exists_split_min_of_block hne_j hnodup_j hcol_j
  let B' := B₁ ++ B₂
  have hB'_sub : B'.Sublist Bs[j] := by
    rw [hBj_eq]
    exact Sublist.append_left (Sublist.cons p_min (Sublist.refl B₂)) B₁
  -- Find the unique monotone interior gap `(p', p'')` in `Bs[i]` for `p_min`
  have hp_min_not_mem_i : p_min ∉ Bs[i] := by
    intro hmem
    have hdisj_ij : List.Disjoint Bs[i] Bs[j] := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact disjoint_getElem_of_flatten_nodup hnodup_flat hi hj hlt
      · exact (disjoint_getElem_of_flatten_nodup hnodup_flat hj hi hgt).symm
    exact hdisj_ij hmem (hBj_eq ▸ mem_append.mpr (Or.inr List.mem_cons_self))
  have hdist_i_pmin : ∀ q ∈ Bs[i], q.temp ≠ p_min.temp := by
    intro q hq htemp
    apply hp_min_not_mem_i
    have hcol_eq : q.2 = p_min.2 := by
      simpa [job_color_apply] using (hcol_i q hq).trans hp_min_col.symm
    have hqp : q = p_min := Prod.ext (by simpa [job_temp_apply] using htemp) hcol_eq
    rwa [← hqp]
  have hgap : ∃ A₁ A₂ p' p'', Bs[i] = A₁ ++ p' :: p'' :: A₂ ∧
      ((p'.temp < p_min.temp ∧ p_min.temp < p''.temp) ∨
       (p''.temp < p_min.temp ∧ p_min.temp < p'.temp)) := by
    rcases pairwise_lt_or_gt_of_isInternallySorted hne_i hdist_i
      (hsort Bs[i] (getElem_mem hi)) with hinc | hdec
    · obtain ⟨A₁, A₂, p', p'', heq, h1, h2⟩ :=
        exists_insert_between_of_pairwise_lt hne_i hinc hdist_i_pmin
          (hp_min_temp ▸ hmin_ij) (hp_min_temp ▸ hmin_max_ij)
      exact ⟨A₁, A₂, p', p'', heq, Or.inl ⟨h1, h2⟩⟩
    · obtain ⟨A₁, A₂, p', p'', heq, h1, h2⟩ :=
        exists_insert_between_of_pairwise_gt hne_i hdec hdist_i_pmin
          (hp_min_temp ▸ hmin_ij) (hp_min_temp ▸ hmin_max_ij)
      exact ⟨A₁, A₂, p', p'', heq, Or.inr ⟨h1, h2⟩⟩
  obtain ⟨A₁, A₂, p', p'', hBi_eq, hord⟩ := hgap
  let A' := A₁ ++ p' :: p_min :: p'' :: A₂
  obtain ⟨hA'_ne, hA'_sort, hA'_col, hA'_min, hA'_max⟩ :=
    insert_between_mem_and_bounds (hBi_eq ▸ hdist_i) (hBi_eq ▸ hsort Bs[i] (getElem_mem hi))
      (hBi_eq ▸ hcol_i) hp_min_col hord
  rw [← hBi_eq] at hA'_min hA'_max
  have hp'_col : p'.color = p_min.color :=
    (hcol_i p' (hBi_eq ▸ mem_append.mpr (Or.inr List.mem_cons_self))).trans hp_min_col.symm
  have hp''_col : p_min.color = p''.color :=
    hp_min_col.trans (hcol_i p''
      (hBi_eq ▸ mem_append.mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)))).symm
  have hord_le : (p'.temp ≤ p_min.temp ∧ p_min.temp ≤ p''.temp) ∨
      (p''.temp ≤ p_min.temp ∧ p_min.temp ≤ p'.temp) :=
    hord.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.le, h2.le⟩) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.le, h2.le⟩)
  -- Construct `Bs'` by updating `Bs[i] ↦ A'` and `Bs[j] ↦ B'`
  let Bs' := (Bs.set i A').set j B'
  let S_step := Bs'.flatten
  have hBs'_len : Bs'.length = Bs.length := by simp [Bs']
  have hBs'_get_j : ∀ (hj' : j < Bs'.length), Bs'[j] = B' := fun _ ↦ by
    simp only [Bs', List.getElem_set_self]
  have hBs'_get_i : ∀ (hi' : i < Bs'.length), Bs'[i] = A' := fun _ ↦ by
    simp only [Bs', List.getElem_set_ne hij.symm, List.getElem_set_self]
  have hBs'_get_other : ∀ (k : ℕ) (hk : k < Bs.length) (hk' : k < Bs'.length),
      k ≠ i → k ≠ j → Bs'[k] = Bs[k] := fun _ _ _ hki hkj ↦ by
    simp only [Bs', List.getElem_set_ne hkj.symm, List.getElem_set_ne hki.symm]
  -- Show `S_step` is an improvement of `S`
  have hstep_imp : IsImprovement P S S_step := by
    rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · obtain ⟨Bs₀, Bs₁, Bs₂, hBs_split, hlen0, hlen01⟩ := split_two_indices Bs hi hj hij_lt
      have hBs'_split : Bs' = Bs₀ ++ A' :: Bs₁ ++ B' :: Bs₂ := by
        have h1 : Bs.set i A' = Bs₀ ++ A' :: Bs₁ ++ Bs[j] :: Bs₂ := by
          conv_lhs => rw [hBs_split]
          simpa [append_assoc] using
            list_set_middle_of_eq Bs₀ Bs[i] A' (Bs₁ ++ Bs[j] :: Bs₂) hlen0
        have h2 : ((Bs₀ ++ A' :: Bs₁) ++ Bs[j] :: Bs₂).set j B' =
            Bs₀ ++ A' :: Bs₁ ++ B' :: Bs₂ := by
          have hlen_pre : (Bs₀ ++ A' :: Bs₁).length = j := by
            simp only [length_append, length_cons]; omega
          simpa [append_assoc] using
            list_set_middle_of_eq (Bs₀ ++ A' :: Bs₁) Bs[j] B' Bs₂ hlen_pre
        have h1' : (Bs.set i A').set j B' =
            ((Bs₀ ++ A' :: Bs₁) ++ Bs[j] :: Bs₂).set j B' := by
          rw [h1]
        exact h1'.trans h2
      let pre := Bs₀.flatten ++ Bs[i] ++ Bs₁.flatten ++ B₁
      let post := B₂ ++ Bs₂.flatten
      have hS_eq : S = pre ++ p_min :: post := by
        rw [← hflat, hBs_split]
        simp [pre, post, hBj_eq, append_assoc]
      let L₁ := Bs₀.flatten ++ A₁
      let L₂ := A₂ ++ Bs₁.flatten ++ B' ++ Bs₂.flatten
      have herase_eq : S.eraseIdx pre.length = L₁ ++ p' :: p'' :: L₂ := by
        rw [hS_eq, List.eraseIdx_append_of_length_le le_rfl]
        simp [pre, post, L₁, L₂, B', hBi_eq, append_assoc]
      have hSstep_eq : S_step = L₁ ++ p' :: p_min :: p'' :: L₂ := by
        simp only [S_step, hBs'_split]
        simp [L₁, L₂, A', append_assoc]
      exact isImprovement_erase_and_insert hS pre post L₁ L₂ p' p_min p''
        hS_eq herase_eq hSstep_eq hp'_col hp''_col hord_le
    · obtain ⟨Bs₀, Bs₁, Bs₂, hBs_split, hlen0, hlen01⟩ := split_two_indices Bs hj hi hji_lt
      have hBs'_split : Bs' = Bs₀ ++ B' :: Bs₁ ++ A' :: Bs₂ := by
        have h1 : Bs.set i A' = Bs₀ ++ Bs[j] :: Bs₁ ++ A' :: Bs₂ := by
          have hlen_pre : (Bs₀ ++ Bs[j] :: Bs₁).length = i := by
            simp only [length_append, length_cons]; omega
          conv_lhs => rw [hBs_split]
          simpa [append_assoc] using
            list_set_middle_of_eq (Bs₀ ++ Bs[j] :: Bs₁) Bs[i] A' Bs₂ hlen_pre
        have h2 : (Bs₀ ++ Bs[j] :: (Bs₁ ++ A' :: Bs₂)).set j B' =
            Bs₀ ++ B' :: Bs₁ ++ A' :: Bs₂ := by
          simpa [append_assoc] using
            list_set_middle_of_eq Bs₀ Bs[j] B' (Bs₁ ++ A' :: Bs₂) hlen0
        have h1' : (Bs.set i A').set j B' =
            (Bs₀ ++ Bs[j] :: (Bs₁ ++ A' :: Bs₂)).set j B' := by
          rw [h1]; simp [append_assoc]
        exact h1'.trans h2
      let pre := Bs₀.flatten ++ B₁
      let post := B₂ ++ Bs₁.flatten ++ Bs[i] ++ Bs₂.flatten
      have hS_eq : S = pre ++ p_min :: post := by
        rw [← hflat, hBs_split]
        simp [pre, post, hBj_eq, append_assoc]
      let L₁ := Bs₀.flatten ++ B' ++ Bs₁.flatten ++ A₁
      let L₂ := A₂ ++ Bs₂.flatten
      have herase_eq : S.eraseIdx pre.length = L₁ ++ p' :: p'' :: L₂ := by
        rw [hS_eq, List.eraseIdx_append_of_length_le le_rfl]
        simp [pre, post, L₁, L₂, B', hBi_eq, append_assoc]
      have hSstep_eq : S_step = L₁ ++ p' :: p_min :: p'' :: L₂ := by
        simp only [S_step, hBs'_split]
        simp [L₁, L₂, A', append_assoc]
      exact isImprovement_erase_and_insert hS pre post L₁ L₂ p' p_min p''
        hS_eq herase_eq hSstep_eq hp'_col hp''_col hord_le
  have hSstep_sched : IsSchedule P S_step := (isImprovement_iff.mp hstep_imp).1
  -- Split on whether `B'` became empty (`B' = []`) or remains nonempty (`B' ≠ []`)
  by_cases hB'_nil : B' = []
  · -- Case 1: `B'` vanished, so the block count strictly decreases after re-sorting
    let Bs_rem := Bs'.eraseIdx j
    have hj' : j < Bs'.length := hBs'_len ▸ hj
    have hsplit_j : Bs'.take j ++ Bs'[j] :: Bs'.drop (j + 1) = Bs' := by
      rw [← List.drop_eq_getElem_cons hj', List.take_append_drop]
    have herase_j : Bs_rem = Bs'.take j ++ Bs'.drop (j + 1) := by
      simp only [Bs_rem]
      conv_lhs => rw [← hsplit_j]
      rw [List.eraseIdx_append_of_length_le (by simp [length_take_of_le hj'.le])]
      simp [length_take_of_le hj'.le]
    have hrem_flat : Bs_rem.flatten = S_step := by
      simp only [S_step]
      conv_rhs => rw [← hsplit_j]
      rw [herase_j, hBs'_get_j hj', hB'_nil]
      simp
    have hrem_spec : ∀ B ∈ Bs_rem, B ≠ [] ∧ ∃ c', ∀ p ∈ B, p.color = c' := by
      intro B hB
      rw [herase_j, mem_append] at hB
      have hk_ex : ∃ (k : ℕ) (hk' : k < Bs'.length), k ≠ j ∧ B = Bs'[k] := by
        rcases hB with htake | hdrop
        · obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp htake
          simp only [length_take] at hk_lt
          exact ⟨k, by omega, by omega, getElem_take⟩
        · obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hdrop
          rw [length_drop] at hk_lt
          exact ⟨j + 1 + k, by omega, by omega, getElem_drop⟩
      obtain ⟨k, hk', hkj, rfl⟩ := hk_ex
      have hk : k < Bs.length := hBs'_len ▸ hk'
      by_cases hki : k = i
      · subst hki
        rw [hBs'_get_i hk']
        exact ⟨hA'_ne, c, hA'_col⟩
      · rw [hBs'_get_other k hk hk' hki hkj]
        exact ⟨hne_all Bs[k] (getElem_mem hk), hmono_all Bs[k] (getElem_mem hk)⟩
    have hS_ne : S ≠ [] := by
      intro hnil
      have hlen_zero : (blocks S).length = 0 := by rw [hnil, blocks_nil, length_nil]
      change i < (blocks S).length at hi
      omega
    have hSstep_ne : S_step ≠ [] := by
      intro hnil
      have hp := hSstep_sched.length_eq.trans hS.length_eq.symm
      rw [hnil, length_nil] at hp
      exact hS_ne (length_eq_zero_iff.mp hp.symm)
    have hcc_le : totalColorChange S_step ≤ Bs_rem.length - 1 := by
      rw [← hrem_flat]
      exact totalColorChange_flatten_le Bs_rem hrem_spec
    have hrem_len : Bs_rem.length = Bs.length - 1 := by
      simp [Bs_rem, length_eraseIdx_of_lt hj', hBs'_len]
    have htwo_le : 2 ≤ Bs.length := by omega
    have hstep_blocks_lt : (blocks S_step).length < Bs.length := by
      rw [blocks_length_eq_succ_totalColorChange hSstep_ne]
      omega
    obtain ⟨S_next, hSnext_imp, hSnext_col, hSnext_sort⟩ :=
      lemma_internal_ordering_block_b hSstep_sched
    have hSnext_sched : IsSchedule P S_next := (isImprovement_iff.mp hSnext_imp).1
    have hSnext_ne : S_next ≠ [] := by
      intro hnil
      have hp := (IsSchedule.length_eq hSnext_sched).trans (IsSchedule.length_eq hSstep_sched).symm
      rw [hnil, length_nil] at hp
      exact hSstep_ne (length_eq_zero_iff.mp hp.symm)
    have hnext_blocks_lt : (blocks S_next).length < (blocks S).length := by
      rw [blocks_length_eq_succ_totalColorChange hSnext_ne, hSnext_col,
        ← blocks_length_eq_succ_totalColorChange hSstep_ne]
      exact hstep_blocks_lt
    exact ⟨S_next, hstep_imp.trans hSnext_imp, hSnext_sort, Prod.Lex.left _ _ hnext_blocks_lt⟩
  · -- Case 2: `B' ≠ []`, so `blocks S_step = Bs'` and `coveringBlockCount` strictly decreases
    have hB'_sort : IsInternallySorted B' :=
      isInternallySorted_sublist hB'_nil hdist_j hB'_sub (hsort Bs[j] (getElem_mem hj))
    have hBs'_ne : ∀ B ∈ Bs', B ≠ [] := by
      intro B hB
      obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hB
      have hk : k < Bs.length := hBs'_len ▸ hk'
      by_cases hkj : k = j
      · subst hkj; rw [hBs'_get_j hk']; exact hB'_nil
      · by_cases hki : k = i
        · subst hki; rw [hBs'_get_i hk']; exact hA'_ne
        · rw [hBs'_get_other k hk hk' hki hkj]; exact hne_all Bs[k] (getElem_mem hk)
    have hBs'_mono : ∀ B ∈ Bs', ∃ c', ∀ p ∈ B, p.color = c' := by
      intro B hB
      obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hB
      have hk : k < Bs.length := hBs'_len ▸ hk'
      by_cases hkj : k = j
      · subst hkj
        rw [hBs'_get_j hk']
        exact ⟨c, fun p hp ↦ hcol_j p (hB'_sub.mem hp)⟩
      · by_cases hki : k = i
        · subst hki; rw [hBs'_get_i hk']; exact ⟨c, hA'_col⟩
        · rw [hBs'_get_other k hk hk' hki hkj]; exact hmono_all Bs[k] (getElem_mem hk)
    have hBs'_blockColor : ∀ (k : ℕ) (hk : k < Bs.length) (hk' : k < Bs'.length)
        (hne' : Bs'[k] ≠ []),
        blockColor Bs'[k] hne' = blockColor Bs[k] (hne_all Bs[k] (getElem_mem hk)) := by
      intro k hk hk' hne'
      by_cases hkj : k = j
      · subst hkj
        refine blockColor_eq_of_monochromatic hne' _ ?_ hcol_j
        intro p hp
        exact hcol_j p (hB'_sub.mem (hBs'_get_j hk' ▸ hp))
      · by_cases hki : k = i
        · subst hki
          refine blockColor_eq_of_monochromatic hne' _ ?_ hcol_i
          intro p hp
          have hpA' : p ∈ A' := by rwa [hBs'_get_i hk'] at hp
          exact hA'_col p hpA'
        · have heq := hBs'_get_other k hk hk' hki hkj
          congr 1
    have hBs'_chain : Bs'.IsChain
        (fun B₁ B₂ ↦ ∀ (h₁ : B₁ ≠ []) (h₂ : B₂ ≠ []), blockColor B₁ h₁ ≠ blockColor B₂ h₂) := by
      rw [List.isChain_iff_getElem]
      intro k hk1 h₁ h₂
      have hk : k < Bs.length := hBs'_len ▸ Nat.lt_of_succ_lt hk1
      have hk1_bs : k + 1 < Bs.length := hBs'_len ▸ hk1
      rw [hBs'_blockColor k hk (Nat.lt_of_succ_lt hk1) h₁,
        hBs'_blockColor (k + 1) hk1_bs hk1 h₂]
      exact (List.isChain_iff_getElem.mp hchain_all) k hk1_bs _ _
    have hblocks_step : blocks S_step = Bs' :=
      blocks_eq_of_flatten_eq Bs' hBs'_ne hBs'_mono hBs'_chain
    have hBs'_sort : ∀ B ∈ Bs', IsInternallySorted B := by
      intro B hB
      obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hB
      have hk : k < Bs.length := hBs'_len ▸ hk'
      by_cases hkj : k = j
      · subst hkj; rw [hBs'_get_j hk']; exact hB'_sort
      · by_cases hki : k = i
        · subst hki; rw [hBs'_get_i hk']; exact hA'_sort
        · rw [hBs'_get_other k hk hk' hki hkj]; exact hsort Bs[k] (getElem_mem hk)
    have hsub_cov : ∀ v (_hv : v < Bs.length) p, isCoveredBy Bs' v p → isCoveredBy Bs v p := by
      intro v hv p ⟨hv', _, hcol_v, hmin_v, hmax_v⟩
      refine ⟨hv, hne_all Bs[v] (getElem_mem hv), ?_, ?_, ?_⟩
      · intro q hq
        by_cases hvj : v = j
        · subst hvj
          have hhd_old : B'.head hB'_nil ∈ Bs[v] := hB'_sub.mem (head_mem hB'_nil)
          have hhd_new : B'.head hB'_nil ∈ Bs'[v] := by
            rw [hBs'_get_j hv']; exact head_mem hB'_nil
          exact (hcol_j q hq).trans ((hcol_j _ hhd_old).symm.trans (hcol_v _ hhd_new))
        · by_cases hvi : v = i
          · subst hvi
            have hhd_old : A'.head hA'_ne ∈ A' := head_mem hA'_ne
            have hhd_new : A'.head hA'_ne ∈ Bs'[v] := by
              rw [hBs'_get_i hv']; exact head_mem hA'_ne
            exact (hcol_i q hq).trans ((hA'_col _ hhd_old).symm.trans (hcol_v _ hhd_new))
          · exact hcol_v q (hBs'_get_other v hv hv' hvi hvj ▸ hq)
      · by_cases hvj : v = j
        · subst hvj
          have hle := blockMinTemp_le_of_sublist hB'_sub hB'_nil
          rw [hBs'_get_j hv'] at hmin_v
          exact hle.trans hmin_v
        · by_cases hvi : v = i
          · subst hvi
            rw [hBs'_get_i hv', hA'_min] at hmin_v
            exact hmin_v
          · rw [hBs'_get_other v hv hv' hvi hvj] at hmin_v
            exact hmin_v
      · by_cases hvj : v = j
        · subst hvj
          have hle := blockMaxTemp_le_of_sublist hB'_sub hB'_nil
          rw [hBs'_get_j hv'] at hmax_v
          exact hmax_v.trans hle
        · by_cases hvi : v = i
          · subst hvi
            rw [hBs'_get_i hv', hA'_max] at hmax_v
            exact hmax_v
          · rw [hBs'_get_other v hv hv' hvi hvj] at hmax_v
            exact hmax_v
    have hp_min_in_Bs' : p_min ∈ Bs'.flatten := by
      refine mem_flatten.mpr ⟨Bs'[i], getElem_mem (hBs'_len ▸ hi), ?_⟩
      rw [hBs'_get_i (hBs'_len ▸ hi)]
      simp [A']
    have hcov_old : isCoveredBy Bs j p_min := by
      refine ⟨hj, hne_j, ?_, ?_, ?_⟩
      · intro q hq
        exact (hcol_j q hq).trans hp_min_col.symm
      · exact hp_min_temp.ge
      · rw [hp_min_temp]
        exact blockMinTemp_le_blockMaxTemp hne_j
    have hcov_new : ¬ isCoveredBy Bs' j p_min := by
      rintro ⟨hj', _, _, hmin_le, _⟩
      rw [hBs'_get_j hj'] at hmin_le
      obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_blockMinTemp hB'_nil
      have hlt := hp_min_lt_rest q hq_mem
      linarith
    have hperm_flat : Bs'.flatten.Perm Bs.flatten := by
      rw [hflat]
      exact ((isSchedule_def P S_step).mp hSstep_sched).trans ((isSchedule_def P S).mp hS).symm
    have hcov_lt : coveringBlockCount Bs' < coveringBlockCount Bs :=
      coveringBlockCount_lt_of_step hBs'_len hperm_flat hsub_cov hj hp_min_in_Bs' hcov_old hcov_new
    refine ⟨S_step, hstep_imp, by rwa [hblocks_step], ?_⟩
    rw [hblocks_step]
    exact hBs'_len ▸ Prod.Lex.right _ hcov_lt

/-! ### Lemma 3.3: Eliminating Temperature Intersections Between Same-Colored Blocks -/

/-- **Lemma 3.3**: any schedule `S` of `P` can be improved to
a schedule `S'` whose maximal blocks are all internally sorted by process temperature and satisfy
`BlocksDisjointTemp (blocks S')` (no two distinct blocks of the same color intersect in process
temperature). -/
theorem lemma_no_intersection_blocks {α : Type*} [DecidableEq α]
    {P : Finset (Job α)} {S : List (Job α)} (hS : IsSchedule P S) :
    ∃ S', IsImprovement P S S' ∧
      (∀ B ∈ blocks S', IsInternallySorted B) ∧
      BlocksDisjointTemp (blocks S') := by
  obtain ⟨S₀, hS₀_imp, _, hS₀_sort⟩ := lemma_internal_ordering_block_b hS
  have hS₀_sched : IsSchedule P S₀ := (isImprovement_iff.mp hS₀_imp).1
  obtain ⟨S', hS'_imp, hS'_sort, hS'_disj⟩ :=
    WellFounded.induction
      (C := fun m ↦ ∀ (S_curr : List (Job α)),
        ((blocks S_curr).length, coveringBlockCount (blocks S_curr)) = m →
        IsSchedule P S_curr →
        (∀ B ∈ blocks S_curr, IsInternallySorted B) →
        ∃ S', IsImprovement P S_curr S' ∧
          (∀ B ∈ blocks S', IsInternallySorted B) ∧
          BlocksDisjointTemp (blocks S'))
      lex_nat_wf
      ((blocks S₀).length, coveringBlockCount (blocks S₀))
      (fun m ih S_curr hm hS_curr hsort_curr ↦ by
        by_cases hdisj : BlocksDisjointTemp (blocks S_curr)
        · exact ⟨S_curr, IsImprovement.refl hS_curr, hsort_curr, hdisj⟩
        · obtain ⟨S_next, hstep_imp, hsort_next, hlex⟩ :=
            exists_transfer_step hS_curr hsort_curr hdisj
          have hSnext_sched : IsSchedule P S_next := (isImprovement_iff.mp hstep_imp).1
          obtain ⟨S', hrec_imp, hsort', hdisj'⟩ :=
            ih _ (hm ▸ hlex) S_next rfl hSnext_sched hsort_next
          exact ⟨S', hstep_imp.trans hrec_imp, hsort', hdisj'⟩)
      S₀ rfl hS₀_sched hS₀_sort
  exact ⟨S', hS₀_imp.trans hS'_imp, hS'_sort, hS'_disj⟩

attribute [nolint defsWithUnderscore]
  BlocksDisjointTemp

end Papers.arxiv_2507_20611
