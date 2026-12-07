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

public import Papers.arxiv_2507_20611.Basic

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximal Monochromatic Blocks and Internal Block Sorting

Formalization of the block decomposition (`problem_formulation.tex`),
Lemma 3.2 (`theoretical_results.tex`), and the four-point
block re-orientation corollary (`theoretical_results.tex`, lines 118–130) from Leib, Heller, and
Kühn (`arXiv:2507.20611v2`).

## Main declarations

- `blocks`: unique decomposition of a job sequence `S` into maximal consecutive monochromatic
  blocks `B₁, ..., B_{k+1}`, with `blocks_flatten`, `blocks_mem_ne_nil`,
  `blocks_mem_monochromatic`, `blocks_isChain_color_ne`,
  `blocks_length_eq_succ_totalColorChange`, and `blocks_eq_of_flatten_eq`.
- `blockMinTemp`, `blockMaxTemp`: minimal and maximal process temperature `t_{\min}(B)` and
  `t_{\max}(B)` within a nonempty block `B`.
- `IsInternallySortedInc`, `IsInternallySortedDec`, `IsInternallySorted`, `sortBlockAsc`,
  `sortBlockDesc`: increasing (`\overrightarrow{B}`) and decreasing (`\overleftarrow{B}`)
  internal temperature sortings of a block.
- `lemma_internal_ordering_block_a`, `lemma_internal_ordering_block_a_eq`: Lemma 3.2(a) lower
  bound `t_{\max}(B) - t_{\min}(B) ≤ T(B)` with equality when `B` is internally sorted.
- `lemma_internal_ordering_block_b`: Lemma 3.2(b) improvement of any schedule `S` to a schedule
  `S'` whose blocks are all internally sorted.
- `totalTempChange_orient_middle_inc`, `totalTempChange_orient_middle_dec`: re-orienting a middle
  block increasingly or decreasingly using Appendix Lemma 1 (`helper_four_point_ineq`).

## Source correspondence

- `problem_formulation.tex`: `blocks`, `blockMinTemp`, `blockMaxTemp`,
  `sortBlockAsc`, `sortBlockDesc`.
- `theoretical_results.tex`: `IsInternallySortedInc`,
  `IsInternallySortedDec`, `IsInternallySorted`, `lemma_internal_ordering_block_a`,
  `lemma_internal_ordering_block_a_eq`, `lemma_internal_ordering_block_b`,
  `totalTempChange_orient_middle_inc`, `totalTempChange_orient_middle_dec`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_20611

open List

/-! ### Maximal Monochromatic Block Decomposition -/

/-- Auxiliary accumulator splitting a job list into maximal consecutive runs of equal color. -/
def blocksAux {α : Type*} [DecidableEq α] (c : α) (acc : List (Job α)) :
    List (Job α) → List (List (Job α))
  | [] => [acc.reverse]
  | p :: rest =>
    if p.color = c then
      blocksAux c (p :: acc) rest
    else
      acc.reverse :: blocksAux p.color [p] rest

/-- Partition of a job sequence into maximal consecutive monochromatic blocks `B₁, ..., B_{k+1}`. -/
def blocks {α : Type*} [DecidableEq α] : List (Job α) → List (List (Job α))
  | [] => []
  | p :: rest => blocksAux p.color [p] rest

@[simp, grind =] lemma blocks_nil {α : Type*} [DecidableEq α] :
    blocks ([] : List (Job α)) = [] := by rfl

lemma blocksAux_ne_nil {α : Type*} [DecidableEq α] (c : α) (acc : List (Job α)) :
    ∀ (rest : List (Job α)), blocksAux c acc rest ≠ []
  | [] => by simp [blocksAux]
  | p :: rest => by
    unfold blocksAux
    split
    · exact blocksAux_ne_nil c (p :: acc) rest
    · simp

lemma blocks_ne_nil_of_ne_nil {α : Type*} [DecidableEq α] {S : List (Job α)} (hS : S ≠ []) :
    blocks S ≠ [] := by
  cases S with
  | nil => contradiction
  | cons p rest => exact blocksAux_ne_nil p.color [p] rest

lemma blocksAux_flatten {α : Type*} [DecidableEq α] (c : α) (acc : List (Job α)) :
    ∀ (rest : List (Job α)), (blocksAux c acc rest).flatten = acc.reverse ++ rest
  | [] => by simp [blocksAux]
  | p :: rest => by
    unfold blocksAux
    split
    · rw [blocksAux_flatten c (p :: acc) rest, reverse_cons, append_assoc, singleton_append]
    · simp only [flatten_cons, blocksAux_flatten p.color [p] rest, reverse_singleton,
        singleton_append]

/-- Concatenating all maximal blocks recovers the original schedule `S`. -/
@[simp] theorem blocks_flatten {α : Type*} [DecidableEq α] :
    ∀ (S : List (Job α)), (blocks S).flatten = S
  | [] => by rfl
  | p :: rest => by simp [blocks, blocksAux_flatten]

/-- Every block produced by `blocks` is nonempty and monochromatic of the given color. -/
lemma blocksAux_mem_spec {α : Type*} [DecidableEq α] (c : α) (acc : List (Job α))
    (hacc_ne : acc ≠ []) (hacc_col : ∀ p ∈ acc, p.color = c) :
    ∀ (rest : List (Job α)) {B : List (Job α)}, B ∈ blocksAux c acc rest →
      B ≠ [] ∧ ∃ c', ∀ p ∈ B, p.color = c'
  | [], B, hB => by
    simp only [blocksAux, mem_singleton] at hB
    subst hB
    exact ⟨by simpa using hacc_ne, c, fun p hp ↦ hacc_col p (mem_reverse.mp hp)⟩
  | p :: rest, B, hB => by
    unfold blocksAux at hB
    split at hB
    · next hpc =>
      refine blocksAux_mem_spec c (p :: acc) (cons_ne_nil _ _) (fun q hq ↦ ?_) rest hB
      rcases mem_cons.mp hq with rfl | hq'
      · exact hpc
      · exact hacc_col q hq'
    · simp only [mem_cons] at hB
      rcases hB with rfl | hB'
      · exact ⟨by simpa using hacc_ne, c, fun q hq ↦ hacc_col q (mem_reverse.mp hq)⟩
      · exact blocksAux_mem_spec p.color [p] (cons_ne_nil _ _)
          (fun q hq ↦ by simp only [mem_singleton] at hq; subst hq; rfl) rest hB'

/-- Every block in `blocks S` is nonempty. -/
theorem blocks_mem_ne_nil {α : Type*} [DecidableEq α] {S : List (Job α)}
    {B : List (Job α)} (hB : B ∈ blocks S) : B ≠ [] := by
  cases S with
  | nil => simp at hB
  | cons p rest =>
    exact (blocksAux_mem_spec p.color [p] (cons_ne_nil _ _)
      (fun q hq ↦ by simp only [mem_singleton] at hq; subst hq; rfl) rest hB).1

/-- Every block in `blocks S` consists of jobs of a single color. -/
theorem blocks_mem_monochromatic {α : Type*} [DecidableEq α] {S : List (Job α)}
    {B : List (Job α)} (hB : B ∈ blocks S) : ∃ c, ∀ p ∈ B, p.color = c := by
  cases S with
  | nil => simp at hB
  | cons p rest =>
    exact (blocksAux_mem_spec p.color [p] (cons_ne_nil _ _)
      (fun q hq ↦ by simp only [mem_singleton] at hq; subst hq; rfl) rest hB).2

/-- The color of a nonempty block `B`, defined as the color of its first job. -/
def blockColor {α : Type*} (B : List (Job α)) (hB : B ≠ []) : α :=
  (B.head hB).color

@[simp, grind =] lemma blockColor_apply {α : Type*} (B : List (Job α)) (hB : B ≠ []) :
    blockColor B hB = (B.head hB).color := by rfl

lemma blocksAux_head_color {α : Type*} [DecidableEq α] (c : α) (acc : List (Job α))
    (hacc_ne : acc ≠ []) (hacc_col : ∀ p ∈ acc, p.color = c) :
    ∀ (rest : List (Job α)),
      (((blocksAux c acc rest).head (blocksAux_ne_nil c acc rest)).head
        (blocksAux_mem_spec c acc hacc_ne hacc_col rest
          (head_mem (blocksAux_ne_nil c acc rest))).1).color =
        (acc.reverse.head (by simpa using hacc_ne)).color
  | [] => rfl
  | p :: rest => by
    unfold blocksAux
    split
    · next hpc =>
      rw [blocksAux_head_color c (p :: acc) (cons_ne_nil _ _) (fun q hq ↦ by
        rcases mem_cons.mp hq with rfl | hq'
        · exact hpc
        · exact hacc_col q hq') rest]
      have h1 : ((p :: acc).reverse.head (by simp)).color = c := by
        have hmem := head_mem (by simp : (p :: acc).reverse ≠ [])
        rcases mem_cons.mp (mem_reverse.mp hmem) with heq | hq'
        · rw [heq]; exact hpc
        · exact hacc_col _ hq'
      have h2 : (acc.reverse.head (by simpa using hacc_ne)).color = c :=
        hacc_col _ (mem_reverse.mp (head_mem _))
      rw [h1, h2]
    · rfl

lemma blocksAux_chain_color_ne {α : Type*} [DecidableEq α] (c : α) (acc : List (Job α))
    (_hacc_ne : acc ≠ []) (hacc_col : ∀ p ∈ acc, p.color = c) :
    ∀ (rest : List (Job α)),
      (blocksAux c acc rest).IsChain
        (fun B₁ B₂ ↦ ∀ (h₁ : B₁ ≠ []) (h₂ : B₂ ≠ []), blockColor B₁ h₁ ≠ blockColor B₂ h₂)
  | [] => by simp [blocksAux]
  | p :: rest => by
    unfold blocksAux
    split
    · next hpc =>
      refine blocksAux_chain_color_ne c (p :: acc) (cons_ne_nil _ _) (fun q hq ↦ ?_) rest
      rcases mem_cons.mp hq with rfl | hq'
      · exact hpc
      · exact hacc_col q hq'
    · next hpc =>
      have htail := blocksAux_chain_color_ne p.color [p] (cons_ne_nil _ _)
        (fun q hq ↦ by simp only [mem_singleton] at hq; subst hq; rfl) rest
      cases hlist : blocksAux p.color [p] rest with
      | nil => exact absurd hlist (blocksAux_ne_nil _ _ _)
      | cons B₂ tl =>
        rw [hlist] at htail
        refine List.IsChain.cons_cons (fun h₁ h₂ ↦ ?_) htail
        have hc₁ : blockColor acc.reverse h₁ = c :=
          hacc_col _ (mem_reverse.mp (head_mem _))
        have hc₂ : blockColor B₂ h₂ = p.color := by
          have hh := blocksAux_head_color p.color [p] (cons_ne_nil _ _)
            (fun q hq ↦ by simp only [mem_singleton] at hq; subst hq; rfl) rest
          simp only [hlist, head_cons] at hh
          exact hh
        rw [hc₁, hc₂]
        exact Ne.symm hpc

/-- Consecutive blocks in `blocks S` have strictly distinct colors. -/
theorem blocks_isChain_color_ne {α : Type*} [DecidableEq α] (S : List (Job α)) :
    (blocks S).IsChain
      (fun B₁ B₂ ↦ ∀ (h₁ : B₁ ≠ []) (h₂ : B₂ ≠ []), blockColor B₁ h₁ ≠ blockColor B₂ h₂) := by
  cases S with
  | nil => simp
  | cons p rest =>
    exact blocksAux_chain_color_ne p.color [p] (cons_ne_nil _ _)
      (fun q hq ↦ by simp only [mem_singleton] at hq; subst hq; rfl) rest

private lemma totalColorChange_eq_zero_of_monochromatic {α : Type*} [DecidableEq α] (c : α) :
    ∀ (L : List (Job α)), (∀ p ∈ L, p.color = c) → totalColorChange L = 0
  | [], _ => totalColorChange_nil
  | [_], _ => totalColorChange_singleton _
  | x :: y :: rest, hcol => by
    have hx : x.color = c := hcol x mem_cons_self
    have hy : y.color = c := hcol y (mem_cons_of_mem _ mem_cons_self)
    rw [totalColorChange_cons_cons]
    split_ifs with hxy
    · rw [zero_add]
      exact totalColorChange_eq_zero_of_monochromatic c (y :: rest)
        (fun q hq ↦ hcol q (mem_cons_of_mem _ hq))
    · exact absurd (hx.trans hy.symm) hxy

lemma blocksAux_length_eq {α : Type*} [DecidableEq α] (c : α) (acc : List (Job α))
    (hacc_ne : acc ≠ []) (hacc_col : ∀ p ∈ acc, p.color = c) :
    ∀ (rest : List (Job α)),
      (blocksAux c acc rest).length = totalColorChange (acc.reverse ++ rest) + 1
  | [] => by
    have hmono : totalColorChange acc.reverse = 0 :=
      totalColorChange_eq_zero_of_monochromatic c acc.reverse
        (fun p hp ↦ hacc_col p (mem_reverse.mp hp))
    simp [blocksAux, hmono]
  | p :: rest => by
    unfold blocksAux
    split
    · next hpc =>
      rw [blocksAux_length_eq c (p :: acc) (cons_ne_nil _ _) (fun q hq ↦ by
        rcases mem_cons.mp hq with rfl | hq'
        · exact hpc
        · exact hacc_col q hq') rest]
      simp [reverse_cons, append_assoc]
    · next hpc =>
      have ih := blocksAux_length_eq p.color [p] (cons_ne_nil _ _)
        (fun q hq ↦ by simp only [mem_singleton] at hq; subst hq; rfl) rest
      have hrev_ne : acc.reverse ≠ [] := by simpa using hacc_ne
      have hlast : acc.reverse.getLast hrev_ne = acc.head hacc_ne := by
        simp [getLast_reverse]
      have hhead_col : (acc.head hacc_ne).color = c := hacc_col _ (head_mem _)
      have hcc : totalColorChange (acc.reverse ++ p :: rest) =
          totalColorChange acc.reverse + 1 + totalColorChange (p :: rest) := by
        rw [totalColorChange_append, colorJunctionCost_eq_of_ne_nil hrev_ne (cons_ne_nil p rest),
          head_cons, hlast, hhead_col]
        split_ifs with hcp
        · exact absurd hcp (Ne.symm hpc)
        · rfl
      have hmono : totalColorChange acc.reverse = 0 :=
        totalColorChange_eq_zero_of_monochromatic c acc.reverse
          (fun q hq ↦ hacc_col q (mem_reverse.mp hq))
      have hih : (blocksAux p.color [p] rest).length = totalColorChange (p :: rest) + 1 := by
        simpa using ih
      simp only [length_cons, hih, hcc, hmono]
      omega

/-- A nonempty schedule `S` with `k` color changes decomposes into `k + 1` maximal blocks. -/
theorem blocks_length_eq_succ_totalColorChange {α : Type*} [DecidableEq α]
    {S : List (Job α)} (hS : S ≠ []) :
    (blocks S).length = totalColorChange S + 1 := by
  cases S with
  | nil => contradiction
  | cons p rest =>
    have h := blocksAux_length_eq p.color [p] (cons_ne_nil _ _)
      (fun q hq ↦ by simp only [mem_singleton] at hq; subst hq; rfl) rest
    simpa [blocks] using h

private lemma blocksAux_append_monochromatic {α : Type*} [DecidableEq α] (c : α) :
    ∀ (xs acc tail : List (Job α)), (∀ p ∈ xs, p.color = c) →
      blocksAux c acc (xs ++ tail) = blocksAux c (xs.reverse ++ acc) tail
  | [], acc, tail, _ => rfl
  | x :: xs, acc, tail, hcol => by
    have hx : x.color = c := hcol x mem_cons_self
    change blocksAux c acc (x :: (xs ++ tail)) = _
    unfold blocksAux
    split_ifs
    rw [blocksAux_append_monochromatic c xs (x :: acc) tail
      (fun p hp ↦ hcol p (mem_cons_of_mem _ hp))]
    cases tail <;> simp [blocksAux]

private lemma blocksAux_flatten_eq {α : Type*} [DecidableEq α] :
    ∀ (rest : List (List (Job α))) (c : α) (acc : List (Job α)),
      acc ≠ [] → (∀ p ∈ acc, p.color = c) →
      (∀ B ∈ rest, B ≠ [] ∧ ∃ c', ∀ p ∈ B, p.color = c') →
      (acc.reverse :: rest).IsChain
        (fun B₁ B₂ ↦ ∀ (h₁ : B₁ ≠ []) (h₂ : B₂ ≠ []), blockColor B₁ h₁ ≠ blockColor B₂ h₂) →
      blocksAux c acc rest.flatten = acc.reverse :: rest
  | [], c, acc, _, _, _, _ => by simp [blocksAux]
  | B :: rest, c, acc, hacc_ne, hacc_col, hspec, hchain => by
    obtain ⟨hB_ne, c', hc'⟩ := hspec B mem_cons_self
    cases hchain with
    | cons_cons hrel hchain_rest =>
      cases B with
      | nil => contradiction
      | cons p xs =>
        have hp_col : p.color = c' := hc' p mem_cons_self
        have hrev_ne : acc.reverse ≠ [] := by simpa using hacc_ne
        have hne_col : c ≠ p.color := by
          have h1 := hrel hrev_ne (cons_ne_nil p xs)
          have hc1 : blockColor acc.reverse hrev_ne = c :=
            hacc_col _ (mem_reverse.mp (head_mem _))
          have hc2 : blockColor (p :: xs) (cons_ne_nil p xs) = p.color := rfl
          rw [hc1, hc2] at h1
          exact h1
        change blocksAux c acc (p :: (xs ++ rest.flatten)) = _
        unfold blocksAux
        split_ifs with hpc
        · exact absurd hpc (Ne.symm hne_col)
        · congr 1
          rw [blocksAux_append_monochromatic p.color xs [p] rest.flatten
            (fun q hq ↦ (hc' q (mem_cons_of_mem _ hq)).trans hp_col.symm)]
          have hacc'_ne : xs.reverse ++ [p] ≠ [] := by simp
          have hacc'_rev : (xs.reverse ++ [p]).reverse = p :: xs := by simp
          have hacc'_col : ∀ q ∈ xs.reverse ++ [p], q.color = p.color := by
            intro q hq
            rcases mem_append.mp hq with h1 | h2
            · exact (hc' q (mem_cons_of_mem _ (mem_reverse.mp h1))).trans hp_col.symm
            · simp only [mem_singleton] at h2; subst h2; rfl
          have hrec := blocksAux_flatten_eq rest p.color (xs.reverse ++ [p]) hacc'_ne hacc'_col
            (fun B' hB' ↦ hspec B' (mem_cons_of_mem _ hB'))
            (by simpa [hacc'_rev] using hchain_rest)
          simpa [hacc'_rev] using hrec

/-- Any list `Bs` of nonempty monochromatic blocks whose adjacent blocks have distinct colors is
recovered as `blocks Bs.flatten = Bs`. -/
theorem blocks_eq_of_flatten_eq {α : Type*} [DecidableEq α] (Bs : List (List (Job α)))
    (hne : ∀ B ∈ Bs, B ≠ [])
    (hmono : ∀ B ∈ Bs, ∃ c, ∀ p ∈ B, p.color = c)
    (hchain : Bs.IsChain
      (fun B₁ B₂ ↦ ∀ (h₁ : B₁ ≠ []) (h₂ : B₂ ≠ []), blockColor B₁ h₁ ≠ blockColor B₂ h₂)) :
    blocks Bs.flatten = Bs := by
  cases Bs with
  | nil => exact blocks_nil
  | cons B rest =>
    have hB_ne : B ≠ [] := hne B mem_cons_self
    obtain ⟨c, hc⟩ := hmono B mem_cons_self
    cases B with
    | nil => contradiction
    | cons p xs =>
      have hp_col : p.color = c := hc p mem_cons_self
      have hflat : ((p :: xs) :: rest).flatten = p :: (xs ++ rest.flatten) := rfl
      rw [hflat, blocks, blocksAux_append_monochromatic p.color xs [p] rest.flatten
        (fun q hq ↦ (hc q (mem_cons_of_mem _ hq)).trans hp_col.symm)]
      have hacc_ne : xs.reverse ++ [p] ≠ [] := by simp
      have hacc_rev : (xs.reverse ++ [p]).reverse = p :: xs := by simp
      have hacc_col : ∀ q ∈ xs.reverse ++ [p], q.color = p.color := by
        intro q hq
        rcases mem_append.mp hq with h1 | h2
        · exact (hc q (mem_cons_of_mem _ (mem_reverse.mp h1))).trans hp_col.symm
        · simp only [mem_singleton] at h2; subst h2; rfl
      have hrec := blocksAux_flatten_eq rest p.color (xs.reverse ++ [p]) hacc_ne hacc_col
        (fun B' hB' ↦ ⟨hne B' (mem_cons_of_mem _ hB'), hmono B' (mem_cons_of_mem _ hB')⟩)
        (by simpa [hacc_rev] using hchain)
      simpa [hacc_rev] using hrec

/-- Total temperature change of a list of nonempty blocks (sum of intra-block changes plus
inter-block junction costs). -/
def blocksTempChange {α : Type*} : List (List (Job α)) → ℝ
  | [] => 0
  | [B] => totalTempChange B
  | B₁ :: B₂ :: rest =>
    totalTempChange B₁ + tempJunctionCost B₁ B₂ + blocksTempChange (B₂ :: rest)

@[simp] lemma blocksTempChange_nil {α : Type*} :
    blocksTempChange ([] : List (List (Job α))) = 0 := by rfl

@[simp] lemma blocksTempChange_singleton {α : Type*} (B : List (Job α)) :
    blocksTempChange [B] = totalTempChange B := by rfl

@[simp] lemma blocksTempChange_cons_cons {α : Type*} (B₁ B₂ : List (Job α))
    (rest : List (List (Job α))) :
    blocksTempChange (B₁ :: B₂ :: rest) =
      totalTempChange B₁ + tempJunctionCost B₁ B₂ + blocksTempChange (B₂ :: rest) := by rfl

/-- When all blocks are nonempty, `totalTempChange Bs.flatten = blocksTempChange Bs`. -/
theorem totalTempChange_flatten_eq_blocksTempChange {α : Type*} :
    ∀ (Bs : List (List (Job α))), (∀ B ∈ Bs, B ≠ []) →
      totalTempChange Bs.flatten = blocksTempChange Bs
  | [], _ => totalTempChange_nil
  | [B], _ => by simp
  | B₁ :: B₂ :: rest, hne => by
    have hB₁ : B₁ ≠ [] := hne B₁ mem_cons_self
    have hB₂ : B₂ ≠ [] := hne B₂ (mem_cons_of_mem _ mem_cons_self)
    have hrest_ne : (B₂ :: rest).flatten ≠ [] := by simp [hB₂]
    have hj : tempJunctionCost B₁ (B₂ :: rest).flatten = tempJunctionCost B₁ B₂ := by
      rw [tempJunctionCost_eq_of_ne_nil hB₁ hrest_ne, tempJunctionCost_eq_of_ne_nil hB₁ hB₂]
      cases B₂ with
      | nil => contradiction
      | cons x xs => rfl
    rw [flatten_cons, totalTempChange_append, hj,
      totalTempChange_flatten_eq_blocksTempChange (B₂ :: rest)
        (fun B hB ↦ hne B (mem_cons_of_mem _ hB)),
      blocksTempChange_cons_cons]

/-- If `Bs` is a list of nonempty monochromatic blocks, then `totalColorChange Bs.flatten` is at
most `Bs.length - 1`. -/
theorem totalColorChange_flatten_le {α : Type*} [DecidableEq α] :
    ∀ (Bs : List (List (Job α))),
      (∀ B ∈ Bs, B ≠ [] ∧ ∃ c, ∀ p ∈ B, p.color = c) →
      totalColorChange Bs.flatten ≤ Bs.length - 1
  | [], _ => by simp
  | [B], hB => by
    obtain ⟨_, c, hc⟩ := hB B mem_cons_self
    simp [totalColorChange_eq_zero_of_monochromatic c B hc]
  | B₁ :: B₂ :: rest, hB => by
    obtain ⟨hB₁, c₁, hc₁⟩ := hB B₁ mem_cons_self
    have hzero : totalColorChange B₁ = 0 :=
      totalColorChange_eq_zero_of_monochromatic c₁ B₁ hc₁
    have ih := totalColorChange_flatten_le (B₂ :: rest)
      (fun B hmem ↦ hB B (mem_cons_of_mem _ hmem))
    rw [flatten_cons, totalColorChange_append, hzero, zero_add]
    have hrest_ne : (B₂ :: rest).flatten ≠ [] := by
      obtain ⟨hB₂, _⟩ := hB B₂ (mem_cons_of_mem _ mem_cons_self)
      simp [hB₂]
    have hj_le : colorJunctionCost B₁ (B₂ :: rest).flatten ≤ 1 := by
      rw [colorJunctionCost_eq_of_ne_nil hB₁ hrest_ne]
      split <;> omega
    simp only [length_cons, Nat.add_sub_cancel] at ih ⊢
    omega

/-! ### Minimal and Maximal Process Temperatures in a Block -/

/-- Minimal process temperature `t_{\min}(B)` of a block (`0` on the empty list). -/
def blockMinTemp {α : Type*} : List (Job α) → ℝ
  | [] => 0
  | [p] => p.temp
  | p :: q :: rest => min p.temp (blockMinTemp (q :: rest))

/-- Maximal process temperature `t_{\max}(B)` of a block (`0` on the empty list). -/
def blockMaxTemp {α : Type*} : List (Job α) → ℝ
  | [] => 0
  | [p] => p.temp
  | p :: q :: rest => max p.temp (blockMaxTemp (q :: rest))

@[simp] lemma blockMinTemp_singleton {α : Type*} (p : Job α) :
    blockMinTemp [p] = p.temp := by rfl

@[simp] lemma blockMaxTemp_singleton {α : Type*} (p : Job α) :
    blockMaxTemp [p] = p.temp := by rfl

@[simp] lemma blockMinTemp_cons_cons {α : Type*} (p q : Job α) (rest : List (Job α)) :
    blockMinTemp (p :: q :: rest) = min p.temp (blockMinTemp (q :: rest)) := by rfl

@[simp] lemma blockMaxTemp_cons_cons {α : Type*} (p q : Job α) (rest : List (Job α)) :
    blockMaxTemp (p :: q :: rest) = max p.temp (blockMaxTemp (q :: rest)) := by rfl

theorem blockMinTemp_le_of_mem {α : Type*} :
    ∀ {B : List (Job α)} {p : Job α}, p ∈ B → blockMinTemp B ≤ p.temp
  | [], _, hp => by simp at hp
  | [x], p, hp => by simp only [mem_singleton] at hp; subst hp; exact le_rfl
  | x :: y :: rest, p, hp => by
    rw [blockMinTemp_cons_cons]
    rcases mem_cons.mp hp with rfl | hp'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (blockMinTemp_le_of_mem hp')

theorem le_blockMaxTemp_of_mem {α : Type*} :
    ∀ {B : List (Job α)} {p : Job α}, p ∈ B → p.temp ≤ blockMaxTemp B
  | [], _, hp => by simp at hp
  | [x], p, hp => by simp only [mem_singleton] at hp; subst hp; exact le_rfl
  | x :: y :: rest, p, hp => by
    rw [blockMaxTemp_cons_cons]
    rcases mem_cons.mp hp with rfl | hp'
    · exact le_max_left _ _
    · exact (le_blockMaxTemp_of_mem hp').trans (le_max_right _ _)

theorem exists_mem_blockMinTemp {α : Type*} :
    ∀ {B : List (Job α)}, B ≠ [] → ∃ p ∈ B, p.temp = blockMinTemp B
  | [], hB => absurd rfl hB
  | [x], _ => ⟨x, mem_singleton_self x, rfl⟩
  | x :: y :: rest, _ => by
    obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_blockMinTemp (cons_ne_nil y rest)
    rcases le_total x.temp (blockMinTemp (y :: rest)) with hle | hle
    · refine ⟨x, mem_cons_self, ?_⟩
      rw [blockMinTemp_cons_cons, min_eq_left hle]
    · refine ⟨q, mem_cons_of_mem _ hq_mem, ?_⟩
      rw [blockMinTemp_cons_cons, min_eq_right hle, hq_eq]

theorem exists_mem_blockMaxTemp {α : Type*} :
    ∀ {B : List (Job α)}, B ≠ [] → ∃ p ∈ B, p.temp = blockMaxTemp B
  | [], hB => absurd rfl hB
  | [x], _ => ⟨x, mem_singleton_self x, rfl⟩
  | x :: y :: rest, _ => by
    obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_blockMaxTemp (cons_ne_nil y rest)
    rcases le_total x.temp (blockMaxTemp (y :: rest)) with hle | hle
    · refine ⟨q, mem_cons_of_mem _ hq_mem, ?_⟩
      rw [blockMaxTemp_cons_cons, max_eq_right hle, hq_eq]
    · refine ⟨x, mem_cons_self, ?_⟩
      rw [blockMaxTemp_cons_cons, max_eq_left hle]

theorem blockMinTemp_le_blockMaxTemp {α : Type*} {B : List (Job α)} (hB : B ≠ []) :
    blockMinTemp B ≤ blockMaxTemp B := by
  obtain ⟨p, hp, hpeq⟩ := exists_mem_blockMinTemp hB
  rw [← hpeq]
  exact le_blockMaxTemp_of_mem hp

theorem blockMinTemp_eq_of_perm {α : Type*} {B₁ B₂ : List (Job α)} (hp : B₁.Perm B₂) :
    blockMinTemp B₁ = blockMinTemp B₂ := by
  cases B₁ with
  | nil => rw [hp.nil_eq]
  | cons x xs =>
    have hB₂ : B₂ ≠ [] := fun h ↦ by
      rw [h] at hp
      exact absurd hp.symm.nil_eq (cons_ne_nil x xs).symm
    obtain ⟨p₁, hp₁_mem, hp₁_eq⟩ := exists_mem_blockMinTemp (cons_ne_nil x xs)
    obtain ⟨p₂, hp₂_mem, hp₂_eq⟩ := exists_mem_blockMinTemp hB₂
    have h₁ : blockMinTemp B₂ ≤ blockMinTemp (x :: xs) :=
      hp₁_eq ▸ blockMinTemp_le_of_mem (hp.mem_iff.mp hp₁_mem)
    have h₂ : blockMinTemp (x :: xs) ≤ blockMinTemp B₂ :=
      hp₂_eq ▸ blockMinTemp_le_of_mem (hp.mem_iff.mpr hp₂_mem)
    exact le_antisymm h₂ h₁

theorem blockMaxTemp_eq_of_perm {α : Type*} {B₁ B₂ : List (Job α)} (hp : B₁.Perm B₂) :
    blockMaxTemp B₁ = blockMaxTemp B₂ := by
  cases B₁ with
  | nil => rw [hp.nil_eq]
  | cons x xs =>
    have hB₂ : B₂ ≠ [] := fun h ↦ by
      rw [h] at hp
      exact absurd hp.symm.nil_eq (cons_ne_nil x xs).symm
    obtain ⟨p₁, hp₁_mem, hp₁_eq⟩ := exists_mem_blockMaxTemp (cons_ne_nil x xs)
    obtain ⟨p₂, hp₂_mem, hp₂_eq⟩ := exists_mem_blockMaxTemp hB₂
    have h₁ : blockMaxTemp (x :: xs) ≤ blockMaxTemp B₂ :=
      hp₁_eq ▸ le_blockMaxTemp_of_mem (hp.mem_iff.mp hp₁_mem)
    have h₂ : blockMaxTemp B₂ ≤ blockMaxTemp (x :: xs) :=
      hp₂_eq ▸ le_blockMaxTemp_of_mem (hp.mem_iff.mpr hp₂_mem)
    exact le_antisymm h₁ h₂

/-! ### Internal Block Sorting (`\overrightarrow{B}` and `\overleftarrow{B}`) -/

/-- A block is internally sorted in strictly increasing order of process temperature. -/
def IsInternallySortedInc {α : Type*} (B : List (Job α)) : Prop :=
  B.Pairwise (fun p q ↦ p.temp < q.temp)

lemma isInternallySortedInc_def {α : Type*} (B : List (Job α)) :
    IsInternallySortedInc B = B.Pairwise (fun p q ↦ p.temp < q.temp) := by rfl

@[simp, grind =] lemma isInternallySortedInc_iff {α : Type*} {B : List (Job α)} :
    IsInternallySortedInc B ↔ B.Pairwise (fun p q ↦ p.temp < q.temp) := by exact Iff.rfl

/-- A block is internally sorted in strictly decreasing order of process temperature. -/
def IsInternallySortedDec {α : Type*} (B : List (Job α)) : Prop :=
  B.Pairwise (fun p q ↦ q.temp < p.temp)

lemma isInternallySortedDec_def {α : Type*} (B : List (Job α)) :
    IsInternallySortedDec B = B.Pairwise (fun p q ↦ q.temp < p.temp) := by rfl

@[simp, grind =] lemma isInternallySortedDec_iff {α : Type*} {B : List (Job α)} :
    IsInternallySortedDec B ↔ B.Pairwise (fun p q ↦ q.temp < p.temp) := by exact Iff.rfl

/-- A block is internally sorted by process temperature (either strictly increasing or strictly
decreasing). -/
def IsInternallySorted {α : Type*} (B : List (Job α)) : Prop :=
  IsInternallySortedInc B ∨ IsInternallySortedDec B

lemma isInternallySorted_def {α : Type*} (B : List (Job α)) :
    IsInternallySorted B = (IsInternallySortedInc B ∨ IsInternallySortedDec B) := by rfl

@[grind =] lemma isInternallySorted_iff {α : Type*} {B : List (Job α)} :
    IsInternallySorted B ↔ IsInternallySortedInc B ∨ IsInternallySortedDec B := by exact Iff.rfl

/-- The block `B` sorted in increasing order of process temperature (`\overrightarrow{B}`). -/
noncomputable def sortBlockAsc {α : Type*} (B : List (Job α)) : List (Job α) := by
  classical exact B.mergeSort (fun p q ↦ decide (p.temp ≤ q.temp))

/-- The block `B` sorted in decreasing order of process temperature (`\overleftarrow{B}`). -/
noncomputable def sortBlockDesc {α : Type*} (B : List (Job α)) : List (Job α) := by
  classical exact B.mergeSort (fun p q ↦ decide (q.temp ≤ p.temp))

theorem sortBlockAsc_perm {α : Type*} (B : List (Job α)) :
    (sortBlockAsc B).Perm B := by
  classical exact mergeSort_perm B _

theorem sortBlockDesc_perm {α : Type*} (B : List (Job α)) :
    (sortBlockDesc B).Perm B := by
  classical exact mergeSort_perm B _

theorem isInternallySortedInc_sortBlockAsc {α : Type*} {B : List (Job α)}
    (hdist : B.Pairwise (fun p q ↦ p.temp ≠ q.temp)) :
    IsInternallySortedInc (sortBlockAsc B) := by
  classical
  have hle : (sortBlockAsc B).Pairwise (fun p q ↦ p.temp ≤ q.temp) := by
    have hms := pairwise_mergeSort (le := fun p q : Job α ↦ decide (p.temp ≤ q.temp))
      (fun a b c hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc)
      (fun a b ↦ by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total a.temp b.temp) B
    exact hms.imp (fun h ↦ decide_eq_true_eq.mp h)
  have hdist' : (sortBlockAsc B).Pairwise (fun p q ↦ p.temp ≠ q.temp) :=
    (sortBlockAsc_perm B).pairwise_iff (fun {_ _} h ↦ h.symm) |>.mpr hdist
  exact (hle.and hdist').imp (fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2)

theorem isInternallySortedDec_sortBlockDesc {α : Type*} {B : List (Job α)}
    (hdist : B.Pairwise (fun p q ↦ p.temp ≠ q.temp)) :
    IsInternallySortedDec (sortBlockDesc B) := by
  classical
  have hge : (sortBlockDesc B).Pairwise (fun p q ↦ q.temp ≤ p.temp) := by
    have hms := pairwise_mergeSort (le := fun p q : Job α ↦ decide (q.temp ≤ p.temp))
      (fun a b c hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact hbc.trans hab)
      (fun a b ↦ by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total b.temp a.temp) B
    exact hms.imp (fun h ↦ decide_eq_true_eq.mp h)
  have hdist' : (sortBlockDesc B).Pairwise (fun p q ↦ p.temp ≠ q.temp) :=
    (sortBlockDesc_perm B).pairwise_iff (fun {_ _} h ↦ h.symm) |>.mpr hdist
  exact (hge.and hdist').imp (fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2.symm)

theorem IsInternallySortedInc.head_temp_eq {α : Type*} :
    ∀ {B : List (Job α)} (hB : B ≠ []),
      IsInternallySortedInc B → (B.head hB).temp = blockMinTemp B
  | [], hB, _ => absurd rfl hB
  | [p], _, _ => rfl
  | p :: q :: rest, _, hsort => by
    rw [IsInternallySortedInc, pairwise_cons] at hsort
    obtain ⟨m, hm_mem, hm_eq⟩ := exists_mem_blockMinTemp (cons_ne_nil q rest)
    have hpm : p.temp ≤ blockMinTemp (q :: rest) := hm_eq ▸ (hsort.1 m hm_mem).le
    rw [head_cons, blockMinTemp_cons_cons, min_eq_left hpm]

theorem IsInternallySortedInc.getLast_temp_eq {α : Type*} :
    ∀ {B : List (Job α)} (hB : B ≠ []),
      IsInternallySortedInc B → (B.getLast hB).temp = blockMaxTemp B
  | [], hB, _ => absurd rfl hB
  | [p], _, _ => rfl
  | p :: q :: rest, _, hsort => by
    rw [IsInternallySortedInc, pairwise_cons] at hsort
    have ih := IsInternallySortedInc.getLast_temp_eq (cons_ne_nil q rest) hsort.2
    have hp_lt : p.temp ≤ blockMaxTemp (q :: rest) :=
      ih ▸ (hsort.1 _ (getLast_mem (cons_ne_nil q rest))).le
    simp only [getLast_cons_cons, ih, blockMaxTemp_cons_cons, max_eq_right hp_lt]

theorem IsInternallySortedDec.head_temp_eq {α : Type*} :
    ∀ {B : List (Job α)} (hB : B ≠ []),
      IsInternallySortedDec B → (B.head hB).temp = blockMaxTemp B
  | [], hB, _ => absurd rfl hB
  | [p], _, _ => rfl
  | p :: q :: rest, _, hsort => by
    rw [IsInternallySortedDec, pairwise_cons] at hsort
    obtain ⟨m, hm_mem, hm_eq⟩ := exists_mem_blockMaxTemp (cons_ne_nil q rest)
    have hpm : blockMaxTemp (q :: rest) ≤ p.temp := hm_eq ▸ (hsort.1 m hm_mem).le
    rw [head_cons, blockMaxTemp_cons_cons, max_eq_left hpm]

theorem IsInternallySortedDec.getLast_temp_eq {α : Type*} :
    ∀ {B : List (Job α)} (hB : B ≠ []),
      IsInternallySortedDec B → (B.getLast hB).temp = blockMinTemp B
  | [], hB, _ => absurd rfl hB
  | [p], _, _ => rfl
  | p :: q :: rest, _, hsort => by
    rw [IsInternallySortedDec, pairwise_cons] at hsort
    have ih := IsInternallySortedDec.getLast_temp_eq (cons_ne_nil q rest) hsort.2
    have hp_gt : blockMinTemp (q :: rest) ≤ p.temp :=
      ih ▸ (hsort.1 _ (getLast_mem (cons_ne_nil q rest))).le
    simp only [getLast_cons_cons, ih, blockMinTemp_cons_cons, min_eq_right hp_gt]

theorem IsInternallySortedInc.reverse {α : Type*} {B : List (Job α)}
    (h : IsInternallySortedInc B) : IsInternallySortedDec B.reverse :=
  pairwise_reverse.mpr h

theorem IsInternallySortedDec.reverse {α : Type*} {B : List (Job α)}
    (h : IsInternallySortedDec B) : IsInternallySortedInc B.reverse :=
  pairwise_reverse.mpr h

theorem IsInternallySorted.reverse {α : Type*} {B : List (Job α)}
    (h : IsInternallySorted B) : IsInternallySorted B.reverse :=
  h.elim (fun h1 ↦ Or.inr h1.reverse) (fun h2 ↦ Or.inl h2.reverse)

/-! ### Lemma 3.2: Internal Ordering of Blocks -/

/-- Helper bound for Lemma 3.2(a): the temperature difference between any two elements of a
sequence is at most `totalTempChange`. -/
lemma abs_temp_sub_le_totalTempChange {α : Type*} :
    ∀ {B : List (Job α)} {p q : Job α}, p ∈ B → q ∈ B →
      |q.temp - p.temp| ≤ totalTempChange B
  | [], _, _, hp, _ => by simp at hp
  | [x], p, q, hp, hq => by
    simp only [mem_singleton] at hp hq
    subst hp; subst hq; simp
  | x :: y :: rest, p, q, hp, hq => by
    have htri (u v w : ℝ) : |w - u| ≤ |v - u| + |w - v| := by
      have h1 := abs_add_le (v - u) (w - v)
      have h2 : (v - u) + (w - v) = w - u := by ring
      rwa [h2] at h1
    rcases mem_cons.mp hp with rfl | hp' <;> rcases mem_cons.mp hq with hxq | hq'
    · subst hxq
      rw [totalTempChange_cons_cons, sub_self, abs_zero]
      linarith [abs_nonneg (y.temp - q.temp), totalTempChange_nonneg (y :: rest)]
    · have ih := abs_temp_sub_le_totalTempChange mem_cons_self hq'
      rw [totalTempChange_cons_cons]
      linarith [htri p.temp y.temp q.temp]
    · subst hxq
      have ih := abs_temp_sub_le_totalTempChange hp' mem_cons_self
      rw [totalTempChange_cons_cons]
      linarith [htri p.temp y.temp q.temp, abs_sub_comm q.temp y.temp]
    · have ih := abs_temp_sub_le_totalTempChange hp' hq'
      rw [totalTempChange_cons_cons]
      linarith [abs_nonneg (y.temp - x.temp)]

/-- **Lemma 3.2(a)**: any nonempty block `B` satisfies
`t_{\max}(B) - t_{\min}(B) ≤ T(B)`. -/
theorem lemma_internal_ordering_block_a {α : Type*} {B : List (Job α)} (hB : B ≠ []) :
    blockMaxTemp B - blockMinTemp B ≤ totalTempChange B := by
  obtain ⟨pmin, hpmin_mem, hpmin_eq⟩ := exists_mem_blockMinTemp hB
  obtain ⟨pmax, hpmax_mem, hpmax_eq⟩ := exists_mem_blockMaxTemp hB
  have hle : pmin.temp ≤ pmax.temp := by
    rw [hpmin_eq, hpmax_eq]
    exact blockMinTemp_le_blockMaxTemp hB
  rw [← hpmin_eq, ← hpmax_eq, ← abs_of_nonneg (sub_nonneg.mpr hle)]
  exact abs_temp_sub_le_totalTempChange hpmin_mem hpmax_mem

/-- Equality in Lemma 3.2(a) for increasing blocks: if `B` is nonempty and internally sorted
increasingly, then `T(B) = t_{\max}(B) - t_{\min}(B)`. -/
theorem totalTempChange_eq_of_isInternallySortedInc {α : Type*} :
    ∀ {B : List (Job α)} (_hB : B ≠ []),
      IsInternallySortedInc B → totalTempChange B = blockMaxTemp B - blockMinTemp B
  | [], hB, _ => absurd rfl hB
  | [p], _, _ => by simp
  | p :: q :: rest, _, hsort => by
    rw [IsInternallySortedInc, pairwise_cons] at hsort
    have ih := totalTempChange_eq_of_isInternallySortedInc (cons_ne_nil q rest) hsort.2
    have hpq : p.temp < q.temp := hsort.1 q mem_cons_self
    have hq_min : q.temp = blockMinTemp (q :: rest) :=
      IsInternallySortedInc.head_temp_eq (cons_ne_nil q rest) hsort.2
    have hmin_eq : blockMinTemp (p :: q :: rest) = p.temp := by
      rw [blockMinTemp_cons_cons, min_eq_left (hq_min ▸ hpq.le)]
    have hmax_eq : blockMaxTemp (p :: q :: rest) = blockMaxTemp (q :: rest) := by
      have hp_max : p.temp ≤ blockMaxTemp (q :: rest) :=
        hpq.le.trans (le_blockMaxTemp_of_mem mem_cons_self)
      rw [blockMaxTemp_cons_cons, max_eq_right hp_max]
    rw [totalTempChange_cons_cons, ih, abs_of_pos (sub_pos.mpr hpq), hmin_eq, hmax_eq, ← hq_min]
    ring

/-- **Lemma 3.2(a) equality**: if a nonempty block `B` is
internally sorted by process temperature, then `T(B) = t_{\max}(B) - t_{\min}(B)`. -/
theorem lemma_internal_ordering_block_a_eq {α : Type*} {B : List (Job α)} (hB : B ≠ [])
    (hsort : IsInternallySorted B) :
    totalTempChange B = blockMaxTemp B - blockMinTemp B := by
  rcases hsort with hinc | hdec
  · exact totalTempChange_eq_of_isInternallySortedInc hB hinc
  · have hrev_ne : B.reverse ≠ [] := by simpa using hB
    rw [← totalTempChange_reverse B,
      totalTempChange_eq_of_isInternallySortedInc hrev_ne hdec.reverse,
      blockMaxTemp_eq_of_perm (reverse_perm B), blockMinTemp_eq_of_perm (reverse_perm B)]

private lemma exists_split_of_mem_of_mem {α : Type*} :
    ∀ {L : List α} {a b : α}, a ∈ L → b ∈ L →
      a = b ∨
      (∃ L₁ L₂ L₃, L = L₁ ++ a :: L₂ ++ b :: L₃) ∨
      (∃ L₁ L₂ L₃, L = L₁ ++ b :: L₂ ++ a :: L₃)
  | [], _, _, ha, _ => by simp at ha
  | x :: xs, a, b, ha, hb => by
    rcases mem_cons.mp ha with rfl | ha' <;> rcases mem_cons.mp hb with hxb | hb'
    · exact Or.inl hxb.symm
    · obtain ⟨L₂, L₃, rfl⟩ := append_of_mem hb'
      exact Or.inr (Or.inl ⟨[], L₂, L₃, rfl⟩)
    · subst hxb
      obtain ⟨L₂, L₃, rfl⟩ := append_of_mem ha'
      exact Or.inr (Or.inr ⟨[], L₂, L₃, rfl⟩)
    · rcases exists_split_of_mem_of_mem ha' hb' with rfl | ⟨L₁, L₂, L₃, rfl⟩ | ⟨L₁, L₂, L₃, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨x :: L₁, L₂, L₃, rfl⟩)
      · exact Or.inr (Or.inr ⟨x :: L₁, L₂, L₃, rfl⟩)

private lemma tempJunctionCost_append_singleton_left {α : Type*}
    (L₁ L₂ : List (Job α)) (a : Job α) (hL₂ : L₂ ≠ []) :
    tempJunctionCost (L₁ ++ [a]) L₂ = |(L₂.head hL₂).temp - a.temp| := by
  have hne : L₁ ++ [a] ≠ [] := by simp
  rw [tempJunctionCost_eq_of_ne_nil hne hL₂, getLast_append_of_ne_nil _ (cons_ne_nil a [])]
  rfl

private lemma totalTempChange_split_two {α : Type*} (L₁ L₂ L₃ : List (Job α)) (a b : Job α) :
    totalTempChange (L₁ ++ a :: L₂ ++ b :: L₃) =
      totalTempChange (L₁ ++ [a]) + totalTempChange (a :: L₂ ++ [b]) +
        totalTempChange (b :: L₃) := by
  have h1 : L₁ ++ a :: L₂ ++ b :: L₃ = (L₁ ++ [a]) ++ ((L₂ ++ [b]) ++ L₃) := by simp
  have h2 : a :: L₂ ++ [b] = [a] ++ (L₂ ++ [b]) := by simp
  have h3 : totalTempChange ((L₁ ++ [a]) ++ ((L₂ ++ [b]) ++ L₃)) =
      totalTempChange (L₁ ++ [a]) + tempJunctionCost (L₁ ++ [a]) ((L₂ ++ [b]) ++ L₃) +
        totalTempChange ((L₂ ++ [b]) ++ L₃) := totalTempChange_append _ _
  have h4 : totalTempChange (a :: L₂ ++ [b]) =
      totalTempChange [a] + tempJunctionCost [a] (L₂ ++ [b]) +
        totalTempChange (L₂ ++ [b]) := by
    rw [h2]; exact totalTempChange_append _ _
  have h5 : totalTempChange ((L₂ ++ [b]) ++ L₃) =
      totalTempChange (L₂ ++ [b]) + tempJunctionCost (L₂ ++ [b]) L₃ +
        totalTempChange L₃ := totalTempChange_append _ _
  have h6 : totalTempChange (b :: L₃) =
      totalTempChange [b] + tempJunctionCost [b] L₃ + totalTempChange L₃ :=
    totalTempChange_append [b] L₃
  have hj1 : tempJunctionCost (L₁ ++ [a]) ((L₂ ++ [b]) ++ L₃) =
      tempJunctionCost [a] (L₂ ++ [b]) := by
    have hne1 : (L₂ ++ [b]) ++ L₃ ≠ [] := by simp
    have hne2 : L₂ ++ [b] ≠ [] := by simp
    rw [tempJunctionCost_append_singleton_left L₁ ((L₂ ++ [b]) ++ L₃) a hne1,
      tempJunctionCost_eq_of_ne_nil (cons_ne_nil a []) hne2]
    cases L₂ <;> rfl
  have hj2 : tempJunctionCost (L₂ ++ [b]) L₃ = tempJunctionCost [b] L₃ := by
    by_cases hL₃ : L₃ = []
    · subst hL₃; simp
    · rw [tempJunctionCost_append_singleton_left L₂ L₃ b hL₃,
        tempJunctionCost_eq_of_ne_nil (cons_ne_nil b []) hL₃]
      rfl
  rw [h1, h3, h5, h4, h6, hj1, hj2, totalTempChange_singleton, totalTempChange_singleton]
  ring

private lemma endpoint_bound_of_split {α : Type*} {B L₁ L₂ L₃ : List (Job α)}
    {a b : Job α} (hB : B ≠ []) (heq : B = L₁ ++ a :: L₂ ++ b :: L₃) :
    |a.temp - (B.head hB).temp| + |b.temp - a.temp| + |(B.getLast hB).temp - b.temp| ≤
      totalTempChange B := by
  subst heq
  have h1 : (L₁ ++ a :: L₂ ++ b :: L₃).head hB ∈ L₁ ++ [a] := by
    cases L₁ with
    | nil => simp
    | cons x xs => simp
  have ha1 : a ∈ L₁ ++ [a] := by simp
  have ha2 : a ∈ a :: L₂ ++ [b] := by simp
  have hb2 : b ∈ a :: L₂ ++ [b] := by simp
  have hb3 : b ∈ b :: L₃ := mem_cons_self
  have hv3 : (L₁ ++ a :: L₂ ++ b :: L₃).getLast hB ∈ b :: L₃ := by
    have hlast_eq : (L₁ ++ a :: L₂ ++ b :: L₃).getLast hB =
        (b :: L₃).getLast (cons_ne_nil b L₃) := by
      simp only [getLast_append_of_ne_nil _ (cons_ne_nil b L₃)]
    rw [hlast_eq]
    exact getLast_mem _
  rw [totalTempChange_split_two]
  linarith [abs_temp_sub_le_totalTempChange h1 ha1,
    abs_temp_sub_le_totalTempChange ha2 hb2,
    abs_temp_sub_le_totalTempChange hb3 hv3]

/-- Replacing a single block `B` in `Bs₁ ++ B :: Bs₂` by either `sortBlockAsc B` or
`sortBlockDesc B` never increases `blocksTempChange`. -/
theorem exists_sort_block_blocksTempChange_le {α : Type*}
    (Bs₁ : List (List (Job α))) {B : List (Job α)} (Bs₂ : List (List (Job α)))
    (hB : B ≠ []) (hdist : B.Pairwise (fun p q ↦ p.temp ≠ q.temp)) :
    ∃ B', B'.Perm B ∧ IsInternallySorted B' ∧
      blocksTempChange (Bs₁ ++ B' :: Bs₂) ≤ blocksTempChange (Bs₁ ++ B :: Bs₂) := by
  obtain ⟨pmin, hpmin_mem, hpmin_eq⟩ := exists_mem_blockMinTemp hB
  obtain ⟨pmax, hpmax_mem, hpmax_eq⟩ := exists_mem_blockMaxTemp hB
  have hreplace (B' : List (Job α)) (hB'_ne : B' ≠ [])
      (hbound : |((B'.head hB'_ne).temp - (B.head hB).temp)| +
          totalTempChange B' + |((B.getLast hB).temp - (B'.getLast hB'_ne).temp)| ≤
          totalTempChange B) :
      blocksTempChange (Bs₁ ++ B' :: Bs₂) ≤ blocksTempChange (Bs₁ ++ B :: Bs₂) := by
    induction Bs₁ with
    | nil =>
      cases Bs₂ with
      | nil =>
        simp only [nil_append, blocksTempChange_singleton]
        linarith [abs_nonneg ((B'.head hB'_ne).temp - (B.head hB).temp),
          abs_nonneg ((B.getLast hB).temp - (B'.getLast hB'_ne).temp)]
      | cons C rest =>
        simp only [nil_append, blocksTempChange_cons_cons]
        by_cases hC : C = []
        · subst hC
          simp only [tempJunctionCost_nil_right]
          linarith [abs_nonneg ((B'.head hB'_ne).temp - (B.head hB).temp),
            abs_nonneg ((B.getLast hB).temp - (B'.getLast hB'_ne).temp)]
        · rw [tempJunctionCost_eq_of_ne_nil hB'_ne hC, tempJunctionCost_eq_of_ne_nil hB hC]
          have htri : |(C.head hC).temp - (B'.getLast hB'_ne).temp| ≤
              |(B.getLast hB).temp - (B'.getLast hB'_ne).temp| +
                |(C.head hC).temp - (B.getLast hB).temp| := by
            have h1 := abs_add_le ((B.getLast hB).temp - (B'.getLast hB'_ne).temp)
              ((C.head hC).temp - (B.getLast hB).temp)
            have h2 : ((B.getLast hB).temp - (B'.getLast hB'_ne).temp) +
                ((C.head hC).temp - (B.getLast hB).temp) =
                (C.head hC).temp - (B'.getLast hB'_ne).temp := by ring
            rwa [h2] at h1
          linarith [abs_nonneg ((B'.head hB'_ne).temp - (B.head hB).temp)]
    | cons A rest ih =>
      cases rest with
      | nil =>
        simp only [cons_append, nil_append, blocksTempChange_cons_cons]
        by_cases hA : A = []
        · subst hA
          simp only [tempJunctionCost_nil_left]
          cases Bs₂ with
          | nil =>
            simp only [blocksTempChange_singleton]
            linarith [abs_nonneg ((B'.head hB'_ne).temp - (B.head hB).temp),
              abs_nonneg ((B.getLast hB).temp - (B'.getLast hB'_ne).temp)]
          | cons C cs =>
            simp only [blocksTempChange_cons_cons]
            by_cases hC : C = []
            · subst hC; simp only [tempJunctionCost_nil_right]
              linarith [abs_nonneg ((B'.head hB'_ne).temp - (B.head hB).temp),
                abs_nonneg ((B.getLast hB).temp - (B'.getLast hB'_ne).temp)]
            · rw [tempJunctionCost_eq_of_ne_nil hB'_ne hC, tempJunctionCost_eq_of_ne_nil hB hC]
              have htri : |(C.head hC).temp - (B'.getLast hB'_ne).temp| ≤
                  |(B.getLast hB).temp - (B'.getLast hB'_ne).temp| +
                    |(C.head hC).temp - (B.getLast hB).temp| := by
                have h1 := abs_add_le ((B.getLast hB).temp - (B'.getLast hB'_ne).temp)
                  ((C.head hC).temp - (B.getLast hB).temp)
                have h2 : ((B.getLast hB).temp - (B'.getLast hB'_ne).temp) +
                    ((C.head hC).temp - (B.getLast hB).temp) =
                    (C.head hC).temp - (B'.getLast hB'_ne).temp := by ring
                rwa [h2] at h1
              linarith [abs_nonneg ((B'.head hB'_ne).temp - (B.head hB).temp)]
        · rw [tempJunctionCost_eq_of_ne_nil hA hB'_ne, tempJunctionCost_eq_of_ne_nil hA hB]
          have htri1 : |(B'.head hB'_ne).temp - (A.getLast hA).temp| ≤
              |(B.head hB).temp - (A.getLast hA).temp| +
                |(B'.head hB'_ne).temp - (B.head hB).temp| := by
            have h1 := abs_add_le ((B.head hB).temp - (A.getLast hA).temp)
              ((B'.head hB'_ne).temp - (B.head hB).temp)
            have h2 : ((B.head hB).temp - (A.getLast hA).temp) +
                ((B'.head hB'_ne).temp - (B.head hB).temp) =
                (B'.head hB'_ne).temp - (A.getLast hA).temp := by ring
            rwa [h2] at h1
          cases Bs₂ with
          | nil =>
            simp only [blocksTempChange_singleton]
            linarith [abs_nonneg ((B.getLast hB).temp - (B'.getLast hB'_ne).temp)]
          | cons C cs =>
            simp only [blocksTempChange_cons_cons]
            by_cases hC : C = []
            · subst hC; simp only [tempJunctionCost_nil_right]
              linarith [abs_nonneg ((B.getLast hB).temp - (B'.getLast hB'_ne).temp)]
            · rw [tempJunctionCost_eq_of_ne_nil hB'_ne hC, tempJunctionCost_eq_of_ne_nil hB hC]
              have htri2 : |(C.head hC).temp - (B'.getLast hB'_ne).temp| ≤
                  |(B.getLast hB).temp - (B'.getLast hB'_ne).temp| +
                    |(C.head hC).temp - (B.getLast hB).temp| := by
                have h1 := abs_add_le ((B.getLast hB).temp - (B'.getLast hB'_ne).temp)
                  ((C.head hC).temp - (B.getLast hB).temp)
                have h2 : ((B.getLast hB).temp - (B'.getLast hB'_ne).temp) +
                    ((C.head hC).temp - (B.getLast hB).temp) =
                    (C.head hC).temp - (B'.getLast hB'_ne).temp := by ring
                rwa [h2] at h1
              linarith
      | cons A₂ rest' =>
        simp only [cons_append, blocksTempChange_cons_cons] at ih ⊢
        linarith
  have hAsc_perm := sortBlockAsc_perm B
  have hAsc_ne : sortBlockAsc B ≠ [] := fun h ↦ by
    have hp := hAsc_perm.length_eq
    rw [h, length_nil] at hp
    exact hB (length_eq_zero_iff.mp hp.symm)
  have hAsc_sort : IsInternallySortedInc (sortBlockAsc B) :=
    isInternallySortedInc_sortBlockAsc hdist
  rcases exists_split_of_mem_of_mem hpmin_mem hpmax_mem with
    heq | ⟨L₁, L₂, L₃, hsplit⟩ | ⟨L₁, L₂, L₃, hsplit⟩
  · refine ⟨sortBlockAsc B, hAsc_perm, Or.inl hAsc_sort, hreplace _ hAsc_ne ?_⟩
    have hmin_eq_max : blockMinTemp B = blockMaxTemp B := by
      rw [← hpmin_eq, ← hpmax_eq, heq]
    have hT_asc : totalTempChange (sortBlockAsc B) = 0 := by
      rw [totalTempChange_eq_of_isInternallySortedInc hAsc_ne hAsc_sort,
        blockMaxTemp_eq_of_perm hAsc_perm, blockMinTemp_eq_of_perm hAsc_perm, hmin_eq_max,
        sub_self]
    have hhead_asc : ((sortBlockAsc B).head hAsc_ne).temp = blockMinTemp B := by
      rw [hAsc_sort.head_temp_eq hAsc_ne, blockMinTemp_eq_of_perm hAsc_perm]
    have hlast_asc : ((sortBlockAsc B).getLast hAsc_ne).temp = blockMaxTemp B := by
      rw [hAsc_sort.getLast_temp_eq hAsc_ne, blockMaxTemp_eq_of_perm hAsc_perm]
    have hhead_b : (B.head hB).temp = blockMinTemp B := by
      apply le_antisymm
      · rw [hmin_eq_max]; exact le_blockMaxTemp_of_mem (head_mem hB)
      · exact blockMinTemp_le_of_mem (head_mem hB)
    have hlast_b : (B.getLast hB).temp = blockMaxTemp B := by
      apply le_antisymm
      · exact le_blockMaxTemp_of_mem (getLast_mem hB)
      · rw [← hmin_eq_max]; exact blockMinTemp_le_of_mem (getLast_mem hB)
    rw [hhead_asc, hlast_asc, hhead_b, hlast_b, hT_asc]
    simp [totalTempChange_nonneg]
  · refine ⟨sortBlockAsc B, hAsc_perm, Or.inl hAsc_sort, hreplace _ hAsc_ne ?_⟩
    have hT_asc : totalTempChange (sortBlockAsc B) = pmax.temp - pmin.temp := by
      rw [totalTempChange_eq_of_isInternallySortedInc hAsc_ne hAsc_sort,
        blockMaxTemp_eq_of_perm hAsc_perm, blockMinTemp_eq_of_perm hAsc_perm, hpmin_eq, hpmax_eq]
    have hhead_asc : ((sortBlockAsc B).head hAsc_ne).temp = pmin.temp := by
      rw [hAsc_sort.head_temp_eq hAsc_ne, blockMinTemp_eq_of_perm hAsc_perm, hpmin_eq]
    have hlast_asc : ((sortBlockAsc B).getLast hAsc_ne).temp = pmax.temp := by
      rw [hAsc_sort.getLast_temp_eq hAsc_ne, blockMaxTemp_eq_of_perm hAsc_perm, hpmax_eq]
    have hle : pmin.temp ≤ pmax.temp := by
      rw [hpmin_eq, hpmax_eq]; exact blockMinTemp_le_blockMaxTemp hB
    rw [hhead_asc, hlast_asc, hT_asc, ← abs_of_nonneg (sub_nonneg.mpr hle)]
    exact endpoint_bound_of_split hB hsplit
  · have hDesc_perm := sortBlockDesc_perm B
    have hDesc_ne : sortBlockDesc B ≠ [] := fun h ↦ by
      have hp := hDesc_perm.length_eq
      rw [h, length_nil] at hp
      exact hB (length_eq_zero_iff.mp hp.symm)
    have hDesc_sort : IsInternallySortedDec (sortBlockDesc B) :=
      isInternallySortedDec_sortBlockDesc hdist
    refine ⟨sortBlockDesc B, hDesc_perm, Or.inr hDesc_sort, hreplace _ hDesc_ne ?_⟩
    have hT_desc : totalTempChange (sortBlockDesc B) = pmax.temp - pmin.temp := by
      rw [lemma_internal_ordering_block_a_eq hDesc_ne (Or.inr hDesc_sort),
        blockMaxTemp_eq_of_perm hDesc_perm, blockMinTemp_eq_of_perm hDesc_perm, hpmin_eq, hpmax_eq]
    have hhead_desc : ((sortBlockDesc B).head hDesc_ne).temp = pmax.temp := by
      rw [hDesc_sort.head_temp_eq hDesc_ne, blockMaxTemp_eq_of_perm hDesc_perm, hpmax_eq]
    have hlast_desc : ((sortBlockDesc B).getLast hDesc_ne).temp = pmin.temp := by
      rw [hDesc_sort.getLast_temp_eq hDesc_ne, blockMinTemp_eq_of_perm hDesc_perm, hpmin_eq]
    have hle : pmin.temp ≤ pmax.temp := by
      rw [hpmin_eq, hpmax_eq]; exact blockMinTemp_le_blockMaxTemp hB
    rw [hhead_desc, hlast_desc, hT_desc, ← abs_of_nonneg (sub_nonneg.mpr hle),
      abs_sub_comm pmax.temp pmin.temp]
    exact endpoint_bound_of_split hB hsplit

private lemma isChain_replace_middle {β : Type*} {R : β → β → Prop} :
    ∀ (Bs₁ : List β) {B B' : β} (rest : List β),
      (Bs₁ ++ B :: rest).IsChain R →
      (∀ X, R X B → R X B') →
      (∀ Y, R B Y → R B' Y) →
      (Bs₁ ++ B' :: rest).IsChain R
  | [], _, _, _, hchain, _, hR => by
    cases hchain with
    | singleton _ => exact List.IsChain.singleton _
    | cons_cons h1 h2 => exact List.IsChain.cons_cons (hR _ h1) h2
  | [X], _, _, _, hchain, hL, hR => by
    cases hchain with
    | cons_cons h1 h2 =>
      refine List.IsChain.cons_cons (hL _ h1) ?_
      cases h2 with
      | singleton _ => exact List.IsChain.singleton _
      | cons_cons h3 h4 => exact List.IsChain.cons_cons (hR _ h3) h4
  | X :: Y :: xs, _, _, _, hchain, hL, hR => by
    cases hchain with
    | cons_cons h1 h2 =>
      exact List.IsChain.cons_cons h1 (isChain_replace_middle (Y :: xs) _ h2 hL hR)

/-- **Lemma 3.2(b)**: any schedule `S` of `P` can be improved
to a schedule `S'` whose maximal blocks are all internally sorted by process temperature (with
`C(S') = C(S)` and `T(S') ≤ T(S)`). -/
theorem lemma_internal_ordering_block_b {α : Type*} [DecidableEq α]
    {P : Finset (Job α)} {S : List (Job α)} (hS : IsSchedule P S) :
    ∃ S', IsImprovement P S S' ∧
      totalColorChange S' = totalColorChange S ∧
      ∀ B ∈ blocks S', IsInternallySorted B := by
  have hgen : ∀ (Bs₂ Bs₁ : List (List (Job α))),
      IsSchedule P (Bs₁ ++ Bs₂).flatten →
      (∀ B ∈ Bs₁ ++ Bs₂, B ≠ []) →
      (∀ B ∈ Bs₁ ++ Bs₂, ∃ c, ∀ p ∈ B, p.color = c) →
      (Bs₁ ++ Bs₂).IsChain
        (fun B₁ B₂ ↦ ∀ (h₁ : B₁ ≠ []) (h₂ : B₂ ≠ []), blockColor B₁ h₁ ≠ blockColor B₂ h₂) →
      (∀ B ∈ Bs₁, IsInternallySorted B) →
      ∃ Bs', Bs'.length = (Bs₁ ++ Bs₂).length ∧
        Bs'.flatten.Perm (Bs₁ ++ Bs₂).flatten ∧
        (∀ B ∈ Bs', B ≠ []) ∧
        (∀ B ∈ Bs', ∃ c, ∀ p ∈ B, p.color = c) ∧
        Bs'.IsChain
          (fun B₁ B₂ ↦ ∀ (h₁ : B₁ ≠ []) (h₂ : B₂ ≠ []), blockColor B₁ h₁ ≠ blockColor B₂ h₂) ∧
        (∀ B ∈ Bs', IsInternallySorted B) ∧
        blocksTempChange Bs' ≤ blocksTempChange (Bs₁ ++ Bs₂) := by
    intro Bs₂
    induction Bs₂ with
    | nil =>
      intro Bs₁ _ hne hmono hchain hsort₁
      rw [append_nil] at hne hmono hchain ⊢
      exact ⟨Bs₁, rfl, Perm.refl _, hne, hmono, hchain, hsort₁, le_rfl⟩
    | cons B rest ih =>
      intro Bs₁ hsched hne hmono hchain hsort₁
      have hB_mem : B ∈ Bs₁ ++ B :: rest := mem_append.mpr (Or.inr mem_cons_self)
      have hB_ne : B ≠ [] := hne B hB_mem
      obtain ⟨c, hc⟩ := hmono B hB_mem
      have hB_sub : B.Sublist (Bs₁ ++ B :: rest).flatten :=
        sublist_flatten_of_mem hB_mem
      have hB_dist : B.Pairwise (fun p q ↦ p.temp ≠ q.temp) :=
        (hsched.nodup.sublist hB_sub).pairwise_of_forall_ne fun p hp q hq hpq htemp ↦ by
          apply hpq
          rw [job_temp_apply, job_temp_apply] at htemp
          have hcol_eq : p.2 = q.2 := by
            simpa [job_color_apply] using (hc p hp).trans (hc q hq).symm
          exact Prod.ext htemp hcol_eq
      obtain ⟨B', hB'_perm, hB'_sort, hT_le⟩ :=
        exists_sort_block_blocksTempChange_le Bs₁ rest hB_ne hB_dist
      have hB'_ne : B' ≠ [] := fun h ↦ by
        have hp := hB'_perm.length_eq
        rw [h, length_nil] at hp
        exact hB_ne (length_eq_zero_iff.mp hp.symm)
      have hB'_col : ∀ p ∈ B', p.color = c := fun p hp ↦ hc p (hB'_perm.mem_iff.mp hp)
      have hB'_head_col : (B'.head hB'_ne).color = (B.head hB_ne).color :=
        (hB'_col _ (head_mem hB'_ne)).trans (hc _ (head_mem hB_ne)).symm
      have hflat_perm : ((Bs₁ ++ [B']) ++ rest).flatten.Perm (Bs₁ ++ B :: rest).flatten := by
        simp only [append_assoc, singleton_append, flatten_append, flatten_cons]
        exact (hB'_perm.append_right rest.flatten).append_left Bs₁.flatten
      have hsched' : IsSchedule P ((Bs₁ ++ [B']) ++ rest).flatten := hsched.perm hflat_perm
      have hne' : ∀ X ∈ (Bs₁ ++ [B']) ++ rest, X ≠ [] := by
        intro X hX
        simp only [append_assoc, singleton_append, mem_append, mem_cons] at hX
        rcases hX with h1 | rfl | h2
        · exact hne X (mem_append.mpr (Or.inl h1))
        · exact hB'_ne
        · exact hne X (mem_append.mpr (Or.inr (mem_cons_of_mem _ h2)))
      have hmono' : ∀ X ∈ (Bs₁ ++ [B']) ++ rest, ∃ c', ∀ p ∈ X, p.color = c' := by
        intro X hX
        simp only [append_assoc, singleton_append, mem_append, mem_cons] at hX
        rcases hX with h1 | rfl | h2
        · exact hmono X (mem_append.mpr (Or.inl h1))
        · exact ⟨c, hB'_col⟩
        · exact hmono X (mem_append.mpr (Or.inr (mem_cons_of_mem _ h2)))
      have hchain' : ((Bs₁ ++ [B']) ++ rest).IsChain
          (fun B₁ B₂ ↦ ∀ (h₁ : B₁ ≠ []) (h₂ : B₂ ≠ []), blockColor B₁ h₁ ≠ blockColor B₂ h₂) := by
        simp only [append_assoc, singleton_append]
        refine isChain_replace_middle Bs₁ rest hchain (fun X hXB h₁ h₂ ↦ ?_)
          (fun Y hBY h₁ h₂ ↦ ?_)
        · have h0 := hXB h₁ hB_ne
          unfold blockColor at h0 ⊢
          rwa [hB'_head_col]
        · have h0 := hBY hB_ne h₂
          unfold blockColor at h0 ⊢
          rwa [hB'_head_col]
      have hsort₁' : ∀ X ∈ Bs₁ ++ [B'], IsInternallySorted X := by
        intro X hX
        rcases mem_append.mp hX with h1 | h2
        · exact hsort₁ X h1
        · simp only [mem_singleton] at h2; subst h2; exact hB'_sort
      obtain ⟨Bs', hBs'_len, hBs'_perm, hBs'_ne, hBs'_mono, hBs'_chain, hBs'_sort, hBs'_T⟩ :=
        ih (Bs₁ ++ [B']) hsched' hne' hmono' hchain' hsort₁'
      have hlen_step : ((Bs₁ ++ [B']) ++ rest).length = (Bs₁ ++ B :: rest).length := by
        simp
      refine ⟨Bs', hBs'_len.trans hlen_step, hBs'_perm.trans hflat_perm,
        hBs'_ne, hBs'_mono, hBs'_chain, hBs'_sort, ?_⟩
      simp only [append_assoc, singleton_append] at hBs'_T
      exact hBs'_T.trans hT_le
  by_cases hS_nil : S = []
  · subst hS_nil
    exact ⟨[], IsImprovement.refl hS, rfl, by simp⟩
  · have hinit_flat : ([] ++ blocks S).flatten = S := by simp [blocks_flatten]
    obtain ⟨Bs', hBs'_len, hBs'_perm, hBs'_ne, hBs'_mono, hBs'_chain, hBs'_sort, hBs'_T⟩ :=
      hgen (blocks S) [] (by rwa [hinit_flat])
        (by simpa using fun B hB ↦ blocks_mem_ne_nil hB)
        (by simpa using fun B hB ↦ blocks_mem_monochromatic hB)
        (by simpa using blocks_isChain_color_ne S)
        (by simp)
    let S' := Bs'.flatten
    have hS'_perm : S'.Perm S := by simpa [S', hinit_flat] using hBs'_perm
    have hS'_sched : IsSchedule P S' := hS.perm hS'_perm
    have hblocks_S' : blocks S' = Bs' :=
      blocks_eq_of_flatten_eq Bs' hBs'_ne hBs'_mono hBs'_chain
    have hT_le : totalTempChange S' ≤ totalTempChange S := by
      have h1 := totalTempChange_flatten_eq_blocksTempChange Bs' hBs'_ne
      have h2 := totalTempChange_flatten_eq_blocksTempChange (blocks S)
        (fun B hB ↦ blocks_mem_ne_nil hB)
      rw [blocks_flatten] at h2
      have h3 : blocksTempChange Bs' ≤ blocksTempChange (blocks S) := by
        simpa using hBs'_T
      linarith
    have hS'_ne : S' ≠ [] := fun h ↦ by
      have hp := hS'_perm.length_eq
      rw [h, length_nil] at hp
      exact hS_nil (length_eq_zero_iff.mp hp.symm)
    have hC_eq : totalColorChange S' = totalColorChange S := by
      have h1 := blocks_length_eq_succ_totalColorChange hS'_ne
      have h2 := blocks_length_eq_succ_totalColorChange hS_nil
      have hlen : (blocks S').length = (blocks S).length := by
        simpa [hblocks_S'] using hBs'_len
      omega
    exact ⟨S', isImprovement_iff.mpr ⟨hS'_sched, hT_le, hC_eq.le⟩, hC_eq, by rwa [hblocks_S']⟩

attribute [nolint defsWithUnderscore]
  blocksAux
  blocks
  blockColor
  blocksTempChange
  blockMinTemp
  blockMaxTemp
  IsInternallySortedInc
  IsInternallySortedDec
  IsInternallySorted
  sortBlockAsc
  sortBlockDesc

end Papers.arxiv_2507_20611
