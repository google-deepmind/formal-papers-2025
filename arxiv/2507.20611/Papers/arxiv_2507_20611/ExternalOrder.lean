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

public import Papers.arxiv_2507_20611.NoIntersection

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# External Block Ordering, Main Structural Theorem, and Border-Block Orientation

Formalization of Lemma 3.4 (`theoretical_results.tex`),
Theorem 3.1 (`theoretical_results.tex`), and the border-block orientation
and transition cost formulas (`theoretical_results.tex`, lines 189–200)
from Leib, Heller, and Kühn (`arXiv:2507.20611v2`).

## Main declarations

- `BlocksOrderedExternallyInc`: external strictly increasing temperature order on same-colored
  blocks.
- `totalTempChange_orient_middle_inc`, `totalTempChange_orient_middle_dec`: orienting a middle
  block increasingly or decreasingly via Appendix Lemma 1 (`helper_four_point_ineq`).
- `lemma_blocks_ordered_externally`: Lemma 3.4, improving
  any two-color schedule `S` to `S'` whose blocks are internally sorted, non-intersecting, and
  externally sorted in increasing order within each color class.
- `theorem_main`: Theorem 3.1, existence of an optimal two-color schedule
  `S*` satisfying internal sorting, non-intersection, external increasing order, and increasing
  internal order on all inner blocks `B₂, ..., B_k`.
- `orientFirstBlock`, `orientLastBlock`, `firstBlock_best_orientation_cost`,
  `lastBlock_best_orientation_cost`: optimal internal sorting of border blocks `B₁` and `B_{k+1}`
  and exact minimum junction-cost formulas.

## Source correspondence

- `theoretical_results.tex`:
  `BlocksOrderedExternallyInc`, `lemma_blocks_ordered_externally`.
- `theoretical_results.tex`: `theorem_main`.
- `theoretical_results.tex` (lines 189–200): `orientFirstBlock`,
  `orientLastBlock`, `firstBlock_best_orientation_cost`, `lastBlock_best_orientation_cost`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_20611

open Finset List

/-! ### External Increasing Order of Same-Colored Blocks -/

/-- A two-color block sequence `Bs` is externally sorted in strictly increasing order if for all
`r < s < Bs.length`
with the same parity (`Even r ↔ Even s`), `t_{\max}(B_r) < t_{\min}(B_s)`. -/
def BlocksOrderedExternallyInc (Bs : List (List (Job Bool))) : Prop :=
  ∀ (r s : ℕ) (hr : r < Bs.length) (hs : s < Bs.length), r < s → (Even r ↔ Even s) →
    blockMaxTemp Bs[r] < blockMinTemp Bs[s]

/-- Definitional unfolding of `BlocksOrderedExternallyInc`. -/
lemma blocksOrderedExternallyInc_def (Bs : List (List (Job Bool))) :
    BlocksOrderedExternallyInc Bs =
      ∀ (r s : ℕ) (hr : r < Bs.length) (hs : s < Bs.length), r < s → (Even r ↔ Even s) →
        blockMaxTemp Bs[r] < blockMinTemp Bs[s] := by
  rfl

private def BlocksOrderedExternallyDec (Bs : List (List (Job Bool))) : Prop :=
  ∀ (r s : ℕ) (hr : r < Bs.length) (hs : s < Bs.length), r < s → (Even r ↔ Even s) →
    blockMaxTemp Bs[s] < blockMinTemp Bs[r]

/-! ### Middle-Block Orientation via Four-Point Inequality -/

/-- Orienting a middle block `B` increasingly (`sortBlockAsc B`) between nonempty neighbors `L₁`
and `L₂` with `(L₁.getLast h₁).temp < (L₂.head h₂).temp` does not increase `totalTempChange`. -/
theorem totalTempChange_orient_middle_inc {α : Type*} {L₁ B L₂ : List (Job α)}
    (h₁ : L₁ ≠ []) (hB : B ≠ []) (h₂ : L₂ ≠ [])
    (hdist : B.Pairwise (fun p q ↦ p.temp ≠ q.temp))
    (hsort : IsInternallySorted B)
    (had : (L₁.getLast h₁).temp < (L₂.head h₂).temp) :
    totalTempChange (L₁ ++ sortBlockAsc B ++ L₂) ≤ totalTempChange (L₁ ++ B ++ L₂) := by
  let B' := sortBlockAsc B
  have hB'_perm : B'.Perm B := sortBlockAsc_perm B
  have hB'_ne : B' ≠ [] := fun h ↦ hB (List.length_eq_zero_iff.mp
    (hB'_perm.length_eq.symm.trans (by simp [h])))
  have hB'_inc : IsInternallySortedInc B' := isInternallySortedInc_sortBlockAsc hdist
  rcases isInternallySorted_iff.mp hsort with hinc | hdec
  · have heq : B' = B := hB'_perm.eq_of_pairwise'
      (isInternallySortedInc_iff.mp hB'_inc) (isInternallySortedInc_iff.mp hinc)
    simp [B', heq]
  · have hT_B : totalTempChange B = blockMaxTemp B - blockMinTemp B :=
      lemma_internal_ordering_block_a_eq hB (isInternallySorted_iff.mpr (Or.inr hdec))
    have hT_B' : totalTempChange B' = blockMaxTemp B - blockMinTemp B := by
      rw [totalTempChange_eq_of_isInternallySortedInc hB'_ne hB'_inc,
        blockMaxTemp_eq_of_perm hB'_perm, blockMinTemp_eq_of_perm hB'_perm]
    have h1 : totalTempChange (L₁ ++ B ++ L₂) =
        totalTempChange L₁ + |(B.head hB).temp - (L₁.getLast h₁).temp| +
          totalTempChange B + |(L₂.head h₂).temp - (B.getLast hB).temp| +
          totalTempChange L₂ := by
      rw [totalTempChange_append, totalTempChange_append,
        tempJunctionCost_eq_of_ne_nil (append_ne_nil_of_right_ne_nil L₁ hB) h₂,
        tempJunctionCost_eq_of_ne_nil h₁ hB, getLast_append_of_ne_nil _ hB]
    have h2 : totalTempChange (L₁ ++ B' ++ L₂) =
        totalTempChange L₁ + |(B'.head hB'_ne).temp - (L₁.getLast h₁).temp| +
          totalTempChange B' + |(L₂.head h₂).temp - (B'.getLast hB'_ne).temp| +
          totalTempChange L₂ := by
      rw [totalTempChange_append, totalTempChange_append,
        tempJunctionCost_eq_of_ne_nil (append_ne_nil_of_right_ne_nil L₁ hB'_ne) h₂,
        tempJunctionCost_eq_of_ne_nil h₁ hB'_ne, getLast_append_of_ne_nil _ hB'_ne]
    rw [h1, h2, hT_B, hT_B', hdec.head_temp_eq hB, hdec.getLast_temp_eq hB,
      hB'_inc.head_temp_eq hB'_ne, hB'_inc.getLast_temp_eq hB'_ne,
      blockMinTemp_eq_of_perm hB'_perm, blockMaxTemp_eq_of_perm hB'_perm]
    have hle_mm : blockMinTemp B ≤ blockMaxTemp B := blockMinTemp_le_blockMaxTemp hB
    rcases eq_or_lt_of_le hle_mm with heq_mm | hlt_mm
    · rw [heq_mm]
    · have h4 := helper_four_point_ineq hlt_mm had
      linarith

/-- Orienting a middle block `B` decreasingly (`sortBlockDesc B`) between nonempty neighbors `L₁`
and `L₂` with `(L₂.head h₂).temp < (L₁.getLast h₁).temp` does not increase `totalTempChange`. -/
theorem totalTempChange_orient_middle_dec {α : Type*} {L₁ B L₂ : List (Job α)}
    (h₁ : L₁ ≠ []) (hB : B ≠ []) (h₂ : L₂ ≠ [])
    (hdist : B.Pairwise (fun p q ↦ p.temp ≠ q.temp))
    (hsort : IsInternallySorted B)
    (hda : (L₂.head h₂).temp < (L₁.getLast h₁).temp) :
    totalTempChange (L₁ ++ sortBlockDesc B ++ L₂) ≤ totalTempChange (L₁ ++ B ++ L₂) := by
  let B' := sortBlockDesc B
  have hB'_perm : B'.Perm B := sortBlockDesc_perm B
  have hB'_ne : B' ≠ [] := fun h ↦ hB (List.length_eq_zero_iff.mp
    (hB'_perm.length_eq.symm.trans (by simp [h])))
  have hB'_dec : IsInternallySortedDec B' := isInternallySortedDec_sortBlockDesc hdist
  rcases isInternallySorted_iff.mp hsort with hinc | hdec
  · have hT_B : totalTempChange B = blockMaxTemp B - blockMinTemp B :=
      lemma_internal_ordering_block_a_eq hB (isInternallySorted_iff.mpr (Or.inl hinc))
    have hT_B' : totalTempChange B' = blockMaxTemp B - blockMinTemp B := by
      rw [lemma_internal_ordering_block_a_eq hB'_ne (isInternallySorted_iff.mpr (Or.inr hB'_dec)),
        blockMaxTemp_eq_of_perm hB'_perm, blockMinTemp_eq_of_perm hB'_perm]
    have h1 : totalTempChange (L₁ ++ B ++ L₂) =
        totalTempChange L₁ + |(B.head hB).temp - (L₁.getLast h₁).temp| +
          totalTempChange B + |(L₂.head h₂).temp - (B.getLast hB).temp| +
          totalTempChange L₂ := by
      rw [totalTempChange_append, totalTempChange_append,
        tempJunctionCost_eq_of_ne_nil (append_ne_nil_of_right_ne_nil L₁ hB) h₂,
        tempJunctionCost_eq_of_ne_nil h₁ hB, getLast_append_of_ne_nil _ hB]
    have h2 : totalTempChange (L₁ ++ B' ++ L₂) =
        totalTempChange L₁ + |(B'.head hB'_ne).temp - (L₁.getLast h₁).temp| +
          totalTempChange B' + |(L₂.head h₂).temp - (B'.getLast hB'_ne).temp| +
          totalTempChange L₂ := by
      rw [totalTempChange_append, totalTempChange_append,
        tempJunctionCost_eq_of_ne_nil (append_ne_nil_of_right_ne_nil L₁ hB'_ne) h₂,
        tempJunctionCost_eq_of_ne_nil h₁ hB'_ne, getLast_append_of_ne_nil _ hB'_ne]
    rw [h1, h2, hT_B, hT_B', hinc.head_temp_eq hB, hinc.getLast_temp_eq hB,
      hB'_dec.head_temp_eq hB'_ne, hB'_dec.getLast_temp_eq hB'_ne,
      blockMinTemp_eq_of_perm hB'_perm, blockMaxTemp_eq_of_perm hB'_perm]
    have hle_mm : blockMinTemp B ≤ blockMaxTemp B := blockMinTemp_le_blockMaxTemp hB
    rcases eq_or_lt_of_le hle_mm with heq_mm | hlt_mm
    · rw [heq_mm]
    · have h4 := helper_four_point_ineq hlt_mm hda
      rw [abs_sub_comm (blockMaxTemp B) (L₁.getLast h₁).temp,
        abs_sub_comm (L₂.head h₂).temp (blockMinTemp B),
        abs_sub_comm (blockMinTemp B) (L₁.getLast h₁).temp,
        abs_sub_comm (L₂.head h₂).temp (blockMaxTemp B)]
      linarith
  · have heq : B' = B := hB'_perm.eq_of_pairwise'
      (isInternallySortedDec_iff.mp hB'_dec) (isInternallySortedDec_iff.mp hdec)
    simp [B', heq]

/-! ### Schedule Reversal and Block Decomposition -/

private lemma even_sub_iff_even_sub {n r s : ℕ} (hr : r < n) (hs : s < n) :
    (Even (n - 1 - r) ↔ Even (n - 1 - s)) ↔ (Even r ↔ Even s) := by
  simp only [Nat.even_iff]
  omega

private lemma blocks_reverse_eq {α : Type*} [DecidableEq α] (S : List (Job α)) :
    blocks S.reverse = (blocks S).reverse.map List.reverse := by
  have h := blocks_eq_of_flatten_eq ((blocks S).reverse.map List.reverse)
    (fun B hB ↦ by
      obtain ⟨B₀, hB₀, rfl⟩ := mem_map.mp hB
      exact reverse_ne_nil_iff.mpr (blocks_mem_ne_nil (mem_reverse.mp hB₀)))
    (fun B hB ↦ by
      obtain ⟨B₀, hB₀, rfl⟩ := mem_map.mp hB
      obtain ⟨c, hc⟩ := blocks_mem_monochromatic (mem_reverse.mp hB₀)
      exact ⟨c, fun p hp ↦ hc p (mem_reverse.mp hp)⟩)
    (by
      have hchain := blocks_isChain_color_ne S
      rw [List.isChain_iff_getElem] at hchain ⊢
      intro i hi h₁ h₂
      simp only [length_map, length_reverse] at hi
      have idx1 : (blocks S).length - 1 - (i + 1) < (blocks S).length := by omega
      have idx2 : (blocks S).length - 1 - i < (blocks S).length := by omega
      have hget1 : ((blocks S).reverse.map List.reverse)[i] =
          ((blocks S)[(blocks S).length - 1 - i]).reverse := by
        simp [List.getElem_reverse]
      have hget2 : ((blocks S).reverse.map List.reverse)[i + 1] =
          ((blocks S)[(blocks S).length - 1 - (i + 1)]).reverse := by
        simp [List.getElem_reverse]
      have hne1 : (blocks S)[(blocks S).length - 1 - i] ≠ [] :=
        blocks_mem_ne_nil (getElem_mem idx2)
      have hne2 : (blocks S)[(blocks S).length - 1 - (i + 1)] ≠ [] :=
        blocks_mem_ne_nil (getElem_mem idx1)
      obtain ⟨c1, hc1⟩ := blocks_mem_monochromatic (getElem_mem idx2)
      obtain ⟨c2, hc2⟩ := blocks_mem_monochromatic (getElem_mem idx1)
      have hbc1 : blockColor (((blocks S).reverse.map List.reverse)[i]) h₁ = c1 := by
        rw [blockColor_apply]
        have hmem : (((blocks S).reverse.map List.reverse)[i]).head h₁ ∈
            ((blocks S)[(blocks S).length - 1 - i]).reverse := by
          rw [← hget1]; exact head_mem h₁
        exact hc1 _ (mem_reverse.mp hmem)
      have hbc2 : blockColor (((blocks S).reverse.map List.reverse)[i + 1]) h₂ = c2 := by
        rw [blockColor_apply]
        have hmem : (((blocks S).reverse.map List.reverse)[i + 1]).head h₂ ∈
            ((blocks S)[(blocks S).length - 1 - (i + 1)]).reverse := by
          rw [← hget2]; exact head_mem h₂
        exact hc2 _ (mem_reverse.mp hmem)
      have hidx_eq : (blocks S).length - 1 - (i + 1) + 1 = (blocks S).length - 1 - i := by omega
      have horig := hchain ((blocks S).length - 1 - (i + 1)) (by omega) hne2
        (by simpa [hidx_eq] using hne1)
      have horig1 : blockColor ((blocks S)[(blocks S).length - 1 - (i + 1)]) hne2 = c2 := by
        rw [blockColor_apply]; exact hc2 _ (head_mem hne2)
      have horig2 : blockColor ((blocks S)[(blocks S).length - 1 - i]) hne1 = c1 := by
        rw [blockColor_apply]; exact hc1 _ (head_mem hne1)
      rw [hbc1, hbc2]
      have horig' : blockColor ((blocks S)[(blocks S).length - 1 - (i + 1)]) hne2 ≠
          blockColor ((blocks S)[(blocks S).length - 1 - i]) hne1 := by
        simpa only [hidx_eq] using horig
      rw [horig1, horig2] at horig'
      exact Ne.symm horig')
  have hflat_rev : ((blocks S).reverse.map List.reverse).flatten = S.reverse := by
    rw [← List.reverse_reverse ((blocks S).reverse.map List.reverse).flatten,
      ← List.flatten_reverse, List.reverse_reverse, blocks_flatten]
  rwa [hflat_rev] at h

private lemma blocks_reverse_isInternallySorted {α : Type*} [DecidableEq α] {S : List (Job α)}
    (hsort : ∀ B ∈ blocks S, IsInternallySorted B) :
    ∀ B ∈ blocks S.reverse, IsInternallySorted B := by
  intro B hB
  rw [blocks_reverse_eq] at hB
  obtain ⟨B₀, hB₀, rfl⟩ := mem_map.mp hB
  exact (hsort B₀ (mem_reverse.mp hB₀)).reverse

private lemma blocksDisjointTemp_reverse_of {S : List (Job Bool)}
    (hdisj : BlocksDisjointTemp (blocks S)) :
    BlocksDisjointTemp (blocks S.reverse) := by
  rw [blocksDisjointTemp_blocks_bool_iff] at hdisj ⊢
  intro r s hr hs hrs hpar
  rw [blocks_reverse_eq] at hr hs
  simp only [length_map, length_reverse] at hr hs
  have hr' : (blocks S).length - 1 - r < (blocks S).length := by omega
  have hs' : (blocks S).length - 1 - s < (blocks S).length := by omega
  have hlt' : (blocks S).length - 1 - s < (blocks S).length - 1 - r := by omega
  have hpar' : Even ((blocks S).length - 1 - s) ↔ Even ((blocks S).length - 1 - r) :=
    (even_sub_iff_even_sub hs hr).mpr hpar.symm
  have hget_r : (blocks S.reverse)[r] = ((blocks S)[(blocks S).length - 1 - r]).reverse := by
    simp [blocks_reverse_eq, List.getElem_reverse]
  have hget_s : (blocks S.reverse)[s] = ((blocks S)[(blocks S).length - 1 - s]).reverse := by
    simp [blocks_reverse_eq, List.getElem_reverse]
  rw [hget_r, hget_s,
    blockMaxTemp_eq_of_perm (reverse_perm _), blockMinTemp_eq_of_perm (reverse_perm _),
    blockMaxTemp_eq_of_perm (reverse_perm _), blockMinTemp_eq_of_perm (reverse_perm _)]
  exact (hdisj _ _ hs' hr' hlt' hpar').symm

private lemma blocksOrderedExternallyInc_reverse_of_dec {S : List (Job Bool)}
    (hdec : BlocksOrderedExternallyDec (blocks S)) :
    BlocksOrderedExternallyInc (blocks S.reverse) := by
  intro r s hr hs hrs hpar
  rw [blocks_reverse_eq] at hr hs
  simp only [length_map, length_reverse] at hr hs
  have hr' : (blocks S).length - 1 - r < (blocks S).length := by omega
  have hs' : (blocks S).length - 1 - s < (blocks S).length := by omega
  have hlt' : (blocks S).length - 1 - s < (blocks S).length - 1 - r := by omega
  have hpar' : Even ((blocks S).length - 1 - s) ↔ Even ((blocks S).length - 1 - r) :=
    (even_sub_iff_even_sub hs hr).mpr hpar.symm
  have hget_r : (blocks S.reverse)[r] = ((blocks S)[(blocks S).length - 1 - r]).reverse := by
    simp [blocks_reverse_eq, List.getElem_reverse]
  have hget_s : (blocks S.reverse)[s] = ((blocks S)[(blocks S).length - 1 - s]).reverse := by
    simp [blocks_reverse_eq, List.getElem_reverse]
  rw [hget_r, hget_s,
    blockMaxTemp_eq_of_perm (reverse_perm _), blockMinTemp_eq_of_perm (reverse_perm _)]
  exact hdec _ _ hs' hr' hlt' hpar'

/-! ### Finding an Adjacent Opposite-Direction Quadruple -/

private lemma blocksOrderedExternallyInc_of_adj {Bs : List (List (Job Bool))}
    (hne : ∀ B ∈ Bs, B ≠ [])
    (hadj : ∀ (m : ℕ) (hm : m + 2 < Bs.length), blockMaxTemp Bs[m] < blockMinTemp Bs[m + 2]) :
    BlocksOrderedExternallyInc Bs := by
  intro r s hr hs hrs hpar
  obtain ⟨k, hk⟩ : ∃ k, s = r + 2 * k + 2 := by
    refine ⟨(s - r - 2) / 2, ?_⟩
    simp only [Nat.even_iff] at hpar
    omega
  subst hk
  induction k with
  | zero =>
    simpa using hadj r (by omega)
  | succ k ih =>
    have h1 := ih (by omega) (by omega) (by simp only [Nat.even_iff] at hpar ⊢; omega)
    have h2 := hadj (r + 2 * k + 2) (by omega)
    have hmid : blockMinTemp Bs[r + 2 * k + 2] ≤ blockMaxTemp Bs[r + 2 * k + 2] :=
      blockMinTemp_le_blockMaxTemp (hne _ (getElem_mem (by omega)))
    have hidx : r + 2 * (k + 1) + 2 = (r + 2 * k + 2) + 2 := by omega
    simp only [hidx]
    linarith [h1, h2, hmid]

private lemma blocksOrderedExternallyDec_of_adj {Bs : List (List (Job Bool))}
    (hne : ∀ B ∈ Bs, B ≠ [])
    (hadj : ∀ (m : ℕ) (hm : m + 2 < Bs.length), blockMaxTemp Bs[m + 2] < blockMinTemp Bs[m]) :
    BlocksOrderedExternallyDec Bs := by
  intro r s hr hs hrs hpar
  obtain ⟨k, hk⟩ : ∃ k, s = r + 2 * k + 2 := by
    refine ⟨(s - r - 2) / 2, ?_⟩
    simp only [Nat.even_iff] at hpar
    omega
  subst hk
  induction k with
  | zero =>
    simpa using hadj r (by omega)
  | succ k ih =>
    have h1 := ih (by omega) (by omega) (by simp only [Nat.even_iff] at hpar ⊢; omega)
    have h2 := hadj (r + 2 * k + 2) (by omega)
    have hmid : blockMinTemp Bs[r + 2 * k + 2] ≤ blockMaxTemp Bs[r + 2 * k + 2] :=
      blockMinTemp_le_blockMaxTemp (hne _ (getElem_mem (by omega)))
    have hidx : r + 2 * (k + 1) + 2 = (r + 2 * k + 2) + 2 := by omega
    simp only [hidx]
    linarith [h1, h2, hmid]

private lemma exists_opposite_adjacent_step {Bs : List (List (Job Bool))}
    (hdisj : BlocksDisjointTemp Bs)
    (hne : ∀ B ∈ Bs, B ≠ [])
    (hchain : Bs.IsChain
      (fun B₁ B₂ ↦ ∀ (h₁ : B₁ ≠ []) (h₂ : B₂ ≠ []), blockColor B₁ h₁ ≠ blockColor B₂ h₂))
    (hnot_inc : ¬ BlocksOrderedExternallyInc Bs)
    (hnot_dec : ¬ BlocksOrderedExternallyDec Bs) :
    ∃ (i : ℕ) (hi : i + 3 < Bs.length),
      (blockMaxTemp Bs[i] < blockMinTemp Bs[i + 2] ∧
        blockMaxTemp Bs[i + 3] < blockMinTemp Bs[i + 1]) ∨
      (blockMaxTemp Bs[i + 2] < blockMinTemp Bs[i] ∧
        blockMaxTemp Bs[i + 1] < blockMinTemp Bs[i + 3]) := by
  have hdisj_par := (blocksDisjointTemp_bool_iff hne hchain).mp hdisj
  have hstep_dichot : ∀ (m : ℕ) (hm : m + 2 < Bs.length),
      blockMaxTemp Bs[m] < blockMinTemp Bs[m + 2] ∨
        blockMaxTemp Bs[m + 2] < blockMinTemp Bs[m] := by
    intro m hm
    exact hdisj_par m (m + 2) (by omega) hm (by omega) (by simp [Nat.even_add])
  have hex_dec : ∃ (m₁ : ℕ) (hm₁ : m₁ + 2 < Bs.length),
      ¬ (blockMaxTemp Bs[m₁] < blockMinTemp Bs[m₁ + 2]) := by
    by_contra hall
    apply hnot_inc
    exact blocksOrderedExternallyInc_of_adj hne fun m hm ↦ by_contra fun h ↦ hall ⟨m, hm, h⟩
  have hex_inc : ∃ (m₂ : ℕ) (hm₂ : m₂ + 2 < Bs.length),
      blockMaxTemp Bs[m₂] < blockMinTemp Bs[m₂ + 2] := by
    by_contra hall
    apply hnot_dec
    refine blocksOrderedExternallyDec_of_adj hne fun m hm ↦ ?_
    rcases hstep_dichot m hm with h1 | h2
    · exact absurd h1 fun h ↦ hall ⟨m, hm, h⟩
    · exact h2
  obtain ⟨m₁, hm₁, hfalse₁⟩ := hex_dec
  obtain ⟨m₂, hm₂, htrue₂⟩ := hex_inc
  have hdiff : ∀ (d : ℕ) (a b : ℕ) (ha : a + 2 < Bs.length) (hb : b + 2 < Bs.length),
      (a ≤ b ∧ b - a = d ∨ b ≤ a ∧ a - b = d) →
      (blockMaxTemp Bs[a] < blockMinTemp Bs[a + 2] ↔
        ¬ (blockMaxTemp Bs[b] < blockMinTemp Bs[b + 2])) →
      ∃ (i : ℕ) (hi : i + 3 < Bs.length),
        (blockMaxTemp Bs[i] < blockMinTemp Bs[i + 2] ∧
          blockMaxTemp Bs[i + 3] < blockMinTemp Bs[i + 1]) ∨
        (blockMaxTemp Bs[i + 2] < blockMinTemp Bs[i] ∧
          blockMaxTemp Bs[i + 1] < blockMinTemp Bs[i + 3]) := by
    intro d
    induction d with
    | zero =>
      intro a b _ _ hrel hflip
      have hab : a = b := by omega
      subst hab
      tauto
    | succ d ih =>
      intro a b ha hb hrel hflip
      rcases hrel with ⟨hab, hsub⟩ | ⟨hba, hsub⟩
      · by_cases hmid : blockMaxTemp Bs[a + 1] < blockMinTemp Bs[a + 3]
        · by_cases ha_step : blockMaxTemp Bs[a] < blockMinTemp Bs[a + 2]
          · exact ih (a + 1) b (by omega) hb (Or.inl ⟨by omega, by omega⟩) (by tauto)
          · refine ⟨a, by omega, Or.inr ⟨?_, hmid⟩⟩
            rcases hstep_dichot a ha with h1 | h2
            · exact absurd h1 ha_step
            · exact h2
        · by_cases ha_step : blockMaxTemp Bs[a] < blockMinTemp Bs[a + 2]
          · refine ⟨a, by omega, Or.inl ⟨ha_step, ?_⟩⟩
            rcases hstep_dichot (a + 1) (by omega) with h1 | h2
            · exact absurd h1 hmid
            · exact h2
          · exact ih (a + 1) b (by omega) hb (Or.inl ⟨by omega, by omega⟩) (by tauto)
      · by_cases hmid : blockMaxTemp Bs[b + 1] < blockMinTemp Bs[b + 3]
        · by_cases hb_step : blockMaxTemp Bs[b] < blockMinTemp Bs[b + 2]
          · exact ih a (b + 1) ha (by omega) (Or.inr ⟨by omega, by omega⟩) (by tauto)
          · refine ⟨b, by omega, Or.inr ⟨?_, hmid⟩⟩
            rcases hstep_dichot b hb with h1 | h2
            · exact absurd h1 hb_step
            · exact h2
        · by_cases hb_step : blockMaxTemp Bs[b] < blockMinTemp Bs[b + 2]
          · refine ⟨b, by omega, Or.inl ⟨hb_step, ?_⟩⟩
            rcases hstep_dichot (b + 1) (by omega) with h1 | h2
            · exact absurd h1 hmid
            · exact h2
          · exact ih a (b + 1) ha (by omega) (Or.inr ⟨by omega, by omega⟩) (by tauto)
  rcases le_total m₁ m₂ with hle | hle
  · exact hdiff (m₂ - m₁) m₁ m₂ hm₁ hm₂ (Or.inl ⟨hle, rfl⟩) (by tauto)
  · exact hdiff (m₁ - m₂) m₁ m₂ hm₁ hm₂ (Or.inr ⟨hle, rfl⟩) (by tauto)

/-! ### Swapping Adjacent Opposite-Direction Blocks Reduces Block Count -/

private lemma exists_fewer_blocks_of_inc_dec_quad {P : Finset (Job Bool)} {S : List (Job Bool)}
    (hS : IsSchedule P S)
    (hsort : ∀ B ∈ blocks S, IsInternallySorted B)
    {i : ℕ} (hi : i + 3 < (blocks S).length)
    (hAC : blockMaxTemp (blocks S)[i] < blockMinTemp (blocks S)[i + 2])
    (hDB : blockMaxTemp (blocks S)[i + 3] < blockMinTemp (blocks S)[i + 1]) :
    ∃ S', IsImprovement P S S' ∧
      (∀ B ∈ blocks S', IsInternallySorted B) ∧
      BlocksDisjointTemp (blocks S') ∧
      (blocks S').length < (blocks S).length := by
  let pre := (blocks S).take i
  let A := (blocks S)[i]
  let B := (blocks S)[i + 1]
  let C := (blocks S)[i + 2]
  let D := (blocks S)[i + 3]
  let post := (blocks S).drop (i + 4)
  have hBs_split : blocks S = pre ++ A :: B :: C :: D :: post := by
    have h0 : (blocks S).take i ++ (blocks S).drop i = blocks S :=
      List.take_append_drop i (blocks S)
    have h1 : (blocks S).drop i = (blocks S)[i] :: (blocks S).drop (i + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have h2 : (blocks S).drop (i + 1) = (blocks S)[i + 1] :: (blocks S).drop (i + 2) :=
      List.drop_eq_getElem_cons (by omega)
    have h3 : (blocks S).drop (i + 2) = (blocks S)[i + 2] :: (blocks S).drop (i + 3) :=
      List.drop_eq_getElem_cons (by omega)
    have h4 : (blocks S).drop (i + 3) = (blocks S)[i + 3] :: (blocks S).drop (i + 4) :=
      List.drop_eq_getElem_cons hi
    rw [← h0, h1, h2, h3, h4]
  have hA_ne : A ≠ [] := blocks_mem_ne_nil (getElem_mem (by omega))
  have hB_ne : B ≠ [] := blocks_mem_ne_nil (getElem_mem (by omega))
  have hC_ne : C ≠ [] := blocks_mem_ne_nil (getElem_mem (by omega))
  have hD_ne : D ≠ [] := blocks_mem_ne_nil (getElem_mem hi)
  have hB_sort : IsInternallySorted B := hsort B (getElem_mem (by omega))
  have hC_sort : IsInternallySorted C := hsort C (getElem_mem (by omega))
  have hS_eq : S = (pre.flatten ++ A) ++ (B ++ C) ++ (D ++ post.flatten) := by
    rw [← blocks_flatten S, hBs_split]
    simp [append_assoc]
  have hB_dist : B.Pairwise (fun p q ↦ p.temp ≠ q.temp) := by
    have hsub : B.Sublist S := by
      rw [hS_eq]
      exact (sublist_append_left B C).trans
        ((sublist_append_right _ _).trans (sublist_append_left _ _))
    exact (hS.nodup.sublist hsub).pairwise_of_forall_ne fun p hp q hq hpq htemp ↦ by
      obtain ⟨c, hc⟩ := blocks_mem_monochromatic (getElem_mem (by omega) : B ∈ blocks S)
      apply hpq
      exact Prod.ext (by simpa [job_temp_apply] using htemp)
        (by simpa [job_color_apply] using (hc p hp).trans (hc q hq).symm)
  have hC_dist : C.Pairwise (fun p q ↦ p.temp ≠ q.temp) := by
    have hsub : C.Sublist S := by
      rw [hS_eq]
      exact (sublist_append_right B C).trans
        ((sublist_append_right _ _).trans (sublist_append_left _ _))
    exact (hS.nodup.sublist hsub).pairwise_of_forall_ne fun p hp q hq hpq htemp ↦ by
      obtain ⟨c, hc⟩ := blocks_mem_monochromatic (getElem_mem (by omega) : C ∈ blocks S)
      apply hpq
      exact Prod.ext (by simpa [job_temp_apply] using htemp)
        (by simpa [job_color_apply] using (hc p hp).trans (hc q hq).symm)
  let B_inc := sortBlockAsc B
  let C_dec := sortBlockDesc C
  let C_inc := sortBlockAsc C
  let B_dec := sortBlockDesc B
  have hB_inc_perm : B_inc.Perm B := sortBlockAsc_perm B
  have hC_dec_perm : C_dec.Perm C := sortBlockDesc_perm C
  have hC_inc_perm : C_inc.Perm C := sortBlockAsc_perm C
  have hB_dec_perm : B_dec.Perm B := sortBlockDesc_perm B
  have hB_inc_ne : B_inc ≠ [] := fun h ↦ hB_ne (List.length_eq_zero_iff.mp
    (hB_inc_perm.length_eq.symm.trans (by simp [h])))
  have hC_dec_ne : C_dec ≠ [] := fun h ↦ hC_ne (List.length_eq_zero_iff.mp
    (hC_dec_perm.length_eq.symm.trans (by simp [h])))
  have hC_inc_ne : C_inc ≠ [] := fun h ↦ hC_ne (List.length_eq_zero_iff.mp
    (hC_inc_perm.length_eq.symm.trans (by simp [h])))
  have hB_dec_ne : B_dec ≠ [] := fun h ↦ hB_ne (List.length_eq_zero_iff.mp
    (hB_dec_perm.length_eq.symm.trans (by simp [h])))
  have hB_inc_sort : IsInternallySortedInc B_inc := isInternallySortedInc_sortBlockAsc hB_dist
  have hC_dec_sort : IsInternallySortedDec C_dec := isInternallySortedDec_sortBlockDesc hC_dist
  have hC_inc_sort : IsInternallySortedInc C_inc := isInternallySortedInc_sortBlockAsc hC_dist
  have hB_dec_sort : IsInternallySortedDec B_dec := isInternallySortedDec_sortBlockDesc hB_dist
  let L₁ := pre.flatten ++ A
  let L₂ := D ++ post.flatten
  have hL₁_ne : L₁ ≠ [] := append_ne_nil_of_right_ne_nil pre.flatten hA_ne
  have hL₂_ne : L₂ ≠ [] := append_ne_nil_of_left_ne_nil hD_ne post.flatten
  have hL₁_last_eq : L₁.getLast hL₁_ne = A.getLast hA_ne := getLast_append_of_ne_nil _ hA_ne
  have hL₂_head_eq : L₂.head hL₂_ne = D.head hD_ne := head_append_of_ne_nil hD_ne
  have hC_head_gt : (L₁.getLast hL₁_ne).temp < (C.head hC_ne).temp := by
    rw [hL₁_last_eq]
    have h1 : (A.getLast hA_ne).temp ≤ blockMaxTemp A := le_blockMaxTemp_of_mem (getLast_mem hA_ne)
    have h2 : blockMinTemp C ≤ (C.head hC_ne).temp := blockMinTemp_le_of_mem (head_mem hC_ne)
    linarith [hAC]
  have hstep1 : totalTempChange (L₁ ++ B_inc ++ C ++ L₂) ≤ totalTempChange S := by
    have h := totalTempChange_orient_middle_inc hL₁_ne hB_ne
      (append_ne_nil_of_left_ne_nil hC_ne L₂) hB_dist hB_sort
      (by rwa [head_append_of_ne_nil hC_ne])
    have heq_s : L₁ ++ B ++ (C ++ L₂) = S := by simp [hS_eq, L₁, L₂, append_assoc]
    have heq_t : L₁ ++ sortBlockAsc B ++ (C ++ L₂) = L₁ ++ B_inc ++ C ++ L₂ := by
      simp [B_inc, append_assoc]
    rwa [heq_s, heq_t] at h
  have hB_inc_last_gt : (L₂.head hL₂_ne).temp < ((L₁ ++ B_inc).getLast
      (append_ne_nil_of_right_ne_nil L₁ hB_inc_ne)).temp := by
    have hmax_B : ((L₁ ++ B_inc).getLast (append_ne_nil_of_right_ne_nil L₁ hB_inc_ne)).temp =
        blockMaxTemp B := by
      rw [getLast_append_of_ne_nil _ hB_inc_ne, hB_inc_sort.getLast_temp_eq hB_inc_ne,
        blockMaxTemp_eq_of_perm hB_inc_perm]
    rw [hL₂_head_eq, hmax_B]
    have h1 : (D.head hD_ne).temp ≤ blockMaxTemp D := le_blockMaxTemp_of_mem (head_mem hD_ne)
    have hB_mm : blockMinTemp B ≤ blockMaxTemp B := blockMinTemp_le_blockMaxTemp hB_ne
    linarith [hDB, h1, hB_mm]
  have hstep2 : totalTempChange (L₁ ++ B_inc ++ C_dec ++ L₂) ≤ totalTempChange S := by
    have h := totalTempChange_orient_middle_dec (append_ne_nil_of_right_ne_nil L₁ hB_inc_ne)
      hC_ne hL₂_ne hC_dist hC_sort hB_inc_last_gt
    have heq_assoc : ((L₁ ++ B_inc) ++ sortBlockDesc C) ++ L₂ = L₁ ++ B_inc ++ C_dec ++ L₂ := by
      simp [C_dec, append_assoc]
    have heq_prev : ((L₁ ++ B_inc) ++ C) ++ L₂ = L₁ ++ B_inc ++ C ++ L₂ := by
      simp [append_assoc]
    rw [heq_assoc, heq_prev] at h
    exact h.trans hstep1
  let S_swap := L₁ ++ C_inc ++ B_dec ++ L₂
  have hT_swap : totalTempChange S_swap ≤ totalTempChange S := by
    have hbefore : totalTempChange (L₁ ++ B_inc ++ C_dec ++ L₂) =
        totalTempChange L₁ + |(B_inc.head hB_inc_ne).temp - (L₁.getLast hL₁_ne).temp| +
          totalTempChange B_inc + |(C_dec.head hC_dec_ne).temp - (B_inc.getLast hB_inc_ne).temp| +
          totalTempChange C_dec + |(L₂.head hL₂_ne).temp - (C_dec.getLast hC_dec_ne).temp| +
          totalTempChange L₂ := by
      rw [totalTempChange_append, totalTempChange_append, totalTempChange_append,
        tempJunctionCost_eq_of_ne_nil (append_ne_nil_of_right_ne_nil _ hC_dec_ne) hL₂_ne,
        tempJunctionCost_eq_of_ne_nil (append_ne_nil_of_right_ne_nil _ hB_inc_ne) hC_dec_ne,
        tempJunctionCost_eq_of_ne_nil hL₁_ne hB_inc_ne,
        getLast_append_of_ne_nil _ hC_dec_ne, getLast_append_of_ne_nil _ hB_inc_ne]
    have hafter : totalTempChange S_swap =
        totalTempChange L₁ + |(C_inc.head hC_inc_ne).temp - (L₁.getLast hL₁_ne).temp| +
          totalTempChange C_inc + |(B_dec.head hB_dec_ne).temp - (C_inc.getLast hC_inc_ne).temp| +
          totalTempChange B_dec + |(L₂.head hL₂_ne).temp - (B_dec.getLast hB_dec_ne).temp| +
          totalTempChange L₂ := by
      simp only [S_swap]
      rw [totalTempChange_append, totalTempChange_append, totalTempChange_append,
        tempJunctionCost_eq_of_ne_nil (append_ne_nil_of_right_ne_nil _ hB_dec_ne) hL₂_ne,
        tempJunctionCost_eq_of_ne_nil (append_ne_nil_of_right_ne_nil _ hC_inc_ne) hB_dec_ne,
        tempJunctionCost_eq_of_ne_nil hL₁_ne hC_inc_ne,
        getLast_append_of_ne_nil _ hB_dec_ne, getLast_append_of_ne_nil _ hC_inc_ne]
    have hTB_eq : totalTempChange B_dec = totalTempChange B_inc := by
      rw [lemma_internal_ordering_block_a_eq hB_dec_ne
            (isInternallySorted_iff.mpr (Or.inr hB_dec_sort)),
        lemma_internal_ordering_block_a_eq hB_inc_ne
            (isInternallySorted_iff.mpr (Or.inl hB_inc_sort)),
        blockMaxTemp_eq_of_perm hB_dec_perm, blockMinTemp_eq_of_perm hB_dec_perm,
        blockMaxTemp_eq_of_perm hB_inc_perm, blockMinTemp_eq_of_perm hB_inc_perm]
    have hTC_eq : totalTempChange C_inc = totalTempChange C_dec := by
      rw [lemma_internal_ordering_block_a_eq hC_inc_ne
            (isInternallySorted_iff.mpr (Or.inl hC_inc_sort)),
        lemma_internal_ordering_block_a_eq hC_dec_ne
            (isInternallySorted_iff.mpr (Or.inr hC_dec_sort)),
        blockMaxTemp_eq_of_perm hC_inc_perm, blockMinTemp_eq_of_perm hC_inc_perm,
        blockMaxTemp_eq_of_perm hC_dec_perm, blockMinTemp_eq_of_perm hC_dec_perm]
    have ha_lt_cmin : (L₁.getLast hL₁_ne).temp < blockMinTemp C := by
      rw [hL₁_last_eq]
      have h1 : (A.getLast hA_ne).temp ≤ blockMaxTemp A :=
        le_blockMaxTemp_of_mem (getLast_mem hA_ne)
      linarith [hAC]
    have hd_lt_bmin : (L₂.head hL₂_ne).temp < blockMinTemp B := by
      rw [hL₂_head_eq]
      have h1 : (D.head hD_ne).temp ≤ blockMaxTemp D := le_blockMaxTemp_of_mem (head_mem hD_ne)
      linarith [hDB]
    rw [hbefore] at hstep2
    rw [hafter, hTB_eq, hTC_eq,
      hC_inc_sort.head_temp_eq hC_inc_ne, hC_inc_sort.getLast_temp_eq hC_inc_ne,
      hB_dec_sort.head_temp_eq hB_dec_ne, hB_dec_sort.getLast_temp_eq hB_dec_ne,
      blockMinTemp_eq_of_perm hC_inc_perm, blockMaxTemp_eq_of_perm hC_inc_perm,
      blockMinTemp_eq_of_perm hB_dec_perm, blockMaxTemp_eq_of_perm hB_dec_perm]
    rw [hB_inc_sort.head_temp_eq hB_inc_ne, hB_inc_sort.getLast_temp_eq hB_inc_ne,
      hC_dec_sort.head_temp_eq hC_dec_ne, hC_dec_sort.getLast_temp_eq hC_dec_ne,
      blockMinTemp_eq_of_perm hB_inc_perm, blockMaxTemp_eq_of_perm hB_inc_perm,
      blockMinTemp_eq_of_perm hC_dec_perm, blockMaxTemp_eq_of_perm hC_dec_perm] at hstep2
    have hmid_eq : |blockMaxTemp B - blockMaxTemp C| = |blockMaxTemp C - blockMaxTemp B| :=
      abs_sub_comm _ _
    have h1_abs : |blockMinTemp C - (L₁.getLast hL₁_ne).temp| =
        blockMinTemp C - (L₁.getLast hL₁_ne).temp := abs_of_pos (sub_pos.mpr ha_lt_cmin)
    have h2_abs := abs_of_neg (sub_neg.mpr hd_lt_bmin)
    have h3_abs : blockMinTemp B - (L₁.getLast hL₁_ne).temp ≤
        |blockMinTemp B - (L₁.getLast hL₁_ne).temp| := le_abs_self _
    have h4_abs := neg_le_abs ((L₂.head hL₂_ne).temp - blockMinTemp C)
    linarith
  have hS_swap_perm : S_swap.Perm S := by
    have hp1 : (L₁ ++ (C_inc ++ B_dec) ++ L₂).Perm (L₁ ++ (B ++ C) ++ L₂) := by
      have hpCB : (C_inc ++ B_dec).Perm (B ++ C) :=
        (hC_inc_perm.append hB_dec_perm).trans List.perm_append_comm
      exact ((Perm.refl L₁).append hpCB).append (Perm.refl L₂)
    have heq1 : L₁ ++ (C_inc ++ B_dec) ++ L₂ = S_swap := by simp [S_swap, append_assoc]
    have heq2 : L₁ ++ (B ++ C) ++ L₂ = S := by simp [hS_eq, L₁, L₂, append_assoc]
    rwa [heq1, heq2] at hp1
  have hS_swap_sched : IsSchedule P S_swap := hS.perm hS_swap_perm
  have hcol_AC : ∀ p ∈ A ++ C_inc, p.color = blockColor A hA_ne := by
    obtain ⟨cA, hcA⟩ := blocks_mem_monochromatic (getElem_mem (by omega) : A ∈ blocks S)
    obtain ⟨cC, hcC⟩ := blocks_mem_monochromatic (getElem_mem (by omega) : C ∈ blocks S)
    have heven : Even i ↔ Even (i + 2) := by simp [Nat.even_add]
    have hbc_eq : blockColor A hA_ne = blockColor C hC_ne :=
      (bool_blockColor_eq_iff_even_iff (fun _ hB ↦ blocks_mem_ne_nil hB)
        (blocks_isChain_color_ne S) (by omega) (by omega)).mpr heven
    have hcA_eq : cA = blockColor A hA_ne := by
      rw [blockColor_apply]; exact (hcA _ (head_mem hA_ne)).symm
    have hcC_eq : cC = blockColor C hC_ne := by
      rw [blockColor_apply]; exact (hcC _ (head_mem hC_ne)).symm
    intro p hp
    rcases mem_append.mp hp with hp1 | hp2
    · exact (hcA p hp1).trans hcA_eq
    · exact ((hcC p (hC_inc_perm.mem_iff.mp hp2)).trans hcC_eq).trans hbc_eq.symm
  have hcol_BD : ∀ p ∈ B_dec ++ D, p.color = blockColor B hB_ne := by
    obtain ⟨cB, hcB⟩ := blocks_mem_monochromatic (getElem_mem (by omega) : B ∈ blocks S)
    obtain ⟨cD, hcD⟩ := blocks_mem_monochromatic (getElem_mem hi : D ∈ blocks S)
    have heven : Even (i + 1) ↔ Even (i + 3) := by
      have : i + 3 = (i + 1) + 2 := by omega
      rw [this]; simp [Nat.even_add]
    have hbc_eq : blockColor B hB_ne = blockColor D hD_ne :=
      (bool_blockColor_eq_iff_even_iff (fun _ hB ↦ blocks_mem_ne_nil hB)
        (blocks_isChain_color_ne S) (by omega) hi).mpr heven
    have hcB_eq : cB = blockColor B hB_ne := by
      rw [blockColor_apply]; exact (hcB _ (head_mem hB_ne)).symm
    have hcD_eq : cD = blockColor D hD_ne := by
      rw [blockColor_apply]; exact (hcD _ (head_mem hD_ne)).symm
    intro p hp
    rcases mem_append.mp hp with hp1 | hp2
    · exact (hcB p (hB_dec_perm.mem_iff.mp hp1)).trans hcB_eq
    · exact ((hcD p hp2).trans hcD_eq).trans hbc_eq.symm
  let Bs_merged := pre ++ (A ++ C_inc) :: (B_dec ++ D) :: post
  have hmerged_flat : Bs_merged.flatten = S_swap := by
    simp [Bs_merged, S_swap, L₁, L₂, append_assoc]
  have hmerged_len : Bs_merged.length + 2 = (blocks S).length := by
    have hlen_split := congrArg List.length hBs_split
    simp only [Bs_merged, length_append, length_cons] at hlen_split ⊢
    omega
  have hC_swap_le : totalColorChange S_swap + 2 ≤ (blocks S).length := by
    have hle := totalColorChange_flatten_le Bs_merged (fun X hX ↦ by
      simp only [Bs_merged, mem_append, List.mem_cons] at hX
      rcases hX with h1 | h2 | h3 | h4
      · have hmem : X ∈ blocks S := List.mem_of_mem_take h1
        exact ⟨blocks_mem_ne_nil hmem, blocks_mem_monochromatic hmem⟩
      · subst h2
        exact ⟨append_ne_nil_of_left_ne_nil hA_ne C_inc, blockColor A hA_ne, hcol_AC⟩
      · subst h3
        exact ⟨append_ne_nil_of_right_ne_nil B_dec hD_ne, blockColor B hB_ne, hcol_BD⟩
      · have hmem : X ∈ blocks S := List.mem_of_mem_drop h4
        exact ⟨blocks_mem_ne_nil hmem, blocks_mem_monochromatic hmem⟩)
    rw [hmerged_flat] at hle
    omega
  obtain ⟨S', hS'_imp, hS'_sort, hS'_disj⟩ := lemma_no_intersection_blocks hS_swap_sched
  have hS_ne : S ≠ [] := fun hs ↦ by
    have h0 : (blocks S).length = 0 := by simp [hs]
    omega
  have hS'_ne : S' ≠ [] := fun h ↦ by
    have hp : S'.Perm S := ((isSchedule_def P S').mp (isImprovement_iff.mp hS'_imp).1).trans
      ((isSchedule_def P S).mp hS).symm
    have hlen := hp.length_eq
    rw [h, length_nil] at hlen
    exact hS_ne (length_eq_zero_iff.mp hlen.symm)
  have hS'_blocks_lt : (blocks S').length < (blocks S).length := by
    rw [blocks_length_eq_succ_totalColorChange hS'_ne]
    have hC_le := (isImprovement_iff.mp hS'_imp).2.2
    omega
  have hS_imp_swap : IsImprovement P S S_swap :=
    isImprovement_iff.mpr ⟨hS_swap_sched, hT_swap, by
      rw [blocks_length_eq_succ_totalColorChange hS_ne] at hC_swap_le
      omega⟩
  exact ⟨S', hS_imp_swap.trans hS'_imp, hS'_sort, hS'_disj, hS'_blocks_lt⟩

private lemma exists_fewer_blocks_of_dec_inc_quad {P : Finset (Job Bool)} {S : List (Job Bool)}
    (hS : IsSchedule P S)
    (hsort : ∀ B ∈ blocks S, IsInternallySorted B)
    {i : ℕ} (hi : i + 3 < (blocks S).length)
    (hCA : blockMaxTemp (blocks S)[i + 2] < blockMinTemp (blocks S)[i])
    (hBD : blockMaxTemp (blocks S)[i + 1] < blockMinTemp (blocks S)[i + 3]) :
    ∃ S', IsImprovement P S S' ∧
      (∀ B ∈ blocks S', IsInternallySorted B) ∧
      BlocksDisjointTemp (blocks S') ∧
      (blocks S').length < (blocks S).length := by
  let pre := (blocks S).take i
  let A := (blocks S)[i]
  let B := (blocks S)[i + 1]
  let C := (blocks S)[i + 2]
  let D := (blocks S)[i + 3]
  let post := (blocks S).drop (i + 4)
  have hBs_split : blocks S = pre ++ A :: B :: C :: D :: post := by
    have h0 : (blocks S).take i ++ (blocks S).drop i = blocks S :=
      List.take_append_drop i (blocks S)
    have h1 : (blocks S).drop i = (blocks S)[i] :: (blocks S).drop (i + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have h2 : (blocks S).drop (i + 1) = (blocks S)[i + 1] :: (blocks S).drop (i + 2) :=
      List.drop_eq_getElem_cons (by omega)
    have h3 : (blocks S).drop (i + 2) = (blocks S)[i + 2] :: (blocks S).drop (i + 3) :=
      List.drop_eq_getElem_cons (by omega)
    have h4 : (blocks S).drop (i + 3) = (blocks S)[i + 3] :: (blocks S).drop (i + 4) :=
      List.drop_eq_getElem_cons hi
    rw [← h0, h1, h2, h3, h4]
  have hA_ne : A ≠ [] := blocks_mem_ne_nil (getElem_mem (by omega))
  have hB_ne : B ≠ [] := blocks_mem_ne_nil (getElem_mem (by omega))
  have hC_ne : C ≠ [] := blocks_mem_ne_nil (getElem_mem (by omega))
  have hD_ne : D ≠ [] := blocks_mem_ne_nil (getElem_mem hi)
  have hB_sort : IsInternallySorted B := hsort B (getElem_mem (by omega))
  have hC_sort : IsInternallySorted C := hsort C (getElem_mem (by omega))
  have hS_eq : S = (pre.flatten ++ A) ++ (B ++ C) ++ (D ++ post.flatten) := by
    rw [← blocks_flatten S, hBs_split]
    simp [append_assoc]
  have hB_dist : B.Pairwise (fun p q ↦ p.temp ≠ q.temp) := by
    have hsub : B.Sublist S := by
      rw [hS_eq]
      exact (sublist_append_left B C).trans
        ((sublist_append_right _ _).trans (sublist_append_left _ _))
    exact (hS.nodup.sublist hsub).pairwise_of_forall_ne fun p hp q hq hpq htemp ↦ by
      obtain ⟨c, hc⟩ := blocks_mem_monochromatic (getElem_mem (by omega) : B ∈ blocks S)
      apply hpq
      exact Prod.ext (by simpa [job_temp_apply] using htemp)
        (by simpa [job_color_apply] using (hc p hp).trans (hc q hq).symm)
  have hC_dist : C.Pairwise (fun p q ↦ p.temp ≠ q.temp) := by
    have hsub : C.Sublist S := by
      rw [hS_eq]
      exact (sublist_append_right B C).trans
        ((sublist_append_right _ _).trans (sublist_append_left _ _))
    exact (hS.nodup.sublist hsub).pairwise_of_forall_ne fun p hp q hq hpq htemp ↦ by
      obtain ⟨c, hc⟩ := blocks_mem_monochromatic (getElem_mem (by omega) : C ∈ blocks S)
      apply hpq
      exact Prod.ext (by simpa [job_temp_apply] using htemp)
        (by simpa [job_color_apply] using (hc p hp).trans (hc q hq).symm)
  let B_dec := sortBlockDesc B
  let C_inc := sortBlockAsc C
  let C_dec := sortBlockDesc C
  let B_inc := sortBlockAsc B
  have hB_dec_perm : B_dec.Perm B := sortBlockDesc_perm B
  have hC_inc_perm : C_inc.Perm C := sortBlockAsc_perm C
  have hC_dec_perm : C_dec.Perm C := sortBlockDesc_perm C
  have hB_inc_perm : B_inc.Perm B := sortBlockAsc_perm B
  have hB_dec_ne : B_dec ≠ [] := fun h ↦ hB_ne (List.length_eq_zero_iff.mp
    (hB_dec_perm.length_eq.symm.trans (by simp [h])))
  have hC_inc_ne : C_inc ≠ [] := fun h ↦ hC_ne (List.length_eq_zero_iff.mp
    (hC_inc_perm.length_eq.symm.trans (by simp [h])))
  have hC_dec_ne : C_dec ≠ [] := fun h ↦ hC_ne (List.length_eq_zero_iff.mp
    (hC_dec_perm.length_eq.symm.trans (by simp [h])))
  have hB_inc_ne : B_inc ≠ [] := fun h ↦ hB_ne (List.length_eq_zero_iff.mp
    (hB_inc_perm.length_eq.symm.trans (by simp [h])))
  have hB_dec_sort : IsInternallySortedDec B_dec := isInternallySortedDec_sortBlockDesc hB_dist
  have hC_inc_sort : IsInternallySortedInc C_inc := isInternallySortedInc_sortBlockAsc hC_dist
  have hC_dec_sort : IsInternallySortedDec C_dec := isInternallySortedDec_sortBlockDesc hC_dist
  have hB_inc_sort : IsInternallySortedInc B_inc := isInternallySortedInc_sortBlockAsc hB_dist
  let L₁ := pre.flatten ++ A
  let L₂ := D ++ post.flatten
  have hL₁_ne : L₁ ≠ [] := append_ne_nil_of_right_ne_nil pre.flatten hA_ne
  have hL₂_ne : L₂ ≠ [] := append_ne_nil_of_left_ne_nil hD_ne post.flatten
  have hL₁_last_eq : L₁.getLast hL₁_ne = A.getLast hA_ne := getLast_append_of_ne_nil _ hA_ne
  have hL₂_head_eq : L₂.head hL₂_ne = D.head hD_ne := head_append_of_ne_nil hD_ne
  have hC_head_lt : (C.head hC_ne).temp < (L₁.getLast hL₁_ne).temp := by
    rw [hL₁_last_eq]
    have h1 : blockMinTemp A ≤ (A.getLast hA_ne).temp := blockMinTemp_le_of_mem (getLast_mem hA_ne)
    have h2 : (C.head hC_ne).temp ≤ blockMaxTemp C := le_blockMaxTemp_of_mem (head_mem hC_ne)
    linarith [hCA]
  have hstep1 : totalTempChange (L₁ ++ B_dec ++ C ++ L₂) ≤ totalTempChange S := by
    have h := totalTempChange_orient_middle_dec hL₁_ne hB_ne
      (append_ne_nil_of_left_ne_nil hC_ne L₂) hB_dist hB_sort
      (by rwa [head_append_of_ne_nil hC_ne])
    have heq_s : L₁ ++ B ++ (C ++ L₂) = S := by simp [hS_eq, L₁, L₂, append_assoc]
    have heq_t : L₁ ++ sortBlockDesc B ++ (C ++ L₂) = L₁ ++ B_dec ++ C ++ L₂ := by
      simp [B_dec, append_assoc]
    rwa [heq_s, heq_t] at h
  have hB_dec_last_lt : ((L₁ ++ B_dec).getLast
      (append_ne_nil_of_right_ne_nil L₁ hB_dec_ne)).temp < (L₂.head hL₂_ne).temp := by
    have hmin_B : ((L₁ ++ B_dec).getLast (append_ne_nil_of_right_ne_nil L₁ hB_dec_ne)).temp =
        blockMinTemp B := by
      rw [getLast_append_of_ne_nil _ hB_dec_ne, hB_dec_sort.getLast_temp_eq hB_dec_ne,
        blockMinTemp_eq_of_perm hB_dec_perm]
    rw [hL₂_head_eq, hmin_B]
    have h1 : blockMinTemp D ≤ (D.head hD_ne).temp := blockMinTemp_le_of_mem (head_mem hD_ne)
    have hB_mm : blockMinTemp B ≤ blockMaxTemp B := blockMinTemp_le_blockMaxTemp hB_ne
    linarith [hBD, h1, hB_mm]
  have hstep2 : totalTempChange (L₁ ++ B_dec ++ C_inc ++ L₂) ≤ totalTempChange S := by
    have h := totalTempChange_orient_middle_inc (append_ne_nil_of_right_ne_nil L₁ hB_dec_ne)
      hC_ne hL₂_ne hC_dist hC_sort hB_dec_last_lt
    have heq_assoc : ((L₁ ++ B_dec) ++ sortBlockAsc C) ++ L₂ = L₁ ++ B_dec ++ C_inc ++ L₂ := by
      simp [C_inc, append_assoc]
    have heq_prev : ((L₁ ++ B_dec) ++ C) ++ L₂ = L₁ ++ B_dec ++ C ++ L₂ := by
      simp [append_assoc]
    rw [heq_assoc, heq_prev] at h
    exact h.trans hstep1
  let S_swap := L₁ ++ C_dec ++ B_inc ++ L₂
  have hT_swap : totalTempChange S_swap ≤ totalTempChange S := by
    have hbefore : totalTempChange (L₁ ++ B_dec ++ C_inc ++ L₂) =
        totalTempChange L₁ + |(B_dec.head hB_dec_ne).temp - (L₁.getLast hL₁_ne).temp| +
          totalTempChange B_dec + |(C_inc.head hC_inc_ne).temp - (B_dec.getLast hB_dec_ne).temp| +
          totalTempChange C_inc + |(L₂.head hL₂_ne).temp - (C_inc.getLast hC_inc_ne).temp| +
          totalTempChange L₂ := by
      rw [totalTempChange_append, totalTempChange_append, totalTempChange_append,
        tempJunctionCost_eq_of_ne_nil (append_ne_nil_of_right_ne_nil _ hC_inc_ne) hL₂_ne,
        tempJunctionCost_eq_of_ne_nil (append_ne_nil_of_right_ne_nil _ hB_dec_ne) hC_inc_ne,
        tempJunctionCost_eq_of_ne_nil hL₁_ne hB_dec_ne,
        getLast_append_of_ne_nil _ hC_inc_ne, getLast_append_of_ne_nil _ hB_dec_ne]
    have hafter : totalTempChange S_swap =
        totalTempChange L₁ + |(C_dec.head hC_dec_ne).temp - (L₁.getLast hL₁_ne).temp| +
          totalTempChange C_dec + |(B_inc.head hB_inc_ne).temp - (C_dec.getLast hC_dec_ne).temp| +
          totalTempChange B_inc + |(L₂.head hL₂_ne).temp - (B_inc.getLast hB_inc_ne).temp| +
          totalTempChange L₂ := by
      simp only [S_swap]
      rw [totalTempChange_append, totalTempChange_append, totalTempChange_append,
        tempJunctionCost_eq_of_ne_nil (append_ne_nil_of_right_ne_nil _ hB_inc_ne) hL₂_ne,
        tempJunctionCost_eq_of_ne_nil (append_ne_nil_of_right_ne_nil _ hC_dec_ne) hB_inc_ne,
        tempJunctionCost_eq_of_ne_nil hL₁_ne hC_dec_ne,
        getLast_append_of_ne_nil _ hB_inc_ne, getLast_append_of_ne_nil _ hC_dec_ne]
    have hTB_eq : totalTempChange B_inc = totalTempChange B_dec := by
      rw [lemma_internal_ordering_block_a_eq hB_inc_ne
            (isInternallySorted_iff.mpr (Or.inl hB_inc_sort)),
        lemma_internal_ordering_block_a_eq hB_dec_ne
            (isInternallySorted_iff.mpr (Or.inr hB_dec_sort)),
        blockMaxTemp_eq_of_perm hB_inc_perm, blockMinTemp_eq_of_perm hB_inc_perm,
        blockMaxTemp_eq_of_perm hB_dec_perm, blockMinTemp_eq_of_perm hB_dec_perm]
    have hTC_eq : totalTempChange C_dec = totalTempChange C_inc := by
      rw [lemma_internal_ordering_block_a_eq hC_dec_ne
            (isInternallySorted_iff.mpr (Or.inr hC_dec_sort)),
        lemma_internal_ordering_block_a_eq hC_inc_ne
            (isInternallySorted_iff.mpr (Or.inl hC_inc_sort)),
        blockMaxTemp_eq_of_perm hC_dec_perm, blockMinTemp_eq_of_perm hC_dec_perm,
        blockMaxTemp_eq_of_perm hC_inc_perm, blockMinTemp_eq_of_perm hC_inc_perm]
    have hcmax_lt_a : blockMaxTemp C < (L₁.getLast hL₁_ne).temp := by
      rw [hL₁_last_eq]
      have h1 : blockMinTemp A ≤ (A.getLast hA_ne).temp :=
        blockMinTemp_le_of_mem (getLast_mem hA_ne)
      linarith [hCA]
    have hbmax_lt_d : blockMaxTemp B < (L₂.head hL₂_ne).temp := by
      rw [hL₂_head_eq]
      have h1 : blockMinTemp D ≤ (D.head hD_ne).temp := blockMinTemp_le_of_mem (head_mem hD_ne)
      linarith [hBD]
    rw [hbefore] at hstep2
    rw [hafter, hTB_eq, hTC_eq,
      hC_dec_sort.head_temp_eq hC_dec_ne, hC_dec_sort.getLast_temp_eq hC_dec_ne,
      hB_inc_sort.head_temp_eq hB_inc_ne, hB_inc_sort.getLast_temp_eq hB_inc_ne,
      blockMinTemp_eq_of_perm hC_dec_perm, blockMaxTemp_eq_of_perm hC_dec_perm,
      blockMinTemp_eq_of_perm hB_inc_perm, blockMaxTemp_eq_of_perm hB_inc_perm]
    rw [hB_dec_sort.head_temp_eq hB_dec_ne, hB_dec_sort.getLast_temp_eq hB_dec_ne,
      hC_inc_sort.head_temp_eq hC_inc_ne, hC_inc_sort.getLast_temp_eq hC_inc_ne,
      blockMinTemp_eq_of_perm hB_dec_perm, blockMaxTemp_eq_of_perm hB_dec_perm,
      blockMinTemp_eq_of_perm hC_inc_perm, blockMaxTemp_eq_of_perm hC_inc_perm] at hstep2
    have hmid_eq : |blockMinTemp B - blockMinTemp C| = |blockMinTemp C - blockMinTemp B| :=
      abs_sub_comm _ _
    have h1_abs := abs_of_neg (sub_neg.mpr hcmax_lt_a)
    have h2_abs : |(L₂.head hL₂_ne).temp - blockMaxTemp B| =
        (L₂.head hL₂_ne).temp - blockMaxTemp B := abs_of_pos (sub_pos.mpr hbmax_lt_d)
    have h3_abs := neg_le_abs (blockMaxTemp B - (L₁.getLast hL₁_ne).temp)
    have h4_abs : (L₂.head hL₂_ne).temp - blockMaxTemp C ≤
        |(L₂.head hL₂_ne).temp - blockMaxTemp C| := le_abs_self _
    linarith
  have hS_swap_perm : S_swap.Perm S := by
    have hp1 : (L₁ ++ (C_dec ++ B_inc) ++ L₂).Perm (L₁ ++ (B ++ C) ++ L₂) := by
      have hpCB : (C_dec ++ B_inc).Perm (B ++ C) :=
        (hC_dec_perm.append hB_inc_perm).trans List.perm_append_comm
      exact ((Perm.refl L₁).append hpCB).append (Perm.refl L₂)
    have heq1 : L₁ ++ (C_dec ++ B_inc) ++ L₂ = S_swap := by simp [S_swap, append_assoc]
    have heq2 : L₁ ++ (B ++ C) ++ L₂ = S := by simp [hS_eq, L₁, L₂, append_assoc]
    rwa [heq1, heq2] at hp1
  have hS_swap_sched : IsSchedule P S_swap := hS.perm hS_swap_perm
  have hcol_AC : ∀ p ∈ A ++ C_dec, p.color = blockColor A hA_ne := by
    obtain ⟨cA, hcA⟩ := blocks_mem_monochromatic (getElem_mem (by omega) : A ∈ blocks S)
    obtain ⟨cC, hcC⟩ := blocks_mem_monochromatic (getElem_mem (by omega) : C ∈ blocks S)
    have heven : Even i ↔ Even (i + 2) := by simp [Nat.even_add]
    have hbc_eq : blockColor A hA_ne = blockColor C hC_ne :=
      (bool_blockColor_eq_iff_even_iff (fun _ hB ↦ blocks_mem_ne_nil hB)
        (blocks_isChain_color_ne S) (by omega) (by omega)).mpr heven
    have hcA_eq : cA = blockColor A hA_ne := by
      rw [blockColor_apply]; exact (hcA _ (head_mem hA_ne)).symm
    have hcC_eq : cC = blockColor C hC_ne := by
      rw [blockColor_apply]; exact (hcC _ (head_mem hC_ne)).symm
    intro p hp
    rcases mem_append.mp hp with hp1 | hp2
    · exact (hcA p hp1).trans hcA_eq
    · exact ((hcC p (hC_dec_perm.mem_iff.mp hp2)).trans hcC_eq).trans hbc_eq.symm
  have hcol_BD : ∀ p ∈ B_inc ++ D, p.color = blockColor B hB_ne := by
    obtain ⟨cB, hcB⟩ := blocks_mem_monochromatic (getElem_mem (by omega) : B ∈ blocks S)
    obtain ⟨cD, hcD⟩ := blocks_mem_monochromatic (getElem_mem hi : D ∈ blocks S)
    have heven : Even (i + 1) ↔ Even (i + 3) := by
      have : i + 3 = (i + 1) + 2 := by omega
      rw [this]; simp [Nat.even_add]
    have hbc_eq : blockColor B hB_ne = blockColor D hD_ne :=
      (bool_blockColor_eq_iff_even_iff (fun _ hB ↦ blocks_mem_ne_nil hB)
        (blocks_isChain_color_ne S) (by omega) hi).mpr heven
    have hcB_eq : cB = blockColor B hB_ne := by
      rw [blockColor_apply]; exact (hcB _ (head_mem hB_ne)).symm
    have hcD_eq : cD = blockColor D hD_ne := by
      rw [blockColor_apply]; exact (hcD _ (head_mem hD_ne)).symm
    intro p hp
    rcases mem_append.mp hp with hp1 | hp2
    · exact (hcB p (hB_inc_perm.mem_iff.mp hp1)).trans hcB_eq
    · exact ((hcD p hp2).trans hcD_eq).trans hbc_eq.symm
  let Bs_merged := pre ++ (A ++ C_dec) :: (B_inc ++ D) :: post
  have hmerged_flat : Bs_merged.flatten = S_swap := by
    simp [Bs_merged, S_swap, L₁, L₂, append_assoc]
  have hmerged_len : Bs_merged.length + 2 = (blocks S).length := by
    have hlen_split := congrArg List.length hBs_split
    simp only [Bs_merged, length_append, length_cons] at hlen_split ⊢
    omega
  have hC_swap_le : totalColorChange S_swap + 2 ≤ (blocks S).length := by
    have hle := totalColorChange_flatten_le Bs_merged (fun X hX ↦ by
      simp only [Bs_merged, mem_append, List.mem_cons] at hX
      rcases hX with h1 | h2 | h3 | h4
      · have hmem : X ∈ blocks S := List.mem_of_mem_take h1
        exact ⟨blocks_mem_ne_nil hmem, blocks_mem_monochromatic hmem⟩
      · subst h2
        exact ⟨append_ne_nil_of_left_ne_nil hA_ne C_dec, blockColor A hA_ne, hcol_AC⟩
      · subst h3
        exact ⟨append_ne_nil_of_right_ne_nil B_inc hD_ne, blockColor B hB_ne, hcol_BD⟩
      · have hmem : X ∈ blocks S := List.mem_of_mem_drop h4
        exact ⟨blocks_mem_ne_nil hmem, blocks_mem_monochromatic hmem⟩)
    rw [hmerged_flat] at hle
    omega
  obtain ⟨S', hS'_imp, hS'_sort, hS'_disj⟩ := lemma_no_intersection_blocks hS_swap_sched
  have hS_ne : S ≠ [] := fun hs ↦ by
    have h0 : (blocks S).length = 0 := by simp [hs]
    omega
  have hS'_ne : S' ≠ [] := fun h ↦ by
    have hp : S'.Perm S := ((isSchedule_def P S').mp (isImprovement_iff.mp hS'_imp).1).trans
      ((isSchedule_def P S).mp hS).symm
    have hlen := hp.length_eq
    rw [h, length_nil] at hlen
    exact hS_ne (length_eq_zero_iff.mp hlen.symm)
  have hS'_blocks_lt : (blocks S').length < (blocks S).length := by
    rw [blocks_length_eq_succ_totalColorChange hS'_ne]
    have hC_le := (isImprovement_iff.mp hS'_imp).2.2
    omega
  have hS_imp_swap : IsImprovement P S S_swap :=
    isImprovement_iff.mpr ⟨hS_swap_sched, hT_swap, by
      rw [blocks_length_eq_succ_totalColorChange hS_ne] at hC_swap_le
      omega⟩
  exact ⟨S', hS_imp_swap.trans hS'_imp, hS'_sort, hS'_disj, hS'_blocks_lt⟩

/-! ### Lemma 3.4: External Increasing Ordering of Same-Colored Blocks -/

/-- **Lemma 3.4**: any two-color schedule `S` of `P` can
be improved to a schedule `S'` whose maximal monochromatic blocks are internally sorted, pairwise
disjoint in process temperature within each color class, and externally sorted in strictly
increasing order within each color class. -/
theorem lemma_blocks_ordered_externally {P : Finset (Job Bool)} {S : List (Job Bool)}
    (hS : IsSchedule P S) :
    ∃ S', IsImprovement P S S' ∧
      (∀ B ∈ blocks S', IsInternallySorted B) ∧
      BlocksDisjointTemp (blocks S') ∧
      BlocksOrderedExternallyInc (blocks S') := by
  obtain ⟨S₀, hS₀_imp, hS₀_sort, hS₀_disj⟩ := lemma_no_intersection_blocks hS
  have hS₀_sched : IsSchedule P S₀ := (isImprovement_iff.mp hS₀_imp).1
  have hind : ∀ (n : ℕ) (S_curr : List (Job Bool)),
      (blocks S_curr).length = n →
      IsSchedule P S_curr →
      (∀ B ∈ blocks S_curr, IsInternallySorted B) →
      BlocksDisjointTemp (blocks S_curr) →
      ∃ S', IsImprovement P S_curr S' ∧
        (∀ B ∈ blocks S', IsInternallySorted B) ∧
        BlocksDisjointTemp (blocks S') ∧
        BlocksOrderedExternallyInc (blocks S') := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S_curr hn hS_curr hsort_curr hdisj_curr
      by_cases hinc : BlocksOrderedExternallyInc (blocks S_curr)
      · exact ⟨S_curr, IsImprovement.refl hS_curr, hsort_curr, hdisj_curr, hinc⟩
      · by_cases hdec : BlocksOrderedExternallyDec (blocks S_curr)
        · exact ⟨S_curr.reverse, IsImprovement.reverse hS_curr,
            blocks_reverse_isInternallySorted hsort_curr,
            blocksDisjointTemp_reverse_of hdisj_curr,
            blocksOrderedExternallyInc_reverse_of_dec hdec⟩
        · obtain ⟨i, hi, hquad⟩ := exists_opposite_adjacent_step hdisj_curr
            (fun _ hB ↦ blocks_mem_ne_nil hB) (blocks_isChain_color_ne S_curr) hinc hdec
          rcases hquad with ⟨hAC, hDB⟩ | ⟨hCA, hBD⟩
          · obtain ⟨S_next, hstep_imp, hsort_next, hdisj_next, hlen_lt⟩ :=
              exists_fewer_blocks_of_inc_dec_quad hS_curr hsort_curr hi hAC hDB
            have hSnext_sched : IsSchedule P S_next := (isImprovement_iff.mp hstep_imp).1
            obtain ⟨S', hrec_imp, hsort', hdisj', hext'⟩ :=
              ih (blocks S_next).length (hn ▸ hlen_lt) S_next rfl
                hSnext_sched hsort_next hdisj_next
            exact ⟨S', hstep_imp.trans hrec_imp, hsort', hdisj', hext'⟩
          · obtain ⟨S_next, hstep_imp, hsort_next, hdisj_next, hlen_lt⟩ :=
              exists_fewer_blocks_of_dec_inc_quad hS_curr hsort_curr hi hCA hBD
            have hSnext_sched : IsSchedule P S_next := (isImprovement_iff.mp hstep_imp).1
            obtain ⟨S', hrec_imp, hsort', hdisj', hext'⟩ :=
              ih (blocks S_next).length (hn ▸ hlen_lt) S_next rfl
                hSnext_sched hsort_next hdisj_next
            exact ⟨S', hstep_imp.trans hrec_imp, hsort', hdisj', hext'⟩
  obtain ⟨S', hS'_imp, hS'_sort, hS'_disj, hS'_ext⟩ :=
    hind (blocks S₀).length S₀ rfl hS₀_sched hS₀_sort hS₀_disj
  exact ⟨S', hS₀_imp.trans hS'_imp, hS'_sort, hS'_disj, hS'_ext⟩

/-! ### Theorem 3.1: Canonical Structure of Optimal Two-Color Schedules -/

private lemma orient_inner_block_step {P : Finset (Job Bool)} {S : List (Job Bool)}
    (hS : IsSchedule P S)
    (hsort : ∀ B ∈ blocks S, IsInternallySorted B)
    (hdisj : BlocksDisjointTemp (blocks S))
    (hext : BlocksOrderedExternallyInc (blocks S))
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 < (blocks S).length) :
    ∃ S', IsImprovement P S S' ∧
      totalColorChange S' = totalColorChange S ∧
      (∀ B ∈ blocks S', IsInternallySorted B) ∧
      BlocksDisjointTemp (blocks S') ∧
      BlocksOrderedExternallyInc (blocks S') ∧
      (blocks S').length = (blocks S).length ∧
      (∀ (m : ℕ) (hm : m < (blocks S').length) (hm_orig : m < (blocks S).length),
        m ≠ j → (blocks S')[m] = (blocks S)[m]) ∧
      ∃ (hj' : j < (blocks S').length), IsInternallySortedInc (blocks S')[j] := by
  let pre := (blocks S).take (j - 1)
  let B_prev := (blocks S)[j - 1]
  let B_cur := (blocks S)[j]
  let B_next := (blocks S)[j + 1]
  let post := (blocks S).drop (j + 2)
  have hBs_split : blocks S = pre ++ B_prev :: B_cur :: B_next :: post := by
    have h0 : (blocks S).take (j - 1) ++ (blocks S).drop (j - 1) = blocks S :=
      List.take_append_drop (j - 1) (blocks S)
    have h1 : (blocks S).drop (j - 1) = (blocks S)[j - 1] :: (blocks S).drop j := by
      have hidx : (j - 1) + 1 = j := by omega
      simpa [hidx] using List.drop_eq_getElem_cons (by omega : j - 1 < (blocks S).length)
    have h2 : (blocks S).drop j = (blocks S)[j] :: (blocks S).drop (j + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have h3 : (blocks S).drop (j + 1) = (blocks S)[j + 1] :: (blocks S).drop (j + 2) :=
      List.drop_eq_getElem_cons hj2
    rw [← h0, h1, h2, h3]
  have hlen_split : (pre ++ B_prev :: B_cur :: B_next :: post).length = (blocks S).length := by
    rw [← hBs_split]
  have hprev_ne : B_prev ≠ [] := blocks_mem_ne_nil (getElem_mem (by omega))
  have hcur_ne : B_cur ≠ [] := blocks_mem_ne_nil (getElem_mem (by omega))
  have hnext_ne : B_next ≠ [] := blocks_mem_ne_nil (getElem_mem hj2)
  have hS_eq : S = (pre.flatten ++ B_prev) ++ B_cur ++ (B_next ++ post.flatten) := by
    rw [← blocks_flatten S, hBs_split]
    simp [append_assoc]
  have hcur_dist : B_cur.Pairwise (fun p q ↦ p.temp ≠ q.temp) := by
    have hsub : B_cur.Sublist S := by
      rw [hS_eq]
      exact (sublist_append_right _ B_cur).trans (sublist_append_left _ _)
    exact (hS.nodup.sublist hsub).pairwise_of_forall_ne fun p hp q hq hpq htemp ↦ by
      obtain ⟨c, hc⟩ := blocks_mem_monochromatic (getElem_mem (by omega) : B_cur ∈ blocks S)
      apply hpq
      exact Prod.ext (by simpa [job_temp_apply] using htemp)
        (by simpa [job_color_apply] using (hc p hp).trans (hc q hq).symm)
  let B_cur' := sortBlockAsc B_cur
  have hcur'_perm : B_cur'.Perm B_cur := sortBlockAsc_perm B_cur
  have hcur'_ne : B_cur' ≠ [] := fun h ↦ hcur_ne (List.length_eq_zero_iff.mp
    (hcur'_perm.length_eq.symm.trans (by simp [h])))
  have hcur'_inc : IsInternallySortedInc B_cur' := isInternallySortedInc_sortBlockAsc hcur_dist
  let L₁ := pre.flatten ++ B_prev
  let L₂ := B_next ++ post.flatten
  have hL₁_ne : L₁ ≠ [] := append_ne_nil_of_right_ne_nil pre.flatten hprev_ne
  have hL₂_ne : L₂ ≠ [] := append_ne_nil_of_left_ne_nil hnext_ne post.flatten
  have had : (L₁.getLast hL₁_ne).temp < (L₂.head hL₂_ne).temp := by
    rw [getLast_append_of_ne_nil _ hprev_ne, head_append_of_ne_nil hnext_ne]
    have hpar : Even (j - 1) ↔ Even (j + 1) := by
      have : j + 1 = (j - 1) + 2 := by omega
      rw [this]; simp [Nat.even_add]
    have hlt := hext (j - 1) (j + 1) (by omega) hj2 (by omega) hpar
    have h1 : (B_prev.getLast hprev_ne).temp ≤ blockMaxTemp B_prev :=
      le_blockMaxTemp_of_mem (getLast_mem hprev_ne)
    have h2 : blockMinTemp B_next ≤ (B_next.head hnext_ne).temp :=
      blockMinTemp_le_of_mem (head_mem hnext_ne)
    linarith
  let S' := L₁ ++ B_cur' ++ L₂
  have hT_le : totalTempChange S' ≤ totalTempChange S := by
    rw [hS_eq]
    exact totalTempChange_orient_middle_inc hL₁_ne hcur_ne hL₂_ne hcur_dist
      (hsort B_cur (getElem_mem (by omega))) had
  have hS'_perm : S'.Perm S := by
    rw [hS_eq]
    exact ((Perm.refl L₁).append hcur'_perm).append (Perm.refl L₂)
  have hS'_sched : IsSchedule P S' := hS.perm hS'_perm
  let Bs' := pre ++ B_prev :: B_cur' :: B_next :: post
  have hBs'_eq : blocks S' = Bs' := by
    have h := blocks_eq_of_flatten_eq Bs'
      (fun X hX ↦ by
        simp only [Bs', mem_append, List.mem_cons] at hX
        rcases hX with h1 | rfl | rfl | rfl | h2
        · exact blocks_mem_ne_nil (List.mem_of_mem_take h1)
        · exact hprev_ne
        · exact hcur'_ne
        · exact hnext_ne
        · exact blocks_mem_ne_nil (List.mem_of_mem_drop h2))
      (fun X hX ↦ by
        simp only [Bs', mem_append, List.mem_cons] at hX
        rcases hX with h1 | rfl | rfl | rfl | h2
        · exact blocks_mem_monochromatic (List.mem_of_mem_take h1)
        · exact blocks_mem_monochromatic (getElem_mem (by omega))
        · obtain ⟨c, hc⟩ := blocks_mem_monochromatic (getElem_mem (by omega) : B_cur ∈ blocks S)
          exact ⟨c, fun p hp ↦ hc p (hcur'_perm.mem_iff.mp hp)⟩
        · exact blocks_mem_monochromatic (getElem_mem hj2)
        · exact blocks_mem_monochromatic (List.mem_of_mem_drop h2))
      (by
        have hchain := blocks_isChain_color_ne S
        rw [hBs_split] at hchain
        rw [List.isChain_iff_getElem] at hchain ⊢
        intro k hk h₁ h₂
        have hk_orig : k + 1 < (pre ++ B_prev :: B_cur :: B_next :: post).length := by
          simpa [Bs'] using hk
        have horig := hchain k hk_orig
        obtain ⟨c_cur, hc_cur⟩ :=
          blocks_mem_monochromatic (getElem_mem (by omega) : B_cur ∈ blocks S)
        have hbc_cur : blockColor B_cur' hcur'_ne = blockColor B_cur hcur_ne := by
          rw [blockColor_apply, blockColor_apply]
          exact (hc_cur _ (hcur'_perm.mem_iff.mp (head_mem hcur'_ne))).trans
            (hc_cur _ (head_mem hcur_ne)).symm
        have hlen_pre : pre.length = j - 1 := length_take_of_le (by omega)
        by_cases hkj1 : k = j - 1
        · have hget_k : Bs'[k] = B_prev := by
            simp only [Bs', hkj1, ← hlen_pre, getElem_append_right le_rfl,
              Nat.sub_self, getElem_cons_zero]
          have hget_k1 : Bs'[k + 1] = B_cur' := by
            have hidx : k + 1 - pre.length = 1 := by omega
            simp only [Bs', getElem_append_right (by omega : pre.length ≤ k + 1), hidx,
              getElem_cons_succ, getElem_cons_zero]
          have horig_k : (pre ++ B_prev :: B_cur :: B_next :: post)[k] = B_prev := by
            simp only [hkj1, ← hlen_pre, getElem_append_right le_rfl,
              Nat.sub_self, getElem_cons_zero]
          have horig_k1 : (pre ++ B_prev :: B_cur :: B_next :: post)[k + 1] = B_cur := by
            have hidx : k + 1 - pre.length = 1 := by omega
            simp only [getElem_append_right (by omega : pre.length ≤ k + 1), hidx,
              getElem_cons_succ, getElem_cons_zero]
          have hstep := horig (by rwa [horig_k]) (by rwa [horig_k1])
          simp only [hget_k, hget_k1, horig_k, horig_k1] at hstep ⊢
          rwa [hbc_cur]
        · by_cases hkj2 : k = j
          · have hget_k : Bs'[k] = B_cur' := by
              have hidx : k - pre.length = 1 := by omega
              simp only [Bs', getElem_append_right (by omega : pre.length ≤ k), hidx,
                getElem_cons_succ, getElem_cons_zero]
            have hget_k1 : Bs'[k + 1] = B_next := by
              have hidx : k + 1 - pre.length = 2 := by omega
              simp only [Bs', getElem_append_right (by omega : pre.length ≤ k + 1), hidx,
                getElem_cons_succ, getElem_cons_zero]
            have horig_k : (pre ++ B_prev :: B_cur :: B_next :: post)[k] = B_cur := by
              have hidx : k - pre.length = 1 := by omega
              simp only [getElem_append_right (by omega : pre.length ≤ k), hidx,
                getElem_cons_succ, getElem_cons_zero]
            have horig_k1 : (pre ++ B_prev :: B_cur :: B_next :: post)[k + 1] = B_next := by
              have hidx : k + 1 - pre.length = 2 := by omega
              simp only [getElem_append_right (by omega : pre.length ≤ k + 1), hidx,
                getElem_cons_succ, getElem_cons_zero]
            have hstep := horig (by rwa [horig_k]) (by rwa [horig_k1])
            simp only [hget_k, hget_k1, horig_k, horig_k1] at hstep ⊢
            rwa [hbc_cur]
          · have hlen_Bs'_eq :
                Bs'.length = pre.length + (B_prev :: B_cur' :: B_next :: post).length :=
              length_append
            have hlen_orig_eq : (pre ++ B_prev :: B_cur :: B_next :: post).length =
                pre.length + (B_prev :: B_cur :: B_next :: post).length :=
              length_append
            have hlen_tail_Bs' : (B_prev :: B_cur' :: B_next :: post).length = post.length + 3 :=
              rfl
            have hlen_tail_orig : (B_prev :: B_cur :: B_next :: post).length = post.length + 3 :=
              rfl
            simp only [Bs', length_append, length_cons] at hk
            simp only [length_append, length_cons] at hk_orig
            have hget_eq : ∀ (m : ℕ) (hm1 : m < Bs'.length)
                (hm2 : m < (pre ++ B_prev :: B_cur :: B_next :: post).length),
                m ≠ j → Bs'[m] = (pre ++ B_prev :: B_cur :: B_next :: post)[m] := by
              intro m hm1 hm2 hmj
              by_cases hm_lt : m < pre.length
              · simp [Bs', getElem_append_left hm_lt]
              · by_cases hm_eq : m = pre.length
                · have hidx : m - pre.length = 0 := by omega
                  simp only [Bs', getElem_append_right (by omega : pre.length ≤ m), hidx,
                    getElem_cons_zero]
                · obtain ⟨d, hd⟩ : ∃ d, m - pre.length = d + 2 := ⟨m - pre.length - 2, by omega⟩
                  simp only [Bs', getElem_append_right (by omega : pre.length ≤ m),
                    hd, getElem_cons_succ]
            have hget_k : Bs'[k] = (pre ++ B_prev :: B_cur :: B_next :: post)[k] :=
              hget_eq k (by omega) (by omega) hkj2
            have hget_k1 : Bs'[k + 1] = (pre ++ B_prev :: B_cur :: B_next :: post)[k + 1] :=
              hget_eq (k + 1) (by omega) (by omega) (by omega)
            have hstep := horig (by rwa [← hget_k]) (by rwa [← hget_k1])
            simpa only [hget_k, hget_k1] using hstep)
    have hflat_eq : Bs'.flatten = S' := by simp [Bs', S', L₁, L₂, append_assoc]
    rwa [hflat_eq] at h
  have hlen_eq : (blocks S').length = (blocks S).length := by
    rw [hBs'_eq]
    simp only [Bs', length_append, length_cons] at hlen_split ⊢
    exact hlen_split
  have hlen_pre : pre.length = j - 1 := length_take_of_le (by omega)
  have hget_j_eq : (blocks S')[j]'(by omega) = B_cur' := by
    have hidx : j - pre.length = 1 := by omega
    simp only [hBs'_eq, Bs', getElem_append_right (by omega : pre.length ≤ j), hidx,
      getElem_cons_succ, getElem_cons_zero]
  have hget_other : ∀ (m : ℕ) (hm : m < (blocks S').length) (hm_orig : m < (blocks S).length),
      m ≠ j → (blocks S')[m] = (blocks S)[m] := by
    intro m hm hm_orig hmj
    have hm_split : (blocks S)[m] = (pre ++ B_prev :: B_cur :: B_next :: post)[m] := by
      simp only [hBs_split]
    rw [hm_split]
    simp only [hBs'_eq, Bs']
    by_cases hm_lt : m < pre.length
    · simp [getElem_append_left hm_lt]
    · simp only [getElem_append_right (by omega : pre.length ≤ m)]
      obtain ⟨d, hd⟩ : ∃ d, m - pre.length = d := ⟨m - pre.length, rfl⟩
      rcases d with _ | _ | _ | d
      · simp only [hd, getElem_cons_zero]
      · exfalso; omega
      · simp only [hd, getElem_cons_succ, getElem_cons_zero]
      · simp only [hd, getElem_cons_succ]
  have hmin_eq : ∀ (m : ℕ) (hm : m < (blocks S').length) (hm_orig : m < (blocks S).length),
      blockMinTemp (blocks S')[m] = blockMinTemp (blocks S)[m] := by
    intro m hm hm_orig
    by_cases hmj : m = j
    · subst hmj
      rw [hget_j_eq]
      exact blockMinTemp_eq_of_perm hcur'_perm
    · rw [hget_other m hm hm_orig hmj]
  have hmax_eq : ∀ (m : ℕ) (hm : m < (blocks S').length) (hm_orig : m < (blocks S).length),
      blockMaxTemp (blocks S')[m] = blockMaxTemp (blocks S)[m] := by
    intro m hm hm_orig
    by_cases hmj : m = j
    · subst hmj
      rw [hget_j_eq]
      exact blockMaxTemp_eq_of_perm hcur'_perm
    · rw [hget_other m hm hm_orig hmj]
  have hS'_ne : S' ≠ [] := fun h ↦ by
    have h0 : (blocks S').length = 0 := by simp [h]
    omega
  have hS_ne : S ≠ [] := fun h ↦ by
    have h0 : (blocks S).length = 0 := by simp [h]
    omega
  have hC_eq : totalColorChange S' = totalColorChange S := by
    have h1 := blocks_length_eq_succ_totalColorChange hS'_ne
    have h2 := blocks_length_eq_succ_totalColorChange hS_ne
    omega
  refine ⟨S', isImprovement_iff.mpr ⟨hS'_sched, hT_le, hC_eq.le⟩, hC_eq, ?_, ?_, ?_,
    hlen_eq, hget_other, ⟨by omega, by rwa [hget_j_eq]⟩⟩
  · intro B hB
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hB
    by_cases hmj : m = j
    · subst hmj; rw [hget_j_eq]; exact isInternallySorted_iff.mpr (Or.inl hcur'_inc)
    · rw [hget_other m hm (by omega) hmj]
      exact hsort _ (getElem_mem (by omega))
  · rw [blocksDisjointTemp_blocks_bool_iff] at hdisj ⊢
    intro r s hr hs hrs hpar
    rw [hmax_eq r hr (by omega), hmin_eq s hs (by omega),
      hmax_eq s hs (by omega), hmin_eq r hr (by omega)]
    exact hdisj r s (by omega) (by omega) hrs hpar
  · intro r s hr hs hrs hpar
    rw [hmax_eq r hr (by omega), hmin_eq s hs (by omega)]
    exact hext r s (by omega) (by omega) hrs hpar

/-- **Theorem 3.1**: whenever `(P, kHat)` admits a feasible schedule, there
exists an optimal two-color schedule `S*` (`IsOptimalSchedule P kHat S*`) whose maximal blocks
`blocks S* = [B₁, ..., B_{k+1}]` satisfy:
(i) every block is internally sorted by process temperature (`IsInternallySorted`);
(ii) same-colored blocks do not intersect in process temperature (`BlocksDisjointTemp`);
(iii) both subsequences of same-colored blocks are externally sorted in strictly increasing order
(`BlocksOrderedExternallyInc`);
(iv) every inner block `B₂, ..., B_k` (`1 ≤ i` and `i + 1 < (blocks S*).length`) is internally
sorted in strictly increasing order (`IsInternallySortedInc`). -/
theorem theorem_main {P : Finset (Job Bool)} {kHat : ℕ}
    (hfeas : ∃ S, IsFeasibleSchedule P kHat S) :
    ∃ S_star, IsOptimalSchedule P kHat S_star ∧
      (∀ B ∈ blocks S_star, IsInternallySorted B) ∧
      BlocksDisjointTemp (blocks S_star) ∧
      BlocksOrderedExternallyInc (blocks S_star) ∧
      ∀ (i : ℕ) (hi : i < (blocks S_star).length),
        1 ≤ i → i + 1 < (blocks S_star).length →
        IsInternallySortedInc (blocks S_star)[i] := by
  obtain ⟨S₀, hS₀_opt⟩ := exists_isOptimalSchedule_of_feasible P kHat hfeas
  obtain ⟨hS₀_feas, hS₀_min⟩ := isOptimalSchedule_iff.mp hS₀_opt
  obtain ⟨hS₀_sched, hS₀_col⟩ := isFeasibleSchedule_iff.mp hS₀_feas
  obtain ⟨S₁, hS₁_imp, hS₁_sort, hS₁_disj, hS₁_ext⟩ :=
    lemma_blocks_ordered_externally hS₀_sched
  have hS₁_opt : IsOptimalSchedule P kHat S₁ := by
    refine isOptimalSchedule_iff.mpr ⟨isFeasibleSchedule_iff.mpr
      ⟨(isImprovement_iff.mp hS₁_imp).1,
        (isImprovement_iff.mp hS₁_imp).2.2.trans hS₀_col⟩, fun S' hS' ↦ ?_⟩
    exact (isImprovement_iff.mp hS₁_imp).2.1.trans (hS₀_min S' hS')
  have hprefix : ∀ (m : ℕ),
      ∃ S_curr, IsOptimalSchedule P kHat S_curr ∧
        (blocks S_curr).length = (blocks S₁).length ∧
        (∀ B ∈ blocks S_curr, IsInternallySorted B) ∧
        BlocksDisjointTemp (blocks S_curr) ∧
        BlocksOrderedExternallyInc (blocks S_curr) ∧
        ∀ (i : ℕ) (hi : i < (blocks S_curr).length),
          1 ≤ i → i ≤ m → i + 1 < (blocks S_curr).length →
          IsInternallySortedInc (blocks S_curr)[i] := by
    intro m
    induction m with
    | zero =>
      exact ⟨S₁, hS₁_opt, rfl, hS₁_sort, hS₁_disj, hS₁_ext, fun i _ h1 h0 _ ↦ by omega⟩
    | succ m ih =>
      obtain ⟨S_curr, hcurr_opt, hcurr_len, hcurr_sort, hcurr_disj, hcurr_ext, hcurr_pref⟩ := ih
      obtain ⟨hcurr_feas, hcurr_min⟩ := isOptimalSchedule_iff.mp hcurr_opt
      obtain ⟨hcurr_sched, hcurr_col⟩ := isFeasibleSchedule_iff.mp hcurr_feas
      by_cases hbound : (m + 1) + 1 < (blocks S_curr).length
      · obtain ⟨S_next, hstep_imp, hC_eq, hnext_sort, hnext_disj, hnext_ext,
            hlen_eq, hget_other, _, hinc_new⟩ :=
          orient_inner_block_step hcurr_sched hcurr_sort hcurr_disj hcurr_ext (by omega) hbound
        have hnext_opt : IsOptimalSchedule P kHat S_next := by
          refine isOptimalSchedule_iff.mpr ⟨isFeasibleSchedule_iff.mpr
            ⟨(isImprovement_iff.mp hstep_imp).1, hC_eq.le.trans hcurr_col⟩, fun S' hS' ↦ ?_⟩
          exact (isImprovement_iff.mp hstep_imp).2.1.trans (hcurr_min S' hS')
        refine ⟨S_next, hnext_opt, hlen_eq.trans hcurr_len, hnext_sort, hnext_disj, hnext_ext,
          fun i hi h1 him h2 ↦ ?_⟩
        by_cases him_eq : i = m + 1
        · subst him_eq; exact hinc_new
        · rw [hget_other i hi (by omega) him_eq]
          exact hcurr_pref i (by omega) h1 (by omega) (by omega)
      · exact ⟨S_curr, hcurr_opt, hcurr_len, hcurr_sort, hcurr_disj, hcurr_ext,
          fun i hi h1 him h2 ↦ hcurr_pref i hi h1 (by omega) h2⟩
  obtain ⟨S_star, hopt, hlen_eq, hsort, hdisj, hext, hpref⟩ := hprefix (blocks S₁).length
  exact ⟨S_star, hopt, hsort, hdisj, hext, fun i hi h1 h2 ↦ hpref i hi h1 (by omega) h2⟩

/-! ### Border-Block Orientation and Transition Cost Formulas -/

/-- Optimal internal orientation of the first block `B₁` (`theoretical_results.tex`, line 191):
given the first job `p` of `B₂`, `B₁` is sorted increasingly when
`|t(p) - t_{\max}(B₁)| ≤ |t(p) - t_{\min}(B₁)|` and decreasingly otherwise. -/
noncomputable def orientFirstBlock {α : Type*} (B₁ : List (Job α)) (p : Job α) : List (Job α) := by
  classical
  exact if |p.temp - blockMaxTemp B₁| ≤ |p.temp - blockMinTemp B₁|
    then sortBlockAsc B₁ else sortBlockDesc B₁

/-- Optimal internal orientation of the final block `B_{k+1}` (`theoretical_results.tex`,
line 191): given the last job `p_prev` of `B_k`, `B_{k+1}` is sorted increasingly when
`|t_{\min}(B_{k+1}) - t(p_prev)| ≤ |t_{\max}(B_{k+1}) - t(p_prev)|` and decreasingly otherwise. -/
noncomputable def orientLastBlock {α : Type*} (B_last : List (Job α)) (p_prev : Job α) :
    List (Job α) := by
  classical
  exact if |blockMinTemp B_last - p_prev.temp| ≤ |blockMaxTemp B_last - p_prev.temp|
    then sortBlockAsc B_last else sortBlockDesc B_last

/-- **Border-block transition cost formula for `B₁`** (`theoretical_results.tex`, line 191):
`orientFirstBlock B₁ p` is an internally sorted permutation of `B₁`
with internal cost `t_{\max}(B₁) - t_{\min}(B₁)` whose junction cost to `p` equals
`min |t(p) - t_{\max}(B₁)| |t(p) - t_{\min}(B₁)|`. -/
theorem firstBlock_best_orientation_cost {α : Type*} {B₁ : List (Job α)} (hB₁ : B₁ ≠ [])
    (hdist : B₁.Pairwise (fun a b ↦ a.temp ≠ b.temp)) (p : Job α) :
    ∃ (hne' : orientFirstBlock B₁ p ≠ []),
      (orientFirstBlock B₁ p).Perm B₁ ∧
      IsInternallySorted (orientFirstBlock B₁ p) ∧
      totalTempChange (orientFirstBlock B₁ p) = blockMaxTemp B₁ - blockMinTemp B₁ ∧
      |p.temp - ((orientFirstBlock B₁ p).getLast hne').temp| =
        min |p.temp - blockMaxTemp B₁| |p.temp - blockMinTemp B₁| := by
  classical
  simp only [orientFirstBlock]
  split_ifs with hle
  · have hperm := sortBlockAsc_perm B₁
    have hne' : sortBlockAsc B₁ ≠ [] := fun h ↦ hB₁ (List.length_eq_zero_iff.mp
      (hperm.length_eq.symm.trans (by simp [h])))
    have hinc := isInternallySortedInc_sortBlockAsc hdist
    refine ⟨hne', hperm, isInternallySorted_iff.mpr (Or.inl hinc), ?_, ?_⟩
    · rw [totalTempChange_eq_of_isInternallySortedInc hne' hinc,
        blockMaxTemp_eq_of_perm hperm, blockMinTemp_eq_of_perm hperm]
    · rw [hinc.getLast_temp_eq hne', blockMaxTemp_eq_of_perm hperm, min_eq_left hle]
  · have hperm := sortBlockDesc_perm B₁
    have hne' : sortBlockDesc B₁ ≠ [] := fun h ↦ hB₁ (List.length_eq_zero_iff.mp
      (hperm.length_eq.symm.trans (by simp [h])))
    have hdec := isInternallySortedDec_sortBlockDesc hdist
    refine ⟨hne', hperm, isInternallySorted_iff.mpr (Or.inr hdec), ?_, ?_⟩
    · rw [lemma_internal_ordering_block_a_eq hne' (isInternallySorted_iff.mpr (Or.inr hdec)),
        blockMaxTemp_eq_of_perm hperm, blockMinTemp_eq_of_perm hperm]
    · rw [hdec.getLast_temp_eq hne', blockMinTemp_eq_of_perm hperm,
        min_eq_right (le_of_not_ge hle)]

/-- **Border-block transition cost formula for `B_{k+1}`** (`theoretical_results.tex`, line 191):
`orientLastBlock B_last p_prev` is an internally sorted permutation of `B_last` with internal
cost `t_{\max}(B_last) - t_{\min}(B_last)` whose junction cost from `p_prev` equals
`min |t_{\min}(B_last) - t(p_prev)| |t_{\max}(B_last) - t(p_prev)|`. -/
theorem lastBlock_best_orientation_cost {α : Type*} {B_last : List (Job α)} (hB : B_last ≠ [])
    (hdist : B_last.Pairwise (fun a b ↦ a.temp ≠ b.temp)) (p_prev : Job α) :
    ∃ (hne' : orientLastBlock B_last p_prev ≠ []),
      (orientLastBlock B_last p_prev).Perm B_last ∧
      IsInternallySorted (orientLastBlock B_last p_prev) ∧
      totalTempChange (orientLastBlock B_last p_prev) = blockMaxTemp B_last - blockMinTemp B_last ∧
      |((orientLastBlock B_last p_prev).head hne').temp - p_prev.temp| =
        min |blockMinTemp B_last - p_prev.temp| |blockMaxTemp B_last - p_prev.temp| := by
  classical
  simp only [orientLastBlock]
  split_ifs with hle
  · have hperm := sortBlockAsc_perm B_last
    have hne' : sortBlockAsc B_last ≠ [] := fun h ↦ hB (List.length_eq_zero_iff.mp
      (hperm.length_eq.symm.trans (by simp [h])))
    have hinc := isInternallySortedInc_sortBlockAsc hdist
    refine ⟨hne', hperm, isInternallySorted_iff.mpr (Or.inl hinc), ?_, ?_⟩
    · rw [totalTempChange_eq_of_isInternallySortedInc hne' hinc,
        blockMaxTemp_eq_of_perm hperm, blockMinTemp_eq_of_perm hperm]
    · rw [hinc.head_temp_eq hne', blockMinTemp_eq_of_perm hperm, min_eq_left hle]
  · have hperm := sortBlockDesc_perm B_last
    have hne' : sortBlockDesc B_last ≠ [] := fun h ↦ hB (List.length_eq_zero_iff.mp
      (hperm.length_eq.symm.trans (by simp [h])))
    have hdec := isInternallySortedDec_sortBlockDesc hdist
    refine ⟨hne', hperm, isInternallySorted_iff.mpr (Or.inr hdec), ?_, ?_⟩
    · rw [lemma_internal_ordering_block_a_eq hne' (isInternallySorted_iff.mpr (Or.inr hdec)),
        blockMaxTemp_eq_of_perm hperm, blockMinTemp_eq_of_perm hperm]
    · rw [hdec.head_temp_eq hne', blockMaxTemp_eq_of_perm hperm,
        min_eq_right (le_of_not_ge hle)]

attribute [nolint defsWithUnderscore]
  BlocksOrderedExternallyInc
  orientFirstBlock
  orientLastBlock

end Papers.arxiv_2507_20611
