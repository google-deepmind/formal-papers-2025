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

public import Papers.arxiv_2507_20611.ComplexityDP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime

/-!
# Multi-Tape Turing Machine Polynomial-Time Complexity of `solveTwoColorRat`

Proves table-cell length invariants for the DP state across layers and certifies
`solveTwoColorRat_computableInPolyTime`: `solveTwoColorRat` runs in formal multi-tape
Turing machine polynomial time (`Turing.MultiTapeTM.ComputableInPolyTime`) under
`encPair (encList (encPair encRat encBool)) encNat`.

## Main declarations

- `dpBestExitWB_polyTime`: polynomial-time certificate for `dpBestExitWB`
- `solveTwoColorRat_computableInPolyTime`: formal `Turing.MultiTapeTM.ComputableInPolyTime`
  certificate for `solveTwoColorRat`

## Source correspondence

- `algorithm.tex` (lines 44–46, Corollary 4.1): `solveTwoColorRat_computableInPolyTime`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_20611

open List Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private abbrev encJobRat : (ℚ × Bool) ↪ List Bool := encPair encRat encBool
private abbrev encCandRat : List (ℚ × Bool) ↪ List Bool := encList encJobRat
private abbrev encOptCand : Option (List (ℚ × Bool)) ↪ List Bool := encOption encCandRat
private abbrev encRow : List (Option (List (ℚ × Bool))) ↪ List Bool := encList encOptCand
private abbrev encTable : List (List (Option (List (ℚ × Bool)))) ↪ List Bool := encList encRow

private def BoundedCandWB (W B S : List (ℚ × Bool)) : Prop :=
  S.length ≤ W.length + B.length ∧ ∀ q ∈ S, q ∈ W ∨ q ∈ B

private def BoundedOptWB (W B : List (ℚ × Bool)) (o : Option (List (ℚ × Bool))) : Prop :=
  ∀ S, o = some S → BoundedCandWB W B S

private def IndexedBoundedTable (W B : List (ℚ × Bool))
    (T : List (List (Option (List (ℚ × Bool))))) : Prop :=
  T.length = W.length ∧
  ∀ i (hi : i < T.length), T[i].length = B.length ∧
    ∀ j (hj : j < T[i].length) S, T[i][j] = some S →
      S.length ≤ (i + 1) + (j + 1) ∧ ∀ q ∈ S, q ∈ W ∨ q ∈ B

private lemma boundedCand_enc_le {W B S : List (ℚ × Bool)} (h : BoundedCandWB W B S) :
    (encCandRat S).length ≤
      (W.length + B.length) * (2 * ((encCandRat W).length + (encCandRat B).length) + 1) := by
  have hq_le : ∀ q ∈ S, (encJobRat q).length ≤ (encCandRat W).length + (encCandRat B).length := by
    intro q hq
    rcases h.2 q hq with hW | hB
    · exact (length_le_encList_of_mem encJobRat hW).trans (Nat.le_add_right _ _)
    · exact (length_le_encList_of_mem encJobRat hB).trans (Nat.le_add_left _ _)
  exact (length_encList_le encJobRat S hq_le).trans (Nat.mul_le_mul_right _ h.1)

private lemma initBlackRow_ok (W B : List (ℚ × Bool)) (i : ℕ) :
    (initBlackRow W B i).length = B.length ∧
      ∀ j (hj : j < (initBlackRow W B i).length) S,
        (initBlackRow W B i)[j] = some S →
          S.length ≤ i + 1 + (j + 1) ∧ ∀ q ∈ S, q ∈ W ∨ q ∈ B := by
  cases B with
  | nil => simp [initBlackRow_def]
  | cons bh bt =>
    rw [initBlackRow_def]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
    set c0 := orientFirstBlockRat (W.take (i + 1)) bh ++ [bh]
    have hc0_len : c0.length ≤ (i + 1) + 1 := by
      have hperm := List.reverse_perm (W.take (i + 1))
      have hlen_or :
          (orientFirstBlockRat (W.take (i + 1)) bh).length = (W.take (i + 1)).length := by
        rw [orientFirstBlockRat_def]; dsimp only; split_ifs <;> simp [hperm.length_eq]
      simp [c0, hlen_or, List.length_take]
    have hc0_mem : ∀ q ∈ c0, q ∈ W ∨ q ∈ bh :: bt := by
      intro q hq
      simp only [c0, List.mem_append, List.mem_singleton] at hq
      rcases hq with h1 | rfl
      · left
        have h1' : q ∈ W.take (i + 1) := by
          rw [orientFirstBlockRat_def] at h1
          dsimp only at h1
          split_ifs at h1
          · exact h1
          · exact List.mem_reverse.mp h1
        exact List.mem_of_mem_take h1'
      · right; exact mem_cons_self
    have hfold_gen : ∀ (xs : List (ℚ × Bool)) (cur : List (ℚ × Bool))
        (rev : List (Option (List (ℚ × Bool)))) (k : ℕ),
        cur.length ≤ (i + 1) + (k + 1) →
        (∀ q ∈ cur, q ∈ W ∨ q ∈ bh :: bt) →
        rev.length = k + 1 →
        (∀ r (hr : r < rev.length) S, rev[r] = some S →
          S.length ≤ (i + 1) + ((k - r) + 1) ∧ ∀ q ∈ S, q ∈ W ∨ q ∈ bh :: bt) →
        (∀ x ∈ xs, x ∈ bh :: bt) →
        let res := (xs.foldl (fun (acc : List (ℚ × Bool) × List (Option (List (ℚ × Bool)))) b ↦
          let nxt := acc.1 ++ [b]; (nxt, some nxt :: acc.2)) (cur, rev)).2
        res.length = k + 1 + xs.length ∧
        ∀ r (hr : r < res.length) S, res[r] = some S →
          S.length ≤ (i + 1) + ((k + xs.length - r) + 1) ∧ ∀ q ∈ S, q ∈ W ∨ q ∈ bh :: bt := by
      intro xs
      induction xs with
      | nil =>
        intro cur rev k hcur hmem hrev hinv _
        exact ⟨by simpa using hrev, fun r hr ↦ hinv r hr⟩
      | cons b rest ih =>
        intro cur rev k hcur hmem hrev hinv hxs
        simp only [List.foldl_cons, List.length_cons]
        have hb_mem : b ∈ bh :: bt := hxs b mem_cons_self
        have hnxt_len : (cur ++ [b]).length ≤ (i + 1) + ((k + 1) + 1) := by
          simp; omega
        have hnxt_mem : ∀ q ∈ cur ++ [b], q ∈ W ∨ q ∈ bh :: bt := by
          intro q hq
          rcases List.mem_append.mp hq with h1 | h2
          · exact hmem q h1
          · right; simp only [List.mem_singleton] at h2; subst h2; exact hb_mem
        have hinv' : ∀ r (hr : r < (some (cur ++ [b]) :: rev).length) S,
            (some (cur ++ [b]) :: rev)[r] = some S →
            S.length ≤ (i + 1) + (((k + 1) - r) + 1) ∧ ∀ q ∈ S, q ∈ W ∨ q ∈ bh :: bt := by
          intro r hr S hS
          cases r with
          | zero =>
            simp only [List.getElem_cons_zero, Option.some.injEq] at hS
            subst hS
            exact ⟨hnxt_len, hnxt_mem⟩
          | succ r' =>
            simp only [List.getElem_cons_succ] at hS
            simp only [List.length_cons] at hr
            have h1 := hinv r' (by omega) S hS
            simpa [show k + 1 - (r' + 1) = k - r' by omega] using h1
        have hout := ih (cur ++ [b]) (some (cur ++ [b]) :: rev) (k + 1)
          hnxt_len hnxt_mem (by simp [hrev]) hinv' (fun x hx ↦ hxs x (mem_cons_of_mem b hx))
        refine ⟨by rw [hout.1]; omega, fun r hr S hS ↦ ?_⟩
        obtain ⟨hlen, hmem⟩ := hout.2 r hr S hS
        exact ⟨by omega, hmem⟩
    have hout := hfold_gen bt c0 [some c0] 0 hc0_len hc0_mem rfl
      (fun r hr S hS ↦ by
        have hr0 : r = 0 := by simp at hr; omega
        subst hr0
        simp only [List.getElem_cons_zero, Option.some.injEq] at hS
        subst hS
        exact ⟨hc0_len, hc0_mem⟩)
      (fun x hx ↦ mem_cons_of_mem bh hx)
    dsimp only at hout
    set final := bt.foldl (fun (acc : List (ℚ × Bool) × List (Option (List (ℚ × Bool)))) b ↦
      let nxt := acc.1 ++ [b]; (nxt, some nxt :: acc.2)) (c0, [some c0])
    have hlen_res : final.2.reverse.length = (bh :: bt).length := by
      simp [final, hout.1]; omega
    refine ⟨hlen_res, fun j hj S hS ↦ ?_⟩
    rw [List.getElem_reverse] at hS
    have hj' : final.2.length - 1 - j < final.2.length := by
      rw [List.length_reverse] at hj; omega
    have hres := hout.2 _ hj' S hS
    have hfl : final.2.length = 0 + 1 + bt.length := hout.1
    dsimp only [final, c0] at hfl
    have hidx : 0 + bt.length - (final.2.length - 1 - j) = j := by
      rw [List.length_reverse] at hj
      dsimp only [final, c0] at hj ⊢
      omega
    dsimp only [final, c0] at hidx hres
    rw [hidx] at hres
    exact hres

private lemma initBlackTable_bounded (W B : List (ℚ × Bool)) :
    IndexedBoundedTable W B (initBlackTable W B) := by
  rw [initBlackTable_def]
  refine ⟨by simp, fun i hi ↦ ?_⟩
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  exact initBlackRow_ok W B i

private lemma initWhiteTable_bounded (W B : List (ℚ × Bool)) :
    IndexedBoundedTable W B (initWhiteTable W B) := by
  rw [initWhiteTable_def]
  cases hW : W with
  | nil => simp [IndexedBoundedTable]
  | cons wh wt =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
    set row0 : List (Option (List (ℚ × Bool))) :=
      (List.range B.length).map fun j ↦ some (orientFirstBlockRat (B.take (j + 1)) wh ++ [wh])
    have hrow0_ok : row0.length = B.length ∧
        ∀ j (hj : j < row0.length) S, row0[j] = some S →
          S.length ≤ (0 + 1) + (j + 1) ∧ ∀ q ∈ S, q ∈ wh :: wt ∨ q ∈ B := by
      refine ⟨by simp [row0], fun j hj S hS ↦ ?_⟩
      simp only [row0, List.length_map, List.length_range] at hj
      simp only [row0, List.getElem_map, List.getElem_range, Option.some.injEq] at hS
      subst hS
      have hlen_or :
          (orientFirstBlockRat (B.take (j + 1)) wh).length = (B.take (j + 1)).length := by
        rw [orientFirstBlockRat_def]
        dsimp only
        split_ifs <;> simp [(List.reverse_perm _).length_eq]
      refine ⟨by simp [hlen_or, List.length_take], fun q hq ↦ ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with h1 | rfl
      · right
        have h1' : q ∈ B.take (j + 1) := by
          rw [orientFirstBlockRat_def] at h1
          dsimp only at h1
          split_ifs at h1
          · exact h1
          · exact List.mem_reverse.mp h1
        exact List.mem_of_mem_take h1'
      · left; exact mem_cons_self
    have hfold_gen : ∀ (xs : List (ℚ × Bool)) (curRow : List (Option (List (ℚ × Bool))))
        (revTab : List (List (Option (List (ℚ × Bool))))) (k : ℕ),
        (curRow.length = B.length ∧ ∀ j (hj : j < curRow.length) S, curRow[j] = some S →
          S.length ≤ (k + 1) + (j + 1) ∧ ∀ q ∈ S, q ∈ wh :: wt ∨ q ∈ B) →
        revTab.length = k + 1 →
        (∀ r (hr : r < revTab.length), revTab[r].length = B.length ∧
          ∀ j (hj : j < revTab[r].length) S, revTab[r][j] = some S →
            S.length ≤ ((k - r) + 1) + (j + 1) ∧ ∀ q ∈ S, q ∈ wh :: wt ∨ q ∈ B) →
        (∀ x ∈ xs, x ∈ wh :: wt) →
        let res := (xs.foldl (fun (acc : List (Option (List (ℚ × Bool))) ×
            List (List (Option (List (ℚ × Bool))))) w ↦
          let newRow := acc.1.map fun o ↦ o.map fun s ↦ s ++ [w]
          (newRow, newRow :: acc.2)) (curRow, revTab)).2
        res.length = k + 1 + xs.length ∧
        ∀ r (hr : r < res.length), res[r].length = B.length ∧
          ∀ j (hj : j < res[r].length) S, res[r][j] = some S →
            S.length ≤ ((k + xs.length - r) + 1) + (j + 1) ∧ ∀ q ∈ S, q ∈ wh :: wt ∨ q ∈ B := by
      intro xs
      induction xs with
      | nil =>
        intro curRow revTab k _ hrev hinv _
        exact ⟨by simpa using hrev, fun r hr ↦ hinv r hr⟩
      | cons w rest ih =>
        intro curRow revTab k ⟨hcur_len, hcur_ok⟩ hrev hinv hxs
        simp only [List.foldl_cons, List.length_cons]
        have hw_mem : w ∈ wh :: wt := hxs w mem_cons_self
        set newRow := curRow.map fun o ↦ o.map fun s ↦ s ++ [w]
        have hnew_ok : newRow.length = B.length ∧
            ∀ j (hj : j < newRow.length) S, newRow[j] = some S →
              S.length ≤ ((k + 1) + 1) + (j + 1) ∧ ∀ q ∈ S, q ∈ wh :: wt ∨ q ∈ B := by
          refine ⟨by simp [newRow, hcur_len], fun j hj S hS ↦ ?_⟩
          simp only [newRow, List.length_map] at hj
          simp only [newRow, List.getElem_map, Option.map_eq_some_iff] at hS
          rcases hS with ⟨s0, hs0, rfl⟩
          obtain ⟨hs0_len, hs0_mem⟩ := hcur_ok j hj s0 hs0
          refine ⟨by simp; omega, fun q hq ↦ ?_⟩
          rcases List.mem_append.mp hq with h1 | h2
          · exact hs0_mem q h1
          · left; simp only [List.mem_singleton] at h2; subst h2; exact hw_mem
        have hinv' : ∀ r (hr : r < (newRow :: revTab).length),
            (newRow :: revTab)[r].length = B.length ∧
            ∀ j (hj : j < (newRow :: revTab)[r].length) S,
              (newRow :: revTab)[r][j] = some S →
              S.length ≤ (((k + 1) - r) + 1) + (j + 1) ∧ ∀ q ∈ S, q ∈ wh :: wt ∨ q ∈ B := by
          intro r hr
          cases r with
          | zero => simpa using hnew_ok
          | succ r' =>
            simp only [List.length_cons] at hr
            obtain ⟨hl, hcell⟩ := hinv r' (by omega)
            refine ⟨hl, fun j hj S hS ↦ ?_⟩
            have h1 := hcell j hj S hS
            simpa [show k + 1 - (r' + 1) = k - r' by omega] using h1
        have hout := ih newRow (newRow :: revTab) (k + 1) hnew_ok (by simp [hrev]) hinv'
          (fun x hx ↦ hxs x (mem_cons_of_mem w hx))
        refine ⟨by rw [hout.1]; omega, fun r hr ↦ ?_⟩
        obtain ⟨hl, hcell⟩ := hout.2 r hr
        refine ⟨hl, fun j hj S hS ↦ ?_⟩
        obtain ⟨hlen, hmem⟩ := hcell j hj S hS
        exact ⟨by omega, hmem⟩
    have hout := hfold_gen wt row0 [row0] 0 hrow0_ok rfl
      (fun r hr ↦ by
        have hr0 : r = 0 := by simp at hr; omega
        subst hr0
        simpa using hrow0_ok)
      (fun x hx ↦ mem_cons_of_mem wh hx)
    dsimp only at hout
    set final := wt.foldl (fun (acc : List (Option (List (ℚ × Bool))) ×
        List (List (Option (List (ℚ × Bool))))) w ↦
      let newRow := acc.1.map fun o ↦ o.map fun s ↦ s ++ [w]
      (newRow, newRow :: acc.2)) (row0, [row0])
    have hlen_res : final.2.reverse.length = (wh :: wt).length := by
      simp [final, hout.1]; omega
    refine ⟨hlen_res, fun i hi ↦ ?_⟩
    rw [List.getElem_reverse]
    have hi' : final.2.length - 1 - i < final.2.length := by
      rw [List.length_reverse] at hi; omega
    have hres := hout.2 _ hi'
    have hfl : final.2.length = 0 + 1 + wt.length := hout.1
    dsimp only [final] at hfl
    have hidx : 0 + wt.length - (final.2.length - 1 - i) = i := by
      rw [List.length_reverse] at hi
      dsimp only [final] at hi ⊢
      omega
    dsimp only [final] at hidx hres
    rw [hidx] at hres
    exact hres

private lemma stepBlackRow_ok {W B : List (ℚ × Bool)} {i : ℕ}
    {prevRow : List (Option (List (ℚ × Bool)))}
    (hrow_len : prevRow.length = B.length)
    (hrow_ok : ∀ j (hj : j < prevRow.length) S, prevRow[j] = some S →
      S.length ≤ (i + 1) + (j + 1) ∧ ∀ q ∈ S, q ∈ W ∨ q ∈ B) :
    (stepBlackRow B prevRow).length = B.length ∧
      ∀ j (hj : j < (stepBlackRow B prevRow).length) S,
        (stepBlackRow B prevRow)[j] = some S →
          S.length ≤ (i + 1) + (j + 1) ∧ ∀ q ∈ S, q ∈ W ∨ q ∈ B := by
  cases B with
  | nil =>
    rw [stepBlackRow_def]
    simp
  | cons bh bt =>
    rw [stepBlackRow_def]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
    let inv (consumed : List ((ℚ × Bool) × Option (List (ℚ × Bool))))
        (st : Option (List (ℚ × Bool)) × List (Option (List (ℚ × Bool)))) : Prop :=
      (∀ S, st.1 = some S →
        S.length ≤ (i + 1) + (consumed.length + 1) ∧ ∀ q ∈ S, q ∈ W ∨ q ∈ bh :: bt) ∧
      st.2.length = consumed.length + 1 ∧
      ∀ r (hr : r < st.2.length) S, st.2[r] = some S →
        S.length ≤ (i + 1) + ((consumed.length - r) + 1) ∧ ∀ q ∈ S, q ∈ W ∨ q ∈ bh :: bt
    have hzip_len : (bt.zip prevRow).length = bt.length := by
      rw [List.length_zip, hrow_len, List.length_cons]; omega
    have hfold : ∀ (n : ℕ) (hn : n ≤ (bt.zip prevRow).length),
        inv ((bt.zip prevRow).take n)
          (((bt.zip prevRow).take n).foldl (fun (acc : Option (List (ℚ × Bool)) ×
            List (Option (List (ℚ × Bool)))) p ↦
            let candW := p.2.map fun s ↦ s ++ [p.1]
            let candB := acc.1.map fun s ↦ s ++ [p.1]
            let nxt := pickCheaperOpt candW candB
            (nxt, nxt :: acc.2)) (none, [none])) := by
      intro n hn
      induction n with
      | zero => simp [inv]
      | succ m ih =>
        have ih' := ih (Nat.le_of_lt hn)
        rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        set pref := (bt.zip prevRow).take m
        set st := pref.foldl _ (none, [none])
        set v := (bt.zip prevRow)[m]
        have hpref_len : pref.length = m := List.length_take_of_le (Nat.le_of_lt hn)
        have hlen_app : (pref ++ [v]).length = m + 1 := by simp [hpref_len]
        have hm_lt : m < prevRow.length := by
          rw [hrow_len, List.length_cons]; rw [hzip_len] at hn; omega
        have hv_eq : v = (bt[m]'(by rw [hzip_len] at hn; exact hn), prevRow[m]'hm_lt) := by
          simp [v, List.getElem_zip]
        have hv1_mem : v.1 ∈ bh :: bt := by
          rw [hv_eq]; exact mem_cons_of_mem bh (List.getElem_mem _)
        have hcw : ∀ S, (v.2.map fun s ↦ s ++ [v.1]) = some S →
            S.length ≤ (i + 1) + (m + 2) ∧ ∀ q ∈ S, q ∈ W ∨ q ∈ bh :: bt := by
          intro S hS
          simp only [Option.map_eq_some_iff] at hS
          rcases hS with ⟨s0, hs0, rfl⟩
          have hs0' : prevRow[m] = some s0 := by simpa [hv_eq] using hs0
          obtain ⟨hs0_len, hs0_mem⟩ := hrow_ok m hm_lt s0 hs0'
          refine ⟨by simp; omega, fun q hq ↦ ?_⟩
          rcases List.mem_append.mp hq with h1 | h2
          · exact hs0_mem q h1
          · right; simp only [List.mem_singleton] at h2; subst h2; exact hv1_mem
        have hcb : ∀ S, (st.1.map fun s ↦ s ++ [v.1]) = some S →
            S.length ≤ (i + 1) + (m + 2) ∧ ∀ q ∈ S, q ∈ W ∨ q ∈ bh :: bt := by
          intro S hS
          simp only [Option.map_eq_some_iff] at hS
          rcases hS with ⟨s0, hs0, rfl⟩
          obtain ⟨hs0_len, hs0_mem⟩ := ih'.1 s0 hs0
          rw [hpref_len] at hs0_len
          refine ⟨by simp; omega, fun q hq ↦ ?_⟩
          rcases List.mem_append.mp hq with h1 | h2
          · exact hs0_mem q h1
          · right; simp only [List.mem_singleton] at h2; subst h2; exact hv1_mem
        have hpick : ∀ S, pickCheaperOpt (v.2.map fun s ↦ s ++ [v.1])
              (st.1.map fun s ↦ s ++ [v.1]) = some S →
            S.length ≤ (i + 1) + (m + 2) ∧ ∀ q ∈ S, q ∈ W ∨ q ∈ bh :: bt := by
          intro S hS
          rcases pickCheaperOpt_eq_left_or_right
            (v.2.map fun s ↦ s ++ [v.1]) (st.1.map fun s ↦ s ++ [v.1]) with heq | heq
          · exact hcw S (heq ▸ hS)
          · exact hcb S (heq ▸ hS)
        refine ⟨?_, ?_, ?_⟩
        · intro S hS; rw [hlen_app]; exact hpick S hS
        · simp [hlen_app, ih'.2.1, hpref_len]
        · intro r hr S hS
          rw [hlen_app]
          cases r with
          | zero =>
            simp only [List.getElem_cons_zero] at hS
            simpa using hpick S hS
          | succ r' =>
            simp only [List.length_cons] at hr
            simp only [List.getElem_cons_succ] at hS
            have h1 := ih'.2.2 r' (by omega) S hS
            rw [hpref_len] at h1
            simpa [show m + 1 - (r' + 1) = m - r' by omega] using h1
    have hout := hfold (bt.zip prevRow).length le_rfl
    rw [List.take_length] at hout
    set final := (bt.zip prevRow).foldl (fun (acc : Option (List (ℚ × Bool)) ×
        List (Option (List (ℚ × Bool)))) p ↦
      let candW := p.2.map fun s ↦ s ++ [p.1]
      let candB := acc.1.map fun s ↦ s ++ [p.1]
      let nxt := pickCheaperOpt candW candB
      (nxt, nxt :: acc.2)) (none, [none])
    have hlen_res : final.2.reverse.length = (bh :: bt).length := by
      simp [final, hout.2.1, hzip_len]
    refine ⟨hlen_res, fun j hj S hS ↦ ?_⟩
    rw [List.getElem_reverse] at hS
    have hj' : final.2.length - 1 - j < final.2.length := by
      rw [List.length_reverse] at hj; omega
    have hres := hout.2.2 _ hj' S hS
    have hfl : final.2.length = (bt.zip prevRow).length + 1 := hout.2.1
    dsimp only [final] at hfl
    have hidx : (bt.zip prevRow).length - (final.2.length - 1 - j) = j := by
      rw [List.length_reverse] at hj
      dsimp only [final] at hj ⊢
      omega
    dsimp only [final] at hidx hres
    rw [hidx] at hres
    exact hres

private lemma stepBlackTable_bounded {W B : List (ℚ × Bool)}
    {prevW : List (List (Option (List (ℚ × Bool))))}
    (hprev : IndexedBoundedTable W B prevW) :
    IndexedBoundedTable W B (stepBlackTable B prevW) := by
  rw [stepBlackTable_def]
  refine ⟨by simp [hprev.1], fun i hi ↦ ?_⟩
  simp only [List.length_map] at hi
  simp only [List.getElem_map]
  obtain ⟨hrow_len, hrow_ok⟩ := hprev.2 i hi
  exact stepBlackRow_ok hrow_len hrow_ok

private lemma stepWhiteTable_bounded {W B : List (ℚ × Bool)}
    {prevB : List (List (Option (List (ℚ × Bool))))}
    (hprev : IndexedBoundedTable W B prevB) :
    IndexedBoundedTable W B (stepWhiteTable W B prevB) := by
  rw [stepWhiteTable_def]
  cases hW : W with
  | nil => simp [IndexedBoundedTable]
  | cons wh wt =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
    let inv (consumed : List ((ℚ × Bool) × List (Option (List (ℚ × Bool)))))
        (st : List (Option (List (ℚ × Bool))) × List (List (Option (List (ℚ × Bool))))) : Prop :=
      (st.1.length = B.length ∧ ∀ j (hj : j < st.1.length) S, st.1[j] = some S →
        S.length ≤ (consumed.length + 1) + (j + 1) ∧ ∀ q ∈ S, q ∈ wh :: wt ∨ q ∈ B) ∧
      st.2.length = consumed.length + 1 ∧
      ∀ r (hr : r < st.2.length), st.2[r].length = B.length ∧
        ∀ j (hj : j < st.2[r].length) S, st.2[r][j] = some S →
          S.length ≤ ((consumed.length - r) + 1) + (j + 1) ∧ ∀ q ∈ S, q ∈ wh :: wt ∨ q ∈ B
    have hzip_len : (wt.zip prevB).length = wt.length := by
      rw [List.length_zip, hprev.1, hW, List.length_cons]; omega
    have hfold : ∀ (n : ℕ) (hn : n ≤ (wt.zip prevB).length),
        inv ((wt.zip prevB).take n)
          (((wt.zip prevB).take n).foldl (fun (acc : List (Option (List (ℚ × Bool))) ×
            List (List (Option (List (ℚ × Bool))))) p ↦
            let newRow := stepWhiteRow p.1 p.2 acc.1
            (newRow, newRow :: acc.2))
            (List.replicate B.length none, [List.replicate B.length none])) := by
      intro n hn
      induction n with
      | zero =>
        simp only [List.take_zero, List.foldl_nil, List.length_nil, Nat.zero_add,
          List.length_singleton, List.length_replicate, inv, List.getElem_replicate]
        refine ⟨⟨by simp, fun j hj S hS ↦ by simp at hS⟩, by simp, fun r hr ↦ ?_⟩
        have hr0 : r = 0 := by omega
        subst hr0
        exact ⟨by simp, fun j hj S hS ↦ by simp at hS⟩
      | succ m ih =>
        have ih' := ih (Nat.le_of_lt hn)
        rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        set pref := (wt.zip prevB).take m
        set st := pref.foldl _ (List.replicate B.length none, [List.replicate B.length none])
        set v := (wt.zip prevB)[m]
        have hpref_len : pref.length = m := List.length_take_of_le (Nat.le_of_lt hn)
        have hlen_app : (pref ++ [v]).length = m + 1 := by simp [hpref_len]
        have hm_lt : m < prevB.length := by
          rw [hprev.1, hW, List.length_cons]; rw [hzip_len] at hn; omega
        have hv_eq : v = (wt[m]'(by rw [hzip_len] at hn; exact hn), prevB[m]'hm_lt) := by
          simp [v, List.getElem_zip]
        have hv1_mem : v.1 ∈ wh :: wt := by
          rw [hv_eq]; exact mem_cons_of_mem wh (List.getElem_mem _)
        obtain ⟨hv2_len, hv2_ok⟩ := hprev.2 m hm_lt
        have hnew_len : (stepWhiteRow v.1 v.2 st.1).length = B.length := by
          simp [stepWhiteRow_def, List.length_zip, hv_eq, hv2_len, ih'.1.1]
        have hnew_ok : ∀ j (hj : j < (stepWhiteRow v.1 v.2 st.1).length) S,
            (stepWhiteRow v.1 v.2 st.1)[j] = some S →
            S.length ≤ (m + 2) + (j + 1) ∧ ∀ q ∈ S, q ∈ wh :: wt ∨ q ∈ B := by
          intro j hj S hS
          rw [hnew_len] at hj
          simp only [stepWhiteRow_def, List.getElem_map, List.getElem_zip] at hS
          have h1 : ∀ S', ((v.2[j]'(by rw [hv_eq, hv2_len]; exact hj)).map fun s ↦ s ++ [v.1]) =
              some S' → S'.length ≤ (m + 2) + (j + 1) ∧ ∀ q ∈ S', q ∈ wh :: wt ∨ q ∈ B := by
            intro S' hS'
            simp only [Option.map_eq_some_iff] at hS'
            rcases hS' with ⟨s0, hs0, rfl⟩
            have hs0' : prevB[m][j] = some s0 := by simpa [hv_eq] using hs0
            obtain ⟨hs0_len, hs0_mem⟩ := hv2_ok j (by rw [hv2_len]; exact hj) s0 hs0'
            refine ⟨by simp; omega, fun q hq ↦ ?_⟩
            rcases List.mem_append.mp hq with hq1 | hq2
            · exact hW ▸ hs0_mem q hq1
            · left; simp only [List.mem_singleton] at hq2; subst hq2; exact hv1_mem
          have h2 : ∀ S', ((st.1[j]'(by rw [ih'.1.1]; exact hj)).map fun s ↦ s ++ [v.1]) =
              some S' → S'.length ≤ (m + 2) + (j + 1) ∧ ∀ q ∈ S', q ∈ wh :: wt ∨ q ∈ B := by
            intro S' hS'
            simp only [Option.map_eq_some_iff] at hS'
            rcases hS' with ⟨s0, hs0, rfl⟩
            obtain ⟨hs0_len, hs0_mem⟩ := ih'.1.2 j (by rw [ih'.1.1]; exact hj) s0 hs0
            rw [hpref_len] at hs0_len
            refine ⟨by simp; omega, fun q hq ↦ ?_⟩
            rcases List.mem_append.mp hq with hq1 | hq2
            · exact hs0_mem q hq1
            · left; simp only [List.mem_singleton] at hq2; subst hq2; exact hv1_mem
          rcases pickCheaperOpt_eq_left_or_right
            ((v.2[j]'(by rw [hv_eq, hv2_len]; exact hj)).map fun s ↦ s ++ [v.1])
            ((st.1[j]'(by rw [ih'.1.1]; exact hj)).map fun s ↦ s ++ [v.1]) with heq | heq
          · exact h1 S (heq ▸ hS)
          · exact h2 S (heq ▸ hS)
        refine ⟨⟨hnew_len, fun j hj S hS ↦ by rw [hlen_app]; exact hnew_ok j hj S hS⟩,
          by simp [hlen_app, ih'.2.1, hpref_len], fun r hr ↦ ?_⟩
        rw [hlen_app]
        cases r with
        | zero =>
          simp only [List.getElem_cons_zero]
          exact ⟨hnew_len, hnew_ok⟩
        | succ r' =>
          simp only [List.length_cons] at hr
          simp only [List.getElem_cons_succ]
          obtain ⟨hl, hcell⟩ := ih'.2.2 r' (by omega)
          refine ⟨hl, fun j hj S hS ↦ ?_⟩
          have h1 := hcell j hj S hS
          rw [hpref_len] at h1
          simpa [show m + 1 - (r' + 1) = m - r' by omega] using h1
    have hout := hfold (wt.zip prevB).length le_rfl
    rw [List.take_length] at hout
    set final := (wt.zip prevB).foldl (fun (acc : List (Option (List (ℚ × Bool))) ×
        List (List (Option (List (ℚ × Bool))))) p ↦
      let newRow := stepWhiteRow p.1 p.2 acc.1
      (newRow, newRow :: acc.2))
      (List.replicate B.length none, [List.replicate B.length none])
    have hlen_res : final.2.reverse.length = (wh :: wt).length := by
      simp [final, hout.2.1, hzip_len]
    refine ⟨hlen_res, fun i hi ↦ ?_⟩
    rw [List.getElem_reverse]
    have hi' : final.2.length - 1 - i < final.2.length := by
      rw [List.length_reverse] at hi; omega
    obtain ⟨hl, hcell⟩ := hout.2.2 _ hi'
    change final.2[final.2.length - 1 - i].length = B.length at hl
    have hfl : final.2.length = (wt.zip prevB).length + 1 := hout.2.1
    have hidx : (wt.zip prevB).length - (final.2.length - 1 - i) = i := by
      rw [List.length_reverse] at hi
      omega
    refine ⟨hl, fun j hj S hS ↦ ?_⟩
    have hres := hcell j hj S hS
    rw [show (wt.zip prevB).length - (final.2.length - 1 - i) = i from hidx] at hres
    simpa [hW] using hres

private lemma orientLastBlockRat_mem_iff {xs : List (ℚ × Bool)} {prev q : ℚ × Bool} :
    q ∈ orientLastBlockRat xs prev ↔ q ∈ xs := by
  rw [orientLastBlockRat_def]
  dsimp only
  split_ifs <;> simp

private lemma orientLastBlockRat_length {xs : List (ℚ × Bool)} {prev : ℚ × Bool} :
    (orientLastBlockRat xs prev).length = xs.length := by
  rw [orientLastBlockRat_def]
  dsimp only
  split_ifs <;> simp

private lemma reverse_headD_eq_getLast {α : Type*} (l : List α) (d : α) (hne : l ≠ []) :
    l.reverse.headD d =
      l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) := by
  have hrev_ne : l.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
  have hlen_lt : l.length - 1 < l.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  cases h : l.reverse with
  | nil => exact absurd h hrev_ne
  | cons x xs =>
    have hhead : some x = some (l[l.length - 1]'hlen_lt) := by
      have h1 : l.reverse.head? = some x := by simp [h]
      have h2 : l.reverse.head? = some (l[l.length - 1]'hlen_lt) := by
        rw [List.head?_reverse, List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      exact h1.symm.trans h2
    simpa [List.headD_cons] using Option.some.inj hhead

private lemma collectLayerExit_bounded {W B : List (ℚ × Bool)}
    {curW curB : List (List (Option (List (ℚ × Bool))))}
    (hW : IndexedBoundedTable W B curW) (hB : IndexedBoundedTable W B curB) :
    BoundedOptWB W B (collectLayerExit W B curW curB) := by
  rw [collectLayerExit_def]
  dsimp only
  split_ifs with hempty
  · intro S hS; cases hS
  have hW_ne : W ≠ [] := fun h ↦ by simp [h] at hempty
  have hB_ne : B ≠ [] := fun h ↦ by simp [h] at hempty
  have hW_pos : 0 < W.length := List.length_pos_of_ne_nil hW_ne
  have hB_pos : 0 < B.length := List.length_pos_of_ne_nil hB_ne
  set wLast := W.reverse.headD (0, false)
  set bLast := B.reverse.headD (0, true)
  have hcurW_ne : curW ≠ [] := fun h ↦
    hW_ne (List.length_eq_zero_iff.mp (hW.1 ▸ congrArg List.length h))
  have hcurW_idx : W.length - 1 < curW.length := by
    rw [hW.1]; exact Nat.sub_lt hW_pos Nat.one_pos
  have hcurW_last : curW.reverse.headD [] = curW[W.length - 1]'hcurW_idx := by
    have := reverse_headD_eq_getLast curW [] hcurW_ne
    simpa [hW.1] using this
  have hfromW : ∀ o ∈ ((curW.reverse.headD []).zipIdx.map fun p ↦
      if decide (p.2 + 1 < B.length) then
        p.1.map fun s ↦ s ++ orientLastBlockRat (B.drop (p.2 + 1)) wLast
      else none), BoundedOptWB W B o := by
    intro o ho S hS
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ho
    simp only [List.length_map, List.length_zipIdx] at hidx
    simp only [List.getElem_map, List.getElem_zipIdx] at hget
    rw [← hget] at hS
    split_ifs at hS with hlt
    simp only [Option.map_eq_some_iff] at hS
    rcases hS with ⟨s0, hs0, rfl⟩
    simp only [decide_eq_true_eq] at hlt
    simp only [hcurW_last] at hs0 hidx
    obtain ⟨hs0_len, hs0_mem⟩ := (hW.2 (W.length - 1) hcurW_idx).2 idx hidx s0 hs0
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, orientLastBlockRat_length, List.length_drop]
      omega
    · intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact hs0_mem q h1
      · right; exact List.mem_of_mem_drop (orientLastBlockRat_mem_iff.mp h2)
  have hfromB : ∀ o ∈ (curB.zipIdx.map fun p ↦
      if decide (p.2 + 1 < W.length) then
        (p.1.reverse.headD none).map fun s ↦
          s ++ orientLastBlockRat (W.drop (p.2 + 1)) bLast
      else none), BoundedOptWB W B o := by
    intro o ho S hS
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ho
    simp only [List.length_map, List.length_zipIdx] at hidx
    simp only [List.getElem_map, List.getElem_zipIdx] at hget
    rw [← hget] at hS
    split_ifs at hS with hlt
    simp only [Option.map_eq_some_iff] at hS
    rcases hS with ⟨s0, hs0, rfl⟩
    simp only [decide_eq_true_eq] at hlt
    obtain ⟨hlen_row, hrow_ok⟩ := hB.2 idx hidx
    have hrow_ne : curB[idx] ≠ [] := fun h ↦
      hB_ne (List.length_eq_zero_iff.mp (hlen_row ▸ congrArg List.length h))
    have hj_lt : B.length - 1 < curB[idx].length := by
      rw [hlen_row]; exact Nat.sub_lt hB_pos Nat.one_pos
    have hhead : curB[idx].reverse.headD none = curB[idx][B.length - 1]'hj_lt := by
      have := reverse_headD_eq_getLast curB[idx] none hrow_ne
      simpa [hlen_row] using this
    rw [hhead] at hs0
    obtain ⟨hs0_len, hs0_mem⟩ := hrow_ok (B.length - 1) hj_lt s0 hs0
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, orientLastBlockRat_length, List.length_drop]
      omega
    · intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact hs0_mem q h1
      · left; exact List.mem_of_mem_drop (orientLastBlockRat_mem_iff.mp h2)
  intro S hS
  rcases foldl_pickCheaperOpt_mem_or_eq _ none with hnone | ⟨o, ho, heq⟩
  · rw [hnone] at hS; cases hS
  · rw [heq] at hS
    rcases List.mem_append.mp ho with hw | hb
    · exact hfromW o hw S hS
    · exact hfromB o hb S hS

@[fun_prop]
private lemma dpBestExitWB_polyTime :
    ComputableInPolyTime (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ ↦
      dpBestExitWB p.1.1 p.1.2 p.2)
      (encPair (encPair encCandRat encCandRat) encUnary) encOptCand := by
  simp_rw [dpBestExitWB_def]
  let parFn : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ → List (ℚ × Bool) × List (ℚ × Bool) :=
    Prod.fst
  let countFn : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ → ℕ := fun p ↦ p.2 - 1
  let initFn : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ → DPState := fun p ↦
    (initWhiteTable p.1.1 p.1.2, initBlackTable p.1.1 p.1.2, none)
  let inv : ((List (ℚ × Bool) × List (ℚ × Bool)) × ℕ) → ℕ → DPState → Prop :=
    fun p _ st ↦
      IndexedBoundedTable p.1.1 p.1.2 st.1 ∧
      IndexedBoundedTable p.1.1 p.1.2 st.2.1 ∧
      BoundedOptWB p.1.1 p.1.2 st.2.2
  have hiter := ComputableInPolyTime.iterateWith_spec
    (encIn := encPair (encPair encCandRat encCandRat) encUnary)
    (encState := encPair encTable (encPair encTable encOptCand))
    (encPar := encPair encCandRat encCandRat)
    (par := parFn) (count := countFn) (init := initFn) (step := dpLayerStep)
    (by fun_prop)
    (by dsimp only [countFn]; fun_prop)
    (by dsimp only [initFn]; fun_prop)
    dpLayerStep_polyTime
    inv
    (fun p ↦ ⟨initWhiteTable_bounded p.1.1 p.1.2, initBlackTable_bounded p.1.1 p.1.2,
      fun _ h ↦ by cases h⟩)
    (fun p _ st _ ⟨hW, hB, hExit⟩ ↦ by
      simp only [dpLayerStep_def]
      refine ⟨stepWhiteTable_bounded hB, stepBlackTable_bounded hW, fun S hS ↦ ?_⟩
      have hcol := collectLayerExit_bounded hW hB
      rcases pickCheaperOpt_eq_left_or_right
        st.2.2 (collectLayerExit p.1.1 p.1.2 st.1 st.2.1) with heq | heq
      · exact hExit S (heq ▸ hS)
      · exact hcol S (heq ▸ hS))
    (size := fun p ↦
      let LW := (encCandRat p.1.1).length
      let LB := (encCandRat p.1.2).length
      let C := (LW + LB) * (2 * (LW + LB) + 1)
      let O := 1 + C
      let R := LB * (2 * O + 1)
      let T := LW * (2 * R + 1)
      2 * T + 1 + (2 * T + 1 + O))
    (by
      let fW : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ → ℕ := fun p ↦ (encCandRat p.1.1).length
      let fB : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ → ℕ := fun p ↦ (encCandRat p.1.2).length
      have hfW : PolyBounded (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ ↦
          (encPair (encPair encCandRat encCandRat) encUnary p).length) fW :=
        PolyBounded.mono PolyBounded.self (fun p ↦
          (length_le_encPair_left _ _ p.1).trans (length_le_encPair_left _ _ p))
      have hfB : PolyBounded (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ ↦
          (encPair (encPair encCandRat encCandRat) encUnary p).length) fB :=
        PolyBounded.mono PolyBounded.self (fun p ↦
          (length_le_encPair_right _ _ p.1).trans (length_le_encPair_left _ _ p))
      let sumWB := hfW.add hfB
      let Cfn := sumWB.mul ((PolyBounded.const 2 |>.mul sumWB).add (PolyBounded.const 1))
      let Ofn := (PolyBounded.const 1).add Cfn
      let Rfn := hfB.mul ((PolyBounded.const 2 |>.mul Ofn).add (PolyBounded.const 1))
      let Tfn := hfW.mul ((PolyBounded.const 2 |>.mul Rfn).add (PolyBounded.const 1))
      exact ((PolyBounded.const 2 |>.mul Tfn).add (PolyBounded.const 1)).add
        (((PolyBounded.const 2 |>.mul Tfn).add (PolyBounded.const 1)).add Ofn))
    (fun p _ st _ ⟨hW, hB, hExit⟩ ↦ by
      have hOpt_le : ∀ o, BoundedOptWB p.1.1 p.1.2 o →
          (encOptCand o).length ≤ 1 + (p.1.1.length + p.1.2.length) *
            (2 * ((encCandRat p.1.1).length + (encCandRat p.1.2).length) + 1) := by
        intro o ho
        cases o with
        | none => simp
        | some s =>
          simp only [encOption_some, List.length_cons]
          have hbc := boundedCand_enc_le (ho s rfl)
          omega
      have hTab_le : ∀ T, IndexedBoundedTable p.1.1 p.1.2 T →
          (encTable T).length ≤ (encCandRat p.1.1).length *
            (2 * ((encCandRat p.1.2).length * (2 * (1 + ((encCandRat p.1.1).length +
              (encCandRat p.1.2).length) *
              (2 * ((encCandRat p.1.1).length + (encCandRat p.1.2).length) + 1)) + 1)) + 1) := by
        intro T hT
        have hrow_T : ∀ r ∈ T, (encRow r).length ≤ (encCandRat p.1.2).length *
            (2 * (1 + ((encCandRat p.1.1).length + (encCandRat p.1.2).length) *
              (2 * ((encCandRat p.1.1).length + (encCandRat p.1.2).length) + 1)) + 1) := by
          intro r hr
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
          obtain ⟨hlen_r, hcell_r⟩ := hT.2 i hi
          have ho_T : ∀ o ∈ T[i], (encOptCand o).length ≤ 1 + ((encCandRat p.1.1).length +
              (encCandRat p.1.2).length) *
              (2 * ((encCandRat p.1.1).length + (encCandRat p.1.2).length) + 1) := by
            intro o ho
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
            have ho_bd : BoundedOptWB p.1.1 p.1.2 T[i][j] := by
              intro s hs
              obtain ⟨hslen, hsmem⟩ := hcell_r j hj s hs
              refine ⟨?_, hsmem⟩
              have hi' : i < p.1.1.length := hT.1 ▸ hi
              have hj' : j < p.1.2.length := hlen_r ▸ hj
              omega
            refine (hOpt_le _ ho_bd).trans ?_
            have hW_len : p.1.1.length ≤ (encCandRat p.1.1).length :=
              length_le_length_encList encJobRat p.1.1
            have hB_len : p.1.2.length ≤ (encCandRat p.1.2).length :=
              length_le_length_encList encJobRat p.1.2
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) 1
          refine (length_encList_le encOptCand T[i] ho_T).trans ?_
          exact Nat.mul_le_mul_right _ (hlen_r ▸ length_le_length_encList encJobRat p.1.2)
        refine (length_encList_le encRow T hrow_T).trans ?_
        exact Nat.mul_le_mul_right _ (hT.1 ▸ length_le_length_encList encJobRat p.1.1)
      have hW_len : p.1.1.length ≤ (encCandRat p.1.1).length :=
        length_le_length_encList encJobRat p.1.1
      have hB_len : p.1.2.length ≤ (encCandRat p.1.2).length :=
        length_le_length_encList encJobRat p.1.2
      have hT1 := hTab_le st.1 hW
      have hT2 := hTab_le st.2.1 hB
      have hE : (encOptCand st.2.2).length ≤ 1 + ((encCandRat p.1.1).length +
          (encCandRat p.1.2).length) *
          (2 * ((encCandRat p.1.1).length + (encCandRat p.1.2).length) + 1) :=
        (hOpt_le st.2.2 hExit).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) 1)
      rw [length_encPair, length_encPair]
      dsimp only
      omega)
  exact hiter.1.snd'.snd'

@[fun_prop]
private lemma oneChangeCandidatesRat_polyTime :
    ComputableInPolyTime (fun p : List (ℚ × Bool) × List (ℚ × Bool) ↦
      oneChangeCandidatesRat p.1 p.2)
      (encPair encCandRat encCandRat) (encList encCandRat) := by
  simp_rw [oneChangeCandidatesRat_def]
  fun_prop

/-- **Formal multi-tape Turing machine polynomial-time complexity** of `solveTwoColorRat`:
`solveTwoColorRat` is computable in polynomial time (`Turing.MultiTapeTM.ComputableInPolyTime`)
under the standard framed rational-job list encoding and binary natural encoding
`encPair (encList (encPair encRat encBool)) encNat`. -/
theorem solveTwoColorRat_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List (ℚ × Bool) × ℕ ↦ solveTwoColorRat p.1 p.2)
      (encPair (encList (encPair encRat encBool)) encNat)
      (encList (encPair encRat encBool)) := by
  let coreFn : ((List (ℚ × Bool) × List (ℚ × Bool)) × ℕ) → List (ℚ × Bool) :=
    fun q ↦
      let W := q.1.1
      let B := q.1.2
      let kEff := q.2
      let cands := oneChangeCandidatesRat W B ++
        (dpBestExitWB W B kEff).elim [] (fun s ↦ [s])
      let opt := cands.foldl (fun acc S ↦
        if decide (totalColorChangeRat S ≤ kEff) then pickCheaperOpt acc (some S) else acc) none
      opt.getD (W ++ B)
  have hcore : ComputableInPolyTime coreFn
      (encPair (encPair encCandRat encCandRat) encUnary) encCandRat := by
    dsimp only [coreFn]
    let candsFn : ((List (ℚ × Bool) × List (ℚ × Bool)) × ℕ) → List (List (ℚ × Bool)) :=
      fun q ↦ oneChangeCandidatesRat q.1.1 q.1.2 ++
        (dpBestExitWB q.1.1 q.1.2 q.2).elim [] (fun s ↦ [s])
    have hcands : ComputableInPolyTime candsFn
        (encPair (encPair encCandRat encCandRat) encUnary) (encList encCandRat) := by
      dsimp only [candsFn]
      have hd : ComputableInPolyTime (fun q : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ ↦
          (dpBestExitWB q.1.1 q.1.2 q.2).elim [] (fun s ↦ [s]))
          (encPair (encPair encCandRat encCandRat) encUnary) (encList encCandRat) := by
        refine optionElimWithInput dpBestExitWB_polyTime (const []) ?_
        fun_prop
      exact (listAppend encCandRat).comp
        ((oneChangeCandidatesRat_polyTime.comp (fst _ _)).prod hd)
    let stepFn : ℕ → Option (List (ℚ × Bool)) → List (ℚ × Bool) → Option (List (ℚ × Bool)) :=
      fun k acc S ↦
        if decide (totalColorChangeRat S ≤ k) then pickCheaperOpt acc (some S) else acc
    have hstep : ComputableInPolyTime
        (fun p : (ℕ × Option (List (ℚ × Bool))) × List (ℚ × Bool) ↦
          stepFn p.1.1 p.1.2 p.2)
        (encPair (encPair encUnary encOptCand) encCandRat) encOptCand := by
      dsimp only [stepFn]
      fun_prop
    let inv : ((List (ℚ × Bool) × List (ℚ × Bool)) × ℕ) → List (List (ℚ × Bool)) →
        Option (List (ℚ × Bool)) → Prop :=
      fun q _ state ↦ state = none ∨ ∃ S ∈ candsFn q, state = some S
    have hfold := ComputableInPolyTime.foldlWith_spec
      (encIn := encPair (encPair encCandRat encCandRat) encUnary)
      (encA := encCandRat) (encB := encOptCand) (encL := encList encCandRat) (encP := encUnary)
      (par := Prod.snd) (list := candsFn) (init := fun _ ↦ none) (step := stepFn)
      (by fun_prop) hcands (const none) hstep inv
      (fun _ ↦ Or.inl rfl)
      (fun q _ state v hpref hinv ↦ by
        have hv_mem : v ∈ candsFn q := hpref.mem (by simp)
        dsimp only [stepFn]
        split_ifs
        · rcases pickCheaperOpt_eq_left_or_right state (some v) with heq | heq
          · simpa [inv, heq] using hinv
          · exact Or.inr ⟨v, hv_mem, heq⟩
        · exact hinv)
      (size := fun q ↦ 1 + (encList encCandRat (candsFn q)).length)
      (PolyBounded.const 1 |>.add hcands.polyBounded_length)
      (fun q _ state _ hinv ↦ by
        rcases hinv with rfl | ⟨S, hS_mem, rfl⟩
        · simp
        · simp only [encOption_some, List.length_cons]
          have hmem := length_le_encList_of_mem encCandRat hS_mem
          omega)
    exact optionGetDWithInput hfold.1 (by fun_prop)
  have hprep : ComputableInPolyTime
      (fun p : List (ℚ × Bool) × ℕ ↦
        ((sortByTempAscRat (p.1.filter fun q ↦ !q.2),
          sortByTempAscRat (p.1.filter fun q ↦ q.2)), min p.2 p.1.length))
      (encPair encCandRat encNat)
      (encPair (encPair encCandRat encCandRat) encUnary) := by
    have hW : ComputableInPolyTime
        (fun p : List (ℚ × Bool) × ℕ ↦ sortByTempAscRat (p.1.filter fun q ↦ !q.2))
        (encPair encCandRat encNat) encCandRat := by
      refine sortByTempAscRat_polyTime.comp ?_
      refine filterWithInput (fst encCandRat encNat) ?_
      fun_prop
    have hB : ComputableInPolyTime
        (fun p : List (ℚ × Bool) × ℕ ↦ sortByTempAscRat (p.1.filter fun q ↦ q.2))
        (encPair encCandRat encNat) encCandRat := by
      refine sortByTempAscRat_polyTime.comp ?_
      refine filterWithInput (fst encCandRat encNat) ?_
      fun_prop
    have hk : ComputableInPolyTime
        (fun p : List (ℚ × Bool) × ℕ ↦ min p.2 p.1.length)
        (encPair encCandRat encNat) encUnary := by
      have hmin := binary_min_unary'
        ((length_list encJobRat).comp (fst encCandRat encNat))
        (snd encCandRat encNat)
      have heq : (fun p : List (ℚ × Bool) × ℕ ↦ min p.1.length p.2) =
          (fun p : List (ℚ × Bool) × ℕ ↦ min p.2 p.1.length) :=
        funext fun p ↦ Nat.min_comm p.1.length p.2
      exact heq ▸ hmin
    exact (hW.prod hB).prod hk
  have heq : (fun p : List (ℚ × Bool) × ℕ ↦ coreFn ((sortByTempAscRat (p.1.filter fun q ↦ !q.2),
        sortByTempAscRat (p.1.filter fun q ↦ q.2)), min p.2 p.1.length)) =
      (fun p : List (ℚ × Bool) × ℕ ↦ solveTwoColorRat p.1 p.2) :=
    funext fun p ↦ (solveTwoColorRat_def p.1 p.2).symm
  exact heq ▸ hcore.comp hprep

end Papers.arxiv_2507_20611
