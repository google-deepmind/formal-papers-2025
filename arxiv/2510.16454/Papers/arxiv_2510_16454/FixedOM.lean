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

public import Papers.arxiv_2510_16454.OrderMaintAux
public import Papers.arxiv_2510_16454.PingPongState

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Capacity Worst-Case Order Maintenance (`FixedOM H`)

Combines:
1. Micro-buckets of size `< 2 * H` (splitting immediately at `2 * H` into two of size `H`),
2. Macro-buckets holding `≤ 21 * H` micro-buckets (total elements `≤ 21 * H ^ 2`, guaranteed by the
   `Real.exp` Splitting Pebble Game in `OrderMaintAux.lean`),
3. A `MaxAvl` priority tree over `(macroSize, macroId)` (`height ≤ 2 * H + 1`), and
4. A live worst-case `O(H)` `PingPongState H` over macro-bucket IDs.

Supports `O(1)` worst-case `compare` and `O(H)` worst-case `insertAfter` (≤ `1000 * H + 3000`
atomic steps) up to capacity `2 ^ H` (`H ≥ 4`). Unbounded capacity via Overmars global rebuilding
lives in `OrderMaintenance.lean`.

## Main definitions

* `Papers.«arxiv-2510.16454».FixedOM`: fixed-capacity `2 ^ H` order-maintenance state.
* `Papers.«arxiv-2510.16454».FixedOM.compare`, `FixedOM.insertAfter`: `O(1)` comparison and
  `O(H)` worst-case insertion.

## Main results

* `Papers.«arxiv-2510.16454».FixedOM.compare_iff_idxOf_lt`: exact `O(1)` comparison correctness.
* `Papers.«arxiv-2510.16454».FixedOM.singleton_inv`, `FixedOM.insertAfter_spec`: full invariant
  preservation and `≤ 1000 * H + 3000` worst-case step bound.

## References

* P. F. Dietz and D. D. Sleator, *Two algorithms for maintaining order in a list*,
  Proc. 19th STOC (1987), pp. 365–372.
* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454 (2025).
-/

namespace Papers.arxiv_2510_16454

public section

/-! ### Helper Lemmas: `idxOf` over `flatMap`, `splitByWeight`, and `pebblePot` over `range` -/

private lemma idxOf_append_left_of_mem {α : Type*} [DecidableEq α] {l1 l2 : List α} {x : α}
    (hx : x ∈ l1) : (l1 ++ l2).idxOf x = l1.idxOf x := by
  induction l1 with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hax : (a == x) = true
    · simp [hax]
    · have hax_f : (a == x) = false := Bool.eq_false_iff.mpr hax
      simp only [hax_f, Bool.false_eq_true, ↓reduceIte]
      have hne : x ≠ a := fun h => hax (by simp [h])
      have hmem : x ∈ rest := (List.mem_cons.mp hx).resolve_left hne
      rw [ih hmem]

private lemma idxOf_append_right_of_notMem {α : Type*} [DecidableEq α] {l1 l2 : List α} {x : α}
    (hx : x ∉ l1) : (l1 ++ l2).idxOf x = l1.length + l2.idxOf x := by
  induction l1 with
  | nil => simp
  | cons a rest ih =>
    have hne : a ≠ x := fun h => hx (h ▸ List.mem_cons_self)
    have hba : (a == x) = false := beq_false_of_ne hne
    have hnot : x ∉ rest := fun hm => hx (List.mem_cons_of_mem _ hm)
    simp only [List.cons_append, List.idxOf_cons, hba, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, ih hnot]
    omega

private lemma idxOf_lt_of_flatMap {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ks : List α} {f : α → List β}
    (hnd : (ks.flatMap f).Nodup)
    {k1 k2 : α} {x y : β}
    (hk1 : k1 ∈ ks) (hk2 : k2 ∈ ks) (hx : x ∈ f k1) (hy : y ∈ f k2) :
    (ks.flatMap f).idxOf x < (ks.flatMap f).idxOf y ↔
      ks.idxOf k1 < ks.idxOf k2 ∨ (k1 = k2 ∧ (f k1).idxOf x < (f k1).idxOf y) := by
  induction ks with
  | nil => cases hk1
  | cons a rest ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rcases hnd with ⟨hnd_a, hnd_r, hdisj⟩
    simp only [List.flatMap_cons, List.idxOf_cons]
    rcases List.mem_cons.mp hk1 with rfl | hk1' <;>
      rcases List.mem_cons.mp hk2 with rfl | hk2'
    · simp only [beq_self_eq_true, ↓reduceIte, lt_self_iff_false, false_or, true_and]
      rw [idxOf_append_left_of_mem hx, idxOf_append_left_of_mem hy]
    · have hne : k1 ≠ k2 := fun h => by
        subst h; exact hdisj y hy y (List.mem_flatMap.mpr ⟨k1, hk2', hy⟩) rfl
      have hba : (k1 == k2) = false := beq_false_of_ne hne
      have hynot : y ∉ f k1 := fun h => hdisj y h y (List.mem_flatMap.mpr ⟨k2, hk2', hy⟩) rfl
      rw [idxOf_append_left_of_mem hx, idxOf_append_right_of_notMem hynot]
      simp only [beq_self_eq_true, hba, Bool.false_eq_true, ↓reduceIte, hne, false_and, or_false]
      have hxlt : (f k1).idxOf x < (f k1).length := List.idxOf_lt_length_iff.mpr hx
      exact ⟨fun _ => Nat.zero_lt_succ _, fun _ => by omega⟩
    · have hne : k2 ≠ k1 := fun h => by
        subst h; exact hdisj x hx x (List.mem_flatMap.mpr ⟨k2, hk1', hx⟩) rfl
      have hba : (k2 == k1) = false := beq_false_of_ne hne
      have hxnot : x ∉ f k2 := fun h => hdisj x h x (List.mem_flatMap.mpr ⟨k1, hk1', hx⟩) rfl
      rw [idxOf_append_right_of_notMem hxnot, idxOf_append_left_of_mem hy]
      simp only [beq_self_eq_true, hba, Bool.false_eq_true, ↓reduceIte, hne.symm, false_and,
        or_false]
      have hylt : (f k2).idxOf y < (f k2).length := List.idxOf_lt_length_iff.mpr hy
      exact ⟨fun h => by omega, fun h => by omega⟩
    · have hne1 : a ≠ k1 := fun h => by
        subst h; exact hdisj x hx x (List.mem_flatMap.mpr ⟨a, hk1', hx⟩) rfl
      have hne2 : a ≠ k2 := fun h => by
        subst h; exact hdisj y hy y (List.mem_flatMap.mpr ⟨a, hk2', hy⟩) rfl
      have hxnot : x ∉ f a := fun h => hdisj x h x (List.mem_flatMap.mpr ⟨k1, hk1', hx⟩) rfl
      have hynot : y ∉ f a := fun h => hdisj y h y (List.mem_flatMap.mpr ⟨k2, hk2', hy⟩) rfl
      rw [idxOf_append_right_of_notMem hxnot, idxOf_append_right_of_notMem hynot]
      simp only [beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.false_eq_true, ↓reduceIte,
        Nat.add_lt_add_iff_left, Nat.succ_lt_succ_iff]
      exact ih hnd_r hk1' hk2'

private lemma idxOf_of_getElem {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {i : ℕ} (hi : i < l.length) : l.idxOf l[i] = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.getElem_cons_succ, List.idxOf_cons]
      have hne : a ≠ rest[i']'(by simp at hi; omega) :=
        fun h => hnd.1 (h ▸ List.getElem_mem _)
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
        ih hnd.2 (by simp at hi; omega)]

/-- Split a nonempty list `ms` into `(msL, msR, szL)` at the first prefix whose weight sum reaches
`target`. Runs in `O(ms.length)` steps. -/
@[expose] def splitByWeightAux (weight : ℕ → ℕ) (target acc : ℕ) :
    List ℕ → List ℕ × List ℕ × ℕ
  | [] => ([], [], acc)
  | u :: rest =>
    let acc' := acc + weight u
    if acc' ≥ target then ([u], rest, acc')
    else
      let (l, r, tot) := splitByWeightAux weight target acc' rest
      (u :: l, r, tot)

lemma splitByWeightAux_spec (weight : ℕ → ℕ) (target B : ℕ) :
    ∀ (acc : ℕ) (ms : List ℕ),
    acc < target →
    target ≤ acc + (ms.map weight).sum →
    (∀ u ∈ ms, weight u < B) →
    let (l, r, tot) := splitByWeightAux weight target acc ms
    l ++ r = ms ∧
    l ≠ [] ∧
    tot = acc + (l.map weight).sum ∧
    target ≤ tot ∧
    tot < target + B ∧
    (target + B ≤ acc + (ms.map weight).sum → r ≠ [])
  | acc, [], hlt, hge, _ => by simp at hge; omega
  | acc, u :: rest, hlt, hge, hB => by
    simp only [List.map_cons, List.sum_cons] at hge
    have huB : weight u < B := hB u List.mem_cons_self
    dsimp only [splitByWeightAux]
    by_cases hreach : acc + weight u ≥ target
    · rw [ite_eq_left_iff.mpr fun h => absurd hreach h]
      dsimp only
      refine ⟨rfl, by simp, by simp, hreach, by omega, fun hbig => ?_⟩
      intro hr; subst hr; simp at hbig; omega
    · rw [ite_eq_right_iff.mpr fun h => absurd h hreach]
      dsimp only
      have ih := splitByWeightAux_spec weight target B (acc + weight u) rest
        (by omega) (by omega) (fun v hv => hB v (List.mem_cons_of_mem _ hv))
      rcases hsp : splitByWeightAux weight target (acc + weight u) rest with ⟨l, r, tot⟩
      rw [hsp] at ih; dsimp only at ih ⊢
      rcases ih with ⟨happ, _, htot, hge', hlt', hne_r⟩
      refine ⟨by simp [happ], by simp, by simp [htot, Nat.add_assoc], hge', hlt', fun hbig => ?_⟩
      simp only [List.map_cons, List.sum_cons] at hbig
      exact hne_r (by omega)

private lemma list_range_map_split {M m : ℕ} (hm : m < M) {α : Type*} (f : ℕ → α) :
    (List.range M).map f =
      (List.range m).map f ++ [f m] ++ ((List.range (M - (m + 1))).map fun k => f (m + 1 + k)) := by
  have h1 : M = (m + 1) + (M - (m + 1)) := by omega
  conv_lhs => rw [h1, List.range_add, List.range_succ]
  simp [List.map_append, List.append_assoc]

lemma sum_range_update_add {M m : ℕ} (hm : m < M) (f : ℕ → ℕ) (d : ℕ) :
    ((List.range M).map fun k => if k = m then f k + d else f k).sum =
      ((List.range M).map f).sum + d := by
  rw [list_range_map_split hm (fun k => if k = m then f k + d else f k),
    list_range_map_split hm f]
  have hpre : (List.range m).map (fun k => if k = m then f k + d else f k) =
      (List.range m).map f := by
    apply List.map_congr_left
    intro k hk; rw [List.mem_range] at hk
    simp [Nat.ne_of_lt hk]
  have hsuf : (List.range (M - (m + 1))).map
      (fun k => if m + 1 + k = m then f (m + 1 + k) + d else f (m + 1 + k)) =
      (List.range (M - (m + 1))).map (fun k => f (m + 1 + k)) := by
    apply List.map_congr_left
    intro k _; have : m + 1 + k ≠ m := by omega
    simp [this]
  rw [hpre, hsuf]
  simp only [↓reduceIte, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
  omega

lemma pebblePot_split_range {H M mMax szL szR : ℕ} (hm : mMax < M) (f : ℕ → ℕ) :
    let g : ℕ → ℕ := fun k => if k = mMax then szL else if k = M then szR else f k
    pebblePot H ((List.range (M + 1)).map g) + Real.exp (pebbleAlpha H * (f mMax : ℝ)) =
      pebblePot H ((List.range M).map f) +
        Real.exp (pebbleAlpha H * (szL : ℝ)) + Real.exp (pebbleAlpha H * (szR : ℝ)) := by
  intro g
  simp only [pebblePot_eq_sum, List.range_succ, List.map_append, List.map_singleton,
    List.sum_append,
    List.sum_cons, List.sum_nil, add_zero]
  have hgM : g M = szR := by
    simp [g, Nat.ne_of_gt hm]
  rw [hgM]
  rw [list_range_map_split hm g, list_range_map_split hm f]
  have hpre : (List.range mMax).map g = (List.range mMax).map f := by
    apply List.map_congr_left
    intro k hk; rw [List.mem_range] at hk
    have h1 : k ≠ mMax := by omega
    have h2 : k ≠ M := by omega
    simp [g, h1, h2]
  have hsuf : (List.range (M - (mMax + 1))).map (fun k => g (mMax + 1 + k)) =
      (List.range (M - (mMax + 1))).map (fun k => f (mMax + 1 + k)) := by
    apply List.map_congr_left
    intro k hk; rw [List.mem_range] at hk
    have h1 : mMax + 1 + k ≠ mMax := by omega
    have h2 : mMax + 1 + k ≠ M := by omega
    simp [g, h1, h2]
  rw [hpre, hsuf]
  simp only [g, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, add_zero]
  ring

lemma zipWith_add_range (M : ℕ) (base cur : ℕ → ℕ)
    (hle : ∀ m < M, base m ≤ cur m) :
    List.zipWith (· + ·) ((List.range M).map base) ((List.range M).map fun m => cur m - base m) =
      (List.range M).map cur := by
  have haux : ∀ l : List ℕ, (∀ m ∈ l, base m ≤ cur m) →
      List.zipWith (· + ·) (l.map base) (l.map fun m => cur m - base m) = l.map cur := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro h
      simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq]
      exact ⟨Nat.add_sub_of_le (h a List.mem_cons_self),
        ih fun m hm => h m (List.mem_cons_of_mem _ hm)⟩
  exact haux (List.range M) fun m hm => hle m (List.mem_range.mp hm)

lemma insertAfterList_flatMap_unique {α : Type*}
    {ks : List α} {f f' : α → List ℕ} {k0 : α} {x y : ℕ}
    (hnd : (ks.flatMap f).Nodup) (hk0 : k0 ∈ ks) (hx : x ∈ f k0)
    (hf0 : f' k0 = PPNode.insertAfterList x y (f k0))
    (hother : ∀ k ∈ ks, k ≠ k0 → f' k = f k) :
    ks.flatMap f' = PPNode.insertAfterList x y (ks.flatMap f) := by
  induction ks with
  | nil => cases hk0
  | cons a rest ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rcases hnd with ⟨hnd_a, hnd_r, hdisj⟩
    simp only [List.flatMap_cons]
    rcases List.mem_cons.mp hk0 with rfl | hk0'
    · have hrest : rest.flatMap f' = rest.flatMap f := by
        apply List.flatMap_congr
        intro k hk
        apply hother k (List.mem_cons_of_mem _ hk)
        intro hka; subst hka
        exact hdisj x hx x (List.mem_flatMap.mpr ⟨k, hk, hx⟩) rfl
      rw [hf0, hrest]
      obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem hnd_a hx
      have htot_nd : (pre ++ [x] ++ (suf ++ rest.flatMap f)).Nodup := by
        have h' : (f k0 ++ rest.flatMap f).Nodup :=
          List.nodup_append.mpr ⟨hnd_a, hnd_r, hdisj⟩
        simpa [h1, List.append_assoc] using h'
      have htot := PPNode.insertAfterList_eq_of_mem htot_nd (x := x) (newId := y) (by simp)
      obtain ⟨pre2, suf2, heq1, heq2⟩ := htot
      have h1' : f k0 ++ rest.flatMap f = pre ++ [x] ++ (suf ++ rest.flatMap f) := by
        rw [h1]; simp [List.append_assoc]
      rw [h1', h2]
      have huniq : pre2 = pre ∧ suf2 = suf ++ rest.flatMap f := by
        have hnd2 : (pre2 ++ [x] ++ suf2).Nodup := heq1 ▸ htot_nd
        have hnot1 : x ∉ pre := by
          rw [List.nodup_append, List.nodup_append] at htot_nd
          intro hm; exact htot_nd.1.2.2 x hm x List.mem_cons_self rfl
        have hnot2 : x ∉ pre2 := by
          rw [List.nodup_append, List.nodup_append] at hnd2
          intro hm; exact hnd2.1.2.2 x hm x List.mem_cons_self rfl
        have hlen : pre2.length = pre.length := by
          have hi1 := idxOf_append_right_of_notMem (l2 := [x] ++ (suf ++ rest.flatMap f)) hnot1
          have hi2 := idxOf_append_right_of_notMem (l2 := [x] ++ suf2) hnot2
          simp only [List.append_assoc] at heq1
          have hi3 : (pre2 ++ ([x] ++ suf2)).idxOf x =
              (pre ++ ([x] ++ (suf ++ rest.flatMap f))).idxOf x := by rw [← heq1]
          rw [hi2, hi1] at hi3; simpa using hi3
        have heq_a : pre2 ++ (x :: suf2) = pre ++ (x :: (suf ++ rest.flatMap f)) := by
          simpa [List.append_assoc] using heq1.symm
        obtain ⟨hp, hs⟩ := List.append_inj heq_a hlen
        exact ⟨hp, List.cons.inj hs |>.2⟩
      rw [heq2, huniq.1, huniq.2]; simp [List.append_assoc]
    · have hne : a ≠ k0 := fun h => by
        subst h; exact hdisj x hx x (List.mem_flatMap.mpr ⟨a, hk0', hx⟩) rfl
      have hfa : f' a = f a := hother a List.mem_cons_self hne
      have hxnot : x ∉ f a := fun h => hdisj x h x (List.mem_flatMap.mpr ⟨k0, hk0', hx⟩) rfl
      rw [hfa, ih hnd_r hk0' (fun k hk hnk => hother k (List.mem_cons_of_mem _ hk) hnk)]
      have hpush : ∀ (l1 l2 : List ℕ), x ∉ l1 →
          PPNode.insertAfterList x y (l1 ++ l2) = l1 ++ PPNode.insertAfterList x y l2 := by
        intro l1 l2 hnot
        induction l1 with
        | nil => rfl
        | cons b bs ih1 =>
          have hbx : b ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
          simp only [List.cons_append, PPNode.insertAfterList_cons, hbx, ↓reduceIte,
            ih1 (fun hm => hnot (List.mem_cons_of_mem _ hm))]
      exact (hpush (f a) (rest.flatMap f) hxnot).symm

/-! ### Fixed-Capacity `FixedOM H` Structure and Operations -/

/-- Fixed-capacity (`2 ^ H`, `H ≥ 4`) worst-case Order Maintenance state supporting:
- `compare x y` in `O(1)` worst-case time,
- `insertAfter x newId` in `≤ 1000 * H + 3000` atomic steps. -/
structure FixedOM (H : ℕ) where
  /-- Top-level `PingPongState H` maintaining ordered macro-bucket IDs. -/
  pp : PingPongState H
  /-- Mapping from macro-bucket ID to its ordered list of micro-bucket IDs. -/
  macroMicros : Array (List ℕ)
  /-- Cached total element count inside each macro-bucket. -/
  macroSize : Array ℕ
  /-- Mapping from micro-bucket ID to its ordered list of element IDs. -/
  microElems : Array (List ℕ)
  /-- Element lookup table storing `(microId, indexInMicro)`. -/
  elemPos : Array (ℕ × ℕ)
  /-- Micro-bucket lookup table storing `(macroId, indexInMacro)`. -/
  microPos : Array (ℕ × ℕ)
  /-- Priority AVL tree indexing `(macroSize, macroId)` for Pebble-Game max extraction. -/
  maxTree : MaxAvl
  /-- Total number of stored elements. -/
  total : ℕ
  /-- Number of completed Pebble-Game rounds. -/
  rounds : ℕ
  /-- Count of element insertions buffered before the next macro split step. -/
  pendingAdds : ℕ

namespace FixedOM

/-- Concatenated list of all micro-bucket IDs in global order. -/
@[expose] def allMicros {H : ℕ} (s : FixedOM H) : List ℕ :=
  s.pp.tree.toList.flatMap fun m => s.macroMicros.getD m []

lemma allMicros_eq {H : ℕ} (s : FixedOM H) :
    s.allMicros = s.pp.tree.toList.flatMap fun m => s.macroMicros.getD m [] := rfl

/-- Concatenated list of all elements in global order. -/
@[expose] def toList {H : ℕ} (s : FixedOM H) : List ℕ :=
  s.allMicros.flatMap fun u => s.microElems.getD u []

lemma toList_eq {H : ℕ} (s : FixedOM H) :
    s.toList = s.allMicros.flatMap fun u => s.microElems.getD u [] := rfl

/-- Initial 1-element `FixedOM H` containing `[e]` with element-position array of capacity
`capElem > e`. -/
@[expose] def singleton (H e capElem : ℕ) : FixedOM H :=
  { pp := PingPongState.singleton H 0 1
    macroMicros := #[[0]]
    macroSize := #[1]
    microElems := #[[e]]
    elemPos := (Array.replicate capElem (0, 0)).set! e (0, 0)
    microPos := #[(0, 0)]
    maxTree := .node (1, 0) 1 .nil .nil
    total := 1
    rounds := 0
    pendingAdds := 0 }

lemma singleton_total (H e capElem : ℕ) : (singleton H e capElem).total = 1 := rfl

lemma singleton_elemPos_size (H e capElem : ℕ) :
    (singleton H e capElem).elemPos.size = capElem := by
  simp [singleton]

/-- Extend `elemPos` by one slot `(0, 0)` to allocate a fresh element ID. -/
@[expose] def growElemPos {H : ℕ} (s : FixedOM H) : FixedOM H :=
  { s with elemPos := s.elemPos.push (0, 0) }

/-- **`O(1)` Worst-Case Order Comparison**: 6 array reads + 1 `PingPongState.compare`. -/
@[expose] def compare {H : ℕ} (s : FixedOM H) (x y : ℕ) : Bool :=
  let px := s.elemPos.getD x (0, 0)
  let py := s.elemPos.getD y (0, 0)
  if px.1 == py.1 then
    px.2 < py.2
  else
    let mx := s.microPos.getD px.1 (0, 0)
    let my := s.microPos.getD py.1 (0, 0)
    if mx.1 == my.1 then
      mx.2 < my.2
    else
      s.pp.compare mx.1 my.1

/-- Phase 1 of `insertAfter`: insert `newId` right after `x` in its micro-bucket (splitting the
micro-bucket into two of size `H` if it hits `2 * H`), increment `macroSize[m]`, and update
`maxTree`. Returns `(updatedState, steps)`. -/
@[expose] def insertElem {H : ℕ} (s : FixedOM H) (x newId : ℕ) : FixedOM H × ℕ :=
  let u := (s.elemPos.getD x (0, 0)).1
  let m := (s.microPos.getD u (0, 0)).1
  let es := s.microElems.getD u []
  let es' := PPNode.insertAfterList x newId es
  let oldSz := s.macroSize.getD m 0
  let macroSize' := s.macroSize.set! m (oldSz + 1)
  let (mt1, st1) := s.maxTree.erase (oldSz, m)
  let (mt2, st2) := mt1.insert (oldSz + 1, m)
  if es'.length == 2 * H then
    let uL := es'.take H
    let uR := es'.drop H
    let newU := s.microElems.size
    let microElems' := (s.microElems.set! u uL).push uR
    let elemPos1 := PPNode.setBucketPos s.elemPos u uL
    let elemPos2 := PPNode.setBucketPos elemPos1 newU uR
    let ms := s.macroMicros.getD m []
    let ms' := PPNode.insertAfterList u newU ms
    let macroMicros' := s.macroMicros.set! m ms'
    let microPos1 := s.microPos.push (m, 0)
    let microPos2 := PPNode.setBucketPos microPos1 m ms'
    ({ s with
        macroMicros := macroMicros'
        macroSize := macroSize'
        microElems := microElems'
        elemPos := elemPos2
        microPos := microPos2
        maxTree := mt2
        total := s.total + 1
        pendingAdds := s.pendingAdds + 1 },
      2 * es'.length + 2 * ms'.length + st1 + st2 + 20)
  else
    let microElems' := s.microElems.set! u es'
    let elemPos' := PPNode.setBucketPos s.elemPos u es'
    ({ s with
        macroSize := macroSize'
        microElems := microElems'
        elemPos := elemPos'
        maxTree := mt2
        total := s.total + 1
        pendingAdds := s.pendingAdds + 1 },
      2 * es'.length + st1 + st2 + 12)

/-- Phase 2 of `insertAfter`: if `pp.phase > 0`, execute one `stepRebalance`; if `pp.phase = 0`,
run one round of the Splitting Pebble Game (splitting the largest macro-bucket when its size is
`≥ 32 * H` and inserting the new macro-bucket into `pp`). Returns `(updatedState, steps)`. -/
@[expose] def maintainMacro {H : ℕ} (s : FixedOM H) : FixedOM H × ℕ :=
  if s.pp.phase > 0 then
    let (pp', st) := s.pp.stepRebalance
    ({ s with pp := pp' }, st + 4)
  else
    let (maxOpt, stF) := s.maxTree.findMax
    match maxOpt with
    | none => ({ s with rounds := s.rounds + 1, pendingAdds := 0 }, stF + 4)
    | some (maxSz, mMax) =>
      if maxSz < 32 * H then
        ({ s with rounds := s.rounds + 1, pendingAdds := 0 }, stF + 4)
      else
        let ms := s.macroMicros.getD mMax []
        let target := (maxSz + 1) / 2
        let (msL, msR, szL) :=
          splitByWeightAux (fun u => (s.microElems.getD u []).length) target 0 ms
        let szR := maxSz - szL
        let newM := s.macroMicros.size
        let macroMicros' := (s.macroMicros.set! mMax msL).push msR
        let macroSize' := (s.macroSize.set! mMax szL).push szR
        let microPos1 := PPNode.setBucketPos s.microPos mMax msL
        let microPos2 := PPNode.setBucketPos microPos1 newM msR
        let (mt1, stE) := s.maxTree.erase (maxSz, mMax)
        let (mt2, stI1) := mt1.insert (szL, mMax)
        let (mt3, stI2) := mt2.insert (szR, newM)
        let pp0 := s.pp.growPos
        let (pp1, stPP) := pp0.insertLeaf mMax newM
        ({ s with
            pp := pp1
            macroMicros := macroMicros'
            macroSize := macroSize'
            microPos := microPos2
            maxTree := mt3
            rounds := s.rounds + 1
            pendingAdds := 0 },
          2 * ms.length + stF + stE + stI1 + stI2 + stPP + 20)

/-- Full worst-case `O(H)` `insertAfter`: inserts `newId` immediately after `x`. -/
@[expose] def insertAfter {H : ℕ} (s : FixedOM H) (x newId : ℕ) : FixedOM H × ℕ :=
  let (s1, st1) := s.insertElem x newId
  let (s2, st2) := s1.maintainMacro
  (s2, st1 + st2)

lemma insertElem_eq {H : ℕ} (s : FixedOM H) (x newId : ℕ) :
    s.insertElem x newId =
      let u := (s.elemPos.getD x (0, 0)).1
      let m := (s.microPos.getD u (0, 0)).1
      let es := s.microElems.getD u []
      let es' := PPNode.insertAfterList x newId es
      let oldSz := s.macroSize.getD m 0
      let macroSize' := s.macroSize.set! m (oldSz + 1)
      let (mt1, st1) := s.maxTree.erase (oldSz, m)
      let (mt2, st2) := mt1.insert (oldSz + 1, m)
      if es'.length == 2 * H then
        let uL := es'.take H
        let uR := es'.drop H
        let newU := s.microElems.size
        let microElems' := (s.microElems.set! u uL).push uR
        let elemPos1 := PPNode.setBucketPos s.elemPos u uL
        let elemPos2 := PPNode.setBucketPos elemPos1 newU uR
        let ms := s.macroMicros.getD m []
        let ms' := PPNode.insertAfterList u newU ms
        let macroMicros' := s.macroMicros.set! m ms'
        let microPos1 := s.microPos.push (m, 0)
        let microPos2 := PPNode.setBucketPos microPos1 m ms'
        ({ s with
            macroMicros := macroMicros'
            macroSize := macroSize'
            microElems := microElems'
            elemPos := elemPos2
            microPos := microPos2
            maxTree := mt2
            total := s.total + 1
            pendingAdds := s.pendingAdds + 1 },
          2 * es'.length + 2 * ms'.length + st1 + st2 + 20)
      else
        let microElems' := s.microElems.set! u es'
        let elemPos' := PPNode.setBucketPos s.elemPos u es'
        ({ s with
            macroSize := macroSize'
            microElems := microElems'
            elemPos := elemPos'
            maxTree := mt2
            total := s.total + 1
            pendingAdds := s.pendingAdds + 1 },
          2 * es'.length + st1 + st2 + 12) := rfl

lemma maintainMacro_eq {H : ℕ} (s : FixedOM H) :
    s.maintainMacro =
      if s.pp.phase > 0 then
        let (pp', st) := s.pp.stepRebalance
        ({ s with pp := pp' }, st + 4)
      else
        let (maxOpt, stF) := s.maxTree.findMax
        match maxOpt with
        | none => ({ s with rounds := s.rounds + 1, pendingAdds := 0 }, stF + 4)
        | some (maxSz, mMax) =>
          if maxSz < 32 * H then
            ({ s with rounds := s.rounds + 1, pendingAdds := 0 }, stF + 4)
          else
            let ms := s.macroMicros.getD mMax []
            let target := (maxSz + 1) / 2
            let (msL, msR, szL) :=
              splitByWeightAux (fun u => (s.microElems.getD u []).length) target 0 ms
            let szR := maxSz - szL
            let newM := s.macroMicros.size
            let macroMicros' := (s.macroMicros.set! mMax msL).push msR
            let macroSize' := (s.macroSize.set! mMax szL).push szR
            let microPos1 := PPNode.setBucketPos s.microPos mMax msL
            let microPos2 := PPNode.setBucketPos microPos1 newM msR
            let (mt1, stE) := s.maxTree.erase (maxSz, mMax)
            let (mt2, stI1) := mt1.insert (szL, mMax)
            let (mt3, stI2) := mt2.insert (szR, newM)
            let pp0 := s.pp.growPos
            let (pp1, stPP) := pp0.insertLeaf mMax newM
            ({ s with
                pp := pp1
                macroMicros := macroMicros'
                macroSize := macroSize'
                microPos := microPos2
                maxTree := mt3
                rounds := s.rounds + 1
                pendingAdds := 0 },
              2 * ms.length + stF + stE + stI1 + stI2 + stPP + 20) := rfl

lemma insertAfter_eq {H : ℕ} (s : FixedOM H) (x newId : ℕ) :
    s.insertAfter x newId =
      let (s1, st1) := s.insertElem x newId
      let (s2, st2) := s1.maintainMacro
      (s2, st1 + st2) := rfl

/-! ### Invariants (`PreInv` and `Inv`) -/

/-- Structural invariant shared between `Inv` (after `maintainMacro`) and the intermediate state
between `insertElem` and `maintainMacro`. -/
@[expose] def CoreInv {H : ℕ} (s : FixedOM H) : Prop :=
  4 ≤ H ∧
  s.pp.Inv ∧
  s.pp.pos.size = s.macroMicros.size ∧
  s.macroSize.size = s.macroMicros.size ∧
  s.microPos.size = s.microElems.size ∧
  (∀ m, m ∈ s.pp.tree.toList ↔ m < s.macroMicros.size) ∧
  s.allMicros.Nodup ∧
  (∀ u, u ∈ s.allMicros ↔ u < s.microElems.size) ∧
  (∀ m < s.macroMicros.size,
    let ms := s.macroMicros.getD m []
    ms ≠ [] ∧
    (∀ j (hj : j < ms.length), s.microPos[ms[j]]? = some (m, j)) ∧
    s.macroSize.getD m 0 = (ms.map fun u => (s.microElems.getD u []).length).sum ∧
    (2 ≤ ms.length → ∀ u ∈ ms, H ≤ (s.microElems.getD u []).length)) ∧
  s.toList.Nodup ∧
  s.total = s.toList.length ∧
  1 ≤ s.total ∧
  s.total ≤ 2 ^ H ∧
  (∀ x ∈ s.toList, x < s.elemPos.size) ∧
  (∀ u < s.microElems.size,
    let es := s.microElems.getD u []
    1 ≤ es.length ∧ es.length < 2 * H ∧
    ∀ j (hj : j < es.length), s.elemPos[es[j]]? = some (u, j)) ∧
  s.maxTree.Valid ∧
  (∀ e, e ∈ s.maxTree.toList ↔ ∃ m < s.macroMicros.size, e = (s.macroSize.getD m 0, m))

/-- Full steady-state invariant of `FixedOM H` (`Inv`), holding before and after every call to
`insertAfter`. -/
@[expose] def Inv {H : ℕ} (s : FixedOM H) : Prop :=
  s.CoreInv ∧
  s.rounds + s.pendingAdds < s.total ∧
  (if s.pp.phase = 0 then s.pendingAdds ≤ H else s.pendingAdds + 1 = s.pp.phase) ∧
  ∃ base : ℕ → ℕ,
    (∀ m < s.macroMicros.size, base m ≤ s.macroSize.getD m 0) ∧
    ((List.range s.macroMicros.size).map fun m => s.macroSize.getD m 0 - base m).sum =
      s.pendingAdds ∧
    pebblePot H ((List.range s.macroMicros.size).map base) ≤ 2 + 86 * (s.rounds : ℝ)

/-- Intermediate invariant holding immediately after `insertElem` and immediately before
`maintainMacro` (`pendingAdds` incremented by `+1` and `total` incremented by `+1`). -/
@[expose] def MidInv {H : ℕ} (s : FixedOM H) : Prop :=
  s.CoreInv ∧
  1 ≤ s.pendingAdds ∧
  s.rounds + s.pendingAdds < s.total ∧
  (if s.pp.phase = 0 then s.pendingAdds ≤ H + 1 else s.pendingAdds = s.pp.phase) ∧
  ∃ base : ℕ → ℕ,
    (∀ m < s.macroMicros.size, base m ≤ s.macroSize.getD m 0) ∧
    ((List.range s.macroMicros.size).map fun m => s.macroSize.getD m 0 - base m).sum =
      s.pendingAdds ∧
    pebblePot H ((List.range s.macroMicros.size).map base) ≤ 2 + 86 * (s.rounds : ℝ)

/-! ### Derived Bounds from `CoreInv` / `Inv` / `MidInv` -/

lemma CoreInv.macroCount_le_total {H : ℕ} {s : FixedOM H} (h : s.CoreInv) :
    s.macroMicros.size ≤ s.total := by
  rcases h with ⟨_, hpp, _, _, _, hpp_mem, hall_nd, hall_mem, hmacro, _, htot, _, _, _,
    hmicro, _, _⟩
  have h1 : s.pp.tree.toList.length = s.macroMicros.size := by
    have hnd := hpp.2.1
    have hfs : s.pp.tree.toList.toFinset = (List.range s.macroMicros.size).toFinset := by
      ext m; simp [hpp_mem]
    have hc1 := List.toFinset_card_of_nodup hnd
    have hc2 := List.toFinset_card_of_nodup (List.nodup_range (n := s.macroMicros.size))
    rw [hfs, hc2, List.length_range] at hc1
    exact hc1.symm
  have h2 : s.macroMicros.size ≤ s.allMicros.length := by
    have haux : ∀ (ks : List ℕ), (∀ m ∈ ks, (s.macroMicros.getD m []) ≠ []) →
        ks.length ≤ (ks.flatMap fun m => s.macroMicros.getD m []).length := by
      intro ks
      induction ks with
      | nil => intro _; simp
      | cons a rest ih =>
        intro hne
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hpos : 1 ≤ (s.macroMicros.getD a []).length :=
          List.length_pos_of_ne_nil (hne a List.mem_cons_self)
        have := ih fun m hm => hne m (List.mem_cons_of_mem _ hm)
        omega
    rw [← h1]
    exact haux s.pp.tree.toList fun m hm => (hmacro m ((hpp_mem m).mp hm)).1
  have h3 : s.allMicros.length ≤ s.toList.length := by
    have haux : ∀ (us : List ℕ), (∀ u ∈ us, 1 ≤ (s.microElems.getD u []).length) →
        us.length ≤ (us.flatMap fun u => s.microElems.getD u []).length := by
      intro us
      induction us with
      | nil => intro _; simp
      | cons a rest ih =>
        intro hpos
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := hpos a List.mem_cons_self
        have := ih fun u hu => hpos u (List.mem_cons_of_mem _ hu)
        omega
    exact haux s.allMicros fun u hu => (hmicro u ((hall_mem u).mp hu)).1
  omega

lemma CoreInv.maxTree_height_le {H : ℕ} {s : FixedOM H} (h : s.CoreInv) :
    s.maxTree.height ≤ 2 * H + 3 := by
  have hmc := h.macroCount_le_total
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, htot_le, _, _, hmt_val, hmt_mem⟩
  have hsz_le : s.maxTree.size ≤ s.macroMicros.size := by
    rw [← MaxAvl.length_toList]
    have hnd : s.maxTree.toList.Nodup :=
      hmt_val.2.imp fun {a b} hab heq => by subst heq; rw [entryLt_irrefl] at hab; cases hab
    have hsub : s.maxTree.toList.toFinset ⊆
        ((List.range s.macroMicros.size).map fun m => (s.macroSize.getD m 0, m)).toFinset := by
      intro e he
      simp only [List.mem_toFinset] at he ⊢
      rcases (hmt_mem e).mp he with ⟨m, hm, rfl⟩
      exact List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at hc
    have hc2 : (((List.range s.macroMicros.size).map fun m =>
        (s.macroSize.getD m 0, m)).toFinset).card ≤ s.macroMicros.size := by
      calc _ ≤ ((List.range s.macroMicros.size).map fun m => (s.macroSize.getD m 0, m)).length :=
            List.toFinset_card_le _
        _ = s.macroMicros.size := by simp
    omega
  have hh := hmt_val.1.height_le_two_mul_log
  have hlog_lt : Nat.log 2 (s.maxTree.size + 1) < H + 2 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    have : 2 ^ (H + 2) = 4 * 2 ^ H := by rw [pow_succ, pow_succ]; ring
    have : 1 ≤ 2 ^ H := Nat.one_le_pow H 2 (by omega)
    omega
  omega

lemma macro_micros_length_le_of_pebble {H : ℕ} {s : FixedOM H}
    (hc : s.CoreInv)
    (hr_le : s.rounds ≤ 2 ^ H)
    (hp_le : s.pendingAdds ≤ H + 1)
    (hpot : ∃ base : ℕ → ℕ,
      (∀ m < s.macroMicros.size, base m ≤ s.macroSize.getD m 0) ∧
      ((List.range s.macroMicros.size).map fun m => s.macroSize.getD m 0 - base m).sum =
        s.pendingAdds ∧
      pebblePot H ((List.range s.macroMicros.size).map base) ≤ 2 + 86 * (s.rounds : ℝ))
    {m : ℕ} (hm : m < s.macroMicros.size) :
    s.macroSize.getD m 0 ≤ 21 * H ^ 2 ∧ (s.macroMicros.getD m []).length ≤ 21 * H := by
  rcases hpot with ⟨base, hble, hsum, hpeb⟩
  have hH : 4 ≤ H := hc.1
  have hmem : base m ∈ (List.range s.macroMicros.size).map base :=
    List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩
  have hbd := (pebble_size_bound hH hr_le hpeb hmem).2
  have hdiff : s.macroSize.getD m 0 - base m ≤ s.pendingAdds := by
    rw [← hsum]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)
  have hsz_bd : s.macroSize.getD m 0 ≤ 21 * H ^ 2 := by
    have : base m ≤ 20 * H ^ 2 := hbd
    have : H + 1 ≤ H ^ 2 := by nlinarith
    omega
  refine ⟨hsz_bd, ?_⟩
  rcases hc with ⟨_, _, _, _, _, _, _, _, hmacro, _, _, _, _, _, _, _, _⟩
  obtain ⟨_, _, hms_sum, hms_ge⟩ := hmacro m hm
  set ms := s.macroMicros.getD m []
  by_cases hlen2 : 2 ≤ ms.length
  · have hsum_ge : ms.length * H ≤ (ms.map fun u => (s.microElems.getD u []).length).sum := by
      have haux : ∀ l : List ℕ, (∀ u ∈ l, H ≤ (s.microElems.getD u []).length) →
          l.length * H ≤ (l.map fun u => (s.microElems.getD u []).length).sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a rest ih =>
          intro h
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
          have := h a List.mem_cons_self
          have := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
          omega
      exact haux ms (hms_ge hlen2)
    have hmul : ms.length * H ≤ (21 * H) * H := by
      have : (21 * H) * H = 21 * H ^ 2 := by ring
      omega
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  · omega

/-! ### Live `O(1)` Comparison Correctness (`compare_iff_idxOf_lt`) -/

/-- **Live `O(1)` Comparison Correctness**: `s.compare x y = true` iff `x` strictly precedes `y`
in `s.toList`! -/
theorem compare_iff_idxOf_lt {H : ℕ} {s : FixedOM H} (h : s.Inv)
    {x y : ℕ} (hx : x ∈ s.toList) (hy : y ∈ s.toList) :
    s.compare x y = true ↔ s.toList.idxOf x < s.toList.idxOf y := by
  rcases h.1 with ⟨_, hpp, _, _, _, hpp_mem, hall_nd, hall_mem, hmacro, hto_nd, _, _, _, _,
    hmicro, _, _⟩
  -- Recover micro `ux`, macro `mx` for `x`, and `uy`, `my` for `y`!
  have recover : ∀ z ∈ s.toList, ∃ m u ix iu,
      m ∈ s.pp.tree.toList ∧
      m < s.macroMicros.size ∧
      u ∈ s.macroMicros.getD m [] ∧
      u ∈ s.allMicros ∧
      u < s.microElems.size ∧
      z ∈ s.microElems.getD u [] ∧
      s.elemPos.getD z (0, 0) = (u, ix) ∧
      ix = (s.microElems.getD u []).idxOf z ∧
      s.microPos.getD u (0, 0) = (m, iu) ∧
      iu = (s.macroMicros.getD m []).idxOf u := by
    intro z hz
    rcases List.mem_flatMap.mp hz with ⟨u, hu_all, hz_u⟩
    have hu_lt := (hall_mem u).mp hu_all
    rcases List.mem_flatMap.mp hu_all with ⟨m, hm_pp, hu_m⟩
    have hm_lt := (hpp_mem m).mp hm_pp
    obtain ⟨ix, hix, hget_z⟩ := List.getElem_of_mem hz_u
    obtain ⟨iu, hiu, hget_u⟩ := List.getElem_of_mem hu_m
    have hepos := (hmicro u hu_lt).2.2 ix hix
    rw [hget_z] at hepos
    have hmpos := (hmacro m hm_lt).2.1 iu hiu
    rw [hget_u] at hmpos
    have hnd_u : (s.microElems.getD u []).Nodup := by
      have := List.nodup_flatMap.mp hto_nd
      exact this.1 u hu_all
    have hnd_m : (s.macroMicros.getD m []).Nodup := by
      have := List.nodup_flatMap.mp hall_nd
      exact this.1 m hm_pp
    have hix_eq : ix = (s.microElems.getD u []).idxOf z := by
      rw [← hget_z, idxOf_of_getElem hnd_u hix]
    have hiu_eq : iu = (s.macroMicros.getD m []).idxOf u := by
      rw [← hget_u, idxOf_of_getElem hnd_m hiu]
    refine ⟨m, u, ix, iu, hm_pp, hm_lt, hu_m, hu_all, hu_lt, hz_u, ?_, hix_eq, ?_, hiu_eq⟩
    · simp [Array.getD_eq_getD_getElem?, hepos]
    · simp [Array.getD_eq_getD_getElem?, hmpos]
  obtain ⟨mx, ux, ix, iux, hmx_pp, _, hux_m, hux_all, _, hx_u, hpx, hix_eq, hpmx, hiux_eq⟩ :=
    recover x hx
  obtain ⟨my, uy, iy, iuy, hmy_pp, _, huy_m, huy_all, _, hy_u, hpy, hiy_eq, hpmy, hiuy_eq⟩ :=
    recover y hy
  dsimp only [toList]
  rw [idxOf_lt_of_flatMap hto_nd hux_all huy_all hx_u hy_u]
  dsimp only [allMicros]
  rw [idxOf_lt_of_flatMap hall_nd hmx_pp hmy_pp hux_m huy_m]
  dsimp only [compare]
  rw [hpx, hpy]
  dsimp only
  by_cases hu_eq : ux = uy
  · subst hu_eq
    simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq, hix_eq, hiy_eq]
    have hmx_eq : mx = my := by rw [hpmx] at hpmy; exact (Prod.mk.inj hpmy).1
    subst hmx_eq
    simp
  · have hbu : (ux == uy) = false := beq_false_of_ne hu_eq
    simp only [hbu, Bool.false_eq_true, ↓reduceIte, hu_eq, false_and, or_false]
    rw [hpmx, hpmy]; dsimp only
    by_cases hm_eq : mx = my
    · subst hm_eq
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq, lt_self_iff_false, false_or,
        true_and, hiux_eq, hiuy_eq]
    · have hbm : (mx == my) = false := beq_false_of_ne hm_eq
      simp only [hbm, Bool.false_eq_true, ↓reduceIte, hm_eq, false_and, or_false]
      exact PingPongState.compare_iff_idxOf_lt hpp hmx_pp hmy_pp

/-! ### `singleton` and `growElemPos` Specifications -/

theorem singleton_inv {H : ℕ} (hH : 4 ≤ H) (e capElem : ℕ) (he : e < capElem) :
    (singleton H e capElem).Inv ∧ (singleton H e capElem).toList = [e] := by
  obtain ⟨hpp_inv, hpp_list⟩ := PingPongState.singleton_inv H 0 1 (by omega)
  have hall : (singleton H e capElem).allMicros = [0] := by
    simp [allMicros, singleton, hpp_list]
  have hto : (singleton H e capElem).toList = [e] := by
    rw [toList, hall]; simp [singleton]
  refine ⟨⟨⟨hH, hpp_inv, by simp [singleton, PingPongState.singleton_pos_size], by simp [singleton],
      by simp [singleton], fun m => by simp [singleton, hpp_list],
      by simp [hall], fun u => by rw [hall]; simp [singleton], ?_,
      by simp [hto], by rw [hto]; simp [singleton], by simp [singleton],
      by simp only [singleton]; exact Nat.one_le_pow H 2 (by omega), ?_, ?_, ?_, ?_⟩,
      by simp [singleton], by simp [singleton, PingPongState.singleton_phase], ?_⟩, hto⟩
  · intro m hm
    have hm0 : m = 0 := by simp [singleton] at hm; omega
    subst hm0
    refine ⟨by simp [singleton], fun j hj => ?_, by simp [singleton],
      fun h2 => by simp [singleton] at h2⟩
    have hj0 : j = 0 := by simp [singleton] at hj; omega
    subst hj0; simp [singleton]
  · intro x hx; rw [hto, List.mem_singleton] at hx; subst hx
    simp [singleton, he]
  · intro u hu
    have hu0 : u = 0 := by simp [singleton] at hu; omega
    subst hu0
    refine ⟨by simp [singleton], by simp [singleton]; omega, fun j hj => ?_⟩
    have hj0 : j = 0 := by simp [singleton] at hj; omega
    subst hj0
    change ((Array.replicate capElem (0, 0)).set! e (0, 0))[e]? = some (0, 0)
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self]
    simp [he]
  · exact ⟨⟨trivial, trivial, rfl, by simp [MaxAvl.height_nil], by simp [MaxAvl.height_nil]⟩,
      by simp [singleton, MaxAvl.toList_node, MaxAvl.toList_nil]⟩
  · intro a
    simp only [singleton, MaxAvl.toList_node, MaxAvl.toList_nil, List.nil_append, List.append_nil,
      List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, by simp, by simp⟩
    · rintro ⟨m, hm, rfl⟩
      have hm0 : m = 0 := by simp at hm; omega
      subst hm0; simp
  · refine ⟨fun _ => 1, fun m hm => by
      have hm0 : m = 0 := by simp [singleton] at hm; omega
      subst hm0; simp [singleton], by simp [singleton], ?_⟩
    simpa [singleton] using pebblePot_singleton_one hH

lemma growElemPos_inv {H : ℕ} {s : FixedOM H} (h : s.Inv) :
    s.growElemPos.Inv ∧ s.growElemPos.toList = s.toList ∧
    s.growElemPos.elemPos.size = s.elemPos.size + 1 := by
  rcases h with ⟨⟨hH, hpp, hpp_sz, hms_sz, hmp_sz, hpp_mem, hall_nd, hall_mem, hmacro,
    hto_nd, htot, htot_pos, htot_le, hesz, hmicro, hmt_val, hmt_mem⟩, hrp, hph, hpeb⟩
  have hto_eq : s.growElemPos.toList = s.toList := rfl
  refine ⟨⟨⟨hH, hpp, hpp_sz, hms_sz, hmp_sz, hpp_mem, hall_nd, hall_mem, hmacro,
      hto_nd, htot, htot_pos, htot_le,
      fun x hx => by simp [growElemPos]; have := hesz x hx; omega, ?_, hmt_val, hmt_mem⟩,
      hrp, hph, hpeb⟩, hto_eq, by simp [growElemPos]⟩
  intro u hu
  obtain ⟨h1, h2, h3⟩ := hmicro u hu
  refine ⟨h1, h2, fun j hj => ?_⟩
  have hmem_to : (s.microElems.getD u [])[j] ∈ s.toList :=
    List.mem_flatMap.mpr ⟨u, (hall_mem u).mpr hu, List.getElem_mem hj⟩
  have hne : (s.microElems.getD u [])[j] ≠ s.elemPos.size := Nat.ne_of_lt (hesz _ hmem_to)
  change (s.elemPos.push (0, 0))[(s.microElems.getD u [])[j]]? = some (u, j)
  rw [Array.getElem?_push]
  simp only [hne, ↓reduceIte]
  exact h3 j hj


end FixedOM

end

end Papers.arxiv_2510_16454
