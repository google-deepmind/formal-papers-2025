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

public import Papers.arxiv_2510_16454.FixedOMStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unbounded Worst-Case Order Maintenance (`O(1)` Compare, `O(log n)` Insert)

De-amortizes `FixedOM K` across unbounded list sizes `n` via Overmars global rebuilding with
pre-allocated spare position buffers and `O(1)` generation-stamped membership tracking, yielding
an unconditional worst-case order-maintenance data structure on standard Lean axioms.

## Main definitions
* `OrderMaintenance`: unbounded order-maintenance state wrapping `cur : FixedOM K` and an optional
  background table `next : Option (FixedOM (K + 1))`.
* `OrderMaintenance.singleton`: initial 1-element list `[0]`.
* `OrderMaintenance.compare`: `O(1)` worst-case comparison delegating directly to `cur.compare`.
* `OrderMaintenance.insertAfter`: worst-case `O(log n)` insertion of fresh ID `total` after `x`.
* `OrderMaintenance.Inv`: full inductive invariant linking `cur`, `next`, `nextPtr`, `copyCursor`,
  `inNextGen`, and `sparePos`.

## Main results
* `OrderMaintenance.compare_iff_idxOf_lt`: `compare x y = true ↔ toList.idxOf x < toList.idxOf y`.
* `OrderMaintenance.singleton_inv`: `singleton` satisfies `Inv` with `toList = [0]`.
* `OrderMaintenance.insertAfter_spec`: `insertAfter` preserves `Inv`, updates `toList` by
  `PPNode.insertAfterList x s.total s.toList`, and takes at most `6000 * Nat.log 2 s.total + 48000`
  atomic steps in the worst case.
-/

namespace Papers.arxiv_2510_16454

public section

namespace OrderMaintenance

/-! ### Helper Lemmas: `O(1)` Buffer-Backed `FixedOM` Singleton and Linked-List Invariant -/

/-- Rebuild trigger threshold `5 * 2^(K - 3)` (`5/8` of capacity `2^K`, for `K ≥ 4`). -/
@[expose] def rebuildThresh (K : ℕ) : ℕ := 5 * 2 ^ (K - 3)

lemma rebuildThresh_succ {K : ℕ} (hK : 4 ≤ K) :
    rebuildThresh (K + 1) = 2 * rebuildThresh K := by
  simp only [rebuildThresh]
  have hsub : K + 1 - 3 = (K - 3) + 1 := by omega
  rw [hsub, pow_succ]; ring

lemma eight_mul_pow_sub_three {K : ℕ} (hK : 4 ≤ K) :
    8 * 2 ^ (K - 3) = 2 ^ K := by
  have h1 : 8 = 2 ^ 3 := by norm_num
  rw [h1, ← pow_add, show 3 + (K - 3) = K by omega]

lemma two_pow_sub_two_le_thresh {K : ℕ} (hK : 4 ≤ K) :
    2 ^ (K - 1) ≤ rebuildThresh K := by
  simp only [rebuildThresh]
  have h1 : K - 1 = (K - 3) + 2 := by omega
  rw [h1, pow_add]; norm_num; omega

/-- Construct a 1-element `FixedOM H` in `O(1)` time by reusing a pre-allocated buffer `buf`
(satisfying `e < buf.size`), avoiding any `O(n)` `Array.replicate` during global rebuilding! -/
@[expose] def mkSingletonFixedOM (H e : ℕ) (buf : Array (ℕ × ℕ)) : FixedOM H :=
  { pp := PingPongState.singleton H 0 1
    macroMicros := #[[0]]
    macroSize := #[1]
    microElems := #[[e]]
    elemPos := buf.set! e (0, 0)
    microPos := #[(0, 0)]
    maxTree := .node (1, 0) 1 .nil .nil
    total := 1
    rounds := 0
    pendingAdds := 0 }

lemma mkSingletonFixedOM_inv {H e : ℕ} {buf : Array (ℕ × ℕ)} (hH : 4 ≤ H) (he : e < buf.size) :
    (mkSingletonFixedOM H e buf).Inv ∧
    (mkSingletonFixedOM H e buf).toList = [e] ∧
    (mkSingletonFixedOM H e buf).elemPos.size = buf.size := by
  obtain ⟨hpp_inv, hpp_list⟩ := PingPongState.singleton_inv H 0 1 (by omega)
  have hall : (mkSingletonFixedOM H e buf).allMicros = [0] := by
    simp [FixedOM.allMicros_eq, mkSingletonFixedOM, hpp_list]
  have hto : (mkSingletonFixedOM H e buf).toList = [e] := by
    rw [FixedOM.toList_eq, hall]; simp [mkSingletonFixedOM]
  have hesz : (mkSingletonFixedOM H e buf).elemPos.size = buf.size := by
    simp [mkSingletonFixedOM]
  refine ⟨⟨⟨hH, hpp_inv, by simp [mkSingletonFixedOM, PingPongState.singleton_pos_size],
      by simp [mkSingletonFixedOM], by simp [mkSingletonFixedOM],
      fun m => by simp [mkSingletonFixedOM, hpp_list],
      by simp [hall], fun u => by rw [hall]; simp [mkSingletonFixedOM],
      ?_, by simp [hto], by rw [hto]; simp [mkSingletonFixedOM], by simp [mkSingletonFixedOM],
      by simp only [mkSingletonFixedOM]; exact Nat.one_le_pow H 2 (by omega),
      fun z hz => by rw [hto, List.mem_singleton] at hz; subst hz; rw [hesz]; exact he,
      ?_, ?_, ?_⟩,
      by simp [mkSingletonFixedOM], by simp [mkSingletonFixedOM, PingPongState.singleton_phase],
      ?_⟩, hto, hesz⟩
  · intro m hm
    have hm0 : m = 0 := by simp [mkSingletonFixedOM] at hm; omega
    subst hm0
    refine ⟨by simp [mkSingletonFixedOM], fun j hj => ?_, by simp [mkSingletonFixedOM],
      fun h2 => by simp [mkSingletonFixedOM] at h2⟩
    have hj0 : j = 0 := by simp [mkSingletonFixedOM] at hj; omega
    subst hj0; simp [mkSingletonFixedOM]
  · intro u hu
    have hu0 : u = 0 := by simp [mkSingletonFixedOM] at hu; omega
    subst hu0
    refine ⟨by simp [mkSingletonFixedOM], by simp [mkSingletonFixedOM]; omega, fun j hj => ?_⟩
    have hj0 : j = 0 := by simp [mkSingletonFixedOM] at hj; omega
    subst hj0
    change (buf.set! e (0, 0))[e]? = some (0, 0)
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self]
    simp [he]
  · exact ⟨⟨trivial, trivial, rfl, by simp [MaxAvl.height_nil], by simp [MaxAvl.height_nil]⟩,
      by simp [mkSingletonFixedOM, MaxAvl.toList_node, MaxAvl.toList_nil]⟩
  · intro a
    simp only [mkSingletonFixedOM, MaxAvl.toList_node, MaxAvl.toList_nil, List.nil_append,
      List.append_nil, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, by simp, by simp⟩
    · rintro ⟨m, hm, rfl⟩
      have hm0 : m = 0 := by simp at hm; omega
      subst hm0; simp
  · refine ⟨fun _ => 1, fun m hm => by
      have hm0 : m = 0 := by simp [mkSingletonFixedOM] at hm; omega
      subst hm0; simp [mkSingletonFixedOM], by simp [mkSingletonFixedOM], ?_⟩
    simpa [mkSingletonFixedOM] using pebblePot_singleton_one hH

/-- Singly-linked next-pointer invariant for `nextPtr` on a duplicate-free nonempty list `L`. -/
@[expose] def NextPtrInv (L : List ℕ) (nextPtr : Array (Option ℕ)) : Prop :=
  (∀ (i : ℕ) (hi : i + 1 < L.length), nextPtr.getD L[i] none = some L[i + 1]) ∧
  ∀ (hne : L ≠ []), nextPtr.getD (L.getLast hne) none = none

lemma nextPtrInv_get_append_cons {A : List ℕ} {y : ℕ} {rest : List ℕ}
    {nextPtr : Array (Option ℕ)}
    (hnp : NextPtrInv (A ++ y :: rest) nextPtr) (hAne : A ≠ []) :
    nextPtr.getD (A.getLast hAne) none = some y := by
  have hApos : 1 ≤ A.length := List.length_pos_of_ne_nil hAne
  have hi : (A.length - 1) + 1 < (A ++ y :: rest).length := by simp; omega
  have h1 := hnp.1 (A.length - 1) hi
  have hget1 : (A ++ y :: rest)[A.length - 1]'(by omega) = A.getLast hAne := by
    rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
  have hget2 : (A ++ y :: rest)[(A.length - 1) + 1]'hi = y := by
    rw [List.getElem_append_right (by omega)]
    simp [show (A.length - 1) + 1 - A.length = 0 by omega]
  simpa only [hget1, hget2] using h1

/-- Exact preservation of `NextPtrInv` under `O(1)` singly-linked splice after `x`! -/
lemma nextPtrInv_splice {L : List ℕ} {nextPtr : Array (Option ℕ)}
    (hnd : L.Nodup) (hnp : NextPtrInv L nextPtr)
    (hsz : ∀ z ∈ L, z < nextPtr.size)
    {x : ℕ} (hx : x ∈ L) :
    let newId := nextPtr.size
    let nextPtr' := (nextPtr.push (nextPtr.getD x none)).set! x (some newId)
    NextPtrInv (PPNode.insertAfterList x newId L) nextPtr' := by
  intro newId nextPtr'
  have hx_lt : x < nextPtr.size := hsz x hx
  have hnew_not : newId ∉ L := fun hm => Nat.lt_irrefl newId (hsz newId hm)
  have hget : ∀ z, z = newId ∨ z ∈ L →
      nextPtr'.getD z none =
        if z = x then some newId
        else if z = newId then nextPtr.getD x none
        else nextPtr.getD z none := by
    intro z hz
    simp only [nextPtr', Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds, Array.size_push]
    by_cases hzx : z = x
    · subst hzx; simp [show z < nextPtr.size + 1 by omega]
    · simp only [hzx, Ne.symm hzx, ↓reduceIte, Array.getElem?_push]
      by_cases hzN : z = newId
      · subst hzN; simp [newId]
      · simp [hzN, newId]
  obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem (newId := newId) hnd hx
  have hnd1 : (pre ++ [x] ++ suf).Nodup := h1 ▸ hnd
  rw [List.nodup_append, List.nodup_append] at hnd1
  have hx_not_pre : x ∉ pre := fun hm => hnd1.1.2.2 x hm x List.mem_cons_self rfl
  have hx_not_suf : x ∉ suf := fun hm =>
    hnd1.2.2 x (List.mem_append_right _ List.mem_cons_self) x hm rfl
  have hN_not_pre : newId ∉ pre := fun hm => hnew_not (by rw [h1]; simp [hm])
  have hN_not_suf : newId ∉ suf := fun hm => hnew_not (by rw [h1]; simp [hm])
  have hx_ne_N : x ≠ newId := Nat.ne_of_lt hx_lt
  have hnext_x : nextPtr.getD x none = match suf with | [] => none | y :: _ => some y := by
    have hA : pre ++ [x] ≠ [] := by simp
    have hnp' : NextPtrInv ((pre ++ [x]) ++ suf) nextPtr := by rw [← h1]; exact hnp
    have hlast : (pre ++ [x]).getLast hA = x := by simp
    cases suf with
    | nil =>
      have hres := hnp'.2 (by simp)
      simpa [hlast] using hres
    | cons y rest =>
      have hres := nextPtrInv_get_append_cons hnp' hA
      simpa [hlast] using hres
  rw [h2]
  constructor
  · intro i hi
    have hlen' : (pre ++ [x, newId] ++ suf).length = pre.length + 2 + suf.length := by simp; omega
    have hi_lt : i < (pre ++ [x, newId] ++ suf).length := by omega
    have hmem_i : (pre ++ [x, newId] ++ suf)[i]'hi_lt = newId ∨
        (pre ++ [x, newId] ++ suf)[i]'hi_lt ∈ L := by
      have hm := List.getElem_mem hi_lt
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (h | (h | h)) | h
      · exact Or.inr (by rw [h1]; exact List.mem_append_left _ (List.mem_append_left _ h))
      · exact Or.inr (h.symm ▸ hx)
      · exact Or.inl h
      · exact Or.inr (by rw [h1]; exact List.mem_append_right _ h)
    rw [hget _ hmem_i]
    by_cases hi1 : i < pre.length
    · have hgi : (pre ++ [x, newId] ++ suf)[i]'hi_lt = pre[i] := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi1]
      have hne_x : pre[i] ≠ x := fun heq => hx_not_pre (heq ▸ List.getElem_mem hi1)
      have hne_N : pre[i] ≠ newId := fun heq => hN_not_pre (heq ▸ List.getElem_mem hi1)
      simp only [hgi, hne_x, hne_N, ↓reduceIte]
      have h1i : i + 1 < L.length := by rw [h1]; simp; omega
      have hold := hnp.1 i h1i
      have hLi : L[i]'(by omega) = pre[i] := by
        simp only [h1]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi1]
      simp only [hLi] at hold; rw [hold]; congr 1
      by_cases hi1' : i + 1 < pre.length
      · have hL1 : L[i + 1]'h1i = pre[i + 1] := by
          simp only [h1]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi1']
        have hR1 : (pre ++ [x, newId] ++ suf)[i + 1]'hi = pre[i + 1] := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi1']
        rw [hL1, hR1]
      · have heqi : i + 1 = pre.length := by omega
        have hL1 : L[i + 1]'h1i = x := by
          simp only [h1]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
          simp [heqi]
        have hR1 : (pre ++ [x, newId] ++ suf)[i + 1]'hi = x := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
          simp [heqi]
        rw [hL1, hR1]
    · by_cases hi2 : i = pre.length
      · have hgi : (pre ++ [x, newId] ++ suf)[i]'hi_lt = x := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
          simp [hi2]
        have hgi1 : (pre ++ [x, newId] ++ suf)[i + 1]'hi = newId := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
          simp [hi2]
        simp only [hgi, hgi1, ↓reduceIte]
      · by_cases hi3 : i = pre.length + 1
        · have hgi : (pre ++ [x, newId] ++ suf)[i]'hi_lt = newId := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
            simp [hi3]
          simp only [hgi, Ne.symm hx_ne_N, ↓reduceIte, hnext_x]
          cases suf with
          | nil => simp at hi; omega
          | cons y rest =>
            have hgi1 : (pre ++ [x, newId] ++ y :: rest)[i + 1]'hi = y := by
              rw [List.getElem_append_right (by simp; omega)]
              have hz : i + 1 - (pre ++ [x, newId]).length = 0 := by simp; omega
              simp only [hz, List.getElem_cons_zero]
            exact congrArg some hgi1.symm
        · -- `i ≥ pre.length + 2`: inside `suf`!
          have hj : i - (pre.length + 2) < suf.length := by omega
          have hj1 : i - (pre.length + 2) + 1 < suf.length := by omega
          have hgi : (pre ++ [x, newId] ++ suf)[i]'hi_lt = suf[i - (pre.length + 2)] := by
            rw [List.getElem_append_right (by simp; omega)]; simp
          have hgi1 : (pre ++ [x, newId] ++ suf)[i + 1]'hi = suf[i - (pre.length + 2) + 1] := by
            rw [List.getElem_append_right (by simp; omega)]
            congr 1; simp; omega
          have hne_x : suf[i - (pre.length + 2)] ≠ x := fun heq =>
            hx_not_suf (heq ▸ List.getElem_mem hj)
          have hne_N : suf[i - (pre.length + 2)] ≠ newId := fun heq =>
            hN_not_suf (heq ▸ List.getElem_mem hj)
          simp only [hgi, hgi1, hne_x, hne_N, ↓reduceIte]
          have hLi : i - 1 + 1 < L.length := by rw [h1]; simp; omega
          have hold := hnp.1 (i - 1) hLi
          have hL0 : L[i - 1]'(by omega) = suf[i - (pre.length + 2)] := by
            simp only [h1]
            rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
          have hL1 : L[i - 1 + 1]'hLi = suf[i - (pre.length + 2) + 1] := by
            simp only [h1]
            rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
          simpa only [hL0, hL1] using hold
  · intro hne
    cases suf with
    | nil =>
      have hlast : (pre ++ [x, newId] ++ []).getLast hne = newId := by simp
      rw [hlast, hget newId (Or.inl rfl)]
      simp [Ne.symm hx_ne_N, hnext_x]
    | cons y rest =>
      have hsne : y :: rest ≠ [] := by simp
      have hlast : (pre ++ [x, newId] ++ y :: rest).getLast hne = (y :: rest).getLast hsne :=
        List.getLast_append_of_ne_nil _ hsne
      have hlastL : L.getLast (by rw [h1]; simp) = (y :: rest).getLast hsne := by
        simp only [h1]; exact List.getLast_append_of_ne_nil _ hsne
      have hmem_last : (y :: rest).getLast hsne ∈ y :: rest := List.getLast_mem hsne
      have hne_x : (y :: rest).getLast hsne ≠ x := fun heq => hx_not_suf (heq ▸ hmem_last)
      have hne_N : (y :: rest).getLast hsne ≠ newId := fun heq => hN_not_suf (heq ▸ hmem_last)
      rw [hlast, hget _ (Or.inr (by rw [h1]; simp [hmem_last]))]
      simp only [hne_x, hne_N, ↓reduceIte]
      have hold := hnp.2 (by rw [h1]; simp)
      simpa only [hlastL] using hold

end OrderMaintenance

/-! ### Unbounded `OrderMaintenance` Structure and Operations -/

/-- Unbounded worst-case Order Maintenance state supporting `O(1)` `compare` and `O(log n)`
worst-case `insertAfter` via Overmars global rebuilding over `FixedOM K`. -/
structure OrderMaintenance where
  /-- Current capacity exponent (`cur` holds up to `2 ^ K` elements). -/
  K : ℕ
  /-- Active fixed-capacity order-maintenance instance serving queries and inserts. -/
  cur : FixedOM K
  /-- Optional next-generation instance (`FixedOM (K + 1)`) being built incrementally. -/
  next : Option (FixedOM (K + 1))
  /-- Linked-list successor pointers tracking global element order for rebuilding. -/
  nextPtr : Array (Option ℕ)
  /-- First element ID in the global order linked list. -/
  head : ℕ
  /-- Next element ID to copy into `next` during incremental rebuilding. -/
  copyCursor : ℕ
  /-- Per-ID generation stamp recording membership in `next`. -/
  inNextGen : Array ℕ
  /-- Current global rebuild generation number. -/
  gen : ℕ
  /-- Pre-allocated position array buffer for future generation resizing. -/
  sparePos : Array (ℕ × ℕ)
  /-- Total number of stored elements. -/
  total : ℕ

namespace OrderMaintenance

/-- Global ordered element sequence of `s`. -/
@[expose] def toList (s : OrderMaintenance) : List ℕ := s.cur.toList

/-- Initial 1-element `OrderMaintenance` containing `[0]` (`K = 4`). -/
@[expose] def singleton : OrderMaintenance :=
  { K := 4
    cur := FixedOM.singleton 4 0 1
    next := none
    nextPtr := #[none]
    head := 0
    copyCursor := 0
    inNextGen := #[0]
    gen := 1
    sparePos := #[(0, 0)]
    total := 1 }

/-- **`O(1)` Worst-Case Order Comparison**: delegates directly to `s.cur.compare`. -/
@[expose] def compare (s : OrderMaintenance) (x y : ℕ) : Bool :=
  s.cur.compare x y

/-- Execute a single incremental copy step during global rebuilding, copying `nextPtr[copyCursor]`
into `nxt` immediately after `copyCursor`. Returns `(nxt', cursor', inNextGen', steps)`. -/
@[expose] def copyOne {K : ℕ} (nxt : FixedOM (K + 1)) (nextPtr : Array (Option ℕ))
    (cursor : ℕ) (inNextGen : Array ℕ) (gen : ℕ) :
    FixedOM (K + 1) × ℕ × Array ℕ × ℕ :=
  match nextPtr.getD cursor none with
  | none => (nxt, cursor, inNextGen, 1)
  | some y =>
    let (nxt', st) := nxt.insertAfter cursor y
    (nxt', y, inNextGen.set! y gen, st + 3)

/-- Run `k` incremental copy steps (`k = 4` in `insertAfter`). -/
@[expose] def copyMany {K : ℕ} : ℕ → FixedOM (K + 1) → Array (Option ℕ) → ℕ → Array ℕ → ℕ →
    FixedOM (K + 1) × ℕ × Array ℕ × ℕ
  | 0, nxt, _, cursor, inNextGen, _ => (nxt, cursor, inNextGen, 0)
  | k + 1, nxt, nextPtr, cursor, inNextGen, gen =>
    let (nxt1, cur1, inG1, st1) := copyOne nxt nextPtr cursor inNextGen gen
    let (nxt2, cur2, inG2, st2) := copyMany k nxt1 nextPtr cur1 inG1 gen
    (nxt2, cur2, inG2, st1 + st2)

/-- Mirror an insertion of `newId` after `x` into the background table `nxt` if `x` is already
present (`inNextGen[x] == gen`). Returns `(nxt', cursor', inNextGen', steps)`. -/
@[expose] def mirrorOne {K : ℕ} (nxt : FixedOM (K + 1)) (x newId cursor : ℕ)
    (inNextGen : Array ℕ) (gen : ℕ) : FixedOM (K + 1) × ℕ × Array ℕ × ℕ :=
  let nxt0 := nxt.growElemPos
  if inNextGen.getD x 0 == gen then
    let (nxtM, stM) := nxt0.insertAfter x newId
    let curM := if x == cursor then newId else cursor
    (nxtM, curM, inNextGen.set! newId gen, stM + 5)
  else
    (nxt0, cursor, inNextGen, 2)

/-- **`O(log n)` Worst-Case Insertion**: allocates fresh ID `newId = s.total` and inserts it
immediately after `x` in `s.toList`, returning `(newState, newId, atomicSteps)`. -/
@[expose] def insertAfter (s : OrderMaintenance) (x : ℕ) : OrderMaintenance × ℕ × ℕ :=
  let newId := s.total
  let cur0 := s.cur.growElemPos
  let (cur1, stCur) := cur0.insertAfter x newId
  let nextPtr1 := (s.nextPtr.push (s.nextPtr.getD x none)).set! x (some newId)
  let inNextGen1 := s.inNextGen.push 0
  let total1 := s.total + 1
  match s.next with
  | none =>
    let spare1 :=
      (((s.sparePos.push (0, 0)).push (0, 0)).push (0, 0)).push (0, 0)
    if total1 == rebuildThresh s.K then
      let nxt0 := mkSingletonFixedOM (s.K + 1) s.head spare1
      let inNextGen2 := inNextGen1.set! s.head s.gen
      ({ K := s.K
         cur := cur1
         next := some nxt0
         nextPtr := nextPtr1
         head := s.head
         copyCursor := s.head
         inNextGen := inNextGen2
         gen := s.gen
         sparePos := #[]
         total := total1 }, newId, stCur + 20)
    else
      ({ K := s.K
         cur := cur1
         next := none
         nextPtr := nextPtr1
         head := s.head
         copyCursor := s.copyCursor
         inNextGen := inNextGen1
         gen := s.gen
         sparePos := spare1
         total := total1 }, newId, stCur + 15)
  | some nxt =>
    let (nxt1, cursor1, inNextGen2, stMir) :=
      mirrorOne nxt x newId s.copyCursor inNextGen1 s.gen
    let (nxt2, cursor2, inNextGen3, stCopy) :=
      copyMany 4 nxt1 nextPtr1 cursor1 inNextGen2 s.gen
    match nextPtr1.getD cursor2 none with
    | none =>
      ({ K := s.K + 1
         cur := nxt2
         next := none
         nextPtr := nextPtr1
         head := s.head
         copyCursor := s.head
         inNextGen := inNextGen3
         gen := s.gen + 1
         sparePos := #[]
         total := total1 }, newId, stCur + stMir + stCopy + 20)
    | some _ =>
      ({ K := s.K
         cur := cur1
         next := some nxt2
         nextPtr := nextPtr1
         head := s.head
         copyCursor := cursor2
         inNextGen := inNextGen3
         gen := s.gen
         sparePos := #[]
         total := total1 }, newId, stCur + stMir + stCopy + 20)

/-! ### Full Global-Rebuilding Inductive Invariant -/

/-- Rebuilding-phase invariant when `s.next = some nxt`. -/
@[expose] def RebuildInv {K : ℕ} (s_curList : List ℕ) (nextPtr : Array (Option ℕ))
    (head copyCursor : ℕ) (inNextGen : Array ℕ) (gen total : ℕ) (nxt : FixedOM (K + 1)) : Prop :=
  nxt.Inv ∧
  total ≤ nxt.elemPos.size ∧
  ∃ uncopied : List ℕ,
    uncopied ≠ [] ∧
    s_curList = nxt.toList ++ uncopied ∧
    (∃ hne : nxt.toList ≠ [], nxt.toList.getLast hne = copyCursor) ∧
    (∀ z < total, inNextGen.getD z 0 ≤ gen) ∧
    (∀ z < total, inNextGen.getD z 0 = gen ↔ z ∈ nxt.toList) ∧
    3 * total + uncopied.length ≤ 20 * 2 ^ (K - 3) - 1 ∧
    rebuildThresh K ≤ total ∧
    (nextPtr.size = total ∧ head ∈ nxt.toList)

/-- Full inductive invariant of `OrderMaintenance`. -/
@[expose] def Inv (s : OrderMaintenance) : Prop :=
  4 ≤ s.K ∧
  (5 ≤ s.K → 2 ^ (s.K - 2) ≤ s.total) ∧
  s.cur.Inv ∧
  s.cur.total = s.total ∧
  s.total ≤ s.cur.elemPos.size ∧
  s.nextPtr.size = s.total ∧
  s.inNextGen.size = s.total ∧
  1 ≤ s.gen ∧
  (∀ z, z ∈ s.toList ↔ z < s.total) ∧
  (∃ tail, s.toList = s.head :: tail) ∧
  NextPtrInv s.toList s.nextPtr ∧
  match s.next with
  | none =>
    s.total < rebuildThresh s.K ∧
    rebuildThresh s.K ≤ s.sparePos.size + 4 * (rebuildThresh s.K - s.total) ∧
    ∀ z < s.total, s.inNextGen.getD z 0 < s.gen
  | some nxt =>
    RebuildInv s.toList s.nextPtr s.head s.copyCursor s.inNextGen s.gen s.total nxt

/-! ### Correctness of `compare`, `singleton`, `copyOne`, `copyMany`, and `insertAfter` -/

/-- **`O(1)` Worst-Case Comparison Correctness**: `s.compare x y = true` iff `x` strictly precedes
`y` in `s.toList`! -/
theorem compare_iff_idxOf_lt {s : OrderMaintenance} (h : s.Inv)
    {x y : ℕ} (hx : x ∈ s.toList) (hy : y ∈ s.toList) :
    s.compare x y = true ↔ s.toList.idxOf x < s.toList.idxOf y :=
  FixedOM.compare_iff_idxOf_lt h.2.2.1 hx hy

theorem singleton_inv :
    singleton.Inv ∧ singleton.toList = [0] ∧ singleton.total = 1 := by
  have hfix := FixedOM.singleton_inv (H := 4) (by omega) 0 1 (by omega)
  have hto : singleton.toList = [0] := by simpa [singleton, toList] using hfix.2
  refine ⟨⟨by simp [singleton], fun h5 => by simp [singleton] at h5, hfix.1,
      by simp [singleton, FixedOM.singleton_total],
      by simp [singleton, FixedOM.singleton_elemPos_size],
      by simp [singleton], by simp [singleton], by simp [singleton],
      fun z => by rw [hto]; simp [singleton],
      ⟨[], by rw [hto]; rfl⟩,
      ⟨fun i hi => by rw [hto] at hi; simp at hi,
        fun _ => by simp only [hto, List.getLast_singleton]; simp [singleton]⟩,
      ⟨by simp [singleton, rebuildThresh], by simp [singleton, rebuildThresh],
        fun z hz => by
          have hz0 : z = 0 := by simp [singleton] at hz; omega
          subst hz0; simp [singleton]⟩⟩, hto, rfl⟩

/-- Specification of one `copyOne` step on a split list `curList = nxt.toList ++ uncopied`. -/
private lemma copyOne_spec {K : ℕ} (hK : 4 ≤ K)
    {curList : List ℕ} {nextPtr : Array (Option ℕ)} {cursor : ℕ}
    {inNextGen : Array ℕ} {gen total : ℕ} {nxt : FixedOM (K + 1)}
    {uncopied : List ℕ}
    (hcur_nd : curList.Nodup)
    (hcur_mem : ∀ z, z ∈ curList ↔ z < total)
    (hcur_len : curList.length = total)
    (htot_lt : total < 2 ^ (K + 1))
    (hnp : NextPtrInv curList nextPtr)
    (hing_sz : inNextGen.size = total)
    (hnxt : nxt.Inv)
    (hepos : total ≤ nxt.elemPos.size)
    (happ : curList = nxt.toList ++ uncopied)
    (hlast : ∃ hne : nxt.toList ≠ [], nxt.toList.getLast hne = cursor)
    (hgen_le : ∀ z < total, inNextGen.getD z 0 ≤ gen)
    (hgen_iff : ∀ z < total, inNextGen.getD z 0 = gen ↔ z ∈ nxt.toList) :
    let (nxt', cursor', inNextGen', st) := copyOne nxt nextPtr cursor inNextGen gen
    nxt'.Inv ∧
    total ≤ nxt'.elemPos.size ∧
    inNextGen'.size = total ∧
    (∃ uncopied',
      curList = nxt'.toList ++ uncopied' ∧
      uncopied'.length = uncopied.length - 1 ∧
      (∃ hne : nxt'.toList ≠ [], nxt'.toList.getLast hne = cursor') ∧
      (∀ z < total, inNextGen'.getD z 0 ≤ gen) ∧
      (∀ z < total, inNextGen'.getD z 0 = gen ↔ z ∈ nxt'.toList)) ∧
    st ≤ 1000 * (K + 1) + 3003 := by
  rcases hlast with ⟨hne_nxt, hlast_eq⟩
  dsimp only [copyOne]
  cases hunc : uncopied with
  | nil =>
    have hnext_c : nextPtr.getD cursor none = none := by
      have hnp' : NextPtrInv nxt.toList nextPtr := by
        rw [happ, hunc, List.append_nil] at hnp; exact hnp
      simpa [hlast_eq] using hnp'.2 hne_nxt
    rw [hnext_c]
    dsimp only
    exact ⟨hnxt, hepos, hing_sz, ⟨[], by simpa [hunc] using happ, rfl, ⟨hne_nxt, hlast_eq⟩,
      hgen_le, hgen_iff⟩, by omega⟩
  | cons y rest =>
    have hnext_c : nextPtr.getD cursor none = some y := by
      have hnp' : NextPtrInv (nxt.toList ++ y :: rest) nextPtr := by
        rw [happ, hunc] at hnp; exact hnp
      simpa [hlast_eq] using nextPtrInv_get_append_cons hnp' hne_nxt
    rw [hnext_c]
    dsimp only
    have hy_in_cur : y ∈ curList := by rw [happ, hunc]; simp
    have hy_lt : y < total := (hcur_mem y).mp hy_in_cur
    have hnd_app : (nxt.toList ++ y :: rest).Nodup := by rw [← hunc, ← happ]; exact hcur_nd
    rw [List.nodup_append] at hnd_app
    have hy_not_nxt : y ∉ nxt.toList := fun hm => hnd_app.2.2 y hm y List.mem_cons_self rfl
    have hcur_in_nxt : cursor ∈ nxt.toList := hlast_eq ▸ List.getLast_mem hne_nxt
    have hnxt_cap : nxt.total < 2 ^ (K + 1) := by
      have hlen1 := congrArg List.length happ
      rw [hcur_len, List.length_append, hunc] at hlen1
      have htot_nxt : nxt.total = nxt.toList.length := hnxt.1.2.2.2.2.2.2.2.2.2.2.1
      simp only [List.length_cons] at hlen1
      omega
    have hins := FixedOM.insertAfter_spec hnxt hnxt_cap hcur_in_nxt (by omega) hy_not_nxt
    rcases hr : nxt.insertAfter cursor y with ⟨nxt', st⟩
    rw [hr] at hins; dsimp only at hins ⊢
    rcases hins with ⟨hnxt', hlist', _, hepos', hst_le⟩
    -- Since `cursor` is the last element of `nxt.toList`, `insertAfterList cursor y nxt.toList =
    -- nxt.toList ++ [y]`!
    have hlist_app : nxt'.toList = nxt.toList ++ [y] := by
      rw [hlist']
      obtain ⟨pre, suf, h1, h2⟩ :=
        PPNode.insertAfterList_eq_of_mem (newId := y) hnd_app.1 hcur_in_nxt
      have hsuf_nil : suf = [] := by
        cases hs : suf with
        | nil => rfl
        | cons a bs =>
          have hlast1 : nxt.toList.getLast hne_nxt = (a :: bs).getLast (by simp) := by
            simp only [h1, hs]
            exact List.getLast_append_of_ne_nil _ (by simp)
          rw [hlast_eq] at hlast1
          have hmem_c : cursor ∈ suf := by rw [hs, hlast1]; exact List.getLast_mem (by simp)
          have hnd2 : (pre ++ [cursor] ++ suf).Nodup := h1 ▸ hnd_app.1
          rw [List.nodup_append] at hnd2
          exact absurd rfl
            (hnd2.2.2 cursor (List.mem_append_right _ List.mem_cons_self) cursor hmem_c)
      rw [hsuf_nil] at h1 h2
      simp only [List.append_nil] at h1 h2
      rw [h2, h1]; simp [List.append_assoc]
    have hing'_sz : (inNextGen.set! y gen).size = total := by simp [hing_sz]
    have hing'_get : ∀ z < total,
        (inNextGen.set! y gen).getD z 0 = if z = y then gen else inNextGen.getD z 0 := by
      intro z hz
      simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds]
      by_cases hzy : z = y
      · subst hzy; simp [hing_sz, hy_lt]
      · simp [hzy, Ne.symm hzy]
    refine ⟨hnxt', by omega, hing'_sz, ⟨rest, ?_, by simp, ⟨by rw [hlist_app]; simp, ?_⟩,
      fun z hz => ?_, fun z hz => ?_⟩, by omega⟩
    · rw [hlist_app, List.append_assoc, List.singleton_append, ← hunc, happ]
    · simp only [hlist_app, List.getLast_append_singleton]
    · rw [hing'_get z hz]; split_ifs
      · exact le_rfl
      · exact hgen_le z hz
    · rw [hing'_get z hz, hlist_app, List.mem_append, List.mem_singleton]
      by_cases hzy : z = y
      · subst hzy; simp
      · simp only [hzy, ↓reduceIte, or_false]
        exact hgen_iff z hz

private lemma copyMany_spec {K : ℕ} (hK : 4 ≤ K) :
    ∀ (k : ℕ) {curList : List ℕ} {nextPtr : Array (Option ℕ)} {cursor : ℕ}
      {inNextGen : Array ℕ} {gen total : ℕ} {nxt : FixedOM (K + 1)} {uncopied : List ℕ},
      curList.Nodup →
      (∀ z, z ∈ curList ↔ z < total) →
      curList.length = total →
      total < 2 ^ (K + 1) →
      NextPtrInv curList nextPtr →
      inNextGen.size = total →
      nxt.Inv →
      total ≤ nxt.elemPos.size →
      curList = nxt.toList ++ uncopied →
      (∃ hne : nxt.toList ≠ [], nxt.toList.getLast hne = cursor) →
      (∀ z < total, inNextGen.getD z 0 ≤ gen) →
      (∀ z < total, inNextGen.getD z 0 = gen ↔ z ∈ nxt.toList) →
      let (nxt', cursor', inNextGen', st) := copyMany k nxt nextPtr cursor inNextGen gen
      nxt'.Inv ∧
      total ≤ nxt'.elemPos.size ∧
      inNextGen'.size = total ∧
      (∃ uncopied',
        curList = nxt'.toList ++ uncopied' ∧
        uncopied'.length = uncopied.length - k ∧
        (∃ hne : nxt'.toList ≠ [], nxt'.toList.getLast hne = cursor') ∧
        (∀ z < total, inNextGen'.getD z 0 ≤ gen) ∧
        (∀ z < total, inNextGen'.getD z 0 = gen ↔ z ∈ nxt'.toList)) ∧
      st ≤ k * (1000 * (K + 1) + 3003)
  | 0, _, _, cursor, inNextGen, _, _, nxt, uncopied, _, _, _, _, _, hing_sz, hnxt, hepos, happ,
      hlast, hgen_le, hgen_iff => by
    exact ⟨hnxt, hepos, hing_sz, ⟨uncopied, happ, by omega, hlast, hgen_le, hgen_iff⟩, by simp⟩
  | k + 1, curList, nextPtr, cursor, inNextGen, gen, total, nxt, uncopied, hcur_nd, hcur_mem,
      hcur_len, htot_lt, hnp, hing_sz, hnxt, hepos, happ, hlast, hgen_le, hgen_iff => by
    have h1 := copyOne_spec hK hcur_nd hcur_mem hcur_len htot_lt hnp hing_sz hnxt hepos happ hlast
      hgen_le hgen_iff
    rcases hr1 : copyOne nxt nextPtr cursor inNextGen gen with ⟨nxt1, cur1, inG1, st1⟩
    rw [hr1] at h1; dsimp only at h1
    rcases h1 with ⟨hnxt1, hepos1, hing1_sz, ⟨unc1, happ1, hlen1, hlast1, hgle1, hgiff1⟩, hst1⟩
    have h2 := copyMany_spec hK k hcur_nd hcur_mem hcur_len htot_lt hnp hing1_sz hnxt1 hepos1 happ1
      hlast1 hgle1 hgiff1
    rcases hr2 : copyMany k nxt1 nextPtr cur1 inG1 gen with ⟨nxt2, cur2, inG2, st2⟩
    rw [hr2] at h2; dsimp only at h2
    rcases h2 with ⟨hnxt2, hepos2, hing2_sz, ⟨unc2, happ2, hlen2, hlast2, hgle2, hgiff2⟩, hst2⟩
    dsimp only [copyMany]
    rw [hr1]; dsimp only; rw [hr2]; dsimp only
    refine ⟨hnxt2, hepos2, hing2_sz, ⟨unc2, happ2, by omega, hlast2, hgle2, hgiff2⟩, ?_⟩
    have : (k + 1) * (1000 * (K + 1) + 3003) =
        (1000 * (K + 1) + 3003) + k * (1000 * (K + 1) + 3003) := by ring
    omega

/-- Standalone specification of `mirrorOne` during global rebuilding. -/
private lemma mirrorOne_spec {K : ℕ}
    {oldList : List ℕ} {x newId cursor gen : ℕ}
    {inNextGen1 : Array ℕ} {nxt : FixedOM (K + 1)} {unc : List ℕ}
    (hold_nd : oldList.Nodup)
    (hold_mem : ∀ z, z ∈ oldList ↔ z < newId)
    (hold_len : oldList.length = newId)
    (hx : x ∈ oldList)
    (hcap_new : newId < 2 ^ (K + 1))
    (hgen_pos : 1 ≤ gen)
    (hing1_sz : inNextGen1.size = newId + 1)
    (hing1_le : ∀ z < newId, inNextGen1.getD z 0 ≤ gen)
    (hing1_iff : ∀ z < newId, inNextGen1.getD z 0 = gen ↔ z ∈ nxt.toList)
    (hing1_new : inNextGen1.getD newId 0 = 0)
    (hnxt_inv : nxt.Inv)
    (hnxt_esz : newId ≤ nxt.elemPos.size)
    (happ : oldList = nxt.toList ++ unc)
    (hne_nxt : nxt.toList ≠ [])
    (hlast_eq : nxt.toList.getLast hne_nxt = cursor) :
    let (nxt1, cursor1, inNextGen2, stMir) := mirrorOne nxt x newId cursor inNextGen1 gen
    nxt1.Inv ∧
    newId + 1 ≤ nxt1.elemPos.size ∧
    inNextGen2.size = newId + 1 ∧
    (∃ unc1,
      PPNode.insertAfterList x newId oldList = nxt1.toList ++ unc1 ∧
      unc1.length ≤ unc.length + 1 ∧
      (∃ hne : nxt1.toList ≠ [], nxt1.toList.getLast hne = cursor1) ∧
      (∀ z < newId + 1, inNextGen2.getD z 0 ≤ gen) ∧
      (∀ z < newId + 1, inNextGen2.getD z 0 = gen ↔ z ∈ nxt1.toList)) ∧
    stMir ≤ 1000 * (K + 1) + 3005 := by
  obtain ⟨hnxt0_inv, hnxt0_list, hnxt0_esz⟩ := FixedOM.growElemPos_inv hnxt_inv
  have hnxt0_tot : nxt.growElemPos.total = nxt.total := rfl
  have hx_lt : x < newId := (hold_mem x).mp hx
  have hx_gen : inNextGen1.getD x 0 = gen ↔ x ∈ nxt.toList := hing1_iff x hx_lt
  have hnd_app : (nxt.toList ++ unc).Nodup := happ ▸ hold_nd
  rw [List.nodup_append] at hnd_app
  have hnew_not_old : newId ∉ oldList := fun hm => Nat.lt_irrefl newId ((hold_mem newId).mp hm)
  dsimp only [mirrorOne]
  by_cases hxin : (inNextGen1.getD x 0 == gen) = true
  · rw [ite_eq_left_iff.mpr fun h => absurd hxin h]
    dsimp only
    have hx_nxt : x ∈ nxt.toList := hx_gen.mp (beq_iff_eq.mp hxin)
    have hnxt0_cap : nxt.growElemPos.total < 2 ^ (K + 1) := by
      have h1 := congrArg List.length happ
      rw [hold_len, List.length_append] at h1
      have h2 : nxt.total = nxt.toList.length := hnxt_inv.1.2.2.2.2.2.2.2.2.2.2.1
      omega
    have hnew_not_nxt : newId ∉ nxt.growElemPos.toList := by
      rw [hnxt0_list]; intro hm; exact hnew_not_old (by rw [happ]; simp [hm])
    have hins_m := FixedOM.insertAfter_spec hnxt0_inv hnxt0_cap (hnxt0_list.symm ▸ hx_nxt)
      (by rw [hnxt0_esz]; omega) hnew_not_nxt
    rcases hm_eq : nxt.growElemPos.insertAfter x newId with ⟨nxtM, stM⟩
    rw [hm_eq] at hins_m; dsimp only at hins_m ⊢
    rcases hins_m with ⟨hnxtM_inv, hnxtM_list, _, hnxtM_esz, hstM⟩
    rw [hnxt0_list] at hnxtM_list
    set curM := if (x == cursor) = true then newId else cursor
    set inG2 := inNextGen1.set! newId gen
    have happ_m : PPNode.insertAfterList x newId oldList = nxtM.toList ++ unc := by
      rw [hnxtM_list, happ]
      obtain ⟨pre, suf, h1, h2⟩ :=
        PPNode.insertAfterList_eq_of_mem (newId := newId) hnd_app.1 hx_nxt
      have hnd_full : (pre ++ [x] ++ (suf ++ unc)).Nodup := by
        have hnd0 : (nxt.toList ++ unc).Nodup := happ ▸ hold_nd
        simpa [h1, List.append_assoc] using hnd0
      have hnot_pre : x ∉ pre := by
        rw [List.nodup_append, List.nodup_append] at hnd_full
        intro hm; exact hnd_full.1.2.2 x hm x List.mem_cons_self rfl
      have hpush : ∀ (l1 l2 : List ℕ), x ∉ l1 →
          PPNode.insertAfterList x newId (l1 ++ l2) = l1 ++ PPNode.insertAfterList x newId l2 := by
        intro l1 l2 hnot
        induction l1 with
        | nil => rfl
        | cons b bs ih1 =>
          have hbx : b ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
          simp only [List.cons_append, PPNode.insertAfterList_cons, hbx, ↓reduceIte,
            ih1 (fun hm => hnot (List.mem_cons_of_mem _ hm))]
      rw [h2, h1, List.append_assoc, List.append_assoc, hpush _ _ hnot_pre]
      simp only [PPNode.insertAfterList_cons, ↓reduceIte, List.append_assoc, List.cons_append]
    have hlast_m : ∃ hne : nxtM.toList ≠ [], nxtM.toList.getLast hne = curM := by
      obtain ⟨pre, suf, h1, h2⟩ :=
        PPNode.insertAfterList_eq_of_mem (newId := newId) hnd_app.1 hx_nxt
      have hneM : nxtM.toList ≠ [] := by rw [hnxtM_list, h2]; simp
      refine ⟨hneM, ?_⟩
      cases hsuf : suf with
      | nil =>
        have hxc : x = cursor := by
          rw [← hlast_eq]; simp only [h1, hsuf, List.append_nil, List.getLast_append_singleton]
        simp only [curM, hxc, beq_self_eq_true, ↓reduceIte]
        have hne1 : pre ++ [x, newId] ≠ [] := by simp
        have hlast1 : (pre ++ [x, newId]).getLast hne1 = newId := by simp
        simpa only [hnxtM_list, h2, hsuf, List.append_nil] using hlast1
      | cons a bs =>
        have hne_s : a :: bs ≠ [] := by simp
        have hlast0 : cursor = (a :: bs).getLast hne_s := by
          rw [← hlast_eq]; simp only [h1, hsuf]
          exact List.getLast_append_of_ne_nil _ hne_s
        have hxc : x ≠ cursor := by
          intro heq; rw [hlast0] at heq
          have hmem_s : x ∈ suf := by rw [hsuf, heq]; exact List.getLast_mem hne_s
          have hnd1 : (pre ++ [x] ++ suf).Nodup := h1 ▸ hnd_app.1
          rw [List.nodup_append] at hnd1
          exact hnd1.2.2 x (List.mem_append_right _ List.mem_cons_self) x hmem_s rfl
        have hxc_b : ¬ ((x == cursor) = true) := fun h => hxc (beq_iff_eq.mp h)
        have hcur_eq : curM = cursor := by
          dsimp only [curM]
          exact ite_eq_right_iff.mpr fun h => absurd h hxc_b
        rw [hcur_eq, hlast0]
        simp only [hnxtM_list, h2, hsuf]
        exact List.getLast_append_of_ne_nil _ hne_s
    have hinG2_get : ∀ z < newId + 1,
        inG2.getD z 0 = if z = newId then gen else inNextGen1.getD z 0 := by
      intro z hz
      simp only [inG2, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds]
      by_cases hzN : z = newId
      · subst hzN; simp [hing1_sz]
      · simp [hzN, Ne.symm hzN]
    have hnxtM_mem : ∀ z, z ∈ nxtM.toList ↔ z = newId ∨ z ∈ nxt.toList := by
      intro z; rw [hnxtM_list]
      obtain ⟨pre, suf, h1, h2⟩ :=
        PPNode.insertAfterList_eq_of_mem (newId := newId) hnd_app.1 hx_nxt
      rw [h2, h1]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
    refine ⟨hnxtM_inv, by rw [hnxtM_esz, hnxt0_esz]; exact Nat.add_le_add_right hnxt_esz 1,
      by simp [inG2, hing1_sz],
      ⟨unc, happ_m, Nat.le_succ _, hlast_m, fun z hz => ?_, fun z hz => ?_⟩,
      Nat.add_le_add_right hstM 5⟩
    · rw [hinG2_get z hz]; split_ifs with hzn
      · exact le_rfl
      · exact hing1_le z (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hz) hzn)
    · rw [hinG2_get z hz, hnxtM_mem z]
      by_cases hzN : z = newId
      · subst hzN; simp
      · simp only [hzN, ↓reduceIte, false_or]
        exact hing1_iff z (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hz) hzN)
  · rw [ite_eq_right_iff.mpr fun h => absurd h hxin]
    dsimp only
    have hx_not_nxt : x ∉ nxt.toList := fun hm => hxin (beq_iff_eq.mpr (hx_gen.mpr hm))
    have happ_b : PPNode.insertAfterList x newId oldList =
        nxt.growElemPos.toList ++ PPNode.insertAfterList x newId unc := by
      rw [hnxt0_list, happ]
      have hpush : ∀ (l1 l2 : List ℕ), x ∉ l1 →
          PPNode.insertAfterList x newId (l1 ++ l2) = l1 ++ PPNode.insertAfterList x newId l2 := by
        intro l1 l2 hnot
        induction l1 with
        | nil => rfl
        | cons b bs ih1 =>
          have hbx : b ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
          simp only [List.cons_append, PPNode.insertAfterList_cons, hbx, ↓reduceIte,
            ih1 (fun hm => hnot (List.mem_cons_of_mem _ hm))]
      exact hpush nxt.toList unc hx_not_nxt
    refine ⟨hnxt0_inv, by rw [hnxt0_esz]; exact Nat.add_le_add_right hnxt_esz 1, hing1_sz,
      ⟨PPNode.insertAfterList x newId unc, happ_b,
        by rw [PPNode.insertAfterList_length],
        ⟨by rw [hnxt0_list]; exact hne_nxt, by simpa [hnxt0_list] using hlast_eq⟩,
        fun z hz => ?_, fun z hz => ?_⟩, by clear hnxt_inv hnxt0_inv; omega⟩
    · by_cases hzN : z = newId
      · subst hzN; rw [hing1_new]; exact Nat.zero_le _
      · exact hing1_le z (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hz) hzN)
    · rw [hnxt0_list]
      by_cases hzN : z = newId
      · subst hzN
        rw [hing1_new]
        exact ⟨fun h0 => absurd h0 (Nat.ne_of_lt hgen_pos),
          fun hm => absurd (by rw [happ]; exact List.mem_append_left unc hm) hnew_not_old⟩
      · exact hing1_iff z (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hz) hzN)

private lemma swap_arith {p t u : ℕ} (hp : 2 ≤ p) (hu : 1 ≤ u) (h3 : 3 * t + u ≤ 20 * p - 1) :
    t + 1 < 7 * p ∧ 10 * p ≤ 4 * (10 * p - (t + 1)) := by
  omega

/-- **Master Worst-Case `O(log n)` `OrderMaintenance.insertAfter` Specification**: allocates fresh
ID `newId = s.total`, inserts it right after `x` in `s.toList`, preserves `Inv`, and takes at most
`6000 * Nat.log 2 s.total + 48000` atomic steps in the worst case! -/
theorem insertAfter_spec {s : OrderMaintenance} (h : s.Inv) {x : ℕ} (hx : x ∈ s.toList) :
    let (s', newId, st) := s.insertAfter x
    s'.Inv ∧
    newId = s.total ∧
    s'.toList = PPNode.insertAfterList x newId s.toList ∧
    s'.total = s.total + 1 ∧
    st ≤ 6000 * Nat.log 2 s.total + 48000 := by
  rcases h with ⟨hK, hK_lb, hcur, hcur_tot, hcur_esz, hnp_sz, hing_sz, hgen_pos, hmem,
    ⟨headTail, hhead_eq⟩, hnp, hphase⟩
  have hcur_nd : s.toList.Nodup := hcur.1.2.2.2.2.2.2.2.2.2.1
  have hcur_len : s.toList.length = s.total := by
    have := hcur.1.2.2.2.2.2.2.2.2.2.2.1; change s.cur.total = s.toList.length at this; omega
  have hK_log : s.K ≤ Nat.log 2 s.total + 4 := by
    by_cases h5 : 5 ≤ s.K
    · have hpow : 2 ^ (s.K - 2) ≤ s.total := hK_lb h5
      have hlog : s.K - 2 ≤ Nat.log 2 s.total := Nat.le_log_of_pow_le (by omega) hpow
      omega
    · omega
  -- Prove `s.cur.total < 2 ^ s.K` in BOTH phases!
  have hpow2 : 2 ≤ 2 ^ (s.K - 3) := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 1 ≤ s.K - 3 by omega)
    simpa using this
  have hcur_cap : s.cur.total < 2 ^ s.K := by
    have h8 := eight_mul_pow_sub_three hK
    cases hnext : s.next with
    | none =>
      rw [hnext] at hphase
      simp only [rebuildThresh] at hphase
      omega
    | some nxt =>
      rw [hnext] at hphase
      rcases hphase with ⟨_, _, unc, _, _, _, _, _, h3, _, _⟩
      omega
  -- Common Step 1: grow `cur.elemPos` and insert `newId = s.total` after `x` into `cur`!
  set newId := s.total
  have hnew_def : newId = s.total := rfl
  obtain ⟨hcur0, hcur0_list, hcur0_esz⟩ := FixedOM.growElemPos_inv hcur
  have hcur0_tot : s.cur.growElemPos.total = s.cur.total := rfl
  have hnew_not : newId ∉ s.cur.growElemPos.toList := by
    rw [hcur0_list]; intro hm; exact Nat.lt_irrefl newId ((hmem newId).mp hm)
  have hins_cur := FixedOM.insertAfter_spec hcur0 (by omega)
    (by simpa [toList, hcur0_list] using hx) (by rw [hcur0_esz]; omega) hnew_not
  rcases hcur1_eq : s.cur.growElemPos.insertAfter x newId with ⟨cur1, stCur⟩
  rw [hcur1_eq] at hins_cur; dsimp only at hins_cur
  rcases hins_cur with ⟨hcur1_inv, hcur1_list, hcur1_tot, hcur1_esz, hstCur⟩
  rw [hcur0_list] at hcur1_list
  change cur1.toList = PPNode.insertAfterList x newId s.toList at hcur1_list
  rw [hcur0_tot, hcur_tot] at hcur1_tot
  have hcur1_esz_le : s.total + 1 ≤ cur1.elemPos.size := by rw [hcur1_esz, hcur0_esz]; omega
  -- Common Step 2: update `nextPtr` and `inNextGen`!
  set nextPtr1 := (s.nextPtr.push (s.nextPtr.getD x none)).set! x (some newId)
  set inNextGen1 := s.inNextGen.push 0
  set total1 := s.total + 1
  have htot1_def : total1 = newId + 1 := rfl
  have hnp1_sz : nextPtr1.size = total1 := by simp [nextPtr1, hnp_sz, total1, newId]
  have hing1_sz : inNextGen1.size = total1 := by simp [inNextGen1, hing_sz, total1, newId]
  have hnp1_inv : NextPtrInv cur1.toList nextPtr1 := by
    rw [hcur1_list]
    have h1 := nextPtrInv_splice hcur_nd hnp (fun z hz => hnp_sz.symm ▸ (hmem z).mp hz) hx
    simpa [nextPtr1, hnp_sz, newId] using h1
  have hcur1_mem : ∀ z, z ∈ cur1.toList ↔ z < total1 := by
    intro z; rw [hcur1_list]
    obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem (newId := newId) hcur_nd hx
    rw [h2]
    have hz := hmem z; rw [h1] at hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    constructor
    · rintro ((h | (rfl | rfl)) | h)
      · exact Nat.lt_succ_of_lt (hz.mp (Or.inl (Or.inl h)))
      · exact Nat.lt_succ_of_lt (hz.mp (Or.inl (Or.inr rfl)))
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hz.mp (Or.inr h))
    · intro hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · rcases hz.mpr hlt' with (h | rfl) | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr h
      · exact Or.inl (Or.inr (Or.inr rfl))
  have hcur1_head : ∃ tail, cur1.toList = s.head :: tail := by
    rw [hcur1_list, hhead_eq]
    simp only [PPNode.insertAfterList_cons]
    split_ifs
    · exact ⟨newId :: headTail, rfl⟩
    · exact ⟨PPNode.insertAfterList x newId headTail, rfl⟩
  have hhead_lt : s.head < total1 :=
    (hcur1_mem s.head).mp (by rcases hcur1_head with ⟨t, ht⟩; rw [ht]; simp)
  have hcur1_nd : cur1.toList.Nodup := hcur1_inv.1.2.2.2.2.2.2.2.2.2.1
  have hcur1_len : cur1.toList.length = total1 := by
    have := hcur1_inv.1.2.2.2.2.2.2.2.2.2.2.1; omega
  have hing1_get : ∀ z < total1,
      inNextGen1.getD z 0 = if z = newId then 0 else s.inNextGen.getD z 0 := by
    intro z hz
    simp only [inNextGen1, Array.getD_eq_getD_getElem?, Array.getElem?_push, hing_sz]
    by_cases hzN : z = newId
    · subst hzN; simp [newId]
    · simp [hzN, newId]
  -- Unfold `insertAfter` and split on `s.next`!
  dsimp only [insertAfter]
  rw [hcur1_eq]; dsimp only
  cases hnext : s.next with
  | none =>
    rw [hnext] at hphase
    rcases hphase with ⟨htot_lt_th, hspare_inv, hgen_lt⟩
    set spare1 := (((s.sparePos.push (0, 0)).push (0, 0)).push (0, 0)).push (0, 0)
    have hspare1_sz : spare1.size = s.sparePos.size + 4 := by simp [spare1]
    dsimp only
    by_cases htrig : (total1 == rebuildThresh s.K) = true
    · rw [ite_eq_left_iff.mpr fun h => absurd htrig h]
      dsimp only
      have htot1_eq : total1 = rebuildThresh s.K := beq_iff_eq.mp htrig
      have hspare_ge : total1 ≤ spare1.size := by omega
      have hmk := mkSingletonFixedOM_inv (H := s.K + 1) (e := s.head) (buf := spare1)
        (by omega) (by omega)
      rcases hmk with ⟨hnxt0_inv, hnxt0_list, hnxt0_esz⟩
      rcases hcur1_head with ⟨tail1, htail1⟩
      have htail1_ne : tail1 ≠ [] := by
        intro h0; subst h0
        have := congrArg List.length htail1; rw [hcur1_len] at this
        have hth : 10 ≤ rebuildThresh s.K := by simp only [rebuildThresh]; omega
        simp at this; omega
      set inNextGen2 := inNextGen1.set! s.head s.gen
      have hing2_sz : inNextGen2.size = total1 := by simp [inNextGen2, hing1_sz]
      have hing2_get : ∀ z < total1,
          inNextGen2.getD z 0 = if z = s.head then s.gen else inNextGen1.getD z 0 := by
        intro z hz
        simp only [inNextGen2, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
          Array.getElem?_setIfInBounds]
        by_cases hzh : z = s.head
        · subst hzh; simp [hing1_sz, hhead_lt]
        · simp [hzh, Ne.symm hzh]
      have hing1_lt : ∀ z < total1, inNextGen1.getD z 0 < s.gen := by
        intro z hz; rw [hing1_get z hz]
        split_ifs with hzN
        · exact hgen_pos
        · exact hgen_lt z (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hz) hzN)
      set s' : OrderMaintenance := {
        K := s.K, cur := cur1, next := some (mkSingletonFixedOM (s.K + 1) s.head spare1),
        nextPtr := nextPtr1, head := s.head, copyCursor := s.head, inNextGen := inNextGen2,
        gen := s.gen, sparePos := #[], total := total1 }
      change s'.Inv ∧ newId = s.total ∧ s'.toList = PPNode.insertAfterList x newId s.toList ∧
        s'.total = s.total + 1 ∧ stCur + 20 ≤ 6000 * Nat.log 2 s.total + 48000
      refine ⟨⟨hK, fun h5 => Nat.le_succ_of_le (hK_lb h5), hcur1_inv, hcur1_tot, hcur1_esz_le,
          hnp1_sz, hing2_sz, hgen_pos, hcur1_mem, ⟨tail1, htail1⟩, hnp1_inv, ?_⟩,
        rfl, hcur1_list, rfl, by rw [← hnew_def]; linarith⟩
      dsimp only [s']
      refine ⟨hnxt0_inv, by linarith, tail1, htail1_ne, by simp [toList, hnxt0_list, htail1],
        ⟨by simp [hnxt0_list], by simp [hnxt0_list]⟩, fun z hz => ?_, fun z hz => ?_, ?_,
        by linarith, ⟨hnp1_sz, by simp [hnxt0_list]⟩⟩
      · rw [hing2_get z hz]; split_ifs
        · exact le_rfl
        · exact Nat.le_of_lt (hing1_lt z hz)
      · rw [hing2_get z hz, hnxt0_list, List.mem_singleton]
        by_cases hzh : z = s.head
        · subst hzh; simp
        · simp only [hzh, ↓reduceIte, iff_false]
          exact Nat.ne_of_lt (hing1_lt z hz)
      · have hlen_t : tail1.length = total1 - 1 := by
          have h1 := congrArg List.length htail1
          rw [hcur1_len, List.length_cons] at h1
          exact Nat.eq_sub_of_add_eq h1.symm
        have hth_def : rebuildThresh s.K = 5 * 2 ^ (s.K - 3) := rfl
        have hcalc : ∀ p : ℕ, 2 ≤ p → 3 * (5 * p) + (5 * p - 1) ≤ 20 * p - 1 := fun p hp => by omega
        rw [hlen_t, htot1_eq, hth_def]
        exact hcalc (2 ^ (s.K - 3)) hpow2
    · rw [ite_eq_right_iff.mpr fun h => absurd h htrig]
      dsimp only
      have htot1_lt : total1 < rebuildThresh s.K :=
        Nat.lt_of_le_of_ne (Nat.succ_le_of_lt htot_lt_th) fun heq => htrig (beq_iff_eq.mpr heq)
      have hsp_new : rebuildThresh s.K ≤ spare1.size + 4 * (rebuildThresh s.K - total1) := by
        clear hcur hcur0 hcur1_inv; omega
      set s' : OrderMaintenance := {
        K := s.K, cur := cur1, next := none, nextPtr := nextPtr1, head := s.head,
        copyCursor := s.copyCursor, inNextGen := inNextGen1, gen := s.gen, sparePos := spare1,
        total := total1 }
      change s'.Inv ∧ newId = s.total ∧ s'.toList = PPNode.insertAfterList x newId s.toList ∧
        s'.total = s.total + 1 ∧ stCur + 15 ≤ 6000 * Nat.log 2 s.total + 48000
      refine ⟨⟨hK, fun h5 => Nat.le_succ_of_le (hK_lb h5), hcur1_inv, hcur1_tot, hcur1_esz_le,
          hnp1_sz, hing1_sz, hgen_pos, hcur1_mem, hcur1_head, hnp1_inv,
          ⟨htot1_lt, hsp_new, fun z hz => ?_⟩⟩,
        rfl, hcur1_list, rfl, by rw [← hnew_def]; linarith⟩
      rw [hing1_get z hz]
      split_ifs with hzN
      · exact hgen_pos
      · exact hgen_lt z (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hz) hzN)
  | some nxt =>
    rw [hnext] at hphase
    rcases hphase with ⟨hnxt_inv, hnxt_esz, unc, hunc_ne, happ, ⟨hne_nxt, hlast_eq⟩,
      hgen_le, hgen_iff, h3_bd, htot_ge_th, _, hhead_in_nxt⟩
    dsimp only
    have htot1_lt_2K1 : total1 < 2 ^ (s.K + 1) := by
      have h8 := eight_mul_pow_sub_three hK
      rw [pow_succ]; linarith
    have hmir := mirrorOne_spec (K := s.K) hcur_nd hmem hcur_len hx (by linarith) hgen_pos
      hing1_sz
      (fun z hz => by
        rw [hing1_get z (Nat.lt_succ_of_lt hz),
          ite_eq_right_iff.mpr fun h => absurd h (Nat.ne_of_lt hz)]
        exact hgen_le z hz)
      (fun z hz => by
        rw [hing1_get z (Nat.lt_succ_of_lt hz),
          ite_eq_right_iff.mpr fun h => absurd h (Nat.ne_of_lt hz)]
        exact hgen_iff z hz)
      (by rw [hing1_get newId (Nat.lt_succ_self _)]; simp)
      hnxt_inv hnxt_esz happ hne_nxt hlast_eq
    rcases hmir_eq : mirrorOne nxt x newId s.copyCursor inNextGen1 s.gen with
      ⟨nxt1, cursor1, inNextGen2, stMir⟩
    rw [hmir_eq] at hmir; dsimp only at hmir ⊢
    rcases hmir with ⟨hnxt1_inv, hnxt1_esz, hing2_sz,
      ⟨unc1, happ1, hunc1_len, hlast1, hgle1, hgiff1⟩, hstMir⟩
    rw [← hcur1_list] at happ1
    have hcm := copyMany_spec hK 4 hcur1_nd hcur1_mem hcur1_len htot1_lt_2K1 hnp1_inv hing2_sz
      hnxt1_inv hnxt1_esz happ1 hlast1 hgle1 hgiff1
    rcases hcm_eq : copyMany 4 nxt1 nextPtr1 cursor1 inNextGen2 s.gen with
      ⟨nxt2, cursor2, inNextGen3, stCopy⟩
    rw [hcm_eq] at hcm; dsimp only at hcm ⊢
    rcases hcm with ⟨hnxt2_inv, hnxt2_esz, hing3_sz,
      ⟨unc2, happ2, hunc2_len, ⟨hne_nxt2, hlast2⟩, hgle2, hgiff2⟩, hstCopy⟩
    -- Branch on whether `nextPtr1.getD cursor2 none` is `none` (SWAP!) or `some _` (keep going)!
    cases hunc2 : unc2 with
    | nil =>
      -- Rebuild finished (`unc2 = []`, so `nxt2.toList = cur1.toList`!): SWAP to `K + 1`!
      have hnext_c2 : nextPtr1.getD cursor2 none = none := by
        have hnp' : NextPtrInv nxt2.toList nextPtr1 := by
          rw [happ2, hunc2, List.append_nil] at hnp1_inv; exact hnp1_inv
        simpa [hlast2] using hnp'.2 hne_nxt2
      rw [hunc2] at happ2
      rw [hnext_c2]; dsimp only
      have hlist2_eq : nxt2.toList = cur1.toList := by simpa using happ2.symm
      have hnxt2_tot : nxt2.total = total1 := by
        have := hnxt2_inv.1.2.2.2.2.2.2.2.2.2.2.1; rw [hlist2_eq, hcur1_len] at this; exact this
      have hunc_pos : 1 ≤ unc.length := List.length_pos_of_ne_nil hunc_ne
      obtain ⟨htot1_lt7, hsp_raw⟩ := swap_arith hpow2 hunc_pos h3_bd
      have hth_succ := rebuildThresh_succ hK
      have hth_eq : rebuildThresh s.K = 5 * 2 ^ (s.K - 3) := rfl
      have hth1_eq : rebuildThresh (s.K + 1) = 10 * 2 ^ (s.K - 3) := by linarith
      have hpow_lb : 2 ^ (s.K + 1 - 2) ≤ total1 := by
        have h1 := two_pow_sub_two_le_thresh hK
        have h2 : s.K + 1 - 2 = s.K - 1 := by
          clear hcur hcur0 hcur1_inv hnxt_inv hnxt1_inv hnxt2_inv hmir_eq hcm_eq hcur1_eq; omega
        rw [h2]; linarith
      have hsp_swap : rebuildThresh (s.K + 1) ≤ 0 + 4 * (rebuildThresh (s.K + 1) - total1) := by
        rw [Nat.zero_add, hth1_eq]; exact hsp_raw
      set s' : OrderMaintenance := {
        K := s.K + 1, cur := nxt2, next := none, nextPtr := nextPtr1, head := s.head,
        copyCursor := s.head, inNextGen := inNextGen3, gen := s.gen + 1, sparePos := #[],
        total := total1 }
      change s'.Inv ∧ newId = s.total ∧ s'.toList = PPNode.insertAfterList x newId s.toList ∧
        s'.total = s.total + 1 ∧ stCur + stMir + stCopy + 20 ≤ 6000 * Nat.log 2 s.total + 48000
      refine ⟨⟨Nat.le_succ_of_le hK, fun _ => hpow_lb, hnxt2_inv, hnxt2_tot, hnxt2_esz,
          hnp1_sz, hing3_sz, Nat.le_succ_of_le hgen_pos,
          fun z => by dsimp [s', toList]; rw [hlist2_eq]; exact hcur1_mem z,
          by dsimp [s', toList]; rw [hlist2_eq]; exact hcur1_head,
          by dsimp [s', toList]; rw [hlist2_eq]; exact hnp1_inv,
          ⟨by linarith, by dsimp [s']; simpa only [Array.size_empty] using hsp_swap,
            fun z hz => Nat.lt_succ_of_le (hgle2 z hz)⟩⟩,
        rfl, by dsimp [s', toList]; rw [hlist2_eq]; exact hcur1_list, rfl,
        by rw [← hnew_def]; linarith⟩
    | cons y2 rest2 =>
      have hnext_c2 : nextPtr1.getD cursor2 none = some y2 := by
        have hnp' : NextPtrInv (nxt2.toList ++ y2 :: rest2) nextPtr1 := by
          rw [happ2, hunc2] at hnp1_inv; exact hnp1_inv
        simpa [hlast2] using nextPtrInv_get_append_cons hnp' hne_nxt2
      rw [hnext_c2]; dsimp only
      have hunc2_ne : unc2 ≠ [] := by simp [hunc2]
      have h3_new : 3 * total1 + unc2.length ≤ 20 * 2 ^ (s.K - 3) - 1 := by
        have hpos2 : 1 ≤ unc2.length := by rw [hunc2]; simp
        have hstep : ∀ a b c d : ℕ, c ≤ b + 1 → d = c - 4 → 1 ≤ d →
          3 * a + b ≤ 20 * 2 ^ (s.K - 3) - 1 →
            3 * (a + 1) + d ≤ 20 * 2 ^ (s.K - 3) - 1 := by
          intro a b c d h1 h2 h3 h4; omega
        exact hstep s.total unc.length unc1.length unc2.length hunc1_len hunc2_len hpos2 h3_bd
      have hhead2 : s.head ∈ nxt2.toList := by
        rcases hcur1_head with ⟨t, ht⟩
        cases h2l : nxt2.toList with
        | nil => exact absurd h2l hne_nxt2
        | cons a as =>
          rw [h2l, List.cons_append] at happ2
          rw [ht] at happ2
          injection happ2 with ha _
          subst ha; exact List.mem_cons_self
      set s' : OrderMaintenance := {
        K := s.K, cur := cur1, next := some nxt2, nextPtr := nextPtr1, head := s.head,
        copyCursor := cursor2, inNextGen := inNextGen3, gen := s.gen, sparePos := #[],
        total := total1 }
      change s'.Inv ∧ newId = s.total ∧ s'.toList = PPNode.insertAfterList x newId s.toList ∧
        s'.total = s.total + 1 ∧ stCur + stMir + stCopy + 20 ≤ 6000 * Nat.log 2 s.total + 48000
      refine ⟨⟨hK, fun h5 => Nat.le_succ_of_le (hK_lb h5), hcur1_inv, hcur1_tot, hcur1_esz_le,
          hnp1_sz, hing3_sz, hgen_pos, hcur1_mem, hcur1_head, hnp1_inv,
          ⟨hnxt2_inv, hnxt2_esz, unc2, hunc2_ne, happ2, ⟨hne_nxt2, hlast2⟩, hgle2, hgiff2,
            h3_new, Nat.le_succ_of_le htot_ge_th, ⟨hnp1_sz, hhead2⟩⟩⟩,
        rfl, hcur1_list, rfl, by rw [← hnew_def]; linarith⟩

end OrderMaintenance

end

end Papers.arxiv_2510_16454
