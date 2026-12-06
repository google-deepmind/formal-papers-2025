module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Leib, Till Heller, Raphael Kühn,
   "Computing an optimal single machine schedule with sequence dependent setup times using
   shortest path computations", arXiv:2507.20611 (v1), https://arxiv.org/abs/2507.20611v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20611.ShortestPathGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Backward Completeness of the Layered Shortest-Path Graph

Formalization of the backward completeness direction of Section 4 (`algorithm.tex`, line 42) from
Leib, Heller, and Kühn (`arXiv:2507.20611v1`): every canonical schedule `S` (`theorem_main`) with
`m + 2 ≥ 2` color changes (`m + 3` blocks, `m + 2 ≤ kHat`) corresponds to a directed walk
`p : Quiver.Path .source (.layerSink ⟨m, hm⟩)` of weight at most `totalTempChange S`.

## Main declarations

- `whiteEntryWalk`, `blackEntryWalk`, `whiteCardWalk`, `blackCardWalk`, `whiteExitWalk`,
  `blackExitWalk`: horizontal chain walks along the temperature-sorted monochromatic job lists.
- `exists_path_of_canonical_schedule`: backward path existence with weight bounded by
  `totalTempChange S`.

## Source correspondence

- `algorithm.tex` (line 42): `exists_path_of_canonical_schedule`.

## Formalization Notes

See `README.md#formalization-notes` regarding the layer-index offset (`l + 1` color changes in
layer `l`) and omission of `0`- and `1`-color-change schedules in `algorithm.tex` (line 42).
-/

public section

namespace Papers.arxiv_2507_20611

open Finset List Quiver

/-! ### Horizontal Chain Walks and Exact Weight Identities -/

/-- Horizontal walk along the layer-0 white entry nodes from `i` to `i + d`. -/
def whiteEntryWalk {N₀ N₁ kHat : ℕ} (i : ℕ) :
    ∀ (d : ℕ) (hid : i + d < N₀),
      Quiver.Path (V := ScheduleGraphVertex N₀ N₁ kHat)
        (.whiteEntry ⟨i, by omega⟩) (.whiteEntry ⟨i + d, hid⟩)
  | 0, _ => .nil
  | d + 1, hid => (whiteEntryWalk i d (by omega)).cons (.whiteEntryStep (i + d) (by omega))

/-- Horizontal walk along the layer-0 black entry nodes from `j` to `j + d`. -/
def blackEntryWalk {N₀ N₁ kHat : ℕ} (j : ℕ) :
    ∀ (d : ℕ) (hjd : j + d < N₁),
      Quiver.Path (V := ScheduleGraphVertex N₀ N₁ kHat)
        (.blackEntry ⟨j, by omega⟩) (.blackEntry ⟨j + d, hjd⟩)
  | 0, _ => .nil
  | d + 1, hjd => (blackEntryWalk j d (by omega)).cons (.blackEntryStep (j + d) (by omega))

/-- Horizontal walk along the white card of layer `l` from `(i, j)` to `(i + d, j)`. -/
def whiteCardWalk {N₀ N₁ kHat : ℕ} (l : Fin (kHat - 1)) (i : ℕ) (j : Fin N₁) :
    ∀ (d : ℕ) (hid : i + d < N₀),
      Quiver.Path (V := ScheduleGraphVertex N₀ N₁ kHat)
        (.card l false ⟨i, by omega⟩ j) (.card l false ⟨i + d, hid⟩ j)
  | 0, _ => .nil
  | d + 1, hid => (whiteCardWalk l i j d (by omega)).cons (.whiteCardStep l (i + d) (by omega) j)

/-- Horizontal walk along the black card of layer `l` from `(i, j)` to `(i, j + d)`. -/
def blackCardWalk {N₀ N₁ kHat : ℕ} (l : Fin (kHat - 1)) (i : Fin N₀) (j : ℕ) :
    ∀ (d : ℕ) (hjd : j + d < N₁),
      Quiver.Path (V := ScheduleGraphVertex N₀ N₁ kHat)
        (.card l true i ⟨j, by omega⟩) (.card l true i ⟨j + d, hjd⟩)
  | 0, _ => .nil
  | d + 1, hjd => (blackCardWalk l i j d (by omega)).cons (.blackCardStep l i (j + d) (by omega))

/-- Horizontal walk along the white exit graph of layer `l` from `i` to `i + d`. -/
def whiteExitWalk {N₀ N₁ kHat : ℕ} (l : Fin (kHat - 1)) (i : ℕ) :
    ∀ (d : ℕ) (hid : i + d < N₀),
      Quiver.Path (V := ScheduleGraphVertex N₀ N₁ kHat)
        (.whiteExit l ⟨i, by omega⟩) (.whiteExit l ⟨i + d, hid⟩)
  | 0, _ => .nil
  | d + 1, hid => (whiteExitWalk l i d (by omega)).cons (.whiteExitStep l (i + d) (by omega))

/-- Horizontal walk along the black exit graph of layer `l` from `j` to `j + d`. -/
def blackExitWalk {N₀ N₁ kHat : ℕ} (l : Fin (kHat - 1)) (j : ℕ) :
    ∀ (d : ℕ) (hjd : j + d < N₁),
      Quiver.Path (V := ScheduleGraphVertex N₀ N₁ kHat)
        (.blackExit l ⟨j, by omega⟩) (.blackExit l ⟨j + d, hjd⟩)
  | 0, _ => .nil
  | d + 1, hjd => (blackExitWalk l j d (by omega)).cons (.blackExitStep l (j + d) (by omega))

private lemma whiteEntryWalk_addWeight {P : Finset (Job Bool)} {kHat : ℕ} (i : ℕ) :
    ∀ (d : ℕ) (hid : i + d < (sortedColorJobs P false).length),
      (whiteEntryWalk (kHat := kHat) i d hid).addWeight (scheduleEdgeWeight P kHat) =
        (sortedColorJobs P false)[i + d].temp - (sortedColorJobs P false)[i].temp
  | 0, _ => by simp [whiteEntryWalk, Path.addWeight_nil]
  | d + 1, hid => by
    have ih := whiteEntryWalk_addWeight (P := P) (kHat := kHat) i d (by omega)
    have hle := sortedColorJobs_getElem_le (P := P) (c := false)
      (by omega : i + d + 1 < (sortedColorJobs P false).length) (by omega : i + d ≤ i + d + 1)
    simp only [whiteEntryWalk, Path.addWeight_cons, scheduleEdgeWeight_whiteEntryStep]
    rw [ih, abs_of_nonneg (sub_nonneg.mpr hle)]
    simp only [Nat.add_assoc]
    ring

private lemma blackEntryWalk_addWeight {P : Finset (Job Bool)} {kHat : ℕ} (j : ℕ) :
    ∀ (d : ℕ) (hjd : j + d < (sortedColorJobs P true).length),
      (blackEntryWalk (kHat := kHat) j d hjd).addWeight (scheduleEdgeWeight P kHat) =
        (sortedColorJobs P true)[j + d].temp - (sortedColorJobs P true)[j].temp
  | 0, _ => by simp [blackEntryWalk, Path.addWeight_nil]
  | d + 1, hjd => by
    have ih := blackEntryWalk_addWeight (P := P) (kHat := kHat) j d (by omega)
    have hle := sortedColorJobs_getElem_le (P := P) (c := true)
      (by omega : j + d + 1 < (sortedColorJobs P true).length) (by omega : j + d ≤ j + d + 1)
    simp only [blackEntryWalk, Path.addWeight_cons, scheduleEdgeWeight_blackEntryStep]
    rw [ih, abs_of_nonneg (sub_nonneg.mpr hle)]
    simp only [Nat.add_assoc]
    ring

private lemma whiteCardWalk_addWeight {P : Finset (Job Bool)} {kHat : ℕ}
    (l : Fin (kHat - 1)) (i : ℕ) (j : Fin (sortedColorJobs P true).length) :
    ∀ (d : ℕ) (hid : i + d < (sortedColorJobs P false).length),
      (whiteCardWalk l i j d hid).addWeight (scheduleEdgeWeight P kHat) =
        (sortedColorJobs P false)[i + d].temp - (sortedColorJobs P false)[i].temp
  | 0, _ => by simp [whiteCardWalk, Path.addWeight_nil]
  | d + 1, hid => by
    have ih := whiteCardWalk_addWeight (P := P) l i j d (by omega)
    have hle := sortedColorJobs_getElem_le (P := P) (c := false)
      (by omega : i + d + 1 < (sortedColorJobs P false).length) (by omega : i + d ≤ i + d + 1)
    simp only [whiteCardWalk, Path.addWeight_cons, scheduleEdgeWeight_whiteCardStep]
    rw [ih, abs_of_nonneg (sub_nonneg.mpr hle)]
    simp only [Nat.add_assoc]
    ring

private lemma blackCardWalk_addWeight {P : Finset (Job Bool)} {kHat : ℕ}
    (l : Fin (kHat - 1)) (i : Fin (sortedColorJobs P false).length) (j : ℕ) :
    ∀ (d : ℕ) (hjd : j + d < (sortedColorJobs P true).length),
      (blackCardWalk l i j d hjd).addWeight (scheduleEdgeWeight P kHat) =
        (sortedColorJobs P true)[j + d].temp - (sortedColorJobs P true)[j].temp
  | 0, _ => by simp [blackCardWalk, Path.addWeight_nil]
  | d + 1, hjd => by
    have ih := blackCardWalk_addWeight (P := P) l i j d (by omega)
    have hle := sortedColorJobs_getElem_le (P := P) (c := true)
      (by omega : j + d + 1 < (sortedColorJobs P true).length) (by omega : j + d ≤ j + d + 1)
    simp only [blackCardWalk, Path.addWeight_cons, scheduleEdgeWeight_blackCardStep]
    rw [ih, abs_of_nonneg (sub_nonneg.mpr hle)]
    simp only [Nat.add_assoc]
    ring

private lemma whiteExitWalk_addWeight {P : Finset (Job Bool)} {kHat : ℕ}
    (l : Fin (kHat - 1)) (i : ℕ) :
    ∀ (d : ℕ) (hid : i + d < (sortedColorJobs P false).length),
      (whiteExitWalk l i d hid).addWeight (scheduleEdgeWeight P kHat) =
        (sortedColorJobs P false)[i + d].temp - (sortedColorJobs P false)[i].temp
  | 0, _ => by simp [whiteExitWalk, Path.addWeight_nil]
  | d + 1, hid => by
    have ih := whiteExitWalk_addWeight (P := P) l i d (by omega)
    have hle := sortedColorJobs_getElem_le (P := P) (c := false)
      (by omega : i + d + 1 < (sortedColorJobs P false).length) (by omega : i + d ≤ i + d + 1)
    simp only [whiteExitWalk, Path.addWeight_cons, scheduleEdgeWeight_whiteExitStep]
    rw [ih, abs_of_nonneg (sub_nonneg.mpr hle)]
    simp only [Nat.add_assoc]
    ring

private lemma blackExitWalk_addWeight {P : Finset (Job Bool)} {kHat : ℕ}
    (l : Fin (kHat - 1)) (j : ℕ) :
    ∀ (d : ℕ) (hjd : j + d < (sortedColorJobs P true).length),
      (blackExitWalk l j d hjd).addWeight (scheduleEdgeWeight P kHat) =
        (sortedColorJobs P true)[j + d].temp - (sortedColorJobs P true)[j].temp
  | 0, _ => by simp [blackExitWalk, Path.addWeight_nil]
  | d + 1, hjd => by
    have ih := blackExitWalk_addWeight (P := P) l j d (by omega)
    have hle := sortedColorJobs_getElem_le (P := P) (c := true)
      (by omega : j + d + 1 < (sortedColorJobs P true).length) (by omega : j + d ≤ j + d + 1)
    simp only [blackExitWalk, Path.addWeight_cons, scheduleEdgeWeight_blackExitStep]
    rw [ih, abs_of_nonneg (sub_nonneg.mpr hle)]
    simp only [Nat.add_assoc]
    ring

/-! ### Prefix Block Decomposition and Sorted Slice Extraction -/

private lemma totalColorChange_eq_zero_of_monochromatic {c : Bool} :
    ∀ {L : List (Job Bool)}, (∀ q ∈ L, q.color = c) → totalColorChange L = 0
  | [], _ => totalColorChange_nil
  | [_], _ => totalColorChange_singleton _
  | a :: b :: rest, h => by
    rw [totalColorChange_cons_cons,
      ite_eq_left_iff.mpr (fun hne ↦ absurd ((h a mem_cons_self).trans
        (h b (mem_cons_of_mem a mem_cons_self)).symm) hne),
      zero_add]
    exact totalColorChange_eq_zero_of_monochromatic (fun q hq ↦ h q (mem_cons_of_mem a hq))

private lemma perm_of_subset_of_nodup_of_length_eq {α : Type*}
    {L₁ L₂ : List α} (h1 : L₁.Nodup) (h2 : L₂.Nodup)
    (hsub : ∀ x ∈ L₁, x ∈ L₂) (hlen : L₁.length = L₂.length) :
    L₁.Perm L₂ := by
  classical
  have hfin : L₁.toFinset = L₂.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · exact List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
    · rw [List.toFinset_card_of_nodup h1, List.toFinset_card_of_nodup h2, hlen]
  refine (List.perm_ext_iff_of_nodup h1 h2).mpr (fun x ↦ ?_)
  rw [← List.mem_toFinset, ← List.mem_toFinset, hfin]

private lemma take_perm_of_sorted_of_lt {L A B : List (Job Bool)}
    (hinc : IsInternallySortedInc L) (hperm : L.Perm (A ++ B))
    (hlt : ∀ a ∈ A, ∀ b ∈ B, a.temp < b.temp) :
    (L.take A.length).Perm A := by
  classical
  have hL_nd : L.Nodup := (isInternallySortedInc_iff.mp hinc).imp (fun h hne ↦ by simp [hne] at h)
  have hAB_nd : (A ++ B).Nodup := hperm.nodup_iff.mp hL_nd
  have hA_nd : A.Nodup := hAB_nd.sublist (sublist_append_left A B)
  have hlen_le : A.length ≤ L.length := by rw [hperm.length_eq, length_append]; omega
  have htake_nd : (L.take A.length).Nodup := hL_nd.take
  have htake_len : (L.take A.length).length = A.length := List.length_take_of_le hlen_le
  refine perm_of_subset_of_nodup_of_length_eq htake_nd hA_nd (fun x hx ↦ ?_) htake_len
  by_contra hxA
  have hxL : x ∈ L := List.mem_of_mem_take hx
  have hxB : x ∈ B := by
    rcases mem_append.mp (hperm.mem_iff.mp hxL) with h | h
    · exact absurd h hxA
    · exact h
  obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hx
  rw [htake_len] at hj_lt
  rw [List.getElem_take] at hj_eq
  have hex_a : ∃ a ∈ A, a ∉ L.take A.length := by
    by_contra hall
    have hall' : ∀ a ∈ A, a ∈ L.take A.length :=
      fun a ha ↦ Classical.not_not.mp (fun h ↦ hall ⟨a, ha, h⟩)
    have hp_eq := perm_of_subset_of_nodup_of_length_eq hA_nd htake_nd hall' htake_len.symm
    exact hxA (hp_eq.mem_iff.mpr hx)
  obtain ⟨a, haA, ha_not_take⟩ := hex_a
  have haL : a ∈ L := hperm.mem_iff.mpr (mem_append_left B haA)
  obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem haL
  have hjk : j < k := by
    by_contra hkj
    apply ha_not_take
    rw [← hk_eq]
    have : L[k] = (L.take A.length)[k]'(by omega) := by simp
    rw [this]
    exact List.getElem_mem _
  have htemp_lt : x.temp < a.temp := by
    rw [← hj_eq, ← hk_eq]
    exact (List.pairwise_iff_getElem.mp (isInternallySortedInc_iff.mp hinc)) j k
      (by omega) hk_lt hjk
  linarith [hlt a haA x hxB]

private lemma slice_eq_of_perm_append {L A C : List (Job Bool)}
    (hL_inc : IsInternallySortedInc L) (hC_inc : IsInternallySortedInc C)
    (hperm : (L.take (A.length + C.length)).Perm (A ++ C))
    (hlt : ∀ a ∈ A, ∀ c ∈ C, a.temp < c.temp) :
    (L.drop A.length).take C.length = C := by
  have hlen_le : A.length + C.length ≤ L.length := by
    have h1 := hperm.length_eq
    rw [List.length_take, length_append] at h1
    omega
  have htakeA : (L.take A.length).Perm A := by
    have htake_inc : IsInternallySortedInc (L.take (A.length + C.length)) :=
      isInternallySortedInc_iff.mpr ((isInternallySortedInc_iff.mp hL_inc).take)
    have h1 := take_perm_of_sorted_of_lt htake_inc hperm hlt
    rwa [List.take_take, Nat.min_eq_left (Nat.le_add_right A.length C.length)] at h1
  have hsplit : L.take (A.length + C.length) =
      L.take A.length ++ (L.drop A.length).take C.length := by
    rw [← List.take_append_drop A.length (L.take (A.length + C.length)),
      List.take_take, Nat.min_eq_left (Nat.le_add_right A.length C.length),
      List.drop_take]
    congr 2; omega
  have hslice_perm : ((L.drop A.length).take C.length).Perm C := by
    rw [hsplit] at hperm
    exact (List.perm_append_left_iff A).mp (htakeA.append_right _ |>.symm.trans hperm)
  have hslice_inc : IsInternallySortedInc ((L.drop A.length).take C.length) :=
    isInternallySortedInc_iff.mpr ((isInternallySortedInc_iff.mp hL_inc).drop.take)
  exact hslice_perm.eq_of_pairwise'
    (isInternallySortedInc_iff.mp hslice_inc) (isInternallySortedInc_iff.mp hC_inc)

private def colorPrefixCount (Bs : List (List (Job Bool))) (r : ℕ) (c : Bool) : ℕ :=
  ((Bs.take r).flatten.filter (fun p ↦ p.color = c)).length

private lemma isInternallySorted_getLast_temp_mem {α : Type*} {B : List (Job α)}
    (hB : B ≠ []) (hsort : IsInternallySorted B) :
    (B.getLast hB).temp = blockMaxTemp B ∨ (B.getLast hB).temp = blockMinTemp B :=
  (isInternallySorted_iff.mp hsort).elim (fun hinc ↦ Or.inl (hinc.getLast_temp_eq hB))
    (fun hdec ↦ Or.inr (hdec.getLast_temp_eq hB))

private lemma isInternallySorted_head_temp_mem {α : Type*} {B : List (Job α)}
    (hB : B ≠ []) (hsort : IsInternallySorted B) :
    (B.head hB).temp = blockMinTemp B ∨ (B.head hB).temp = blockMaxTemp B :=
  (isInternallySorted_iff.mp hsort).elim (fun hinc ↦ Or.inl (hinc.head_temp_eq hB))
    (fun hdec ↦ Or.inr (hdec.head_temp_eq hB))

private lemma blocks_mem_temp_bounds {α : Type*} {B : List (Job α)} {p : Job α} (hp : p ∈ B) :
    blockMinTemp B ≤ p.temp ∧ p.temp ≤ blockMaxTemp B :=
  ⟨blockMinTemp_le_of_mem hp, le_blockMaxTemp_of_mem hp⟩

private lemma block_job_color_eq {Bs : List (List (Job Bool))}
    (hne : ∀ B ∈ Bs, B ≠ []) (hmono : ∀ B ∈ Bs, ∃ c, ∀ p ∈ B, p.color = c)
    {r : ℕ} (hr : r < Bs.length) {p : Job Bool} (hp : p ∈ Bs[r]) :
    p.color = blockColor Bs[r] (hne Bs[r] (getElem_mem hr)) := by
  obtain ⟨c, hc⟩ := hmono Bs[r] (getElem_mem hr)
  rw [hc p hp, blockColor_apply, hc _ (head_mem _)]

private lemma prefix_filter_perm_take_sorted {P : Finset (Job Bool)} {S : List (Job Bool)}
    (hsched : IsSchedule P S) (hext : BlocksOrderedExternallyInc (blocks S))
    (r : ℕ) (c : Bool) :
    ((sortedColorJobs P c).take (colorPrefixCount (blocks S) r c)).Perm
      (((blocks S).take r).flatten.filter (fun p ↦ p.color = c)) := by
  set Bs := blocks S
  have hne : ∀ B ∈ Bs, B ≠ [] := fun _ hB ↦ blocks_mem_ne_nil hB
  have hmono : ∀ B ∈ Bs, ∃ c', ∀ p ∈ B, p.color = c' := fun _ hB ↦ blocks_mem_monochromatic hB
  have hchain := blocks_isChain_color_ne S
  have hsplit : Bs.flatten = (Bs.take r).flatten ++ (Bs.drop r).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  have hperm_all : (sortedColorJobs P c).Perm
      (((Bs.take r).flatten.filter (fun p ↦ p.color = c)) ++
       ((Bs.drop r).flatten.filter (fun p ↦ p.color = c))) := by
    refine (sortedColorJobs_perm_filter P c).trans ?_
    rw [← List.filter_append, ← hsplit, blocks_flatten]
    exact (isSchedule_def P S ▸ hsched).symm.filter _
  refine take_perm_of_sorted_of_lt (sortedColorJobs_pairwise_lt P c) hperm_all ?_
  intro a ha b hb
  rw [List.mem_filter] at ha hb
  obtain ⟨Ba, hBa_mem, ha_Ba⟩ := List.mem_flatten.mp ha.1
  obtain ⟨Bb, hBb_mem, hb_Bb⟩ := List.mem_flatten.mp hb.1
  obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem hBa_mem
  obtain ⟨ib, hib_lt, hib_eq⟩ := List.getElem_of_mem hBb_mem
  rw [List.length_take] at hia_lt
  rw [List.length_drop] at hib_lt
  have hia_Bs : ia < Bs.length := by omega
  have hrb_Bs : r + ib < Bs.length := by omega
  have hBa_eq : Ba = Bs[ia] := by rw [← hia_eq]; simp
  have hBb_eq : Bb = Bs[r + ib] := by rw [← hib_eq]; simp
  subst hBa_eq; subst hBb_eq
  have hca : blockColor Bs[ia] (hne Bs[ia] (getElem_mem hia_Bs)) = c := by
    rw [← block_job_color_eq hne hmono hia_Bs ha_Ba]
    exact decide_eq_true_eq.mp ha.2
  have hcb : blockColor Bs[r + ib] (hne Bs[r + ib] (getElem_mem hrb_Bs)) = c := by
    rw [← block_job_color_eq hne hmono hrb_Bs hb_Bb]
    exact decide_eq_true_eq.mp hb.2
  have hpar : Even ia ↔ Even (r + ib) :=
    (bool_blockColor_eq_iff_even_iff hne hchain hia_Bs hrb_Bs).mp (hca.trans hcb.symm)
  have hlt_blocks := (blocksOrderedExternallyInc_def Bs).mp hext ia (r + ib) hia_Bs hrb_Bs
    (by omega) hpar
  linarith [(blocks_mem_temp_bounds ha_Ba).2, (blocks_mem_temp_bounds hb_Bb).1]

private lemma colorPrefixCount_succ_eq {Bs : List (List (Job Bool))}
    (hne : ∀ B ∈ Bs, B ≠ []) (hmono : ∀ B ∈ Bs, ∃ c', ∀ p ∈ B, p.color = c')
    {r : ℕ} (hr : r < Bs.length) (c : Bool) :
    colorPrefixCount Bs (r + 1) c =
      colorPrefixCount Bs r c +
        (if blockColor Bs[r] (hne Bs[r] (getElem_mem hr)) = c then Bs[r].length else 0) := by
  simp only [colorPrefixCount, List.take_add_one, List.getElem?_eq_getElem hr,
    Option.toList_some, List.flatten_append, List.flatten_singleton, List.filter_append,
    List.length_append]
  congr 1
  split_ifs with hcol
  · have hfilt : Bs[r].filter (fun p ↦ p.color = c) = Bs[r] :=
      List.filter_eq_self.mpr (fun p hp ↦ decide_eq_true_iff.mpr
        ((block_job_color_eq hne hmono hr hp).trans hcol))
    rw [hfilt]
  · have hfilt : Bs[r].filter (fun p ↦ p.color = c) = [] :=
      List.filter_eq_nil_iff.mpr (fun p hp ↦ by
        simp only [decide_eq_true_eq]
        exact fun hpc ↦ hcol ((block_job_color_eq hne hmono hr hp).symm.trans hpc))
    rw [hfilt, List.length_nil]

private lemma colorPrefixCount_length_eq {P : Finset (Job Bool)} {S : List (Job Bool)}
    (hsched : IsSchedule P S) (c : Bool) :
    colorPrefixCount (blocks S) (blocks S).length c = (sortedColorJobs P c).length := by
  rw [colorPrefixCount, List.take_length, blocks_flatten]
  have hperm := ((isSchedule_def P S ▸ hsched).filter (fun p : Job Bool ↦ p.color = c)).trans
    (sortedColorJobs_perm_filter P c).symm
  exact hperm.length_eq

private lemma colorPrefixCount_mono {Bs : List (List (Job Bool))}
    (hne : ∀ B ∈ Bs, B ≠ []) (hmono : ∀ B ∈ Bs, ∃ c', ∀ p ∈ B, p.color = c')
    {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ Bs.length) (c : Bool) :
    colorPrefixCount Bs r c ≤ colorPrefixCount Bs s c := by
  induction s with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; exact le_rfl
  | succ s ih =>
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · exact le_rfl
    · rw [colorPrefixCount_succ_eq hne hmono (by omega) c]
      exact (ih (by omega) (by omega)).trans (Nat.le_add_right _ _)

private lemma inner_block_endpoints {P : Finset (Job Bool)} {S : List (Job Bool)}
    (hsched : IsSchedule P S) (hext : BlocksOrderedExternallyInc (blocks S))
    (hinner : ∀ (i : ℕ) (hi : i < (blocks S).length),
      1 ≤ i → i + 1 < (blocks S).length → IsInternallySortedInc (blocks S)[i])
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r + 1 < (blocks S).length) :
    let hne : ∀ B ∈ blocks S, B ≠ [] := fun _ hB ↦ blocks_mem_ne_nil hB
    let c := blockColor (blocks S)[r] (hne (blocks S)[r] (getElem_mem (by omega)))
    let idx := colorPrefixCount (blocks S) r c
    ∃ (hidx_end : idx + ((blocks S)[r].length - 1) < (sortedColorJobs P c).length),
      colorPrefixCount (blocks S) (r + 1) c = idx + (blocks S)[r].length ∧
      ((blocks S)[r].head (hne (blocks S)[r] (getElem_mem (by omega)))).temp =
        (sortedColorJobs P c)[idx].temp ∧
      ((blocks S)[r].getLast (hne (blocks S)[r] (getElem_mem (by omega)))).temp =
        (sortedColorJobs P c)[idx + ((blocks S)[r].length - 1)].temp ∧
      totalTempChange (blocks S)[r] =
        (sortedColorJobs P c)[idx + ((blocks S)[r].length - 1)].temp -
          (sortedColorJobs P c)[idx].temp := by
  intro hne c idx
  have hmono : ∀ B ∈ blocks S, ∃ c', ∀ p ∈ B, p.color = c' :=
    fun _ hB ↦ blocks_mem_monochromatic hB
  have hchain := blocks_isChain_color_ne S
  have hr : r < (blocks S).length := by omega
  have hBr_ne : (blocks S)[r] ≠ [] := hne (blocks S)[r] (getElem_mem hr)
  have hBr_pos : 0 < (blocks S)[r].length := List.length_pos_of_ne_nil hBr_ne
  have hsucc : colorPrefixCount (blocks S) (r + 1) c = idx + (blocks S)[r].length := by
    have h1 := colorPrefixCount_succ_eq hne hmono hr c
    simp only [c, ↓reduceIte] at h1
    exact h1
  have hidx_le : idx + (blocks S)[r].length ≤ (sortedColorJobs P c).length := by
    rw [← hsucc, ← colorPrefixCount_length_eq hsched c]
    exact colorPrefixCount_mono hne hmono (by omega) le_rfl c
  have hidx_end : idx + ((blocks S)[r].length - 1) < (sortedColorJobs P c).length := by omega
  set A := (((blocks S).take r).flatten.filter (fun p ↦ p.color = c))
  have hA_len : A.length = idx := rfl
  have htake_r1 : ((sortedColorJobs P c).take (A.length + (blocks S)[r].length)).Perm
      (A ++ (blocks S)[r]) := by
    rw [hA_len, ← hsucc]
    refine (prefix_filter_perm_take_sorted hsched hext (r + 1) c).trans ?_
    rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
      List.flatten_append, List.flatten_singleton, List.filter_append]
    have hfilt : (blocks S)[r].filter (fun p ↦ p.color = c) = (blocks S)[r] :=
      List.filter_eq_self.mpr (fun p hp ↦ decide_eq_true_iff.mpr
        (block_job_color_eq hne hmono hr hp))
    rw [hfilt]
  have hslice : (blocks S)[r] = ((sortedColorJobs P c).drop idx).take (blocks S)[r].length := by
    refine (slice_eq_of_perm_append (sortedColorJobs_pairwise_lt P c)
      (hinner r hr hr1 hr2) htake_r1 ?_).symm
    intro a ha q hq
    rw [List.mem_filter] at ha
    obtain ⟨Ba, hBa_mem, ha_Ba⟩ := List.mem_flatten.mp ha.1
    obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem hBa_mem
    rw [List.length_take] at hia_lt
    have hia_Bs : ia < (blocks S).length := by omega
    have hBa_eq : Ba = (blocks S)[ia] := by rw [← hia_eq]; simp
    subst hBa_eq
    have hca : blockColor (blocks S)[ia] (hne (blocks S)[ia] (getElem_mem hia_Bs)) = c := by
      rw [← block_job_color_eq hne hmono hia_Bs ha_Ba]
      exact decide_eq_true_eq.mp ha.2
    have hpar : Even ia ↔ Even r :=
      (bool_blockColor_eq_iff_even_iff hne hchain hia_Bs hr).mp hca
    have hlt_blocks := (blocksOrderedExternallyInc_def (blocks S)).mp hext ia r hia_Bs hr
      (by omega) hpar
    linarith [(blocks_mem_temp_bounds ha_Ba).2, (blocks_mem_temp_bounds hq).1]
  have hne_s : ((sortedColorJobs P c).drop idx).take (blocks S)[r].length ≠ [] := by
    rw [← hslice]; exact hBr_ne
  have hinc_s :
      IsInternallySortedInc (((sortedColorJobs P c).drop idx).take (blocks S)[r].length) :=
    isInternallySortedInc_iff.mpr
      ((isInternallySortedInc_iff.mp (sortedColorJobs_pairwise_lt P c)).drop.take)
  have hlen_s : (((sortedColorJobs P c).drop idx).take (blocks S)[r].length).length =
      (blocks S)[r].length := by
    rw [← hslice]
  have hhead_s : ((blocks S)[r].head hBr_ne).temp = (sortedColorJobs P c)[idx].temp := by
    rw [(hinner r hr hr1 hr2).head_temp_eq hBr_ne]
    conv_lhs => rw [hslice]
    rw [← hinc_s.head_temp_eq hne_s, List.head_eq_getElem]
    simp
  have hlast_s : ((blocks S)[r].getLast hBr_ne).temp =
      (sortedColorJobs P c)[idx + ((blocks S)[r].length - 1)].temp := by
    rw [(hinner r hr hr1 hr2).getLast_temp_eq hBr_ne]
    conv_lhs => rw [hslice]
    rw [← hinc_s.getLast_temp_eq hne_s, List.getLast_eq_getElem]
    simp [hlen_s]
  refine ⟨hidx_end, hsucc, hhead_s, hlast_s, ?_⟩
  rw [totalTempChange_eq_of_isInternallySortedInc hBr_ne (hinner r hr hr1 hr2),
    ((hinner r hr hr1 hr2).getLast_temp_eq hBr_ne).symm,
    ((hinner r hr hr1 hr2).head_temp_eq hBr_ne).symm, hlast_s, hhead_s]

private lemma list_take_one_flatten {α : Type*} :
    ∀ (L : List (List α)) (h0 : 0 < L.length), (L.take 1).flatten = L[0]
  | [], h0 => by simp at h0
  | _ :: _, _ => by simp

private lemma list_flatten_take_succ {α : Type*} (L : List (List α)) (k : ℕ) (hk : k < L.length) :
    (L.take (k + 1)).flatten = (L.take k).flatten ++ L[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.flatten_append, List.flatten_singleton]

private lemma first_block_perm_take {P : Finset (Job Bool)} {S : List (Job Bool)}
    (hsched : IsSchedule P S) (hext : BlocksOrderedExternallyInc (blocks S))
    (h0 : 0 < (blocks S).length) :
    let hne : ∀ B ∈ blocks S, B ≠ [] := fun _ hB ↦ blocks_mem_ne_nil hB
    let c₀ := blockColor (blocks S)[0] (hne (blocks S)[0] (getElem_mem h0))
    ((sortedColorJobs P c₀).take (blocks S)[0].length).Perm (blocks S)[0] := by
  intro hne c₀
  have hmono : ∀ B ∈ blocks S, ∃ c', ∀ p ∈ B, p.color = c' :=
    fun _ hB ↦ blocks_mem_monochromatic hB
  have hp := prefix_filter_perm_take_sorted hsched hext 1 c₀
  have hsucc : colorPrefixCount (blocks S) 1 c₀ = (blocks S)[0].length := by
    have h1 := colorPrefixCount_succ_eq hne hmono h0 c₀
    simp only [colorPrefixCount, List.take_zero, List.flatten_nil, List.filter_nil,
      List.length_nil, zero_add] at h1
    rw [ite_eq_left_iff.mpr (fun hne' ↦ absurd rfl hne')] at h1
    exact h1
  have htake1 : ((blocks S).take 1).flatten = (blocks S)[0] := list_take_one_flatten (blocks S) h0
  have hfilt : (blocks S)[0].filter (fun p ↦ p.color = c₀) = (blocks S)[0] :=
    List.filter_eq_self.mpr (fun p hp ↦ decide_eq_true_iff.mpr
      (block_job_color_eq hne hmono h0 hp))
  rw [hsucc, htake1, hfilt] at hp
  exact hp

private lemma last_block_perm_drop {P : Finset (Job Bool)} {S : List (Job Bool)}
    (hsched : IsSchedule P S) (hext : BlocksOrderedExternallyInc (blocks S))
    {k : ℕ} (hk : k + 1 = (blocks S).length) :
    let hne : ∀ B ∈ blocks S, B ≠ [] := fun _ hB ↦ blocks_mem_ne_nil hB
    let c_last := blockColor (blocks S)[k] (hne (blocks S)[k] (getElem_mem (by omega)))
    ((sortedColorJobs P c_last).drop (colorPrefixCount (blocks S) k c_last)).Perm
      (blocks S)[k] := by
  intro hne c_last
  have hk_lt : k < (blocks S).length := by omega
  have hmono : ∀ B ∈ blocks S, ∃ c', ∀ p ∈ B, p.color = c' :=
    fun _ hB ↦ blocks_mem_monochromatic hB
  have hp := prefix_filter_perm_take_sorted hsched hext k c_last
  have hsplit : sortedColorJobs P c_last =
      (sortedColorJobs P c_last).take (colorPrefixCount (blocks S) k c_last) ++
        (sortedColorJobs P c_last).drop (colorPrefixCount (blocks S) k c_last) :=
    (List.take_append_drop _ _).symm
  have hS_flat : S = ((blocks S).take k).flatten ++ (blocks S)[k] := by
    have h1 := list_flatten_take_succ (blocks S) k hk_lt
    have h2 : (blocks S).take (k + 1) = blocks S := by rw [hk, List.take_length]
    rw [h2, blocks_flatten] at h1
    exact h1
  have hfilt : (blocks S)[k].filter (fun p ↦ p.color = c_last) = (blocks S)[k] :=
    List.filter_eq_self.mpr (fun p hp ↦ decide_eq_true_iff.mpr
      (block_job_color_eq hne hmono hk_lt hp))
  have hperm_all : (sortedColorJobs P c_last).Perm
      ((((blocks S).take k).flatten.filter (fun p ↦ p.color = c_last)) ++ (blocks S)[k]) := by
    refine (sortedColorJobs_perm_filter P c_last).trans ?_
    refine ((isSchedule_def P S ▸ hsched).symm.filter _).trans ?_
    have h3 : S.filter (fun p ↦ p.color = c_last) =
        (((blocks S).take k).flatten.filter (fun p ↦ p.color = c_last)) ++ (blocks S)[k] := by
      conv_lhs => rw [hS_flat]
      rw [List.filter_append, hfilt]
    rw [h3]
  rw [hsplit] at hperm_all
  exact (List.perm_append_left_iff _).mp (hp.append_right _ |>.symm.trans hperm_all)

private lemma blocksTempChange_take_succ {α : Type*} :
    ∀ (Bs : List (List (Job α))) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < Bs.length),
      blocksTempChange (Bs.take (r + 1)) =
        blocksTempChange (Bs.take r) + tempJunctionCost Bs[r - 1] Bs[r] +
          totalTempChange Bs[r]
  | [], _, _, hr2 => by simp at hr2
  | [_], _, _, hr2 => by simp at hr2; omega
  | _ :: _ :: _, 1, _, _ => by
    simp [blocksTempChange_cons_cons, blocksTempChange_singleton]
  | B₀ :: B₁ :: B₂ :: rest, r + 2, _, hr2 => by
    have ih := blocksTempChange_take_succ (B₁ :: B₂ :: rest) (r + 1) (by omega) (by simpa using hr2)
    simp only [List.take_succ_cons, blocksTempChange_cons_cons] at ih ⊢
    have hr1_lt : r + 1 < (B₁ :: B₂ :: rest).length := by simpa using hr2
    have hidx1 : (B₀ :: B₁ :: B₂ :: rest)[r + 2 - 1] =
        (B₁ :: B₂ :: rest)[r + 1 - 1]'(by omega) := by
      have : r + 2 - 1 = (r + 1 - 1) + 1 := by omega
      simp only [this, List.getElem_cons_succ]
    have hidx2 : (B₀ :: B₁ :: B₂ :: rest)[r + 2] =
        (B₁ :: B₂ :: rest)[r + 1]'hr1_lt := by
      simp only [List.getElem_cons_succ]
    rw [ih, hidx1, hidx2]
    ring

/-! ### Backward Completeness (`algorithm.tex`, line 42) -/

private theorem path_addWeight_eqRec_src {V : Type*} [Quiver V] (w : ∀ {i j : V}, (i ⟶ j) → ℝ)
    {v₁ v₂ v₃ : V} (h : v₁ = v₂) (p : Quiver.Path v₂ v₃) :
    (h ▸ p).addWeight w = p.addWeight w := by
  subst h; rfl

private theorem path_addWeight_eqRec_tgt {V : Type*} [Quiver V] (w : ∀ {i j : V}, (i ⟶ j) → ℝ)
    {v₁ v₂ v₃ : V} (h : v₃ = v₂) (p : Quiver.Path v₁ v₂) :
    (h ▸ p).addWeight w = p.addWeight w := by
  subst h; rfl

private theorem scheduleEdgeWeight_eqRec {P : Finset (Job Bool)} {kHat : ℕ}
    {u₁ u₂ v₁ v₂ : ScheduleGraphVertex (sortedColorJobs P false).length
      (sortedColorJobs P true).length kHat}
    (hu : u₁ = u₂) (hv : v₁ = v₂)
    (e : ScheduleGraphEdge (sortedColorJobs P false).length
      (sortedColorJobs P true).length kHat u₂ v₂) :
    scheduleEdgeWeight P kHat (hu ▸ hv ▸ e) = scheduleEdgeWeight P kHat e := by
  subst hu; subst hv; rfl

private lemma exists_card_prefix_walk_base {P : Finset (Job Bool)} {kHat : ℕ}
    {S : List (Job Bool)} (hsched : IsSchedule P S)
    (hsort : ∀ B ∈ blocks S, IsInternallySorted B)
    (hext : BlocksOrderedExternallyInc (blocks S))
    (hinner : ∀ (i : ℕ) (hi : i < (blocks S).length),
      1 ≤ i → i + 1 < (blocks S).length → IsInternallySortedInc (blocks S)[i])
    {m : ℕ} (hm : m < kHat - 1) (hlen : (blocks S).length = m + 3) :
    let hne : ∀ B ∈ blocks S, B ≠ [] := fun _ hB ↦ blocks_mem_ne_nil hB
    let cr := blockColor (blocks S)[1] (hne (blocks S)[1] (getElem_mem (by omega)))
    ∃ (_ : 0 < colorPrefixCount (blocks S) 2 false)
      (_ : 0 < colorPrefixCount (blocks S) 2 true)
      (ha_lt : colorPrefixCount (blocks S) 2 false - 1 < (sortedColorJobs P false).length)
      (hb_lt : colorPrefixCount (blocks S) 2 true - 1 < (sortedColorJobs P true).length)
      (p : Quiver.Path .source
        (.card ⟨0, Nat.zero_lt_of_lt hm⟩ cr
          ⟨colorPrefixCount (blocks S) 2 false - 1, ha_lt⟩
          ⟨colorPrefixCount (blocks S) 2 true - 1, hb_lt⟩)),
      p.addWeight (scheduleEdgeWeight P kHat) ≤ blocksTempChange ((blocks S).take 2) := by
  have hk1 : 0 < kHat - 1 := Nat.zero_lt_of_lt hm
  set Bs := blocks S
  have hBs_len : Bs.length = m + 3 := hlen
  have hne : ∀ B ∈ Bs, B ≠ [] := fun _ hB ↦ blocks_mem_ne_nil hB
  have hmono : ∀ B ∈ Bs, ∃ c', ∀ p ∈ B, p.color = c' := fun _ hB ↦ blocks_mem_monochromatic hB
  have hchain := blocks_isChain_color_ne S
  have hlenW := colorPrefixCount_length_eq hsched false
  have hlenB := colorPrefixCount_length_eq hsched true
  have h0_lt : 0 < Bs.length := by omega
  have h1_lt : 1 < Bs.length := by omega
  have hB0_ne : Bs[0] ≠ [] := hne Bs[0] (getElem_mem h0_lt)
  have hB1_ne : Bs[1] ≠ [] := hne Bs[1] (getElem_mem h1_lt)
  have hcol_ne : blockColor Bs[0] hB0_ne ≠ blockColor Bs[1] hB1_ne :=
    (List.isChain_iff_getElem.mp hchain) 0 h1_lt hB0_ne hB1_ne
  obtain ⟨h1_end, h1_succ, h1_head, _, h1_temp⟩ :=
    inner_block_endpoints hsched hext hinner (r := 1) le_rfl (by omega)
  have hperm0 := first_block_perm_take hsched hext h0_lt
  dsimp only at hperm0
  have htake2 : Bs.take 2 = [Bs[0], Bs[1]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem h1_lt, Option.toList_some]
    have htake1 : Bs.take 1 = [Bs[0]] := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        have hi0 : i = 0 := by simp at hi2; omega
        subst hi0
        simp
    rw [htake1, List.singleton_append]
  cases hc0 : blockColor Bs[0] hB0_ne
  · have hc1 : blockColor Bs[1] hB1_ne = true := by
      cases h : blockColor Bs[1] hB1_ne with
      | false => exact absurd (hc0.trans h.symm) hcol_ne
      | true => rfl
    have hcntW1 : colorPrefixCount Bs 1 false = Bs[0].length := by
      have h := colorPrefixCount_succ_eq hne hmono h0_lt false
      have h0 : colorPrefixCount Bs 0 false = 0 := by simp [colorPrefixCount]
      rw [h0, ite_eq_left_iff.mpr (fun hne' ↦ absurd hc0 hne')] at h
      simp only [Nat.zero_add] at h
      exact h
    have hcntB1 : colorPrefixCount Bs 1 true = 0 := by
      have h := colorPrefixCount_succ_eq hne hmono h0_lt true
      have h0 : colorPrefixCount Bs 0 true = 0 := by simp [colorPrefixCount]
      rw [h0, zero_add, ite_eq_right_iff.mpr (fun heq ↦ by rw [heq] at hc0; cases hc0)] at h
      exact h
    have hcntW2 : colorPrefixCount Bs 2 false = Bs[0].length := by
      have h := colorPrefixCount_succ_eq hne hmono h1_lt false
      rw [hcntW1, ite_eq_right_iff.mpr (fun heq ↦ by rw [heq] at hc1; cases hc1),
        add_zero] at h
      exact h
    have hcntB2 : colorPrefixCount Bs 2 true = Bs[1].length := by
      have h := colorPrefixCount_succ_eq hne hmono h1_lt true
      rw [hcntB1, zero_add, ite_eq_left_iff.mpr (fun hne' ↦ absurd hc1 hne')] at h
      exact h
    have hB0_pos : 0 < Bs[0].length := List.length_pos_of_ne_nil hB0_ne
    have hB1_pos : 0 < Bs[1].length := List.length_pos_of_ne_nil hB1_ne
    have hW_le : Bs[0].length ≤ (sortedColorJobs P false).length := by
      rw [← hlenW, ← hcntW2]; exact colorPrefixCount_mono hne hmono (by omega) le_rfl false
    have hB_le : Bs[1].length ≤ (sortedColorJobs P true).length := by
      rw [← hlenB, ← hcntB2]; exact colorPrefixCount_mono hne hmono (by omega) le_rfl true
    have ha : 0 < colorPrefixCount Bs 2 false := by omega
    have hb : 0 < colorPrefixCount Bs 2 true := by omega
    have ha_lt : colorPrefixCount Bs 2 false - 1 < (sortedColorJobs P false).length := by omega
    have hb_lt : colorPrefixCount Bs 2 true - 1 < (sortedColorJobs P true).length := by omega
    rw [hc0] at hperm0
    have h0_sub : Bs[0].length - 1 + 1 = (blocks S)[0].length := Nat.sub_add_cancel hB0_pos
    have hmin0 : blockMinTemp Bs[0] = (sortedColorJobs P false)[0].temp := by
      rw [← blockMinTemp_eq_of_perm hperm0, ← h0_sub, sortedColorJobs_take_minTemp (by omega)]
    have hmax0 : blockMaxTemp Bs[0] = (sortedColorJobs P false)[Bs[0].length - 1].temp := by
      conv_lhs =>
        rw [← blockMaxTemp_eq_of_perm hperm0, ← h0_sub, sortedColorJobs_take_maxTemp (by omega)]
    have hT0 : totalTempChange Bs[0] =
        (sortedColorJobs P false)[Bs[0].length - 1].temp -
          (sortedColorJobs P false)[0].temp := by
      rw [lemma_internal_ordering_block_a_eq hB0_ne (hsort Bs[0] (getElem_mem h0_lt)),
        hmax0, hmin0]
    have h1_head' : (Bs[1].head hB1_ne).temp = (sortedColorJobs P true)[0].temp := by
      have htmp : (Bs[1].head hB1_ne).temp =
          (sortedColorJobs P (blockColor Bs[1] hB1_ne))[colorPrefixCount Bs 1
            (blockColor Bs[1] hB1_ne)].temp := h1_head
      simp only [hc1, hcntB1] at htmp; exact htmp
    have h1_temp' : totalTempChange Bs[1] =
        (sortedColorJobs P true)[Bs[1].length - 1].temp -
          (sortedColorJobs P true)[0].temp := by
      have htmp : totalTempChange Bs[1] =
          (sortedColorJobs P (blockColor Bs[1] hB1_ne))[colorPrefixCount Bs 1
            (blockColor Bs[1] hB1_ne) + (Bs[1].length - 1)].temp -
            (sortedColorJobs P (blockColor Bs[1] hB1_ne))[colorPrefixCount Bs 1
              (blockColor Bs[1] hB1_ne)].temp := h1_temp
      simp only [hc1, hcntB1, zero_add] at htmp; exact htmp
    have hjunc : min |(sortedColorJobs P true)[0].temp - (sortedColorJobs P false)[0].temp|
        |(sortedColorJobs P true)[0].temp - (sortedColorJobs P false)[Bs[0].length - 1].temp| ≤
        tempJunctionCost Bs[0] Bs[1] := by
      rw [tempJunctionCost_eq_of_ne_nil hB0_ne hB1_ne, h1_head', ← hmin0, ← hmax0]
      rcases isInternallySorted_getLast_temp_mem hB0_ne (hsort Bs[0] (getElem_mem h0_lt)) with
        hgl | hgl
      · rw [hgl]; exact min_le_right _ _
      · rw [hgl]; exact min_le_left _ _
    have hB0_sub_lt : 0 + (Bs[0].length - 1) < (sortedColorJobs P false).length := by omega
    have hB1_sub_lt : 0 + (Bs[1].length - 1) < (sortedColorJobs P true).length := by omega
    let p₀ : Quiver.Path
        (V := ScheduleGraphVertex (sortedColorJobs P false).length
          (sortedColorJobs P true).length kHat)
        .source (.whiteEntry ⟨0 + (Bs[0].length - 1), hB0_sub_lt⟩) :=
      (Path.nil.cons (ScheduleGraphEdge.sourceToWhite (by omega))).comp
        (whiteEntryWalk 0 (Bs[0].length - 1) hB0_sub_lt)
    let p₁ : Quiver.Path
        (V := ScheduleGraphVertex (sortedColorJobs P false).length
          (sortedColorJobs P true).length kHat)
        (.whiteEntry ⟨0 + (Bs[0].length - 1), hB0_sub_lt⟩)
        (.card ⟨0, hk1⟩ true ⟨0 + (Bs[0].length - 1), hB0_sub_lt⟩
          ⟨0 + (Bs[1].length - 1), hB1_sub_lt⟩) :=
      (Path.nil.cons (ScheduleGraphEdge.whiteEntryToBlackCard hk1
        ⟨0 + (Bs[0].length - 1), hB0_sub_lt⟩ (by omega))).comp
          (blackCardWalk ⟨0, hk1⟩ ⟨0 + (Bs[0].length - 1), hB0_sub_lt⟩ 0
            (Bs[1].length - 1) hB1_sub_lt)
    have heq_v :
        (ScheduleGraphVertex.card ⟨0, hk1⟩ (blockColor Bs[1] hB1_ne)
          ⟨colorPrefixCount Bs 2 false - 1, ha_lt⟩
          ⟨colorPrefixCount Bs 2 true - 1, hb_lt⟩) =
        (ScheduleGraphVertex.card ⟨0, hk1⟩ true
          ⟨0 + (Bs[0].length - 1), hB0_sub_lt⟩ ⟨0 + (Bs[1].length - 1), hB1_sub_lt⟩) := by
      simp only [hc1]
      congr 1 <;> ext <;> simp [hcntW2, hcntB2]
    refine ⟨ha, hb, ha_lt, hb_lt, heq_v ▸ (p₀.comp p₁), ?_⟩
    have hw_cast : ((heq_v ▸ (p₀.comp p₁)).addWeight (scheduleEdgeWeight P kHat)) =
        (p₀.comp p₁).addWeight (scheduleEdgeWeight P kHat) :=
      path_addWeight_eqRec_tgt _ heq_v (p₀.comp p₁)
    rw [hw_cast, Path.addWeight_comp, htake2, blocksTempChange_cons_cons,
      blocksTempChange_singleton]
    have hw0 : p₀.addWeight (scheduleEdgeWeight P kHat) = totalTempChange Bs[0] := by
      simp [p₀, Path.addWeight_comp, Path.addWeight_cons, Path.addWeight_nil,
        whiteEntryWalk_addWeight, hT0]
    have hw1 : p₁.addWeight (scheduleEdgeWeight P kHat) ≤
        tempJunctionCost Bs[0] Bs[1] + totalTempChange Bs[1] := by
      simp only [p₁, Path.addWeight_comp, Path.addWeight_cons, Path.addWeight_nil,
        scheduleEdgeWeight_whiteEntryToBlackCard, blackCardWalk_addWeight, zero_add]
      linarith [hjunc, h1_temp']
    linarith
  · have hc1 : blockColor Bs[1] hB1_ne = false := by
      cases h : blockColor Bs[1] hB1_ne with
      | false => rfl
      | true => exact absurd (hc0.trans h.symm) hcol_ne
    have hcntW1 : colorPrefixCount Bs 1 false = 0 := by
      have h := colorPrefixCount_succ_eq hne hmono h0_lt false
      have h0 : colorPrefixCount Bs 0 false = 0 := by simp [colorPrefixCount]
      rw [h0, zero_add, ite_eq_right_iff.mpr (fun heq ↦ by rw [heq] at hc0; cases hc0)] at h
      exact h
    have hcntB1 : colorPrefixCount Bs 1 true = Bs[0].length := by
      have h := colorPrefixCount_succ_eq hne hmono h0_lt true
      have h0 : colorPrefixCount Bs 0 true = 0 := by simp [colorPrefixCount]
      rw [h0, ite_eq_left_iff.mpr (fun hne' ↦ absurd hc0 hne')] at h
      simp only [Nat.zero_add] at h
      exact h
    have hcntW2 : colorPrefixCount Bs 2 false = Bs[1].length := by
      have h := colorPrefixCount_succ_eq hne hmono h1_lt false
      rw [hcntW1, zero_add, ite_eq_left_iff.mpr (fun hne' ↦ absurd hc1 hne')] at h
      exact h
    have hcntB2 : colorPrefixCount Bs 2 true = Bs[0].length := by
      have h := colorPrefixCount_succ_eq hne hmono h1_lt true
      rw [hcntB1, ite_eq_right_iff.mpr (fun heq ↦ by rw [heq] at hc1; cases hc1),
        add_zero] at h
      exact h
    have hB0_pos : 0 < Bs[0].length := List.length_pos_of_ne_nil hB0_ne
    have hB1_pos : 0 < Bs[1].length := List.length_pos_of_ne_nil hB1_ne
    have hW_le : Bs[1].length ≤ (sortedColorJobs P false).length := by
      rw [← hlenW, ← hcntW2]; exact colorPrefixCount_mono hne hmono (by omega) le_rfl false
    have hB_le : Bs[0].length ≤ (sortedColorJobs P true).length := by
      rw [← hlenB, ← hcntB2]; exact colorPrefixCount_mono hne hmono (by omega) le_rfl true
    have ha : 0 < colorPrefixCount Bs 2 false := by omega
    have hb : 0 < colorPrefixCount Bs 2 true := by omega
    have ha_lt : colorPrefixCount Bs 2 false - 1 < (sortedColorJobs P false).length := by omega
    have hb_lt : colorPrefixCount Bs 2 true - 1 < (sortedColorJobs P true).length := by omega
    rw [hc0] at hperm0
    have h0_sub : Bs[0].length - 1 + 1 = (blocks S)[0].length := Nat.sub_add_cancel hB0_pos
    have hmin0 : blockMinTemp Bs[0] = (sortedColorJobs P true)[0].temp := by
      rw [← blockMinTemp_eq_of_perm hperm0, ← h0_sub, sortedColorJobs_take_minTemp (by omega)]
    have hmax0 : blockMaxTemp Bs[0] = (sortedColorJobs P true)[Bs[0].length - 1].temp := by
      conv_lhs =>
        rw [← blockMaxTemp_eq_of_perm hperm0, ← h0_sub, sortedColorJobs_take_maxTemp (by omega)]
    have hT0 : totalTempChange Bs[0] =
        (sortedColorJobs P true)[Bs[0].length - 1].temp -
          (sortedColorJobs P true)[0].temp := by
      rw [lemma_internal_ordering_block_a_eq hB0_ne (hsort Bs[0] (getElem_mem h0_lt)),
        hmax0, hmin0]
    have h1_head' : (Bs[1].head hB1_ne).temp = (sortedColorJobs P false)[0].temp := by
      have htmp : (Bs[1].head hB1_ne).temp =
          (sortedColorJobs P (blockColor Bs[1] hB1_ne))[colorPrefixCount Bs 1
            (blockColor Bs[1] hB1_ne)].temp := h1_head
      simp only [hc1, hcntW1] at htmp; exact htmp
    have h1_temp' : totalTempChange Bs[1] =
        (sortedColorJobs P false)[Bs[1].length - 1].temp -
          (sortedColorJobs P false)[0].temp := by
      have htmp : totalTempChange Bs[1] =
          (sortedColorJobs P (blockColor Bs[1] hB1_ne))[colorPrefixCount Bs 1
            (blockColor Bs[1] hB1_ne) + (Bs[1].length - 1)].temp -
            (sortedColorJobs P (blockColor Bs[1] hB1_ne))[colorPrefixCount Bs 1
              (blockColor Bs[1] hB1_ne)].temp := h1_temp
      simp only [hc1, hcntW1, zero_add] at htmp; exact htmp
    have hjunc : min |(sortedColorJobs P false)[0].temp - (sortedColorJobs P true)[0].temp|
        |(sortedColorJobs P false)[0].temp - (sortedColorJobs P true)[Bs[0].length - 1].temp| ≤
        tempJunctionCost Bs[0] Bs[1] := by
      rw [tempJunctionCost_eq_of_ne_nil hB0_ne hB1_ne, h1_head', ← hmin0, ← hmax0]
      rcases isInternallySorted_getLast_temp_mem hB0_ne (hsort Bs[0] (getElem_mem h0_lt)) with
        hgl | hgl
      · rw [hgl]; exact min_le_right _ _
      · rw [hgl]; exact min_le_left _ _
    have hB0_sub_lt : 0 + (Bs[0].length - 1) < (sortedColorJobs P true).length := by omega
    have hB1_sub_lt : 0 + (Bs[1].length - 1) < (sortedColorJobs P false).length := by omega
    let p₀ : Quiver.Path
        (V := ScheduleGraphVertex (sortedColorJobs P false).length
          (sortedColorJobs P true).length kHat)
        .source (.blackEntry ⟨0 + (Bs[0].length - 1), hB0_sub_lt⟩) :=
      (Path.nil.cons (ScheduleGraphEdge.sourceToBlack (by omega))).comp
        (blackEntryWalk 0 (Bs[0].length - 1) hB0_sub_lt)
    let p₁ : Quiver.Path
        (V := ScheduleGraphVertex (sortedColorJobs P false).length
          (sortedColorJobs P true).length kHat)
        (.blackEntry ⟨0 + (Bs[0].length - 1), hB0_sub_lt⟩)
        (.card ⟨0, hk1⟩ false ⟨0 + (Bs[1].length - 1), hB1_sub_lt⟩
          ⟨0 + (Bs[0].length - 1), hB0_sub_lt⟩) :=
      (Path.nil.cons (ScheduleGraphEdge.blackEntryToWhiteCard hk1
        ⟨0 + (Bs[0].length - 1), hB0_sub_lt⟩ (by omega))).comp
          (whiteCardWalk ⟨0, hk1⟩ 0 ⟨0 + (Bs[0].length - 1), hB0_sub_lt⟩
            (Bs[1].length - 1) hB1_sub_lt)
    have heq_v :
        (ScheduleGraphVertex.card ⟨0, hk1⟩ (blockColor Bs[1] hB1_ne)
          ⟨colorPrefixCount Bs 2 false - 1, ha_lt⟩
          ⟨colorPrefixCount Bs 2 true - 1, hb_lt⟩) =
        (ScheduleGraphVertex.card ⟨0, hk1⟩ false
          ⟨0 + (Bs[1].length - 1), hB1_sub_lt⟩ ⟨0 + (Bs[0].length - 1), hB0_sub_lt⟩) := by
      simp only [hc1]
      congr 1 <;> ext <;> simp [hcntW2, hcntB2]
    refine ⟨ha, hb, ha_lt, hb_lt, heq_v ▸ (p₀.comp p₁), ?_⟩
    have hw_cast : ((heq_v ▸ (p₀.comp p₁)).addWeight (scheduleEdgeWeight P kHat)) =
        (p₀.comp p₁).addWeight (scheduleEdgeWeight P kHat) :=
      path_addWeight_eqRec_tgt _ heq_v (p₀.comp p₁)
    rw [hw_cast, Path.addWeight_comp, htake2, blocksTempChange_cons_cons,
      blocksTempChange_singleton]
    have hw0 : p₀.addWeight (scheduleEdgeWeight P kHat) = totalTempChange Bs[0] := by
      simp [p₀, Path.addWeight_comp, Path.addWeight_cons, Path.addWeight_nil,
        blackEntryWalk_addWeight, hT0]
    have hw1 : p₁.addWeight (scheduleEdgeWeight P kHat) ≤
        tempJunctionCost Bs[0] Bs[1] + totalTempChange Bs[1] := by
      simp only [p₁, Path.addWeight_comp, Path.addWeight_cons, Path.addWeight_nil,
        scheduleEdgeWeight_blackEntryToWhiteCard, whiteCardWalk_addWeight, zero_add]
      linarith [hjunc, h1_temp']
    linarith

private lemma exists_card_prefix_walk_step {P : Finset (Job Bool)} {kHat : ℕ}
    {S : List (Job Bool)} (hsched : IsSchedule P S)
    (hext : BlocksOrderedExternallyInc (blocks S))
    (hinner : ∀ (i : ℕ) (hi : i < (blocks S).length),
      1 ≤ i → i + 1 < (blocks S).length → IsInternallySortedInc (blocks S)[i])
    {m : ℕ} (hm : m < kHat - 1) (hlen : (blocks S).length = m + 3)
    (r : ℕ) (hr1 : 1 ≤ r) (hrm : r + 1 ≤ m + 1)
    (ha_prev : 0 < colorPrefixCount (blocks S) (r + 1) false)
    (hb_prev : 0 < colorPrefixCount (blocks S) (r + 1) true)
    (ha_prev_lt : colorPrefixCount (blocks S) (r + 1) false - 1 < (sortedColorJobs P false).length)
    (hb_prev_lt : colorPrefixCount (blocks S) (r + 1) true - 1 < (sortedColorJobs P true).length)
    (p_prev : Quiver.Path .source
      (.card ⟨r - 1, by omega⟩
        (blockColor (blocks S)[r] (blocks_mem_ne_nil (getElem_mem (by omega))))
        ⟨colorPrefixCount (blocks S) (r + 1) false - 1, ha_prev_lt⟩
        ⟨colorPrefixCount (blocks S) (r + 1) true - 1, hb_prev_lt⟩))
    (hp_prev_w :
      p_prev.addWeight (scheduleEdgeWeight P kHat) ≤ blocksTempChange ((blocks S).take (r + 1))) :
    let hne : ∀ B ∈ blocks S, B ≠ [] := fun _ hB ↦ blocks_mem_ne_nil hB
    let cr1 := blockColor (blocks S)[r + 1] (hne (blocks S)[r + 1] (getElem_mem (by omega)))
    ∃ (_ : 0 < colorPrefixCount (blocks S) (r + 2) false)
      (_ : 0 < colorPrefixCount (blocks S) (r + 2) true)
      (ha_lt : colorPrefixCount (blocks S) (r + 2) false - 1 < (sortedColorJobs P false).length)
      (hb_lt : colorPrefixCount (blocks S) (r + 2) true - 1 < (sortedColorJobs P true).length)
      (p : Quiver.Path .source
        (.card ⟨r, by omega⟩ cr1
          ⟨colorPrefixCount (blocks S) (r + 2) false - 1, ha_lt⟩
          ⟨colorPrefixCount (blocks S) (r + 2) true - 1, hb_lt⟩)),
      p.addWeight (scheduleEdgeWeight P kHat) ≤ blocksTempChange ((blocks S).take (r + 2)) := by
  set Bs := blocks S
  have hBs_len : Bs.length = m + 3 := hlen
  have hne : ∀ B ∈ Bs, B ≠ [] := fun _ hB ↦ blocks_mem_ne_nil hB
  have hmono : ∀ B ∈ Bs, ∃ c', ∀ p ∈ B, p.color = c' := fun _ hB ↦ blocks_mem_monochromatic hB
  have hchain := blocks_isChain_color_ne S
  have hlenW := colorPrefixCount_length_eq hsched false
  have hlenB := colorPrefixCount_length_eq hsched true
  have hr_lt : r < Bs.length := by omega
  have hr1_lt : r + 1 < Bs.length := by omega
  have hBr_ne : Bs[r] ≠ [] := hne Bs[r] (getElem_mem hr_lt)
  have hBr1_ne : Bs[r + 1] ≠ [] := hne Bs[r + 1] (getElem_mem hr1_lt)
  have hcol_ne : blockColor Bs[r] hBr_ne ≠ blockColor Bs[r + 1] hBr1_ne :=
    (List.isChain_iff_getElem.mp hchain) r hr1_lt hBr_ne hBr1_ne
  obtain ⟨_, hr_succ, _, hr_last, _⟩ :=
    inner_block_endpoints hsched hext hinner (r := r) (by omega) hr1_lt
  change colorPrefixCount Bs (r + 1) (blockColor Bs[r] hBr_ne) =
    colorPrefixCount Bs r (blockColor Bs[r] hBr_ne) + Bs[r].length at hr_succ
  obtain ⟨hr1_end, hr1_succ, hr1_head, _, hr1_temp⟩ :=
    inner_block_endpoints hsched hext hinner (r := r + 1) (by omega) (by omega)
  have hBr_pos : 0 < Bs[r].length := List.length_pos_of_ne_nil hBr_ne
  have hBr1_pos : 0 < Bs[r + 1].length := List.length_pos_of_ne_nil hBr1_ne
  cases hcr : blockColor Bs[r] hBr_ne
  · have hcr1 : blockColor Bs[r + 1] hBr1_ne = true := by
      cases h : blockColor Bs[r + 1] hBr1_ne <;> simp_all
    have hcntW : colorPrefixCount Bs (r + 2) false = colorPrefixCount Bs (r + 1) false := by
      have h := colorPrefixCount_succ_eq hne hmono hr1_lt false
      rw [ite_eq_right_iff.mpr (fun heq ↦ by rw [heq] at hcr1; cases hcr1), add_zero] at h
      exact h
    have hcntB : colorPrefixCount Bs (r + 2) true =
        colorPrefixCount Bs (r + 1) true + Bs[r + 1].length := by
      have h := colorPrefixCount_succ_eq hne hmono hr1_lt true
      rw [ite_eq_left_iff.mpr (fun hne' ↦ absurd hcr1 hne')] at h
      exact h
    have hB_le : colorPrefixCount Bs (r + 2) true ≤ (sortedColorJobs P true).length := by
      rw [← hlenB]; exact colorPrefixCount_mono hne hmono (by omega) le_rfl true
    have ha : 0 < colorPrefixCount Bs (r + 2) false := by omega
    have hb : 0 < colorPrefixCount Bs (r + 2) true := by omega
    have ha_lt : colorPrefixCount Bs (r + 2) false - 1 <
        (sortedColorJobs P false).length := by omega
    have hb_lt : colorPrefixCount Bs (r + 2) true - 1 <
        (sortedColorJobs P true).length := by omega
    have hr_succ' : colorPrefixCount Bs (r + 1) false =
        colorPrefixCount Bs r false + Bs[r].length := by
      have htmp := hr_succ; simp only [hcr] at htmp; exact htmp
    simp only at hr1_end hr1_succ hr1_head hr1_temp
    set a := colorPrefixCount Bs (r + 1) false - 1
    set b₀ := colorPrefixCount Bs (r + 1) true
    have ha_idx : colorPrefixCount Bs r false + (Bs[r].length - 1) = a := by omega
    have hb₀_sub : b₀ - 1 + 1 = b₀ := Nat.sub_add_cancel hb_prev
    have hb₀_lt : b₀ < (sortedColorJobs P true).length := by omega
    have hr_sub : (r - 1) + 1 = r := by omega
    have hr_sub_lt : r - 1 < kHat - 1 := by omega
    have hr_layer : (r - 1) + 1 < kHat - 1 := by omega
    have hr_lt_k : r < kHat - 1 := by omega
    have hb_end : b₀ + (Bs[r + 1].length - 1) = colorPrefixCount Bs (r + 2) true - 1 := by
      omega
    let e_raw : ScheduleGraphEdge (sortedColorJobs P false).length
        (sortedColorJobs P true).length kHat
        (.card ⟨r - 1, hr_sub_lt⟩ false ⟨a, ha_prev_lt⟩ ⟨b₀ - 1, by omega⟩)
        (.card ⟨(r - 1) + 1, hr_layer⟩ true ⟨a, ha_prev_lt⟩
          ⟨(b₀ - 1) + 1, hb₀_sub.symm ▸ hb₀_lt⟩) :=
      .whiteCardToBlackCard (r - 1) hr_layer ⟨a, ha_prev_lt⟩ (b₀ - 1)
        (hb₀_sub.symm ▸ hb₀_lt)
    have hv₁ :
        (ScheduleGraphVertex.card (N₀ := (sortedColorJobs P false).length)
          (N₁ := (sortedColorJobs P true).length) (kHat := kHat)
          ⟨r - 1, hr_sub_lt⟩ false ⟨a, ha_prev_lt⟩ ⟨b₀ - 1, by omega⟩) =
        .card ⟨r - 1, hr_sub_lt⟩ (blockColor Bs[r] hBr_ne)
          ⟨a, ha_prev_lt⟩ ⟨b₀ - 1, hb_prev_lt⟩ := by
      simp only [hcr]
    have hv₂ :
        (ScheduleGraphVertex.card (N₀ := (sortedColorJobs P false).length)
          (N₁ := (sortedColorJobs P true).length) (kHat := kHat)
          ⟨(r - 1) + 1, hr_layer⟩ true ⟨a, ha_prev_lt⟩
          ⟨(b₀ - 1) + 1, hb₀_sub.symm ▸ hb₀_lt⟩) =
        .card ⟨r, hr_lt_k⟩ true ⟨a, ha_prev_lt⟩ ⟨b₀, hb₀_lt⟩ := by
      congr 1
      · ext; exact hr_sub
      · ext; exact hb₀_sub
    let hstep_edge : ScheduleGraphEdge (sortedColorJobs P false).length
        (sortedColorJobs P true).length kHat
        (ScheduleGraphVertex.card ⟨r - 1, hr_sub_lt⟩ (blockColor Bs[r] hBr_ne)
          ⟨a, ha_prev_lt⟩ ⟨b₀ - 1, hb_prev_lt⟩)
        (ScheduleGraphVertex.card ⟨r, hr_lt_k⟩ true
          ⟨a, ha_prev_lt⟩ ⟨b₀, hb₀_lt⟩) := hv₁ ▸ hv₂ ▸ e_raw
    let p_step : Quiver.Path
        (ScheduleGraphVertex.card ⟨r - 1, hr_sub_lt⟩ (blockColor Bs[r] hBr_ne)
          ⟨a, ha_prev_lt⟩ ⟨b₀ - 1, hb_prev_lt⟩)
        (ScheduleGraphVertex.card ⟨r, hr_lt_k⟩ true ⟨a, ha_prev_lt⟩
          ⟨b₀ + (Bs[r + 1].length - 1), hb_end ▸ hb_lt⟩) :=
      (Path.nil.cons hstep_edge).comp
        (blackCardWalk ⟨r, hr_lt_k⟩ ⟨a, ha_prev_lt⟩ b₀
          (Bs[r + 1].length - 1) (hb_end ▸ hb_lt))
    have hr_last' : (Bs[r].getLast hBr_ne).temp = (sortedColorJobs P false)[a].temp := by
      have htmp : (Bs[r].getLast hBr_ne).temp =
          (sortedColorJobs P (blockColor Bs[r] hBr_ne))[colorPrefixCount Bs r
            (blockColor Bs[r] hBr_ne) + (Bs[r].length - 1)].temp := hr_last
      simp only [hcr, ha_idx] at htmp; exact htmp
    have hr1_head' : (Bs[r + 1].head hBr1_ne).temp = (sortedColorJobs P true)[b₀].temp := by
      have htmp : (Bs[r + 1].head hBr1_ne).temp =
          (sortedColorJobs P (blockColor Bs[r + 1] hBr1_ne))[colorPrefixCount Bs (r + 1)
            (blockColor Bs[r + 1] hBr1_ne)].temp := hr1_head
      simp only [hcr1] at htmp; exact htmp
    have hw_edge : scheduleEdgeWeight P kHat hstep_edge =
        tempJunctionCost Bs[r] Bs[r + 1] := by
      rw [scheduleEdgeWeight_eqRec hv₁.symm hv₂.symm e_raw,
        tempJunctionCost_eq_of_ne_nil hBr_ne hBr1_ne, hr_last', hr1_head']
      simp only [e_raw, scheduleEdgeWeight_whiteCardToBlackCard, hb₀_sub]
    have hr1_temp' : totalTempChange Bs[r + 1] =
        (sortedColorJobs P true)[b₀ + (Bs[r + 1].length - 1)].temp -
          (sortedColorJobs P true)[b₀].temp := by
      have htmp : totalTempChange Bs[r + 1] =
          (sortedColorJobs P (blockColor Bs[r + 1] hBr1_ne))[colorPrefixCount Bs (r + 1)
            (blockColor Bs[r + 1] hBr1_ne) + (Bs[r + 1].length - 1)].temp -
            (sortedColorJobs P (blockColor Bs[r + 1] hBr1_ne))[colorPrefixCount Bs (r + 1)
              (blockColor Bs[r + 1] hBr1_ne)].temp := hr1_temp
      simp only [hcr1] at htmp; exact htmp
    have hw_step : p_step.addWeight (scheduleEdgeWeight P kHat) =
        tempJunctionCost Bs[r] Bs[r + 1] + totalTempChange Bs[r + 1] := by
      simp only [p_step, Path.addWeight_comp, Path.addWeight_cons, Path.addWeight_nil,
        zero_add, hw_edge, blackCardWalk_addWeight, hr1_temp']
    have heq_v :
        (ScheduleGraphVertex.card ⟨r, hr_lt_k⟩ (blockColor Bs[r + 1] hBr1_ne)
          ⟨colorPrefixCount Bs (r + 2) false - 1, ha_lt⟩
          ⟨colorPrefixCount Bs (r + 2) true - 1, hb_lt⟩) =
        (ScheduleGraphVertex.card ⟨r, hr_lt_k⟩ true ⟨a, ha_prev_lt⟩
          ⟨b₀ + (Bs[r + 1].length - 1), hb_end ▸ hb_lt⟩) := by
      simp only [hcr1]
      congr 1
      · ext; simp [a, hcntW]
      · ext; exact hb_end.symm
    refine ⟨ha, hb, ha_lt, hb_lt, heq_v ▸ (p_prev.comp p_step), ?_⟩
    have hw_cast : ((heq_v ▸ (p_prev.comp p_step)).addWeight (scheduleEdgeWeight P kHat)) =
        (p_prev.comp p_step).addWeight (scheduleEdgeWeight P kHat) :=
      path_addWeight_eqRec_tgt _ heq_v (p_prev.comp p_step)
    rw [hw_cast, Path.addWeight_comp, blocksTempChange_take_succ Bs (r + 1) (by omega) hr1_lt]
    simp only [Nat.add_sub_cancel]
    linarith [hp_prev_w, hw_step]
  · have hcr1 : blockColor Bs[r + 1] hBr1_ne = false := by
      cases h : blockColor Bs[r + 1] hBr1_ne with
      | false => rfl
      | true => exact absurd (hcr.trans h.symm) hcol_ne
    have hcntW : colorPrefixCount Bs (r + 2) false =
        colorPrefixCount Bs (r + 1) false + Bs[r + 1].length := by
      have h := colorPrefixCount_succ_eq hne hmono hr1_lt false
      rw [ite_eq_left_iff.mpr (fun hne' ↦ absurd hcr1 hne')] at h
      exact h
    have hcntB : colorPrefixCount Bs (r + 2) true = colorPrefixCount Bs (r + 1) true := by
      have h := colorPrefixCount_succ_eq hne hmono hr1_lt true
      rw [ite_eq_right_iff.mpr (fun heq ↦ by rw [heq] at hcr1; cases hcr1), add_zero] at h
      exact h
    have hW_le : colorPrefixCount Bs (r + 2) false ≤ (sortedColorJobs P false).length := by
      rw [← hlenW]; exact colorPrefixCount_mono hne hmono (by omega) le_rfl false
    have ha : 0 < colorPrefixCount Bs (r + 2) false := by omega
    have hb : 0 < colorPrefixCount Bs (r + 2) true := by omega
    have ha_lt : colorPrefixCount Bs (r + 2) false - 1 <
        (sortedColorJobs P false).length := by omega
    have hb_lt : colorPrefixCount Bs (r + 2) true - 1 <
        (sortedColorJobs P true).length := by omega
    have hr_succ' : colorPrefixCount Bs (r + 1) true =
        colorPrefixCount Bs r true + Bs[r].length := by
      have htmp := hr_succ; simp only [hcr] at htmp; exact htmp
    simp only at hr1_end hr1_succ hr1_head hr1_temp
    set a₀ := colorPrefixCount Bs (r + 1) false
    set b := colorPrefixCount Bs (r + 1) true - 1
    have hb_idx : colorPrefixCount Bs r true + (Bs[r].length - 1) = b := by omega
    have ha₀_sub : a₀ - 1 + 1 = a₀ := Nat.sub_add_cancel ha_prev
    have ha₀_lt : a₀ < (sortedColorJobs P false).length := by omega
    have hr_sub : (r - 1) + 1 = r := by omega
    have hr_sub_lt : r - 1 < kHat - 1 := by omega
    have hr_layer : (r - 1) + 1 < kHat - 1 := by omega
    have hr_lt_k : r < kHat - 1 := by omega
    have ha_end : a₀ + (Bs[r + 1].length - 1) = colorPrefixCount Bs (r + 2) false - 1 := by
      omega
    let e_raw : ScheduleGraphEdge (sortedColorJobs P false).length
        (sortedColorJobs P true).length kHat
        (.card ⟨r - 1, hr_sub_lt⟩ true ⟨a₀ - 1, by omega⟩ ⟨b, hb_prev_lt⟩)
        (.card ⟨(r - 1) + 1, hr_layer⟩ false
          ⟨(a₀ - 1) + 1, ha₀_sub.symm ▸ ha₀_lt⟩ ⟨b, hb_prev_lt⟩) :=
      .blackCardToWhiteCard (r - 1) hr_layer (a₀ - 1) (ha₀_sub.symm ▸ ha₀_lt)
        ⟨b, hb_prev_lt⟩
    have hv₁ :
        (ScheduleGraphVertex.card (N₀ := (sortedColorJobs P false).length)
          (N₁ := (sortedColorJobs P true).length) (kHat := kHat)
          ⟨r - 1, hr_sub_lt⟩ true ⟨a₀ - 1, by omega⟩ ⟨b, hb_prev_lt⟩) =
        .card ⟨r - 1, hr_sub_lt⟩ (blockColor Bs[r] hBr_ne)
          ⟨a₀ - 1, ha_prev_lt⟩ ⟨b, hb_prev_lt⟩ := by
      simp only [hcr]
    have hv₂ :
        (ScheduleGraphVertex.card (N₀ := (sortedColorJobs P false).length)
          (N₁ := (sortedColorJobs P true).length) (kHat := kHat)
          ⟨(r - 1) + 1, hr_layer⟩ false
          ⟨(a₀ - 1) + 1, ha₀_sub.symm ▸ ha₀_lt⟩ ⟨b, hb_prev_lt⟩) =
        .card ⟨r, hr_lt_k⟩ false ⟨a₀, ha₀_lt⟩ ⟨b, hb_prev_lt⟩ := by
      congr 1
      · ext; exact hr_sub
      · ext; exact ha₀_sub
    let hstep_edge : ScheduleGraphEdge (sortedColorJobs P false).length
        (sortedColorJobs P true).length kHat
        (ScheduleGraphVertex.card ⟨r - 1, hr_sub_lt⟩ (blockColor Bs[r] hBr_ne)
          ⟨a₀ - 1, ha_prev_lt⟩ ⟨b, hb_prev_lt⟩)
        (ScheduleGraphVertex.card ⟨r, hr_lt_k⟩ false
          ⟨a₀, ha₀_lt⟩ ⟨b, hb_prev_lt⟩) := hv₁ ▸ hv₂ ▸ e_raw
    let p_step : Quiver.Path
        (ScheduleGraphVertex.card ⟨r - 1, hr_sub_lt⟩ (blockColor Bs[r] hBr_ne)
          ⟨a₀ - 1, ha_prev_lt⟩ ⟨b, hb_prev_lt⟩)
        (ScheduleGraphVertex.card ⟨r, hr_lt_k⟩ false
          ⟨a₀ + (Bs[r + 1].length - 1), ha_end ▸ ha_lt⟩ ⟨b, hb_prev_lt⟩) :=
      (Path.nil.cons hstep_edge).comp
        (whiteCardWalk ⟨r, hr_lt_k⟩ a₀ ⟨b, hb_prev_lt⟩
          (Bs[r + 1].length - 1) (ha_end ▸ ha_lt))
    have hr_last' : (Bs[r].getLast hBr_ne).temp = (sortedColorJobs P true)[b].temp := by
      have htmp : (Bs[r].getLast hBr_ne).temp =
          (sortedColorJobs P (blockColor Bs[r] hBr_ne))[colorPrefixCount Bs r
            (blockColor Bs[r] hBr_ne) + (Bs[r].length - 1)].temp := hr_last
      simp only [hcr, hb_idx] at htmp; exact htmp
    have hr1_head' : (Bs[r + 1].head hBr1_ne).temp = (sortedColorJobs P false)[a₀].temp := by
      have htmp : (Bs[r + 1].head hBr1_ne).temp =
          (sortedColorJobs P (blockColor Bs[r + 1] hBr1_ne))[colorPrefixCount Bs (r + 1)
            (blockColor Bs[r + 1] hBr1_ne)].temp := hr1_head
      simp only [hcr1] at htmp; exact htmp
    have hw_edge : scheduleEdgeWeight P kHat hstep_edge =
        tempJunctionCost Bs[r] Bs[r + 1] := by
      rw [scheduleEdgeWeight_eqRec hv₁.symm hv₂.symm e_raw,
        tempJunctionCost_eq_of_ne_nil hBr_ne hBr1_ne, hr_last', hr1_head']
      simp only [e_raw, scheduleEdgeWeight_blackCardToWhiteCard, ha₀_sub]
    have hr1_temp' : totalTempChange Bs[r + 1] =
        (sortedColorJobs P false)[a₀ + (Bs[r + 1].length - 1)].temp -
          (sortedColorJobs P false)[a₀].temp := by
      have htmp : totalTempChange Bs[r + 1] =
          (sortedColorJobs P (blockColor Bs[r + 1] hBr1_ne))[colorPrefixCount Bs (r + 1)
            (blockColor Bs[r + 1] hBr1_ne) + (Bs[r + 1].length - 1)].temp -
            (sortedColorJobs P (blockColor Bs[r + 1] hBr1_ne))[colorPrefixCount Bs (r + 1)
              (blockColor Bs[r + 1] hBr1_ne)].temp := hr1_temp
      simp only [hcr1] at htmp; exact htmp
    have hw_step : p_step.addWeight (scheduleEdgeWeight P kHat) =
        tempJunctionCost Bs[r] Bs[r + 1] + totalTempChange Bs[r + 1] := by
      simp only [p_step, Path.addWeight_comp, Path.addWeight_cons, Path.addWeight_nil,
        zero_add, hw_edge, whiteCardWalk_addWeight, hr1_temp']
    have heq_v :
        (ScheduleGraphVertex.card ⟨r, hr_lt_k⟩ (blockColor Bs[r + 1] hBr1_ne)
          ⟨colorPrefixCount Bs (r + 2) false - 1, ha_lt⟩
          ⟨colorPrefixCount Bs (r + 2) true - 1, hb_lt⟩) =
        (ScheduleGraphVertex.card ⟨r, hr_lt_k⟩ false
          ⟨a₀ + (Bs[r + 1].length - 1), ha_end ▸ ha_lt⟩ ⟨b, hb_prev_lt⟩) := by
      simp only [hcr1]
      congr 1
      · ext; exact ha_end.symm
      · ext; simp [b, hcntB]
    refine ⟨ha, hb, ha_lt, hb_lt, heq_v ▸ (p_prev.comp p_step), ?_⟩
    have hw_cast : ((heq_v ▸ (p_prev.comp p_step)).addWeight (scheduleEdgeWeight P kHat)) =
        (p_prev.comp p_step).addWeight (scheduleEdgeWeight P kHat) :=
      path_addWeight_eqRec_tgt _ heq_v (p_prev.comp p_step)
    rw [hw_cast, Path.addWeight_comp, blocksTempChange_take_succ Bs (r + 1) (by omega) hr1_lt]
    simp only [Nat.add_sub_cancel]
    linarith [hp_prev_w, hw_step]

private lemma exists_card_prefix_walk {P : Finset (Job Bool)} {kHat : ℕ}
    {S : List (Job Bool)} (hsched : IsSchedule P S)
    (hsort : ∀ B ∈ blocks S, IsInternallySorted B)
    (hext : BlocksOrderedExternallyInc (blocks S))
    (hinner : ∀ (i : ℕ) (hi : i < (blocks S).length),
      1 ≤ i → i + 1 < (blocks S).length → IsInternallySortedInc (blocks S)[i])
    {m : ℕ} (hm : m < kHat - 1) (hlen : (blocks S).length = m + 3) :
    ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m + 1),
      let hne : ∀ B ∈ blocks S, B ≠ [] := fun _ hB ↦ blocks_mem_ne_nil hB
      let cr := blockColor (blocks S)[r] (hne (blocks S)[r] (getElem_mem (by omega)))
      ∃ (_ : 0 < colorPrefixCount (blocks S) (r + 1) false)
        (_ : 0 < colorPrefixCount (blocks S) (r + 1) true)
        (ha_lt : colorPrefixCount (blocks S) (r + 1) false - 1 < (sortedColorJobs P false).length)
        (hb_lt : colorPrefixCount (blocks S) (r + 1) true - 1 < (sortedColorJobs P true).length)
        (p : Quiver.Path .source
          (.card ⟨r - 1, by omega⟩ cr
            ⟨colorPrefixCount (blocks S) (r + 1) false - 1, ha_lt⟩
            ⟨colorPrefixCount (blocks S) (r + 1) true - 1, hb_lt⟩)),
        p.addWeight (scheduleEdgeWeight P kHat) ≤ blocksTempChange ((blocks S).take (r + 1)) := by
  intro r hr1 hrm
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le hr1 with hr_one | hr_gt
    · have hr0 : r = 0 := by omega
      subst hr0
      exact exists_card_prefix_walk_base hsched hsort hext hinner hm hlen
    · obtain ⟨ha_prev, hb_prev, ha_prev_lt, hb_prev_lt, p_prev, hp_prev_w⟩ :=
        ih (by omega) (by omega)
      exact exists_card_prefix_walk_step hsched hext hinner hm hlen r (by omega) hrm
        ha_prev hb_prev ha_prev_lt hb_prev_lt p_prev hp_prev_w

/-- **Backward completeness of the layered shortest-path graph** (`algorithm.tex`, line 42):
every canonical schedule `S` (`theorem_main`) with `(blocks S).length = m + 3`
(`totalColorChange S = m + 2 ≥ 2`, `m + 2 ≤ kHat`) corresponds to a directed walk
`p : Quiver.Path .source (.layerSink ⟨m, hm⟩)` whose weight is at most `totalTempChange S`. -/
theorem exists_path_of_canonical_schedule {P : Finset (Job Bool)} {kHat : ℕ}
    {S : List (Job Bool)} (hsched : IsSchedule P S)
    (hsort : ∀ B ∈ blocks S, IsInternallySorted B)
    (hext : BlocksOrderedExternallyInc (blocks S))
    (hinner : ∀ (i : ℕ) (hi : i < (blocks S).length),
      1 ≤ i → i + 1 < (blocks S).length → IsInternallySortedInc (blocks S)[i])
    {m : ℕ} (hm : m < kHat - 1) (hlen : (blocks S).length = m + 3) :
    ∃ p : Quiver.Path .source (.layerSink ⟨m, hm⟩),
      p.addWeight (scheduleEdgeWeight P kHat) ≤ totalTempChange S := by
  have hne : ∀ B ∈ blocks S, B ≠ [] := fun _ hB ↦ blocks_mem_ne_nil hB
  have hmono : ∀ B ∈ blocks S, ∃ c', ∀ p ∈ B, p.color = c' :=
    fun _ hB ↦ blocks_mem_monochromatic hB
  have hchain := blocks_isChain_color_ne S
  have hlenW : colorPrefixCount (blocks S) (m + 3) false = (sortedColorJobs P false).length := by
    have h1 := colorPrefixCount_length_eq hsched false
    rwa [hlen] at h1
  have hlenB : colorPrefixCount (blocks S) (m + 3) true = (sortedColorJobs P true).length := by
    have h1 := colorPrefixCount_length_eq hsched true
    rwa [hlen] at h1
  obtain ⟨ha, hb, ha_lt, hb_lt, p_mid, hp_mid_w⟩ :=
    exists_card_prefix_walk hsched hsort hext hinner hm hlen (m + 1) (by omega) le_rfl
  have hm1_lt : m + 1 < (blocks S).length := by omega
  have hm2_lt : m + 2 < (blocks S).length := by omega
  have hBm1_ne : (blocks S)[m + 1] ≠ [] := hne (blocks S)[m + 1] (getElem_mem hm1_lt)
  have hBm2_ne : (blocks S)[m + 2] ≠ [] := hne (blocks S)[m + 2] (getElem_mem hm2_lt)
  have hcol_ne : blockColor (blocks S)[m + 1] hBm1_ne ≠ blockColor (blocks S)[m + 2] hBm2_ne :=
    (List.isChain_iff_getElem.mp hchain) (m + 1) hm2_lt hBm1_ne hBm2_ne
  obtain ⟨_, hm1_succ, _, hm1_last, _⟩ :=
    inner_block_endpoints hsched hext hinner (r := m + 1) (by omega) hm2_lt
  have hBm2_perm := last_block_perm_drop hsched hext (k := m + 2) (by omega)
  have htotal_eq : totalTempChange S =
      blocksTempChange ((blocks S).take (m + 2)) +
        tempJunctionCost (blocks S)[m + 1] (blocks S)[m + 2] +
        totalTempChange (blocks S)[m + 2] := by
    conv_lhs => rw [← blocks_flatten S, totalTempChange_flatten_eq_blocksTempChange (blocks S) hne]
    have h1 := blocksTempChange_take_succ (blocks S) (m + 2) (by omega) hm2_lt
    have htake_all : (blocks S).take (m + 3) = blocks S := by rw [← hlen, List.take_length]
    rwa [htake_all] at h1
  cases hcm1 : blockColor (blocks S)[m + 1] hBm1_ne
  · have hcm2 : blockColor (blocks S)[m + 2] hBm2_ne = true := by
      cases h : blockColor (blocks S)[m + 2] hBm2_ne <;> simp_all
    have hcntW_all : colorPrefixCount (blocks S) (m + 2) false =
        (sortedColorJobs P false).length := by
      rw [← hlenW]
      have hsucc := colorPrefixCount_succ_eq hne hmono hm2_lt false
      rw [ite_eq_right_iff.mpr (fun heq ↦ by rw [heq] at hcm2; cases hcm2), add_zero] at hsucc
      exact hsucc.symm
    have hcntB_all : colorPrefixCount (blocks S) (m + 2) true + (blocks S)[m + 2].length =
        (sortedColorJobs P true).length := by
      rw [← hlenB]
      have hsucc := colorPrefixCount_succ_eq hne hmono hm2_lt true
      rw [ite_eq_left_iff.mpr (fun hne' ↦ absurd hcm2 hne')] at hsucc
      exact hsucc.symm
    have hBm1_pos : 0 < (blocks S)[m + 1].length := List.length_pos_of_ne_nil hBm1_ne
    have hBm2_pos : 0 < (blocks S)[m + 2].length := List.length_pos_of_ne_nil hBm2_ne
    have hB_pos : 0 < (sortedColorJobs P true).length := by omega
    set j₀ := colorPrefixCount (blocks S) (m + 2) true
    have hj₀_lt : j₀ < (sortedColorJobs P true).length := by omega
    have hj₀_sub : j₀ - 1 + 1 = j₀ := Nat.sub_add_cancel hb
    have hm1_succ' : colorPrefixCount (blocks S) (m + 2) false =
        colorPrefixCount (blocks S) (m + 1) false + (blocks S)[m + 1].length := by
      have htmp := hm1_succ
      simp only [hcm1] at htmp
      exact htmp
    have hm1_idx : colorPrefixCount (blocks S) (m + 1) false + ((blocks S)[m + 1].length - 1) =
        (sortedColorJobs P false).length - 1 := by omega
    have hm1_last' : ((blocks S)[m + 1].getLast hBm1_ne).temp =
        (sortedColorJobs P false)[(sortedColorJobs P false).length - 1].temp := by
      simp only [hcm1] at hm1_last
      rw [hm1_last]
      congr 2
    dsimp only at hBm2_perm
    rw [hcm2] at hBm2_perm
    have hmin2 : blockMinTemp (blocks S)[m + 2] = (sortedColorJobs P true)[j₀].temp := by
      rw [← blockMinTemp_eq_of_perm hBm2_perm, sortedColorJobs_drop_minTemp hj₀_lt]
    have hmax2 : blockMaxTemp (blocks S)[m + 2] =
        (sortedColorJobs P true)[(sortedColorJobs P true).length - 1].temp := by
      rw [← blockMaxTemp_eq_of_perm hBm2_perm, sortedColorJobs_drop_maxTemp hj₀_lt]
    have hT2 : totalTempChange (blocks S)[m + 2] =
        (sortedColorJobs P true)[(sortedColorJobs P true).length - 1].temp -
          (sortedColorJobs P true)[j₀].temp := by
      rw [lemma_internal_ordering_block_a_eq hBm2_ne (hsort (blocks S)[m + 2] (getElem_mem hm2_lt)),
        hmax2, hmin2]
    have hjunc2 :
        min |(sortedColorJobs P true)[j₀].temp -
              (sortedColorJobs P false)[(sortedColorJobs P false).length - 1].temp|
            |(sortedColorJobs P true)[(sortedColorJobs P true).length - 1].temp -
              (sortedColorJobs P false)[(sortedColorJobs P false).length - 1].temp| ≤
          tempJunctionCost (blocks S)[m + 1] (blocks S)[m + 2] := by
      rw [tempJunctionCost_eq_of_ne_nil hBm1_ne hBm2_ne, hm1_last', ← hmin2, ← hmax2]
      rcases isInternallySorted_head_temp_mem hBm2_ne
        (hsort (blocks S)[m + 2] (getElem_mem hm2_lt)) with hh | hh
      · rw [hh]; exact min_le_left _ _
      · rw [hh]; exact min_le_right _ _
    have hsrc_v :
        (ScheduleGraphVertex.card ⟨(m + 1) - 1, by omega⟩ (blockColor (blocks S)[m + 1] hBm1_ne)
          ⟨colorPrefixCount (blocks S) (m + 2) false - 1, ha_lt⟩
          ⟨colorPrefixCount (blocks S) (m + 2) true - 1, hb_lt⟩) =
        ScheduleGraphVertex.card ⟨m, hm⟩ false
          ⟨(sortedColorJobs P false).length - 1, Nat.sub_lt (hcntW_all ▸ ha) Nat.one_pos⟩
          ⟨j₀ - 1, by omega⟩ := by
      congr 1
      ext; simp [hcntW_all]
    let e_exit : ScheduleGraphEdge (sortedColorJobs P false).length
        (sortedColorJobs P true).length kHat
        (.card ⟨m, hm⟩ false
          ⟨(sortedColorJobs P false).length - 1, Nat.sub_lt (hcntW_all ▸ ha) Nat.one_pos⟩
          ⟨j₀ - 1, by omega⟩)
        (.blackExit ⟨m, hm⟩ ⟨(j₀ - 1) + 1, by omega⟩) :=
      .whiteCardToBlackExit ⟨m, hm⟩ (by omega) (j₀ - 1) (by omega)
    have h_end_idx : ((j₀ - 1) + 1) + ((sortedColorJobs P true).length - 1 - ((j₀ - 1) + 1)) =
        (sortedColorJobs P true).length - 1 := by omega
    have h_end_lt : ((j₀ - 1) + 1) + ((sortedColorJobs P true).length - 1 - ((j₀ - 1) + 1)) <
        (sortedColorJobs P true).length := by
      rw [h_end_idx]; exact Nat.sub_lt hB_pos Nat.one_pos
    let p_exit_raw : Quiver.Path
        (ScheduleGraphVertex.card ⟨m, hm⟩ false
          ⟨(sortedColorJobs P false).length - 1, Nat.sub_lt (hcntW_all ▸ ha) Nat.one_pos⟩
          ⟨j₀ - 1, by omega⟩)
        (ScheduleGraphVertex.layerSink ⟨m, hm⟩) := by
      have h_end : (@ScheduleGraphVertex.blackExit (sortedColorJobs P false).length
          (sortedColorJobs P true).length kHat ⟨m, hm⟩
          ⟨((j₀ - 1) + 1) + ((sortedColorJobs P true).length - 1 - ((j₀ - 1) + 1)), h_end_lt⟩) =
          ScheduleGraphVertex.blackExit ⟨m, hm⟩
            ⟨(sortedColorJobs P true).length - 1, Nat.sub_lt hB_pos Nat.one_pos⟩ := by
        congr 1; ext; exact h_end_idx
      exact ((Path.nil.cons e_exit).comp
        (blackExitWalk ⟨m, hm⟩ ((j₀ - 1) + 1)
          ((sortedColorJobs P true).length - 1 - ((j₀ - 1) + 1)) h_end_lt)).cons
        (h_end ▸ ScheduleGraphEdge.blackExitToSink ⟨m, hm⟩ hB_pos)
    let p_exit : Quiver.Path
        (ScheduleGraphVertex.card ⟨(m + 1) - 1, by omega⟩ (blockColor (blocks S)[m + 1] hBm1_ne)
          ⟨colorPrefixCount (blocks S) (m + 2) false - 1, ha_lt⟩
          ⟨colorPrefixCount (blocks S) (m + 2) true - 1, hb_lt⟩)
        (ScheduleGraphVertex.layerSink ⟨m, hm⟩) :=
      hsrc_v ▸ p_exit_raw
    have hw_edge : scheduleEdgeWeight P kHat e_exit ≤
        tempJunctionCost (blocks S)[m + 1] (blocks S)[m + 2] := by
      simpa [e_exit, hj₀_sub] using hjunc2
    have hw_exit : p_exit.addWeight (scheduleEdgeWeight P kHat) ≤
        tempJunctionCost (blocks S)[m + 1] (blocks S)[m + 2] +
          totalTempChange (blocks S)[m + 2] := by
      have hw_cast : p_exit.addWeight (scheduleEdgeWeight P kHat) =
          p_exit_raw.addWeight (scheduleEdgeWeight P kHat) :=
        path_addWeight_eqRec_src _ hsrc_v p_exit_raw
      rw [hw_cast]
      dsimp only [p_exit_raw]
      rw [Path.addWeight_cons, Path.addWeight_comp, Path.addWeight_cons, Path.addWeight_nil,
        zero_add, blackExitWalk_addWeight]
      have h_walk_temp :
          (sortedColorJobs P true)[((j₀ - 1) + 1) +
              ((sortedColorJobs P true).length - 1 - ((j₀ - 1) + 1))].temp -
            (sortedColorJobs P true)[(j₀ - 1) + 1].temp =
          totalTempChange (blocks S)[m + 2] := by
        rw [hT2]
        congr 1
        · congr 2
        · congr 2
      rw [h_walk_temp]
      have hsink0 : ∀ {u} (e : ScheduleGraphEdge (sortedColorJobs P false).length
          (sortedColorJobs P true).length kHat u (.layerSink ⟨m, hm⟩)),
          scheduleEdgeWeight P kHat e = 0 := by intro _ e; cases e <;> simp
      rw [hsink0]
      linarith [hw_edge]
    refine ⟨p_mid.comp p_exit, ?_⟩
    rw [Path.addWeight_comp, htotal_eq]
    linarith
  · have hcm2 : blockColor (blocks S)[m + 2] hBm2_ne = false := by
      cases h : blockColor (blocks S)[m + 2] hBm2_ne <;> simp_all
    have hcntB_all : colorPrefixCount (blocks S) (m + 2) true =
        (sortedColorJobs P true).length := by
      rw [← hlenB]
      have hsucc := colorPrefixCount_succ_eq hne hmono hm2_lt true
      rw [ite_eq_right_iff.mpr (fun heq ↦ by rw [heq] at hcm2; cases hcm2), add_zero] at hsucc
      exact hsucc.symm
    have hcntW_all : colorPrefixCount (blocks S) (m + 2) false + (blocks S)[m + 2].length =
        (sortedColorJobs P false).length := by
      rw [← hlenW]
      have hsucc := colorPrefixCount_succ_eq hne hmono hm2_lt false
      rw [ite_eq_left_iff.mpr (fun hne' ↦ absurd hcm2 hne')] at hsucc
      exact hsucc.symm
    have hBm1_pos : 0 < (blocks S)[m + 1].length := List.length_pos_of_ne_nil hBm1_ne
    have hBm2_pos : 0 < (blocks S)[m + 2].length := List.length_pos_of_ne_nil hBm2_ne
    have hW_pos : 0 < (sortedColorJobs P false).length := by omega
    set i₀ := colorPrefixCount (blocks S) (m + 2) false
    have hi₀_lt : i₀ < (sortedColorJobs P false).length := by omega
    have hi₀_sub : i₀ - 1 + 1 = i₀ := Nat.sub_add_cancel ha
    have hm1_succ' : colorPrefixCount (blocks S) (m + 2) true =
        colorPrefixCount (blocks S) (m + 1) true + (blocks S)[m + 1].length := by
      have htmp := hm1_succ
      simp only [hcm1] at htmp
      exact htmp
    have hm1_idx : colorPrefixCount (blocks S) (m + 1) true + ((blocks S)[m + 1].length - 1) =
        (sortedColorJobs P true).length - 1 := by omega
    have hm1_last' : ((blocks S)[m + 1].getLast hBm1_ne).temp =
        (sortedColorJobs P true)[(sortedColorJobs P true).length - 1].temp := by
      simp only [hcm1] at hm1_last
      rw [hm1_last]
      congr 2
    dsimp only at hBm2_perm
    rw [hcm2] at hBm2_perm
    have hmin2 : blockMinTemp (blocks S)[m + 2] = (sortedColorJobs P false)[i₀].temp := by
      rw [← blockMinTemp_eq_of_perm hBm2_perm, sortedColorJobs_drop_minTemp hi₀_lt]
    have hmax2 : blockMaxTemp (blocks S)[m + 2] =
        (sortedColorJobs P false)[(sortedColorJobs P false).length - 1].temp := by
      rw [← blockMaxTemp_eq_of_perm hBm2_perm, sortedColorJobs_drop_maxTemp hi₀_lt]
    have hT2 : totalTempChange (blocks S)[m + 2] =
        (sortedColorJobs P false)[(sortedColorJobs P false).length - 1].temp -
          (sortedColorJobs P false)[i₀].temp := by
      rw [lemma_internal_ordering_block_a_eq hBm2_ne (hsort (blocks S)[m + 2] (getElem_mem hm2_lt)),
        hmax2, hmin2]
    have hjunc2 :
        min |(sortedColorJobs P false)[i₀].temp -
              (sortedColorJobs P true)[(sortedColorJobs P true).length - 1].temp|
            |(sortedColorJobs P false)[(sortedColorJobs P false).length - 1].temp -
              (sortedColorJobs P true)[(sortedColorJobs P true).length - 1].temp| ≤
          tempJunctionCost (blocks S)[m + 1] (blocks S)[m + 2] := by
      rw [tempJunctionCost_eq_of_ne_nil hBm1_ne hBm2_ne, hm1_last', ← hmin2, ← hmax2]
      rcases isInternallySorted_head_temp_mem hBm2_ne
        (hsort (blocks S)[m + 2] (getElem_mem hm2_lt)) with hh | hh
      · rw [hh]; exact min_le_left _ _
      · rw [hh]; exact min_le_right _ _
    have hsrc_v :
        (ScheduleGraphVertex.card ⟨(m + 1) - 1, by omega⟩ (blockColor (blocks S)[m + 1] hBm1_ne)
          ⟨colorPrefixCount (blocks S) (m + 2) false - 1, ha_lt⟩
          ⟨colorPrefixCount (blocks S) (m + 2) true - 1, hb_lt⟩) =
        ScheduleGraphVertex.card ⟨m, hm⟩ true
          ⟨i₀ - 1, by omega⟩
          ⟨(sortedColorJobs P true).length - 1, Nat.sub_lt (hcntB_all ▸ hb) Nat.one_pos⟩ := by
      congr 1
      ext; simp [hcntB_all]
    let e_exit : ScheduleGraphEdge (sortedColorJobs P false).length
        (sortedColorJobs P true).length kHat
        (.card ⟨m, hm⟩ true
          ⟨i₀ - 1, by omega⟩
          ⟨(sortedColorJobs P true).length - 1, Nat.sub_lt (hcntB_all ▸ hb) Nat.one_pos⟩)
        (.whiteExit ⟨m, hm⟩ ⟨(i₀ - 1) + 1, by omega⟩) :=
      .blackCardToWhiteExit ⟨m, hm⟩ (i₀ - 1) (by omega) (by omega)
    have h_end_idx : ((i₀ - 1) + 1) + ((sortedColorJobs P false).length - 1 - ((i₀ - 1) + 1)) =
        (sortedColorJobs P false).length - 1 := by omega
    have h_end_lt : ((i₀ - 1) + 1) + ((sortedColorJobs P false).length - 1 - ((i₀ - 1) + 1)) <
        (sortedColorJobs P false).length := by
      rw [h_end_idx]; exact Nat.sub_lt hW_pos Nat.one_pos
    let p_exit_raw : Quiver.Path
        (ScheduleGraphVertex.card ⟨m, hm⟩ true
          ⟨i₀ - 1, by omega⟩
          ⟨(sortedColorJobs P true).length - 1, Nat.sub_lt (hcntB_all ▸ hb) Nat.one_pos⟩)
        (ScheduleGraphVertex.layerSink ⟨m, hm⟩) := by
      have h_end : (@ScheduleGraphVertex.whiteExit (sortedColorJobs P false).length
          (sortedColorJobs P true).length kHat ⟨m, hm⟩
          ⟨((i₀ - 1) + 1) + ((sortedColorJobs P false).length - 1 - ((i₀ - 1) + 1)), h_end_lt⟩) =
          ScheduleGraphVertex.whiteExit ⟨m, hm⟩
            ⟨(sortedColorJobs P false).length - 1, Nat.sub_lt hW_pos Nat.one_pos⟩ := by
        congr 1; ext; exact h_end_idx
      exact ((Path.nil.cons e_exit).comp
        (whiteExitWalk ⟨m, hm⟩ ((i₀ - 1) + 1)
          ((sortedColorJobs P false).length - 1 - ((i₀ - 1) + 1)) h_end_lt)).cons
        (h_end ▸ ScheduleGraphEdge.whiteExitToSink ⟨m, hm⟩ hW_pos)
    let p_exit : Quiver.Path
        (ScheduleGraphVertex.card ⟨(m + 1) - 1, by omega⟩ (blockColor (blocks S)[m + 1] hBm1_ne)
          ⟨colorPrefixCount (blocks S) (m + 2) false - 1, ha_lt⟩
          ⟨colorPrefixCount (blocks S) (m + 2) true - 1, hb_lt⟩)
        (ScheduleGraphVertex.layerSink ⟨m, hm⟩) :=
      hsrc_v ▸ p_exit_raw
    have hw_edge : scheduleEdgeWeight P kHat e_exit ≤
        tempJunctionCost (blocks S)[m + 1] (blocks S)[m + 2] := by
      simpa [e_exit, hi₀_sub] using hjunc2
    have hw_exit : p_exit.addWeight (scheduleEdgeWeight P kHat) ≤
        tempJunctionCost (blocks S)[m + 1] (blocks S)[m + 2] +
          totalTempChange (blocks S)[m + 2] := by
      have hw_cast : p_exit.addWeight (scheduleEdgeWeight P kHat) =
          p_exit_raw.addWeight (scheduleEdgeWeight P kHat) :=
        path_addWeight_eqRec_src _ hsrc_v p_exit_raw
      rw [hw_cast]
      dsimp only [p_exit_raw]
      rw [Path.addWeight_cons, Path.addWeight_comp, Path.addWeight_cons, Path.addWeight_nil,
        zero_add, whiteExitWalk_addWeight]
      have h_walk_temp :
          (sortedColorJobs P false)[((i₀ - 1) + 1) +
              ((sortedColorJobs P false).length - 1 - ((i₀ - 1) + 1))].temp -
            (sortedColorJobs P false)[(i₀ - 1) + 1].temp =
          totalTempChange (blocks S)[m + 2] := by
        rw [hT2]
        congr 1
        · congr 2
        · congr 2
      rw [h_walk_temp]
      have hsink0 : ∀ {u} (e : ScheduleGraphEdge (sortedColorJobs P false).length
          (sortedColorJobs P true).length kHat u (.layerSink ⟨m, hm⟩)),
          scheduleEdgeWeight P kHat e = 0 := by intro _ e; cases e <;> simp
      rw [hsink0]
      linarith [hw_edge]
    refine ⟨p_mid.comp p_exit, ?_⟩
    rw [Path.addWeight_comp, htotal_eq]
    linarith

attribute [nolint defsWithUnderscore]
  whiteEntryWalk
  blackEntryWalk
  whiteCardWalk
  blackCardWalk
  whiteExitWalk
  blackExitWalk

end Papers.arxiv_2507_20611
