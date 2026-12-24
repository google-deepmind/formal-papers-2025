/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

/- Source paper attribution (adapted statement): Jarosław Grytczuk, Bartłomiej Pawlik and Andrzej
Ruciński, “Shuffle squares and ordered nest-free graphs”, arXiv:2503.22043v2, §6.3, Conjecture 4
(https://arxiv.org/abs/2503.22043v2). Original paper copyright (c) 2025 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
The statement is imported from PaperLib. The following AI-assisted refutation is additional
work, not part of the paper. No endorsement by the original authors is implied. -/
public import PaperLib.Combinatorics.Words.ShuffleSquare
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic

/-!
# A finite counting obstruction to the multi-letter cutting conjecture

The even words of length 512 on eight letters cannot all be rearranged into shuffle squares
with eight cuts. In particular, this refutes Conjecture 4 of Grytczuk–Pawlik–Ruciński
(arXiv:2503.22043v2, §6.3), not their binary Conjecture 3.

The counting obstruction for large alphabets also appears in the discussion of *More Variations
on Shuffle Squares* on ProbXiv (model-generated comment 1, August 17, 2026; no human author
is credited, and the comment is not peer reviewed; see README.md for the link).
We encode a cuttable word by a root, a mask
of its positions, and ordered start/length slices in the shuffle square. The slices may overlap,
repeat or be empty because we need only an upper bound. A parity correction gives full support at
length 512. The proof does not enumerate words or cuts.
-/

public section

namespace Papers.arxiv_2503_22043

open Combinatorics

private noncomputable def readAtRank {α : Type*} [Inhabited α] {L : ℕ}
    (u : List α) (s : Finset (Fin L)) (i : Fin L) (hi : i ∈ s) : α :=
  u[((s.orderIsoOfFin rfl).symm ⟨i, hi⟩).val]!

private theorem readAtRank_subword {α : Type*} [Inhabited α] (w : List α)
    (s : Finset (Fin w.length)) (i : Fin w.length) (hi : i ∈ s) :
    readAtRank (subword w s) s i hi = w[i.val] := by
  let j := (s.orderIsoOfFin rfl).symm ⟨i, hi⟩
  have hj : j.val < (subword w s).length := by simp
  have hji : s.orderEmbOfFin rfl j = i := by
    simpa only [← Finset.coe_orderIsoOfFin_apply, j] using
      congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
  change (subword w s)[j.val]! = _
  rw [getElem!_pos (subword w s) j.val hj, getElem_subword]
  exact congrArg w.get hji

private noncomputable def squareDecode {α : Type*} [Inhabited α] {L H : ℕ}
    (root : Fin H → α) (mask : Finset (Fin L)) : List α :=
  List.ofFn fun i : Fin L ↦ if hi : i ∈ mask then
      readAtRank (List.ofFn root) mask i hi
    else readAtRank (List.ofFn root) maskᶜ i (Finset.mem_compl.mpr hi)

private theorem squareDecode_surj {α : Type*} [Inhabited α] {L H : ℕ} {v : List α}
    (hL : v.length = L) (hH : 2 * H = L) (hv : IsShuffleSquare v) :
    ∃ (root : Fin H → α) (mask : Finset (Fin L)), squareDecode root mask = v := by
  classical
  subst L
  obtain ⟨I, J, h⟩ := (isShuffleSquare_def v).mp hv
  have hJ : J = Iᶜ := by
    ext i
    obtain ⟨ht, hu⟩ := isPerfectTwins_iff_union_eq_univ.mp h
    have hu' : i ∈ I ∪ J := hu.symm ▸ Finset.mem_univ i
    exact ⟨fun hj ↦ Finset.mem_compl.mpr fun hi ↦ Finset.disjoint_left.mp ht.disjoint hi hj,
      fun hc ↦ (Finset.mem_union.mp hu').resolve_left (Finset.mem_compl.mp hc)⟩
  subst J
  have hP := (isPerfectTwins_def v I Iᶜ).mp h
  have hu : (subword v I).length = H := by
    rw [length_subword]; have := hP.2; omega
  let root : Fin H → α := fun j ↦ (subword v I)[j.val]'(hu ▸ j.isLt)
  have hd : List.ofFn root = subword v I := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hu.symm
    · intro j h₁ h₂; simp [root]
  refine ⟨root, I, ?_⟩
  apply List.ext_getElem
  · simp [squareDecode]
  · intro j h₁ h₂
    let i : Fin v.length := ⟨j, h₂⟩
    by_cases hi : i ∈ I
    · simpa [squareDecode, i, hd, hi] using readAtRank_subword v I i hi
    · have hc : i ∈ Iᶜ := Finset.mem_compl.mpr hi
      have hd' := hd.trans hP.1.subword_eq
      simpa [squareDecode, i, hd', hi] using readAtRank_subword v Iᶜ i hc

private def slice {α : Type*} {L : ℕ} (v : List α) (c : Fin (L + 1) × Fin (L + 1)) : List α :=
  (v.drop c.1.val).take c.2.val

private theorem slice_of_block {α : Type*} {C : List (List α)} {b : List α} {L : ℕ}
    (hL : C.flatten.length = L) (hb : b ∈ C) :
    ∃ c : Fin (L + 1) × Fin (L + 1), slice C.flatten c = b := by
  obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hb
  simp only [List.flatten_append, List.flatten_cons, List.length_append] at hL
  refine ⟨(⟨p.flatten.length, by omega⟩, ⟨b.length, by omega⟩), ?_⟩
  simp [slice]

private abbrev CutCode (α : Type*) (L H pieces : ℕ) :=
  (Fin H → α) × Finset (Fin L) × (Fin pieces → Fin (L + 1) × Fin (L + 1))

private noncomputable def decode {α : Type*} [Inhabited α] {L H pieces : ℕ}
    (c : CutCode α L H pieces) : List α :=
  (List.ofFn fun j ↦ slice (squareDecode c.1 c.2.1) (c.2.2 j)).flatten

private theorem decode_of_cut {α : Type*} [Inhabited α] {w : List α} {L H c : ℕ}
    (hw : w.length = L) (half : 2 * H = L) (h : CanCutToShuffleSquare w c) :
    ∃ u : CutCode α L H (c + 1), decode u = w := by
  classical
  obtain ⟨B, σ, hB, hBw, hs⟩ := (canCutToShuffleSquare_def w c).mp h
  let C := List.ofFn fun i : Fin B.length ↦ B[(σ i).val]
  have hCB : C.Perm B := by simpa [C, Function.comp_def] using σ.ofFn_comp_perm B.get
  have hv : C.flatten.length = L := hCB.flatten.length_eq.trans (hBw ▸ hw)
  obtain ⟨root, mask, hr⟩ := squareDecode_surj hv half hs
  let chunk (i : Fin (c + 1)) := B[i.val]'(by rw [hB]; exact i.isLt)
  have hget (i : Fin (c + 1)) : ∃ z : Fin (L + 1) × Fin (L + 1), slice C.flatten z = chunk i :=
    slice_of_block hv (hCB.mem_iff.mpr (List.getElem_mem _))
  choose cuts hcuts using hget
  refine ⟨⟨root, mask, cuts⟩, ?_⟩
  suffices hlist : List.ofFn (fun j ↦ slice (squareDecode root mask) (cuts j)) = B by
    exact (congrArg List.flatten hlist).trans hBw
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using hB.symm
  · intro j h₁ h₂
    simpa only [List.getElem_ofFn, hr, chunk] using hcuts ⟨j, by simpa using h₁⟩

/-- Bound the size of any injectively indexed family of words of length `2 * n` for which
`c` cuts always suffice. The exponential factor encodes a shuffle square; the final polynomial
factor encodes the `c + 1` contiguous pieces of a rearrangement. -/
theorem card_le_of_injective_cut_family {α X : Type*} [Fintype α] [Nonempty α] [Fintype X]
    (n c : ℕ) (word : X → List α) (hinj : Function.Injective word)
    (hlen : ∀ x, (word x).length = 2 * n) (hcut : ∀ x, CanCutToShuffleSquare (word x) c) :
    Fintype.card X ≤
      Fintype.card α ^ n * (2 ^ (2 * n) * ((2 * n + 1) * (2 * n + 1)) ^ (c + 1)) := by
  classical
  let : Inhabited α := Classical.inhabited_of_nonempty inferInstance
  choose enc henc using fun x ↦ decode_of_cut (hlen x) (H := n) rfl (hcut x)
  have henc' : Function.Injective enc := fun x y hxy ↦ hinj
    ((henc x).symm.trans ((congrArg decode hxy).trans (henc y)))
  simpa only [CutCode, Fintype.card_fun, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    using Fintype.card_le_of_injective enc henc'

/-- An arbitrary length-488 prefix embeds into a full-support even word of length 512: add each
odd-multiplicity symbol once, pad to the next eight positions with zeroes, and append each
letter twice. -/
private theorem even_completion (x : Fin 488 → Fin 8) :
    ∃ w : List (Fin 8), IsEvenWord w ∧ w.length = 512 ∧ w.take 488 = List.ofFn x ∧ ∀ a, a ∈ w := by
  classical
  let p := List.ofFn x
  let odds := (List.finRange 8).filter fun a ↦ (p.count a) % 2 = 1
  have ho (a : Fin 8) : a ∈ odds ↔ p.count a % 2 = 1 := by simp [odds]
  have hn : odds.Nodup := (List.nodup_finRange 8).filter _
  have hbound : odds.length ≤ 8 := by simpa [odds] using
    (List.length_filter_le (p := fun a : Fin 8 ↦ decide (p.count a % 2 = 1)) (l := List.finRange 8))
  have he : IsEvenWord (p ++ odds) := (isEvenWord_iff_forall_even_count _).mpr fun a ↦ by
    rw [List.count_append, Nat.even_iff]
    by_cases ha : a ∈ odds
    · rw [List.count_eq_one_of_mem hn ha]; have := (ho a).mp ha; omega
    · rw [List.count_eq_zero.mpr ha]; have := mt (ho a).mpr ha; omega
  have hp : p.length = 488 := List.length_ofFn
  obtain ⟨s, hs⟩ := he.even_length
  rw [List.length_append, hp] at hs
  have hk : Even (8 - odds.length) := Nat.even_iff.mpr (by omega)
  let z := List.replicate (8 - odds.length) (0 : Fin 8)
  have hz : IsEvenWord z := (isEvenWord_iff_forall_even_count _).mpr fun a ↦ by
    by_cases ha : a = 0
    · subst a; simpa [z] using hk
    · simp [z, List.count_replicate, Ne.symm ha]
  let alphabet := List.finRange 8
  have hall : IsEvenWord (alphabet ++ alphabet) := (isEvenWord_iff_forall_even_count _).mpr fun a ↦
    ⟨_, List.count_append ..⟩
  refine ⟨((p ++ odds) ++ z) ++ (alphabet ++ alphabet), (he.append hz).append hall, ?_, ?_, ?_⟩
  · simp only [List.length_append, hp, z, List.length_replicate, alphabet, List.length_finRange]
    omega
  · rw [List.append_assoc, List.append_assoc]
    exact List.take_left' hp
  · intro a
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_finRange a))

private theorem code_lt_of_exponents {a d h c r n : ℕ} (ha : a = 2 ^ r)
    (hd : d ≤ 2 ^ 20) (hs : r * h + (2 * h + 20 * c) < r * n) :
    a ^ h * (2 ^ (2 * h) * d ^ c) < a ^ n := by
  subst a
  calc
    (2 ^ r) ^ h * (2 ^ (2 * h) * d ^ c) ≤ (2 ^ r) ^ h * (2 ^ (2 * h) * (2 ^ 20) ^ c) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd c))
    _ = (2 : ℕ) ^ (r * h + (2 * h + 20 * c)) := by simp only [pow_add, pow_mul]
    _ < (2 : ℕ) ^ (r * n) := Nat.pow_lt_pow_right (by decide : 1 < 2) hs
    _ = ((2 : ℕ) ^ r) ^ n := pow_mul _ _ _

/-- On eight letters there is an even word of length 512 using every letter and requiring more
than eight cuts to rearrange into a shuffle square. The proof compares finite code spaces without
enumerating words, cuts, or permutations. -/
theorem exists_evenWord_eight_lt_shuffleCuttingDist :
    ∃ w : List (Fin 8), IsEvenWord w ∧ w.length = 512 ∧ (∀ a, a ∈ w) ∧
      8 < shuffleCuttingDist w := by
  classical
  by_contra! h
  choose word he hl hp hall using even_completion
  have hinj : Function.Injective word := fun x y hxy ↦ List.ofFn_injective
    ((hp x).symm.trans ((congrArg (List.take 488) hxy).trans (hp y)))
  have pad {w : List (Fin 8)} {a b : ℕ} (hc : CanCutToShuffleSquare w a) (hab : a ≤ b) :
      CanCutToShuffleSquare w b := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction t with
    | zero => exact hc
    | succ t ih => exact canCutToShuffleSquare_succ ih
  have hcut (x : Fin 488 → Fin 8) : CanCutToShuffleSquare (word x) 8 := by
    have hex := exists_canCutToShuffleSquare_of_isEvenWord (he x)
    have hmin : CanCutToShuffleSquare (word x) (shuffleCuttingDist (word x)) := by
      rw [shuffleCuttingDist_def, dite_eq_left hex]; exact Nat.find_spec hex
    exact pad hmin (h _ (he x) (hl x) (hall x))
  have count := card_le_of_injective_cut_family 256 8 word hinj hl hcut
  simp only [Fintype.card_fun, Fintype.card_fin] at count
  have bound := code_lt_of_exponents (a := 8) (r := 3) (h := 256) (c := 8 + 1)
    (d := (2 * 256 + 1) * (2 * 256 + 1)) (n := 488) (by decide) (by decide) (by decide)
  exact (not_le_of_gt bound) count

/-- The universal multiletter conjecture fails. This says nothing about the binary conjecture. -/
theorem not_karyCuttingDistanceConjecture : ¬ KaryCuttingDistanceConjecture := by
  obtain ⟨w, he, _, _, hw⟩ := exists_evenWord_eight_lt_shuffleCuttingDist
  exact fun h ↦ (not_le_of_gt hw) (karyCuttingDistanceConjecture_def.mp h 8 (by decide) w he)

end Papers.arxiv_2503_22043
