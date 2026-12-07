module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fisac, "Markov's conjecture on
   integral necklaces", arXiv:2501.15550, https://arxiv.org/abs/2501.15550v3, DOI:
   https://doi.org/10.1112/blms.70178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Papers.arxiv_2501_15550.Necklaces

import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Ring

/-!
# Combinatorial Planar-Boundary Non-Linking Characterization (Foundations)

This module formalizes the foundational combinatorial planar-boundary non-linking framework for
closed curves on the once-punctured torus (Buser–Semmler, Theorem 6.2). Using the cyclic boundary
order of the four Klein ping-pong intervals `a⁻¹ < b < a < b⁻¹` on `ℝ`, we define cyclically
reduced words over `{a, b, a⁻¹, b⁻¹}`, their infinite forward and backward rays, the strict total
order `rayLt`, cyclic order `rayCycLt`, chord linking `RaysLink`, the non-linking predicate
`IsNonLinkingWord`, and the `D_4` group of generator renamings `GenRenaming` together with its
invariance properties.

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

public section

/-! ## 1. Letters, Cyclically Reduced Words, and Infinite Reduced Rays -/

/-- A signed generator in the free group on two generators `a` (`0`) and `b` (`1`). -/
abbrev Letter : Type := Fin 2 × Bool

/-- The generator letter `a`. -/
def letA : Letter := (0, true)

/-- The inverse generator letter `a⁻¹`. -/
def letAInv : Letter := (0, false)

/-- The generator letter `b`. -/
def letB : Letter := (1, true)

/-- The inverse generator letter `b⁻¹`. -/
def letBInv : Letter := (1, false)

/-- Formal inverse of a signed generator letter. -/
def letterInv (x : Letter) : Letter := (x.1, !x.2)

/-- Defining equation for `letA`. -/
theorem letA_def : letA = ((0 : Fin 2), true) := by rw [letA]

/-- Defining equation for `letAInv`. -/
theorem letAInv_def : letAInv = ((0 : Fin 2), false) := by rw [letAInv]

/-- Defining equation for `letB`. -/
theorem letB_def : letB = ((1 : Fin 2), true) := by rw [letB]

/-- Defining equation for `letBInv`. -/
theorem letBInv_def : letBInv = ((1 : Fin 2), false) := by rw [letBInv]

/-- Defining equation for `letterInv`. -/
theorem letterInv_def (x : Letter) : letterInv x = (x.1, !x.2) := by rw [letterInv]

/-- `letA ≠ letAInv`. -/
@[simp] theorem letA_ne_letAInv : letA ≠ letAInv := by rw [letA_def, letAInv_def]; decide

/-- `letAInv ≠ letA`. -/
@[simp] theorem letAInv_ne_letA : letAInv ≠ letA := letA_ne_letAInv.symm

/-- `letA ≠ letB`. -/
@[simp] theorem letA_ne_letB : letA ≠ letB := by rw [letA_def, letB_def]; decide

/-- `letB ≠ letA`. -/
@[simp] theorem letB_ne_letA : letB ≠ letA := letA_ne_letB.symm

/-- `letA ≠ letBInv`. -/
@[simp] theorem letA_ne_letBInv : letA ≠ letBInv := by rw [letA_def, letBInv_def]; decide

/-- `letBInv ≠ letA`. -/
@[simp] theorem letBInv_ne_letA : letBInv ≠ letA := letA_ne_letBInv.symm

/-- `letAInv ≠ letB`. -/
@[simp] theorem letAInv_ne_letB : letAInv ≠ letB := by rw [letAInv_def, letB_def]; decide

/-- `letB ≠ letAInv`. -/
@[simp] theorem letB_ne_letAInv : letB ≠ letAInv := letAInv_ne_letB.symm

/-- `letAInv ≠ letBInv`. -/
@[simp] theorem letAInv_ne_letBInv : letAInv ≠ letBInv := by rw [letAInv_def, letBInv_def]; decide

/-- `letBInv ≠ letAInv`. -/
@[simp] theorem letBInv_ne_letAInv : letBInv ≠ letAInv := letAInv_ne_letBInv.symm

/-- `letB ≠ letBInv`. -/
@[simp] theorem letB_ne_letBInv : letB ≠ letBInv := by rw [letB_def, letBInv_def]; decide

/-- `letBInv ≠ letB`. -/
@[simp] theorem letBInv_ne_letB : letBInv ≠ letB := letB_ne_letBInv.symm

/-- `letterInv` on `letA`. -/
@[simp] theorem letterInv_letA : letterInv letA = letAInv := by
  rw [letterInv_def, letA_def, letAInv_def]; rfl

/-- `letterInv` on `letAInv`. -/
@[simp] theorem letterInv_letAInv : letterInv letAInv = letA := by
  rw [letterInv_def, letA_def, letAInv_def]; rfl

/-- `letterInv` on `letB`. -/
@[simp] theorem letterInv_letB : letterInv letB = letBInv := by
  rw [letterInv_def, letB_def, letBInv_def]; rfl

/-- `letterInv` on `letBInv`. -/
@[simp] theorem letterInv_letBInv : letterInv letBInv = letB := by
  rw [letterInv_def, letB_def, letBInv_def]; rfl

/-- `letterInv` is an involution. -/
@[simp]
theorem letterInv_letterInv (x : Letter) : letterInv (letterInv x) = x := by
  rcases x with ⟨i, s⟩; simp [letterInv_def]

/-- No letter equals its own inverse. -/
@[simp]
theorem letterInv_ne_self (x : Letter) : letterInv x ≠ x := by
  rcases x with ⟨i, s⟩; cases s <;> simp [letterInv_def]

/-- `letterInv` is injective. -/
theorem letterInv_injective : Function.Injective letterInv :=
  Function.Involutive.injective letterInv_letterInv

/-- Exhaustive case split on `Letter`. -/
theorem letter_cases (x : Letter) :
    x = letA ∨ x = letAInv ∨ x = letB ∨ x = letBInv := by
  rcases x with ⟨i, s⟩
  fin_cases i <;> cases s <;> simp [letA_def, letAInv_def, letB_def, letBInv_def]

/-- Cyclic boundary rank in `ZMod 4` matching the Klein ping-pong intervals on `ℝ`:
`a⁻¹ ↦ 0` (`(-∞, -1)`), `b ↦ 1` (`(-1, 0)`), `a ↦ 2` (`(0, 1)`), `b⁻¹ ↦ 3` (`(1, +∞)`). -/
def letterRank : Letter → ZMod 4
  | (0, false) => 0
  | (1, true)  => 1
  | (0, true)  => 2
  | (1, false) => 3

/-- `letterRank` on `letAInv`. -/
@[simp] theorem letterRank_letAInv : letterRank letAInv = 0 := by rw [letAInv_def, letterRank]

/-- `letterRank` on `letB`. -/
@[simp] theorem letterRank_letB : letterRank letB = 1 := by rw [letB_def, letterRank]

/-- `letterRank` on `letA`. -/
@[simp] theorem letterRank_letA : letterRank letA = 2 := by rw [letA_def, letterRank]

/-- `letterRank` on `letBInv`. -/
@[simp] theorem letterRank_letBInv : letterRank letBInv = 3 := by rw [letBInv_def, letterRank]

/-- Inverting a letter shifts its cyclic rank by `2` in `ZMod 4`. -/
@[simp]
theorem letterRank_letterInv (x : Letter) : letterRank (letterInv x) = letterRank x + 2 := by
  rcases letter_cases x with rfl | rfl | rfl | rfl <;>
    simp only [letterInv_letA, letterInv_letAInv, letterInv_letB, letterInv_letBInv,
      letterRank_letA, letterRank_letAInv, letterRank_letB, letterRank_letBInv] <;> decide

/-- `letterRank` is injective. -/
theorem letterRank_injective : Function.Injective letterRank := by
  intro x y h
  rcases letter_cases x with rfl | rfl | rfl | rfl <;>
    rcases letter_cases y with rfl | rfl | rfl | rfl <;>
    simp only [letterRank_letA, letterRank_letAInv, letterRank_letB, letterRank_letBInv] at h <;>
    first | rfl | exact absurd h (by decide)

/-- `letterRank` is surjective. -/
theorem letterRank_surjective : Function.Surjective letterRank := by
  intro c; fin_cases c
  · exact ⟨letAInv, letterRank_letAInv⟩
  · exact ⟨letB, letterRank_letB⟩
  · exact ⟨letA, letterRank_letA⟩
  · exact ⟨letBInv, letterRank_letBInv⟩

/-- Formal inverse of a word of signed letters. -/
def wordInv (w : List Letter) : List Letter :=
  (w.map letterInv).reverse

/-- Defining equation for `wordInv`. -/
theorem wordInv_def (w : List Letter) : wordInv w = (w.map letterInv).reverse := by rw [wordInv]

/-- Length of `wordInv`. -/
@[simp] theorem length_wordInv (w : List Letter) : (wordInv w).length = w.length := by
  simp [wordInv_def]

/-- `wordInv` is empty iff the word is empty. -/
@[simp] theorem wordInv_eq_nil_iff (w : List Letter) : wordInv w = [] ↔ w = [] := by
  simp [wordInv_def]

/-- `wordInv` is an involution. -/
@[simp] theorem wordInv_wordInv (w : List Letter) : wordInv (wordInv w) = w := by
  have h : letterInv ∘ letterInv = _root_.id := funext letterInv_letterInv
  simp [wordInv_def, List.map_reverse, List.map_map, h]

/-- Indexing into `wordInv`. -/
theorem getElem_wordInv (w : List Letter) (i : ℕ) (hi : i < (wordInv w).length) :
    (wordInv w)[i] = letterInv (w[w.length - 1 - i]'(by rw [length_wordInv] at hi; omega)) := by
  rw [length_wordInv] at hi
  simp only [wordInv_def, List.getElem_reverse, List.length_map, List.getElem_map]

/-- Rotating `wordInv w` by `k` is the formal inverse of rotating `w` by `w.length - k % w.length`.
-/
theorem wordInv_rotate (w : List Letter) (k : ℕ) :
    (wordInv w).rotate k = wordInv (w.rotate (w.length - k % w.length)) := by
  by_cases hw : w = []
  · subst hw; simp [wordInv_def]
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi : i < w.length := by simpa using hi₁
  rw [List.getElem_rotate, getElem_wordInv, getElem_wordInv, List.getElem_rotate]
  congr 1; simp only [length_wordInv, List.length_rotate]; congr 1
  set L := w.length; set r := k % L; have hr : r < L := Nat.mod_lt k hpos
  have h1 : (i + k) % L = (i + r) % L := by simp [r, Nat.add_mod]
  rw [h1]
  by_cases hlt : i + r < L
  · rw [Nat.mod_eq_of_lt hlt]
    have hEq : L - 1 - i + (L - r) = (L - 1 - (i + r)) + L := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hmod1 : (i + r) % L = i + r - L := by
      conv_lhs => rw [show i + r = (i + r - L) + L by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod1]
    rw [show L - 1 - i + (L - r) = L - 1 - (i + r - L) by omega, Nat.mod_eq_of_lt (by omega)]

/-- `wordInv` preserves primitivity. -/
theorem isPrimitive_wordInv (w : List Letter) : (wordInv w).IsPrimitive ↔ w.IsPrimitive := by
  rw [wordInv_def, isPrimitive_reverse, isPrimitive_map_of_injective letterInv_injective]

/-- Evaluation of a word of signed letters in the free group on two generators. -/
def evalFreeWord (w : List Letter) : FreeGroup (Fin 2) :=
  FreeGroup.mk w

/-- Defining equation for `evalFreeWord`. -/
theorem evalFreeWord_def (w : List Letter) : evalFreeWord w = FreeGroup.mk w := by
  rw [evalFreeWord]

/-- The forward periodic ray of a nonempty word. -/
def forwardRay (w : List Letter) (hw : w ≠ []) (n : ℕ) : Letter :=
  w[n % w.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hw))

/-- Evaluation of `forwardRay`. -/
@[simp]
theorem forwardRay_apply (w : List Letter) (hw : w ≠ []) (n : ℕ) :
    forwardRay w hw n = w[n % w.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hw)) := by
  rw [forwardRay]

/-- The backward periodic ray of a nonempty word, defined as the forward ray of `wordInv w`. -/
def backwardRay (w : List Letter) (hw : w ≠ []) (n : ℕ) : Letter :=
  forwardRay (wordInv w) (by simpa [wordInv_eq_nil_iff] using hw) n

/-- Defining equation for `backwardRay`. -/
theorem backwardRay_def (w : List Letter) (hw : w ≠ []) :
    backwardRay w hw = forwardRay (wordInv w) (by simpa [wordInv_eq_nil_iff] using hw) := by
  funext n; rw [backwardRay]

/-- Explicit letter formula for `backwardRay`. -/
theorem backwardRay_apply (w : List Letter) (hw : w ≠ []) (n : ℕ) :
    backwardRay w hw n =
      letterInv (w[w.length - 1 - n % w.length]'(by
        have := Nat.mod_lt n (List.length_pos_of_ne_nil hw); omega)) := by
  rw [backwardRay_def, forwardRay_apply, getElem_wordInv]; simp only [length_wordInv]

/-- Rotating `w` shifts `forwardRay` by `k`. -/
theorem forwardRay_rotate (w : List Letter) (hw : w ≠ []) (k n : ℕ) :
    forwardRay (w.rotate k) (by simpa [List.rotate_eq_nil_iff] using hw) n =
      forwardRay w hw (n + k) := by
  simp only [forwardRay_apply, List.length_rotate, List.getElem_rotate]
  congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- `backwardRay` of `w.rotate k` at index `n`. -/
theorem backwardRay_rotate (w : List Letter) (hw : w ≠ []) (k n : ℕ) :
    backwardRay (w.rotate k) (by simpa [List.rotate_eq_nil_iff] using hw) n =
      letterInv (w[(k + w.length - 1 - n % w.length) % w.length]'(Nat.mod_lt _
        (List.length_pos_of_ne_nil hw))) := by
  rw [backwardRay_apply]; simp only [List.length_rotate, List.getElem_rotate]
  congr 2
  have := Nat.mod_lt n (List.length_pos_of_ne_nil hw)
  rw [show w.length - 1 - n % w.length + k = k + w.length - 1 - n % w.length by omega]

/-- A nonempty word is cyclically reduced if no two cyclically adjacent letters are inverses. -/
def IsCycReduced (w : List Letter) : Prop :=
  w ≠ [] ∧ ∀ i : Fin w.length,
    letterInv (w[i]) ≠ w[(i.val + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))

/-- Defining equation for `IsCycReduced`. -/
theorem isCycReduced_def (w : List Letter) :
    IsCycReduced w =
      (w ≠ [] ∧ ∀ i : Fin w.length,
        letterInv (w[i]) ≠ w[(i.val + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) :=
  by rw [IsCycReduced]

/-- Every cyclically reduced word is nonempty. -/
theorem IsCycReduced.ne_nil {w : List Letter} (hw : IsCycReduced w) : w ≠ [] :=
  (isCycReduced_def w ▸ hw).1

/-- Characterization of `IsCycReduced` via `forwardRay`. -/
theorem isCycReduced_iff {w : List Letter} :
    IsCycReduced w ↔
      ∃ hw : w ≠ [], ∀ n : ℕ, letterInv (forwardRay w hw n) ≠ forwardRay w hw (n + 1) := by
  rw [isCycReduced_def]
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun n ↦ ?_⟩
    have hi := h ⟨n % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hw)⟩
    have hmod : (n % w.length + 1) % w.length = (n + 1) % w.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa [forwardRay_apply, hmod] using hi
  · rintro ⟨hw, h⟩
    exact ⟨hw, fun i ↦ by simpa [forwardRay_apply, Nat.mod_eq_of_lt i.isLt] using h i.val⟩

/-- Cyclic rotation preserves `IsCycReduced`. -/
@[simp]
theorem isCycReduced_rotate (w : List Letter) (k : ℕ) :
    IsCycReduced (w.rotate k) ↔ IsCycReduced w := by
  rw [isCycReduced_iff, isCycReduced_iff]
  constructor
  · rintro ⟨hw, h⟩
    have hw' : w ≠ [] := by simpa [List.rotate_eq_nil_iff] using hw
    refine ⟨hw', fun n ↦ ?_⟩
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hw'
    have h1 := h (n + w.length - k % w.length)
    rw [forwardRay_rotate w hw', forwardRay_rotate w hw'] at h1
    have hper : ∀ m : ℕ, forwardRay w hw' (m + w.length - k % w.length + k) =
        forwardRay w hw' m := by
      intro m; simp only [forwardRay_apply]; congr 1
      have hk := Nat.mod_lt k hpos; have hdiv := Nat.div_add_mod k w.length
      rw [show m + w.length - k % w.length + k = m + (1 + k / w.length) * w.length by
        have : (1 + k / w.length) * w.length = w.length + w.length * (k / w.length) := by ring
        omega, Nat.add_mul_mod_self_right]
    rw [show n + w.length - k % w.length + 1 = (n + 1) + w.length - k % w.length by
      have := Nat.mod_lt k hpos; omega, hper, hper] at h1
    exact h1
  · rintro ⟨hw, h⟩
    refine ⟨by simpa [List.rotate_eq_nil_iff] using hw, fun n ↦ ?_⟩
    simpa [forwardRay_rotate, Nat.add_right_comm] using h (n + k)

/-- `IsCycReduced` is invariant under cyclic rotation equivalence. -/
theorem isCycReduced_of_isRotated {w w' : List Letter} (h : w ~r w') :
    IsCycReduced w ↔ IsCycReduced w' := by
  rcases h with ⟨k, rfl⟩; exact (isCycReduced_rotate w k).symm

/-- `wordInv` preserves `IsCycReduced`. -/
@[simp]
theorem isCycReduced_wordInv (w : List Letter) :
    IsCycReduced (wordInv w) ↔ IsCycReduced w := by
  have hfwd : ∀ u : List Letter, IsCycReduced u → IsCycReduced (wordInv u) := by
    intro u hu
    rw [isCycReduced_iff] at hu ⊢; rcases hu with ⟨hu, h⟩
    have hpos : 0 < u.length := List.length_pos_of_ne_nil hu
    refine ⟨by simpa using hu, fun n ↦ ?_⟩
    simp only [forwardRay_apply, getElem_wordInv, length_wordInv, letterInv_letterInv]
    set L := u.length; set r := n % L; have hr : r < L := Nat.mod_lt n hpos
    by_cases hr' : r + 1 < L
    · have hmod : (n + 1) % L = r + 1 := by
        calc (n + 1) % L = (r + 1) % L := by simp [r, Nat.add_mod]
          _ = r + 1 := Nat.mod_eq_of_lt hr'
      have hstep := h (L - 2 - r)
      simp only [forwardRay_apply] at hstep
      have hstep' : letterInv (u[(L - 2 - r) % L]'(Nat.mod_lt _ hpos)) ≠
          u[(L - 2 - r + 1) % L]'(Nat.mod_lt _ hpos) := hstep
      have h1 : (L - 2 - r) % L = L - 1 - (r + 1) := by
        rw [show L - 2 - r = L - 1 - (r + 1) by omega, Nat.mod_eq_of_lt (by omega)]
      have h2 : (L - 2 - r + 1) % L = L - 1 - r := by
        rw [show L - 2 - r + 1 = L - 1 - r by omega, Nat.mod_eq_of_lt (by omega)]
      simp only [h1, h2] at hstep'
      intro heq; apply hstep'; simpa [L, r, hmod] using heq.symm
    · have hrEq : r = L - 1 := by omega
      have hmod : (n + 1) % L = 0 := by
        calc (n + 1) % L = (r + 1) % L := by simp [r, Nat.add_mod]
          _ = L % L := by rw [hrEq, Nat.sub_add_cancel hpos]
          _ = 0 := Nat.mod_self L
      have hstep := h (L - 1); simp only [forwardRay_apply] at hstep
      have hstep' : letterInv (u[(L - 1) % L]'(Nat.mod_lt _ hpos)) ≠
          u[(L - 1 + 1) % L]'(Nat.mod_lt _ hpos) := hstep
      have h1 : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (L - 1 + 1) % L = 0 := by rw [show L - 1 + 1 = L by omega, Nat.mod_self]
      simp only [h1, h2] at hstep'
      intro heq; apply hstep'
      simpa [L, r, hmod, hrEq, show L - 1 - (L - 1) = 0 by omega] using heq.symm
  exact ⟨fun h ↦ by simpa [wordInv_wordInv] using hfwd _ h, hfwd w⟩

private theorem isReduced_ne_inv_adj {L : List Letter} (hred : FreeGroup.IsReduced L)
    (i : ℕ) (hi : i + 1 < L.length) :
    letterInv (L[i]'(by omega)) ≠ L[i + 1] := by
  intro heq
  have hsplit : L = L.take i ++ L[i]'(by omega) :: L[i + 1] :: L.drop (i + 2) := by
    have h1 := (List.take_append_drop i L).symm
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi] at h1
    exact h1
  have hstep : FreeGroup.Red.Step L (L.take i ++ L.drop (i + 2)) := by
    conv_lhs => rw [hsplit]
    rw [← heq]; exact FreeGroup.Red.Step.not
  exact hred.not_step hstep

private theorem exists_isCycReduced_isConj_of_isReduced :
    ∀ (n : ℕ) (L : List Letter), L.length ≤ n → L ≠ [] → FreeGroup.IsReduced L →
      ∃ w, IsCycReduced w ∧ IsConj (FreeGroup.mk L) (evalFreeWord w)
  | 0, L, hlen, hne, _ => absurd (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)) hne
  | n + 1, L, hlen, hne, hred => by
    by_cases hlen1 : L.length = 1
    · refine ⟨L, isCycReduced_def _ ▸ ⟨hne, fun i ↦ ?_⟩, IsConj.refl _⟩
      have hi_lt := i.isLt
      have hi0 : i.val = 0 := by omega
      have hidx : (i.val + 1) % L.length = i.val := by rw [hi0]; simp [hlen1]
      have : L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = L[i] := by
        congr 1
      rw [this]; exact letterInv_ne_self _
    · have hlen2 : 2 ≤ L.length := by have := List.length_pos_of_ne_nil hne; omega
      set x := L[0]'(by omega); set y := L[L.length - 1]'(by omega)
      by_cases hxy : letterInv y = x
      · set mid := L.tail.dropLast
        have hL_eq : L = [x] ++ mid ++ [y] := by
          have hcons : L = x :: L.tail := by
            cases L with | nil => exact absurd rfl hne | cons _ _ => rfl
          have htn : L.tail ≠ [] := fun ht ↦ hlen1 (by rw [hcons, ht]; rfl)
          have hlast : L.tail.getLast htn = y := by
            rw [List.getLast_eq_getElem]; simp only [y, List.getElem_tail, List.length_tail]
            congr 1; omega
          conv_lhs => rw [hcons, ← List.dropLast_append_getLast htn, hlast]
          simp [mid, List.cons_append]
        have hmid_ne : mid ≠ [] := by
          intro hm; rw [hm, List.append_nil, List.singleton_append] at hL_eq
          have hstep : FreeGroup.Red.Step L [] := by
            have : L = [] ++ (y.1, !y.2) :: (y.1, !!y.2) :: [] := by
              rw [hL_eq, ← hxy, letterInv_def, Bool.not_not]; simp
            rw [this]; exact FreeGroup.Red.Step.not
          exact hred.not_step hstep
        have hmid_len : mid.length ≤ n := by
          have : L.length = mid.length + 2 := by rw [hL_eq]; simp
          omega
        obtain ⟨w, hw, hconj⟩ := exists_isCycReduced_isConj_of_isReduced n mid hmid_len hmid_ne
          (hred.infix ⟨[x], [y], hL_eq.symm⟩)
        refine ⟨w, hw, IsConj.trans ?_ hconj⟩
        rw [isConj_iff]; refine ⟨(FreeGroup.mk [x])⁻¹, ?_⟩
        have hy_eq : FreeGroup.mk [y] = (FreeGroup.mk [x])⁻¹ := by
          rw [← hxy]
          exact (inv_inv (FreeGroup.mk [y])).symm.trans
            (by rw [FreeGroup.inv_mk, letterInv_def]; rfl)
        rw [show FreeGroup.mk L = FreeGroup.mk [x] * FreeGroup.mk mid * (FreeGroup.mk [x])⁻¹ by
          rw [hL_eq, ← hy_eq, FreeGroup.mul_mk, FreeGroup.mul_mk]]
        rw [inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, ← mul_assoc, inv_mul_cancel,
          one_mul]
      · refine ⟨L, isCycReduced_def _ ▸ ⟨hne, fun i ↦ ?_⟩, IsConj.refl _⟩
        have hi_lt := i.isLt
        by_cases hil : i.val + 1 < L.length
        · have : L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              L[i.val + 1] := by
            congr 1; exact Nat.mod_eq_of_lt hil
          rw [this]; exact isReduced_ne_inv_adj hred i.val hil
        · have : L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = x := by
            congr 1; rw [show i.val + 1 = L.length by omega, Nat.mod_self]
          have hli : L[i] = y := by change L[i.val] = L[L.length - 1]; congr 1; omega
          rw [this, hli]; exact hxy

/-- Every nontrivial element of `FreeGroup (Fin 2)` is conjugate to a cyclically reduced word. -/
theorem exists_isCycReduced_isConj_of_ne_one {g : FreeGroup (Fin 2)} (hg : g ≠ 1) :
    ∃ w : List Letter, IsCycReduced w ∧ IsConj g (evalFreeWord w) := by
  have hne : g.toWord ≠ [] := fun h ↦ hg (FreeGroup.toWord_eq_nil_iff.mp h)
  have hred : FreeGroup.IsReduced g.toWord :=
    FreeGroup.IsReduced.of_reduce_eq (by rw [← FreeGroup.toWord_mk, FreeGroup.mk_toWord])
  obtain ⟨w, hw, hconj⟩ :=
    exists_isCycReduced_isConj_of_isReduced g.toWord.length g.toWord le_rfl hne hred
  rw [FreeGroup.mk_toWord] at hconj
  exact ⟨w, hw, hconj⟩

/-- An infinite sequence of letters is a reduced ray if no two consecutive letters are inverses. -/
def IsReducedRay (α : ℕ → Letter) : Prop :=
  ∀ n : ℕ, letterInv (α n) ≠ α (n + 1)

/-- Defining equation for `IsReducedRay`. -/
theorem isReducedRay_def (α : ℕ → Letter) :
    IsReducedRay α = (∀ n : ℕ, letterInv (α n) ≠ α (n + 1)) := by rw [IsReducedRay]

/-- The forward ray of a cyclically reduced word is a reduced ray. -/
theorem isReducedRay_forwardRay {w : List Letter} (hw : IsCycReduced w) :
    IsReducedRay (forwardRay w hw.ne_nil) :=
  isReducedRay_def _ ▸ (isCycReduced_iff.mp hw).2

/-- The backward ray of a cyclically reduced word is a reduced ray. -/
theorem isReducedRay_backwardRay {w : List Letter} (hw : IsCycReduced w) :
    IsReducedRay (backwardRay w hw.ne_nil) := by
  rw [backwardRay_def]
  exact isReducedRay_forwardRay ((isCycReduced_wordInv w).mpr hw)

/-- Equal forward rays of rotations of a primitive word imply equal indices modulo length. -/
theorem forwardRay_rotate_eq_iff {w : List Letter} (hprim : w.IsPrimitive) (i j : ℕ) :
    forwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hprim.1) =
      forwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hprim.1) ↔
      i % w.length = j % w.length := by
  have hw : w ≠ [] := hprim.1
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
  constructor
  · intro heq
    have hrot : w.rotate i = w.rotate j := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      have hfun := congrFun heq k
      rw [forwardRay_rotate w hw, forwardRay_rotate w hw, forwardRay_apply, forwardRay_apply]
        at hfun
      simpa [List.getElem_rotate] using hfun
    rw [← List.rotate_mod w i, ← List.rotate_mod w j] at hrot
    set ri := i % w.length; set rj := j % w.length
    have hri := Nat.mod_lt i hpos; have hrj := Nat.mod_lt j hpos
    have hstep : ∀ a b, a < b → b < w.length → w.rotate a = w.rotate b → False := by
      intro a b hab hb hEq
      have h1 : (w.rotate a).rotate (w.length - a) = w := by
        rw [List.rotate_rotate, show a + (w.length - a) = w.length by omega, List.rotate_length]
      have h2 : (w.rotate b).rotate (w.length - a) = w.rotate (b - a) := by
        rw [List.rotate_rotate, show b + (w.length - a) = (b - a) + w.length by omega,
          ← List.rotate_rotate, ← List.length_rotate w (b - a), List.rotate_length]
      exact (List.isPrimitive_iff.mp hprim).2 (b - a) (by omega) (by omega)
        (h2.symm.trans (hEq ▸ h1))
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hstep ri rj hlt hrj hrot
    · exact hstep rj ri hgt hri hrot.symm
  · intro hmod; funext n
    rw [forwardRay_rotate w hw, forwardRay_rotate w hw, forwardRay_apply, forwardRay_apply]
    congr 1; rw [Nat.add_mod, hmod, ← Nat.add_mod]

/-- Equal backward rays of rotations of a primitive word imply equal indices modulo length. -/
theorem backwardRay_rotate_eq_iff {w : List Letter} (hprim : w.IsPrimitive) (i j : ℕ) :
    backwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hprim.1) =
      backwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hprim.1) ↔
      i % w.length = j % w.length := by
  have hw : w ≠ [] := hprim.1
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
  constructor
  · intro heq
    have hrot : wordInv (w.rotate i) = wordInv (w.rotate j) := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      have hk : k < w.length := by simpa using hk₁
      have hfun := congrFun heq k
      rw [backwardRay_def, backwardRay_def, forwardRay_apply, forwardRay_apply] at hfun
      simpa [Nat.mod_eq_of_lt hk] using hfun
    have hrot' : w.rotate i = w.rotate j := by
      simpa [wordInv_wordInv] using congrArg wordInv hrot
    exact (forwardRay_rotate_eq_iff hprim i j).mp (by funext n; simp only [forwardRay_apply, hrot'])
  · intro hmod; funext n
    rw [backwardRay_rotate w hw i n, backwardRay_rotate w hw j n]; congr 2
    have hlt := Nat.mod_lt n hpos
    rw [show i + w.length - 1 - n % w.length = i + (w.length - 1 - n % w.length) by omega,
      show j + w.length - 1 - n % w.length = j + (w.length - 1 - n % w.length) by omega,
      Nat.add_mod, hmod, ← Nat.add_mod]

/-- For any cyclically reduced word `w`, no forward ray of a rotation equals a backward ray of
any rotation (equivalently, no non-identity element of `F_2` is conjugate to its inverse). -/
theorem forwardRay_rotate_ne_backwardRay_rotate {w : List Letter} (hw : IsCycReduced w) (i j : ℕ) :
    forwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw.ne_nil) ≠
      backwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw.ne_nil) := by
  intro heq
  have hw_ne : w ≠ [] := hw.ne_nil
  set N := w.length
  have hN : 0 < N := List.length_pos_of_ne_nil hw_ne
  set c := (i + j + N - 1) % N
  have hc : c < N := Nat.mod_lt _ hN
  set k := c / 2
  set r := (k + N - i % N) % N
  have hr : r < N := Nat.mod_lt _ hN
  have hfun := congrFun heq r
  rw [forwardRay_rotate w hw_ne i r, forwardRay_apply, backwardRay_rotate w hw_ne j r] at hfun
  have hri : (r + i) % N = k := by
    have hi : i % N < N := Nat.mod_lt i hN
    calc (r + i) % N = ((k + N - i % N) + i % N) % N := by simp [r, Nat.add_mod]
      _ = (k + N) % N := by rw [show k + N - i % N + i % N = k + N by omega]
      _ = k % N := Nat.add_mod_right k N
      _ = k := Nat.mod_eq_of_lt (by omega)
  set b := (j + N - 1 - r % N) % N
  have hb : b < N := Nat.mod_lt _ hN
  have hkb : (k + b) % N = c := by
    have hrm : r % N = r := Nat.mod_eq_of_lt hr
    calc (k + b) % N = ((r + i) + (j + N - 1 - r)) % N := by
            simp [hri, b, hrm, Nat.add_mod]
      _ = (i + j + N - 1) % N := by congr 1; omega
      _ = c := rfl
  have hkb_eq : k + b = c := by
    by_cases hlt : k + b < N
    · rwa [Nat.mod_eq_of_lt hlt] at hkb
    · have hmod : (k + b) % N = k + b - N := by
        conv_lhs => rw [show k + b = (k + b - N) + N by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  have hfun' : w[k]'(by omega) = letterInv (w[b]'(by omega)) := by
    simpa [N, hri, b] using hfun
  by_cases hpar : c % 2 = 0
  · have hbk : b = k := by omega
    simp only [hbk] at hfun'
    exact (letterInv_ne_self _).symm hfun'
  · have hbk : b = k + 1 := by omega
    have hstep := (isCycReduced_def w ▸ hw).2 ⟨k, by omega⟩
    have hinv : letterInv (w[k]'(by omega)) = w[k + 1]'(by omega) := by
      have := congrArg letterInv hfun'
      simpa [hbk] using this
    have hmod : (k + 1) % N = k + 1 := Nat.mod_eq_of_lt (by omega)
    exact hstep (by simpa [N, hmod] using hinv)

/-! ## 2. Planar Boundary Order `rayLt`, Cyclic Order, and Chord Linking -/

/-- Local branch rank of `next` after `prev` in the cyclic boundary order:
`prev + 3 ↦ 0`, `prev ↦ 1`, `prev + 1 ↦ 2` (and the forbidden inverse `prev + 2 ↦ 3`). -/
def stepRank (prev next : Letter) : ℕ :=
  (letterRank next - (letterRank prev + 3)).val

/-- Defining equation for `stepRank`. -/
theorem stepRank_def (prev next : Letter) :
    stepRank prev next = (letterRank next - (letterRank prev + 3)).val := by rw [stepRank]

/-- `stepRank prev` is injective in its second argument. -/
theorem stepRank_injective (prev : Letter) : Function.Injective (stepRank prev) := by
  intro x y h
  rw [stepRank_def, stepRank_def] at h
  exact letterRank_injective (sub_left_inj.mp ((ZMod.val_injective 4) h))

/-- Strict planar boundary order on infinite letter rays matching the order of fixed points on
`ℝ`. -/
def rayLt (α β : ℕ → Letter) : Prop :=
  ∃ n : ℕ, (∀ k < n, α k = β k) ∧
    if n = 0 then (letterRank (α 0)).val < (letterRank (β 0)).val
    else stepRank (α (n - 1)) (α n) < stepRank (β (n - 1)) (β n)

/-- Defining equation for `rayLt`. -/
theorem rayLt_def (α β : ℕ → Letter) :
    rayLt α β =
      (∃ n : ℕ, (∀ k < n, α k = β k) ∧
        if n = 0 then (letterRank (α 0)).val < (letterRank (β 0)).val
        else stepRank (α (n - 1)) (α n) < stepRank (β (n - 1)) (β n)) := by rw [rayLt]

/-- `rayLt` is irreflexive. -/
theorem rayLt_irrefl (α : ℕ → Letter) : ¬ rayLt α α := by
  rintro ⟨n, _, h⟩; split_ifs at h <;> exact lt_irrefl _ h

/-- `rayLt` is transitive. -/
theorem rayLt_trans {α β γ : ℕ → Letter} (h₁ : rayLt α β) (h₂ : rayLt β γ) : rayLt α γ := by
  rcases h₁ with ⟨n₁, hpre₁, hlt₁⟩; rcases h₂ with ⟨n₂, hpre₂, hlt₂⟩
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · refine ⟨n₁, fun k hk ↦ (hpre₁ k hk).trans (hpre₂ k (lt_trans hk hlt)), ?_⟩
    split_ifs at hlt₁ ⊢ with hn
    · rw [← hpre₂ 0 (hn ▸ hlt)]; exact hlt₁
    · rw [← hpre₂ n₁ hlt, ← hpre₂ (n₁ - 1) (by omega)]; exact hlt₁
  · refine ⟨n₁, fun k hk ↦ (hpre₁ k hk).trans (hpre₂ k hk), ?_⟩
    split_ifs at hlt₁ hlt₂ ⊢ <;> exact lt_trans hlt₁ hlt₂
  · refine ⟨n₂, fun k hk ↦ (hpre₁ k (lt_trans hk hgt)).trans (hpre₂ k hk), ?_⟩
    split_ifs at hlt₂ ⊢ with hn
    · rw [hpre₁ 0 (hn ▸ hgt)]; exact hlt₂
    · rw [hpre₁ n₂ hgt, hpre₁ (n₂ - 1) (by omega)]; exact hlt₂

/-- `rayLt` is asymmetric. -/
theorem rayLt_asymm {α β : ℕ → Letter} (h : rayLt α β) : ¬ rayLt β α :=
  fun h' ↦ rayLt_irrefl α (rayLt_trans h h')

/-- `rayLt` is trichotomous on all infinite rays. -/
theorem rayLt_trichotomous (α β : ℕ → Letter) : rayLt α β ∨ α = β ∨ rayLt β α := by
  by_cases heq : α = β
  · exact Or.inr (Or.inl heq)
  · classical
    have hex : ∃ n, α n ≠ β n := by by_contra h; push Not at h; exact heq (funext h)
    let n := Nat.find hex
    have hn_ne : α n ≠ β n := Nat.find_spec hex
    have hpre : ∀ k < n, α k = β k := fun k hk ↦ by_contra (Nat.find_min hex hk)
    by_cases hn0 : n = 0
    · have hne_val : (letterRank (α 0)).val ≠ (letterRank (β 0)).val :=
        fun hv ↦ hn_ne (hn0 ▸ letterRank_injective ((ZMod.val_injective 4) hv))
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact Or.inl ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by simpa using hlt⟩
      · exact Or.inr (Or.inr ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by simpa using hgt⟩)
    · have hp : α (n - 1) = β (n - 1) := hpre (n - 1) (by omega)
      have hne_sr : stepRank (α (n - 1)) (α n) ≠ stepRank (β (n - 1)) (β n) :=
        fun hv ↦ hn_ne (stepRank_injective (β (n - 1)) (hp ▸ hv))
      rcases lt_or_gt_of_ne hne_sr with hlt | hgt
      · exact Or.inl ⟨n, hpre, by simpa [hn0] using hlt⟩
      · exact Or.inr (Or.inr ⟨n, fun k hk ↦ (hpre k hk).symm, by simpa [hn0] using hgt⟩)

/-- Rays with strictly smaller initial letter rank satisfy `rayLt`. -/
theorem rayLt_of_letterRank_lt {α β : ℕ → Letter}
    (h : (letterRank (α 0)).val < (letterRank (β 0)).val) : rayLt α β :=
  ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by simpa using h⟩

/-- If `rayLt α β`, then `(letterRank (α 0)).val ≤ (letterRank (β 0)).val`. -/
theorem letterRank_val_le_of_rayLt {α β : ℕ → Letter} (h : rayLt α β) :
    (letterRank (α 0)).val ≤ (letterRank (β 0)).val := by
  rcases h with ⟨n, hpre, hlt⟩
  by_cases hn : n = 0
  · subst hn; simp only [↓reduceIte] at hlt; exact le_of_lt hlt
  · rw [hpre 0 (Nat.pos_of_ne_zero hn)]

/-- Cyclic order on three rays induced by `rayLt`. -/
def rayCycLt (α β γ : ℕ → Letter) : Prop :=
  (rayLt α β ∧ rayLt β γ) ∨ (rayLt β γ ∧ rayLt γ α) ∨ (rayLt γ α ∧ rayLt α β)

/-- Defining equation for `rayCycLt`. -/
theorem rayCycLt_def (α β γ : ℕ → Letter) :
    rayCycLt α β γ =
      ((rayLt α β ∧ rayLt β γ) ∨ (rayLt β γ ∧ rayLt γ α) ∨ (rayLt γ α ∧ rayLt α β)) := by
  rw [rayCycLt]

/-- Cyclic rotation of arguments in `rayCycLt`. -/
theorem rayCycLt_rot {α β γ : ℕ → Letter} (h : rayCycLt α β γ) : rayCycLt β γ α := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- Two chords `(u₁, v₁)` and `(u₂, v₂)` link on the boundary circle iff their endpoints alternate
in cyclic order. -/
def RaysLink (u₁ v₁ u₂ v₂ : ℕ → Letter) : Prop :=
  (rayCycLt u₁ u₂ v₁ ∧ rayCycLt v₁ v₂ u₁) ∨ (rayCycLt u₁ v₂ v₁ ∧ rayCycLt v₁ u₂ u₁)

/-- Defining equation for `RaysLink`. -/
theorem raysLink_def (u₁ v₁ u₂ v₂ : ℕ → Letter) :
    RaysLink u₁ v₁ u₂ v₂ =
      ((rayCycLt u₁ u₂ v₁ ∧ rayCycLt v₁ v₂ u₁) ∨
        (rayCycLt u₁ v₂ v₁ ∧ rayCycLt v₁ u₂ u₁)) := by rw [RaysLink]

/-- Symmetry of `RaysLink` in the first chord's endpoints. -/
theorem raysLink_comm_left (u₁ v₁ u₂ v₂ : ℕ → Letter) :
    RaysLink u₁ v₁ u₂ v₂ ↔ RaysLink v₁ u₁ u₂ v₂ := by
  simp only [raysLink_def]; tauto

/-- Symmetry of `RaysLink` in the second chord's endpoints. -/
theorem raysLink_comm_right (u₁ v₁ u₂ v₂ : ℕ → Letter) :
    RaysLink u₁ v₁ u₂ v₂ ↔ RaysLink u₁ v₁ v₂ u₂ := by
  simp only [raysLink_def]; tauto

/-- Symmetry of `RaysLink` between the two chords. -/
theorem raysLink_symm (u₁ v₁ u₂ v₂ : ℕ → Letter) :
    RaysLink u₁ v₁ u₂ v₂ ↔ RaysLink u₂ v₂ u₁ v₁ := by
  have h4 : ∀ p q r s, rayCycLt p q r → rayCycLt r s p → rayCycLt q r s ∧ rayCycLt s p q := by
    intro p q r s h1 h2
    rcases h1 with ⟨hpq, hqr⟩ | ⟨hqr, hrp⟩ | ⟨hrp, hpq⟩ <;>
      rcases h2 with ⟨hrs, hsp⟩ | ⟨hsp, hpr⟩ | ⟨hpr, hrs⟩
    · exact absurd (rayLt_trans hpq (rayLt_trans hqr hrs)) (rayLt_asymm hsp)
    · exact ⟨Or.inr (Or.inr ⟨rayLt_trans hsp hpq, hqr⟩), Or.inl ⟨hsp, hpq⟩⟩
    · exact ⟨Or.inl ⟨hqr, hrs⟩, Or.inr (Or.inl ⟨hpq, rayLt_trans hqr hrs⟩)⟩
    · exact ⟨Or.inl ⟨hqr, hrs⟩, Or.inr (Or.inr ⟨rayLt_trans hqr hrs, hsp⟩)⟩
    · exact absurd hrp (rayLt_asymm hpr)
    · exact absurd hrp (rayLt_asymm hpr)
    · exact ⟨Or.inr (Or.inl ⟨hrs, rayLt_trans hsp hpq⟩), Or.inl ⟨hsp, hpq⟩⟩
    · exact absurd hrp (rayLt_asymm hpr)
    · exact absurd hrp (rayLt_asymm hpr)
  have hdir : ∀ a b c d, RaysLink a b c d → RaysLink c d a b := by
    intro a b c d h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨h3, h4'⟩ := h4 a c b d h1 h2; exact Or.inr ⟨h3, h4'⟩
    · obtain ⟨h3, h4'⟩ := h4 a d b c h1 h2; exact Or.inl ⟨h4', h3⟩
  exact ⟨hdir u₁ v₁ u₂ v₂, hdir u₂ v₂ u₁ v₁⟩

/-- Linear-order characterization of `RaysLink` when `u₁ < v₁` and `u₂ < v₂`. -/
theorem raysLink_iff_of_lt {u₁ v₁ u₂ v₂ : ℕ → Letter}
    (h₁ : rayLt u₁ v₁) (h₂ : rayLt u₂ v₂) :
    RaysLink u₁ v₁ u₂ v₂ ↔
      (rayLt u₁ u₂ ∧ rayLt u₂ v₁ ∧ rayLt v₁ v₂) ∨
      (rayLt u₂ u₁ ∧ rayLt u₁ v₂ ∧ rayLt v₂ v₁) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases h1 with ⟨ha, hb⟩ | ⟨_, hc⟩ | ⟨hc, _⟩
      · rcases h2 with ⟨hd, he⟩ | ⟨he, _⟩ | ⟨_, hd⟩
        · exact absurd (rayLt_trans h₁ hd) (rayLt_asymm he)
        · exact absurd (rayLt_trans he ha) (rayLt_asymm h₂)
        · exact Or.inl ⟨ha, hb, hd⟩
      · exact absurd h₁ (rayLt_asymm hc)
      · exact absurd h₁ (rayLt_asymm hc)
    · rcases h1 with ⟨ha, hb⟩ | ⟨_, hc⟩ | ⟨hc, _⟩
      · rcases h2 with ⟨hd, he⟩ | ⟨he, _⟩ | ⟨_, hd⟩
        · exact absurd (rayLt_trans h₁ hd) (rayLt_asymm he)
        · exact Or.inr ⟨he, ha, hb⟩
        · exact absurd (rayLt_trans h₂ hb) (rayLt_asymm hd)
      · exact absurd h₁ (rayLt_asymm hc)
      · exact absurd h₁ (rayLt_asymm hc)
  · rintro (⟨h12, h23, h34⟩ | ⟨h12, h23, h34⟩)
    · exact Or.inl ⟨Or.inl ⟨h12, h23⟩, Or.inr (Or.inr ⟨h₁, h34⟩)⟩
    · exact Or.inr ⟨Or.inl ⟨h23, h34⟩, Or.inr (Or.inl ⟨h12, rayLt_trans h23 h34⟩)⟩

/-- Direct constructor for `RaysLink` from `u₁ < u₂ < v₁ < v₂`. -/
theorem raysLink_of_lt_lt_lt {u₁ v₁ u₂ v₂ : ℕ → Letter}
    (h1 : rayLt u₁ u₂) (h2 : rayLt u₂ v₁) (h3 : rayLt v₁ v₂) :
    RaysLink u₁ v₁ u₂ v₂ :=
  Or.inl ⟨Or.inl ⟨h1, h2⟩, Or.inr (Or.inr ⟨rayLt_trans h1 h2, h3⟩)⟩

/-- A word is non-linking if it is cyclically reduced and no two of its cyclic-shift axis chords
link on the boundary circle. -/
def IsNonLinkingWord (w : List Letter) : Prop :=
  ∃ hw : IsCycReduced w, ∀ i j : ℕ,
    ¬ RaysLink
      (backwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw.ne_nil))
      (forwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw.ne_nil))
      (backwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw.ne_nil))
      (forwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw.ne_nil))

/-- Defining equation for `IsNonLinkingWord`. -/
theorem isNonLinkingWord_def (w : List Letter) :
    IsNonLinkingWord w =
      (∃ hw : IsCycReduced w, ∀ i j : ℕ,
        ¬ RaysLink
          (backwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw.ne_nil))
          (forwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw.ne_nil))
          (backwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw.ne_nil))
          (forwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw.ne_nil))) := by
  rw [IsNonLinkingWord]

/-- Every non-linking word is cyclically reduced. -/
theorem IsNonLinkingWord.isCycReduced {w : List Letter} (h : IsNonLinkingWord w) :
    IsCycReduced w :=
  (isNonLinkingWord_def w ▸ h).1

/-- Cyclic rotation preserves `IsNonLinkingWord`. -/
@[simp]
theorem isNonLinkingWord_rotate (w : List Letter) (k : ℕ) :
    IsNonLinkingWord (w.rotate k) ↔ IsNonLinkingWord w := by
  have hdir : ∀ u m, IsNonLinkingWord u → IsNonLinkingWord (u.rotate m) := by
    rintro u m ⟨hu, hnl⟩
    refine ⟨(isCycReduced_rotate u m).mpr hu, fun i j ↦ ?_⟩
    have hbw : ∀ t, backwardRay ((u.rotate m).rotate t)
        (by simpa [List.rotate_eq_nil_iff] using hu.ne_nil) =
        backwardRay (u.rotate (m + t)) (by simpa [List.rotate_eq_nil_iff] using hu.ne_nil) := by
      intro t; funext n; simp only [backwardRay_def, List.rotate_rotate]
    have hfw : ∀ t, forwardRay ((u.rotate m).rotate t)
        (by simpa [List.rotate_eq_nil_iff] using hu.ne_nil) =
        forwardRay (u.rotate (m + t)) (by simpa [List.rotate_eq_nil_iff] using hu.ne_nil) := by
      intro t; funext n; simp only [forwardRay_apply, List.rotate_rotate]
    rw [hbw i, hfw i, hbw j, hfw j]
    exact hnl (m + i) (m + j)
  refine ⟨fun h ↦ ?_, hdir w k⟩
  have h2 := hdir (w.rotate k) (w.length - k % w.length) h
  by_cases hw : w = []
  · subst hw; simpa using h
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
  have hrot : (w.rotate k).rotate (w.length - k % w.length) = w := by
    rw [List.rotate_rotate, ← List.rotate_mod]
    have hk := Nat.mod_lt k hpos; have hdiv := Nat.div_add_mod k w.length
    rw [show k + (w.length - k % w.length) = (k / w.length + 1) * w.length by
      have : (k / w.length + 1) * w.length = w.length * (k / w.length) + w.length := by ring
      omega, Nat.mul_mod_left, List.rotate_zero]
  rwa [hrot] at h2

/-- `IsNonLinkingWord` is invariant under cyclic rotation equivalence. -/
theorem isNonLinkingWord_of_isRotated {w w' : List Letter} (h : w ~r w') :
    IsNonLinkingWord w ↔ IsNonLinkingWord w' := by
  rcases h with ⟨k, rfl⟩; exact (isNonLinkingWord_rotate w k).symm

/-- `wordInv` preserves `IsNonLinkingWord`. -/
@[simp]
theorem isNonLinkingWord_wordInv (w : List Letter) :
    IsNonLinkingWord (wordInv w) ↔ IsNonLinkingWord w := by
  have hdir : ∀ u, IsNonLinkingWord u → IsNonLinkingWord (wordInv u) := by
    rintro u ⟨hu, hnl⟩
    refine ⟨(isCycReduced_wordInv u).mpr hu, fun i j ↦ ?_⟩
    set i' := u.length - i % u.length; set j' := u.length - j % u.length
    have h1 : (wordInv u).rotate i = wordInv (u.rotate i') := wordInv_rotate u i
    have h2 : (wordInv u).rotate j = wordInv (u.rotate j') := wordInv_rotate u j
    have hbw1 : backwardRay ((wordInv u).rotate i)
        (by simpa [List.rotate_eq_nil_iff, wordInv_eq_nil_iff] using hu.ne_nil) =
        forwardRay (u.rotate i') (by simpa [List.rotate_eq_nil_iff] using hu.ne_nil) := by
      funext n; simp only [backwardRay_def, h1, wordInv_wordInv]
    have hfw1 : forwardRay ((wordInv u).rotate i)
        (by simpa [List.rotate_eq_nil_iff, wordInv_eq_nil_iff] using hu.ne_nil) =
        backwardRay (u.rotate i') (by simpa [List.rotate_eq_nil_iff] using hu.ne_nil) := by
      funext n; simp only [backwardRay_def, h1]
    have hbw2 : backwardRay ((wordInv u).rotate j)
        (by simpa [List.rotate_eq_nil_iff, wordInv_eq_nil_iff] using hu.ne_nil) =
        forwardRay (u.rotate j') (by simpa [List.rotate_eq_nil_iff] using hu.ne_nil) := by
      funext n; simp only [backwardRay_def, h2, wordInv_wordInv]
    have hfw2 : forwardRay ((wordInv u).rotate j)
        (by simpa [List.rotate_eq_nil_iff, wordInv_eq_nil_iff] using hu.ne_nil) =
        backwardRay (u.rotate j') (by simpa [List.rotate_eq_nil_iff] using hu.ne_nil) := by
      funext n; simp only [backwardRay_def, h2]
    rw [hbw1, hfw1, hbw2, hfw2, raysLink_comm_left, raysLink_comm_right]
    exact hnl i' j'
  exact ⟨fun h ↦ by simpa [wordInv_wordInv] using hdir _ h, hdir w⟩

/-! ## 3. Generator Renamings (`D_4` Symmetries) -/

/-- A `D_4` generator renaming: a bijection on `{a, b, a⁻¹, b⁻¹}` commuting with letter
inversion. -/
structure GenRenaming where
  /-- Underlying map on letters. -/
  toFun : Letter → Letter
  /-- Commutativity with formal inversion. -/
  map_inv : ∀ x : Letter, toFun (letterInv x) = letterInv (toFun x)
  /-- Bijectivity on `Letter`. -/
  bijective : Function.Bijective toFun

instance : CoeFun GenRenaming (fun _ ↦ Letter → Letter) := ⟨GenRenaming.toFun⟩

/-- Identity generator renaming. -/
def GenRenaming.id : GenRenaming where
  toFun := _root_.id
  map_inv _ := rfl
  bijective := Function.bijective_id

/-- Composition of generator renamings. -/
def GenRenaming.comp (τ σ : GenRenaming) : GenRenaming where
  toFun x := τ (σ x)
  map_inv x := by rw [σ.map_inv, τ.map_inv]
  bijective := τ.bijective.comp σ.bijective

/-- Generator renaming swapping `a ↔ b` and `a⁻¹ ↔ b⁻¹`. -/
def GenRenaming.swapAB : GenRenaming where
  toFun x := (1 - x.1, x.2)
  map_inv x := by rcases x with ⟨i, s⟩; simp [letterInv_def]
  bijective := by
    have hinv : Function.Involutive (fun x : Letter ↦ (1 - x.1, x.2)) := by
      rintro ⟨i, s⟩; fin_cases i <;> rfl
    exact hinv.bijective

/-- Generator renaming inverting `b ↔ b⁻¹` and fixing `a, a⁻¹`. -/
def GenRenaming.flipB : GenRenaming where
  toFun x := if x.1 = 1 then letterInv x else x
  map_inv x := by
    rcases letter_cases x with rfl | rfl | rfl | rfl <;>
      simp [letA_def, letAInv_def, letB_def, letBInv_def, letterInv_def]
  bijective := by
    have hinv : Function.Involutive (fun x : Letter ↦ if x.1 = 1 then letterInv x else x) := by
      intro x; rcases letter_cases x with rfl | rfl | rfl | rfl <;>
        simp [letA_def, letAInv_def, letB_def, letBInv_def, letterInv_def]
    exact hinv.bijective

/-- Generator renaming inverting all letters (`a ↔ a⁻¹`, `b ↔ b⁻¹`). -/
def GenRenaming.flipAll : GenRenaming where
  toFun := letterInv
  map_inv _ := rfl
  bijective := Function.Involutive.bijective letterInv_letterInv

/-- Every `GenRenaming` acts on `letterRank` as a dihedral symmetry `c ↦ c + k` or `c ↦ -c + k`. -/
theorem GenRenaming.rank_affine (σ : GenRenaming) :
    (∃ k : ZMod 4, ∀ x : Letter, letterRank (σ x) = letterRank x + k) ∨
    (∃ k : ZMod 4, ∀ x : Letter, letterRank (σ x) = -letterRank x + k) := by
  set k := letterRank (σ letAInv)
  have hA : letterRank (σ letA) = k + 2 := by
    have : letA = letterInv letAInv := letterInv_letAInv.symm
    rw [this, σ.map_inv, letterRank_letterInv]
  have hBne0 : letterRank (σ letB) ≠ k :=
    fun h ↦ letB_ne_letAInv (σ.bijective.1 (letterRank_injective h))
  have hBne2 : letterRank (σ letB) ≠ k + 2 :=
    fun h ↦ letB_ne_letA (σ.bijective.1 (letterRank_injective (h.trans hA.symm)))
  have hBcases : letterRank (σ letB) = k + 1 ∨ letterRank (σ letB) = k + 3 := by
    have haux : ∀ c d : ZMod 4, d ≠ c → d ≠ c + 2 → d = c + 1 ∨ d = c + 3 := by decide
    exact haux k (letterRank (σ letB)) hBne0 hBne2
  rcases hBcases with hB | hB
  · left; refine ⟨k, fun x ↦ ?_⟩
    rcases letter_cases x with rfl | rfl | rfl | rfl
    · simpa [add_comm] using hA
    · simp [k]
    · simpa [add_comm] using hB
    · rw [letterRank_letBInv, ← letterInv_letB, σ.map_inv, letterRank_letterInv, hB]; ring
  · right; refine ⟨k, fun x ↦ ?_⟩
    rcases letter_cases x with rfl | rfl | rfl | rfl
    · rw [hA, letterRank_letA]; have : -(2 : ZMod 4) = 2 := by decide
      rw [this, add_comm]
    · simp [k]
    · rw [hB, letterRank_letB]; have : -(1 : ZMod 4) = 3 := by decide
      rw [this, add_comm]
    · rw [letterRank_letBInv, ← letterInv_letB, σ.map_inv, letterRank_letterInv, hB]
      have : -(3 : ZMod 4) = 1 := by decide
      have : (3 : ZMod 4) + 2 = 1 := by decide
      rw [‹-(3 : ZMod 4) = 1›, add_assoc, ‹(3 : ZMod 4) + 2 = 1›, add_comm]

private theorem zmod4_cyc_shift (k a b c : ZMod 4) :
    ((a.val < b.val ∧ b.val < c.val) ∨ (b.val < c.val ∧ c.val < a.val) ∨
      (c.val < a.val ∧ a.val < b.val)) ↔
    (((a + k).val < (b + k).val ∧ (b + k).val < (c + k).val) ∨
      ((b + k).val < (c + k).val ∧ (c + k).val < (a + k).val) ∨
      ((c + k).val < (a + k).val ∧ (a + k).val < (b + k).val)) := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem zmod4_cyc_neg (k a b c : ZMod 4) :
    ((a.val < b.val ∧ b.val < c.val) ∨ (b.val < c.val ∧ c.val < a.val) ∨
      (c.val < a.val ∧ a.val < b.val)) ↔
    (((-c + k).val < (-b + k).val ∧ (-b + k).val < (-a + k).val) ∨
      ((-b + k).val < (-a + k).val ∧ (-a + k).val < (-c + k).val) ∨
      ((-a + k).val < (-c + k).val ∧ (-c + k).val < (-b + k).val)) := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem rayLt_map_of_eq_zero_pos {σ : GenRenaming} {k : ZMod 4}
    (hk : ∀ x, letterRank (σ x) = letterRank x + k) {α β : ℕ → Letter} (h0 : α 0 = β 0) :
    rayLt (σ ∘ α) (σ ∘ β) ↔ rayLt α β := by
  have hsr : ∀ p q, stepRank (σ p) (σ q) = stepRank p q := by
    intro p q; simp only [stepRank_def, hk]; congr 1; ring
  constructor <;> rintro ⟨n, hpre, hlt⟩
  · refine ⟨n, fun m hm ↦ σ.bijective.1 (hpre m hm), ?_⟩
    split_ifs at hlt ⊢ with hn
    · exfalso; subst hn; simp [h0] at hlt
    · simpa [Function.comp_apply, hsr] using hlt
  · refine ⟨n, fun m hm ↦ congrArg σ (hpre m hm), ?_⟩
    split_ifs at hlt ⊢ with hn
    · exfalso; subst hn; simp [h0] at hlt
    · simpa [Function.comp_apply, hsr] using hlt

private theorem rayLt_map_of_eq_zero_neg {σ : GenRenaming} {k : ZMod 4}
    (hk : ∀ x, letterRank (σ x) = -letterRank x + k) {α β : ℕ → Letter}
    (hα : IsReducedRay α) (hβ : IsReducedRay β) (h0 : α 0 = β 0) :
    rayLt (σ ∘ α) (σ ∘ β) ↔ rayLt β α := by
  have hsub : ∀ a b c : ZMod 4, -b + c - (-a + c + 3) = -(b - (a + 3)) + 2 := by decide
  have hd3_aux : ∀ a b : ZMod 4, b ≠ a + 2 → b - (a + 3) ≠ 3 := by decide
  have hval : ∀ d : ZMod 4, d ≠ 3 → (-d + 2).val = 2 - d.val := by decide
  have hle2 : ∀ d : ZMod 4, d ≠ 3 → d.val ≤ 2 := by decide
  have hsr : ∀ p q, letterInv p ≠ q → stepRank (σ p) (σ q) = 2 - stepRank p q := by
    intro p q hne
    have hneq : letterRank q ≠ letterRank p + 2 := fun h ↦
      hne (letterRank_injective (by rw [letterRank_letterInv, h]))
    simp only [stepRank_def, hk, hsub]
    exact hval _ (hd3_aux _ _ hneq)
  have hlt2 : ∀ p q, letterInv p ≠ q → stepRank p q ≤ 2 := by
    intro p q hne
    have hneq : letterRank q ≠ letterRank p + 2 := fun h ↦
      hne (letterRank_injective (by rw [letterRank_letterInv, h]))
    simp only [stepRank_def]
    exact hle2 _ (hd3_aux _ _ hneq)
  constructor <;> rintro ⟨n, hpre, hlt⟩
  · refine ⟨n, fun m hm ↦ (σ.bijective.1 (hpre m hm)).symm, ?_⟩
    split_ifs at hlt ⊢ with hn
    · exfalso; subst hn; simp [h0] at hlt
    · have h1 := hα (n - 1); have h2 := hβ (n - 1)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)] at h1 h2
      simp only [Function.comp_apply, hsr _ _ h1, hsr _ _ h2] at hlt
      have hb1 := hlt2 _ _ h1; have hb2 := hlt2 _ _ h2; omega
  · refine ⟨n, fun m hm ↦ congrArg σ (hpre m hm).symm, ?_⟩
    split_ifs at hlt ⊢ with hn
    · exfalso; subst hn; simp [h0] at hlt
    · have h1 := hα (n - 1); have h2 := hβ (n - 1)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)] at h1 h2
      simp only [Function.comp_apply, hsr _ _ h1, hsr _ _ h2]
      have hb1 := hlt2 _ _ h1; have hb2 := hlt2 _ _ h2; omega

/-- Every `GenRenaming` preserves `RaysLink` on reduced rays. -/
theorem GenRenaming.raysLink_comp_iff (σ : GenRenaming) {u₁ v₁ u₂ v₂ : ℕ → Letter}
    (hu₁ : IsReducedRay u₁) (hv₁ : IsReducedRay v₁)
    (hu₂ : IsReducedRay u₂) (hv₂ : IsReducedRay v₂) :
    RaysLink (σ ∘ u₁) (σ ∘ v₁) (σ ∘ u₂) (σ ∘ v₂) ↔ RaysLink u₁ v₁ u₂ v₂ := by
  have hcyc_same2 : ∀ (α β γ : ℕ → Letter), α 0 = β 0 → α 0 ≠ γ 0 →
      (rayCycLt α β γ ↔ rayLt α β) := by
    intro α β γ h0 hne
    have hval : (letterRank (α 0)).val ≠ (letterRank (γ 0)).val :=
      fun hv ↦ hne (letterRank_injective ((ZMod.val_injective 4) hv))
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have hαγ : rayLt α γ := rayLt_of_letterRank_lt hlt
      have hβγ : rayLt β γ := rayLt_of_letterRank_lt (h0 ▸ hlt)
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
        · exact h
        · exact absurd hαγ (rayLt_asymm h)
        · exact absurd hαγ (rayLt_asymm h)
      · exact fun h ↦ Or.inl ⟨h, hβγ⟩
    · have hγα : rayLt γ α := rayLt_of_letterRank_lt hgt
      have hγβ : rayLt γ β := rayLt_of_letterRank_lt (h0 ▸ hgt)
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩)
        · exact absurd hγβ (rayLt_asymm h)
        · exact absurd hγβ (rayLt_asymm h)
        · exact h
      · exact fun h ↦ Or.inr (Or.inr ⟨hγα, h⟩)
  have hcyc_dist3 : ∀ (α β γ : ℕ → Letter), α 0 ≠ β 0 → β 0 ≠ γ 0 → γ 0 ≠ α 0 →
      (rayCycLt α β γ ↔
        ((letterRank (α 0)).val < (letterRank (β 0)).val ∧
          (letterRank (β 0)).val < (letterRank (γ 0)).val) ∨
        ((letterRank (β 0)).val < (letterRank (γ 0)).val ∧
          (letterRank (γ 0)).val < (letterRank (α 0)).val) ∨
        ((letterRank (γ 0)).val < (letterRank (α 0)).val ∧
          (letterRank (α 0)).val < (letterRank (β 0)).val)) := by
    intro α β γ hab hbc hca
    have hlt_iff : ∀ p q : ℕ → Letter, p 0 ≠ q 0 →
        (rayLt p q ↔ (letterRank (p 0)).val < (letterRank (q 0)).val) := by
      intro p q hpq
      refine ⟨fun h ↦ ?_, rayLt_of_letterRank_lt⟩
      have hle := letterRank_val_le_of_rayLt h
      have hne : (letterRank (p 0)).val ≠ (letterRank (q 0)).val :=
        fun hv ↦ hpq (letterRank_injective ((ZMod.val_injective 4) hv))
      omega
    simp only [rayCycLt_def, hlt_iff α β hab, hlt_iff β γ hbc, hlt_iff γ α hca]
  rcases σ.rank_affine with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hcyc : ∀ α β γ : ℕ → Letter,
        rayCycLt (σ ∘ α) (σ ∘ β) (σ ∘ γ) ↔ rayCycLt α β γ := by
      intro α β γ
      by_cases hab : α 0 = β 0
      · by_cases hbc : β 0 = γ 0
        · have hca : γ 0 = α 0 := (hab.trans hbc).symm
          simp only [rayCycLt_def, rayLt_map_of_eq_zero_pos hk hab,
            rayLt_map_of_eq_zero_pos hk hbc, rayLt_map_of_eq_zero_pos hk hca]
        · have hσab : (σ ∘ α) 0 = (σ ∘ β) 0 := congrArg σ hab
          have hσac : (σ ∘ α) 0 ≠ (σ ∘ γ) 0 := fun h ↦ hbc (hab.symm.trans (σ.bijective.1 h))
          rw [hcyc_same2 _ _ _ hσab hσac, hcyc_same2 α β γ hab (hab.symm ▸ hbc),
            rayLt_map_of_eq_zero_pos hk hab]
      · by_cases hbc : β 0 = γ 0
        · have hσbc : (σ ∘ β) 0 = (σ ∘ γ) 0 := congrArg σ hbc
          have hσba : (σ ∘ β) 0 ≠ (σ ∘ α) 0 := fun h ↦ hab (σ.bijective.1 h).symm
          constructor
          · intro h; exact rayCycLt_rot (rayCycLt_rot ((hcyc_same2 β γ α hbc (Ne.symm hab)).mpr
              ((rayLt_map_of_eq_zero_pos hk hbc).mp ((hcyc_same2 _ _ _ hσbc hσba).mp
                (rayCycLt_rot h)))))
          · intro h; exact rayCycLt_rot (rayCycLt_rot ((hcyc_same2 _ _ _ hσbc hσba).mpr
              ((rayLt_map_of_eq_zero_pos hk hbc).mpr ((hcyc_same2 β γ α hbc (Ne.symm hab)).mp
                (rayCycLt_rot h)))))
        · by_cases hca : γ 0 = α 0
          · have hσca : (σ ∘ γ) 0 = (σ ∘ α) 0 := congrArg σ hca
            have hσcb : (σ ∘ γ) 0 ≠ (σ ∘ β) 0 := fun h ↦ hbc (σ.bijective.1 h).symm
            constructor
            · intro h; exact rayCycLt_rot ((hcyc_same2 γ α β hca (Ne.symm hbc)).mpr
                ((rayLt_map_of_eq_zero_pos hk hca).mp ((hcyc_same2 _ _ _ hσca hσcb).mp
                  (rayCycLt_rot (rayCycLt_rot h)))))
            · intro h; exact rayCycLt_rot ((hcyc_same2 _ _ _ hσca hσcb).mpr
                ((rayLt_map_of_eq_zero_pos hk hca).mpr ((hcyc_same2 γ α β hca (Ne.symm hbc)).mp
                  (rayCycLt_rot (rayCycLt_rot h)))))
          · rw [hcyc_dist3 _ _ _ (fun h ↦ hab (σ.bijective.1 h)) (fun h ↦ hbc (σ.bijective.1 h))
              (fun h ↦ hca (σ.bijective.1 h)), hcyc_dist3 α β γ hab hbc hca]
            simp only [Function.comp_apply, hk]
            exact (zmod4_cyc_shift k _ _ _).symm
    simp only [raysLink_def, hcyc]
  · have hcyc : ∀ α β γ : ℕ → Letter, IsReducedRay α → IsReducedRay β → IsReducedRay γ →
        (rayCycLt (σ ∘ α) (σ ∘ β) (σ ∘ γ) ↔ rayCycLt γ β α) := by
      intro α β γ hα hβ hγ
      by_cases hab : α 0 = β 0
      · by_cases hbc : β 0 = γ 0
        · have hca : γ 0 = α 0 := (hab.trans hbc).symm
          simp only [rayCycLt_def, rayLt_map_of_eq_zero_neg hk hα hβ hab,
            rayLt_map_of_eq_zero_neg hk hβ hγ hbc, rayLt_map_of_eq_zero_neg hk hγ hα hca]
          tauto
        · have hσab : (σ ∘ α) 0 = (σ ∘ β) 0 := congrArg σ hab
          have hσac : (σ ∘ α) 0 ≠ (σ ∘ γ) 0 := fun h ↦ hbc (hab.symm.trans (σ.bijective.1 h))
          rw [hcyc_same2 _ _ _ hσab hσac, rayLt_map_of_eq_zero_neg hk hα hβ hab]
          constructor
          · intro h; exact rayCycLt_rot (rayCycLt_rot ((hcyc_same2 β α γ hab.symm hbc).mpr h))
          · intro h; exact (hcyc_same2 β α γ hab.symm hbc).mp (rayCycLt_rot h)
      · by_cases hbc : β 0 = γ 0
        · have hσbc : (σ ∘ β) 0 = (σ ∘ γ) 0 := congrArg σ hbc
          have hσba : (σ ∘ β) 0 ≠ (σ ∘ α) 0 := fun h ↦ hab (σ.bijective.1 h).symm
          constructor
          · intro h
            exact (hcyc_same2 γ β α hbc.symm (hbc ▸ Ne.symm hab)).mpr
              ((rayLt_map_of_eq_zero_neg hk hβ hγ hbc).mp
                ((hcyc_same2 _ _ _ hσbc hσba).mp (rayCycLt_rot h)))
          · intro h
            exact rayCycLt_rot (rayCycLt_rot ((hcyc_same2 _ _ _ hσbc hσba).mpr
              ((rayLt_map_of_eq_zero_neg hk hβ hγ hbc).mpr
                ((hcyc_same2 γ β α hbc.symm (hbc ▸ Ne.symm hab)).mp h))))
        · by_cases hca : γ 0 = α 0
          · have hσca : (σ ∘ γ) 0 = (σ ∘ α) 0 := congrArg σ hca
            have hσcb : (σ ∘ γ) 0 ≠ (σ ∘ β) 0 := fun h ↦ hbc (σ.bijective.1 h).symm
            constructor
            · intro h
              exact rayCycLt_rot ((hcyc_same2 α γ β hca.symm hab).mpr
                ((rayLt_map_of_eq_zero_neg hk hγ hα hca).mp
                  ((hcyc_same2 _ _ _ hσca hσcb).mp (rayCycLt_rot (rayCycLt_rot h)))))
            · intro h
              exact rayCycLt_rot ((hcyc_same2 _ _ _ hσca hσcb).mpr
                ((rayLt_map_of_eq_zero_neg hk hγ hα hca).mpr
                  ((hcyc_same2 α γ β hca.symm hab).mp (rayCycLt_rot (rayCycLt_rot h)))))
          · rw [hcyc_dist3 _ _ _ (fun h ↦ hab (σ.bijective.1 h)) (fun h ↦ hbc (σ.bijective.1 h))
              (fun h ↦ hca (σ.bijective.1 h)),
              hcyc_dist3 γ β α (Ne.symm hbc) (Ne.symm hab) (Ne.symm hca)]
            simp only [Function.comp_apply, hk]
            exact (zmod4_cyc_neg k _ _ _).symm
    simp only [raysLink_def, hcyc u₁ u₂ v₁ hu₁ hu₂ hv₁, hcyc v₁ v₂ u₁ hv₁ hv₂ hu₁,
      hcyc u₁ v₂ v₁ hu₁ hv₂ hv₁, hcyc v₁ u₂ u₁ hv₁ hu₂ hu₁]
    tauto

/-- `GenRenaming` preserves `IsCycReduced`. -/
@[simp]
theorem GenRenaming.isCycReduced_map (σ : GenRenaming) (w : List Letter) :
    IsCycReduced (w.map σ) ↔ IsCycReduced w := by
  rw [isCycReduced_iff, isCycReduced_iff]
  constructor
  · rintro ⟨hw, h⟩
    have hw' : w ≠ [] := by simpa using hw
    refine ⟨hw', fun n heq ↦ h n ?_⟩
    rw [forwardRay_apply, forwardRay_apply] at heq
    simp only [forwardRay_apply, List.length_map, List.getElem_map, ← σ.map_inv, heq]
  · rintro ⟨hw, h⟩
    refine ⟨by simpa using hw, fun n heq ↦ h n ?_⟩
    simp only [forwardRay_apply, List.length_map, List.getElem_map, ← σ.map_inv] at heq
    rw [forwardRay_apply, forwardRay_apply]
    exact σ.bijective.1 heq

/-- `GenRenaming` preserves primitivity. -/
theorem GenRenaming.isPrimitive_map (σ : GenRenaming) (w : List Letter) :
    (w.map σ).IsPrimitive ↔ w.IsPrimitive :=
  isPrimitive_map_of_injective σ.bijective.1

/-- `GenRenaming` preserves `IsNonLinkingWord`. -/
@[simp]
theorem GenRenaming.isNonLinkingWord_map (σ : GenRenaming) (w : List Letter) :
    IsNonLinkingWord (w.map σ) ↔ IsNonLinkingWord w := by
  have hfw : ∀ (u : List Letter) (hu : u ≠ []) (i : ℕ),
      forwardRay ((u.map σ).rotate i) (by simpa [List.rotate_eq_nil_iff] using hu) =
        σ ∘ forwardRay (u.rotate i) (by simpa [List.rotate_eq_nil_iff] using hu) := by
    intro u hu i; funext n
    rw [forwardRay_rotate (u.map σ) (by simpa using hu), Function.comp_apply,
      forwardRay_rotate u hu]
    simp only [forwardRay_apply, List.length_map, List.getElem_map]
  have hbw : ∀ (u : List Letter) (hu : u ≠ []) (i : ℕ),
      backwardRay ((u.map σ).rotate i) (by simpa [List.rotate_eq_nil_iff] using hu) =
        σ ∘ backwardRay (u.rotate i) (by simpa [List.rotate_eq_nil_iff] using hu) := by
    intro u hu i; funext n
    rw [backwardRay_rotate (u.map σ) (by simpa using hu) i n,
      Function.comp_apply, backwardRay_rotate u hu i n]
    simp only [List.length_map, List.getElem_map, σ.map_inv]
  constructor
  · rintro ⟨hw, hnl⟩
    have hw' : IsCycReduced w := (σ.isCycReduced_map w).mp hw
    refine ⟨hw', fun i j ↦ ?_⟩
    have h := hnl i j
    rw [hfw w hw'.ne_nil i, hbw w hw'.ne_nil i, hfw w hw'.ne_nil j, hbw w hw'.ne_nil j,
      σ.raysLink_comp_iff (isReducedRay_backwardRay ((isCycReduced_rotate w i).mpr hw'))
        (isReducedRay_forwardRay ((isCycReduced_rotate w i).mpr hw'))
        (isReducedRay_backwardRay ((isCycReduced_rotate w j).mpr hw'))
        (isReducedRay_forwardRay ((isCycReduced_rotate w j).mpr hw'))] at h
    exact h
  · rintro ⟨hw, hnl⟩
    refine ⟨(σ.isCycReduced_map w).mpr hw, fun i j ↦ ?_⟩
    rw [hfw w hw.ne_nil i, hbw w hw.ne_nil i, hfw w hw.ne_nil j, hbw w hw.ne_nil j,
      σ.raysLink_comp_iff (isReducedRay_backwardRay ((isCycReduced_rotate w i).mpr hw))
        (isReducedRay_forwardRay ((isCycReduced_rotate w i).mpr hw))
        (isReducedRay_backwardRay ((isCycReduced_rotate w j).mpr hw))
        (isReducedRay_forwardRay ((isCycReduced_rotate w j).mpr hw))]
    exact hnl i j

end

end Papers.arxiv_2501_15550
