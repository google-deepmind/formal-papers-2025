module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Perminov, "Fast Matrix Multiplication
   via Ternary Meta Flip Graphs", arXiv:2511.20317, https://arxiv.org/abs/2511.20317. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20317.Defs
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Core Flip Graph Operators, Meta Operators, and Block Composition

This module formalizes Section 3.3 (`main.tex`, lines 258–320) of
A. I. Perminov, *"Fast Matrix Multiplication via Ternary Meta Flip Graphs"* (`arXiv:2511.20317`).

## Main definitions

* **Core operators (§3.3.1)**: `Scheme.flipU`, `Scheme.flipUSigned`, `Scheme.flipUInv`,
  `Scheme.flipV`, `Scheme.flipW`, `Scheme.flipU'`, `Scheme.flipV'`, `Scheme.flipW'`,
  `Scheme.flipWSigned`, `Scheme.plusU`, `Scheme.plusV`, `Scheme.plusW`, `Scheme.splitU`,
  `Scheme.splitV`, `Scheme.splitW`, `Scheme.reduceUV`, `Scheme.reduceVW`, `Scheme.reduceWU`,
  `Scheme.removeZeroTerm`, `Scheme.pruneZeros`, and flip-graph transition relations
  `FlipStep`, `TernaryFlipStep`, `CoreStep`, `TernaryCoreStep`.
* **Meta operators (§3.3.2)**: `Scheme.reindex`, `Scheme.projectP`, `Scheme.projectPAt`,
  `Scheme.projectPPruned`, `Scheme.mergeP`, `Scheme.mergePFin`, `Scheme.mergeMFin`,
  `Scheme.mergeNFin`, `Scheme.extendP`, `Scheme.doubleP`, `Scheme.kronProduct`,
  `Scheme.kronProductFin`, and `Scheme.swapSizes`.
* **Block matrix multiplication (§3.3.3)**: `Scheme.strassenBlockCompose`,
  `Scheme.blockDecompose2x2`, and `Scheme.strassenPaddedBlock`.

## Main results

* Tensor-preservation, Brent-equation soundness, and ternary-safety preservation for every core
  operator across all permutations of `(U, V, W)` (`satisfiesBrent_flipU`,
  `satisfiesBrent_plusU`, `satisfiesBrent_splitU`, `satisfiesBrent_reduceUV`, etc.).
* Reversibility of flip (`flipUInv_flipU`) and involutivity in characteristic `2`
  (`flipU_involutive_charTwo`).
* Brent-equation and ternary preservation for all six meta operators and block compositions
  (`satisfiesBrent_projectP`, `satisfiesBrent_mergePFin`, `satisfiesBrent_extendP`,
  `satisfiesBrent_doubleP`, `satisfiesBrent_kronProductFin`, `satisfiesBrent_swapSizes`,
  `satisfiesBrent_strassenBlockCompose`, `satisfiesBrent_blockDecompose2x2`).
* Multi-step flip-graph soundness (`coreStep_preserves_brent`,
  `ternaryCoreStep_preserves_brent_and_ternary`).
-/

public section

namespace Papers.arxiv_2511_20317

namespace Scheme

section CoreOperators

variable {R : Type*} {m n p : Type*} {r : ℕ}

/-- Signed `U`-flip on indices `(i, j)` with sign `s : R`: replaces
`(U i, V i, W i) + (U j, V j, W j)` by `(U i, V i + s • V j, W i) + (U j, V j, W j - W i)`.
For `s = 1` this is the standard flip (`main.tex:264–271`); for `s = -1` it handles opposite-sign
pairs `U i = -U j` (`main.tex:483`). -/
@[expose]
def flipUSigned [Ring R] (S : Scheme R m n p r) (i j : Fin r) (s : R) : Scheme R m n p r where
  U := S.U
  V := Function.update S.V i (S.V i + s • S.V j)
  W := Function.update S.W j (S.W j - S.W i)

/-- Standard `U`-flip (`main.tex:264–271`): when `i ≠ j` and `U i = U j`, replaces
`V i` by `V i + V j` and `W j` by `W j - W i`, preserving rank and correctness. -/
@[expose]
def flipU [Ring R] (S : Scheme R m n p r) (i j : Fin r) : Scheme R m n p r :=
  S.flipUSigned i j 1

/-- Inverse `U`-flip: replaces `V i` by `V i - V j` and `W j` by `W j + W i`. -/
@[expose]
def flipUInv [Ring R] (S : Scheme R m n p r) (i j : Fin r) : Scheme R m n p r where
  U := S.U
  V := Function.update S.V i (S.V i - S.V j)
  W := Function.update S.W j (S.W j + S.W i)

/-- Signed `U`-flip preserves the trilinear tensor whenever `i ≠ j`, `s * s = 1`, and
`U i = s • U j`. -/
theorem tensorEntry_flipUSigned [CommRing R] (S : Scheme R m n p r) {i j : Fin r} {s : R}
    (hij : i ≠ j) (hs : s * s = 1) (hU : S.U i = s • S.U j)
    (i₁ : m) (i₂ : n) (j₁ : n) (j₂ : p) (k₁ : p) (k₂ : m) :
    (S.flipUSigned i j s).tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ =
      S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ := by
  let f : Fin r → R := fun l ↦ S.U l i₁ i₂ * S.V l j₁ j₂ * S.W l k₁ k₂
  let g : Fin r → R := fun l ↦
    (S.flipUSigned i j s).U l i₁ i₂ * (S.flipUSigned i j s).V l j₁ j₂ *
      (S.flipUSigned i j s).W l k₁ k₂
  change ∑ l : Fin r, g l = ∑ l : Fin r, f l
  have hi_mem : i ∈ (Finset.univ.erase j : Finset (Fin r)) :=
    Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ hi_mem,
    ← Finset.add_sum_erase _ _ hi_mem]
  have hrest :
      ∑ l ∈ (Finset.univ.erase j).erase i, g l = ∑ l ∈ (Finset.univ.erase j).erase i, f l := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hli : l ≠ i := (Finset.mem_erase.mp hl).1
    have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    simp [f, g, flipUSigned, hli, hlj]
  have hpair : g j + g i = f j + f i := by
    have hUpt : S.U i i₁ i₂ = s * S.U j i₁ i₂ := by
      have := congrFun (congrFun hU i₁) i₂
      simpa [Matrix.smul_apply, smul_eq_mul] using this
    have hgj : g j = S.U j i₁ i₂ * S.V j j₁ j₂ * (S.W j k₁ k₂ - S.W i k₁ k₂) := by
      simp [g, flipUSigned, hij.symm]
    have hgi : g i = S.U i i₁ i₂ * (S.V i j₁ j₂ + s * S.V j j₁ j₂) * S.W i k₁ k₂ := by
      simp [g, flipUSigned, hij]
    rw [hgj, hgi]
    simp only [f]
    calc
      S.U j i₁ i₂ * S.V j j₁ j₂ * (S.W j k₁ k₂ - S.W i k₁ k₂) +
          S.U i i₁ i₂ * (S.V i j₁ j₂ + s * S.V j j₁ j₂) * S.W i k₁ k₂
        = S.U j i₁ i₂ * S.V j j₁ j₂ * S.W j k₁ k₂ + S.U i i₁ i₂ * S.V i j₁ j₂ * S.W i k₁ k₂ +
          (s * S.U i i₁ i₂ - S.U j i₁ i₂) * S.V j j₁ j₂ * S.W i k₁ k₂ := by ring
      _ = S.U j i₁ i₂ * S.V j j₁ j₂ * S.W j k₁ k₂ + S.U i i₁ i₂ * S.V i j₁ j₂ * S.W i k₁ k₂ := by
          rw [hUpt, ← mul_assoc, hs, one_mul, sub_self, zero_mul, zero_mul, add_zero]
  rw [← add_assoc, ← add_assoc, hpair, hrest]

/-- Standard `U`-flip preserves the trilinear tensor (`main.tex:264–271`). -/
theorem tensorEntry_flipU [CommRing R] (S : Scheme R m n p r) {i j : Fin r}
    (hij : i ≠ j) (hU : S.U i = S.U j)
    (i₁ : m) (i₂ : n) (j₁ : n) (j₂ : p) (k₁ : p) (k₂ : m) :
    (S.flipU i j).tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ = S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ :=
  tensorEntry_flipUSigned S hij (one_mul 1) (by simpa using hU) i₁ i₂ j₁ j₂ k₁ k₂

/-- Signed `U`-flip preserves the Brent equations. -/
theorem satisfiesBrent_flipUSigned [CommRing R] {S : Scheme R m n p r} {i j : Fin r} {s : R}
    (hij : i ≠ j) (hs : s * s = 1) (hU : S.U i = s • S.U j) (hS : S.SatisfiesBrent) :
    (S.flipUSigned i j s).SatisfiesBrent :=
  (satisfiesBrent_iff_of_tensorEntry_eq (tensorEntry_flipUSigned S hij hs hU)).mpr hS

/-- Standard `U`-flip preserves the Brent equations (`main.tex:264–271`). -/
theorem satisfiesBrent_flipU [CommRing R] {S : Scheme R m n p r} {i j : Fin r}
    (hij : i ≠ j) (hU : S.U i = S.U j) (hS : S.SatisfiesBrent) :
    (S.flipU i j).SatisfiesBrent :=
  (satisfiesBrent_iff_of_tensorEntry_eq (tensorEntry_flipU S hij hU)).mpr hS

/-- Signed `U`-flip preserves ternarity whenever the two updated matrices remain ternary. -/
theorem isTernary_flipUSigned {S : Scheme ℤ m n p r} {i j : Fin r} {s : ℤ}
    (hS : S.IsTernary) (hV : IsTernaryMat (S.V i + s • S.V j))
    (hW : IsTernaryMat (S.W j - S.W i)) :
    (S.flipUSigned i j s).IsTernary := by
  rw [isTernary_iff] at hS ⊢
  refine ⟨hS.1, fun l ↦ ?_, fun l ↦ ?_⟩
  · by_cases hli : l = i
    · subst hli; simpa [flipUSigned] using hV
    · simpa [flipUSigned, hli] using hS.2.1 l
  · by_cases hlj : l = j
    · subst hlj; simpa [flipUSigned] using hW
    · simpa [flipUSigned, hlj] using hS.2.2 l

/-- Standard `U`-flip preserves ternarity whenever `V i + V j` and `W j - W i` remain ternary. -/
theorem isTernary_flipU {S : Scheme ℤ m n p r} {i j : Fin r}
    (hS : S.IsTernary) (hV : IsTernaryMat (S.V i + S.V j))
    (hW : IsTernaryMat (S.W j - S.W i)) :
    (S.flipU i j).IsTernary :=
  isTernary_flipUSigned hS (by simpa using hV) hW

/-- `flipUInv` is the exact inverse of `flipU` for distinct indices `i ≠ j`. -/
theorem flipUInv_flipU [Ring R] (S : Scheme R m n p r) {i j : Fin r} (hij : i ≠ j) :
    (S.flipU i j).flipUInv i j = S := by
  ext l a b
  · rfl
  · by_cases hli : l = i
    · subst hli
      simp [flipUInv, flipU, flipUSigned, hij.symm]
    · simp [flipUInv, flipU, flipUSigned, hli]
  · by_cases hlj : l = j
    · subst hlj
      simp [flipUInv, flipU, flipUSigned, hij]
    · simp [flipUInv, flipU, flipUSigned, hlj]

/-- `flipU` is the exact inverse of `flipUInv` for distinct indices `i ≠ j`. -/
theorem flipU_flipUInv [Ring R] (S : Scheme R m n p r) {i j : Fin r} (hij : i ≠ j) :
    (S.flipUInv i j).flipU i j = S := by
  ext l a b
  · rfl
  · by_cases hli : l = i
    · subst hli
      simp [flipUInv, flipU, flipUSigned, hij.symm]
    · simp [flipUInv, flipU, flipUSigned, hli]
  · by_cases hlj : l = j
    · subst hlj
      simp [flipUInv, flipU, flipUSigned, hij]
    · simp [flipUInv, flipU, flipUSigned, hlj]

/-- Over any ring of characteristic `2` (such as `ZMod 2`), `flipU` is an involution. -/
theorem flipU_involutive_charTwo [Ring R] [CharP R 2] (S : Scheme R m n p r)
    {i j : Fin r} (hij : i ≠ j) :
    (S.flipU i j).flipU i j = S := by
  have htwo : ∀ x : R, x + x = 0 := fun x ↦ by
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    calc
      x + x = (1 + 1) * x := by rw [add_mul, one_mul]
      _ = (2 : R) * x := by norm_num
      _ = 0 := by rw [h2, zero_mul]
  ext l a b
  · rfl
  · by_cases hli : l = i
    · subst hli
      simp only [flipU, flipUSigned, Function.update_self, Function.update_of_ne hij.symm,
        one_smul, Matrix.add_apply]
      rw [add_assoc, htwo, add_zero]
    · simp [flipU, flipUSigned, hli]
  · by_cases hlj : l = j
    · subst hlj
      simp only [flipU, flipUSigned, Function.update_self, Function.update_of_ne hij,
        Matrix.sub_apply]
      rw [sub_sub, htwo, sub_zero]
    · simp [flipU, flipUSigned, hlj]

/-- `V`-flip (via cyclic permutation of `(U, V, W)`, `main.tex:297`). -/
@[expose]
def flipV [Ring R] (S : Scheme R m n p r) (i j : Fin r) : Scheme R m n p r :=
  (S.cycleLeft.flipU i j).cycleRight

/-- `W`-flip (via cyclic permutation of `(U, V, W)`, `main.tex:297`). -/
@[expose]
def flipW [Ring R] (S : Scheme R m n p r) (i j : Fin r) : Scheme R m n p r :=
  (S.cycleRight.flipU i j).cycleLeft

/-- Signed `W`-flip handling both `W i = W j` (`s = 1`) and inverse equality `W i = -W j`
(`s = -1`, `main.tex:563`). -/
@[expose]
def flipWSigned [Ring R] (S : Scheme R m n p r) (i j : Fin r) (s : R) : Scheme R m n p r :=
  (S.cycleRight.flipUSigned i j s).cycleLeft

/-- Dual-direction `U`-flip (modifying `W i += W j`, `V j -= V i`, `main.tex:297`). -/
@[expose]
def flipU' [Ring R] (S : Scheme R m n p r) (i j : Fin r) : Scheme R m n p r :=
  (S.swapVW.flipU i j).swapVW

/-- Dual-direction `V`-flip (`main.tex:297`). -/
@[expose]
def flipV' [Ring R] (S : Scheme R m n p r) (i j : Fin r) : Scheme R m n p r :=
  (S.swapUV.flipU i j).swapUV

/-- Dual-direction `W`-flip (`main.tex:297`). -/
@[expose]
def flipW' [Ring R] (S : Scheme R m n p r) (i j : Fin r) : Scheme R m n p r :=
  (S.swapUW.flipU i j).swapUW

/-- Signed dual-direction `W`-flip handling `W i = s • W j` (`s = ±1`, `main.tex:297, 563`). -/
@[expose]
def flipW'Signed [Ring R] (S : Scheme R m n p r) (i j : Fin r) (s : R) : Scheme R m n p r :=
  (S.swapUW.flipUSigned i j s).swapUW

/-- `V`-flip preserves the Brent equations when `i ≠ j` and `V i = V j`. -/
theorem satisfiesBrent_flipV [CommRing R] {S : Scheme R m n p r} {i j : Fin r}
    (hij : i ≠ j) (hV : S.V i = S.V j) (hS : S.SatisfiesBrent) :
    (S.flipV i j).SatisfiesBrent :=
  satisfiesBrent_cycleRight (satisfiesBrent_flipU hij hV (satisfiesBrent_cycleLeft hS))

/-- `W`-flip preserves the Brent equations when `i ≠ j` and `W i = W j`. -/
theorem satisfiesBrent_flipW [CommRing R] {S : Scheme R m n p r} {i j : Fin r}
    (hij : i ≠ j) (hW : S.W i = S.W j) (hS : S.SatisfiesBrent) :
    (S.flipW i j).SatisfiesBrent :=
  satisfiesBrent_cycleLeft (satisfiesBrent_flipU hij hW (satisfiesBrent_cycleRight hS))

/-- Signed `W`-flip preserves the Brent equations when `i ≠ j`, `s * s = 1`, and
`W i = s • W j` (`main.tex:563`). -/
theorem satisfiesBrent_flipWSigned [CommRing R] {S : Scheme R m n p r} {i j : Fin r} {s : R}
    (hij : i ≠ j) (hs : s * s = 1) (hW : S.W i = s • S.W j) (hS : S.SatisfiesBrent) :
    (S.flipWSigned i j s).SatisfiesBrent :=
  satisfiesBrent_cycleLeft (satisfiesBrent_flipUSigned hij hs hW (satisfiesBrent_cycleRight hS))

/-- Dual-direction `U`-flip preserves the Brent equations when `i ≠ j` and `U i = U j`. -/
theorem satisfiesBrent_flipU' [CommRing R] {S : Scheme R m n p r} {i j : Fin r}
    (hij : i ≠ j) (hU : S.U i = S.U j) (hS : S.SatisfiesBrent) :
    (S.flipU' i j).SatisfiesBrent :=
  satisfiesBrent_swapVW (satisfiesBrent_flipU hij (congrArg Matrix.transpose hU)
    (satisfiesBrent_swapVW hS))

/-- Dual-direction `V`-flip preserves the Brent equations when `i ≠ j` and `V i = V j`. -/
theorem satisfiesBrent_flipV' [CommRing R] {S : Scheme R m n p r} {i j : Fin r}
    (hij : i ≠ j) (hV : S.V i = S.V j) (hS : S.SatisfiesBrent) :
    (S.flipV' i j).SatisfiesBrent :=
  satisfiesBrent_swapUV (satisfiesBrent_flipU hij (congrArg Matrix.transpose hV)
    (satisfiesBrent_swapUV hS))

/-- Dual-direction `W`-flip preserves the Brent equations when `i ≠ j` and `W i = W j`. -/
theorem satisfiesBrent_flipW' [CommRing R] {S : Scheme R m n p r} {i j : Fin r}
    (hij : i ≠ j) (hW : S.W i = S.W j) (hS : S.SatisfiesBrent) :
    (S.flipW' i j).SatisfiesBrent :=
  satisfiesBrent_swapUW (satisfiesBrent_flipU hij (congrArg Matrix.transpose hW)
    (satisfiesBrent_swapUW hS))

/-- Signed dual-direction `W`-flip preserves the Brent equations when `i ≠ j`, `s * s = 1`, and
`W i = s • W j` (`main.tex:297, 563`). -/
theorem satisfiesBrent_flipW'Signed [CommRing R] {S : Scheme R m n p r} {i j : Fin r} {s : R}
    (hij : i ≠ j) (hs : s * s = 1) (hW : S.W i = s • S.W j) (hS : S.SatisfiesBrent) :
    (S.flipW'Signed i j s).SatisfiesBrent :=
  satisfiesBrent_swapUW (satisfiesBrent_flipUSigned hij hs (congrArg Matrix.transpose hW)
    (satisfiesBrent_swapUW hS))

/-- `V`-flip preserves ternarity when `W i + W j` and `U j - U i` are ternary. -/
theorem isTernary_flipV {S : Scheme ℤ m n p r} {i j : Fin r}
    (hS : S.IsTernary) (hW : IsTernaryMat (S.W i + S.W j))
    (hU : IsTernaryMat (S.U j - S.U i)) :
    (S.flipV i j).IsTernary :=
  isTernary_cycleRight (isTernary_flipU (isTernary_cycleLeft hS) hW hU)

/-- Signed `W`-flip preserves ternarity when `U i + s • U j` and `V j - V i` are ternary. -/
theorem isTernary_flipWSigned {S : Scheme ℤ m n p r} {i j : Fin r} {s : ℤ}
    (hS : S.IsTernary) (hU : IsTernaryMat (S.U i + s • S.U j))
    (hV : IsTernaryMat (S.V j - S.V i)) :
    (S.flipWSigned i j s).IsTernary :=
  isTernary_cycleLeft (isTernary_flipUSigned (isTernary_cycleRight hS) hU hV)

/-- `W`-flip preserves ternarity when `U i + U j` and `V j - V i` are ternary. -/
theorem isTernary_flipW {S : Scheme ℤ m n p r} {i j : Fin r}
    (hS : S.IsTernary) (hU : IsTernaryMat (S.U i + S.U j))
    (hV : IsTernaryMat (S.V j - S.V i)) :
    (S.flipW i j).IsTernary :=
  isTernary_flipWSigned hS (by simpa using hU) hV

/-- Dual-direction `U`-flip preserves ternarity when `W i + W j` and `V j - V i` are ternary. -/
theorem isTernary_flipU' {S : Scheme ℤ m n p r} {i j : Fin r}
    (hS : S.IsTernary) (hW : IsTernaryMat (S.W i + S.W j))
    (hV : IsTernaryMat (S.V j - S.V i)) :
    (S.flipU' i j).IsTernary :=
  isTernary_swapVW (isTernary_flipU (isTernary_swapVW hS)
    (fun a b ↦ hW b a) (fun a b ↦ hV b a))

/-- Dual-direction `V`-flip preserves ternarity when `U i + U j` and `W j - W i` are ternary. -/
theorem isTernary_flipV' {S : Scheme ℤ m n p r} {i j : Fin r}
    (hS : S.IsTernary) (hU : IsTernaryMat (S.U i + S.U j))
    (hW : IsTernaryMat (S.W j - S.W i)) :
    (S.flipV' i j).IsTernary :=
  isTernary_swapUV (isTernary_flipU (isTernary_swapUV hS)
    (fun a b ↦ hU b a) (fun a b ↦ hW b a))

/-- Signed dual-direction `W`-flip preserves ternarity when `V i + s • V j` and `U j - U i` are
ternary. -/
theorem isTernary_flipW'Signed {S : Scheme ℤ m n p r} {i j : Fin r} {s : ℤ}
    (hS : S.IsTernary) (hV : IsTernaryMat (S.V i + s • S.V j))
    (hU : IsTernaryMat (S.U j - S.U i)) :
    (S.flipW'Signed i j s).IsTernary :=
  isTernary_swapUW (isTernary_flipUSigned (isTernary_swapUW hS)
    (fun a b ↦ hV b a) (fun a b ↦ hU b a))

/-- Dual-direction `W`-flip preserves ternarity when `V i + V j` and `U j - U i` are ternary. -/
theorem isTernary_flipW' {S : Scheme ℤ m n p r} {i j : Fin r}
    (hS : S.IsTernary) (hV : IsTernaryMat (S.V i + S.V j))
    (hU : IsTernaryMat (S.U j - S.U i)) :
    (S.flipW' i j).IsTernary :=
  isTernary_flipW'Signed hS (by simpa using hV) hU

/-- The `plus` operator (`main.tex:273–279`), expanding rank `r` to `r + 1` by replacing
`uᵢ ⊗ vᵢ ⊗ wᵢ + uⱼ ⊗ vⱼ ⊗ wⱼ` with
`uᵢ ⊗ (vᵢ + vⱼ) ⊗ wᵢ + uᵢ ⊗ vⱼ ⊗ (wⱼ - wᵢ) + (uⱼ - uᵢ) ⊗ vⱼ ⊗ wⱼ`. -/
@[expose]
def plusU [Ring R] (S : Scheme R m n p r) (i j : Fin r) : Scheme R m n p (r + 1) where
  U := Fin.lastCases (S.U j - S.U i) (Function.update S.U j (S.U i))
  V := Fin.lastCases (S.V j) (Function.update S.V i (S.V i + S.V j))
  W := Fin.lastCases (S.W j) (Function.update S.W j (S.W j - S.W i))

/-- `plusU` preserves the trilinear tensor for any distinct `i ≠ j` (`main.tex:273–279`). -/
theorem tensorEntry_plusU [CommRing R] (S : Scheme R m n p r) {i j : Fin r} (hij : i ≠ j)
    (i₁ : m) (i₂ : n) (j₁ : n) (j₂ : p) (k₁ : p) (k₂ : m) :
    (S.plusU i j).tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ = S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ := by
  let f : Fin r → R := fun l ↦ S.U l i₁ i₂ * S.V l j₁ j₂ * S.W l k₁ k₂
  let g : Fin r → R := fun l ↦
    (S.plusU i j).U (Fin.castSucc l) i₁ i₂ * (S.plusU i j).V (Fin.castSucc l) j₁ j₂ *
      (S.plusU i j).W (Fin.castSucc l) k₁ k₂
  have hsplit : (S.plusU i j).tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ =
      (∑ l : Fin r, g l) +
        (S.U j i₁ i₂ - S.U i i₁ i₂) * S.V j j₁ j₂ * S.W j k₁ k₂ := by
    rw [tensorEntry_eq_sum, Fin.sum_univ_castSucc]
    simp [g, plusU]
  rw [hsplit]
  change (∑ l : Fin r, g l) + (S.U j i₁ i₂ - S.U i i₁ i₂) * S.V j j₁ j₂ * S.W j k₁ k₂ =
    ∑ l : Fin r, f l
  have hi_mem : i ∈ (Finset.univ.erase j : Finset (Fin r)) :=
    Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ hi_mem,
    ← Finset.add_sum_erase _ _ hi_mem]
  have hrest :
      ∑ l ∈ (Finset.univ.erase j).erase i, g l = ∑ l ∈ (Finset.univ.erase j).erase i, f l := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hli : l ≠ i := (Finset.mem_erase.mp hl).1
    have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    simp [f, g, plusU, hli, hlj]
  have hgj : g j = S.U i i₁ i₂ * S.V j j₁ j₂ * (S.W j k₁ k₂ - S.W i k₁ k₂) := by
    simp [g, plusU, hij.symm]
  have hgi : g i = S.U i i₁ i₂ * (S.V i j₁ j₂ + S.V j j₁ j₂) * S.W i k₁ k₂ := by
    simp [g, plusU, hij]
  rw [hgj, hgi, hrest]
  simp only [f]
  ring

/-- `plusU` preserves the Brent equations (`main.tex:273–279`). -/
theorem satisfiesBrent_plusU [CommRing R] {S : Scheme R m n p r} {i j : Fin r}
    (hij : i ≠ j) (hS : S.SatisfiesBrent) :
    (S.plusU i j).SatisfiesBrent :=
  (satisfiesBrent_iff_of_tensorEntry_eq (tensorEntry_plusU S hij)).mpr hS

/-- `plusU` preserves ternarity whenever `U j - U i`, `V i + V j`, and `W j - W i` are ternary. -/
theorem isTernary_plusU {S : Scheme ℤ m n p r} {i j : Fin r}
    (hS : S.IsTernary) (hU : IsTernaryMat (S.U j - S.U i))
    (hV : IsTernaryMat (S.V i + S.V j)) (hW : IsTernaryMat (S.W j - S.W i)) :
    (S.plusU i j).IsTernary := by
  rw [isTernary_iff] at hS ⊢
  refine ⟨fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun k ↦ ?_) l
    · simpa [plusU] using hU
    · by_cases hkj : k = j
      · subst hkj; simpa [plusU] using hS.1 i
      · simpa [plusU, hkj] using hS.1 k
  · refine Fin.lastCases ?_ (fun k ↦ ?_) l
    · simpa [plusU] using hS.2.1 j
    · by_cases hki : k = i
      · subst hki; simpa [plusU] using hV
      · simpa [plusU, hki] using hS.2.1 k
  · refine Fin.lastCases ?_ (fun k ↦ ?_) l
    · simpa [plusU] using hS.2.2 j
    · by_cases hkj : k = j
      · subst hkj; simpa [plusU] using hW
      · simpa [plusU, hkj] using hS.2.2 k

/-- `plusU` creates a `U`-flip candidate pair at `(castSucc i, castSucc j)`. -/
theorem plusU_creates_flipU_pair [Ring R] (S : Scheme R m n p r) {i j : Fin r} (hij : i ≠ j) :
    (S.plusU i j).U (Fin.castSucc i) = (S.plusU i j).U (Fin.castSucc j) := by
  simp [plusU, hij]

/-- Cyclic variants `plusV` and `plusW` (`main.tex:297`). -/
@[expose]
def plusV [Ring R] (S : Scheme R m n p r) (i j : Fin r) : Scheme R m n p (r + 1) :=
  (S.cycleLeft.plusU i j).cycleRight

/-- `W`-oriented `plus` operator (`main.tex:297`). -/
@[expose]
def plusW [Ring R] (S : Scheme R m n p r) (i j : Fin r) : Scheme R m n p (r + 1) :=
  (S.cycleRight.plusU i j).cycleLeft

/-- `plusV` preserves the Brent equations. -/
theorem satisfiesBrent_plusV [CommRing R] {S : Scheme R m n p r} {i j : Fin r}
    (hij : i ≠ j) (hS : S.SatisfiesBrent) : (S.plusV i j).SatisfiesBrent :=
  satisfiesBrent_cycleRight (satisfiesBrent_plusU hij (satisfiesBrent_cycleLeft hS))

/-- `plusW` preserves the Brent equations. -/
theorem satisfiesBrent_plusW [CommRing R] {S : Scheme R m n p r} {i j : Fin r}
    (hij : i ≠ j) (hS : S.SatisfiesBrent) : (S.plusW i j).SatisfiesBrent :=
  satisfiesBrent_cycleLeft (satisfiesBrent_plusU hij (satisfiesBrent_cycleRight hS))

/-- Swapped-`VW` `plus` operator (`main.tex:273–279, 297`). -/
@[expose]
def plusU' [Ring R] (S : Scheme R m n p r) (i j : Fin r) : Scheme R m n p (r + 1) :=
  (S.swapVW.plusU i j).swapVW

/-- Swapped-`UV` `plus` operator (`main.tex:273–279, 297`). -/
@[expose]
def plusV' [Ring R] (S : Scheme R m n p r) (i j : Fin r) : Scheme R m n p (r + 1) :=
  (S.swapUV.plusU i j).swapUV

/-- Swapped-`UW` `plus` operator (`main.tex:273–279, 297`). -/
@[expose]
def plusW' [Ring R] (S : Scheme R m n p r) (i j : Fin r) : Scheme R m n p (r + 1) :=
  (S.swapUW.plusU i j).swapUW

/-- `plusU'` preserves the Brent equations. -/
theorem satisfiesBrent_plusU' [CommRing R] {S : Scheme R m n p r} {i j : Fin r}
    (hij : i ≠ j) (hS : S.SatisfiesBrent) : (S.plusU' i j).SatisfiesBrent :=
  satisfiesBrent_swapVW (satisfiesBrent_plusU hij (satisfiesBrent_swapVW hS))

/-- `plusV'` preserves the Brent equations. -/
theorem satisfiesBrent_plusV' [CommRing R] {S : Scheme R m n p r} {i j : Fin r}
    (hij : i ≠ j) (hS : S.SatisfiesBrent) : (S.plusV' i j).SatisfiesBrent :=
  satisfiesBrent_swapUV (satisfiesBrent_plusU hij (satisfiesBrent_swapUV hS))

/-- `plusW'` preserves the Brent equations. -/
theorem satisfiesBrent_plusW' [CommRing R] {S : Scheme R m n p r} {i j : Fin r}
    (hij : i ≠ j) (hS : S.SatisfiesBrent) : (S.plusW' i j).SatisfiesBrent :=
  satisfiesBrent_swapUW (satisfiesBrent_plusU hij (satisfiesBrent_swapUW hS))

/-- `plusV` preserves ternarity. -/
theorem isTernary_plusV {S : Scheme ℤ m n p r} {i j : Fin r}
    (hS : S.IsTernary) (hV : IsTernaryMat (S.V j - S.V i))
    (hW : IsTernaryMat (S.W i + S.W j)) (hU : IsTernaryMat (S.U j - S.U i)) :
    (S.plusV i j).IsTernary :=
  isTernary_cycleRight (isTernary_plusU (isTernary_cycleLeft hS) hV hW hU)

/-- `plusW` preserves ternarity. -/
theorem isTernary_plusW {S : Scheme ℤ m n p r} {i j : Fin r}
    (hS : S.IsTernary) (hW : IsTernaryMat (S.W j - S.W i))
    (hU : IsTernaryMat (S.U i + S.U j)) (hV : IsTernaryMat (S.V j - S.V i)) :
    (S.plusW i j).IsTernary :=
  isTernary_cycleLeft (isTernary_plusU (isTernary_cycleRight hS) hW hU hV)

/-- `plusU'` preserves ternarity. -/
theorem isTernary_plusU' {S : Scheme ℤ m n p r} {i j : Fin r}
    (hS : S.IsTernary) (hU : IsTernaryMat (S.U j - S.U i))
    (hW : IsTernaryMat (S.W i + S.W j)) (hV : IsTernaryMat (S.V j - S.V i)) :
    (S.plusU' i j).IsTernary :=
  isTernary_swapVW (isTernary_plusU (isTernary_swapVW hS)
    (fun a b ↦ hU b a) (fun a b ↦ hW b a) (fun a b ↦ hV b a))

/-- `plusV'` preserves ternarity. -/
theorem isTernary_plusV' {S : Scheme ℤ m n p r} {i j : Fin r}
    (hS : S.IsTernary) (hV : IsTernaryMat (S.V j - S.V i))
    (hU : IsTernaryMat (S.U i + S.U j)) (hW : IsTernaryMat (S.W j - S.W i)) :
    (S.plusV' i j).IsTernary :=
  isTernary_swapUV (isTernary_plusU (isTernary_swapUV hS)
    (fun a b ↦ hV b a) (fun a b ↦ hU b a) (fun a b ↦ hW b a))

/-- `plusW'` preserves ternarity. -/
theorem isTernary_plusW' {S : Scheme ℤ m n p r} {i j : Fin r}
    (hS : S.IsTernary) (hW : IsTernaryMat (S.W j - S.W i))
    (hV : IsTernaryMat (S.V i + S.V j)) (hU : IsTernaryMat (S.U j - S.U i)) :
    (S.plusW' i j).IsTernary :=
  isTernary_swapUW (isTernary_plusU (isTernary_swapUW hS)
    (fun a b ↦ hW b a) (fun a b ↦ hV b a) (fun a b ↦ hU b a))

/-- The `split` operator (`main.tex:281–287`), expanding rank `r` to `r + 1` by replacing
`uᵢ ⊗ vᵢ ⊗ wᵢ + uⱼ ⊗ vⱼ ⊗ wⱼ` with
`uⱼ ⊗ vᵢ ⊗ wᵢ + uⱼ ⊗ vⱼ ⊗ wⱼ + (uᵢ - uⱼ) ⊗ vᵢ ⊗ wᵢ`. -/
@[expose]
def splitU [Ring R] (S : Scheme R m n p r) (i j : Fin r) : Scheme R m n p (r + 1) where
  U := Fin.lastCases (S.U i - S.U j) (Function.update S.U i (S.U j))
  V := Fin.lastCases (S.V i) S.V
  W := Fin.lastCases (S.W i) S.W

/-- `splitU` preserves the trilinear tensor (`main.tex:281–287`). -/
theorem tensorEntry_splitU [CommRing R] (S : Scheme R m n p r) (i j : Fin r)
    (i₁ : m) (i₂ : n) (j₁ : n) (j₂ : p) (k₁ : p) (k₂ : m) :
    (S.splitU i j).tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ = S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ := by
  let f : Fin r → R := fun l ↦ S.U l i₁ i₂ * S.V l j₁ j₂ * S.W l k₁ k₂
  let g : Fin r → R := fun l ↦
    (S.splitU i j).U (Fin.castSucc l) i₁ i₂ * (S.splitU i j).V (Fin.castSucc l) j₁ j₂ *
      (S.splitU i j).W (Fin.castSucc l) k₁ k₂
  have hsplit : (S.splitU i j).tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ =
      (∑ l : Fin r, g l) +
        (S.U i i₁ i₂ - S.U j i₁ i₂) * S.V i j₁ j₂ * S.W i k₁ k₂ := by
    rw [tensorEntry_eq_sum, Fin.sum_univ_castSucc]
    simp [g, splitU]
  rw [hsplit]
  change (∑ l : Fin r, g l) + (S.U i i₁ i₂ - S.U j i₁ i₂) * S.V i j₁ j₂ * S.W i k₁ k₂ =
    ∑ l : Fin r, f l
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ l ∈ Finset.univ.erase i, g l = ∑ l ∈ Finset.univ.erase i, f l := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hli : l ≠ i := (Finset.mem_erase.mp hl).1
    simp [f, g, splitU, hli]
  have hgi : g i = S.U j i₁ i₂ * S.V i j₁ j₂ * S.W i k₁ k₂ := by
    simp [g, splitU]
  rw [hgi, hrest]
  simp only [f]
  ring

/-- `splitU` preserves the Brent equations (`main.tex:281–287`). -/
theorem satisfiesBrent_splitU [CommRing R] {S : Scheme R m n p r} (i j : Fin r)
    (hS : S.SatisfiesBrent) : (S.splitU i j).SatisfiesBrent :=
  (satisfiesBrent_iff_of_tensorEntry_eq (tensorEntry_splitU S i j)).mpr hS

/-- `splitU` preserves ternarity whenever `U i - U j` is ternary. -/
theorem isTernary_splitU {S : Scheme ℤ m n p r} {i j : Fin r}
    (hS : S.IsTernary) (hU : IsTernaryMat (S.U i - S.U j)) :
    (S.splitU i j).IsTernary := by
  rw [isTernary_iff] at hS ⊢
  refine ⟨fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun k ↦ ?_) l
    · simpa [splitU] using hU
    · by_cases hki : k = i
      · subst hki; simpa [splitU] using hS.1 j
      · simpa [splitU, hki] using hS.1 k
  · refine Fin.lastCases ?_ (fun k ↦ ?_) l
    · simpa [splitU] using hS.2.1 i
    · simpa [splitU] using hS.2.1 k
  · refine Fin.lastCases ?_ (fun k ↦ ?_) l
    · simpa [splitU] using hS.2.2 i
    · simpa [splitU] using hS.2.2 k

/-- `splitU` creates a `U`-flip candidate pair at `(castSucc i, castSucc j)`. -/
theorem splitU_creates_flipU_pair [Ring R] (S : Scheme R m n p r) (i j : Fin r) :
    (S.splitU i j).U (Fin.castSucc i) = (S.splitU i j).U (Fin.castSucc j) := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp [splitU, Ne.symm hij]

/-- `V`-oriented `split` operator (`main.tex:297`). -/
@[expose]
def splitV [Ring R] (S : Scheme R m n p r) (i j : Fin r) : Scheme R m n p (r + 1) :=
  (S.cycleLeft.splitU i j).cycleRight

/-- `W`-oriented `split` operator (`main.tex:297`). -/
@[expose]
def splitW [Ring R] (S : Scheme R m n p r) (i j : Fin r) : Scheme R m n p (r + 1) :=
  (S.cycleRight.splitU i j).cycleLeft

/-- `splitV` preserves the Brent equations. -/
theorem satisfiesBrent_splitV [CommRing R] {S : Scheme R m n p r} (i j : Fin r)
    (hS : S.SatisfiesBrent) : (S.splitV i j).SatisfiesBrent :=
  satisfiesBrent_cycleRight (satisfiesBrent_splitU i j (satisfiesBrent_cycleLeft hS))

/-- `splitW` preserves the Brent equations. -/
theorem satisfiesBrent_splitW [CommRing R] {S : Scheme R m n p r} (i j : Fin r)
    (hS : S.SatisfiesBrent) : (S.splitW i j).SatisfiesBrent :=
  satisfiesBrent_cycleLeft (satisfiesBrent_splitU i j (satisfiesBrent_cycleRight hS))

/-- `splitV` preserves ternarity whenever `V i - V j` is ternary. -/
theorem isTernary_splitV {S : Scheme ℤ m n p r} {i j : Fin r}
    (hS : S.IsTernary) (hV : IsTernaryMat (S.V i - S.V j)) :
    (S.splitV i j).IsTernary :=
  isTernary_cycleRight (isTernary_splitU (isTernary_cycleLeft hS) hV)

/-- `splitW` preserves ternarity whenever `W i - W j` is ternary. -/
theorem isTernary_splitW {S : Scheme ℤ m n p r} {i j : Fin r}
    (hS : S.IsTernary) (hW : IsTernaryMat (S.W i - S.W j)) :
    (S.splitW i j).IsTernary :=
  isTernary_cycleLeft (isTernary_splitU (isTernary_cycleRight hS) hW)

/-- The `reduction` operator (`main.tex:289–294`), decreasing rank from `r + 1` to `r` by combining
term `j : Fin (r + 1)` into the distinct term `j.succAbove i` when `U (j.succAbove i) = U j` and
`V (j.succAbove i) = V j`, replacing `W (j.succAbove i)` by `W (j.succAbove i) + W j`. -/
@[expose]
def reduceUV [Add R] (S : Scheme R m n p (r + 1)) (i : Fin r) (j : Fin (r + 1)) :
    Scheme R m n p r where
  U k := S.U (j.succAbove k)
  V k := S.V (j.succAbove k)
  W := Function.update (fun k ↦ S.W (j.succAbove k)) i (S.W (j.succAbove i) + S.W j)

/-- `reduceUV` preserves the trilinear tensor when `U (j.succAbove i) = U j` and
`V (j.succAbove i) = V j` (`main.tex:289–294`). -/
theorem tensorEntry_reduceUV [Semiring R] (S : Scheme R m n p (r + 1))
    (i : Fin r) (j : Fin (r + 1))
    (hU : S.U (j.succAbove i) = S.U j) (hV : S.V (j.succAbove i) = S.V j)
    (i₁ : m) (i₂ : n) (j₁ : n) (j₂ : p) (k₁ : p) (k₂ : m) :
    (S.reduceUV i j).tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ = S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ := by
  let f : Fin (r + 1) → R := fun l ↦ S.U l i₁ i₂ * S.V l j₁ j₂ * S.W l k₁ k₂
  let g : Fin r → R := fun k ↦
    (S.reduceUV i j).U k i₁ i₂ * (S.reduceUV i j).V k j₁ j₂ * (S.reduceUV i j).W k k₁ k₂
  change ∑ k : Fin r, g k = ∑ l : Fin (r + 1), f l
  rw [Fin.sum_univ_succAbove f j, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest :
      ∑ k ∈ Finset.univ.erase i, g k =
        ∑ k ∈ Finset.univ.erase i, f (j.succAbove k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [f, g, reduceUV, hki]
  have hgi : g i = f j + f (j.succAbove i) := by
    have hUpt : S.U (j.succAbove i) i₁ i₂ = S.U j i₁ i₂ := congrFun (congrFun hU i₁) i₂
    have hVpt : S.V (j.succAbove i) j₁ j₂ = S.V j j₁ j₂ := congrFun (congrFun hV j₁) j₂
    simp only [g, f, reduceUV, Function.update_self, Matrix.add_apply]
    rw [mul_add, add_comm, ← hUpt, ← hVpt]
  rw [hgi, hrest, add_assoc]

/-- `reduceUV` preserves the Brent equations (`main.tex:289–294`). -/
theorem satisfiesBrent_reduceUV [Semiring R] {S : Scheme R m n p (r + 1)}
    {i : Fin r} {j : Fin (r + 1)}
    (hU : S.U (j.succAbove i) = S.U j) (hV : S.V (j.succAbove i) = S.V j)
    (hS : S.SatisfiesBrent) : (S.reduceUV i j).SatisfiesBrent :=
  (satisfiesBrent_iff_of_tensorEntry_eq (tensorEntry_reduceUV S i j hU hV)).mpr hS

/-- `reduceUV` preserves ternarity when `W (j.succAbove i) + W j` is ternary. -/
theorem isTernary_reduceUV {S : Scheme ℤ m n p (r + 1)} {i : Fin r} {j : Fin (r + 1)}
    (hS : S.IsTernary) (hW : IsTernaryMat (S.W (j.succAbove i) + S.W j)) :
    (S.reduceUV i j).IsTernary := by
  rw [isTernary_iff] at hS ⊢
  refine ⟨fun k ↦ hS.1 (j.succAbove k), fun k ↦ hS.2.1 (j.succAbove k), fun k ↦ ?_⟩
  by_cases hki : k = i
  · subst hki; simpa [reduceUV] using hW
  · simpa [reduceUV, hki] using hS.2.2 (j.succAbove k)

/-- `VW`-reduction (combining `U` when `V` and `W` match, `main.tex:297`). -/
@[expose]
def reduceVW [Add R] (S : Scheme R m n p (r + 1)) (i : Fin r) (j : Fin (r + 1)) :
    Scheme R m n p r :=
  (S.cycleLeft.reduceUV i j).cycleRight

/-- `WU`-reduction (combining `V` when `W` and `U` match, `main.tex:297`). -/
@[expose]
def reduceWU [Add R] (S : Scheme R m n p (r + 1)) (i : Fin r) (j : Fin (r + 1)) :
    Scheme R m n p r :=
  (S.cycleRight.reduceUV i j).cycleLeft

/-- `reduceVW` preserves the Brent equations. -/
theorem satisfiesBrent_reduceVW [CommSemiring R] {S : Scheme R m n p (r + 1)}
    {i : Fin r} {j : Fin (r + 1)}
    (hV : S.V (j.succAbove i) = S.V j) (hW : S.W (j.succAbove i) = S.W j)
    (hS : S.SatisfiesBrent) : (S.reduceVW i j).SatisfiesBrent :=
  satisfiesBrent_cycleRight (satisfiesBrent_reduceUV hV hW (satisfiesBrent_cycleLeft hS))

/-- `reduceWU` preserves the Brent equations. -/
theorem satisfiesBrent_reduceWU [CommSemiring R] {S : Scheme R m n p (r + 1)}
    {i : Fin r} {j : Fin (r + 1)}
    (hW : S.W (j.succAbove i) = S.W j) (hU : S.U (j.succAbove i) = S.U j)
    (hS : S.SatisfiesBrent) : (S.reduceWU i j).SatisfiesBrent :=
  satisfiesBrent_cycleLeft (satisfiesBrent_reduceUV hW hU (satisfiesBrent_cycleRight hS))

/-- `reduceVW` preserves ternarity when `U (j.succAbove i) + U j` is ternary. -/
theorem isTernary_reduceVW {S : Scheme ℤ m n p (r + 1)} {i : Fin r} {j : Fin (r + 1)}
    (hS : S.IsTernary) (hU : IsTernaryMat (S.U (j.succAbove i) + S.U j)) :
    (S.reduceVW i j).IsTernary :=
  isTernary_cycleRight (isTernary_reduceUV (isTernary_cycleLeft hS) hU)

/-- `reduceWU` preserves ternarity when `V (j.succAbove i) + V j` is ternary. -/
theorem isTernary_reduceWU {S : Scheme ℤ m n p (r + 1)} {i : Fin r} {j : Fin (r + 1)}
    (hS : S.IsTernary) (hV : IsTernaryMat (S.V (j.succAbove i) + S.V j)) :
    (S.reduceWU i j).IsTernary :=
  isTernary_cycleLeft (isTernary_reduceUV (isTernary_cycleRight hS) hV)

/-- Remove a single rank-one term `j : Fin (r + 1)` from a scheme. -/
@[expose]
def removeZeroTerm (S : Scheme R m n p (r + 1)) (j : Fin (r + 1)) : Scheme R m n p r where
  U k := S.U (j.succAbove k)
  V k := S.V (j.succAbove k)
  W k := S.W (j.succAbove k)

/-- Removing a term whose `U`, `V`, or `W` matrix is zero preserves the trilinear tensor. -/
theorem tensorEntry_removeZeroTerm [Semiring R] (S : Scheme R m n p (r + 1)) (j : Fin (r + 1))
    (hzero : S.U j = 0 ∨ S.V j = 0 ∨ S.W j = 0)
    (i₁ : m) (i₂ : n) (j₁ : n) (j₂ : p) (k₁ : p) (k₂ : m) :
    (S.removeZeroTerm j).tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ = S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ := by
  symm
  rw [tensorEntry_eq_sum, Fin.sum_univ_succAbove _ j]
  have hj : S.U j i₁ i₂ * S.V j j₁ j₂ * S.W j k₁ k₂ = 0 := by
    rcases hzero with h | h | h <;> simp [h]
  rw [hj, zero_add]
  rfl

/-- Removing a zero rank-one term preserves the Brent equations. -/
theorem satisfiesBrent_removeZeroTerm [Semiring R] {S : Scheme R m n p (r + 1)} {j : Fin (r + 1)}
    (hzero : S.U j = 0 ∨ S.V j = 0 ∨ S.W j = 0) (hS : S.SatisfiesBrent) :
    (S.removeZeroTerm j).SatisfiesBrent :=
  (satisfiesBrent_iff_of_tensorEntry_eq (tensorEntry_removeZeroTerm S j hzero)).mpr hS

/-- Removing any term preserves ternarity. -/
theorem isTernary_removeZeroTerm {S : Scheme ℤ m n p (r + 1)} (j : Fin (r + 1))
    (hS : S.IsTernary) : (S.removeZeroTerm j).IsTernary := by
  rw [isTernary_iff] at hS ⊢
  exact ⟨fun k ↦ hS.1 (j.succAbove k), fun k ↦ hS.2.1 (j.succAbove k),
    fun k ↦ hS.2.2 (j.succAbove k)⟩

/-- Prune all zero rank-one terms (`U l = 0 ∨ V l = 0 ∨ W l = 0`), returning a scheme of rank
`r' ≤ r` (`main.tex:301`). -/
noncomputable def pruneZeros [Zero R] (S : Scheme R m n p r) : Σ r' : ℕ, Scheme R m n p r' := by
  classical
  let s : Finset (Fin r) := Finset.univ.filter fun l ↦ S.U l ≠ 0 ∧ S.V l ≠ 0 ∧ S.W l ≠ 0
  let e : Fin s.card ≃ s := s.equivFin.symm
  exact ⟨s.card, ⟨fun k ↦ S.U (e k).1, fun k ↦ S.V (e k).1, fun k ↦ S.W (e k).1⟩⟩

/-- Pruning zero terms never increases rank. -/
theorem pruneZeros_rank_le [Zero R] (S : Scheme R m n p r) : S.pruneZeros.1 ≤ r := by
  classical
  simpa [pruneZeros] using Finset.card_filter_le (Finset.univ : Finset (Fin r))
    (fun l ↦ S.U l ≠ 0 ∧ S.V l ≠ 0 ∧ S.W l ≠ 0)

/-- Pruning zero terms preserves the trilinear tensor. -/
theorem tensorEntry_pruneZeros [Semiring R] (S : Scheme R m n p r)
    (i₁ : m) (i₂ : n) (j₁ : n) (j₂ : p) (k₁ : p) (k₂ : m) :
    S.pruneZeros.2.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ = S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ := by
  classical
  let s : Finset (Fin r) := Finset.univ.filter fun l ↦ S.U l ≠ 0 ∧ S.V l ≠ 0 ∧ S.W l ≠ 0
  let f : Fin r → R := fun l ↦ S.U l i₁ i₂ * S.V l j₁ j₂ * S.W l k₁ k₂
  change ∑ k : Fin s.card, f (s.equivFin.symm k).1 = ∑ l : Fin r, f l
  rw [Equiv.sum_comp s.equivFin.symm (fun x : s ↦ f x.1), Finset.sum_coe_sort s f]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_
  have hnot : ¬(S.U l ≠ 0 ∧ S.V l ≠ 0 ∧ S.W l ≠ 0) := fun h ↦
    hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
  by_cases hU : S.U l = 0
  · simp [f, hU]
  · by_cases hV : S.V l = 0
    · simp [f, hV]
    · by_cases hW : S.W l = 0
      · simp [f, hW]
      · exact absurd ⟨hU, hV, hW⟩ hnot

/-- Pruning zero terms preserves the Brent equations (`main.tex:301`). -/
theorem satisfiesBrent_pruneZeros [Semiring R] {S : Scheme R m n p r} (hS : S.SatisfiesBrent) :
    S.pruneZeros.2.SatisfiesBrent :=
  (satisfiesBrent_iff_of_tensorEntry_eq (tensorEntry_pruneZeros S)).mpr hS

/-- Pruning zero terms preserves ternarity. -/
theorem isTernary_pruneZeros {S : Scheme ℤ m n p r} (hS : S.IsTernary) :
    S.pruneZeros.2.IsTernary := by
  classical
  rw [isTernary_iff] at hS ⊢
  exact ⟨fun _ ↦ hS.1 _, fun _ ↦ hS.2.1 _, fun _ ↦ hS.2.2 _⟩

end CoreOperators

section FlipGraphRelations

variable {R : Type*} {m n p : Type*}

/-- Dynamic-rank scheme of fixed matrix format `(m, n, p)`. -/
abbrev DynScheme (R : Type*) (m n p : Type*) := Σ r : ℕ, Scheme R m n p r

/-- Single rank-preserving flip edge in the flip graph (`main.tex:134, 264–297`), covering all
six factor orientations and signed `W`-flips. -/
inductive FlipStep [Ring R] : ∀ {r : ℕ}, Scheme R m n p r → Scheme R m n p r → Prop
  | flipU {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) (hij : i ≠ j) (hU : S.U i = S.U j) :
      FlipStep S (S.flipU i j)
  | flipV {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) (hij : i ≠ j) (hV : S.V i = S.V j) :
      FlipStep S (S.flipV i j)
  | flipW {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) (hij : i ≠ j) (hW : S.W i = S.W j) :
      FlipStep S (S.flipW i j)
  | flipWSigned {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) (s : R)
      (hij : i ≠ j) (hs : s * s = 1) (hW : S.W i = s • S.W j) :
      FlipStep S (S.flipWSigned i j s)
  | flipU' {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) (hij : i ≠ j) (hU : S.U i = S.U j) :
      FlipStep S (S.flipU' i j)
  | flipV' {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) (hij : i ≠ j) (hV : S.V i = S.V j) :
      FlipStep S (S.flipV' i j)
  | flipW' {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) (hij : i ≠ j) (hW : S.W i = S.W j) :
      FlipStep S (S.flipW' i j)
  | flipW'Signed {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) (s : R)
      (hij : i ≠ j) (hs : s * s = 1) (hW : S.W i = s • S.W j) :
      FlipStep S (S.flipW'Signed i j s)

/-- Single ternary-safe flip edge in the ternary flip graph (`main.tex:255, 264–297`). -/
def TernaryFlipStep {r : ℕ} (S₁ S₂ : Scheme ℤ m n p r) : Prop :=
  FlipStep S₁ S₂ ∧ S₂.IsTernary

/-- Characterization of `TernaryFlipStep`. -/
theorem ternaryFlipStep_iff {r : ℕ} (S₁ S₂ : Scheme ℤ m n p r) :
    TernaryFlipStep S₁ S₂ ↔ FlipStep S₁ S₂ ∧ S₂.IsTernary :=
  Iff.rfl

/-- Single core-operator step (`flip`, `plus`, `split`, `reduce`, `removeZeroTerm`) on
dynamic-rank schemes of format `(m, n, p)` (`main.tex:261–298`). -/
inductive CoreStep [Ring R] : DynScheme R m n p → DynScheme R m n p → Prop
  | flip {r : ℕ} {S₁ S₂ : Scheme R m n p r} (h : FlipStep S₁ S₂) : CoreStep ⟨r, S₁⟩ ⟨r, S₂⟩
  | plusU {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) (hij : i ≠ j) :
      CoreStep ⟨r, S⟩ ⟨r + 1, S.plusU i j⟩
  | plusV {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) (hij : i ≠ j) :
      CoreStep ⟨r, S⟩ ⟨r + 1, S.plusV i j⟩
  | plusW {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) (hij : i ≠ j) :
      CoreStep ⟨r, S⟩ ⟨r + 1, S.plusW i j⟩
  | plusU' {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) (hij : i ≠ j) :
      CoreStep ⟨r, S⟩ ⟨r + 1, S.plusU' i j⟩
  | plusV' {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) (hij : i ≠ j) :
      CoreStep ⟨r, S⟩ ⟨r + 1, S.plusV' i j⟩
  | plusW' {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) (hij : i ≠ j) :
      CoreStep ⟨r, S⟩ ⟨r + 1, S.plusW' i j⟩
  | splitU {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) :
      CoreStep ⟨r, S⟩ ⟨r + 1, S.splitU i j⟩
  | splitV {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) :
      CoreStep ⟨r, S⟩ ⟨r + 1, S.splitV i j⟩
  | splitW {r : ℕ} (S : Scheme R m n p r) (i j : Fin r) :
      CoreStep ⟨r, S⟩ ⟨r + 1, S.splitW i j⟩
  | reduceUV {r : ℕ} (S : Scheme R m n p (r + 1)) (i : Fin r) (j : Fin (r + 1))
      (hU : S.U (j.succAbove i) = S.U j) (hV : S.V (j.succAbove i) = S.V j) :
      CoreStep ⟨r + 1, S⟩ ⟨r, S.reduceUV i j⟩
  | reduceVW {r : ℕ} (S : Scheme R m n p (r + 1)) (i : Fin r) (j : Fin (r + 1))
      (hV : S.V (j.succAbove i) = S.V j) (hW : S.W (j.succAbove i) = S.W j) :
      CoreStep ⟨r + 1, S⟩ ⟨r, S.reduceVW i j⟩
  | reduceWU {r : ℕ} (S : Scheme R m n p (r + 1)) (i : Fin r) (j : Fin (r + 1))
      (hW : S.W (j.succAbove i) = S.W j) (hU : S.U (j.succAbove i) = S.U j) :
      CoreStep ⟨r + 1, S⟩ ⟨r, S.reduceWU i j⟩
  | removeZero {r : ℕ} (S : Scheme R m n p (r + 1)) (j : Fin (r + 1))
      (hz : S.U j = 0 ∨ S.V j = 0 ∨ S.W j = 0) :
      CoreStep ⟨r + 1, S⟩ ⟨r, S.removeZeroTerm j⟩

/-- Single ternary-safe core-operator step. -/
def TernaryCoreStep (D₁ D₂ : DynScheme ℤ m n p) : Prop :=
  CoreStep D₁ D₂ ∧ D₂.2.IsTernary

/-- Every flip edge preserves the Brent equations. -/
theorem flipStep_preserves_brent [CommRing R] {r : ℕ} {S₁ S₂ : Scheme R m n p r}
    (hstep : FlipStep S₁ S₂) (hS₁ : S₁.SatisfiesBrent) : S₂.SatisfiesBrent := by
  cases hstep with
  | flipU _ _ hij hU => exact satisfiesBrent_flipU hij hU hS₁
  | flipV _ _ hij hV => exact satisfiesBrent_flipV hij hV hS₁
  | flipW _ _ hij hW => exact satisfiesBrent_flipW hij hW hS₁
  | flipWSigned _ _ _ hij hs hW => exact satisfiesBrent_flipWSigned hij hs hW hS₁
  | flipU' _ _ hij hU => exact satisfiesBrent_flipU' hij hU hS₁
  | flipV' _ _ hij hV => exact satisfiesBrent_flipV' hij hV hS₁
  | flipW' _ _ hij hW => exact satisfiesBrent_flipW' hij hW hS₁
  | flipW'Signed _ _ _ hij hs hW => exact satisfiesBrent_flipW'Signed hij hs hW hS₁

/-- Every core-operator step preserves the Brent equations. -/
theorem coreStep_preserves_brent [CommRing R] {D₁ D₂ : DynScheme R m n p}
    (hstep : CoreStep D₁ D₂) (hD₁ : D₁.2.SatisfiesBrent) : D₂.2.SatisfiesBrent := by
  cases hstep with
  | flip h => exact flipStep_preserves_brent h hD₁
  | plusU _ _ _ hij => exact satisfiesBrent_plusU hij hD₁
  | plusV _ _ _ hij => exact satisfiesBrent_plusV hij hD₁
  | plusW _ _ _ hij => exact satisfiesBrent_plusW hij hD₁
  | plusU' _ _ _ hij => exact satisfiesBrent_plusU' hij hD₁
  | plusV' _ _ _ hij => exact satisfiesBrent_plusV' hij hD₁
  | plusW' _ _ _ hij => exact satisfiesBrent_plusW' hij hD₁
  | splitU _ i j => exact satisfiesBrent_splitU i j hD₁
  | splitV _ i j => exact satisfiesBrent_splitV i j hD₁
  | splitW _ i j => exact satisfiesBrent_splitW i j hD₁
  | reduceUV _ _ _ hU hV => exact satisfiesBrent_reduceUV hU hV hD₁
  | reduceVW _ _ _ hV hW => exact satisfiesBrent_reduceVW hV hW hD₁
  | reduceWU _ _ _ hW hU => exact satisfiesBrent_reduceWU hW hU hD₁
  | removeZero _ _ hz => exact satisfiesBrent_removeZeroTerm hz hD₁

/-- Any finite walk in the core flip graph preserves the Brent equations. -/
theorem coreStep_reflTransGen_preserves_brent [CommRing R] {D₁ D₂ : DynScheme R m n p}
    (hwalk : Relation.ReflTransGen (CoreStep (R := R) (m := m) (n := n) (p := p)) D₁ D₂)
    (hD₁ : D₁.2.SatisfiesBrent) : D₂.2.SatisfiesBrent := by
  induction hwalk with
  | refl => exact hD₁
  | tail _ hstep ih => exact coreStep_preserves_brent hstep ih

/-- Any finite walk in the ternary flip graph preserves both the Brent equations and ternarity. -/
theorem ternaryCoreStep_reflTransGen_preserves {D₁ D₂ : DynScheme ℤ m n p}
    (hwalk : Relation.ReflTransGen (TernaryCoreStep (m := m) (n := n) (p := p)) D₁ D₂)
    (hBrent : D₁.2.SatisfiesBrent) (hTern : D₁.2.IsTernary) :
    D₂.2.SatisfiesBrent ∧ D₂.2.IsTernary := by
  induction hwalk with
  | refl => exact ⟨hBrent, hTern⟩
  | tail _ hstep ih => exact ⟨coreStep_preserves_brent hstep.1 ih.1, hstep.2⟩

end FlipGraphRelations

section MetaOperators

variable {R : Type*}

/-- Reindex the matrix dimensions of a scheme along equivalences `eₘ`, `eₙ`, `eₚ`. -/
@[expose]
def reindex {m n p m' n' p' : Type*} {r : ℕ}
    (eₘ : m' ≃ m) (eₙ : n' ≃ n) (eₚ : p' ≃ p) (S : Scheme R m n p r) : Scheme R m' n' p' r where
  U l := (S.U l).submatrix eₘ eₙ
  V l := (S.V l).submatrix eₙ eₚ
  W l := (S.W l).submatrix eₚ eₘ

/-- Reindexing preserves the Brent equations. -/
theorem satisfiesBrent_reindex [Semiring R] {m n p m' n' p' : Type*} {r : ℕ}
    (eₘ : m' ≃ m) (eₙ : n' ≃ n) (eₚ : p' ≃ p) {S : Scheme R m n p r} (h : S.SatisfiesBrent) :
    (S.reindex eₘ eₙ eₚ).SatisfiesBrent := by
  classical
  rw [satisfiesBrent_iff] at h ⊢
  intro i₁ i₂ j₁ j₂ k₁ k₂
  have h' := h (eₘ i₁) (eₙ i₂) (eₙ j₁) (eₚ j₂) (eₚ k₁) (eₘ k₂)
  simp only [reindex, tensorEntry_eq_sum, Matrix.submatrix_apply, brentDelta_eq_ite] at h' ⊢
  rw [h']
  congr 1
  simp [eₘ.injective.eq_iff, eₙ.injective.eq_iff, eₚ.injective.eq_iff]

/-- Reindexing preserves ternarity. -/
theorem isTernary_reindex {m n p m' n' p' : Type*} {r : ℕ}
    (eₘ : m' ≃ m) (eₙ : n' ≃ n) (eₚ : p' ≃ p) {S : Scheme ℤ m n p r} (h : S.IsTernary) :
    (S.reindex eₘ eₙ eₚ).IsTernary := by
  rw [isTernary_iff] at h ⊢
  exact ⟨fun l i j ↦ h.1 l (eₘ i) (eₙ j),
    fun l j k ↦ h.2.1 l (eₙ j) (eₚ k),
    fun l k i ↦ h.2.2 l (eₚ k) (eₘ i)⟩

/-- **Project** meta operator along an arbitrary injection `e : p' ↪ p` (`main.tex:301`):
restricts the third dimension `p` to the image of `e`. -/
@[expose]
def projectP {m n p p' : Type*} {r : ℕ} (e : p' ↪ p) (S : Scheme R m n p r) :
    Scheme R m n p' r where
  U := S.U
  V l := (S.V l).submatrix id e
  W l := (S.W l).submatrix e id

/-- Project `(m, n, p + 1 : r)` to `(m, n, p : r)` by excluding column index `c : Fin (p + 1)`
(`main.tex:301`). -/
@[expose]
def projectPAt {m n : Type*} {p r : ℕ} (c : Fin (p + 1)) (S : Scheme R m n (Fin (p + 1)) r) :
    Scheme R m n (Fin p) r :=
  S.projectP (Fin.succAboveEmb c)

/-- Project `(m, n, p + 1 : r)` to `(m, n, p : r')` with `r' ≤ r`, excluding index `c` and
removing any resulting zero rank-one terms (`main.tex:301`). -/
noncomputable def projectPPruned [Zero R] {m n : Type*} {p r : ℕ}
    (c : Fin (p + 1)) (S : Scheme R m n (Fin (p + 1)) r) :
    Σ r' : ℕ, Scheme R m n (Fin p) r' :=
  (S.projectPAt c).pruneZeros

/-- `projectP` preserves the Brent equations (`main.tex:301`). -/
theorem satisfiesBrent_projectP [Semiring R] {m n p p' : Type*} {r : ℕ}
    (e : p' ↪ p) {S : Scheme R m n p r} (h : S.SatisfiesBrent) :
    (S.projectP e).SatisfiesBrent := by
  classical
  rw [satisfiesBrent_iff] at h ⊢
  intro i₁ i₂ j₁ j₂ k₁ k₂
  have h' := h i₁ i₂ j₁ (e j₂) (e k₁) k₂
  simp only [projectP, tensorEntry_eq_sum, Matrix.submatrix_apply, id_eq,
    brentDelta_eq_ite] at h' ⊢
  rw [h']
  congr 1
  simp [e.injective.eq_iff]

/-- `projectP` preserves ternarity. -/
theorem isTernary_projectP {m n p p' : Type*} {r : ℕ}
    (e : p' ↪ p) {S : Scheme ℤ m n p r} (h : S.IsTernary) :
    (S.projectP e).IsTernary := by
  rw [isTernary_iff] at h ⊢
  exact ⟨h.1, fun l j k ↦ h.2.1 l j (e k), fun l k i ↦ h.2.2 l (e k) i⟩

/-- `projectPPruned` preserves the Brent equations with rank `≤ r` (`main.tex:301`). -/
theorem satisfiesBrent_projectPPruned [Semiring R] {m n : Type*} {p r : ℕ}
    (c : Fin (p + 1)) {S : Scheme R m n (Fin (p + 1)) r} (h : S.SatisfiesBrent) :
    (S.projectPPruned c).2.SatisfiesBrent :=
  satisfiesBrent_pruneZeros (satisfiesBrent_projectP (Fin.succAboveEmb c) h)

/-- `projectPPruned` preserves ternarity. -/
theorem isTernary_projectPPruned {m n : Type*} {p r : ℕ}
    (c : Fin (p + 1)) {S : Scheme ℤ m n (Fin (p + 1)) r} (h : S.IsTernary) :
    (S.projectPPruned c).2.IsTernary :=
  isTernary_pruneZeros (isTernary_projectP (Fin.succAboveEmb c) h)

/-- **Merge** meta operator (`main.tex:305`) on sum index `p₁ ⊕ p₂`: combines `(m, n, p₁ : r₁)`
and `(m, n, p₂ : r₂)` into `(m, n, p₁ ⊕ p₂ : r₁ + r₂)`. -/
@[expose]
def mergeP [Zero R] {m n p₁ p₂ : Type*} {r₁ r₂ : ℕ}
    (S₁ : Scheme R m n p₁ r₁) (S₂ : Scheme R m n p₂ r₂) :
    Scheme R m n (p₁ ⊕ p₂) (r₁ + r₂) where
  U := Fin.addCases S₁.U S₂.U
  V := Fin.addCases
    (fun l ↦ Matrix.of fun j k ↦ Sum.elim (S₁.V l j) (fun _ ↦ 0) k)
    (fun l ↦ Matrix.of fun j k ↦ Sum.elim (fun _ ↦ 0) (S₂.V l j) k)
  W := Fin.addCases
    (fun l ↦ Matrix.of fun k i ↦ Sum.elim (fun k₁ ↦ S₁.W l k₁ i) (fun _ ↦ 0) k)
    (fun l ↦ Matrix.of fun k i ↦ Sum.elim (fun _ ↦ 0) (fun k₂ ↦ S₂.W l k₂ i) k)

/-- `mergeP` preserves the Brent equations (`main.tex:305`). -/
theorem satisfiesBrent_mergeP [Semiring R] {m n p₁ p₂ : Type*} {r₁ r₂ : ℕ}
    {S₁ : Scheme R m n p₁ r₁} {S₂ : Scheme R m n p₂ r₂}
    (h₁ : S₁.SatisfiesBrent) (h₂ : S₂.SatisfiesBrent) :
    (mergeP S₁ S₂).SatisfiesBrent := by
  classical
  rw [satisfiesBrent_iff] at h₁ h₂ ⊢
  intro i₁ i₂ j₁ j₂ k₁ k₂
  rw [tensorEntry_eq_sum, Fin.sum_univ_add]
  cases j₂ with
  | inl a =>
    cases k₁ with
    | inl b =>
      have h2zero :
          (∑ l : Fin r₂,
            (mergeP S₁ S₂).U (Fin.natAdd r₁ l) i₁ i₂ *
              (mergeP S₁ S₂).V (Fin.natAdd r₁ l) j₁ (Sum.inl a) *
              (mergeP S₁ S₂).W (Fin.natAdd r₁ l) (Sum.inl b) k₂) = 0 := by
        simp [mergeP]
      have h1eq :
          (∑ l : Fin r₁,
            (mergeP S₁ S₂).U (Fin.castAdd r₂ l) i₁ i₂ *
              (mergeP S₁ S₂).V (Fin.castAdd r₂ l) j₁ (Sum.inl a) *
              (mergeP S₁ S₂).W (Fin.castAdd r₂ l) (Sum.inl b) k₂) =
          S₁.tensorEntry i₁ i₂ j₁ a b k₂ := by
        simp [mergeP, tensorEntry_eq_sum]
      rw [h1eq, h2zero, add_zero, h₁ i₁ i₂ j₁ a b k₂, brentDelta_eq_ite, brentDelta_eq_ite]
      simp
    | inr b =>
      simp [mergeP, brentDelta_eq_ite]
  | inr a =>
    cases k₁ with
    | inl b =>
      simp [mergeP, brentDelta_eq_ite]
    | inr b =>
      have h1zero :
          (∑ l : Fin r₁,
            (mergeP S₁ S₂).U (Fin.castAdd r₂ l) i₁ i₂ *
              (mergeP S₁ S₂).V (Fin.castAdd r₂ l) j₁ (Sum.inr a) *
              (mergeP S₁ S₂).W (Fin.castAdd r₂ l) (Sum.inr b) k₂) = 0 := by
        simp [mergeP]
      have h2eq :
          (∑ l : Fin r₂,
            (mergeP S₁ S₂).U (Fin.natAdd r₁ l) i₁ i₂ *
              (mergeP S₁ S₂).V (Fin.natAdd r₁ l) j₁ (Sum.inr a) *
              (mergeP S₁ S₂).W (Fin.natAdd r₁ l) (Sum.inr b) k₂) =
          S₂.tensorEntry i₁ i₂ j₁ a b k₂ := by
        simp [mergeP, tensorEntry_eq_sum]
      rw [h1zero, h2eq, zero_add, h₂ i₁ i₂ j₁ a b k₂, brentDelta_eq_ite, brentDelta_eq_ite]
      simp

/-- `mergeP` preserves ternarity. -/
theorem isTernary_mergeP {m n p₁ p₂ : Type*} {r₁ r₂ : ℕ}
    {S₁ : Scheme ℤ m n p₁ r₁} {S₂ : Scheme ℤ m n p₂ r₂}
    (h₁ : S₁.IsTernary) (h₂ : S₂.IsTernary) :
    (mergeP S₁ S₂).IsTernary := by
  rw [isTernary_iff] at h₁ h₂ ⊢
  refine ⟨fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩
  · refine Fin.addCases (fun l₁ ↦ ?_) (fun l₂ ↦ ?_) l
    · simpa [mergeP] using h₁.1 l₁
    · simpa [mergeP] using h₂.1 l₂
  · refine Fin.addCases (fun l₁ j k ↦ ?_) (fun l₂ j k ↦ ?_) l
    · cases k with
      | inl a => simpa [mergeP] using h₁.2.1 l₁ j a
      | inr b => simp [mergeP]
    · cases k with
      | inl a => simp [mergeP]
      | inr b => simpa [mergeP] using h₂.2.1 l₂ j b
  · refine Fin.addCases (fun l₁ k i ↦ ?_) (fun l₂ k i ↦ ?_) l
    · cases k with
      | inl a => simpa [mergeP] using h₁.2.2 l₁ a i
      | inr b => simp [mergeP]
    · cases k with
      | inl a => simp [mergeP]
      | inr b => simpa [mergeP] using h₂.2.2 l₂ b i

/-- Fin-indexed **Merge** meta operator: combines `(m, n, p₁ : r₁)` and `(m, n, p₂ : r₂)` into
`(m, n, p₁ + p₂ : r₁ + r₂)` (`main.tex:305`). -/
@[expose]
def mergePFin [Zero R] {m n : Type*} {p₁ p₂ r₁ r₂ : ℕ}
    (S₁ : Scheme R m n (Fin p₁) r₁) (S₂ : Scheme R m n (Fin p₂) r₂) :
    Scheme R m n (Fin (p₁ + p₂)) (r₁ + r₂) :=
  (mergeP S₁ S₂).reindex (Equiv.refl m) (Equiv.refl n) finSumFinEquiv.symm

/-- `mergePFin` preserves the Brent equations (`main.tex:305`). -/
theorem satisfiesBrent_mergePFin [Semiring R] {m n : Type*} {p₁ p₂ r₁ r₂ : ℕ}
    {S₁ : Scheme R m n (Fin p₁) r₁} {S₂ : Scheme R m n (Fin p₂) r₂}
    (h₁ : S₁.SatisfiesBrent) (h₂ : S₂.SatisfiesBrent) :
    (mergePFin S₁ S₂).SatisfiesBrent :=
  satisfiesBrent_reindex _ _ _ (satisfiesBrent_mergeP h₁ h₂)

/-- `mergePFin` preserves ternarity. -/
theorem isTernary_mergePFin {m n : Type*} {p₁ p₂ r₁ r₂ : ℕ}
    {S₁ : Scheme ℤ m n (Fin p₁) r₁} {S₂ : Scheme ℤ m n (Fin p₂) r₂}
    (h₁ : S₁.IsTernary) (h₂ : S₂.IsTernary) :
    (mergePFin S₁ S₂).IsTernary :=
  isTernary_reindex _ _ _ (isTernary_mergeP h₁ h₂)

/-- Merge along the first dimension `m₁ + m₂` via cyclic symmetry. -/
@[expose]
def mergeMFin [Zero R] {m₁ m₂ r₁ r₂ : ℕ} {n p : Type*}
    (S₁ : Scheme R (Fin m₁) n p r₁) (S₂ : Scheme R (Fin m₂) n p r₂) :
    Scheme R (Fin (m₁ + m₂)) n p (r₁ + r₂) :=
  (mergePFin S₁.cycleLeft S₂.cycleLeft).cycleRight

/-- Merge along the shared inner dimension `n₁ + n₂` via cyclic symmetry. -/
@[expose]
def mergeNFin [Zero R] {m p : Type*} {n₁ n₂ r₁ r₂ : ℕ}
    (S₁ : Scheme R m (Fin n₁) p r₁) (S₂ : Scheme R m (Fin n₂) p r₂) :
    Scheme R m (Fin (n₁ + n₂)) p (r₁ + r₂) :=
  (mergePFin S₁.cycleRight S₂.cycleRight).cycleLeft

/-- `mergeMFin` preserves the Brent equations. -/
theorem satisfiesBrent_mergeMFin [CommSemiring R] {m₁ m₂ r₁ r₂ : ℕ} {n p : Type*}
    {S₁ : Scheme R (Fin m₁) n p r₁} {S₂ : Scheme R (Fin m₂) n p r₂}
    (h₁ : S₁.SatisfiesBrent) (h₂ : S₂.SatisfiesBrent) :
    (mergeMFin S₁ S₂).SatisfiesBrent :=
  satisfiesBrent_cycleRight
    (satisfiesBrent_mergePFin (satisfiesBrent_cycleLeft h₁) (satisfiesBrent_cycleLeft h₂))

/-- `mergeMFin` preserves ternarity. -/
theorem isTernary_mergeMFin {m₁ m₂ r₁ r₂ : ℕ} {n p : Type*}
    {S₁ : Scheme ℤ (Fin m₁) n p r₁} {S₂ : Scheme ℤ (Fin m₂) n p r₂}
    (h₁ : S₁.IsTernary) (h₂ : S₂.IsTernary) :
    (mergeMFin S₁ S₂).IsTernary :=
  isTernary_cycleRight
    (isTernary_mergePFin (isTernary_cycleLeft h₁) (isTernary_cycleLeft h₂))

/-- `mergeNFin` preserves the Brent equations. -/
theorem satisfiesBrent_mergeNFin [CommSemiring R] {m p : Type*} {n₁ n₂ r₁ r₂ : ℕ}
    {S₁ : Scheme R m (Fin n₁) p r₁} {S₂ : Scheme R m (Fin n₂) p r₂}
    (h₁ : S₁.SatisfiesBrent) (h₂ : S₂.SatisfiesBrent) :
    (mergeNFin S₁ S₂).SatisfiesBrent :=
  satisfiesBrent_cycleLeft
    (satisfiesBrent_mergePFin (satisfiesBrent_cycleRight h₁) (satisfiesBrent_cycleRight h₂))

/-- `mergeNFin` preserves ternarity. -/
theorem isTernary_mergeNFin {m p : Type*} {n₁ n₂ r₁ r₂ : ℕ}
    {S₁ : Scheme ℤ m (Fin n₁) p r₁} {S₂ : Scheme ℤ m (Fin n₂) p r₂}
    (h₁ : S₁.IsTernary) (h₂ : S₂.IsTernary) :
    (mergeNFin S₁ S₂).IsTernary :=
  isTernary_cycleLeft
    (isTernary_mergePFin (isTernary_cycleRight h₁) (isTernary_cycleRight h₂))

/-- **Extend** meta operator (`main.tex:303`): converts `(m, n, p : r)` to
`(m, n, p + 1 : r + m * n * 1)` by adjoining the schoolbook `(m, n, 1)` scheme. -/
@[expose]
def extendP {m n p r : ℕ} (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r) :
    Scheme ℤ (Fin m) (Fin n) (Fin (p + 1)) (r + m * n * 1) :=
  mergePFin S (standard m n 1)

/-- `extendP` preserves the Brent equations (`main.tex:303`). -/
theorem satisfiesBrent_extendP {m n p r : ℕ} {S : Scheme ℤ (Fin m) (Fin n) (Fin p) r}
    (h : S.SatisfiesBrent) : S.extendP.SatisfiesBrent :=
  satisfiesBrent_mergePFin h (satisfiesBrent_standard m n 1)

/-- `extendP` preserves ternarity. -/
theorem isTernary_extendP {m n p r : ℕ} {S : Scheme ℤ (Fin m) (Fin n) (Fin p) r}
    (h : S.IsTernary) : S.extendP.IsTernary :=
  isTernary_mergePFin h (isTernary_standard m n 1)

/-- **Double** meta operator (`main.tex:307`): merges a scheme with itself to double the third
dimension `(m, n, p : r) → (m, n, p + p : r + r)`. -/
@[expose]
def doubleP [Zero R] {m n : Type*} {p r : ℕ} (S : Scheme R m n (Fin p) r) :
    Scheme R m n (Fin (p + p)) (r + r) :=
  mergePFin S S

/-- `doubleP` preserves the Brent equations (`main.tex:307`). -/
theorem satisfiesBrent_doubleP [Semiring R] {m n : Type*} {p r : ℕ}
    {S : Scheme R m n (Fin p) r} (h : S.SatisfiesBrent) : S.doubleP.SatisfiesBrent :=
  satisfiesBrent_mergePFin h h

/-- `doubleP` preserves ternarity. -/
theorem isTernary_doubleP {m n : Type*} {p r : ℕ}
    {S : Scheme ℤ m n (Fin p) r} (h : S.IsTernary) : S.doubleP.IsTernary :=
  isTernary_mergePFin h h

/-- **Product** (Kronecker/tensor product) meta operator (`main.tex:309`): combines
`(m₁, n₁, p₁ : r₁)` and `(m₂, n₂, p₂ : r₂)` into `(m₁ × m₂, n₁ × n₂, p₁ × p₂ : r₁ * r₂)`. -/
@[expose]
def kronProduct [Mul R] {m₁ n₁ p₁ m₂ n₂ p₂ : Type*} {r₁ r₂ : ℕ}
    (S₁ : Scheme R m₁ n₁ p₁ r₁) (S₂ : Scheme R m₂ n₂ p₂ r₂) :
    Scheme R (m₁ × m₂) (n₁ × n₂) (p₁ × p₂) (r₁ * r₂) where
  U l :=
    let idx := finProdFinEquiv.symm l
    Matrix.of fun i j ↦ S₁.U idx.1 i.1 j.1 * S₂.U idx.2 i.2 j.2
  V l :=
    let idx := finProdFinEquiv.symm l
    Matrix.of fun j k ↦ S₁.V idx.1 j.1 k.1 * S₂.V idx.2 j.2 k.2
  W l :=
    let idx := finProdFinEquiv.symm l
    Matrix.of fun k i ↦ S₁.W idx.1 k.1 i.1 * S₂.W idx.2 k.2 i.2

/-- The trilinear tensor of `kronProduct S₁ S₂` is the entrywise product of the two tensors. -/
theorem tensorEntry_kronProduct [CommSemiring R] {m₁ n₁ p₁ m₂ n₂ p₂ : Type*} {r₁ r₂ : ℕ}
    (S₁ : Scheme R m₁ n₁ p₁ r₁) (S₂ : Scheme R m₂ n₂ p₂ r₂)
    (i₁ : m₁ × m₂) (i₂ : n₁ × n₂) (j₁ : n₁ × n₂) (j₂ : p₁ × p₂)
    (k₁ : p₁ × p₂) (k₂ : m₁ × m₂) :
    (kronProduct S₁ S₂).tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ =
      S₁.tensorEntry i₁.1 i₂.1 j₁.1 j₂.1 k₁.1 k₂.1 *
        S₂.tensorEntry i₁.2 i₂.2 j₁.2 j₂.2 k₁.2 k₂.2 := by
  simp only [tensorEntry_eq_sum, kronProduct, Matrix.of_apply]
  have hsum := Equiv.sum_comp (finProdFinEquiv (m := r₁) (n := r₂)).symm
    (fun idx : Fin r₁ × Fin r₂ ↦
      S₁.U idx.1 i₁.1 i₂.1 * S₂.U idx.2 i₁.2 i₂.2 *
        (S₁.V idx.1 j₁.1 j₂.1 * S₂.V idx.2 j₁.2 j₂.2) *
        (S₁.W idx.1 k₁.1 k₂.1 * S₂.W idx.2 k₁.2 k₂.2))
  rw [hsum, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
  ring

/-- `kronProduct` preserves the Brent equations (`main.tex:309`). -/
theorem satisfiesBrent_kronProduct [CommSemiring R] {m₁ n₁ p₁ m₂ n₂ p₂ : Type*} {r₁ r₂ : ℕ}
    {S₁ : Scheme R m₁ n₁ p₁ r₁} {S₂ : Scheme R m₂ n₂ p₂ r₂}
    (h₁ : S₁.SatisfiesBrent) (h₂ : S₂.SatisfiesBrent) :
    (kronProduct S₁ S₂).SatisfiesBrent := by
  classical
  rw [satisfiesBrent_iff] at h₁ h₂ ⊢
  intro i₁ i₂ j₁ j₂ k₁ k₂
  rw [tensorEntry_kronProduct, h₁, h₂, brentDelta_eq_ite, brentDelta_eq_ite, brentDelta_eq_ite]
  by_cases c₁ : i₂.1 = j₁.1 ∧ j₂.1 = k₁.1 ∧ k₂.1 = i₁.1 <;>
    by_cases c₂ : i₂.2 = j₁.2 ∧ j₂.2 = k₁.2 ∧ k₂.2 = i₁.2
  · have hprod : i₂ = j₁ ∧ j₂ = k₁ ∧ k₂ = i₁ :=
      ⟨Prod.ext c₁.1 c₂.1, Prod.ext c₁.2.1 c₂.2.1, Prod.ext c₁.2.2 c₂.2.2⟩
    simp [hprod]
  · have hprod : ¬(i₂ = j₁ ∧ j₂ = k₁ ∧ k₂ = i₁) := fun h ↦
      c₂ ⟨congrArg Prod.snd h.1, congrArg Prod.snd h.2.1, congrArg Prod.snd h.2.2⟩
    simp [c₁, c₂, hprod]
  · have hprod : ¬(i₂ = j₁ ∧ j₂ = k₁ ∧ k₂ = i₁) := fun h ↦
      c₁ ⟨congrArg Prod.fst h.1, congrArg Prod.fst h.2.1, congrArg Prod.fst h.2.2⟩
    simp [c₁, c₂, hprod]
  · have hprod : ¬(i₂ = j₁ ∧ j₂ = k₁ ∧ k₂ = i₁) := fun h ↦
      c₁ ⟨congrArg Prod.fst h.1, congrArg Prod.fst h.2.1, congrArg Prod.fst h.2.2⟩
    simp [c₁, c₂, hprod]

/-- Because `Z_T = {-1, 0, 1}` is closed under multiplication, `kronProduct` automatically
preserves ternarity! -/
theorem isTernary_kronProduct {m₁ n₁ p₁ m₂ n₂ p₂ : Type*} {r₁ r₂ : ℕ}
    {S₁ : Scheme ℤ m₁ n₁ p₁ r₁} {S₂ : Scheme ℤ m₂ n₂ p₂ r₂}
    (h₁ : S₁.IsTernary) (h₂ : S₂.IsTernary) :
    (kronProduct S₁ S₂).IsTernary := by
  rw [isTernary_iff] at h₁ h₂ ⊢
  exact ⟨fun l i j ↦ isTernaryVal_mul (h₁.1 _ i.1 j.1) (h₂.1 _ i.2 j.2),
    fun l j k ↦ isTernaryVal_mul (h₁.2.1 _ j.1 k.1) (h₂.2.1 _ j.2 k.2),
    fun l k i ↦ isTernaryVal_mul (h₁.2.2 _ k.1 i.1) (h₂.2.2 _ k.2 i.2)⟩

/-- Fin-indexed **Product** meta operator: `(m₁, n₁, p₁ : r₁)` and `(m₂, n₂, p₂ : r₂)` yield
`(m₁ * m₂, n₁ * n₂, p₁ * p₂ : r₁ * r₂)` (`main.tex:309`). -/
@[expose]
def kronProductFin [Mul R] {m₁ n₁ p₁ m₂ n₂ p₂ r₁ r₂ : ℕ}
    (S₁ : Scheme R (Fin m₁) (Fin n₁) (Fin p₁) r₁)
    (S₂ : Scheme R (Fin m₂) (Fin n₂) (Fin p₂) r₂) :
    Scheme R (Fin (m₁ * m₂)) (Fin (n₁ * n₂)) (Fin (p₁ * p₂)) (r₁ * r₂) :=
  (kronProduct S₁ S₂).reindex finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm

/-- `kronProductFin` preserves the Brent equations (`main.tex:309`). -/
theorem satisfiesBrent_kronProductFin [CommSemiring R] {m₁ n₁ p₁ m₂ n₂ p₂ r₁ r₂ : ℕ}
    {S₁ : Scheme R (Fin m₁) (Fin n₁) (Fin p₁) r₁}
    {S₂ : Scheme R (Fin m₂) (Fin n₂) (Fin p₂) r₂}
    (h₁ : S₁.SatisfiesBrent) (h₂ : S₂.SatisfiesBrent) :
    (kronProductFin S₁ S₂).SatisfiesBrent :=
  satisfiesBrent_reindex _ _ _ (satisfiesBrent_kronProduct h₁ h₂)

/-- `kronProductFin` preserves ternarity. -/
theorem isTernary_kronProductFin {m₁ n₁ p₁ m₂ n₂ p₂ r₁ r₂ : ℕ}
    {S₁ : Scheme ℤ (Fin m₁) (Fin n₁) (Fin p₁) r₁}
    {S₂ : Scheme ℤ (Fin m₂) (Fin n₂) (Fin p₂) r₂}
    (h₁ : S₁.IsTernary) (h₂ : S₂.IsTernary) :
    (kronProductFin S₁ S₂).IsTernary :=
  isTernary_reindex _ _ _ (isTernary_kronProduct h₁ h₂)

/-- **Swap sizes** meta operator (`main.tex:311`): transforms `(m, n, p : r)` to `(m, p, n : r)`
via matrix transposition (`swapUW`). -/
@[expose]
def swapSizes {m n p : Type*} {r : ℕ} (S : Scheme R m n p r) : Scheme R m p n r :=
  S.swapUW

/-- `swapSizes` is an involution. -/
@[simp]
theorem swapSizes_swapSizes {m n p : Type*} {r : ℕ} (S : Scheme R m n p r) :
    S.swapSizes.swapSizes = S :=
  swapUW_swapUW S

/-- `swapSizes` preserves the Brent equations (`main.tex:311`). -/
theorem satisfiesBrent_swapSizes [CommSemiring R] {m n p : Type*} {r : ℕ}
    {S : Scheme R m n p r} (h : S.SatisfiesBrent) : S.swapSizes.SatisfiesBrent :=
  satisfiesBrent_swapUW h

/-- `swapSizes` preserves ternarity. -/
theorem isTernary_swapSizes {m n p : Type*} {r : ℕ}
    {S : Scheme ℤ m n p r} (h : S.IsTernary) : S.swapSizes.IsTernary :=
  isTernary_swapUW h

end MetaOperators

section BlockComposition

/-- **Strassen 2×2 block composition** (`main.tex:318`): composes Strassen's `(2, 2, 2 : 7)`
scheme with any `(m, n, p : r)` scheme to obtain a `(2*m, 2*n, 2*p : 7*r)` scheme. -/
@[expose]
def strassenBlockCompose {m n p r : ℕ} (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r) :
    Scheme ℤ (Fin (2 * m)) (Fin (2 * n)) (Fin (2 * p)) (7 * r) :=
  kronProductFin strassen S

/-- Strassen 2×2 block composition preserves the Brent equations (`main.tex:318`). -/
theorem satisfiesBrent_strassenBlockCompose {m n p r : ℕ}
    {S : Scheme ℤ (Fin m) (Fin n) (Fin p) r} (h : S.SatisfiesBrent) :
    S.strassenBlockCompose.SatisfiesBrent :=
  satisfiesBrent_kronProductFin satisfiesBrent_strassen h

/-- Strassen 2×2 block composition preserves ternarity. -/
theorem isTernary_strassenBlockCompose {m n p r : ℕ}
    {S : Scheme ℤ (Fin m) (Fin n) (Fin p) r} (h : S.IsTernary) :
    S.strassenBlockCompose.IsTernary :=
  isTernary_kronProductFin isTernary_strassen h

/-- **General unequal 2×2 block matrix decomposition** (`main.tex:318`): combines eight sub-block
schemes for `(mₐ, n_b, p_c)` (`a, b, c ∈ {0, 1}`) into a scheme for
`(m₁ + m₂, n₁ + n₂, p₁ + p₂)`. -/
@[expose]
def blockDecompose2x2 {R : Type*} [Zero R]
    {m₁ m₂ n₁ n₂ p₁ p₂ r₀₀₀ r₀₀₁ r₀₁₀ r₀₁₁ r₁₀₀ r₁₀₁ r₁₁₀ r₁₁₁ : ℕ}
    (S₀₀₀ : Scheme R (Fin m₁) (Fin n₁) (Fin p₁) r₀₀₀)
    (S₀₀₁ : Scheme R (Fin m₁) (Fin n₁) (Fin p₂) r₀₀₁)
    (S₀₁₀ : Scheme R (Fin m₁) (Fin n₂) (Fin p₁) r₀₁₀)
    (S₀₁₁ : Scheme R (Fin m₁) (Fin n₂) (Fin p₂) r₀₁₁)
    (S₁₀₀ : Scheme R (Fin m₂) (Fin n₁) (Fin p₁) r₁₀₀)
    (S₁₀₁ : Scheme R (Fin m₂) (Fin n₁) (Fin p₂) r₁₀₁)
    (S₁₁₀ : Scheme R (Fin m₂) (Fin n₂) (Fin p₁) r₁₁₀)
    (S₁₁₁ : Scheme R (Fin m₂) (Fin n₂) (Fin p₂) r₁₁₁) :
    Scheme R (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) (Fin (p₁ + p₂))
      (((r₀₀₀ + r₀₀₁) + (r₀₁₀ + r₀₁₁)) + ((r₁₀₀ + r₁₀₁) + (r₁₁₀ + r₁₁₁))) :=
  mergeMFin
    (mergeNFin (mergePFin S₀₀₀ S₀₀₁) (mergePFin S₀₁₀ S₀₁₁))
    (mergeNFin (mergePFin S₁₀₀ S₁₀₁) (mergePFin S₁₁₀ S₁₁₁))

/-- General 2×2 block matrix decomposition preserves the Brent equations. -/
theorem satisfiesBrent_blockDecompose2x2 {R : Type*} [CommSemiring R]
    {m₁ m₂ n₁ n₂ p₁ p₂ r₀₀₀ r₀₀₁ r₀₁₀ r₀₁₁ r₁₀₀ r₁₀₁ r₁₁₀ r₁₁₁ : ℕ}
    {S₀₀₀ : Scheme R (Fin m₁) (Fin n₁) (Fin p₁) r₀₀₀}
    {S₀₀₁ : Scheme R (Fin m₁) (Fin n₁) (Fin p₂) r₀₀₁}
    {S₀₁₀ : Scheme R (Fin m₁) (Fin n₂) (Fin p₁) r₀₁₀}
    {S₀₁₁ : Scheme R (Fin m₁) (Fin n₂) (Fin p₂) r₀₁₁}
    {S₁₀₀ : Scheme R (Fin m₂) (Fin n₁) (Fin p₁) r₁₀₀}
    {S₁₀₁ : Scheme R (Fin m₂) (Fin n₁) (Fin p₂) r₁₀₁}
    {S₁₁₀ : Scheme R (Fin m₂) (Fin n₂) (Fin p₁) r₁₁₀}
    {S₁₁₁ : Scheme R (Fin m₂) (Fin n₂) (Fin p₂) r₁₁₁}
    (h₀₀₀ : S₀₀₀.SatisfiesBrent) (h₀₀₁ : S₀₀₁.SatisfiesBrent)
    (h₀₁₀ : S₀₁₀.SatisfiesBrent) (h₀₁₁ : S₀₁₁.SatisfiesBrent)
    (h₁₀₀ : S₁₀₀.SatisfiesBrent) (h₁₀₁ : S₁₀₁.SatisfiesBrent)
    (h₁₁₀ : S₁₁₀.SatisfiesBrent) (h₁₁₁ : S₁₁₁.SatisfiesBrent) :
    (blockDecompose2x2 S₀₀₀ S₀₀₁ S₀₁₀ S₀₁₁ S₁₀₀ S₁₀₁ S₁₁₀ S₁₁₁).SatisfiesBrent :=
  satisfiesBrent_mergeMFin
    (satisfiesBrent_mergeNFin
      (satisfiesBrent_mergePFin h₀₀₀ h₀₀₁) (satisfiesBrent_mergePFin h₀₁₀ h₀₁₁))
    (satisfiesBrent_mergeNFin
      (satisfiesBrent_mergePFin h₁₀₀ h₁₀₁) (satisfiesBrent_mergePFin h₁₁₀ h₁₁₁))

/-- General 2×2 block matrix decomposition preserves ternarity. -/
theorem isTernary_blockDecompose2x2
    {m₁ m₂ n₁ n₂ p₁ p₂ r₀₀₀ r₀₀₁ r₀₁₀ r₀₁₁ r₁₀₀ r₁₀₁ r₁₁₀ r₁₁₁ : ℕ}
    {S₀₀₀ : Scheme ℤ (Fin m₁) (Fin n₁) (Fin p₁) r₀₀₀}
    {S₀₀₁ : Scheme ℤ (Fin m₁) (Fin n₁) (Fin p₂) r₀₀₁}
    {S₀₁₀ : Scheme ℤ (Fin m₁) (Fin n₂) (Fin p₁) r₀₁₀}
    {S₀₁₁ : Scheme ℤ (Fin m₁) (Fin n₂) (Fin p₂) r₀₁₁}
    {S₁₀₀ : Scheme ℤ (Fin m₂) (Fin n₁) (Fin p₁) r₁₀₀}
    {S₁₀₁ : Scheme ℤ (Fin m₂) (Fin n₁) (Fin p₂) r₁₀₁}
    {S₁₁₀ : Scheme ℤ (Fin m₂) (Fin n₂) (Fin p₁) r₁₁₀}
    {S₁₁₁ : Scheme ℤ (Fin m₂) (Fin n₂) (Fin p₂) r₁₁₁}
    (h₀₀₀ : S₀₀₀.IsTernary) (h₀₀₁ : S₀₀₁.IsTernary)
    (h₀₁₀ : S₀₁₀.IsTernary) (h₀₁₁ : S₀₁₁.IsTernary)
    (h₁₀₀ : S₁₀₀.IsTernary) (h₁₀₁ : S₁₀₁.IsTernary)
    (h₁₁₀ : S₁₁₀.IsTernary) (h₁₁₁ : S₁₁₁.IsTernary) :
    (blockDecompose2x2 S₀₀₀ S₀₀₁ S₀₁₀ S₀₁₁ S₁₀₀ S₁₀₁ S₁₁₀ S₁₁₁).IsTernary :=
  isTernary_mergeMFin
    (isTernary_mergeNFin
      (isTernary_mergePFin h₀₀₀ h₀₀₁) (isTernary_mergePFin h₀₁₀ h₀₁₁))
    (isTernary_mergeNFin
      (isTernary_mergePFin h₁₀₀ h₁₀₁) (isTernary_mergePFin h₁₁₀ h₁₁₁))

/-- **Padded Strassen 2×2 block composition** (`main.tex:318`): composes Strassen with a smaller
scheme `(m, n, p : r)` and projects down to any target format `(m', n', p')` satisfying
`m' ≤ 2*m`, `n' ≤ 2*n`, `p' ≤ 2*p`. -/
@[expose]
def strassenPaddedBlock {m n p m' n' p' r : ℕ}
    (hm : m' ≤ 2 * m) (hn : n' ≤ 2 * n) (hp : p' ≤ 2 * p)
    (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r) :
    Scheme ℤ (Fin m') (Fin n') (Fin p') (7 * r) :=
  let S₁ := S.strassenBlockCompose.projectP (Fin.castLEEmb hp)
  let S₂ := (S₁.cycleLeft.projectP (Fin.castLEEmb hm)).cycleRight
  (S₂.cycleRight.projectP (Fin.castLEEmb hn)).cycleLeft

/-- Padded Strassen 2×2 block composition preserves the Brent equations. -/
theorem satisfiesBrent_strassenPaddedBlock {m n p m' n' p' r : ℕ}
    (hm : m' ≤ 2 * m) (hn : n' ≤ 2 * n) (hp : p' ≤ 2 * p)
    {S : Scheme ℤ (Fin m) (Fin n) (Fin p) r} (h : S.SatisfiesBrent) :
    (S.strassenPaddedBlock hm hn hp).SatisfiesBrent := by
  have h1 := satisfiesBrent_projectP (Fin.castLEEmb hp) (satisfiesBrent_strassenBlockCompose h)
  have h2 := satisfiesBrent_cycleRight
    (satisfiesBrent_projectP (Fin.castLEEmb hm) (satisfiesBrent_cycleLeft h1))
  exact satisfiesBrent_cycleLeft
    (satisfiesBrent_projectP (Fin.castLEEmb hn) (satisfiesBrent_cycleRight h2))

/-- Padded Strassen 2×2 block composition preserves ternarity. -/
theorem isTernary_strassenPaddedBlock {m n p m' n' p' r : ℕ}
    (hm : m' ≤ 2 * m) (hn : n' ≤ 2 * n) (hp : p' ≤ 2 * p)
    {S : Scheme ℤ (Fin m) (Fin n) (Fin p) r} (h : S.IsTernary) :
    (S.strassenPaddedBlock hm hn hp).IsTernary := by
  have h1 := isTernary_projectP (Fin.castLEEmb hp) (isTernary_strassenBlockCompose h)
  have h2 := isTernary_cycleRight
    (isTernary_projectP (Fin.castLEEmb hm) (isTernary_cycleLeft h1))
  exact isTernary_cycleLeft
    (isTernary_projectP (Fin.castLEEmb hn) (isTernary_cycleRight h2))

end BlockComposition

end Scheme

end Papers.arxiv_2511_20317
