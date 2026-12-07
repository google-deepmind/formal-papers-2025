module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kai
   Liang, "Solving Tiling Enumeration Problems by Tensor Network Contractions", arXiv:2503.17698
   (v4), https://arxiv.org/abs/2503.17698. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_2503_17698.RestrictedTilings

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Left-Right Symmetric Tilings and Folded Alphabets (Example 5.2, Parts 1–2)

This module formalizes the first half of Section 5.2 Example 5.2 (lines 1979–2030 and 2060–2064)
of `arXiv:2503.17698v4` (`TilEnumbyTNC_prepv1.tex`):
1. Left-right chessboard reflection involution (`rectReflectCell`, `lrReflectFinpartition`,
   `lrReflectPolyominoTilingI123`, `lrReflectPartialPlacement`), symmetric partial placements and
   tilings, and the `{I_2, I_3}` symmetric counting equivalence
   (`lrSymPartialPlacementCount_eq_lrSymPolyominoTilingCount`).
2. Folded horizontal/vertical alphabets `FoldH` (`4` symbols) and `FoldV` (`3` symbols), the
   10-tile interior folded set `lrFoldIntFinset`, and the LR-symmetric Wang tiling characterization
   (`isLRSymmetricPartition_wangI123_iff`).

Even/odd folding, complexity bounds, Erratum 8, and Burnside/Pólya flip-quotients follow in
`Papers.arxiv_2503_17698.SymmetricFolding`.

## Source correspondence

* `TilEnumbyTNC_prepv1.tex` (`arXiv:2503.17698v4`): Section 5.2,
  Example 5.2 (lines 1979–2030, 2060–2064).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_17698

open Combinatorics.Grid

/-! ### Part 1: Left-Right Reflection Involution and Symmetric Placements -/

section LRSymmetry

/-- Left-right reflection equivalence on cells of `rectRegion l h`: `(x, y) ↦ (l - 1 - x, y)`. -/
@[expose] def rectReflectCell (l h : ℕ) : rectRegion l h ≃ rectRegion l h where
  toFun p := ⟨reflectXRectEquiv l p.1, by
    have hp := mem_rectRegion.mp p.2; simp only [reflectXRectEquiv_apply, mem_rectRegion]; omega⟩
  invFun p := ⟨reflectXRectEquiv l p.1, by
    have hp := mem_rectRegion.mp p.2; simp only [reflectXRectEquiv_apply, mem_rectRegion]; omega⟩
  left_inv p := Subtype.ext (Prod.ext (by simp only [reflectXRectEquiv_apply]; omega) rfl)
  right_inv p := Subtype.ext (Prod.ext (by simp only [reflectXRectEquiv_apply]; omega) rfl)

@[simp] lemma rectReflectCell_apply (l h : ℕ) (p : rectRegion l h) :
    (rectReflectCell l h p).1 = ((l : ℤ) - 1 - p.1.1, p.1.2) := rfl

@[simp] lemma rectReflectCell_symm (l h : ℕ) :
    (rectReflectCell l h).symm = rectReflectCell l h := rfl

@[simp] lemma rectReflectCell_involutive (l h : ℕ) (p : rectRegion l h) :
    rectReflectCell l h (rectReflectCell l h p) = p :=
  (rectReflectCell l h).left_inv p

/-- Order isomorphism on `Finset (ℤ × ℤ)` induced by horizontal reflection `reflectXRect l`. -/
@[expose] def reflectXFinsetOrderIso (l : ℕ) : Finset (ℤ × ℤ) ≃o Finset (ℤ × ℤ) where
  toFun := reflectXRect l
  invFun := reflectXRect l
  left_inv := reflectXRect_reflectXRect l
  right_inv := reflectXRect_reflectXRect l
  map_rel_iff' {A B} := by
    change reflectXRect l A ⊆ reflectXRect l B ↔ A ⊆ B
    exact ⟨fun h u hu ↦ by
        have hu' : ((l : ℤ) - 1 - ((l : ℤ) - 1 - u.1), u.2) ∈ A := by
          rwa [show ((l : ℤ) - 1 - ((l : ℤ) - 1 - u.1), u.2) = u from Prod.ext (by omega) rfl]
        have hm := h ((mem_reflectXRect (w := ((l : ℤ) - 1 - u.1, u.2))).mpr hu')
        rw [mem_reflectXRect] at hm
        rwa [show ((l : ℤ) - 1 - ((l : ℤ) - 1 - u.1), u.2) = u from
          Prod.ext (by omega) rfl] at hm,
      fun h u hu ↦ mem_reflectXRect.mpr (h (mem_reflectXRect.mp hu))⟩

@[simp] lemma reflectXFinsetOrderIso_apply (l : ℕ) (P : Finset (ℤ × ℤ)) :
    reflectXFinsetOrderIso l P = reflectXRect l P := rfl

@[simp] lemma apply_reflectXFinsetOrderIso (l : ℕ) (P : Finset (ℤ × ℤ)) :
    (reflectXFinsetOrderIso l).toEmbedding P = reflectXRect l P := rfl

private lemma reflectXRect_rotTranslate_iOmino (l : ℕ) (k : Fin 4) (v : ℤ × ℤ) (n : ℕ) :
    ∃ k' : Fin 4, ∃ v' : ℤ × ℤ,
      reflectXRect l (rotTranslate k v (iOmino n)) = rotTranslate k' v' (iOmino n) := by
  fin_cases k
  · refine ⟨0, ((l : ℤ) - 1 - v.1, v.2), Finset.ext fun w ↦ ?_⟩
    change w ∈ reflectXRect l (rotTranslate (0 : Fin 4) v (iOmino n)) ↔
      w ∈ rotTranslate (0 : Fin 4) ((l : ℤ) - 1 - v.1, v.2) (iOmino n)
    simp only [mem_reflectXRect, mem_rotTranslate, rotK_zero, mem_iOmino, Prod.exists]
    exact ⟨by rintro ⟨a, b, ⟨ha0, hb0, hbn⟩, h⟩; subst ha0; exact ⟨0, b, ⟨rfl, hb0, hbn⟩,
        Prod.ext (by have := congrArg Prod.fst h; dsimp at this ⊢; omega)
          (by have := congrArg Prod.snd h; dsimp at this ⊢; omega)⟩,
      by rintro ⟨a, b, ⟨ha0, hb0, hbn⟩, h⟩; subst ha0; exact ⟨0, b, ⟨rfl, hb0, hbn⟩,
        Prod.ext (by have := congrArg Prod.fst h; dsimp at this ⊢; omega)
          (by have := congrArg Prod.snd h; dsimp at this ⊢; omega)⟩⟩
  · refine ⟨3, ((l : ℤ) - 1 - v.1, v.2), Finset.ext fun w ↦ ?_⟩
    change w ∈ reflectXRect l (rotTranslate (1 : Fin 4) v (iOmino n)) ↔
      w ∈ rotTranslate (3 : Fin 4) ((l : ℤ) - 1 - v.1, v.2) (iOmino n)
    simp only [mem_reflectXRect, mem_rotTranslate, rotK_one, rotK_three, mem_iOmino, Prod.exists]
    exact ⟨by rintro ⟨a, b, ⟨ha0, hb0, hbn⟩, h⟩; subst ha0; exact ⟨0, b, ⟨rfl, hb0, hbn⟩,
        Prod.ext (by have := congrArg Prod.fst h; dsimp at this ⊢; omega)
          (by have := congrArg Prod.snd h; dsimp at this ⊢; omega)⟩,
      by rintro ⟨a, b, ⟨ha0, hb0, hbn⟩, h⟩; subst ha0; exact ⟨0, b, ⟨rfl, hb0, hbn⟩,
        Prod.ext (by have := congrArg Prod.fst h; dsimp at this ⊢; omega)
          (by have := congrArg Prod.snd h; dsimp at this ⊢; omega)⟩⟩
  · refine ⟨2, ((l : ℤ) - 1 - v.1, v.2), Finset.ext fun w ↦ ?_⟩
    change w ∈ reflectXRect l (rotTranslate (2 : Fin 4) v (iOmino n)) ↔
      w ∈ rotTranslate (2 : Fin 4) ((l : ℤ) - 1 - v.1, v.2) (iOmino n)
    simp only [mem_reflectXRect, mem_rotTranslate, rotK_two, mem_iOmino, Prod.exists]
    exact ⟨by rintro ⟨a, b, ⟨ha0, hb0, hbn⟩, h⟩; subst ha0; exact ⟨0, b, ⟨rfl, hb0, hbn⟩,
        Prod.ext (by have := congrArg Prod.fst h; dsimp at this ⊢; omega)
          (by have := congrArg Prod.snd h; dsimp at this ⊢; omega)⟩,
      by rintro ⟨a, b, ⟨ha0, hb0, hbn⟩, h⟩; subst ha0; exact ⟨0, b, ⟨rfl, hb0, hbn⟩,
        Prod.ext (by have := congrArg Prod.fst h; dsimp at this ⊢; omega)
          (by have := congrArg Prod.snd h; dsimp at this ⊢; omega)⟩⟩
  · refine ⟨1, ((l : ℤ) - 1 - v.1, v.2), Finset.ext fun w ↦ ?_⟩
    change w ∈ reflectXRect l (rotTranslate (3 : Fin 4) v (iOmino n)) ↔
      w ∈ rotTranslate (1 : Fin 4) ((l : ℤ) - 1 - v.1, v.2) (iOmino n)
    simp only [mem_reflectXRect, mem_rotTranslate, rotK_one, rotK_three, mem_iOmino, Prod.exists]
    exact ⟨by rintro ⟨a, b, ⟨ha0, hb0, hbn⟩, h⟩; subst ha0; exact ⟨0, b, ⟨rfl, hb0, hbn⟩,
        Prod.ext (by have := congrArg Prod.fst h; dsimp at this ⊢; omega)
          (by have := congrArg Prod.snd h; dsimp at this ⊢; omega)⟩,
      by rintro ⟨a, b, ⟨ha0, hb0, hbn⟩, h⟩; subst ha0; exact ⟨0, b, ⟨rfl, hb0, hbn⟩,
        Prod.ext (by have := congrArg Prod.fst h; dsimp at this ⊢; omega)
          (by have := congrArg Prod.snd h; dsimp at this ⊢; omega)⟩⟩

/-- Horizontal reflection preserves rotational congruence to any I-shaped polyomino `iOmino n`. -/
lemma rotCongruent_reflectXRect_of_iOmino {l n : ℕ} {P : Finset (ℤ × ℤ)} :
    RotCongruent (iOmino n) (reflectXRect l P) ↔ RotCongruent (iOmino n) P := by
  have hfwd : ∀ Q : Finset (ℤ × ℤ),
      RotCongruent (iOmino n) Q → RotCongruent (iOmino n) (reflectXRect l Q) := by
    rintro Q ⟨k, v, rfl⟩
    obtain ⟨k', v', hk'⟩ := reflectXRect_rotTranslate_iOmino l k v n
    exact ⟨k', v', hk'.symm⟩
  exact ⟨fun h ↦ by simpa [reflectXRect_reflectXRect] using hfwd _ h, hfwd P⟩

private lemma reflectXRect_rectRegion (l h : ℕ) :
    reflectXRect l (rectRegion l h) = rectRegion l h := by
  rw [← rectCellsZ2_eq_rectRegion, reflectXRect_rectCellsZ2]

private lemma reflectXFinsetOrderIso_rectRegion (l h : ℕ) :
    reflectXFinsetOrderIso l (rectRegion l h) = rectRegion l h :=
  reflectXRect_rectRegion l h

private lemma mem_parts_reflect_copy {l h : ℕ} (π : Finpartition (rectRegion l h))
    {P : Finset (ℤ × ℤ)} :
    P ∈ ((π.map (reflectXFinsetOrderIso l)).copy
        (reflectXFinsetOrderIso_rectRegion l h)).parts ↔
      ∃ P₀ ∈ π.parts, reflectXRect l P₀ = P := by
  rw [Finpartition.copy_parts, Finpartition.parts_map, Finset.mem_map]; rfl

/-- Left-right reflection involution on `Finpartition (rectRegion l h)`. -/
noncomputable def lrReflectFinpartition (l h : ℕ) :
    Finpartition (rectRegion l h) ≃ Finpartition (rectRegion l h) where
  toFun π := (π.map (reflectXFinsetOrderIso l)).copy (reflectXFinsetOrderIso_rectRegion l h)
  invFun π := (π.map (reflectXFinsetOrderIso l)).copy (reflectXFinsetOrderIso_rectRegion l h)
  left_inv π := Finpartition.ext <| Finset.ext fun P ↦ by
    rw [mem_parts_reflect_copy]
    exact ⟨fun ⟨Q, hQ, hPQ⟩ ↦ by
        obtain ⟨P₀, hP₀, rfl⟩ := (mem_parts_reflect_copy π).mp hQ
        rw [reflectXRect_reflectXRect] at hPQ; exact hPQ ▸ hP₀,
      fun hP ↦ ⟨reflectXRect l P, (mem_parts_reflect_copy π).mpr ⟨P, hP, rfl⟩,
        reflectXRect_reflectXRect l P⟩⟩
  right_inv π := Finpartition.ext <| Finset.ext fun P ↦ by
    rw [mem_parts_reflect_copy]
    exact ⟨fun ⟨Q, hQ, hPQ⟩ ↦ by
        obtain ⟨P₀, hP₀, rfl⟩ := (mem_parts_reflect_copy π).mp hQ
        rw [reflectXRect_reflectXRect] at hPQ; exact hPQ ▸ hP₀,
      fun hP ↦ ⟨reflectXRect l P, (mem_parts_reflect_copy π).mpr ⟨P, hP, rfl⟩,
        reflectXRect_reflectXRect l P⟩⟩

@[simp] lemma mem_parts_lrReflectFinpartition {l h : ℕ} (π : Finpartition (rectRegion l h))
    {P : Finset (ℤ × ℤ)} :
    P ∈ (lrReflectFinpartition l h π).parts ↔ reflectXRect l P ∈ π.parts := by
  change P ∈ ((π.map (reflectXFinsetOrderIso l)).copy
    (reflectXFinsetOrderIso_rectRegion l h)).parts ↔ _
  rw [mem_parts_reflect_copy]
  exact ⟨fun ⟨Q, hQ, hPQ⟩ ↦ by rwa [← hPQ, reflectXRect_reflectXRect],
    fun h ↦ ⟨reflectXRect l P, h, reflectXRect_reflectXRect l P⟩⟩

@[simp] lemma lrReflectFinpartition_symm (l h : ℕ) :
    (lrReflectFinpartition l h).symm = lrReflectFinpartition l h := by
  exact Equiv.ext fun _ ↦ by rfl

@[simp] lemma lrReflectFinpartition_involutive (l h : ℕ)
    (π : Finpartition (rectRegion l h)) :
    lrReflectFinpartition l h (lrReflectFinpartition l h π) = π :=
  (lrReflectFinpartition l h).left_inv π

/-- Left-right symmetry predicate on partitions of `rectRegion l h`. -/
def IsLRSymmetricPartition (l h : ℕ) (π : Finpartition (rectRegion l h)) : Prop :=
  lrReflectFinpartition l h π = π

lemma isLRSymmetricPartition_iff {l h : ℕ} {π : Finpartition (rectRegion l h)} :
    IsLRSymmetricPartition l h π ↔ ∀ P ∈ π.parts, reflectXRect l P ∈ π.parts := by
  rw [IsLRSymmetricPartition, Finpartition.ext_iff, Finset.ext_iff]
  simp only [mem_parts_lrReflectFinpartition]
  exact ⟨fun hP P hmem ↦ (hP (reflectXRect l P)).mp (by rwa [reflectXRect_reflectXRect]),
    fun hP P ↦ ⟨fun hmem ↦ (reflectXRect_reflectXRect l P) ▸ hP _ hmem, fun hmem ↦ hP P hmem⟩⟩

private lemma reflectXRect_mem_of_i123 {l : ℕ} {P : Finset (ℤ × ℤ)} :
    (∃ Q ∈ ({monoI1, dominoI2, straightI3} : Set (Finset (ℤ × ℤ))), RotCongruent Q P) →
      ∃ Q ∈ ({monoI1, dominoI2, straightI3} : Set (Finset (ℤ × ℤ))),
        RotCongruent Q (reflectXRect l P) := by
  rintro ⟨Q, (rfl | rfl | rfl), hQP⟩
  · exact ⟨monoI1, Set.mem_insert _ _, rotCongruent_reflectXRect_of_iOmino.mpr hQP⟩
  · exact ⟨dominoI2, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
      rotCongruent_reflectXRect_of_iOmino.mpr hQP⟩
  · exact ⟨straightI3, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
      rotCongruent_reflectXRect_of_iOmino.mpr hQP⟩

/-- Left-right reflection involution on `{monoI1, dominoI2, straightI3}` tilings of
`rectRegion l h`. -/
noncomputable def lrReflectPolyominoTilingI123 (l h : ℕ) :
    PolyominoTiling {monoI1, dominoI2, straightI3} (rectRegion l h) ≃
      PolyominoTiling {monoI1, dominoI2, straightI3} (rectRegion l h) where
  toFun π := ⟨lrReflectFinpartition l h π.1, fun P hP ↦ by
    rw [mem_parts_lrReflectFinpartition] at hP
    simpa [reflectXRect_reflectXRect] using reflectXRect_mem_of_i123 (l := l) (π.2 _ hP)⟩
  invFun π := ⟨lrReflectFinpartition l h π.1, fun P hP ↦ by
    rw [mem_parts_lrReflectFinpartition] at hP
    simpa [reflectXRect_reflectXRect] using reflectXRect_mem_of_i123 (l := l) (π.2 _ hP)⟩
  left_inv π := Subtype.ext (lrReflectFinpartition_involutive l h π.1)
  right_inv π := Subtype.ext (lrReflectFinpartition_involutive l h π.1)

@[simp] lemma lrReflectPolyominoTilingI123_involutive (l h : ℕ)
    (π : PolyominoTiling {monoI1, dominoI2, straightI3} (rectRegion l h)) :
    lrReflectPolyominoTilingI123 l h (lrReflectPolyominoTilingI123 l h π) = π :=
  (lrReflectPolyominoTilingI123 l h).left_inv π

lemma lrReflectPolyominoTilingI123_eq_self_iff (l h : ℕ)
    (π : PolyominoTiling {monoI1, dominoI2, straightI3} (rectRegion l h)) :
    lrReflectPolyominoTilingI123 l h π = π ↔ IsLRSymmetricPartition l h π.1 :=
  Subtype.ext_iff

private noncomputable def lrReflectPartialPlacementFun (M : Set (Finset (ℤ × ℤ))) (l h : ℕ)
    (hClosed : ∀ Q ∈ M, ∀ P, RotCongruent Q P →
      ∃ Q' ∈ M, RotCongruent Q' (reflectXRect l P))
    (S : PartialPlacement M (rectRegion l h)) :
    PartialPlacement M (rectRegion l h) :=
  have hS := isPartialPlacement_iff.mp S.2
  ⟨S.1.map (reflectXFinsetOrderIso l).toEmbedding, isPartialPlacement_iff.mpr
    ⟨fun P hP ↦ by
        obtain ⟨P₀, hP₀, hPP⟩ := Finset.mem_map.mp hP
        rw [apply_reflectXFinsetOrderIso] at hPP; subst hPP
        intro x hx
        have hx₁ : x ∈ reflectXRect l (rectRegion l h) :=
          mem_reflectXRect.mpr (hS.1 P₀ hP₀ (mem_reflectXRect.mp hx))
        rwa [reflectXRect_rectRegion] at hx₁,
      fun P hP ↦ by
        obtain ⟨P₀, hP₀, hPP⟩ := Finset.mem_map.mp hP
        rw [apply_reflectXFinsetOrderIso] at hPP; subst hPP
        obtain ⟨x, hx⟩ := hS.2.1 P₀ hP₀
        exact ⟨((l : ℤ) - 1 - x.1, x.2), mem_reflectXRect.mpr (by
          rw [show ((l : ℤ) - 1 - ((l : ℤ) - 1 - x.1), x.2) = x from Prod.ext (by omega) rfl]
          exact hx)⟩,
      fun A hA B hB hne ↦ by
        obtain ⟨A₀, hA₀, hAA⟩ := Finset.mem_map.mp hA
        obtain ⟨B₀, hB₀, hBB⟩ := Finset.mem_map.mp hB
        rw [apply_reflectXFinsetOrderIso] at hAA hBB; subst hAA; subst hBB
        have hne₀ : A₀ ≠ B₀ := fun heq ↦ hne (congrArg _ heq)
        exact Finset.disjoint_left.mpr fun x hxA hxB ↦
          Finset.disjoint_left.mp (hS.2.2.1 hA₀ hB₀ hne₀)
            (mem_reflectXRect.mp hxA) (mem_reflectXRect.mp hxB),
      fun P hP ↦ by
        obtain ⟨P₀, hP₀, hPP⟩ := Finset.mem_map.mp hP
        rw [apply_reflectXFinsetOrderIso] at hPP; subst hPP
        obtain ⟨Q, hQM, hQP⟩ := hS.2.2.2 P₀ hP₀
        exact hClosed Q hQM P₀ hQP⟩⟩

/-- Left-right reflection involution on partial placements of `M` in `rectRegion l h` when `M` is
closed under horizontal reflection modulo rotational congruence. -/
noncomputable def lrReflectPartialPlacement (M : Set (Finset (ℤ × ℤ))) (l h : ℕ)
    (hClosed : ∀ Q ∈ M, ∀ P, RotCongruent Q P →
      ∃ Q' ∈ M, RotCongruent Q' (reflectXRect l P)) :
    PartialPlacement M (rectRegion l h) ≃ PartialPlacement M (rectRegion l h) where
  toFun := lrReflectPartialPlacementFun M l h hClosed
  invFun := lrReflectPartialPlacementFun M l h hClosed
  left_inv S := Subtype.ext <| Finset.ext fun P ↦ by
    change P ∈ (S.1.map (reflectXFinsetOrderIso l).toEmbedding).map
      (reflectXFinsetOrderIso l).toEmbedding ↔ P ∈ S.1
    simp only [Finset.mem_map, apply_reflectXFinsetOrderIso]
    exact ⟨fun ⟨Q, ⟨R, hRS, hRQ⟩, hQP⟩ ↦ by subst hQP; subst hRQ; rwa [reflectXRect_reflectXRect],
      fun hPS ↦ ⟨reflectXRect l P, ⟨P, hPS, rfl⟩, reflectXRect_reflectXRect l P⟩⟩
  right_inv S := Subtype.ext <| Finset.ext fun P ↦ by
    change P ∈ (S.1.map (reflectXFinsetOrderIso l).toEmbedding).map
      (reflectXFinsetOrderIso l).toEmbedding ↔ P ∈ S.1
    simp only [Finset.mem_map, apply_reflectXFinsetOrderIso]
    exact ⟨fun ⟨Q, ⟨R, hRS, hRQ⟩, hQP⟩ ↦ by subst hQP; subst hRQ; rwa [reflectXRect_reflectXRect],
      fun hPS ↦ ⟨reflectXRect l P, ⟨P, hPS, rfl⟩, reflectXRect_reflectXRect l P⟩⟩

@[simp] lemma mem_lrReflectPartialPlacement {M : Set (Finset (ℤ × ℤ))} {l h : ℕ}
    {hClosed : ∀ Q ∈ M, ∀ P, RotCongruent Q P →
      ∃ Q' ∈ M, RotCongruent Q' (reflectXRect l P)}
    {S : PartialPlacement M (rectRegion l h)} {P : Finset (ℤ × ℤ)} :
    P ∈ (lrReflectPartialPlacement M l h hClosed S).1 ↔ reflectXRect l P ∈ S.1 := by
  change P ∈ S.1.map (reflectXFinsetOrderIso l).toEmbedding ↔ _
  simp only [Finset.mem_map, apply_reflectXFinsetOrderIso]
  exact ⟨fun ⟨Q, hQ, hPQ⟩ ↦ by subst hPQ; rwa [reflectXRect_reflectXRect],
    fun hPS ↦ ⟨reflectXRect l P, hPS, reflectXRect_reflectXRect l P⟩⟩

@[simp] lemma lrReflectPartialPlacement_involutive {M : Set (Finset (ℤ × ℤ))} {l h : ℕ}
    {hClosed : ∀ Q ∈ M, ∀ P, RotCongruent Q P →
      ∃ Q' ∈ M, RotCongruent Q' (reflectXRect l P)}
    (S : PartialPlacement M (rectRegion l h)) :
    lrReflectPartialPlacement M l h hClosed (lrReflectPartialPlacement M l h hClosed S) = S :=
  (lrReflectPartialPlacement M l h hClosed).left_inv S

lemma reflectXRect_closed_i23 (l : ℕ) :
    ∀ Q ∈ ({dominoI2, straightI3} : Set (Finset (ℤ × ℤ))), ∀ P,
      RotCongruent Q P → ∃ Q' ∈ ({dominoI2, straightI3} : Set (Finset (ℤ × ℤ))),
        RotCongruent Q' (reflectXRect l P) := by
  rintro Q (rfl | rfl) P hQP
  · exact ⟨dominoI2, Set.mem_insert _ _, rotCongruent_reflectXRect_of_iOmino.mpr hQP⟩
  · exact ⟨straightI3, Set.mem_insert_of_mem _ (Set.mem_singleton _),
      rotCongruent_reflectXRect_of_iOmino.mpr hQP⟩

/-- Left-right symmetry predicate on partial placements inside `rectRegion l h`. -/
def IsLRSymmetricPartialPlacement {M : Set (Finset (ℤ × ℤ))} (l h : ℕ)
    (S : PartialPlacement M (rectRegion l h)) : Prop :=
  ∀ P ∈ S.1, reflectXRect l P ∈ S.1

lemma lrReflectPartialPlacement_eq_self_iff {M : Set (Finset (ℤ × ℤ))} {l h : ℕ}
    {hClosed : ∀ Q ∈ M, ∀ P, RotCongruent Q P →
      ∃ Q' ∈ M, RotCongruent Q' (reflectXRect l P)}
    (S : PartialPlacement M (rectRegion l h)) :
    lrReflectPartialPlacement M l h hClosed S = S ↔ IsLRSymmetricPartialPlacement l h S := by
  rw [Subtype.ext_iff, Finset.ext_iff, IsLRSymmetricPartialPlacement]
  simp only [mem_lrReflectPartialPlacement]
  exact ⟨fun heq P hPS ↦ (heq (reflectXRect l P)).mp (by rwa [reflectXRect_reflectXRect]),
    fun hsym P ↦ ⟨fun hRP ↦ (reflectXRect_reflectXRect l P) ▸ hsym _ hRP, fun hPS ↦ hsym P hPS⟩⟩

/-- Total count of left-right symmetric partial placements of `M` inside `rectRegion l h`. -/
noncomputable def lrSymPartialPlacementCount (M : Set (Finset (ℤ × ℤ))) (l h : ℕ) : ℕ := by
  classical
  exact Fintype.card
    { S : PartialPlacement M (rectRegion l h) // IsLRSymmetricPartialPlacement l h S }

lemma lrSymPartialPlacementCount_eq_card (M : Set (Finset (ℤ × ℤ))) (l h : ℕ)
    [Fintype { S : PartialPlacement M (rectRegion l h) // IsLRSymmetricPartialPlacement l h S }] :
    lrSymPartialPlacementCount M l h =
      Fintype.card
        { S : PartialPlacement M (rectRegion l h) // IsLRSymmetricPartialPlacement l h S } := by
  unfold lrSymPartialPlacementCount; convert rfl

/-- Total count of left-right symmetric polyomino tilings of `rectRegion l h` by `M`. -/
noncomputable def lrSymPolyominoTilingCount (M : Set (Finset (ℤ × ℤ))) (l h : ℕ) : ℕ := by
  classical
  exact Fintype.card { π : PolyominoTiling M (rectRegion l h) // IsLRSymmetricPartition l h π.1 }

lemma lrSymPolyominoTilingCount_eq_card (M : Set (Finset (ℤ × ℤ))) (l h : ℕ)
    [Fintype { π : PolyominoTiling M (rectRegion l h) // IsLRSymmetricPartition l h π.1 }] :
    lrSymPolyominoTilingCount M l h =
      Fintype.card
        { π : PolyominoTiling M (rectRegion l h) // IsLRSymmetricPartition l h π.1 } := by
  unfold lrSymPolyominoTilingCount; convert rfl

/-- `partialPlacementEquivMonoTiling` preserves left-right symmetry for `{dominoI2, straightI3}`
inside `rectRegion l h`. -/
theorem isLRSymmetric_partialPlacementEquiv_i23 (l h : ℕ)
    (S : PartialPlacement {dominoI2, straightI3} (rectRegion l h)) :
    IsLRSymmetricPartition l h
        (partialPlacementEquivMonoTiling hnot_monoI1_i23 S).1 ↔
      IsLRSymmetricPartialPlacement l h S := by
  let W := partialPlacementEquivMonoTiling hnot_monoI1_i23 (R := rectRegion l h)
  have hiff : ∀ P ∈ (W S).1.parts, (P.card = 1 ∨ P ∈ S.1) := fun P hP ↦
    (mem_partialPlacementEquivMonoTiling_parts hnot_monoI1_i23 S hP).symm
  have hsubS : ∀ P ∈ S.1, P ∈ (W S).1.parts := fun P hPS ↦
    subset_partialPlacementEquivMonoTiling_parts hnot_monoI1_i23 S hPS
  have hS := isPartialPlacement_iff.mp S.2
  rw [isLRSymmetricPartition_iff, IsLRSymmetricPartialPlacement]; constructor
  · intro hsym P hPS
    have hRP := hsym P (hsubS P hPS)
    rcases hiff (reflectXRect l P) hRP with hc1 | hmem
    · have hPc : P.card = 1 := by simpa [reflectXRect_def] using hc1
      rcases hS.2.2.2 P hPS with ⟨Q, (rfl | rfl), hc⟩
      · have := hc.card_eq; rw [dominoI2_def, card_iOmino] at this; omega
      · have := hc.card_eq; rw [straightI3_def, card_iOmino] at this; omega
    · exact hmem
  · intro hsym P hP
    rcases hiff P hP with hc1 | hPS
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
      have huR : u ∈ rectRegion l h := (W S).1.le hP (Finset.mem_singleton_self u)
      have hruR : reflectXRectEquiv l u ∈ rectRegion l h := (rectReflectCell l h ⟨u, huR⟩).2
      obtain ⟨Q, hQ, hmem⟩ := (W S).1.exists_mem hruR
      have hQc1 : Q.card = 1 := by
        rcases hiff Q hQ with h1 | hQS
        · exact h1
        · have hRQS := hsym Q hQS
          have hdisj := (W S).1.disjoint hP (hsubS (reflectXRect l Q) hRQS)
          have hin : u ∈ reflectXRect l Q := mem_reflectXRect.mpr hmem
          have heq : ({u} : Finset (ℤ × ℤ)) = reflectXRect l Q :=
            by_contra fun hne ↦ Finset.disjoint_left.mp (hdisj hne)
              (Finset.mem_singleton_self u) hin
          have hcard : Q.card = 1 := by
            rw [← Finset.card_map (reflectXRectEquiv l).toEmbedding, ← reflectXRect_def,
              ← heq, Finset.card_singleton]
          rcases hS.2.2.2 Q hQS with ⟨X, (rfl | rfl), hc⟩
          · have := hc.card_eq; rw [dominoI2_def, card_iOmino] at this; omega
          · have := hc.card_eq; rw [straightI3_def, card_iOmino] at this; omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hQc1
      have hv : v = reflectXRectEquiv l u := (Finset.mem_singleton.mp hmem).symm
      subst hv
      simpa [reflectXRect_def] using hQ
    · exact hsubS (reflectXRect l P) (hsym P hPS)

/-- Total left-right symmetric partial placements of `{dominoI2, straightI3}` in
`rectRegion l h` equal left-right symmetric tilings by `{monoI1, dominoI2, straightI3}`. -/
theorem lrSymPartialPlacementCount_eq_lrSymPolyominoTilingCount (l h : ℕ) :
    lrSymPartialPlacementCount {dominoI2, straightI3} l h =
      lrSymPolyominoTilingCount {monoI1, dominoI2, straightI3} l h := by
  classical
  let W := partialPlacementEquivMonoTiling hnot_monoI1_i23 (R := rectRegion l h)
  unfold lrSymPartialPlacementCount lrSymPolyominoTilingCount
  let e : { S : PartialPlacement {dominoI2, straightI3} (rectRegion l h) //
        IsLRSymmetricPartialPlacement l h S } ≃
      { π : PolyominoTiling {monoI1, dominoI2, straightI3} (rectRegion l h) //
        IsLRSymmetricPartition l h π.1 } :=
    { toFun := fun S ↦ ⟨W S.1, (isLRSymmetric_partialPlacementEquiv_i23 l h S.1).mpr S.2⟩
      invFun := fun π ↦ ⟨W.symm π.1, (isLRSymmetric_partialPlacementEquiv_i23 l h (W.symm π.1)).mp
        (by
          have hsym : IsLRSymmetricPartition l h (W (W.symm π.1)).1 := by
            rw [W.apply_symm_apply]; exact π.2
          exact hsym)⟩
      left_inv := fun S ↦ Subtype.ext (W.left_inv S.1)
      right_inv := fun π ↦ Subtype.ext (W.right_inv π.1) }
  exact Fintype.card_congr e

end LRSymmetry

/-! ### Part 2: Folded Alphabets, Interior Folded Tile Set, and Symmetry Bridge -/

section FoldedAlphabets

/-- Horizontal folded alphabet pairs `{(0, 0), (1, 1), (1, 2), (2, 1)}` (`\hat{\Theta}`, line 2062).
-/
@[expose] def foldHFinset : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (1, 2), (2, 1)}

/-- Folded horizontal edge alphabet `\hat{\Theta}` of cardinality `4`. -/
abbrev FoldH : Type := { p : Fin 3 × Fin 3 // p ∈ foldHFinset }

lemma foldHFinset_def :
    foldHFinset = {(0, 0), (1, 1), (1, 2), (2, 1)} := by rfl

/-- Folded horizontal boundary label `♯ = (0, 0)` in `FoldH`. -/
@[expose] def h0 : FoldH := ⟨(0, 0), by decide⟩
/-- Folded horizontal symmetric label `11 = (1, 1)` in `FoldH`. -/
@[expose] def h11 : FoldH := ⟨(1, 1), by decide⟩
/-- Folded horizontal mirror-pair label `12 = (1, 2)` in `FoldH`. -/
@[expose] def h12 : FoldH := ⟨(1, 2), by decide⟩
/-- Folded horizontal mirror-pair label `21 = (2, 1)` in `FoldH`. -/
@[expose] def h21 : FoldH := ⟨(2, 1), by decide⟩

@[simp] lemma h0_val : h0.1 = (0, 0) := by rfl
@[simp] lemma h11_val : h11.1 = (1, 1) := by rfl
@[simp] lemma h12_val : h12.1 = (1, 2) := by rfl
@[simp] lemma h21_val : h21.1 = (2, 1) := by rfl

lemma foldH_eq_cases (x : FoldH) : x = h0 ∨ x = h11 ∨ x = h12 ∨ x = h21 := by
  rcases x with ⟨⟨a, b⟩, hx⟩
  rw [foldHFinset_def] at hx
  fin_cases a <;> fin_cases b <;>
    first
    | exact Or.inl (Subtype.ext rfl)
    | exact Or.inr (Or.inl (Subtype.ext rfl))
    | exact Or.inr (Or.inr (Or.inl (Subtype.ext rfl)))
    | exact Or.inr (Or.inr (Or.inr (Subtype.ext rfl)))
    | exact False.elim (by revert hx; decide)

/-- Size of `\hat{\Theta}` is `4` (line 2064). -/
theorem card_foldH : Fintype.card FoldH = 4 := by decide

/-- Vertical folded alphabet pairs `{(0, 0), (1, 1), (2, 2)}` (`\hat{\Sigma}`, line 2062). -/
@[expose] def foldVFinset : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}

lemma foldVFinset_def : foldVFinset = {(0, 0), (1, 1), (2, 2)} := by rfl

/-- Folded vertical edge alphabet `\hat{\Sigma}` of cardinality `3`. -/
abbrev FoldV : Type := { p : Fin 3 × Fin 3 // p ∈ foldVFinset }

/-- Folded vertical boundary label `♯ = (0, 0)` in `FoldV`. -/
@[expose] def v0 : FoldV := ⟨(0, 0), by decide⟩
/-- Folded vertical symmetric label `11 = (1, 1)` in `FoldV`. -/
@[expose] def v11 : FoldV := ⟨(1, 1), by decide⟩
/-- Folded vertical symmetric label `22 = (2, 2)` in `FoldV`. -/
@[expose] def v22 : FoldV := ⟨(2, 2), by decide⟩

@[simp] lemma v0_val : v0.1 = (0, 0) := by rfl
@[simp] lemma v11_val : v11.1 = (1, 1) := by rfl
@[simp] lemma v22_val : v22.1 = (2, 2) := by rfl

lemma foldV_eq_cases (x : FoldV) : x = v0 ∨ x = v11 ∨ x = v22 := by
  rcases x with ⟨⟨a, b⟩, hx⟩
  rw [foldVFinset_def] at hx
  fin_cases a <;> fin_cases b <;>
    first
    | exact Or.inl (Subtype.ext rfl)
    | exact Or.inr (Or.inl (Subtype.ext rfl))
    | exact Or.inr (Or.inr (Subtype.ext rfl))
    | exact False.elim (by revert hx; decide)

/-- Size of `\hat{\Sigma}` is `3` (line 2064). -/
theorem card_foldV : Fintype.card FoldV = 3 := by decide

/-- Diagonal bijection between `Fin 3` and `FoldV`: `i ↦ (i, i)`. -/
@[expose] def fin3ToFoldV : Fin 3 ≃ FoldV where
  toFun a := ⟨(a, a), by fin_cases a <;> decide⟩
  invFun x := x.1.1
  left_inv a := rfl
  right_inv x := Subtype.ext <| by
    rcases x with ⟨⟨a, b⟩, hx⟩
    fin_cases a <;> fin_cases b <;> first | exact rfl | exact False.elim (by revert hx; decide)

@[simp] lemma fin3ToFoldV_apply (a : Fin 3) : (fin3ToFoldV a).1 = (a, a) := by rfl
@[simp] lemma fin3ToFoldV_symm_apply (x : FoldV) : fin3ToFoldV.symm x = x.1.1 := by rfl
@[simp] lemma fin3ToFoldV_zero : fin3ToFoldV 0 = v0 := by rfl
@[simp] lemma fin3ToFoldV_one : fin3ToFoldV 1 = v11 := by rfl
@[simp] lemma fin3ToFoldV_two : fin3ToFoldV 2 = v22 := by rfl

/-- Fold a symmetric tile pair `(w, w')` into a stacked Wang tile
`⟨(w.left, w'.right), (w.top, w'.top), (w.bottom, w'.bottom), (w.right, w'.left)⟩` (line 2015). -/
@[expose] def foldWangTilePair {Θ S : Type*} (w w' : WangTile Θ S) :
    WangTile (Θ × Θ) (S × S) :=
  ⟨(w.left, w'.right), (w.top, w'.top), (w.bottom, w'.bottom), (w.right, w'.left)⟩

@[simp] lemma foldWangTilePair_left {Θ S : Type*} (w w' : WangTile Θ S) :
    (foldWangTilePair w w').left = (w.left, w'.right) := by rfl
@[simp] lemma foldWangTilePair_top {Θ S : Type*} (w w' : WangTile Θ S) :
    (foldWangTilePair w w').top = (w.top, w'.top) := by rfl
@[simp] lemma foldWangTilePair_bottom {Θ S : Type*} (w w' : WangTile Θ S) :
    (foldWangTilePair w w').bottom = (w.bottom, w'.bottom) := by rfl
@[simp] lemma foldWangTilePair_right {Θ S : Type*} (w w' : WangTile Θ S) :
    (foldWangTilePair w w').right = (w.right, w'.left) := by rfl

lemma foldWangTilePair_injective {Θ S : Type*} :
    Function.Injective (fun p : WangTile Θ S × WangTile Θ S ↦ foldWangTilePair p.1 p.2) := by
  rintro ⟨⟨a₁, a₂, a₃, a₄⟩, ⟨b₁, b₂, b₃, b₄⟩⟩ ⟨⟨c₁, c₂, c₃, c₄⟩, ⟨d₁, d₂, d₃, d₄⟩⟩ h
  cases h; rfl

/-- The 10 left-right corresponding tile pairs in `i123Tiles × i123Tiles` (lines 2020–2022). -/
@[expose] def lrSymPairsList : List (WangTile (Fin 3) (Fin 3) × WangTile (Fin 3) (Fin 3)) :=
  [(⟨0, 0, 0, 2⟩, ⟨1, 0, 0, 0⟩), (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 2⟩),
   (⟨0, 0, 0, 1⟩, ⟨1, 0, 0, 0⟩), (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩),
   (⟨2, 0, 0, 1⟩, ⟨2, 0, 0, 1⟩), (⟨0, 0, 2, 0⟩, ⟨0, 0, 2, 0⟩),
   (⟨0, 2, 1, 0⟩, ⟨0, 2, 1, 0⟩), (⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩),
   (⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩), (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)]

lemma lrSymPairsList_def :
    lrSymPairsList =
      [(⟨0, 0, 0, 2⟩, ⟨1, 0, 0, 0⟩), (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 2⟩),
       (⟨0, 0, 0, 1⟩, ⟨1, 0, 0, 0⟩), (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩),
       (⟨2, 0, 0, 1⟩, ⟨2, 0, 0, 1⟩), (⟨0, 0, 2, 0⟩, ⟨0, 0, 2, 0⟩),
       (⟨0, 2, 1, 0⟩, ⟨0, 2, 1, 0⟩), (⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩),
       (⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩), (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)] := by rfl

/-- Finset of the 10 left-right corresponding tile pairs (lines 2020–2022). -/
@[expose] def lrSymPairsFinset : Finset (WangTile (Fin 3) (Fin 3) × WangTile (Fin 3) (Fin 3)) :=
  lrSymPairsList.toFinset

lemma lrSymPairsFinset_def : lrSymPairsFinset = lrSymPairsList.toFinset := by rfl

@[simp] lemma mem_lrSymPairsFinset {p : WangTile (Fin 3) (Fin 3) × WangTile (Fin 3) (Fin 3)} :
    p ∈ lrSymPairsFinset ↔ p ∈ lrSymPairsList := List.mem_toFinset

/-- List of the 10 folded interior tiles in `WangTile FoldH FoldV` (lines 2027–2028). -/
@[expose] def lrFoldIntList : List (WangTile FoldH FoldV) :=
  [⟨h0, v0, v0, h21⟩, ⟨h12, v0, v0, h0⟩, ⟨h0, v0, v0, h11⟩, ⟨h11, v0, v0, h0⟩,
   ⟨h21, v0, v0, h12⟩, ⟨h0, v0, v22, h0⟩, ⟨h0, v22, v11, h0⟩, ⟨h0, v11, v0, h0⟩,
   ⟨h0, v0, v11, h0⟩, ⟨h0, v0, v0, h0⟩]

lemma lrFoldIntList_def :
    lrFoldIntList =
      [⟨h0, v0, v0, h21⟩, ⟨h12, v0, v0, h0⟩, ⟨h0, v0, v0, h11⟩, ⟨h11, v0, v0, h0⟩,
       ⟨h21, v0, v0, h12⟩, ⟨h0, v0, v22, h0⟩, ⟨h0, v22, v11, h0⟩, ⟨h0, v11, v0, h0⟩,
       ⟨h0, v0, v11, h0⟩, ⟨h0, v0, v0, h0⟩] := by rfl

/-- The 10 folded interior tiles in `WangTile FoldH FoldV` (lines 2027–2028). -/
@[expose] def lrFoldIntFinset : Finset (WangTile FoldH FoldV) := lrFoldIntList.toFinset

lemma lrFoldIntFinset_def : lrFoldIntFinset = lrFoldIntList.toFinset := by rfl

@[simp] lemma mem_lrFoldIntFinset {t : WangTile FoldH FoldV} :
    t ∈ lrFoldIntFinset ↔ t ∈ lrFoldIntList := List.mem_toFinset

/-- Unweighted interior folded tile set in `Set (WangTile FoldH FoldV)`. -/
@[expose] def lrFoldIntSet : Set (WangTile FoldH FoldV) :=
  (lrFoldIntFinset : Set (WangTile FoldH FoldV))

lemma lrFoldIntSet_def : lrFoldIntSet = (lrFoldIntFinset : Set (WangTile FoldH FoldV)) := by rfl

/-- Map any `WangTile FoldH FoldV` to `WangTile (Fin 3 × Fin 3) (Fin 3 × Fin 3)`. -/
@[expose] def foldTileToPair (t : WangTile FoldH FoldV) :
    WangTile (Fin 3 × Fin 3) (Fin 3 × Fin 3) :=
  ⟨t.left.1, t.top.1, t.bottom.1, t.right.1⟩

@[simp] lemma foldTileToPair_left (t : WangTile FoldH FoldV) :
    (foldTileToPair t).left = t.left.1 := by rfl
@[simp] lemma foldTileToPair_top (t : WangTile FoldH FoldV) :
    (foldTileToPair t).top = t.top.1 := by rfl
@[simp] lemma foldTileToPair_bottom (t : WangTile FoldH FoldV) :
    (foldTileToPair t).bottom = t.bottom.1 := by rfl
@[simp] lemma foldTileToPair_right (t : WangTile FoldH FoldV) :
    (foldTileToPair t).right = t.right.1 := by rfl

lemma foldTileToPair_injective : Function.Injective foldTileToPair := by
  rintro ⟨⟨a, _⟩, ⟨b, _⟩, ⟨c, _⟩, ⟨d, _⟩⟩ ⟨⟨a', _⟩, ⟨b', _⟩, ⟨c', _⟩, ⟨d', _⟩⟩ h
  cases h; rfl

private lemma toFinset_eq_toFinset_of_all {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.all (fun x ↦ decide (x ∈ l₂)) = true)
    (h₂ : l₂.all (fun x ↦ decide (x ∈ l₁)) = true) :
    l₁.toFinset = l₂.toFinset := by
  ext x; simp only [List.mem_toFinset]
  exact ⟨fun hx ↦ by simpa using List.all_eq_true.mp h₁ x hx,
    fun hx ↦ by simpa using List.all_eq_true.mp h₂ x hx⟩

private lemma image_toFinset_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) :
    l.toFinset.image f = (l.map f).toFinset := by
  ext y; simp [Finset.mem_image, List.mem_toFinset, List.mem_map]

/-- Exact correspondence between `lrSymPairsFinset` under `foldWangTilePair` and
`lrFoldIntFinset` under `foldTileToPair`. -/
theorem lrSymPairs_image_eq_lrFoldInt :
    lrSymPairsFinset.image (fun p ↦ foldWangTilePair p.1 p.2) =
      lrFoldIntFinset.image foldTileToPair := by
  rw [lrSymPairsFinset_def, lrFoldIntFinset_def, image_toFinset_eq, image_toFinset_eq]
  exact toFinset_eq_toFinset_of_all (by decide) (by decide)

lemma lrSymPairs_mem_iff_lrFoldInt
    {p : WangTile (Fin 3) (Fin 3) × WangTile (Fin 3) (Fin 3)} :
    p ∈ lrSymPairsFinset →
      ∃ t ∈ lrFoldIntFinset, foldTileToPair t = foldWangTilePair p.1 p.2 := fun hp ↦ by
  have hmem : foldWangTilePair p.1 p.2 ∈ lrFoldIntFinset.image foldTileToPair := by
    rw [← lrSymPairs_image_eq_lrFoldInt]; exact Finset.mem_image_of_mem _ hp
  exact Finset.mem_image.mp hmem

lemma lrFoldInt_mem_iff_lrSymPairs {t : WangTile FoldH FoldV} :
    t ∈ lrFoldIntFinset →
      ∃ p ∈ lrSymPairsFinset, foldWangTilePair p.1 p.2 = foldTileToPair t := fun ht ↦ by
  have hmem : foldTileToPair t ∈ lrSymPairsFinset.image (fun p ↦ foldWangTilePair p.1 p.2) := by
    rw [lrSymPairs_image_eq_lrFoldInt]; exact Finset.mem_image_of_mem _ ht
  exact Finset.mem_image.mp hmem

private def i123TilesList : List (WangTile (Fin 3) (Fin 3)) :=
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 2⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩,
   ⟨0, 2, 1, 0⟩, ⟨2, 0, 0, 1⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩]

private lemma mem_i123Tiles_of_mem_list {t : WangTile (Fin 3) (Fin 3)}
    (h : t ∈ i123TilesList) : t ∈ i123Tiles := by
  rw [i123Tiles_def, i23Tiles_def, i23Finset_def]
  simp only [i123TilesList, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma lrSymPairs_mem_i123Tiles
    {p : WangTile (Fin 3) (Fin 3) × WangTile (Fin 3) (Fin 3)}
    (hp : p ∈ lrSymPairsFinset) : p.1 ∈ i123Tiles ∧ p.2 ∈ i123Tiles := by
  rw [lrSymPairsFinset_def, List.mem_toFinset] at hp
  have hall : lrSymPairsList.all (fun q ↦
      decide (q.1 ∈ i123TilesList ∧ q.2 ∈ i123TilesList)) = true := by decide
  have hq : p.1 ∈ i123TilesList ∧ p.2 ∈ i123TilesList := by
    simpa using List.all_eq_true.mp hall p hp
  exact ⟨mem_i123Tiles_of_mem_list hq.1, mem_i123Tiles_of_mem_list hq.2⟩

private lemma i123_part_tile_determines_reflect {l h : ℕ}
    (t : RegionWangTiling (Fin 3) (Fin 3) (rectRegion l h) 0 0)
    (ht : ∀ u : rectRegion l h, t.tile u ∈ i123Tiles)
    (hsym : IsLRSymmetricPartition l h (wangTilingFinpartition t)) :
    ∀ u : rectRegion l h, (t.tile u, t.tile (rectReflectCell l h u)) ∈ lrSymPairsFinset := by
  intro u
  let π := wangTilingFinpartition t
  have huP : u.1 ∈ π.part u.1 := π.mem_part u.2
  have hPmem : π.part u.1 ∈ π.parts := π.part_mem.mpr u.2
  have hRefMem : reflectXRect l (π.part u.1) ∈ π.parts :=
    (isLRSymmetricPartition_iff.mp hsym) _ hPmem
  let tP : IrreducibleWangTiling (Fin 3) (Fin 3) (π.part u.1) 0 0 :=
    ⟨restrictWangTilingPart t hPmem, π.nonempty_of_mem_parts hPmem,
      connected_glueGraph_restrictWangTilingPart t hPmem⟩
  let tR : IrreducibleWangTiling (Fin 3) (Fin 3) (reflectXRect l (π.part u.1)) 0 0 :=
    ⟨restrictWangTilingPart t hRefMem, π.nonempty_of_mem_parts hRefMem,
      connected_glueGraph_restrictWangTilingPart t hRefMem⟩
  have htP : ∀ w : π.part u.1, tP.1.tile w ∈ i123Tiles := fun w ↦ by
    change (restrictWangTilingPart t hPmem).tile w ∈ i123Tiles
    rw [restrictWangTilingPart_tile]; exact ht _
  have htR : ∀ w : reflectXRect l (π.part u.1), tR.1.tile w ∈ i123Tiles := fun w ↦ by
    change (restrictWangTilingPart t hRefMem).tile w ∈ i123Tiles
    rw [restrictWangTilingPart_tile]; exact ht _
  have huTile : t.tile u = tP.1.tile ⟨u.1, huP⟩ :=
    (restrictWangTilingPart_tile t hPmem ⟨u.1, huP⟩).symm
  have hruMem : (rectReflectCell l h u).1 ∈ reflectXRect l (π.part u.1) :=
    mem_reflectXRect.mpr <| by
      rw [rectReflectCell_apply,
        show ((l : ℤ) - 1 - ((l : ℤ) - 1 - u.1.1), u.1.2) = u.1 from Prod.ext (by omega) rfl]
      exact huP
  have hruTile : t.tile (rectReflectCell l h u) = tR.1.tile ⟨(rectReflectCell l h u).1, hruMem⟩ :=
    (restrictWangTilingPart_tile t hRefMem ⟨(rectReflectCell l h u).1, hruMem⟩).symm
  have hR_card : (reflectXRect l (π.part u.1)).card = (π.part u.1).card := by
    simp [reflectXRect_def]
  rw [huTile, hruTile]
  rcases i123_classify_part (π.nonempty_of_mem_parts hPmem) tP htP with
    ⟨u₀, hPeq, htile⟩ | ⟨v, hPeq, htile⟩ | ⟨v, hPeq, htile⟩ | ⟨v, hPeq, htile⟩ | ⟨v, hPeq, htile⟩
  · have hrc : (reflectXRect l (π.part u.1)).card = 1 := by rw [hR_card, hPeq]; simp
    have h1 : tP.1.tile ⟨u.1, huP⟩ = ⟨0, 0, 0, 0⟩ := htile _
    have h2 : tR.1.tile ⟨(rectReflectCell l h u).1, hruMem⟩ = ⟨0, 0, 0, 0⟩ := by
      rcases i123_classify_part (π.nonempty_of_mem_parts hRefMem) tR htR with
        ⟨_, _, h⟩ | ⟨_, hR', _⟩ | ⟨_, hR', _⟩ | ⟨_, hR', _⟩ | ⟨_, hR', _⟩
      · exact h _
      all_goals
        have hcc := congrArg Finset.card hR'
        simp only [hrc, Finset.card_map, dominoI2_def, straightI3_def, card_iOmino,
          card_horizDomino, card_horizStraight] at hcc
        omega
    rw [h1, h2, lrSymPairsFinset_def, List.mem_toFinset]; decide
  · have hReq : reflectXRect l (π.part u.1) =
        dominoI2.map (translateEquiv ((l : ℤ) - 1 - v.1, v.2)).toEmbedding := by
      rw [hPeq]; ext ⟨x, y⟩
      simp only [mem_reflectXRect, Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply,
        dominoI2_def, mem_iOmino, Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      exact ⟨by rintro ⟨a, b, ⟨rfl, hb0, hb2⟩, hx, hy⟩; exact ⟨0, b, ⟨rfl, hb0, hb2⟩,
          by omega, by omega⟩,
        by rintro ⟨a, b, ⟨rfl, hb0, hb2⟩, hx, hy⟩; exact ⟨0, b, ⟨rfl, hb0, hb2⟩,
          by omega, by omega⟩⟩
    have hv0 : ((l : ℤ) - 1 - v.1, v.2) ∈ reflectXRect l (π.part u.1) := by
      rw [hReq]
      exact Finset.mem_map.mpr
        ⟨(0, 0), by simp [dominoI2_def, mem_iOmino], by ext <;> dsimp <;> omega⟩
    have hv1 : ((l : ℤ) - 1 - v.1, v.2 + 1) ∈ reflectXRect l (π.part u.1) := by
      rw [hReq]
      exact Finset.mem_map.mpr
        ⟨(0, 1), by simp [dominoI2_def, mem_iOmino], by ext <;> dsimp <;> omega⟩
    have h2 : tR.1.tile ⟨(rectReflectCell l h u).1, hruMem⟩ =
        if u.1.2 = v.2 then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 1, 0⟩ := by
      rcases i123_classify_part (π.nonempty_of_mem_parts hRefMem) tR htR with
        ⟨_, hR', _⟩ | ⟨v', hR', htile'⟩ | ⟨_, hR', _⟩ | ⟨_, hR', _⟩ | ⟨_, hR', _⟩
      · have hcc := congrArg Finset.card hR'
        simp only [hReq, Finset.card_map, Finset.card_singleton, dominoI2_def, card_iOmino] at hcc
        omega
      · rw [hR'] at hv0 hv1
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply, dominoI2_def,
          mem_iOmino, Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hv0 hv1
        rcases hv0 with ⟨_, b₀, ⟨rfl, hb₀, hb₀'⟩, _, hy₀⟩
        rcases hv1 with ⟨_, b₁, ⟨rfl, hb₁, hb₁'⟩, _, hy₁⟩
        have hvv' : v'.2 = v.2 := by omega
        exact (htile' _).trans (by simp [hvv'])
      · have hcc := congrArg Finset.card hR'
        simp only [hReq, Finset.card_map, dominoI2_def, straightI3_def, card_iOmino] at hcc
        omega
      · rw [hR'] at hv0 hv1
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply, mem_horizDomino,
          Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hv0 hv1
        rcases hv0 with ⟨_, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _, hy₀⟩ <;>
          rcases hv1 with ⟨_, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _, hy₁⟩ <;> omega
      · have hcc := congrArg Finset.card hR'
        simp only [hReq, Finset.card_map, dominoI2_def, card_iOmino, card_horizStraight] at hcc
        omega
    rw [htile _, h2, lrSymPairsFinset_def, List.mem_toFinset]; split_ifs <;> decide
  · have hReq : reflectXRect l (π.part u.1) =
        straightI3.map (translateEquiv ((l : ℤ) - 1 - v.1, v.2)).toEmbedding := by
      rw [hPeq]; ext ⟨x, y⟩
      simp only [mem_reflectXRect, Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply,
        straightI3_def, mem_iOmino, Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      exact ⟨by rintro ⟨a, b, ⟨rfl, hb0, hb3⟩, hx, hy⟩; exact ⟨0, b, ⟨rfl, hb0, hb3⟩,
          by omega, by omega⟩,
        by rintro ⟨a, b, ⟨rfl, hb0, hb3⟩, hx, hy⟩; exact ⟨0, b, ⟨rfl, hb0, hb3⟩,
          by omega, by omega⟩⟩
    have hv0 : ((l : ℤ) - 1 - v.1, v.2) ∈ reflectXRect l (π.part u.1) := by
      rw [hReq]
      exact Finset.mem_map.mpr
        ⟨(0, 0), by simp [straightI3_def, mem_iOmino], by ext <;> dsimp <;> omega⟩
    have hv1 : ((l : ℤ) - 1 - v.1, v.2 + 1) ∈ reflectXRect l (π.part u.1) := by
      rw [hReq]
      exact Finset.mem_map.mpr
        ⟨(0, 1), by simp [straightI3_def, mem_iOmino], by ext <;> dsimp <;> omega⟩
    have hv2 : ((l : ℤ) - 1 - v.1, v.2 + 2) ∈ reflectXRect l (π.part u.1) := by
      rw [hReq]
      exact Finset.mem_map.mpr
        ⟨(0, 2), by simp [straightI3_def, mem_iOmino], by ext <;> dsimp <;> omega⟩
    have h2 : tR.1.tile ⟨(rectReflectCell l h u).1, hruMem⟩ =
        if u.1.2 = v.2 then ⟨0, 1, 0, 0⟩
        else if u.1.2 = v.2 + 1 then ⟨0, 2, 1, 0⟩ else ⟨0, 0, 2, 0⟩ := by
      rcases i123_classify_part (π.nonempty_of_mem_parts hRefMem) tR htR with
        ⟨_, hR', _⟩ | ⟨_, hR', _⟩ | ⟨v', hR', htile'⟩ | ⟨_, hR', _⟩ | ⟨_, hR', _⟩
      · have hcc := congrArg Finset.card hR'
        simp only [hReq, Finset.card_map, Finset.card_singleton, straightI3_def,
          card_iOmino] at hcc
        omega
      · have hcc := congrArg Finset.card hR'
        simp only [hReq, Finset.card_map, straightI3_def, dominoI2_def, card_iOmino] at hcc
        omega
      · rw [hR'] at hv0 hv1 hv2
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply, straightI3_def,
          mem_iOmino, Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hv0 hv1 hv2
        rcases hv0 with ⟨_, b₀, ⟨rfl, hb₀, hb₀'⟩, _, hy₀⟩
        rcases hv1 with ⟨_, b₁, ⟨rfl, hb₁, hb₁'⟩, _, hy₁⟩
        rcases hv2 with ⟨_, b₂, ⟨rfl, hb₂, hb₂'⟩, _, hy₂⟩
        have hvv' : v'.2 = v.2 := by omega
        exact (htile' _).trans (by simp [hvv'])
      · have hcc := congrArg Finset.card hR'
        simp only [hReq, Finset.card_map, straightI3_def, card_iOmino, card_horizDomino] at hcc
        omega
      · rw [hR'] at hv0 hv1
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply, mem_horizStraight,
          Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hv0 hv1
        rcases hv0 with ⟨_, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _, hy₀⟩ <;>
          rcases hv1 with ⟨_, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _, hy₁⟩ <;> omega
    have hu_y : u.1.2 = v.2 ∨ u.1.2 = v.2 + 1 ∨ u.1.2 = v.2 + 2 := by
      have hm := huP; rw [hPeq] at hm
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply, straightI3_def,
        mem_iOmino, Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hm
      omega
    rw [htile _, h2, lrSymPairsFinset_def, List.mem_toFinset]
    rcases hu_y with hy | hy | hy <;> (rw [hy]; split_ifs <;> decide)
  · have hReq : reflectXRect l (π.part u.1) =
        horizDomino.map (translateEquiv ((l : ℤ) - 2 - v.1, v.2)).toEmbedding := by
      rw [hPeq]; ext ⟨x, y⟩
      simp only [mem_reflectXRect, Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply,
        mem_horizDomino, Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      constructor
      · rintro ⟨a, b, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hx, hy⟩
        · exact ⟨1, 0, Or.inr ⟨rfl, rfl⟩, by omega, by omega⟩
        · exact ⟨0, 0, Or.inl ⟨rfl, rfl⟩, by omega, by omega⟩
      · rintro ⟨a, b, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hx, hy⟩
        · exact ⟨1, 0, Or.inr ⟨rfl, rfl⟩, by omega, by omega⟩
        · exact ⟨0, 0, Or.inl ⟨rfl, rfl⟩, by omega, by omega⟩
    have hv0 : ((l : ℤ) - 2 - v.1, v.2) ∈ reflectXRect l (π.part u.1) := by
      rw [hReq]; exact Finset.mem_map.mpr ⟨(0, 0), by simp, by ext <;> dsimp <;> omega⟩
    have hv1 : ((l : ℤ) - 1 - v.1, v.2) ∈ reflectXRect l (π.part u.1) := by
      rw [hReq]; exact Finset.mem_map.mpr ⟨(1, 0), by simp, by ext <;> dsimp <;> omega⟩
    have h2 : tR.1.tile ⟨(rectReflectCell l h u).1, hruMem⟩ =
        if u.1.1 = v.1 then ⟨1, 0, 0, 0⟩ else ⟨0, 0, 0, 1⟩ := by
      rcases i123_classify_part (π.nonempty_of_mem_parts hRefMem) tR htR with
        ⟨_, hR', _⟩ | ⟨_, hR', _⟩ | ⟨_, hR', _⟩ | ⟨v', hR', htile'⟩ | ⟨_, hR', _⟩
      · have hcc := congrArg Finset.card hR'
        simp only [hReq, Finset.card_map, Finset.card_singleton, card_horizDomino] at hcc
        omega
      · rw [hR'] at hv0 hv1
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply, dominoI2_def,
          mem_iOmino, Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hv0 hv1
        rcases hv0 with ⟨_, _, ⟨rfl, _, _⟩, hx₀, _⟩
        rcases hv1 with ⟨_, _, ⟨rfl, _, _⟩, hx₁, _⟩
        omega
      · have hcc := congrArg Finset.card hR'
        simp only [hReq, Finset.card_map, straightI3_def, card_iOmino, card_horizDomino] at hcc
        omega
      · rw [hR'] at hv0 hv1
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply, mem_horizDomino,
          Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hv0 hv1
        have hvv' : v'.1 = (l : ℤ) - 2 - v.1 := by
          rcases hv0 with ⟨_, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hx₀, _⟩ <;>
            rcases hv1 with ⟨_, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hx₁, _⟩ <;> omega
        refine (htile' _).trans ?_
        change (if (l : ℤ) - 1 - u.1.1 = v'.1 then (⟨0, 0, 0, 1⟩ : WangTile (Fin 3) (Fin 3))
          else ⟨1, 0, 0, 0⟩) = if u.1.1 = v.1 then ⟨1, 0, 0, 0⟩ else ⟨0, 0, 0, 1⟩
        have hu_x : u.1.1 = v.1 ∨ u.1.1 = v.1 + 1 := by
          have hm := huP; rw [hPeq] at hm
          simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply, mem_horizDomino,
            Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hm
          omega
        rcases hu_x with hx | hx <;> simp only [hvv', hx] <;> split_ifs <;> first | rfl | omega
      · have hcc := congrArg Finset.card hR'
        simp only [hReq, Finset.card_map, card_horizDomino, card_horizStraight] at hcc
        omega
    have hu_x : u.1.1 = v.1 ∨ u.1.1 = v.1 + 1 := by
      have hm := huP; rw [hPeq] at hm
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply, mem_horizDomino,
        Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hm
      omega
    rw [htile _, h2, lrSymPairsFinset_def, List.mem_toFinset]
    rcases hu_x with hx | hx <;> (rw [hx]; split_ifs <;> decide)
  · have hReq : reflectXRect l (π.part u.1) =
        horizStraight.map (translateEquiv ((l : ℤ) - 3 - v.1, v.2)).toEmbedding := by
      rw [hPeq]; ext ⟨x, y⟩
      simp only [mem_reflectXRect, Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply,
        mem_horizStraight, Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      constructor
      · rintro ⟨a, b, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hx, hy⟩
        · exact ⟨2, 0, Or.inr (Or.inr ⟨rfl, rfl⟩), by omega, by omega⟩
        · exact ⟨1, 0, Or.inr (Or.inl ⟨rfl, rfl⟩), by omega, by omega⟩
        · exact ⟨0, 0, Or.inl ⟨rfl, rfl⟩, by omega, by omega⟩
      · rintro ⟨a, b, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hx, hy⟩
        · exact ⟨2, 0, Or.inr (Or.inr ⟨rfl, rfl⟩), by omega, by omega⟩
        · exact ⟨1, 0, Or.inr (Or.inl ⟨rfl, rfl⟩), by omega, by omega⟩
        · exact ⟨0, 0, Or.inl ⟨rfl, rfl⟩, by omega, by omega⟩
    have hv0 : ((l : ℤ) - 3 - v.1, v.2) ∈ reflectXRect l (π.part u.1) := by
      rw [hReq]; exact Finset.mem_map.mpr ⟨(0, 0), by simp, by ext <;> dsimp <;> omega⟩
    have hv1 : ((l : ℤ) - 2 - v.1, v.2) ∈ reflectXRect l (π.part u.1) := by
      rw [hReq]; exact Finset.mem_map.mpr ⟨(1, 0), by simp, by ext <;> dsimp <;> omega⟩
    have hv2 : ((l : ℤ) - 1 - v.1, v.2) ∈ reflectXRect l (π.part u.1) := by
      rw [hReq]; exact Finset.mem_map.mpr ⟨(2, 0), by simp, by ext <;> dsimp <;> omega⟩
    have h2 : tR.1.tile ⟨(rectReflectCell l h u).1, hruMem⟩ =
        if u.1.1 = v.1 then ⟨1, 0, 0, 0⟩
        else if u.1.1 = v.1 + 1 then ⟨2, 0, 0, 1⟩ else ⟨0, 0, 0, 2⟩ := by
      rcases i123_classify_part (π.nonempty_of_mem_parts hRefMem) tR htR with
        ⟨_, hR', _⟩ | ⟨_, hR', _⟩ | ⟨_, hR', _⟩ | ⟨_, hR', _⟩ | ⟨v', hR', htile'⟩
      · have hcc := congrArg Finset.card hR'
        simp only [hReq, Finset.card_map, Finset.card_singleton, card_horizStraight] at hcc
        omega
      · have hcc := congrArg Finset.card hR'
        simp only [hReq, Finset.card_map, dominoI2_def, card_iOmino, card_horizStraight] at hcc
        omega
      · rw [hR'] at hv0 hv1
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply, straightI3_def,
          mem_iOmino, Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hv0 hv1
        rcases hv0 with ⟨_, _, ⟨rfl, _, _⟩, hx₀, _⟩
        rcases hv1 with ⟨_, _, ⟨rfl, _, _⟩, hx₁, _⟩
        omega
      · have hcc := congrArg Finset.card hR'
        simp only [hReq, Finset.card_map, card_horizDomino, card_horizStraight] at hcc
        omega
      · rw [hR'] at hv0 hv1 hv2
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply, mem_horizStraight,
          Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hv0 hv1 hv2
        have hvv' : v'.1 = (l : ℤ) - 3 - v.1 := by
          rcases hv0 with ⟨_, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hx₀, _⟩ <;>
            rcases hv1 with ⟨_, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hx₁, _⟩ <;>
            rcases hv2 with ⟨_, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hx₂, _⟩ <;> omega
        refine (htile' _).trans ?_
        change (if (l : ℤ) - 1 - u.1.1 = v'.1 then (⟨0, 0, 0, 2⟩ : WangTile (Fin 3) (Fin 3))
          else if (l : ℤ) - 1 - u.1.1 = v'.1 + 1 then ⟨2, 0, 0, 1⟩ else ⟨1, 0, 0, 0⟩) =
          if u.1.1 = v.1 then ⟨1, 0, 0, 0⟩
          else if u.1.1 = v.1 + 1 then ⟨2, 0, 0, 1⟩ else ⟨0, 0, 0, 2⟩
        have hu_x : u.1.1 = v.1 ∨ u.1.1 = v.1 + 1 ∨ u.1.1 = v.1 + 2 := by
          have hm := huP; rw [hPeq] at hm
          simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply,
            mem_horizStraight, Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hm
          omega
        rcases hu_x with hx | hx | hx <;> simp only [hvv', hx] <;> split_ifs <;> first | rfl | omega
    have hu_x : u.1.1 = v.1 ∨ u.1.1 = v.1 + 1 ∨ u.1.1 = v.1 + 2 := by
      have hm := huP; rw [hPeq] at hm
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply, mem_horizStraight,
        Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hm
      omega
    rw [htile _, h2, lrSymPairsFinset_def, List.mem_toFinset]
    rcases hu_x with hx | hx | hx <;> (rw [hx]; split_ifs <;> decide)

private lemma lrSymPairs_bond_symm
    {p : WangTile (Fin 3) (Fin 3) × WangTile (Fin 3) (Fin 3)} (hp : p ∈ lrSymPairsFinset) :
    (p.1.left = 0 ↔ p.2.right = 0) ∧ (p.1.right = 0 ↔ p.2.left = 0) ∧
      (p.1.top = 0 ↔ p.2.top = 0) ∧ (p.1.bottom = 0 ↔ p.2.bottom = 0) := by
  rw [lrSymPairsFinset_def, List.mem_toFinset] at hp
  have hall : lrSymPairsList.all (fun q ↦
      decide ((q.1.left = 0 ↔ q.2.right = 0) ∧ (q.1.right = 0 ↔ q.2.left = 0) ∧
        (q.1.top = 0 ↔ q.2.top = 0) ∧ (q.1.bottom = 0 ↔ q.2.bottom = 0))) = true := by decide
  simpa using List.all_eq_true.mp hall p hp

private def glueGraphReflectIso {l h : ℕ}
    (t : RegionWangTiling (Fin 3) (Fin 3) (rectRegion l h) 0 0)
    (hp : ∀ u : rectRegion l h,
      (t.tile u, t.tile (rectReflectCell l h u)) ∈ lrSymPairsFinset) :
    glueGraph t ≃g glueGraph t where
  toEquiv := rectReflectCell l h
  map_rel_iff' {a b} := by
    have ha := lrSymPairs_bond_symm (hp a)
    dsimp only at ha
    change (glueGraph t).Adj (rectReflectCell l h a) (rectReflectCell l h b) ↔
      (glueGraph t).Adj a b
    rw [glueGraph_adj_iff_tile, glueGraph_adj_iff_tile]
    simp only [rectReflectCell_apply, Prod.ext_iff]
    have hR : ((l : ℤ) - 1 - b.1.1 = (l : ℤ) - 1 - a.1.1 + 1 ∧ b.1.2 = a.1.2) ↔
        (b.1.1 = a.1.1 - 1 ∧ b.1.2 = a.1.2) := by omega
    have hL : ((l : ℤ) - 1 - b.1.1 = (l : ℤ) - 1 - a.1.1 - 1 ∧ b.1.2 = a.1.2) ↔
        (b.1.1 = a.1.1 + 1 ∧ b.1.2 = a.1.2) := by omega
    have hT : ((l : ℤ) - 1 - b.1.1 = (l : ℤ) - 1 - a.1.1 ∧ b.1.2 = a.1.2 + 1) ↔
        (b.1.1 = a.1.1 ∧ b.1.2 = a.1.2 + 1) := by omega
    have hB : ((l : ℤ) - 1 - b.1.1 = (l : ℤ) - 1 - a.1.1 ∧ b.1.2 = a.1.2 - 1) ↔
        (b.1.1 = a.1.1 ∧ b.1.2 = a.1.2 - 1) := by omega
    rw [hR, hL, hT, hB]
    simp only [ne_eq, ha.1.symm, ha.2.1.symm, ha.2.2.1.symm, ha.2.2.2.symm]
    exact or_left_comm

/-- **Left-right symmetric Wang tiling characterization**: for any valid `i123Tiles`-tiling `t` on
`rectRegion l h`, its connected-component partition is left-right symmetric if and only if every
mirror-reflected cell pair `(t.tile u, t.tile (rectReflectCell l h u))` belongs to
`lrSymPairsFinset`. -/
theorem isLRSymmetricPartition_wangI123_iff {l h : ℕ}
    (t : RegionWangTiling (Fin 3) (Fin 3) (rectRegion l h) 0 0)
    (ht : ∀ u : rectRegion l h, t.tile u ∈ i123Tiles) :
    IsLRSymmetricPartition l h (wangTilingFinpartition t) ↔
      ∀ u : rectRegion l h, (t.tile u, t.tile (rectReflectCell l h u)) ∈ lrSymPairsFinset := by
  refine ⟨i123_part_tile_determines_reflect t ht, fun hp ↦ ?_⟩
  rw [isLRSymmetricPartition_iff]; intro P hP
  obtain ⟨C, hC⟩ := mem_parts_wangTilingFinpartition.mp hP
  obtain ⟨u₀, rfl⟩ := C.exists_rep
  let iso := glueGraphReflectIso t hp
  have hiso : ∀ x, iso x = rectReflectCell l h x := fun _ ↦ rfl
  refine mem_parts_wangTilingFinpartition.mpr
    ⟨(glueGraph t).connectedComponentMk (rectReflectCell l h u₀), fun x ↦ ?_⟩
  rw [mem_reflectXRect, hC ((l : ℤ) - 1 - x.1, x.2)]
  constructor
  · rintro ⟨hx, hmk⟩
    have hreach : (glueGraph t).Reachable ⟨_, hx⟩ u₀ := SimpleGraph.ConnectedComponent.eq.mp hmk
    have hreach' := iso.reachable_iff.mpr hreach
    have hxR : x ∈ rectRegion l h := by
      have hx' := mem_rectRegion.mp hx; exact mem_rectRegion.mpr (by omega)
    refine ⟨hxR, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
    convert hreach' using 1
    · exact Subtype.ext (Prod.ext (by rw [hiso, rectReflectCell_apply]; dsimp; omega) rfl)
    · exact (hiso u₀).symm
  · rintro ⟨hx, hmk⟩
    have hreach : (glueGraph t).Reachable ⟨x, hx⟩ (rectReflectCell l h u₀) :=
      SimpleGraph.ConnectedComponent.eq.mp hmk
    have hreach' : (glueGraph t).Reachable (iso (rectReflectCell l h ⟨x, hx⟩)) (iso u₀) := by
      convert hreach using 1
      · rw [hiso, rectReflectCell_involutive]
      · exact hiso u₀
    exact ⟨(rectReflectCell l h ⟨x, hx⟩).2,
      SimpleGraph.ConnectedComponent.eq.mpr (iso.reachable_iff.mp hreach')⟩

end FoldedAlphabets

end Papers.arxiv_2503_17698
