module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, Cristhian Garay López,
   "Minimal solutions of tropical linear differential systems", arXiv:2503.23703v1,
   https://arxiv.org/abs/2503.23703. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Mahonian.Basic

/-!
# Inversions of Families of Permutations: Definitions, Symmetries, and Pairs

This module formalizes the foundational combinatorics of inversions of finite families of
permutations from Section 6 of Grigoriev and Garay López (`arXiv:2503.23703v1`):

- The minimum-value preimage $m_w(S) = w^{-1}(\min_{x \in S} w(x))$ (`minPreimage`) and the
  definition of an inversion of a finite family of permutations (`IsFamilyInversion`,
  Definition 6.1), together with equivalences to injectivity/surjectivity of
  $k \mapsto m_{w_k}(S)$ and pointwise minimization on $S$.
- Rank permutations (`rankPerm`) converting injective value maps into permutations while
  preserving relative order, symmetry invariances (index reindexing, order-isomorphism conjugation,
  and right-multiplication), and standardized relative-order restrictions (`restrictPerm`,
  corresponding to $\overline{w} = R^{-1} \circ w \circ R$ in the proof of Theorem 6.2).
- The finite inversion set `familyInvFinset`, inversion count `familyInvCount`, extremal count
  `maxFamilyInvCount` ($I(r)$), the trivial binomial bound `familyInvCount_le_choose`
  (Remark 6.3 (ii)), and the exact bridge for pairs ($n = 2$) to `Equiv.Perm.invCount` with sharp
  maximum `maxFamilyInvCount 2 r = r * (r - 1) / 2` (Remark 6.3 (i)).

## Main declarations

* `minPreimage`, `minPreimage_def`, `apply_minPreimage`, `minPreimage_mem`,
  `apply_minPreimage_le`, `minPreimage_eq_iff`, `minPreimage_one`, `minPreimage_singleton`,
  `minPreimage_subset_of_mem`: minimum-value preimage $m_w(S) = w^{-1}(\min_{x \in S} w(x))$,
  minimality characterization, and subset stability.
* `IsFamilyInversion`, `isFamilyInversion_def`, `IsFamilyInversion.card_eq`,
  `IsFamilyInversion.nonempty`, `IsFamilyInversion.injective_minPreimage`,
  `isFamilyInversion_iff_injective_of_nonempty`, `isFamilyInversion_iff_injective`,
  `IsFamilyInversion.image_minPreimage_eq`, `isFamilyInversion_iff_forall_mem_exists_le`:
  inversions of a finite family of permutations (Definition 6.1).
* `rankPerm`, `rankPerm_def`, `rankPerm_le_iff`, `rankPerm_lt_iff`,
  `minPreimage_rankPerm_eq_iff`, `isFamilyInversion_rankPerm_iff`,
  `isFamilyInversion_comp_equiv_iff`, `minPreimage_permCongr_orderIso`,
  `isFamilyInversion_permCongr_orderIso_iff`, `minPreimage_mul_inv`,
  `isFamilyInversion_mul_inv_iff`, `restrictPerm`, `restrictPerm_def`, `restrictPerm_le_iff`,
  `restrictPerm_lt_iff`, `orderEmbOfFin_minPreimage_restrictPerm`,
  `isFamilyInversion_restrictPerm_iff`: rank permutations, symmetries, and relative-order
  restrictions.
* `familyInvFinset`, `familyInvFinset_def`, `mem_familyInvFinset`, `familyInvCount`,
  `familyInvCount_def`, `familyInvFinset_comp_equiv`, `familyInvCount_comp_equiv`,
  `familyInvCount_permCongr_orderIso`, `familyInvCount_mul_right`,
  `familyInvCount_restrictPerm_eq`, `familyInvCount_le_choose`, `familyInvCount_eq_zero_of_lt`:
  finite inversion set, inversion count, invariance properties, and binomial upper bound.
* `isFamilyInversion_pair_one_iff`, `familyInvCount_pair_one`, `familyInvCount_fin_two`,
  `familyInvCount_fin_two_le`, `familyInvCount_pair_one_revPerm`, `maxFamilyInvCount`,
  `maxFamilyInvCount_def`, `familyInvCount_le_maxFamilyInvCount`, `exists_eq_maxFamilyInvCount`,
  `maxFamilyInvCount_le_iff`, `maxFamilyInvCount_two`: classical $n = 2$ bridge to
  `Equiv.Perm.invCount` and extremal inversion counts.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.23703v1`), Section 6
(Definition 6.1, Remark 6.3 (i)–(ii), and the relative-order restriction setup in the proof of
Theorem 6.2).

## Formalization Notes

None.
-/

public section

namespace Equiv.Perm
export PaperLib.Equiv.Perm (invCount)
end Equiv.Perm

namespace Papers.arxiv_2503_23703

open Equiv

/-! ### Minimum-value preimages on nonempty finite subsets -/

section MinPreimage

variable {α : Type*} [LinearOrder α]

/-- The minimum-value preimage $m_w(s) = w^{-1}(\min_{x \in s} w(x))$ of a permutation
`w : Equiv.Perm α` on a nonempty finite subset `s : Finset α`, i.e. the unique element of `s` at
which `w` attains its least value on `s`. -/
@[expose]
def minPreimage (w : Perm α) (s : Finset α) (hs : s.Nonempty) : α :=
  w.symm ((s.image w).min' (hs.image w))

/-- Definitional expansion of `minPreimage`. -/
theorem minPreimage_def (w : Perm α) (s : Finset α) (hs : s.Nonempty) :
    minPreimage w s hs = w.symm ((s.image w).min' (hs.image w)) := rfl

/-- Applying `w` to `minPreimage w s hs` recovers the minimum element of `s.image w`. -/
@[simp, grind =]
theorem apply_minPreimage (w : Perm α) (s : Finset α) (hs : s.Nonempty) :
    w (minPreimage w s hs) = (s.image w).min' (hs.image w) := by
  simp [minPreimage_def]

/-- The minimum-value preimage `minPreimage w s hs` belongs to `s`. -/
@[simp]
theorem minPreimage_mem (w : Perm α) (s : Finset α) (hs : s.Nonempty) :
    minPreimage w s hs ∈ s := by
  obtain ⟨x, hx, hwx⟩ := Finset.mem_image.mp (Finset.min'_mem (s.image w) (hs.image w))
  rw [minPreimage_def, ← hwx, w.symm_apply_apply]
  exact hx

/-- Minimality of `w (minPreimage w s hs)` among values of `w` on `s`. -/
theorem apply_minPreimage_le (w : Perm α) {s : Finset α} (hs : s.Nonempty) {y : α} (hy : y ∈ s) :
    w (minPreimage w s hs) ≤ w y := by
  rw [apply_minPreimage]
  exact Finset.min'_le (s.image w) (w y) (Finset.mem_image_of_mem w hy)

/-- Characterization of the minimum-value preimage: `minPreimage w s hs = x` if and only if
`x ∈ s` and `w x ≤ w y` for all `y ∈ s`. -/
theorem minPreimage_eq_iff {w : Perm α} {s : Finset α} {hs : s.Nonempty} {x : α} :
    minPreimage w s hs = x ↔ x ∈ s ∧ ∀ y ∈ s, w x ≤ w y := by
  refine ⟨?_, fun ⟨hx, hle⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨minPreimage_mem w s hs, fun y hy ↦ apply_minPreimage_le w hs hy⟩
  · exact w.injective (le_antisymm (apply_minPreimage_le w hs hx) (hle _ (minPreimage_mem w s hs)))

/-- The minimum-value preimage of the identity permutation `1` on `s` is `s.min' hs`. -/
@[simp, grind =]
theorem minPreimage_one (s : Finset α) (hs : s.Nonempty) :
    minPreimage (1 : Perm α) s hs = s.min' hs := by
  rw [minPreimage_eq_iff]
  exact ⟨Finset.min'_mem s hs, fun y hy ↦ Finset.min'_le s y hy⟩

/-- On a singleton `{x}`, every permutation has minimum-value preimage `x`. -/
@[simp, grind =]
theorem minPreimage_singleton (w : Perm α) (x : α) (hs : ({x} : Finset α).Nonempty) :
    minPreimage w {x} hs = x := by
  rw [minPreimage_eq_iff]
  simp

/-- Subset stability of minimum-value preimages: if `t ⊆ s` is nonempty and contains
`minPreimage w s hs`, then `minPreimage w t ht = minPreimage w s hs`. -/
theorem minPreimage_subset_of_mem (w : Perm α) {t s : Finset α} (ht : t.Nonempty)
    (hs : s.Nonempty) (hts : t ⊆ s) (hmem : minPreimage w s hs ∈ t) :
    minPreimage w t ht = minPreimage w s hs := by
  rw [minPreimage_eq_iff]
  exact ⟨hmem, fun y hy ↦ apply_minPreimage_le w hs (hts hy)⟩

end MinPreimage

/-! ### Family inversions, rank permutations, symmetries, and relative-order restrictions -/

section IsFamilyInversion

variable {ι α : Type*} [Fintype ι] [LinearOrder α]

/-- A finite subset `s : Finset α` is an inversion of a finite family of permutations
`w : ι → Equiv.Perm α` if `s.card = Fintype.card ι` and the map `k ↦ minPreimage (w k) s hs` is
injective whenever `s` is nonempty. -/
@[expose]
def IsFamilyInversion (w : ι → Perm α) (s : Finset α) : Prop :=
  s.card = Fintype.card ι ∧
    ∀ ⦃j k : ι⦄ (hs : s.Nonempty), minPreimage (w j) s hs = minPreimage (w k) s hs → j = k

/-- Definitional expansion of `IsFamilyInversion`. -/
theorem isFamilyInversion_def (w : ι → Perm α) (s : Finset α) :
    IsFamilyInversion w s ↔
      s.card = Fintype.card ι ∧
        ∀ ⦃j k : ι⦄ (hs : s.Nonempty),
          minPreimage (w j) s hs = minPreimage (w k) s hs → j = k :=
  Iff.rfl

/-- Every inversion `s` of an `ι`-indexed family `w` has cardinality `Fintype.card ι`. -/
theorem IsFamilyInversion.card_eq {w : ι → Perm α} {s : Finset α} (h : IsFamilyInversion w s) :
    s.card = Fintype.card ι :=
  h.1

/-- For a nonempty index type `ι`, every family inversion `s` is nonempty. -/
theorem IsFamilyInversion.nonempty [Nonempty ι] {w : ι → Perm α} {s : Finset α}
    (h : IsFamilyInversion w s) : s.Nonempty :=
  Finset.card_pos.mp (h.card_eq.symm ▸ Fintype.card_pos)

/-- Injectivity of `k ↦ minPreimage (w k) s hs` for a family inversion `s`. -/
theorem IsFamilyInversion.injective_minPreimage {w : ι → Perm α} {s : Finset α}
    (h : IsFamilyInversion w s) (hs : s.Nonempty) :
    Function.Injective (fun k ↦ minPreimage (w k) s hs) :=
  fun _ _ hjk ↦ h.2 hs hjk

/-- Characterization of `IsFamilyInversion` on a nonempty subset `s` via injectivity of
`k ↦ minPreimage (w k) s hs`. -/
theorem isFamilyInversion_iff_injective_of_nonempty {w : ι → Perm α} {s : Finset α}
    (hs : s.Nonempty) :
    IsFamilyInversion w s ↔
      s.card = Fintype.card ι ∧ Function.Injective (fun k ↦ minPreimage (w k) s hs) :=
  ⟨fun h ↦ ⟨h.1, h.injective_minPreimage hs⟩, fun ⟨hc, hinj⟩ ↦ ⟨hc, fun _ _ _ hjk ↦ hinj hjk⟩⟩

/-- For a nonempty index type `ι`, `s` is an inversion of `w` if and only if `s` is nonempty,
`s.card = Fintype.card ι`, and `k ↦ minPreimage (w k) s hs` is injective. -/
theorem isFamilyInversion_iff_injective [Nonempty ι] {w : ι → Perm α} {s : Finset α} :
    IsFamilyInversion w s ↔
      ∃ hs : s.Nonempty,
        s.card = Fintype.card ι ∧ Function.Injective (fun k ↦ minPreimage (w k) s hs) :=
  ⟨fun h ↦ ⟨h.nonempty, h.card_eq, h.injective_minPreimage h.nonempty⟩,
    fun ⟨hs, h⟩ ↦ (isFamilyInversion_iff_injective_of_nonempty hs).mpr h⟩

/-- When `s` is a nonempty inversion of `w`, the minimum-value preimages `minPreimage (w k) s hs`
exhaust `s`. -/
theorem IsFamilyInversion.image_minPreimage_eq {w : ι → Perm α} {s : Finset α}
    (h : IsFamilyInversion w s) (hs : s.Nonempty) :
    Finset.univ.image (fun k ↦ minPreimage (w k) s hs) = s := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    exact minPreimage_mem (w k) s hs
  · rw [Finset.card_image_of_injective _ (h.injective_minPreimage hs), Finset.card_univ, h.card_eq]

/-- Pointwise minimization characterization of `IsFamilyInversion`: a finite subset `s` is an
inversion of `w` if and only if `s.card = Fintype.card ι` and every `x ∈ s` minimizes `w k` on `s`
for some index `k : ι`. -/
theorem isFamilyInversion_iff_forall_mem_exists_le {w : ι → Perm α} {s : Finset α} :
    IsFamilyInversion w s ↔
      s.card = Fintype.card ι ∧ ∀ x ∈ s, ∃ k : ι, ∀ y ∈ s, w k x ≤ w k y := by
  refine ⟨fun h ↦ ⟨h.card_eq, fun x hx ↦ ?_⟩, fun ⟨hcard, hmin⟩ ↦ ⟨hcard, fun j k hs hjk ↦ ?_⟩⟩
  · have hs : s.Nonempty := ⟨x, hx⟩
    have hx' : x ∈ Finset.univ.image (fun k ↦ minPreimage (w k) s hs) := by
      rwa [h.image_minPreimage_eq hs]
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx'
    exact ⟨k, fun y hy ↦ apply_minPreimage_le (w k) hs hy⟩
  · let f : ι → α := fun m ↦ minPreimage (w m) s hs
    have himg : Finset.univ.image f = s := by
      apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hx
        exact minPreimage_mem (w m) s hs
      · intro x hx
        obtain ⟨m, hm⟩ := hmin x hx
        have hfm : f m = x := minPreimage_eq_iff.mpr ⟨hx, hm⟩
        exact hfm ▸ Finset.mem_image_of_mem f (Finset.mem_univ m)
    have hcard_img : (Finset.univ.image f).card = (Finset.univ : Finset ι).card := by
      rw [himg, hcard, Finset.card_univ]
    exact Finset.injOn_of_card_image_eq hcard_img (Finset.mem_univ j) (Finset.mem_univ k) hjk

end IsFamilyInversion

section RankAndSymmetries

/-- The rank permutation of an injective map `f : α → β` from a finite linearly ordered type `α`
into a linearly ordered type `β`, sending each `x : α` to the element of `α` whose rank in `α`
matches the rank of `f x` in `Finset.univ.image f`. -/
@[expose]
noncomputable def rankPerm {α β : Type*} [Fintype α] [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : Function.Injective f) : Perm α :=
  let eα := (Finset.univ : Finset α).orderIsoOfFin rfl
  let eβ := (Finset.univ.image f).orderIsoOfFin (by simp [Finset.card_image_of_injective _ hf])
  let ef : α ≃ ↥(Finset.univ.image f) :=
    Equiv.ofBijective (fun x ↦ ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩)
      ⟨fun x y h ↦ hf (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨x, rfl⟩⟩
  let eu : ↥(Finset.univ : Finset α) ≃ α :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  ef.trans (eβ.symm.toEquiv.trans (eα.toEquiv.trans eu))

/-- Evaluation formula for `rankPerm` via `Finset.orderIsoOfFin`. -/
theorem rankPerm_def {α β : Type*} [Fintype α] [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : Function.Injective f) (x : α) :
    rankPerm f hf x =
      ((Finset.univ : Finset α).orderIsoOfFin rfl
        (((Finset.univ.image f).orderIsoOfFin
          (by simp [Finset.card_image_of_injective _ hf])).symm
          ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩)).1 := rfl

/-- `rankPerm f hf` preserves and reflects non-strict order comparisons of `f`. -/
@[simp, grind =]
theorem rankPerm_le_iff {α β : Type*} [Fintype α] [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Function.Injective f) {x y : α} :
    rankPerm f hf x ≤ rankPerm f hf y ↔ f x ≤ f y := by
  rw [rankPerm_def, rankPerm_def, Subtype.coe_le_coe, OrderIso.le_iff_le, OrderIso.le_iff_le,
    Subtype.mk_le_mk]

/-- `rankPerm f hf` preserves and reflects strict order comparisons of `f`. -/
@[simp, grind =]
theorem rankPerm_lt_iff {α β : Type*} [Fintype α] [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Function.Injective f) {x y : α} :
    rankPerm f hf x < rankPerm f hf y ↔ f x < f y :=
  lt_iff_lt_of_le_iff_le (rankPerm_le_iff hf)

/-- Minimum-value preimage characterization for `rankPerm f hf`. -/
theorem minPreimage_rankPerm_eq_iff {α β : Type*} [Fintype α] [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Function.Injective f) {s : Finset α} {hs : s.Nonempty} {x : α} :
    minPreimage (rankPerm f hf) s hs = x ↔ x ∈ s ∧ ∀ y ∈ s, f x ≤ f y := by
  simp [minPreimage_eq_iff]

/-- Characterization of family inversions of rank permutations `(fun k ↦ rankPerm (f k) (hf k))`
directly in terms of the injective maps `f k`. -/
theorem isFamilyInversion_rankPerm_iff {ι α β : Type*} [Fintype ι] [Fintype α] [LinearOrder α]
    [LinearOrder β] {f : ι → α → β} (hf : ∀ k, Function.Injective (f k)) {s : Finset α} :
    IsFamilyInversion (fun k ↦ rankPerm (f k) (hf k)) s ↔
      s.card = Fintype.card ι ∧ ∀ x ∈ s, ∃ k : ι, ∀ y ∈ s, f k x ≤ f k y := by
  simp [isFamilyInversion_iff_forall_mem_exists_le]

/-- Reindexing a permutation family along an equivalence `e : ι' ≃ ι` preserves
`IsFamilyInversion`. -/
@[simp, grind =]
theorem isFamilyInversion_comp_equiv_iff {ι ι' α : Type*} [Fintype ι] [Fintype ι'] [LinearOrder α]
    (e : ι' ≃ ι) (w : ι → Perm α) (s : Finset α) :
    IsFamilyInversion (w ∘ e) s ↔ IsFamilyInversion w s := by
  rw [isFamilyInversion_iff_forall_mem_exists_le, isFamilyInversion_iff_forall_mem_exists_le,
    Fintype.card_congr e]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  exact ⟨fun ⟨k', hk'⟩ ↦ ⟨e k', hk'⟩, fun ⟨k, hk⟩ ↦ ⟨e.symm k, by simpa using hk⟩⟩

/-- Conjugating a permutation by an order isomorphism `φ : α ≃o β` commutes with `minPreimage`. -/
theorem minPreimage_permCongr_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    (φ : α ≃o β) (w : Perm α) (s : Finset α) (hs : s.Nonempty) :
    minPreimage (φ.toEquiv.permCongr w) (s.image φ) (hs.image φ) = φ (minPreimage w s hs) := by
  rw [minPreimage_eq_iff]
  refine ⟨Finset.mem_image_of_mem φ (minPreimage_mem w s hs), fun z hz ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  simpa [Equiv.permCongr_apply] using apply_minPreimage_le w hs hy

/-- Conjugating a permutation family by an order isomorphism `φ : α ≃o β` preserves and reflects
`IsFamilyInversion`. -/
theorem isFamilyInversion_permCongr_orderIso_iff {ι α β : Type*} [Fintype ι] [LinearOrder α]
    [LinearOrder β] (φ : α ≃o β) (w : ι → Perm α) (s : Finset α) :
    IsFamilyInversion (fun k ↦ φ.toEquiv.permCongr (w k)) (s.image φ) ↔ IsFamilyInversion w s := by
  rw [isFamilyInversion_iff_forall_mem_exists_le, isFamilyInversion_iff_forall_mem_exists_le,
    Finset.card_image_of_injective s φ.injective]
  refine and_congr_right fun _ ↦ ?_
  simp [Finset.mem_image, Equiv.permCongr_apply]

/-- Right-multiplying `w` by `τ⁻¹` transports `minPreimage` along `τ`. -/
theorem minPreimage_mul_inv {α : Type*} [LinearOrder α] (w τ : Perm α) (s : Finset α)
    (hs : s.Nonempty) :
    minPreimage (w * τ⁻¹) (s.map τ.toEmbedding) hs.map = τ (minPreimage w s hs) := by
  rw [minPreimage_eq_iff]
  refine ⟨Finset.mem_map_of_mem _ (minPreimage_mem w s hs), fun z hz ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
  simpa [Perm.mul_apply] using apply_minPreimage_le w hs hy

/-- Right-multiplying a permutation family by `τ⁻¹` transports `IsFamilyInversion` along `τ`. -/
theorem isFamilyInversion_mul_inv_iff {ι α : Type*} [Fintype ι] [LinearOrder α]
    (w : ι → Perm α) (τ : Perm α) (s : Finset α) :
    IsFamilyInversion (fun k ↦ w k * τ⁻¹) (s.map τ.toEmbedding) ↔ IsFamilyInversion w s := by
  rw [isFamilyInversion_iff_forall_mem_exists_le, isFamilyInversion_iff_forall_mem_exists_le,
    Finset.card_map]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h (τ x) (Finset.mem_map_of_mem _ hx)
    exact ⟨k, fun y hy ↦ by simpa [Perm.mul_apply] using hk (τ y) (Finset.mem_map_of_mem _ hy)⟩
  · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨k, hk⟩ := h x₀ hx₀
    refine ⟨k, fun z hz ↦ ?_⟩
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hz
    simpa [Perm.mul_apply] using hk y₀ hy₀

/-- The standardized relative-order restriction $\overline{w}_A \in \mathrm{Sym}(\mathrm{Fin}\ |A|)$
of a permutation `w : Equiv.Perm α` to a finite subset `A : Finset α`, induced via the canonical
increasing order isomorphisms `A.orderIsoOfFin rfl` and `(A.image w).orderIsoOfFin _`. -/
@[expose]
noncomputable def restrictPerm {α : Type*} [LinearOrder α] (w : Perm α) (A : Finset α) :
    Perm (Fin A.card) :=
  let eA := A.orderIsoOfFin rfl
  let eB := (A.image w).orderIsoOfFin (Finset.card_image_of_injective A w.injective)
  let ew : ↥A ≃ ↥(A.image w) :=
    Equiv.ofBijective (fun x ↦ ⟨w x.1, Finset.mem_image_of_mem w x.2⟩)
      ⟨fun x y h ↦ Subtype.ext (w.injective (Subtype.ext_iff.mp h)), fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨⟨x, hx⟩, rfl⟩⟩
  eA.toEquiv.trans (ew.trans eB.symm.toEquiv)

/-- Evaluation formula for `restrictPerm` via `Finset.orderIsoOfFin`. -/
theorem restrictPerm_def {α : Type*} [LinearOrder α] (w : Perm α) (A : Finset α)
    (u : Fin A.card) :
    restrictPerm w A u =
      ((A.image w).orderIsoOfFin (Finset.card_image_of_injective A w.injective)).symm
        ⟨w (A.orderIsoOfFin rfl u).1, Finset.mem_image_of_mem w (A.orderIsoOfFin rfl u).2⟩ := rfl

/-- `restrictPerm w A` preserves and reflects the relative order of `w` on `A`. -/
@[simp, grind =]
theorem restrictPerm_le_iff {α : Type*} [LinearOrder α] (w : Perm α) (A : Finset α)
    (u v : Fin A.card) :
    restrictPerm w A u ≤ restrictPerm w A v ↔
      w (A.orderIsoOfFin rfl u) ≤ w (A.orderIsoOfFin rfl v) := by
  simp only [restrictPerm_def, OrderIso.le_iff_le, Subtype.mk_le_mk]

/-- `restrictPerm w A` preserves and reflects strict comparisons of `w` on `A`. -/
@[simp, grind =]
theorem restrictPerm_lt_iff {α : Type*} [LinearOrder α] (w : Perm α) (A : Finset α)
    (u v : Fin A.card) :
    restrictPerm w A u < restrictPerm w A v ↔
      w (A.orderIsoOfFin rfl u) < w (A.orderIsoOfFin rfl v) :=
  lt_iff_lt_of_le_iff_le (restrictPerm_le_iff w A v u)

/-- `restrictPerm` intertwines `minPreimage` with the order embedding `A.orderEmbOfFin rfl`. -/
theorem orderEmbOfFin_minPreimage_restrictPerm {α : Type*} [LinearOrder α] (w : Perm α)
    (A : Finset α) (s₀ : Finset (Fin A.card)) (hs₀ : s₀.Nonempty) :
    A.orderEmbOfFin rfl (minPreimage (restrictPerm w A) s₀ hs₀) =
      minPreimage w (s₀.map (A.orderEmbOfFin rfl).toEmbedding) hs₀.map := by
  symm
  rw [minPreimage_eq_iff]
  refine ⟨Finset.mem_map_of_mem _ (minPreimage_mem (restrictPerm w A) s₀ hs₀), fun y hy ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
  simp only [RelEmbedding.coe_toEmbedding, ← Finset.coe_orderIsoOfFin_apply]
  exact (restrictPerm_le_iff w A _ v).mp (apply_minPreimage_le (restrictPerm w A) hs₀ hv)

/-- Relative-order restriction preserves and reflects family inversions inside `A`. -/
theorem isFamilyInversion_restrictPerm_iff {ι α : Type*} [Fintype ι] [LinearOrder α]
    (w : ι → Perm α) (A : Finset α) (s₀ : Finset (Fin A.card)) :
    IsFamilyInversion (fun k ↦ restrictPerm (w k) A) s₀ ↔
      IsFamilyInversion w (s₀.map (A.orderEmbOfFin rfl).toEmbedding) := by
  rw [isFamilyInversion_iff_forall_mem_exists_le, isFamilyInversion_iff_forall_mem_exists_le,
    Finset.card_map]
  refine and_congr_right fun _ ↦ ?_
  simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ← Finset.coe_orderIsoOfFin_apply, restrictPerm_le_iff]

end RankAndSymmetries

/-! ### Finite set and count of family inversions, and the $n = 2$ classical bridge -/

section FamilyInvCount

/-- The finite set $\mathcal{I}(w)$ of all subsets `s : Finset α` that are inversions of a finite
permutation family `w : ι → Equiv.Perm α` on a finite linearly ordered ground type `α`. -/
@[expose]
noncomputable def familyInvFinset {ι α : Type*} [Fintype ι] [Fintype α] [LinearOrder α]
    (w : ι → Perm α) : Finset (Finset α) := by
  classical
  exact Finset.univ.filter (IsFamilyInversion w)

/-- Definitional expansion of `familyInvFinset` via `Finset.filter`. -/
theorem familyInvFinset_def {ι α : Type*} [Fintype ι] [Fintype α] [LinearOrder α]
    (w : ι → Perm α) [DecidablePred (IsFamilyInversion w)] :
    familyInvFinset w = Finset.univ.filter (IsFamilyInversion w) := by
  classical
  rw [familyInvFinset]
  congr!

/-- Membership in `familyInvFinset w` is equivalent to `IsFamilyInversion w s`. -/
@[simp, grind =]
theorem mem_familyInvFinset {ι α : Type*} [Fintype ι] [Fintype α] [LinearOrder α]
    {w : ι → Perm α} {s : Finset α} :
    s ∈ familyInvFinset w ↔ IsFamilyInversion w s := by
  classical
  simp [familyInvFinset_def]

/-- The family inversion count $\mathrm{inv}(w) = |\mathcal{I}(w)|$ of a finite permutation family
`w : ι → Equiv.Perm α`. -/
@[expose]
noncomputable def familyInvCount {ι α : Type*} [Fintype ι] [Fintype α] [LinearOrder α]
    (w : ι → Perm α) : ℕ :=
  (familyInvFinset w).card

/-- Definitional expansion of `familyInvCount`. -/
theorem familyInvCount_def {ι α : Type*} [Fintype ι] [Fintype α] [LinearOrder α]
    (w : ι → Perm α) : familyInvCount w = (familyInvFinset w).card := rfl

/-- Reindexing a permutation family along `e : ι' ≃ ι` leaves `familyInvFinset` unchanged. -/
@[simp, grind =]
theorem familyInvFinset_comp_equiv {ι ι' α : Type*} [Fintype ι] [Fintype ι'] [Fintype α]
    [LinearOrder α] (e : ι' ≃ ι) (w : ι → Perm α) :
    familyInvFinset (w ∘ e) = familyInvFinset w := by
  ext s
  simp

/-- Reindexing a permutation family along `e : ι' ≃ ι` preserves `familyInvCount`. -/
@[simp, grind =]
theorem familyInvCount_comp_equiv {ι ι' α : Type*} [Fintype ι] [Fintype ι'] [Fintype α]
    [LinearOrder α] (e : ι' ≃ ι) (w : ι → Perm α) :
    familyInvCount (w ∘ e) = familyInvCount w := by
  rw [familyInvCount_def, familyInvCount_def, familyInvFinset_comp_equiv]

/-- Conjugating a permutation family by an order isomorphism `φ : α ≃o β` preserves
`familyInvCount`. -/
theorem familyInvCount_permCongr_orderIso {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [LinearOrder α] [LinearOrder β] (φ : α ≃o β) (w : ι → Perm α) :
    familyInvCount (fun k ↦ φ.toEquiv.permCongr (w k)) = familyInvCount w := by
  symm
  rw [familyInvCount_def, familyInvCount_def]
  refine Finset.card_bij (fun s _ ↦ s.image φ) ?_ ?_ ?_
  · intro s hs
    exact mem_familyInvFinset.mpr
      ((isFamilyInversion_permCongr_orderIso_iff φ w s).mpr (mem_familyInvFinset.mp hs))
  · intro s₁ _ s₂ _ h
    ext x
    simpa [φ.injective.eq_iff] using Finset.ext_iff.mp h (φ x)
  · intro t ht
    refine ⟨t.image φ.symm, ?_, by ext y; simp⟩
    have h_im : (t.image φ.symm).image φ = t := by ext y; simp
    rw [mem_familyInvFinset, ← isFamilyInversion_permCongr_orderIso_iff φ w, h_im]
    exact mem_familyInvFinset.mp ht

/-- Right-multiplying every permutation in `w` by `τ : Equiv.Perm α` preserves `familyInvCount`. -/
theorem familyInvCount_mul_right {ι α : Type*} [Fintype ι] [Fintype α] [LinearOrder α]
    (w : ι → Perm α) (τ : Perm α) :
    familyInvCount (fun k ↦ w k * τ) = familyInvCount w := by
  symm
  rw [familyInvCount_def, familyInvCount_def]
  refine Finset.card_bij (fun s _ ↦ s.map τ⁻¹.toEmbedding) ?_ ?_ ?_
  · intro s hs
    have hs' := (isFamilyInversion_mul_inv_iff w τ⁻¹ s).mpr (mem_familyInvFinset.mp hs)
    rw [mem_familyInvFinset]
    simpa using hs'
  · intro s₁ _ s₂ _ h
    exact Finset.map_injective τ⁻¹.toEmbedding h
  · intro t ht
    have h_map : (t.map τ.toEmbedding).map τ⁻¹.toEmbedding = t := by
      ext y; simp [Perm.inv_def]
    refine ⟨t.map τ.toEmbedding, ?_, h_map⟩
    rw [mem_familyInvFinset, ← isFamilyInversion_mul_inv_iff w τ⁻¹, inv_inv, h_map]
    exact mem_familyInvFinset.mp ht

/-- The family inversion count of the standardized restriction `(fun k ↦ restrictPerm (w k) A)`
equals the number of inversions of `w` contained in `A`. -/
theorem familyInvCount_restrictPerm_eq {ι α : Type*} [Fintype ι] [Fintype α] [LinearOrder α]
    (w : ι → Perm α) (A : Finset α) :
    familyInvCount (fun k ↦ restrictPerm (w k) A) =
      ((familyInvFinset w).filter (· ⊆ A)).card := by
  rw [familyInvCount_def]
  let emb := (A.orderEmbOfFin rfl).toEmbedding
  refine Finset.card_bij (fun s₀ _ ↦ s₀.map emb) ?_ ?_ ?_
  · intro s₀ hs₀
    rw [Finset.mem_filter, mem_familyInvFinset]
    refine ⟨(isFamilyInversion_restrictPerm_iff w A s₀).mp (mem_familyInvFinset.mp hs₀), ?_⟩
    intro x hx
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hx
    exact A.orderEmbOfFin_mem rfl u
  · intro s₁ _ s₂ _ h
    exact Finset.map_injective emb h
  · intro s hs
    rw [Finset.mem_filter, mem_familyInvFinset] at hs
    let s₀ : Finset (Fin A.card) := Finset.univ.filter (fun u ↦ emb u ∈ s)
    have hmap : s₀.map emb = s := by
      ext x
      simp only [s₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hxs ↦ ?_⟩
      refine ⟨(A.orderIsoOfFin rfl).symm ⟨x, hs.2 hxs⟩, ?_⟩
      have heq : emb ((A.orderIsoOfFin rfl).symm ⟨x, hs.2 hxs⟩) = x := by
        simp [emb, ← Finset.coe_orderIsoOfFin_apply]
      exact ⟨heq.symm ▸ hxs, heq⟩
    exact ⟨s₀, mem_familyInvFinset.mpr
      ((isFamilyInversion_restrictPerm_iff w A s₀).mpr (hmap.symm ▸ hs.1)), hmap⟩

/-- Trivial binomial upper bound: `familyInvCount w ≤ (Fintype.card α).choose (Fintype.card ι)`. -/
theorem familyInvCount_le_choose {ι α : Type*} [Fintype ι] [Fintype α] [LinearOrder α]
    (w : ι → Perm α) :
    familyInvCount w ≤ (Fintype.card α).choose (Fintype.card ι) := by
  rw [familyInvCount_def]
  have hsub : familyInvFinset w ⊆ (Finset.univ : Finset α).powersetCard (Fintype.card ι) :=
    fun s hs ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, (mem_familyInvFinset.mp hs).1⟩
  simpa [Finset.card_powersetCard] using Finset.card_le_card hsub

/-- When `Fintype.card α < Fintype.card ι`, no family inversions exist (`familyInvCount w = 0`). -/
theorem familyInvCount_eq_zero_of_lt {ι α : Type*} [Fintype ι] [Fintype α] [LinearOrder α]
    (w : ι → Perm α) (h : Fintype.card α < Fintype.card ι) :
    familyInvCount w = 0 :=
  Nat.eq_zero_of_le_zero ((familyInvCount_le_choose w).trans (Nat.choose_eq_zero_of_lt h).le)

end FamilyInvCount

/-! ### Classical bridge for pairs ($n = 2$) and extremal counts -/

section PairAndExtremal

/-- For `a < b` in a linearly ordered type `α`, the two-element subset `{a, b}` is an inversion of
`![1, w]` if and only if `w b < w a`. -/
theorem isFamilyInversion_pair_one_iff {α : Type*} [LinearOrder α] (w : Perm α) {a b : α}
    (hab : a < b) :
    IsFamilyInversion (![1, w] : Fin 2 → Perm α) {a, b} ↔ w b < w a := by
  rw [isFamilyInversion_iff_forall_mem_exists_le, Finset.card_pair hab.ne, Fintype.card_fin]
  simp only [true_and, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨fun ⟨_, k, hk₁, hk₂⟩ ↦ ?_, fun hba ↦ ?_⟩
  · fin_cases k
    · exact absurd hk₁ (not_le_of_gt hab)
    · exact lt_of_le_of_ne hk₁ (w.injective.ne hab.ne.symm)
  · exact ⟨⟨0, le_rfl, hab.le⟩, ⟨1, hba.le, le_rfl⟩⟩

/-- On `Fin r`, the family inversion count of `![1, w]` equals the classical inversion count
`w.invCount`. -/
@[simp, grind =]
theorem familyInvCount_pair_one {r : ℕ} (w : Perm (Fin r)) :
    familyInvCount (![1, w] : Fin 2 → Perm (Fin r)) = w.invCount := by
  rw [familyInvCount_def, PaperLib.Equiv.Perm.invCount_eq_card_filter]
  symm
  refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin r))) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact mem_familyInvFinset.mpr ((isFamilyInversion_pair_one_iff w hp.1).mpr hp.2)
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have ha₁ : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin r)) := h ▸ by simp
    have hb₁ : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin r)) := h ▸ by simp
    have ha₂ : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin r)) := h.symm ▸ by simp
    have hb₂ : p₂.2 ∈ ({p₁.1, p₁.2} : Finset (Fin r)) := h.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁ ha₂ hb₂
    ext <;> omega
  · intro s hs
    have hs' := mem_familyInvFinset.mp hs
    obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp (by simpa using hs'.card_eq)
    rcases lt_or_gt_of_ne hab_ne with hab | hba
    · exact ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hab, (isFamilyInversion_pair_one_iff w hab).mp hs'⟩, rfl⟩
    · have hpair : ({a, b} : Finset (Fin r)) = {b, a} := Finset.pair_comm a b
      rw [hpair] at hs'
      exact ⟨(b, a), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hba, (isFamilyInversion_pair_one_iff w hba).mp hs'⟩, hpair.symm⟩

/-- For any pair `w : Fin 2 → Perm (Fin r)`, the family inversion count equals the classical
inversion count `(w 1 * (w 0)⁻¹).invCount`. -/
theorem familyInvCount_fin_two {r : ℕ} (w : Fin 2 → Perm (Fin r)) :
    familyInvCount w = (w 1 * (w 0)⁻¹).invCount := by
  have hw : (fun k : Fin 2 ↦ w k * (w 0)⁻¹) = ![1, w 1 * (w 0)⁻¹] := by
    ext k; fin_cases k <;> simp
  rw [← familyInvCount_mul_right w (w 0)⁻¹, hw, familyInvCount_pair_one]

/-- Sharp upper bound for pairs on `Fin r`: `familyInvCount w ≤ r * (r - 1) / 2`. -/
theorem familyInvCount_fin_two_le {r : ℕ} (w : Fin 2 → Perm (Fin r)) :
    familyInvCount w ≤ r * (r - 1) / 2 := by
  rw [familyInvCount_fin_two, ← Nat.choose_two_right]
  exact PaperLib.Equiv.Perm.invCount_le_choose_two _

/-- The pair `![1, Fin.revPerm]` on `Fin r` attains the maximum family inversion count
`r * (r - 1) / 2`. -/
theorem familyInvCount_pair_one_revPerm (r : ℕ) :
    familyInvCount (![1, Fin.revPerm] : Fin 2 → Perm (Fin r)) = r * (r - 1) / 2 := by
  rw [familyInvCount_pair_one, PaperLib.Equiv.Perm.invCount_revPerm, Nat.choose_two_right]

/-- The extremal family inversion count $I_n(r) = \max_{w \in \mathrm{Sym}(\mathrm{Fin}\ r)^n}
\mathrm{inv}(w)$. -/
@[expose]
noncomputable def maxFamilyInvCount (n r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Perm (Fin r))).image familyInvCount).max'
    (Finset.univ_nonempty.image _)

/-- Definitional expansion of `maxFamilyInvCount`. -/
theorem maxFamilyInvCount_def (n r : ℕ) :
    maxFamilyInvCount n r =
      ((Finset.univ : Finset (Fin n → Perm (Fin r))).image familyInvCount).max'
        (Finset.univ_nonempty.image _) := rfl

/-- Every `n`-family on `Fin r` has at most `maxFamilyInvCount n r` inversions. -/
theorem familyInvCount_le_maxFamilyInvCount {n r : ℕ} (w : Fin n → Perm (Fin r)) :
    familyInvCount w ≤ maxFamilyInvCount n r := by
  rw [maxFamilyInvCount_def]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem familyInvCount (Finset.mem_univ w))

/-- There exists an `n`-family on `Fin r` attaining `maxFamilyInvCount n r`. -/
theorem exists_eq_maxFamilyInvCount (n r : ℕ) :
    ∃ w : Fin n → Perm (Fin r), familyInvCount w = maxFamilyInvCount n r := by
  rw [maxFamilyInvCount_def]
  obtain ⟨w, -, hw⟩ := Finset.mem_image.mp
    (Finset.max'_mem ((Finset.univ : Finset (Fin n → Perm (Fin r))).image familyInvCount)
      (Finset.univ_nonempty.image _))
  exact ⟨w, hw⟩

/-- Upper-bound universal property of `maxFamilyInvCount n r`. -/
theorem maxFamilyInvCount_le_iff {n r B : ℕ} :
    maxFamilyInvCount n r ≤ B ↔ ∀ w : Fin n → Perm (Fin r), familyInvCount w ≤ B := by
  rw [maxFamilyInvCount_def, Finset.max'_le_iff]
  simp

/-- Exact extremal family inversion count for pairs ($n = 2$):
`maxFamilyInvCount 2 r = r * (r - 1) / 2`. -/
@[simp, grind =]
theorem maxFamilyInvCount_two (r : ℕ) :
    maxFamilyInvCount 2 r = r * (r - 1) / 2 :=
  le_antisymm (maxFamilyInvCount_le_iff.mpr familyInvCount_fin_two_le)
    (familyInvCount_pair_one_revPerm r ▸ familyInvCount_le_maxFamilyInvCount _)

end PairAndExtremal

end Papers.arxiv_2503_23703
