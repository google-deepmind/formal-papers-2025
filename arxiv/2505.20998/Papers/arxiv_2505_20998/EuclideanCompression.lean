module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Compression and
   complexity for sumset sizes in additive number theory", arXiv:2505.20998 (v2),
   https://arxiv.org/abs/2505.20998v2, DOI: https://doi.org/10.1016/j.jnt.2025.09.025. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetSize.InnerSlab
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Section 4 Euclidean Slab Compression and Coordinatewise Lattice Compression (`arXiv:2505.20998v2`)

Formalization of Section 4 of Melvyn B. Nathanson, *Compression and complexity for sumset sizes
in additive number theory* (`arXiv:2505.20998v2`, `Compression_of_sumsets.tex`, lines 799–1113):
hyperplane and slab convexity, disjointness, and Minkowski additivity, directional diameter,
slab compression in arbitrary real inner product spaces and `EuclideanSpace ℝ (Fin n)`
(`compression:theorem:big`), coordinatewise lattice compression (`compression:theorem:bigger`),
`h = 0` sharpness, and a non-degenerate `2`-dimensional Euclidean lattice witness.

## Main declarations

* `Papers.arxiv_2505_20998.convex_innerSlab`,
  `Papers.arxiv_2505_20998.innerSlab_inter_eq_empty_of_lt`,
  `Papers.arxiv_2505_20998.innerSlab_add_subset_and_empty`,
  `Papers.arxiv_2505_20998.dirDiam_eq_sSup_mem`.
* `Papers.arxiv_2505_20998.compress_inner_step`,
  `Papers.arxiv_2505_20998.compress_euclideanSpace_step`.
* `Papers.arxiv_2505_20998.exists_compressed_lattice_set`,
  `Papers.arxiv_2505_20998.exists_compressed_euclideanSpace_lattice`,
  `Papers.arxiv_2505_20998.exists_compressed_euclideanSpace_lattice_of_perm`.
* `Papers.arxiv_2505_20998.not_compressed_lattice_zero_left`,
  `Papers.arxiv_2505_20998.compression_euclidean_lattice_witness`.

## Source correspondence

* `Compression_of_sumsets.tex`:
  - Section 4 (lines 799–824): `\eqref{compression:slab}` (`convex_innerSlab`),
    `\eqref{compression:H-disjoint}` (`innerSlab_inter_eq_empty_of_lt`),
    `\eqref{compression:H-add}` (`innerSlab_add_subset_and_empty`), directional diameter
    (`dirDiam_eq_sSup_mem`).
  - `\label{compression:theorem:big}`, `\eqref{compression:lattice-ineq-1}`,
    `\eqref{compression:big}` (lines 828–1012): `compress_inner_step`,
    `compress_euclideanSpace_step`.
  - `\label{compression:theorem:bigger}`, `\eqref{compression:monotone}` (lines 1017–1113):
    `exists_compressed_lattice_set`, `exists_compressed_euclideanSpace_lattice`,
    `exists_compressed_euclideanSpace_lattice_of_perm`,
    `not_compressed_lattice_zero_left`, `compression_euclidean_lattice_witness`.

## Formalization Notes

None (the paper's ambient positive-order convention `1 ≤ h` for coordinatewise lattice compression
is made explicit and its necessity at `h = 0` is witnessed by `not_compressed_lattice_zero_left`).
-/

public section

namespace Papers.arxiv_2505_20998

open Finset
open scoped Pointwise InnerProductSpace

section SlabProperties

/-- Every `(s, t)`-slab `Set.innerSlab u s t` is a convex subset of `E`. -/
theorem convex_innerSlab {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (s t : ℝ) : Convex ℝ (Set.innerSlab u s t) :=
  Set.convex_innerSlab u s t

/-- Disjointness of separated slabs `Set.innerSlab u q r` and `Set.innerSlab u s t` when
`r < s`. -/
theorem innerSlab_inter_eq_empty_of_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) {q r s t : ℝ} (hrs : r < s) :
    Set.innerSlab u q r ∩ Set.innerSlab u s t = ∅ :=
  (Set.disjoint_innerSlab hrs).inter_eq

/-- Emptiness for `t < s` and Minkowski-sum inclusion for slabs `Set.innerSlab`. -/
theorem innerSlab_add_subset_and_empty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) (q r s t : ℝ) :
    (t < s → Set.innerSlab u s t = ∅) ∧
      Set.innerSlab u q r + Set.innerSlab u s t ⊆ Set.innerSlab u (q + s) (r + t) :=
  ⟨Set.innerSlab_eq_empty_of_gt, Set.innerSlab_add_subset⟩

/-- Directional diameter of a nonempty finite subset `A ⊆ E` equals the supremum of differences
`⟪a, u⟫_ℝ - ⟪a', u⟫_ℝ` over `a, a' ∈ A`. -/
theorem dirDiam_eq_sSup_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) {A : Finset E} (hA : A.Nonempty) :
    dirDiam u A = sSup {r : ℝ | ∃ a ∈ A, ∃ a' ∈ A, ⟪a, u⟫_ℝ - ⟪a', u⟫_ℝ = r} := by
  rw [dirDiam_eq_sSup hA]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, real_inner_comm u]

end SlabProperties

section EuclideanCompression

private lemma unique_compression_index_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k h : ℕ} (hh : 2 ≤ h) (u : E) {a : Fin k → E}
    (hmono : Monotone fun i ↦ ⟪u, a i⟫_ℝ) {j₁ j₂ : ℕ} (hj₁ : j₁ + 1 < k) (hj₂ : j₂ + 1 < k)
    {α₁ α₂ δ₁ δ₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (heq₁ : ⟪u, a ⟨j₁ + 1, hj₁⟩ - a ⟨j₁, by omega⟩⟫_ℝ = α₁ + δ₁ + (h - 1 : ℝ) * max
      ⟪u, a ⟨j₁, by omega⟩ - a ⟨0, by omega⟩⟫_ℝ ⟪u, a ⟨k - 1, by omega⟩ - a ⟨j₁ + 1, hj₁⟩⟫_ℝ)
    (heq₂ : ⟪u, a ⟨j₂ + 1, hj₂⟩ - a ⟨j₂, by omega⟩⟫_ℝ = α₂ + δ₂ + (h - 1 : ℝ) * max
      ⟪u, a ⟨j₂, by omega⟩ - a ⟨0, by omega⟩⟫_ℝ ⟪u, a ⟨k - 1, by omega⟩ - a ⟨j₂ + 1, hj₂⟩⟫_ℝ) :
    j₁ = j₂ := by
  wlog hlt : j₁ < j₂ generalizing j₁ j₂ α₁ α₂ δ₁ δ₂
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    exacts [rfl, (this hj₂ hj₁ hα₂ hα₁ hδ₂ hδ₁ heq₂ heq₁ hgt).symm]
  have hh1 : (1 : ℝ) ≤ (h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  simp only [inner_sub_right] at heq₁ heq₂
  set x₁ := ⟪u, a ⟨j₁ + 1, hj₁⟩⟫_ℝ - ⟪u, a ⟨j₁, by omega⟩⟫_ℝ
  set x₂ := ⟪u, a ⟨j₂ + 1, hj₂⟩⟫_ℝ - ⟪u, a ⟨j₂, by omega⟩⟫_ℝ
  set y₁ := ⟪u, a ⟨k - 1, by omega⟩⟫_ℝ - ⟪u, a ⟨j₁ + 1, hj₁⟩⟫_ℝ
  set y₂ := ⟪u, a ⟨j₂, by omega⟩⟫_ℝ - ⟪u, a ⟨0, by omega⟩⟫_ℝ
  have h1 : (h - 1 : ℝ) * y₁ < x₁ := by
    have := le_max_right (⟪u, a ⟨j₁, by omega⟩⟫_ℝ - ⟪u, a ⟨0, by omega⟩⟫_ℝ) y₁
    nlinarith
  have h3 : (h - 1 : ℝ) * y₂ < x₂ := by
    have := le_max_left y₂ (⟪u, a ⟨k - 1, by omega⟩⟫_ℝ - ⟪u, a ⟨j₂ + 1, hj₂⟩⟫_ℝ)
    nlinarith
  have hm1 : y₁ ≤ (h - 1 : ℝ) * y₁ := le_mul_of_one_le_left
    (sub_nonneg.mpr (hmono (Fin.mk_le_mk.mpr (show j₁ + 1 ≤ k - 1 by omega)))) hh1
  have hm2 : y₂ ≤ (h - 1 : ℝ) * y₂ := le_mul_of_one_le_left
    (sub_nonneg.mpr (hmono (Fin.mk_le_mk.mpr (show 0 ≤ j₂ by omega)))) hh1
  linarith [hmono (Fin.mk_le_mk.mpr (by omega) : (⟨j₁ + 1, hj₁⟩ : Fin k) ≤ ⟨j₂, by omega⟩),
    hmono (Fin.mk_le_mk.mpr (by omega) : (⟨j₂ + 1, hj₂⟩ : Fin k) ≤ ⟨k - 1, by omega⟩),
    hmono (Fin.mk_le_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin k) ≤ ⟨j₁, by omega⟩)]

private lemma exists_compress_step_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq E] {k h : ℕ} (hh : 1 ≤ h) {u : E} (hu : ‖u‖ = 1)
    {a : Fin k → E} (hinj : Function.Injective a) (hmono : Monotone fun i ↦ ⟪u, a i⟫_ℝ)
    {j : ℕ} (hj : j + 1 < k) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (heq : ⟪u, a ⟨j + 1, hj⟩ - a ⟨j, by omega⟩⟫_ℝ = α + δ + (h - 1 : ℝ) * max
      ⟪u, a ⟨j, by omega⟩ - a ⟨0, by omega⟩⟫_ℝ ⟪u, a ⟨k - 1, by omega⟩ - a ⟨j + 1, hj⟩⟫_ℝ) :
    let A : Finset E := Finset.univ.image a
    let a' : Fin k → E := fun ℓ ↦ if ℓ.1 ≤ j then a ℓ else a ℓ - δ • u
    let A' : Finset E := Finset.univ.image a'
    Function.Injective a' ∧ #A' = k ∧ (Monotone fun i ↦ ⟪u, a' i⟫_ℝ) ∧
      #(h • A') = #(h • A) ∧
      ⟪u, a' ⟨j + 1, hj⟩ - a' ⟨j, by omega⟩⟫_ℝ = α + (h - 1 : ℝ) * max
        ⟪u, a' ⟨j, by omega⟩ - a' ⟨0, by omega⟩⟫_ℝ ⟪u, a' ⟨k - 1, by omega⟩ - a' ⟨j + 1, hj⟩⟫_ℝ ∧
      dirDiam u A' = dirDiam u A - δ := by
  intro A a' A'
  have hj_lt : j < k := by omega
  have h0_lt : 0 < k := by omega
  have hkm1_lt : k - 1 < k := by omega
  have hv_inner : ⟪u, δ • u⟫_ℝ = δ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  rw [inner_sub_right, inner_sub_right, inner_sub_right] at heq
  have hmax_nn : 0 ≤ (h - 1 : ℝ) * max (⟪u, a ⟨j, hj_lt⟩⟫_ℝ - ⟪u, a ⟨0, h0_lt⟩⟫_ℝ)
      (⟪u, a ⟨k - 1, hkm1_lt⟩⟫_ℝ - ⟪u, a ⟨j + 1, hj⟩⟫_ℝ) :=
    mul_nonneg (by rw [sub_nonneg]; exact_mod_cast hh) (le_max_of_le_left (sub_nonneg.mpr
      (hmono (Fin.mk_le_mk.mpr (Nat.zero_le j) : (⟨0, h0_lt⟩ : Fin k) ≤ ⟨j, hj_lt⟩))))
  have ha'_mono : Monotone fun i ↦ ⟪u, a' i⟫_ℝ := fun ℓ₁ ℓ₂ hle ↦ by
    dsimp [a']
    split_ifs with h1 h2 h2
    · exact hmono hle
    · rw [inner_sub_right, hv_inner]
      linarith [hmono (Fin.mk_le_mk.mpr h1 : ℓ₁ ≤ ⟨j, hj_lt⟩),
        hmono (Fin.mk_le_mk.mpr (by omega) : (⟨j + 1, hj⟩ : Fin k) ≤ ℓ₂)]
    · omega
    · rw [inner_sub_right, inner_sub_right, hv_inner]
      linarith [hmono hle]
  have ha'_inj : Function.Injective a' := fun ℓ₁ ℓ₂ heq' ↦ by
    dsimp [a'] at heq'
    by_cases h1 : ℓ₁.1 ≤ j <;> by_cases h2 : ℓ₂.1 ≤ j
    · simp only [h1, h2, ite_true] at heq'; exact hinj heq'
    · have hin := congr_arg (fun x ↦ ⟪u, x⟫_ℝ) heq'
      simp only [h1, h2, ite_true, ite_false, inner_sub_right, hv_inner] at hin
      linarith [hmono (Fin.mk_le_mk.mpr h1 : ℓ₁ ≤ ⟨j, hj_lt⟩),
        hmono (Fin.mk_le_mk.mpr (by omega) : (⟨j + 1, hj⟩ : Fin k) ≤ ℓ₂)]
    · have hin := congr_arg (fun x ↦ ⟪u, x⟫_ℝ) heq'
      simp only [h1, h2, ite_true, ite_false, inner_sub_right, hv_inner] at hin
      linarith [hmono (Fin.mk_le_mk.mpr (by omega) : (⟨j + 1, hj⟩ : Fin k) ≤ ℓ₁),
        hmono (Fin.mk_le_mk.mpr h2 : ℓ₂ ≤ ⟨j, hj_lt⟩)]
    · simp only [h1, h2, ite_false] at heq'
      exact hinj (sub_left_inj.mp heq')
  let φ : E →+ ℝ := ⟨⟨fun x ↦ ⟪u, x⟫_ℝ, inner_zero_right u⟩, fun x y ↦ inner_add_right u x y⟩
  let B := (Finset.univ.filter fun ℓ : Fin k ↦ ℓ.1 ≤ j).image a
  let C := (Finset.univ.filter fun ℓ : Fin k ↦ j < ℓ.1).image a
  have hA_eq : A = B ∪ C := by
    ext x
    simp only [A, B, C, mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨ℓ, rfl⟩
      by_cases h1 : ℓ.1 ≤ j
      exacts [Or.inl ⟨ℓ, h1, rfl⟩, Or.inr ⟨ℓ, by omega, rfl⟩]
    · rintro (⟨ℓ, _, rfl⟩ | ⟨ℓ, _, rfl⟩) <;> exact ⟨ℓ, rfl⟩
  have hA'_eq : A' = B ∪ ((-(δ • u)) +ᵥ C) := by
    ext x
    simp only [A', B, C, mem_union, mem_image, mem_vadd_finset, mem_filter, mem_univ,
      true_and, vadd_eq_add]
    constructor
    · rintro ⟨ℓ, rfl⟩
      by_cases hℓ : ℓ.1 ≤ j
      exacts [Or.inl ⟨ℓ, hℓ, by simp [a', hℓ]⟩,
        Or.inr ⟨a ℓ, ⟨ℓ, by omega, rfl⟩, by simp [a', hℓ, sub_eq_add_neg, add_comm]⟩]
    · rintro (⟨ℓ, hℓ, rfl⟩ | ⟨y, ⟨ℓ, hℓ, rfl⟩, rfl⟩)
      exacts [⟨ℓ, by simp [a', hℓ]⟩,
        ⟨ℓ, by simp [a', show ¬ ℓ.1 ≤ j by omega, sub_eq_add_neg, add_comm]⟩]
  have hnj1 : ¬ j + 1 ≤ j := by omega
  have hnk1 : ¬ k - 1 ≤ j := by omega
  have hcard_nsmul : #(h • A') = #(h • A) := by
    rw [hA'_eq, hA_eq]
    refine card_nsmul_union_vadd_eq_of_slab φ
      (fun x hx ↦ by
        obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hx
        exact ⟨hmono (Fin.mk_le_mk.mpr (Nat.zero_le ℓ.1) : (⟨0, h0_lt⟩ : Fin k) ≤ ℓ),
          hmono (Fin.mk_le_mk.mpr (mem_filter.mp hℓ).2 : ℓ ≤ ⟨j, hj_lt⟩)⟩)
      (fun x hx ↦ by
        obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hx
        have := (mem_filter.mp hℓ).2
        exact ⟨hmono (Fin.mk_le_mk.mpr (by omega) : (⟨j + 1, hj⟩ : Fin k) ≤ ℓ),
          hmono (Fin.mk_le_mk.mpr (by omega) : ℓ ≤ ⟨k - 1, hkm1_lt⟩)⟩)
      (hmono (Fin.mk_le_mk.mpr (Nat.zero_le j) : (⟨0, h0_lt⟩ : Fin k) ≤ ⟨j, hj_lt⟩))
      (hmono (Fin.mk_le_mk.mpr (by omega) : (⟨j + 1, hj⟩ : Fin k) ≤ ⟨k - 1, hkm1_lt⟩))
      hδ.le hv_inner fun i hi ↦ ?_
    simp only [nsmul_eq_mul]
    set m := max (⟪u, a ⟨j, hj_lt⟩⟫_ℝ - ⟪u, a ⟨0, h0_lt⟩⟫_ℝ)
      (⟪u, a ⟨k - 1, hkm1_lt⟩⟫_ℝ - ⟪u, a ⟨j + 1, hj⟩⟫_ℝ)
    have hsum_cast : ((h - 1 - i : ℕ) : ℝ) + (i : ℝ) = (h : ℝ) - 1 := by
      rw [← Nat.cast_add, show h - 1 - i + i = h - 1 by omega, Nat.cast_sub hh, Nat.cast_one]
    have hm1 := mul_le_mul_of_nonneg_left (le_max_left (⟪u, a ⟨j, hj_lt⟩⟫_ℝ - ⟪u, a ⟨0, h0_lt⟩⟫_ℝ)
      (⟪u, a ⟨k - 1, hkm1_lt⟩⟫_ℝ - ⟪u, a ⟨j + 1, hj⟩⟫_ℝ)) (Nat.cast_nonneg (h - 1 - i))
    have hm2 := mul_le_mul_of_nonneg_left (le_max_right (⟪u, a ⟨j, hj_lt⟩⟫_ℝ - ⟪u, a ⟨0, h0_lt⟩⟫_ℝ)
      (⟪u, a ⟨k - 1, hkm1_lt⟩⟫_ℝ - ⟪u, a ⟨j + 1, hj⟩⟫_ℝ)) (Nat.cast_nonneg i)
    have hlin : ((h - 1 - i : ℕ) : ℝ) * m + (i : ℝ) * m = ((h : ℝ) - 1) * m := by
      rw [← add_mul, hsum_cast]
    linarith
  refine ⟨ha'_inj, by rw [Finset.card_image_of_injective _ ha'_inj, Finset.card_fin], ha'_mono,
    hcard_nsmul, ?_, ?_⟩
  · dsimp [a']
    simp only [hnj1, hnk1, show j ≤ j by omega, ite_true, ite_false,
      inner_sub_right, hv_inner, sub_sub_sub_cancel_right]
    linarith
  · rw [dirDiam_eq_sub_of_monotone (by omega) u ha'_mono,
      dirDiam_eq_sub_of_monotone (by omega) u hmono]
    dsimp [a']
    simp only [hnk1, ite_false, inner_sub_right, hv_inner]
    ring

/-- Uniqueness of the large-gap compression index (`2 ≤ h`) and existence of a compressed set
reducing `Finset.dirDiam` by `δ` while preserving `#(h • A)` in any real inner product space. -/
theorem compress_inner_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] {k h : ℕ} (hh : 2 ≤ h) (A : Finset E) (hA : #A = k) {u : E}
    (hu : ‖u‖ = 1) {a : Fin k → E} (ha_img : Finset.univ.image a = A)
    (hmono : Monotone fun i ↦ ⟪u, a i⟫_ℝ) {j : ℕ} (hj : j + 1 < k) {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ)
    (heq : ⟪u, a ⟨j + 1, hj⟩ - a ⟨j, by omega⟩⟫_ℝ = α + δ + (h - 1 : ℝ) * max
      ⟪u, a ⟨j, by omega⟩ - a ⟨0, by omega⟩⟫_ℝ
      ⟪u, a ⟨k - 1, by omega⟩ - a ⟨j + 1, hj⟩⟫_ℝ) :
    (∀ {j₂ : ℕ} (hj₂ : j₂ + 1 < k) {α₂ δ₂ : ℝ}, 0 < α₂ → 0 < δ₂ →
      ⟪u, a ⟨j₂ + 1, hj₂⟩ - a ⟨j₂, by omega⟩⟫_ℝ = α₂ + δ₂ + (h - 1 : ℝ) * max
        ⟪u, a ⟨j₂, by omega⟩ - a ⟨0, by omega⟩⟫_ℝ
        ⟪u, a ⟨k - 1, by omega⟩ - a ⟨j₂ + 1, hj₂⟩⟫_ℝ → j = j₂) ∧
    ∃ (A' : Finset E) (a' : Fin k → E),
      Finset.univ.image a' = A' ∧ #A' = k ∧ (Monotone fun i ↦ ⟪u, a' i⟫_ℝ) ∧
        #(h • A') = #(h • A) ∧
        ⟪u, a' ⟨j + 1, hj⟩ - a' ⟨j, by omega⟩⟫_ℝ = α + (h - 1 : ℝ) * max
          ⟪u, a' ⟨j, by omega⟩ - a' ⟨0, by omega⟩⟫_ℝ
          ⟪u, a' ⟨k - 1, by omega⟩ - a' ⟨j + 1, hj⟩⟫_ℝ ∧
        dirDiam u A' = dirDiam u A - δ := by
  have hcard_eq : #(Finset.univ.image a) = #(Finset.univ : Finset (Fin k)) := by
    rw [ha_img, hA, Finset.card_fin]
  have hinj : Function.Injective a := fun x y hxy ↦
    Finset.injOn_of_card_image_eq hcard_eq (mem_univ x) (mem_univ y) hxy
  refine ⟨fun {j₂} hj₂ {α₂ δ₂} hα₂ hδ₂ heq₂ ↦
    unique_compression_index_inner hh u hmono hj hj₂ hα hα₂ hδ hδ₂ heq heq₂, ?_⟩
  obtain ⟨_, hcard', hmono', hns', hgap', hdiam'⟩ :=
    exists_compress_step_inner (by omega : 1 ≤ h) hu hinj hmono hj hα hδ heq
  refine ⟨_, _, rfl, hcard', hmono', by simpa only [ha_img] using hns', hgap',
    by simpa only [ha_img] using hdiam'⟩

/-- Specialization of `compress_inner_step` to `EuclideanSpace ℝ (Fin n)`. -/
theorem compress_euclideanSpace_step {n k h : ℕ} (hh : 2 ≤ h)
    (A : Finset (EuclideanSpace ℝ (Fin n))) (hA : #A = k) {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) {a : Fin k → EuclideanSpace ℝ (Fin n)} (ha_img : Finset.univ.image a = A)
    (hmono : Monotone fun i ↦ ⟪u, a i⟫_ℝ) {j : ℕ} (hj : j + 1 < k) {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ)
    (heq : ⟪u, a ⟨j + 1, hj⟩ - a ⟨j, by omega⟩⟫_ℝ = α + δ + (h - 1 : ℝ) * max
      ⟪u, a ⟨j, by omega⟩ - a ⟨0, by omega⟩⟫_ℝ
      ⟪u, a ⟨k - 1, by omega⟩ - a ⟨j + 1, hj⟩⟫_ℝ) :
    (∀ {j₂ : ℕ} (hj₂ : j₂ + 1 < k) {α₂ δ₂ : ℝ}, 0 < α₂ → 0 < δ₂ →
      ⟪u, a ⟨j₂ + 1, hj₂⟩ - a ⟨j₂, by omega⟩⟫_ℝ = α₂ + δ₂ + (h - 1 : ℝ) * max
        ⟪u, a ⟨j₂, by omega⟩ - a ⟨0, by omega⟩⟫_ℝ
        ⟪u, a ⟨k - 1, by omega⟩ - a ⟨j₂ + 1, hj₂⟩⟫_ℝ → j = j₂) ∧
    ∃ (A' : Finset (EuclideanSpace ℝ (Fin n))) (a' : Fin k → EuclideanSpace ℝ (Fin n)),
      Finset.univ.image a' = A' ∧ #A' = k ∧ (Monotone fun i ↦ ⟪u, a' i⟫_ℝ) ∧
        #(h • A') = #(h • A) ∧
        ⟪u, a' ⟨j + 1, hj⟩ - a' ⟨j, by omega⟩⟫_ℝ = α + (h - 1 : ℝ) * max
          ⟪u, a' ⟨j, by omega⟩ - a' ⟨0, by omega⟩⟫_ℝ
          ⟪u, a' ⟨k - 1, by omega⟩ - a' ⟨j + 1, hj⟩⟫_ℝ ∧
        dirDiam u A' = dirDiam u A - δ :=
  compress_inner_step hh A hA hu ha_img hmono hj hα hδ heq

private lemma exists_compressed_pi_int {n k h : ℕ} (hh : 1 ≤ h)
    {A : Finset (Fin n → ℤ)} {a : Fin k → (Fin n → ℤ)} (hinj : Function.Injective a)
    (himg : Finset.univ.image a = A) (σ : Fin n → Equiv.Perm (Fin k))
    (hmono : ∀ p : Fin n, Monotone fun i ↦ a (σ p i) p) :
    ∃ a' : Fin k → (Fin n → ℤ), Function.Injective a' ∧ #(h • Finset.univ.image a') = #(h • A) ∧
      (∀ p : Fin n, Monotone fun i ↦ a' (σ p i) p) ∧
      ∀ (p : Fin n) (j : ℕ) (hj : j + 1 < k),
        a' (σ p ⟨j + 1, hj⟩) p - a' (σ p ⟨j, by omega⟩) p ≤ 1 + (h - 1 : ℤ) * max
          (a' (σ p ⟨j, by omega⟩) p - a' (σ p ⟨0, by omega⟩) p)
          (a' (σ p ⟨k - 1, by omega⟩) p - a' (σ p ⟨j + 1, hj⟩) p) := by
  classical
  by_cases hk : 2 ≤ k
  · have h0_lt : 0 < k := by omega
    have hkm1_lt : k - 1 < k := by omega
    let IsComp : (Fin k → (Fin n → ℤ)) → Fin n → Prop := fun b p ↦
      ∀ (j : ℕ) (hj : j + 1 < k), b (σ p ⟨j + 1, hj⟩) p - b (σ p ⟨j, by omega⟩) p ≤
        1 + (h - 1 : ℤ) * max (b (σ p ⟨j, by omega⟩) p - b (σ p ⟨0, h0_lt⟩) p)
          (b (σ p ⟨k - 1, hkm1_lt⟩) p - b (σ p ⟨j + 1, hj⟩) p)
    let toEucl : (Fin n → ℤ) →+ EuclideanSpace ℝ (Fin n) :=
      { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ (v i : ℝ)),
        map_zero' := by ext i; simp
        map_add' := fun u v ↦ by ext i; simp }
    have htoEucl_inj : Function.Injective toEucl := fun _ _ huv ↦ funext fun i ↦
      Int.cast_injective (congr_fun (congr_arg WithLp.ofLp huv) i)
    have compress_one_coord : ∀ (p : Fin n) (d : ℕ) (a₀ : Fin k → (Fin n → ℤ)),
        Function.Injective a₀ → (∀ q : Fin n, Monotone fun i ↦ a₀ (σ q i) q) →
        (a₀ (σ p ⟨k - 1, hkm1_lt⟩) p - a₀ (σ p ⟨0, h0_lt⟩) p).toNat ≤ d →
        ∃ a₁ : Fin k → (Fin n → ℤ), Function.Injective a₁ ∧
          #(h • Finset.univ.image a₁) = #(h • Finset.univ.image a₀) ∧
          (∀ q : Fin n, Monotone fun i ↦ a₁ (σ q i) q) ∧
          (∀ q : Fin n, q ≠ p → ∀ i, a₁ i q = a₀ i q) ∧ IsComp a₁ p := by
      intro p d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro a₀ hinj₀ hmono₀ hd
        by_cases hcomp : IsComp a₀ p
        · exact ⟨a₀, hinj₀, rfl, hmono₀, fun _ _ _ ↦ rfl, hcomp⟩
        · dsimp [IsComp] at hcomp
          push Not at hcomp
          obtain ⟨j, hj, hgt⟩ := hcomp
          let δ : ℤ := (a₀ (σ p ⟨j + 1, hj⟩) p - a₀ (σ p ⟨j, by omega⟩) p) -
            (1 + (h - 1 : ℤ) * max (a₀ (σ p ⟨j, by omega⟩) p - a₀ (σ p ⟨0, h0_lt⟩) p)
              (a₀ (σ p ⟨k - 1, hkm1_lt⟩) p - a₀ (σ p ⟨j + 1, hj⟩) p))
          have hinner_toEucl (v : Fin n → ℤ) :
              ⟪EuclideanSpace.single p (1 : ℝ), toEucl v⟫_ℝ = (v p : ℝ) := by
            simp [toEucl, EuclideanSpace.inner_single_left]
          let b : Fin k → EuclideanSpace ℝ (Fin n) := fun i ↦ toEucl (a₀ (σ p i))
          have hδ_pos : 0 < δ := sub_pos.mpr hgt
          have heq_gap :
              ⟪EuclideanSpace.single p (1 : ℝ), b ⟨j + 1, hj⟩ - b ⟨j, by omega⟩⟫_ℝ =
                (1 : ℝ) + (δ : ℝ) + (h - 1 : ℝ) * max
                  ⟪EuclideanSpace.single p (1 : ℝ), b ⟨j, by omega⟩ - b ⟨0, by omega⟩⟫_ℝ
                  ⟪EuclideanSpace.single p (1 : ℝ), b ⟨k - 1, by omega⟩ - b ⟨j + 1, hj⟩⟫_ℝ := by
            simp only [b, inner_sub_right, hinner_toEucl]
            exact_mod_cast (show a₀ (σ p ⟨j + 1, hj⟩) p - a₀ (σ p ⟨j, by omega⟩) p =
                1 + δ + (h - 1 : ℤ) * max
                  (a₀ (σ p ⟨j, by omega⟩) p - a₀ (σ p ⟨0, h0_lt⟩) p)
                  (a₀ (σ p ⟨k - 1, hkm1_lt⟩) p - a₀ (σ p ⟨j + 1, hj⟩) p) by
              dsimp only [δ]; ring)
          obtain ⟨hb'_inj, _, hb'_mono, hnsmul_eucl, _, _⟩ := exists_compress_step_inner hh
            ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 p)
            (fun _ _ h12 ↦ (σ p).injective (hinj₀ (htoEucl_inj h12)))
            (fun _ _ hle ↦ by
              dsimp only [b]; rw [hinner_toEucl, hinner_toEucl]; exact_mod_cast hmono₀ p hle)
            hj zero_lt_one (Int.cast_pos.mpr hδ_pos) heq_gap
          let a' : Fin k → (Fin n → ℤ) := fun i q ↦
            if q = p then if ((σ p).symm i).1 ≤ j then a₀ i p else a₀ i p - δ else a₀ i q
          have hb'_eq : (fun ℓ : Fin k ↦
              if ℓ.1 ≤ j then b ℓ else b ℓ - (δ : ℝ) • EuclideanSpace.single p (1 : ℝ)) =
              fun ℓ ↦ toEucl (a' (σ p ℓ)) := by
            ext ℓ q
            simp only [b, toEucl, a', Equiv.symm_apply_apply]
            by_cases hqp : q = p <;> by_cases hℓ : ℓ.1 ≤ j <;>
              simp [hqp, hℓ, EuclideanSpace.single]
          have ha'_inj : Function.Injective a' := fun i₁ i₂ heq' ↦ (σ p).symm.injective (hb'_inj
            (calc _ = toEucl (a' (σ p ((σ p).symm i₁))) := congr_fun hb'_eq _
              _ = toEucl (a' i₁) := by rw [Equiv.apply_symm_apply]
              _ = toEucl (a' i₂) := congr_arg toEucl heq'
              _ = toEucl (a' (σ p ((σ p).symm i₂))) := by rw [Equiv.apply_symm_apply]
              _ = _ := (congr_fun hb'_eq _).symm))
          have ha'_mono : ∀ q : Fin n, Monotone fun i ↦ a' (σ q i) q := fun q i₁ i₂ hle ↦ by
            by_cases hqp : q = p
            · subst hqp
              have hb'_pt (ℓ : Fin k) :
                  (if ℓ.1 ≤ j then toEucl (a₀ (σ q ℓ)) else
                    toEucl (a₀ (σ q ℓ)) - (δ : ℝ) • EuclideanSpace.single q (1 : ℝ)) =
                  toEucl (a' (σ q ℓ)) := congr_fun hb'_eq ℓ
              have hle_r := hb'_mono hle
              dsimp only at hle_r
              rw [hb'_pt i₁, hb'_pt i₂, hinner_toEucl, hinner_toEucl] at hle_r
              exact Int.cast_le.mp hle_r
            · simpa [a', hqp] using hmono₀ q hle
          have hperm_img (f : Fin k → (Fin n → ℤ)) :
              Finset.univ.image f = Finset.univ.image (fun ℓ ↦ f (σ p ℓ)) := by
            ext v
            simp only [mem_image, mem_univ, true_and]
            exact ⟨fun ⟨i, hi⟩ ↦ ⟨(σ p).symm i, by simpa using hi⟩, fun ⟨ℓ, hℓ⟩ ↦ ⟨σ p ℓ, hℓ⟩⟩
          have hnsmul_int : #(h • Finset.univ.image a') = #(h • Finset.univ.image a₀) := by
            rw [hperm_img a', hperm_img a₀,
              ← Finset.card_image_of_injective _ htoEucl_inj,
              ← Finset.card_image_of_injective (h • (Finset.univ.image fun ℓ ↦ a₀ (σ p ℓ)))
                htoEucl_inj]
            rw [Finset.image_nsmul, Finset.image_nsmul]
            simp only [Finset.image_image, Function.comp_def, ← hb'_eq]
            exact hnsmul_eucl
          have hkm1 : ¬ k - 1 ≤ j := by omega
          have h1_nn : 0 ≤ a' (σ p ⟨k - 1, hkm1_lt⟩) p - a' (σ p ⟨0, h0_lt⟩) p :=
            sub_nonneg.mpr (ha'_mono p (Fin.mk_le_mk.mpr (by omega)))
          have hdiff_a' : a' (σ p ⟨k - 1, hkm1_lt⟩) p - a' (σ p ⟨0, h0_lt⟩) p =
              (a₀ (σ p ⟨k - 1, hkm1_lt⟩) p - a₀ (σ p ⟨0, h0_lt⟩) p) - δ := by
            simp only [a', Equiv.symm_apply_apply, hkm1, Nat.zero_le, ↓reduceIte]
            ring
          have hdiam_lt : (a' (σ p ⟨k - 1, hkm1_lt⟩) p - a' (σ p ⟨0, h0_lt⟩) p).toNat < d := by
            rw [hdiff_a'] at h1_nn ⊢
            omega
          obtain ⟨a₁, hinj₁, hns₁, hmono₁, hother₁, hcomp₁⟩ :=
            ih _ hdiam_lt a' ha'_inj ha'_mono le_rfl
          exact ⟨a₁, hinj₁, hns₁.trans hnsmul_int, hmono₁,
            fun q hqp i ↦ by rw [hother₁ q hqp i]; simp [a', hqp], hcomp₁⟩
    have aux : ∀ m : ℕ, m ≤ n →
        ∃ a' : Fin k → (Fin n → ℤ), Function.Injective a' ∧
          #(h • Finset.univ.image a') = #(h • A) ∧
          (∀ q : Fin n, Monotone fun i ↦ a' (σ q i) q) ∧
          ∀ p : Fin n, p.1 < m → IsComp a' p := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨a, hinj, by rw [himg], hmono, fun p hp ↦ absurd hp (Nat.not_lt_zero _)⟩
      | succ m ihm =>
        intro hm
        obtain ⟨a₀, hinj₀, hns₀, hmono₀, hcomp₀⟩ := ihm (by omega)
        let p : Fin n := ⟨m, hm⟩
        obtain ⟨a₁, hinj₁, hns₁, hmono₁, hother₁, hcomp₁⟩ :=
          compress_one_coord p _ a₀ hinj₀ hmono₀ le_rfl
        refine ⟨a₁, hinj₁, hns₁.trans hns₀, hmono₁, fun q hqm j hj ↦ ?_⟩
        by_cases hqp : q = p
        · subst hqp; exact hcomp₁ j hj
        · have hq_lt : q.1 < m := by
            have : q.1 ≠ m := fun hqm' ↦ hqp (Fin.ext hqm')
            omega
          simpa only [hother₁ q hqp] using hcomp₀ q hq_lt j hj
    obtain ⟨a', hinj', hns', hmono', hcomp'⟩ := aux n le_rfl
    exact ⟨a', hinj', hns', hmono', fun p j hj ↦ hcomp' p p.2 j hj⟩
  · exact ⟨a, hinj, by rw [himg], hmono, fun p j hj ↦ by omega⟩

/-- Coordinatewise lattice compression for finite subsets `A ⊆ Fin n → ℤ` (`1 ≤ h`),
constructing the sorting permutations `σ` and the compressed lattice set `A'`. -/
theorem exists_compressed_lattice_set {n k h : ℕ} (hh : 1 ≤ h)
    (A : Finset (Fin n → ℤ)) (hA : #A = k) :
    ∃ (a : Fin k → (Fin n → ℤ)) (σ : Fin n → Equiv.Perm (Fin k)),
      Function.Injective a ∧ Finset.univ.image a = A ∧
      (∀ p : Fin n, Monotone fun i ↦ a (σ p i) p) ∧
      ∃ (A' : Finset (Fin n → ℤ)) (a' : Fin k → (Fin n → ℤ)),
        Function.Injective a' ∧ Finset.univ.image a' = A' ∧ #A' = k ∧
        #(h • A') = #(h • A) ∧
        (∀ p : Fin n, Monotone fun i ↦ a' (σ p i) p) ∧
        ∀ (p : Fin n) (j : ℕ) (hj : j + 1 < k),
          a' (σ p ⟨j + 1, hj⟩) p - a' (σ p ⟨j, by omega⟩) p ≤
            1 + (h - 1 : ℤ) * max
              (a' (σ p ⟨j, by omega⟩) p - a' (σ p ⟨0, by omega⟩) p)
              (a' (σ p ⟨k - 1, by omega⟩) p - a' (σ p ⟨j + 1, hj⟩) p) := by
  let e : A ≃ Fin k := A.equivFinOfCardEq hA
  let a : Fin k → (Fin n → ℤ) := fun i ↦ (e.symm i : Fin n → ℤ)
  have hinj : Function.Injective a := Subtype.val_injective.comp e.symm.injective
  have ha_img : Finset.univ.image a = A := by
    ext x
    simp only [mem_image, mem_univ, true_and, a]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2,
      fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
  let σ : Fin n → Equiv.Perm (Fin k) := fun p ↦ Tuple.sort fun i : Fin k ↦ a i p
  have hmono : ∀ p : Fin n, Monotone fun i ↦ a (σ p i) p := fun p ↦
    Tuple.monotone_sort fun i : Fin k ↦ a i p
  obtain ⟨a', hinj', hns', hmono', hcomp'⟩ :=
    exists_compressed_pi_int hh hinj ha_img σ hmono
  refine ⟨a, σ, hinj, ha_img, hmono, Finset.univ.image a', a', hinj', rfl,
    by rw [Finset.card_image_of_injective _ hinj', Finset.card_fin], hns', hmono', hcomp'⟩

/-- Canonical `EuclideanSpace ℝ (Fin n)` inner-product lattice compression theorem (`1 ≤ h`):
every `k`-element lattice subset `A ⊆ Fin n → ℤ` admits coordinate sorting permutations `σ` and a
`k`-element compressed lattice set `A'` with `#(h • A') = #(h • A)` satisfying the standard-basis
gap bounds. -/
theorem exists_compressed_euclideanSpace_lattice {n k h : ℕ} (hh : 1 ≤ h)
    (A : Finset (Fin n → ℤ)) (hA : #A = k) :
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun p ↦ EuclideanSpace.single p (1 : ℝ)
    let toE : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) :=
      fun v ↦ WithLp.toLp 2 (fun i ↦ (v i : ℝ))
    ∃ (a : Fin k → (Fin n → ℤ)) (σ : Fin n → Equiv.Perm (Fin k)),
      Function.Injective a ∧ Finset.univ.image a = A ∧
      (∀ p : Fin n, Monotone fun i ↦ ⟪e p, toE (a (σ p i))⟫_ℝ) ∧
      ∃ (A' : Finset (Fin n → ℤ)) (a' : Fin k → (Fin n → ℤ)),
        Function.Injective a' ∧ Finset.univ.image a' = A' ∧ #A' = k ∧
        #(h • A') = #(h • A) ∧
        (∀ p : Fin n, Monotone fun i ↦ ⟪e p, toE (a' (σ p i))⟫_ℝ) ∧
        ∀ (p : Fin n) (j : ℕ) (hj : j + 1 < k),
          ⟪e p, toE (a' (σ p ⟨j + 1, hj⟩)) - toE (a' (σ p ⟨j, by omega⟩))⟫_ℝ ≤
            1 + (h - 1 : ℝ) * max
              ⟪e p, toE (a' (σ p ⟨j, by omega⟩)) - toE (a' (σ p ⟨0, by omega⟩))⟫_ℝ
              ⟪e p, toE (a' (σ p ⟨k - 1, by omega⟩)) - toE (a' (σ p ⟨j + 1, hj⟩))⟫_ℝ := by
  intro e toE
  have hinner (p : Fin n) (v : Fin n → ℤ) : ⟪e p, toE v⟫_ℝ = (v p : ℝ) := by
    simp [e, toE, EuclideanSpace.inner_single_left]
  obtain ⟨a, σ, hinj, ha_img, hmono, A', a', hinj', ha'_img, hA', hns', hmono', hcomp'⟩ :=
    exists_compressed_lattice_set hh A hA
  refine ⟨a, σ, hinj, ha_img, fun p i₁ i₂ hle ↦ ?_, A', a', hinj', ha'_img, hA', hns',
    fun p i₁ i₂ hle ↦ ?_, fun p j hj ↦ ?_⟩
  · simp only [hinner]
    exact Int.cast_le.mpr (hmono p hle)
  · simp only [hinner]
    exact Int.cast_le.mpr (hmono' p hle)
  · simp only [inner_sub_right, hinner]
    exact_mod_cast hcomp' p j hj

/-- Coordinatewise lattice compression in `EuclideanSpace ℝ (Fin n)` (`1 ≤ h`) for any given
injective enumeration `a` of `A` and any coordinate-sorting permutations `σ`: there exists a
`k`-element compressed lattice set `A'` with `#(h • A') = #(h • A)` satisfying the standard-basis
gap bounds with respect to the same permutations `σ`. -/
theorem exists_compressed_euclideanSpace_lattice_of_perm {n k h : ℕ} (hh : 1 ≤ h)
    (A : Finset (Fin n → ℤ)) :
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun p ↦ EuclideanSpace.single p (1 : ℝ)
    let toE : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) :=
      fun v ↦ WithLp.toLp 2 (fun i ↦ (v i : ℝ))
    ∀ {a : Fin k → (Fin n → ℤ)}, Function.Injective a → Finset.univ.image a = A →
      ∀ (σ : Fin n → Equiv.Perm (Fin k)),
      (∀ p : Fin n, Monotone fun i ↦ ⟪e p, toE (a (σ p i))⟫_ℝ) →
      ∃ (A' : Finset (Fin n → ℤ)) (a' : Fin k → (Fin n → ℤ)),
        Function.Injective a' ∧ Finset.univ.image a' = A' ∧ #A' = k ∧
        #(h • A') = #(h • A) ∧
        (∀ p : Fin n, Monotone fun i ↦ ⟪e p, toE (a' (σ p i))⟫_ℝ) ∧
        ∀ (p : Fin n) (j : ℕ) (hj : j + 1 < k),
          ⟪e p, toE (a' (σ p ⟨j + 1, hj⟩)) - toE (a' (σ p ⟨j, by omega⟩))⟫_ℝ ≤
            1 + (h - 1 : ℝ) * max
              ⟪e p, toE (a' (σ p ⟨j, by omega⟩)) - toE (a' (σ p ⟨0, by omega⟩))⟫_ℝ
              ⟪e p, toE (a' (σ p ⟨k - 1, by omega⟩)) - toE (a' (σ p ⟨j + 1, hj⟩))⟫_ℝ := by
  intro e toE a hinj ha_img σ hmono
  have hinner (p : Fin n) (v : Fin n → ℤ) : ⟪e p, toE v⟫_ℝ = (v p : ℝ) := by
    simp [e, toE, EuclideanSpace.inner_single_left]
  have hmono_int : ∀ p : Fin n, Monotone fun i ↦ a (σ p i) p := fun p i₁ i₂ hle ↦ by
    have hle_r := hmono p hle
    simp only [hinner] at hle_r
    exact Int.cast_le.mp hle_r
  obtain ⟨a', hinj', hns', hmono', hcomp'⟩ :=
    exists_compressed_pi_int hh hinj ha_img σ hmono_int
  refine ⟨Finset.univ.image a', a', hinj', rfl,
    by rw [Finset.card_image_of_injective _ hinj', Finset.card_fin], hns',
    fun p i₁ i₂ hle ↦ ?_, fun p j hj ↦ ?_⟩
  · simp only [hinner]
    exact Int.cast_le.mpr (hmono' p hle)
  · simp only [inner_sub_right, hinner]
    exact_mod_cast hcomp' p j hj

/-- Sharpness of `1 ≤ h` in `exists_compressed_lattice_set`: at `h = 0`, `n = 1`, `k = 3`,
the set `A = {fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 10}` has `#A = 3`, yet no `3`-element subset `A'`
with a monotone enumeration satisfies the `0`-fold compressed inequality. -/
theorem not_compressed_lattice_zero_left :
    let A : Finset (Fin 1 → ℤ) := {fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 10}
    #A = 3 ∧
      ¬ ∃ (A' : Finset (Fin 1 → ℤ)) (a' : Fin 3 → (Fin 1 → ℤ))
          (σ : Fin 1 → Equiv.Perm (Fin 3)),
        Finset.univ.image a' = A' ∧ #A' = 3 ∧
        (∀ p : Fin 1, Monotone fun i ↦ a' (σ p i) p) ∧
        ∀ (p : Fin 1) (j : ℕ) (hj : j + 1 < 3),
          a' (σ p ⟨j + 1, hj⟩) p - a' (σ p ⟨j, by omega⟩) p ≤
            1 + ((0 : ℕ) - 1 : ℤ) * max
              (a' (σ p ⟨j, by omega⟩) p - a' (σ p ⟨0, by omega⟩) p)
              (a' (σ p ⟨3 - 1, by omega⟩) p - a' (σ p ⟨j + 1, hj⟩) p) := by
  intro A
  refine ⟨by decide, ?_⟩
  rintro ⟨A', a', σ, ha'_img, hA', hmono', hcomp'⟩
  have hcard_eq : #(Finset.univ.image a') = #(Finset.univ : Finset (Fin 3)) := by
    rw [ha'_img, hA', Finset.card_fin]
  have hinj : Function.Injective a' := fun x y hxy ↦
    Finset.injOn_of_card_image_eq hcard_eq (mem_univ x) (mem_univ y) hxy
  let b : Fin 3 → ℤ := fun i ↦ a' (σ 0 i) 0
  have hb_inj : Function.Injective b := fun x y hxy ↦ by
    apply (σ 0).injective
    apply hinj
    ext p
    rw [Fin.eq_zero p]
    exact hxy
  have h01 : b 0 < b 1 :=
    lt_of_le_of_ne (hmono' 0 (by decide : (0 : Fin 3) ≤ 1)) fun h ↦
      (by decide : (0 : Fin 3) ≠ 1) (hb_inj h)
  have h12 : b 1 < b 2 :=
    lt_of_le_of_ne (hmono' 0 (by decide : (1 : Fin 3) ≤ 2)) fun h ↦
      (by decide : (1 : Fin 3) ≠ 2) (hb_inj h)
  have hgap0 := hcomp' 0 0 (by omega)
  change b 1 - b 0 ≤ 1 + ((0 : ℕ) - 1 : ℤ) * max (b 0 - b 0) (b 2 - b 1) at hgap0
  norm_num at hgap0
  have hmax : 1 ≤ max (0 : ℤ) (b 2 - b 1) := le_max_of_le_right (by omega)
  omega

/-- Joint intended-domain non-vacuity witness in `Fin 2 → ℤ` and `EuclideanSpace ℝ (Fin 2)`:
for `A = {![0, 0], ![1, 0], ![0, 2], ![5, 6]}` (`k = 4`, `h = 2`) and unit vector
`u = EuclideanSpace.single 0 1`, all hypotheses of `compress_euclideanSpace_step` hold jointly at
`j = 2` with `α = 1` and `δ = 2`, producing the compressed lattice set
`{![0, 0], ![0, 2], ![1, 0], ![3, 6]}` with `#(2 • A') = #(2 • A) = 10` and directional diameter
reduced from `5` to `3`. -/
theorem compression_euclidean_lattice_witness :
    let v₀ : Fin 2 → ℤ := ![0, 0]
    let v₁ : Fin 2 → ℤ := ![0, 2]
    let v₂ : Fin 2 → ℤ := ![1, 0]
    let v₃ : Fin 2 → ℤ := ![5, 6]
    let A : Finset (Fin 2 → ℤ) := {v₀, v₂, v₁, v₃}
    let A_lat' : Finset (Fin 2 → ℤ) := {v₀, v₁, v₂, ![3, 6]}
    let toE : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2) :=
      fun v ↦ WithLp.toLp 2 (fun i ↦ (v i : ℝ))
    let A_E : Finset (EuclideanSpace ℝ (Fin 2)) := A.image toE
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let a : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ toE (match i with | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃)
    #A = 4 ∧ #A_E = 4 ∧ ‖u‖ = 1 ∧ Finset.univ.image a = A_E ∧
      (Monotone fun i ↦ ⟪u, a i⟫_ℝ) ∧
      ⟪u, a ⟨2 + 1, by omega⟩ - a ⟨2, by omega⟩⟫_ℝ = 1 + 2 + (2 - 1 : ℝ) * max
        ⟪u, a ⟨2, by omega⟩ - a ⟨0, by omega⟩⟫_ℝ
        ⟪u, a ⟨4 - 1, by omega⟩ - a ⟨2 + 1, by omega⟩⟫_ℝ ∧
      dirDiam u A_E = 5 ∧ #A_lat' = 4 ∧ #(2 • A) = 10 ∧ #(2 • A_lat') = 10 ∧
      dirDiam u (A_lat'.image toE) = 3 ∧
      ∃ A' : Finset (EuclideanSpace ℝ (Fin 2)),
        #A' = 4 ∧ #(2 • A') = #(2 • A_E) ∧ dirDiam u A' = dirDiam u A_E - 2 := by
  intro v₀ v₁ v₂ v₃ A A_lat' toE A_E u a
  have htoE_inj : Function.Injective toE := fun _ _ huv ↦ funext fun i ↦
    Int.cast_injective (congr_fun (congr_arg WithLp.ofLp huv) i)
  have hA_card : #A = 4 := by decide
  have hAE_card : #A_E = 4 := by
    rw [Finset.card_image_of_injective _ htoE_inj, hA_card]
  have hu : ‖u‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have ha_img : Finset.univ.image a = A_E := by
    ext x
    simp only [A_E, A, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨v₀, Or.inl rfl, rfl⟩
      · exact ⟨v₁, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨v₂, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨v₃, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    · rintro ⟨v, rfl | rfl | rfl | rfl, rfl⟩
      exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]
  have hinner (v : Fin 2 → ℤ) : ⟪u, toE v⟫_ℝ = (v 0 : ℝ) := by
    simp [u, toE, EuclideanSpace.inner_single_left]
  have hmono : Monotone fun i ↦ ⟪u, a i⟫_ℝ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [a, hinner] <;>
      first | exact absurd hij (by decide) | (dsimp [v₀, v₁, v₂, v₃]; norm_num)
  have hgap : ⟪u, a ⟨2 + 1, by omega⟩ - a ⟨2, by omega⟩⟫_ℝ = 1 + 2 + (2 - 1 : ℝ) * max
      ⟪u, a ⟨2, by omega⟩ - a ⟨0, by omega⟩⟫_ℝ
      ⟪u, a ⟨4 - 1, by omega⟩ - a ⟨2 + 1, by omega⟩⟫_ℝ := by
    simp only [a, inner_sub_right, hinner]
    norm_num [v₀, v₂, v₃]
  have hdiamA : dirDiam u A_E = 5 := by
    rw [← ha_img, dirDiam_eq_sub_of_monotone (by omega) u hmono]
    simp only [a, hinner]
    norm_num [v₀, v₃]
  obtain ⟨_, A', _, _, hA', _, hns', _, hdiam'⟩ :=
    compress_inner_step (by omega : 2 ≤ 2) A_E hAE_card hu ha_img hmono (j := 2) (by omega)
      zero_lt_one (by norm_num : (0 : ℝ) < 2) hgap
  let a' : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ toE (match i with | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => ![3, 6])
  have ha'_img : Finset.univ.image a' = A_lat'.image toE := by
    ext x
    simp only [A_lat', mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨v₀, Or.inl rfl, rfl⟩
      · exact ⟨v₁, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨v₂, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨![3, 6], Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    · rintro ⟨v, rfl | rfl | rfl | rfl, rfl⟩
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hmono' : Monotone fun i ↦ ⟪u, a' i⟫_ℝ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [a', hinner] <;>
      first | exact absurd hij (by decide) | (dsimp [v₀, v₁, v₂]; norm_num)
  have hdiamA' : dirDiam u (A_lat'.image toE) = 3 := by
    rw [← ha'_img, dirDiam_eq_sub_of_monotone (by omega) u hmono']
    simp only [a', hinner]
    norm_num [v₀]
  exact ⟨hA_card, hAE_card, hu, ha_img, hmono, hgap, hdiamA, by decide, by decide, by decide,
    hdiamA', A', hA', hns', hdiam'⟩

end EuclideanCompression

end Papers.arxiv_2505_20998
