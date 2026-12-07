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

public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2505_20998.BasicProperties

import PaperLib.Combinatorics.Additive.SumsetRace
import PaperLib.Combinatorics.Additive.SumsetSize.InnerSlab
import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
# Section 2 Integer Sumset Compression Theorems (`arXiv:2505.20998v2`)

Formalization of Section 2 of Melvyn B. Nathanson, *Compression and complexity for sumset sizes
in additive number theory* (`arXiv:2505.20998v2`, `Compression_of_sumsets.tex`, lines 359–684),
proving all one-dimensional integer compression theorems directly in `ℤ`:
gap-closing compression (`compression:theorem:Delta-1`), top-element compression
(`compression:theorem:Delta-ak`), existence of compressed finite integer sets
(`compression:theorem:Delta`), the repaired short-form exponential bound
(`compression:theorem:ShortForm`), compiling disproofs for the two statement discrepancies in
Section 2, and the seven-element worked example `{0, 2, 7, 11, 70, 85, 91}`.

## Main declarations

* `Papers.arxiv_2505_20998.disproof_unique_compression_index_one_left`: counterexample at
  `h = 1`, `A = {0, 2, 4}`.
* `Papers.arxiv_2505_20998.unique_compression_index_delta_one`: repaired uniqueness of the
  compression index for `2 ≤ h`.
* `Papers.arxiv_2505_20998.compress_delta_one_int`: gap-closing compression step preserving
  `#(h • A)` and reducing `Metric.diam` by `δ`.
* `Papers.arxiv_2505_20998.compress_top_int`: top-element compression replacing `a_{k-1}` by
  `1 + h * a_{k-2}`.
* `Papers.arxiv_2505_20998.exists_compressed_int_of_pos`: existence of a fully compressed
  `k`-element integer set.
* `Papers.arxiv_2505_20998.disproof_shortForm_of_lt_h`: counterexample to the verbatim
  `j + 1 < h` short-form hypothesis.
* `Papers.arxiv_2505_20998.shortForm_int_repaired`: repaired short-form bound assuming the
  compression inequality for all `j + 1 < k`.
* `Papers.arxiv_2505_20998.compression_example_seven_int`: worked 7-element example
  `{0, 2, 7, 11, 70, 85, 91}` compressing to `{0, 2, 7, 11, 54, 69, 75}`.
* `Papers.arxiv_2505_20998.compress_top_int_witness`: concrete non-degenerate witness for
  `compress_top_int` on `{0, 1, 3, 20, 200}` at `k = 5`, `h = 4`, compressing to
  `{0, 1, 3, 20, 81}` with `#(4 • A') = #(4 • A) = 65` and diameter decreasing from `200` to `81`.

## Source correspondence

* `Compression_of_sumsets.tex`:
  - `\label{compression:theorem:Delta-1}` (lines 369–398):
    `disproof_unique_compression_index_one_left`, `unique_compression_index_delta_one`,
    `compress_delta_one_int`.
  - `\label{compression:theorem:Delta-ak}` (lines 544–564 & line 297): `compress_top_int`,
    `compress_top_int_witness`.
  - `\label{compression:theorem:Delta}` (lines 568–589): `exists_compressed_int_of_pos`.
  - `\label{compression:theorem:ShortForm}` (lines 594–609):
    `disproof_shortForm_of_lt_h`, `shortForm_int_repaired`.
  - Lines 653–683: `compression_example_seven_int`.

## Formalization notes

1. In `\label{compression:theorem:Delta-1}` (lines 369–398), uniqueness of `j` requires `2 ≤ h`
   (fails at `h = 1` for `{0, 2, 4}`, witnessed by `disproof_unique_compression_index_one_left`;
   repaired in `unique_compression_index_delta_one`).
2. In `\label{compression:theorem:ShortForm}` (line 600), the condition `j ∈ [1, h - 1]`
   (`j + 1 < h`) is a typo for `j ∈ [1, k - 1]` (`j + 1 < k`) (refuted by
   `disproof_shortForm_of_lt_h`; repaired in `shortForm_int_repaired`).
See `Papers/arxiv_2505_20998/README.md` (`## Formalization Notes`) for details.
-/

public section

namespace Papers.arxiv_2505_20998

open Finset
open scoped Pointwise

section SectionTwoCompression

private lemma orderEmbOfFin_eq_of_strictMono {k : ℕ} {A : Finset ℤ} (hA : #A = k)
    {f : Fin k → ℤ} (hf : StrictMono f) (himg : Finset.univ.image f = A) :
    ∀ i : Fin k, A.orderEmbOfFin hA i = f i := fun i ↦
  (congr_fun (orderEmbOfFin_unique hA
    (fun j ↦ by rw [← himg]; exact mem_image_of_mem _ (mem_univ j)) hf) i).symm

/-- Disproof of the verbatim `1 ≤ h` uniqueness claim in integer compression: at `k = 3`, `h = 1`,
and `A = {0, 2, 4}`, both `j = 0` and `j = 1` with `δ = 1` satisfy the gap condition, yet
`0 ≠ 1`. -/
theorem disproof_unique_compression_index_one_left :
    ¬ (∀ (k h : ℕ), 3 ≤ k → 1 ≤ h → ∀ (A : Finset ℤ) (hA : #A = k)
      (j₁ j₂ : ℕ) (hj₁ : j₁ + 1 < k) (hj₂ : j₂ + 1 < k) (δ₁ δ₂ : ℤ),
      0 < δ₁ → 0 < δ₂ →
      A.orderEmbOfFin hA ⟨j₁ + 1, hj₁⟩ - A.orderEmbOfFin hA ⟨j₁, by omega⟩ = 1 + δ₁ +
        (h - 1 : ℤ) * max (A.orderEmbOfFin hA ⟨j₁, by omega⟩ - A.orderEmbOfFin hA ⟨0, by omega⟩)
          (A.orderEmbOfFin hA ⟨k - 1, by omega⟩ - A.orderEmbOfFin hA ⟨j₁ + 1, hj₁⟩) →
      A.orderEmbOfFin hA ⟨j₂ + 1, hj₂⟩ - A.orderEmbOfFin hA ⟨j₂, by omega⟩ = 1 + δ₂ +
        (h - 1 : ℤ) * max (A.orderEmbOfFin hA ⟨j₂, by omega⟩ - A.orderEmbOfFin hA ⟨0, by omega⟩)
          (A.orderEmbOfFin hA ⟨k - 1, by omega⟩ - A.orderEmbOfFin hA ⟨j₂ + 1, hj₂⟩) →
      j₁ = j₂) := by
  intro H
  let A : Finset ℤ := {0, 2, 4}
  have hA : #A = 3 := by decide
  have hvec : ∀ i : Fin 3, A.orderEmbOfFin hA i = (![0, 2, 4] : Fin 3 → ℤ) i :=
    orderEmbOfFin_eq_of_strictMono hA (by decide) (by decide)
  have h0 : A.orderEmbOfFin hA ⟨1, by omega⟩ - A.orderEmbOfFin hA ⟨0, by omega⟩ =
      1 + 1 + ((1 : ℕ) - 1 : ℤ) * max
        (A.orderEmbOfFin hA ⟨0, by omega⟩ - A.orderEmbOfFin hA ⟨0, by omega⟩)
        (A.orderEmbOfFin hA ⟨2, by omega⟩ - A.orderEmbOfFin hA ⟨1, by omega⟩) := by
    simp [hvec]
  have h1 : A.orderEmbOfFin hA ⟨2, by omega⟩ - A.orderEmbOfFin hA ⟨1, by omega⟩ =
      1 + 1 + ((1 : ℕ) - 1 : ℤ) * max
        (A.orderEmbOfFin hA ⟨1, by omega⟩ - A.orderEmbOfFin hA ⟨0, by omega⟩)
        (A.orderEmbOfFin hA ⟨2, by omega⟩ - A.orderEmbOfFin hA ⟨2, by omega⟩) := by
    simp [hvec]
  have hne := H 3 1 (by omega) (by omega) A hA 0 1 (by omega) (by omega) 1 1
    zero_lt_one zero_lt_one h0 h1
  omega

/-- Repaired uniqueness of the large-gap compression index for a finite integer set (`2 ≤ h`). -/
theorem unique_compression_index_delta_one {k h : ℕ} (hh : 2 ≤ h) {A : Finset ℤ} (hA : #A = k)
    {j₁ j₂ : ℕ} (hj₁ : j₁ + 1 < k) (hj₂ : j₂ + 1 < k) {δ₁ δ₂ : ℤ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (heq₁ : A.orderEmbOfFin hA ⟨j₁ + 1, hj₁⟩ - A.orderEmbOfFin hA ⟨j₁, by omega⟩ = 1 + δ₁ +
      (h - 1 : ℤ) * max (A.orderEmbOfFin hA ⟨j₁, by omega⟩ - A.orderEmbOfFin hA ⟨0, by omega⟩)
        (A.orderEmbOfFin hA ⟨k - 1, by omega⟩ - A.orderEmbOfFin hA ⟨j₁ + 1, hj₁⟩))
    (heq₂ : A.orderEmbOfFin hA ⟨j₂ + 1, hj₂⟩ - A.orderEmbOfFin hA ⟨j₂, by omega⟩ = 1 + δ₂ +
      (h - 1 : ℤ) * max (A.orderEmbOfFin hA ⟨j₂, by omega⟩ - A.orderEmbOfFin hA ⟨0, by omega⟩)
        (A.orderEmbOfFin hA ⟨k - 1, by omega⟩ - A.orderEmbOfFin hA ⟨j₂ + 1, hj₂⟩)) :
    j₁ = j₂ := by
  wlog hlt : j₁ < j₂ generalizing j₁ j₂ δ₁ δ₂
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    exacts [rfl, (this hj₂ hj₁ hδ₂ hδ₁ heq₂ heq₁ hgt).symm]
  let a := A.orderEmbOfFin hA
  have hh1 : (1 : ℤ) ≤ (h : ℤ) - 1 := by omega
  set x₁ := a ⟨j₁ + 1, hj₁⟩ - a ⟨j₁, by omega⟩
  set x₂ := a ⟨j₂ + 1, hj₂⟩ - a ⟨j₂, by omega⟩
  set y₁ := a ⟨k - 1, by omega⟩ - a ⟨j₁ + 1, hj₁⟩
  set y₂ := a ⟨j₂, by omega⟩ - a ⟨0, by omega⟩
  have h1 : (h - 1 : ℤ) * y₁ < x₁ := by
    have := le_max_right (a ⟨j₁, by omega⟩ - a ⟨0, by omega⟩) y₁
    nlinarith
  have h3 : (h - 1 : ℤ) * y₂ < x₂ := by
    have := le_max_left y₂ (a ⟨k - 1, by omega⟩ - a ⟨j₂ + 1, hj₂⟩)
    nlinarith
  have hm1 : y₁ ≤ (h - 1 : ℤ) * y₁ := le_mul_of_one_le_left
    (sub_nonneg.mpr (a.monotone (Fin.mk_le_mk.mpr (show j₁ + 1 ≤ k - 1 by omega)))) hh1
  have hm2 : y₂ ≤ (h - 1 : ℤ) * y₂ := le_mul_of_one_le_left
    (sub_nonneg.mpr (a.monotone (Fin.mk_le_mk.mpr (show 0 ≤ j₂ by omega)))) hh1
  linarith [a.monotone (Fin.mk_le_mk.mpr (by omega) : (⟨j₁ + 1, hj₁⟩ : Fin k) ≤ ⟨j₂, by omega⟩),
    a.monotone (Fin.mk_le_mk.mpr (by omega) : (⟨j₂ + 1, hj₂⟩ : Fin k) ≤ ⟨k - 1, by omega⟩),
    a.monotone (Fin.mk_le_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin k) ≤ ⟨j₁, by omega⟩)]

/-- One-dimensional gap-closing compression step for `1 ≤ h` and `j + 1 < k`, closing the `j`-th
gap to exact compression equality while preserving `#(h • A)` and shrinking `Metric.diam` by `δ`. -/
theorem compress_delta_one_int {k h : ℕ} (hh : 1 ≤ h) {A : Finset ℤ} (hA : #A = k)
    {j : ℕ} (hj : j + 1 < k) {δ : ℤ} (hδ : 0 < δ)
    (heq : A.orderEmbOfFin hA ⟨j + 1, hj⟩ - A.orderEmbOfFin hA ⟨j, by omega⟩ = 1 + δ +
      (h - 1 : ℤ) * max (A.orderEmbOfFin hA ⟨j, by omega⟩ - A.orderEmbOfFin hA ⟨0, by omega⟩)
        (A.orderEmbOfFin hA ⟨k - 1, by omega⟩ - A.orderEmbOfFin hA ⟨j + 1, hj⟩)) :
    let a := A.orderEmbOfFin hA
    let a' : Fin k → ℤ := fun ℓ ↦ if ℓ.1 ≤ j then a ℓ else a ℓ - δ
    let A' : Finset ℤ := Finset.univ.image a'
    StrictMono a' ∧ ∃ hA' : #A' = k, #(h • A') = #(h • A) ∧ A'.orderEmbOfFin hA' = a' ∧
      a' ⟨j + 1, hj⟩ - a' ⟨j, by omega⟩ = 1 + (h - 1 : ℤ) * max
        (a' ⟨j, by omega⟩ - a' ⟨0, by omega⟩) (a' ⟨k - 1, by omega⟩ - a' ⟨j + 1, hj⟩) ∧
      Metric.diam ((A'.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) =
        Metric.diam ((A.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) - (δ : ℝ) ∧
      Metric.diam ((A'.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) ≤
        Metric.diam ((A.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) - 1 := by
  intro a a' A'
  have hj_lt : j < k := by omega
  have h0_lt : 0 < k := by omega
  have hkm1_lt : k - 1 < k := by omega
  have hmax_nn : 0 ≤ max (a ⟨j, hj_lt⟩ - a ⟨0, h0_lt⟩) (a ⟨k - 1, hkm1_lt⟩ - a ⟨j + 1, hj⟩) :=
    le_max_of_le_left (sub_nonneg.mpr (a.monotone
      (Fin.mk_le_mk.mpr (Nat.zero_le j) : (⟨0, h0_lt⟩ : Fin k) ≤ ⟨j, hj_lt⟩)))
  have ha'_mono : StrictMono a' := fun ℓ₁ ℓ₂ hlt ↦ by
    dsimp [a']
    split_ifs with h1 h2 h2
    · exact a.strictMono hlt
    · have hnn := mul_nonneg (by omega : (0 : ℤ) ≤ h - 1) hmax_nn
      linarith [a.monotone (Fin.mk_le_mk.mpr h1 : ℓ₁ ≤ ⟨j, hj_lt⟩),
        a.monotone (Fin.mk_le_mk.mpr (by omega) : (⟨j + 1, hj⟩ : Fin k) ≤ ℓ₂), heq]
    · omega
    · exact sub_lt_sub_right (a.strictMono hlt) δ
  have hA' : #A' = k := by rw [Finset.card_image_of_injective _ ha'_mono.injective, Finset.card_fin]
  let B := (Finset.univ.filter fun ℓ : Fin k ↦ ℓ.1 ≤ j).image a
  let C := (Finset.univ.filter fun ℓ : Fin k ↦ j < ℓ.1).image a
  have hA_eq : A = B ∪ C := by
    rw [← image_orderEmbOfFin_univ A hA]
    ext x
    simp only [a, B, C, mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨ℓ, rfl⟩
      by_cases h1 : ℓ.1 ≤ j
      exacts [Or.inl ⟨ℓ, h1, rfl⟩, Or.inr ⟨ℓ, by omega, rfl⟩]
    · rintro (⟨ℓ, _, rfl⟩ | ⟨ℓ, _, rfl⟩) <;> exact ⟨ℓ, rfl⟩
  have hA'_eq : A' = B ∪ ((-δ) +ᵥ C) := by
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
  have hns : #(h • A') = #(h • A) := by
    rw [hA'_eq, hA_eq]
    refine card_nsmul_union_vadd_eq_of_slab (AddMonoidHom.id ℤ)
      (fun x hx ↦ by
        obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hx
        exact ⟨a.monotone (Fin.mk_le_mk.mpr (Nat.zero_le ℓ.1) : (⟨0, h0_lt⟩ : Fin k) ≤ ℓ),
          a.monotone (Fin.mk_le_mk.mpr (mem_filter.mp hℓ).2 : ℓ ≤ ⟨j, hj_lt⟩)⟩)
      (fun x hx ↦ by
        obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hx
        have := (mem_filter.mp hℓ).2
        exact ⟨a.monotone (Fin.mk_le_mk.mpr (by omega) : (⟨j + 1, hj⟩ : Fin k) ≤ ℓ),
          a.monotone (Fin.mk_le_mk.mpr (by omega) : ℓ ≤ ⟨k - 1, hkm1_lt⟩)⟩)
      (a.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j) : (⟨0, h0_lt⟩ : Fin k) ≤ ⟨j, hj_lt⟩))
      (a.monotone (Fin.mk_le_mk.mpr (by omega) : (⟨j + 1, hj⟩ : Fin k) ≤ ⟨k - 1, hkm1_lt⟩))
      hδ.le rfl fun i hi ↦ ?_
    simp only [nsmul_eq_mul]
    set m := max (a ⟨j, hj_lt⟩ - a ⟨0, h0_lt⟩) (a ⟨k - 1, hkm1_lt⟩ - a ⟨j + 1, hj⟩)
    have hsum_cast : ((h - 1 - i : ℕ) : ℤ) + (i : ℤ) = (h : ℤ) - 1 := by omega
    have hm1 := mul_le_mul_of_nonneg_left (le_max_left (a ⟨j, hj_lt⟩ - a ⟨0, h0_lt⟩)
      (a ⟨k - 1, hkm1_lt⟩ - a ⟨j + 1, hj⟩)) (Nat.cast_nonneg (h - 1 - i))
    have hm2 := mul_le_mul_of_nonneg_left (le_max_right (a ⟨j, hj_lt⟩ - a ⟨0, h0_lt⟩)
      (a ⟨k - 1, hkm1_lt⟩ - a ⟨j + 1, hj⟩)) (Nat.cast_nonneg i)
    have hlin : ((h - 1 - i : ℕ) : ℤ) * m + (i : ℤ) * m = ((h : ℤ) - 1) * m := by
      rw [← add_mul, hsum_cast]
    linarith
  have hord' : A'.orderEmbOfFin hA' = a' :=
    funext fun i ↦ congr_fun (orderEmbOfFin_unique hA'
      (fun m ↦ mem_image_of_mem _ (mem_univ m)) ha'_mono).symm i
  have hnj1 : ¬ j + 1 ≤ j := by omega
  have hnk1 : ¬ k - 1 ≤ j := by omega
  have hgap' : a' ⟨j + 1, hj⟩ - a' ⟨j, by omega⟩ = 1 + (h - 1 : ℤ) * max
      (a' ⟨j, by omega⟩ - a' ⟨0, by omega⟩) (a' ⟨k - 1, by omega⟩ - a' ⟨j + 1, hj⟩) := by
    dsimp [a']
    simp only [hnj1, hnk1, show j ≤ j by omega, ↓reduceIte, sub_sub_sub_cancel_right]
    linarith [heq]
  have hdiam_int : a' ⟨k - 1, by omega⟩ - a' ⟨0, by omega⟩ =
      (a ⟨k - 1, by omega⟩ - a ⟨0, by omega⟩) - δ := by
    dsimp [a']
    simp only [hnk1, ↓reduceIte]
    ring
  have hk1 : 1 ≤ k := by omega
  have hdiam_eq :
      Metric.diam ((A'.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) =
        Metric.diam ((A.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) - (δ : ℝ) := by
    rw [diam_image_intCast_of_card_eq hk1 hA', diam_image_intCast_of_card_eq hk1 hA, hord']
    dsimp only [a] at hdiam_int
    rw [hdiam_int]
    push_cast
    rfl
  have hδ1 : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ δ)
  exact ⟨ha'_mono, hA', hns, hord', hgap', hdiam_eq, by linarith⟩

/-- Top-element compression for `A` normalized at `a₀ = 0`: when `1 + h * a_{k-2} < a_{k-1}`,
replacing `a_{k-1}` by `1 + h * a_{k-2}` preserves `#(h • A)` and strictly decreases
`Metric.diam`. -/
theorem compress_top_int {k h : ℕ} (hk : 2 ≤ k) (hh : 1 ≤ h) {A : Finset ℤ} (hA : #A = k)
    (ha0 : A.orderEmbOfFin hA ⟨0, by omega⟩ = 0)
    (hlarge : 1 + (h : ℤ) * A.orderEmbOfFin hA ⟨k - 2, by omega⟩ <
      A.orderEmbOfFin hA ⟨k - 1, by omega⟩) :
    let a := A.orderEmbOfFin hA
    let a' : Fin k → ℤ := fun ℓ ↦ if ℓ.1 ≤ k - 2 then a ℓ else 1 + (h : ℤ) * a ⟨k - 2, by omega⟩
    let A' : Finset ℤ := Finset.univ.image a'
    StrictMono a' ∧ ∃ hA' : #A' = k, #(h • A') = #(h • A) ∧ A'.orderEmbOfFin hA' = a' ∧
      Metric.diam ((A'.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) =
        ((1 + (h : ℤ) * a ⟨k - 2, by omega⟩ : ℤ) : ℝ) ∧
      Metric.diam ((A'.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) <
        Metric.diam ((A.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) := by
  intro a a' A'
  let δ : ℤ := a ⟨k - 1, by omega⟩ - (1 + (h : ℤ) * a ⟨k - 2, by omega⟩)
  have hidx : (⟨(k - 2) + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have hmax : max (a ⟨k - 2, by omega⟩ - a ⟨0, by omega⟩)
      (a ⟨k - 1, by omega⟩ - a ⟨(k - 2) + 1, by omega⟩) = a ⟨k - 2, by omega⟩ := by
    rw [hidx, sub_self, ha0, sub_zero]
    exact max_eq_left (ha0 ▸ a.monotone (Fin.mk_le_mk.mpr (by omega)))
  have hgap : A.orderEmbOfFin hA ⟨(k - 2) + 1, by omega⟩ -
      A.orderEmbOfFin hA ⟨k - 2, by omega⟩ = 1 + δ + (h - 1 : ℤ) * max
        (A.orderEmbOfFin hA ⟨k - 2, by omega⟩ - A.orderEmbOfFin hA ⟨0, by omega⟩)
        (A.orderEmbOfFin hA ⟨k - 1, by omega⟩ -
          A.orderEmbOfFin hA ⟨(k - 2) + 1, by omega⟩) := by
    change a ⟨(k - 2) + 1, by omega⟩ - a ⟨k - 2, by omega⟩ = 1 + δ + (h - 1 : ℤ) *
      max (a ⟨k - 2, by omega⟩ - a ⟨0, by omega⟩) (a ⟨k - 1, by omega⟩ - a ⟨(k - 2) + 1, by omega⟩)
    rw [hmax, hidx]
    dsimp only [δ]
    ring
  obtain ⟨hm, hA', hns, hord, _, _, _⟩ :=
    compress_delta_one_int hh hA (by omega : (k - 2) + 1 < k) (δ := δ) (sub_pos.mpr hlarge) hgap
  have ha'_eq : (fun ℓ : Fin k ↦ if ℓ.1 ≤ k - 2 then a ℓ else a ℓ - δ) = a' := funext fun ℓ ↦ by
    have := ℓ.2
    by_cases hℓ : ℓ.1 ≤ k - 2
    · simp [a', hℓ]
    · rw [show ℓ = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      simp only [a', show ¬ k - 1 ≤ k - 2 by omega, ↓reduceIte, δ]
      ring
  have hA'_card : #A' = k := by dsimp only [A']; rw [← ha'_eq]; exact hA'
  have hns' : #(h • A') = #(h • A) := by dsimp only [A']; rw [← ha'_eq]; exact hns
  have hord' : A'.orderEmbOfFin hA'_card = a' := by
    dsimp only [A']
    simp_rw [← ha'_eq]
    exact hord
  have hk1 : 1 ≤ k := by omega
  have hdiam' :
      Metric.diam ((A'.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) =
        ((1 + (h : ℤ) * a ⟨k - 2, by omega⟩ : ℤ) : ℝ) := by
    rw [diam_image_intCast_of_card_eq hk1 hA'_card, hord']
    have h0_le : 0 ≤ k - 2 := by omega
    have hkm1_nle : ¬ k - 1 ≤ k - 2 := by omega
    dsimp only [a', a]
    simp only [h0_le, hkm1_nle, ↓reduceIte, ha0, sub_zero]
  have hdiam :
      Metric.diam ((A.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) =
        ((a ⟨k - 1, by omega⟩ : ℤ) : ℝ) := by
    rw [diam_image_intCast_of_card_eq hk1 hA]
    change ((a ⟨k - 1, by omega⟩ - a ⟨0, by omega⟩ : ℤ) : ℝ) = _
    rw [ha0, sub_zero]
  refine ⟨by rw [← ha'_eq]; exact hm, hA'_card, hns', hord', hdiam', ?_⟩
  rw [hdiam', hdiam]
  exact Int.cast_lt.mpr hlarge

/-- Every finite `k`-element integer set admits a compressed `k`-element integer set with the same
`h`-fold sumset cardinality (`1 ≤ h`). -/
theorem exists_compressed_int_of_pos {k h : ℕ} (hh : 1 ≤ h) (A : Finset ℤ) (hA : #A = k) :
    ∃ A' : Finset ℤ, ∃ hA' : #A' = k, #(h • A') = #(h • A) ∧
      ∀ (j : ℕ) (hj : j + 1 < k),
        A'.orderEmbOfFin hA' ⟨j + 1, hj⟩ - A'.orderEmbOfFin hA' ⟨j, by omega⟩ ≤
          1 + (h - 1 : ℤ) * max
            (A'.orderEmbOfFin hA' ⟨j, by omega⟩ - A'.orderEmbOfFin hA' ⟨0, by omega⟩)
            (A'.orderEmbOfFin hA' ⟨k - 1, by omega⟩ - A'.orderEmbOfFin hA' ⟨j + 1, hj⟩) := by
  by_cases hk : 2 ≤ k
  · have h0_lt : 0 < k := by omega
    have hkm1_lt : k - 1 < k := by omega
    let IsComp : ∀ B : Finset ℤ, #B = k → Prop := fun B hB ↦ ∀ (j : ℕ) (hj : j + 1 < k),
      B.orderEmbOfFin hB ⟨j + 1, hj⟩ - B.orderEmbOfFin hB ⟨j, by omega⟩ ≤ 1 + (h - 1 : ℤ) * max
        (B.orderEmbOfFin hB ⟨j, by omega⟩ - B.orderEmbOfFin hB ⟨0, h0_lt⟩)
        (B.orderEmbOfFin hB ⟨k - 1, hkm1_lt⟩ - B.orderEmbOfFin hB ⟨j + 1, hj⟩)
    have aux : ∀ d : ℕ, ∀ B : Finset ℤ, ∀ hB : #B = k,
        (B.orderEmbOfFin hB ⟨k - 1, hkm1_lt⟩ - B.orderEmbOfFin hB ⟨0, h0_lt⟩).toNat ≤ d →
        ∃ A' : Finset ℤ, ∃ hA' : #A' = k, #(h • A') = #(h • B) ∧ IsComp A' hA' := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro B hB hd
        by_cases hcomp : IsComp B hB
        · exact ⟨B, hB, rfl, hcomp⟩
        · dsimp [IsComp] at hcomp
          push Not at hcomp
          obtain ⟨j, hj, hgt⟩ := hcomp
          let a := B.orderEmbOfFin hB
          let δ : ℤ := (a ⟨j + 1, hj⟩ - a ⟨j, by omega⟩) - (1 + (h - 1 : ℤ) *
            max (a ⟨j, by omega⟩ - a ⟨0, h0_lt⟩) (a ⟨k - 1, hkm1_lt⟩ - a ⟨j + 1, hj⟩))
          have hδ_pos : 0 < δ := sub_pos.mpr hgt
          have heq_gap : B.orderEmbOfFin hB ⟨j + 1, hj⟩ - B.orderEmbOfFin hB ⟨j, by omega⟩ =
              1 + δ + (h - 1 : ℤ) * max
                (B.orderEmbOfFin hB ⟨j, by omega⟩ - B.orderEmbOfFin hB ⟨0, by omega⟩)
                (B.orderEmbOfFin hB ⟨k - 1, by omega⟩ - B.orderEmbOfFin hB ⟨j + 1, hj⟩) := by
            change a ⟨j + 1, hj⟩ - a ⟨j, by omega⟩ = 1 + δ + (h - 1 : ℤ) *
              max (a ⟨j, by omega⟩ - a ⟨0, h0_lt⟩) (a ⟨k - 1, hkm1_lt⟩ - a ⟨j + 1, hj⟩)
            dsimp only [δ]
            ring
          obtain ⟨_, hA₁, hns₁, hord₁, _, _, _⟩ :=
            compress_delta_one_int hh hB hj (δ := δ) hδ_pos heq_gap
          set A₁ := Finset.univ.image fun ℓ : Fin k ↦ if ℓ.1 ≤ j then a ℓ else a ℓ - δ
          have h1_nn : 0 ≤ A₁.orderEmbOfFin hA₁ ⟨k - 1, hkm1_lt⟩ -
              A₁.orderEmbOfFin hA₁ ⟨0, h0_lt⟩ :=
            sub_nonneg.mpr ((A₁.orderEmbOfFin hA₁).monotone (Fin.mk_le_mk.mpr (by omega)))
          have hnk1 : ¬ k - 1 ≤ j := by omega
          have hdiff_eq : A₁.orderEmbOfFin hA₁ ⟨k - 1, hkm1_lt⟩ - A₁.orderEmbOfFin hA₁ ⟨0, h0_lt⟩ =
              (B.orderEmbOfFin hB ⟨k - 1, hkm1_lt⟩ - B.orderEmbOfFin hB ⟨0, h0_lt⟩) - δ := by
            rw [hord₁]
            simp only [hnk1, Nat.zero_le, ↓reduceIte]
            ring
          have hdiam_lt : (A₁.orderEmbOfFin hA₁ ⟨k - 1, hkm1_lt⟩ -
              A₁.orderEmbOfFin hA₁ ⟨0, h0_lt⟩).toNat < d := by
            rw [hdiff_eq] at h1_nn ⊢
            omega
          obtain ⟨A', hA', hns', hcomp'⟩ := ih _ hdiam_lt A₁ hA₁ le_rfl
          exact ⟨A', hA', hns'.trans hns₁, hcomp'⟩
    exact aux _ A hA le_rfl
  · exact ⟨A, hA, rfl, fun j hj ↦ by omega⟩

/-- Disproof of the verbatim `j + 1 < h` (`j ∈ [1, h-1]`) short-form hypothesis: at `k = 4`,
`h = 2`, `A = {0, 1, 2, 10}`, the compression inequality holds for all `j + 1 < 2`, `r = 2` is
unique with `a₁ + a₂ < a₃ ≤ a₂ + a₃`, yet `10 ≤ 1 + 2 * 2` fails at `j = 2`. -/
theorem disproof_shortForm_of_lt_h :
    ¬ (∀ (k h : ℕ) (hk : 3 ≤ k), 1 ≤ h → ∀ (A : Finset ℤ) (hA : #A = k),
      A.orderEmbOfFin hA ⟨0, by omega⟩ = 0 →
      (∀ (j : ℕ), j + 1 < h → ∀ (hj : j + 1 < k),
        A.orderEmbOfFin hA ⟨j + 1, hj⟩ - A.orderEmbOfFin hA ⟨j, by omega⟩ ≤
          1 + (h - 1 : ℤ) * max
            (A.orderEmbOfFin hA ⟨j, by omega⟩ - A.orderEmbOfFin hA ⟨0, by omega⟩)
            (A.orderEmbOfFin hA ⟨k - 1, by omega⟩ - A.orderEmbOfFin hA ⟨j + 1, hj⟩)) →
      let a := A.orderEmbOfFin hA
      (∃! r : ℕ, ∃ hr1 : 1 ≤ r, ∃ hr2 : r + 1 < k,
        a ⟨r - 1, by omega⟩ + a ⟨r, by omega⟩ < a ⟨k - 1, by omega⟩ ∧
        a ⟨k - 1, by omega⟩ ≤ a ⟨r, by omega⟩ + a ⟨r + 1, hr2⟩) ∧
      ∀ (r : ℕ), 1 ≤ r → ∀ (hr2 : r + 1 < k),
        a ⟨r - 1, by omega⟩ + a ⟨r, by omega⟩ < a ⟨k - 1, by omega⟩ →
        a ⟨k - 1, by omega⟩ ≤ a ⟨r, by omega⟩ + a ⟨r + 1, hr2⟩ →
        ∀ (j : ℕ), r ≤ j → ∀ (hj : j + 1 < k), a ⟨k - 1, by omega⟩ ≤
          (∑ m ∈ Finset.range (k - 1 - j), (h : ℤ) ^ m) +
            (h : ℤ) ^ (k - 1 - j) * a ⟨j, by omega⟩) := by
  intro H
  let A : Finset ℤ := {0, 1, 2, 10}
  have hA : #A = 4 := by decide
  have hvec : ∀ i : Fin 4, A.orderEmbOfFin hA i = (![0, 1, 2, 10] : Fin 4 → ℤ) i :=
    orderEmbOfFin_eq_of_strictMono hA (by decide) (by decide)
  have ha0 : A.orderEmbOfFin hA ⟨0, by omega⟩ = 0 := by simp [hvec]
  have hcomp : ∀ (j : ℕ), j + 1 < 2 → ∀ (hj : j + 1 < 4),
      A.orderEmbOfFin hA ⟨j + 1, hj⟩ - A.orderEmbOfFin hA ⟨j, by omega⟩ ≤
        1 + ((2 : ℕ) - 1 : ℤ) * max
          (A.orderEmbOfFin hA ⟨j, by omega⟩ - A.orderEmbOfFin hA ⟨0, by omega⟩)
          (A.orderEmbOfFin hA ⟨4 - 1, by omega⟩ - A.orderEmbOfFin hA ⟨j + 1, hj⟩) := by
    intro j hj1 hj4
    have hj0 : j = 0 := by omega
    subst hj0
    simp [hvec]
  have hres := (H 4 2 (by omega) (by omega) A hA ha0 hcomp).2 2 (by omega) (by omega)
    (by simp [hvec]) (by simp [hvec]) 2 le_rfl (by omega)
  simp [hvec] at hres

/-- Repaired short-form upper bound on `a_{k-1}` assuming `3 ≤ k`, `a₀ = 0`, and the compression
inequality for all `j + 1 < k` (generalizing `1 ≤ h` to all `h : ℕ`). -/
theorem shortForm_int_repaired {k h : ℕ} (hk : 3 ≤ k) {A : Finset ℤ} (hA : #A = k)
    (ha0 : A.orderEmbOfFin hA ⟨0, by omega⟩ = 0)
    (hcomp : ∀ (j : ℕ) (hj : j + 1 < k),
      A.orderEmbOfFin hA ⟨j + 1, hj⟩ - A.orderEmbOfFin hA ⟨j, by omega⟩ ≤
        1 + (h - 1 : ℤ) * max
          (A.orderEmbOfFin hA ⟨j, by omega⟩ - A.orderEmbOfFin hA ⟨0, by omega⟩)
          (A.orderEmbOfFin hA ⟨k - 1, by omega⟩ - A.orderEmbOfFin hA ⟨j + 1, hj⟩)) :
    let a := A.orderEmbOfFin hA
    (∃! r : ℕ, ∃ hr1 : 1 ≤ r, ∃ hr2 : r + 1 < k,
      a ⟨r - 1, by omega⟩ + a ⟨r, by omega⟩ < a ⟨k - 1, by omega⟩ ∧
      a ⟨k - 1, by omega⟩ ≤ a ⟨r, by omega⟩ + a ⟨r + 1, hr2⟩) ∧
    ∀ (r : ℕ), 1 ≤ r → ∀ (hr2 : r + 1 < k),
      a ⟨k - 1, by omega⟩ ≤ a ⟨r, by omega⟩ + a ⟨r + 1, hr2⟩ →
      ∀ (j : ℕ), r ≤ j → ∀ (hj : j + 1 < k), a ⟨k - 1, by omega⟩ ≤ (∑ m ∈ Finset.range
        (k - 1 - j), (h : ℤ) ^ m) + (h : ℤ) ^ (k - 1 - j) * a ⟨j, by omega⟩ := by
  intro a
  by_cases hh : 1 ≤ h
  · constructor
    · let S : Finset ℕ := (Finset.Icc 1 (k - 2)).filter fun i ↦
        if hi : i + 1 < k then a ⟨k - 1, by omega⟩ ≤ a ⟨i, by omega⟩ + a ⟨i + 1, hi⟩ else False
      have hkm2_mem : k - 2 ∈ S := by
        have hkm2_lt : (k - 2) + 1 < k := by omega
        simp only [S, mem_filter, mem_Icc, hkm2_lt, ↓reduceDIte]
        have hpos : 0 < a ⟨k - 2, by omega⟩ := ha0 ▸ a.strictMono (Fin.mk_lt_mk.mpr (by omega))
        rw [show (⟨(k - 2) + 1, hkm2_lt⟩ : Fin k) = ⟨k - 1, by omega⟩ from
          Fin.ext (by dsimp; omega)]
        exact ⟨⟨by omega, le_rfl⟩, by linarith⟩
      set r := S.min' ⟨k - 2, hkm2_mem⟩
      have hr_mem : r ∈ S := S.min'_mem ⟨k - 2, hkm2_mem⟩
      simp only [S, mem_filter, mem_Icc] at hr_mem
      have hr1 : 1 ≤ r := hr_mem.1.1
      have hr2 : r + 1 < k := by have := hr_mem.1.2; omega
      have hr_ub : a ⟨k - 1, by omega⟩ ≤ a ⟨r, by omega⟩ + a ⟨r + 1, hr2⟩ := by
        have h2 := hr_mem.2
        simp only [hr2, ↓reduceDIte] at h2
        exact h2
      have hr_lb : a ⟨r - 1, by omega⟩ + a ⟨r, by omega⟩ < a ⟨k - 1, by omega⟩ := by
        rcases eq_or_lt_of_le hr1 with hr_eq | hr_gt
        · simp only [← hr_eq, Nat.sub_self]
          rw [ha0, zero_add]
          exact a.strictMono (Fin.mk_lt_mk.mpr (by omega))
        · have hnot : r - 1 ∉ S := fun hm ↦ by have : r ≤ r - 1 := S.min'_le (r - 1) hm; omega
          simp only [S, mem_filter, mem_Icc, not_and] at hnot
          have hr_lt : (r - 1) + 1 < k := by omega
          have hlt := hnot ⟨by omega, by omega⟩
          simp only [hr_lt, ↓reduceDIte] at hlt
          rw [show (⟨(r - 1) + 1, hr_lt⟩ : Fin k) = ⟨r, by omega⟩ from Fin.ext (by dsimp; omega)]
            at hlt
          exact lt_of_not_ge hlt
      refine ⟨r, ⟨hr1, hr2, hr_lb, hr_ub⟩, fun r' ⟨hr'1, hr'2, hr'_lb, hr'_ub⟩ ↦ ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [a.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hlt) :
            (⟨r', by omega⟩ : Fin k) ≤ ⟨r - 1, by omega⟩),
          a.monotone (Fin.mk_le_mk.mpr hlt : (⟨r' + 1, hr'2⟩ : Fin k) ≤ ⟨r, by omega⟩)]
      · linarith [a.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hgt) :
            (⟨r, by omega⟩ : Fin k) ≤ ⟨r' - 1, by omega⟩),
          a.monotone (Fin.mk_le_mk.mpr hgt : (⟨r + 1, hr2⟩ : Fin k) ≤ ⟨r', by omega⟩)]
    · intro r hr1 hr2 hr_ub j hrj hj
      have hstep (i : ℕ) (hri : r ≤ i) (hi : i + 1 < k) :
          a ⟨i + 1, hi⟩ ≤ 1 + (h : ℤ) * a ⟨i, by omega⟩ := by
        have hgap := hcomp i hi
        have hle_sum : a ⟨k - 1, by omega⟩ ≤ a ⟨i, by omega⟩ + a ⟨i + 1, hi⟩ :=
          hr_ub.trans (add_le_add (a.monotone (Fin.mk_le_mk.mpr hri))
            (a.monotone (Fin.mk_le_mk.mpr (by omega))))
        rw [show max (a ⟨i, by omega⟩ - a ⟨0, by omega⟩) (a ⟨k - 1, by omega⟩ - a ⟨i + 1, hi⟩) =
          a ⟨i, by omega⟩ from by rw [ha0, sub_zero]; exact max_eq_left (by linarith)] at hgap
        linarith
      have aux : ∀ (d : ℕ) (hd : j + d < k),
          a ⟨j + d, hd⟩ ≤ (∑ m ∈ Finset.range d, (h : ℤ) ^ m) + (h : ℤ) ^ d * a ⟨j, by omega⟩ := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ihd =>
          intro hd
          have h1' : a ⟨j + (d + 1), hd⟩ ≤ 1 + (h : ℤ) * a ⟨j + d, by omega⟩ := by
            simpa only [Nat.add_assoc j d 1] using hstep (j + d) (by omega) hd
          have hmul := mul_le_mul_of_nonneg_left (ihd (by omega)) (by positivity : (0 : ℤ) ≤ h)
          have hsum_succ : ∑ m ∈ Finset.range (d + 1), (h : ℤ) ^ m =
              1 + (h : ℤ) * ∑ m ∈ Finset.range d, (h : ℤ) ^ m := by
            rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun m _ ↦ pow_succ' (h : ℤ) m
          rw [hsum_succ, pow_succ']
          linarith
      simpa only [show (⟨j + (k - 1 - j), by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ from
        Fin.ext (by dsimp; omega)] using aux (k - 1 - j) (by omega)
  · exfalso
    have hh0 : h = 0 := by omega
    have h0 := hcomp 0 (by omega)
    have ha1 : 0 < a ⟨1, by omega⟩ := ha0 ▸ a.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hak : a ⟨1, by omega⟩ < a ⟨k - 1, by omega⟩ := a.strictMono (Fin.mk_lt_mk.mpr (by omega))
    change a ⟨1, by omega⟩ - a ⟨0, by omega⟩ ≤ 1 + (h - 1 : ℤ) *
      max (a ⟨0, by omega⟩ - a ⟨0, by omega⟩) (a ⟨k - 1, by omega⟩ - a ⟨1, by omega⟩) at h0
    rw [ha0, sub_zero, sub_self, hh0, Nat.cast_zero, zero_sub] at h0
    have hmax : 1 ≤ max (0 : ℤ) (a ⟨k - 1, by omega⟩ - a ⟨1, by omega⟩) :=
      le_max_of_le_right (by omega)
    omega

private lemma nsmul_ne_of_mem_of_le (h : ℕ) {X Y : Finset ℤ} {x M : ℤ}
    (hx : x ∈ X) (hY : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ M) (hlt : (h : ℤ) * M < (h : ℤ) * x) :
    h • X ≠ h • Y := by
  intro heq
  have hmem : h • x ∈ h • X := nsmul_mem_nsmul hx
  rw [heq] at hmem
  have hle := mem_nsmul_slab_range (AddMonoidHom.id ℤ) hY h hmem
  simp only [AddMonoidHom.id_apply, nsmul_eq_mul] at hle
  omega

/-- Worked 7-element compression example for `h = 3`, `k = 7`: compressing
`A = {0, 2, 7, 11, 70, 85, 91}` at `j = 3` (`δ = 16`) produces `A' = {0, 2, 7, 11, 54, 69, 75}`
with `3 • A ≠ 3 • A'` and `#(3 • A) = #(3 • A') = 80`, simultaneously witnessing
`compress_delta_one_int`, `unique_compression_index_delta_one`, and `shortForm_int_repaired`
(with `r = 4`). -/
theorem compression_example_seven_int :
    let A : Finset ℤ := {0, 2, 7, 11, 70, 85, 91}
    let A' : Finset ℤ := {0, 2, 7, 11, 54, 69, 75}
    ∃ hA : #A = 7, ∃ hA' : #A' = 7,
      (3 : ℕ) • A ≠ (3 : ℕ) • A' ∧
      #((3 : ℕ) • A) = 80 ∧
      #((3 : ℕ) • A') = 80 ∧
      (A.orderEmbOfFin hA ⟨4, by omega⟩ - A.orderEmbOfFin hA ⟨3, by omega⟩ =
        1 + 16 + (3 - 1 : ℤ) * max
          (A.orderEmbOfFin hA ⟨3, by omega⟩ - A.orderEmbOfFin hA ⟨0, by omega⟩)
          (A.orderEmbOfFin hA ⟨6, by omega⟩ - A.orderEmbOfFin hA ⟨4, by omega⟩)) ∧
      A'.orderEmbOfFin hA' ⟨0, by omega⟩ = 0 ∧
      (∀ (j : ℕ) (hj : j + 1 < 7),
        A'.orderEmbOfFin hA' ⟨j + 1, hj⟩ - A'.orderEmbOfFin hA' ⟨j, by omega⟩ ≤
          1 + (3 - 1 : ℤ) * max
            (A'.orderEmbOfFin hA' ⟨j, by omega⟩ - A'.orderEmbOfFin hA' ⟨0, by omega⟩)
            (A'.orderEmbOfFin hA' ⟨6, by omega⟩ - A'.orderEmbOfFin hA' ⟨j + 1, hj⟩)) ∧
      (A'.orderEmbOfFin hA' ⟨3, by omega⟩ + A'.orderEmbOfFin hA' ⟨4, by omega⟩ <
        A'.orderEmbOfFin hA' ⟨6, by omega⟩ ∧
        A'.orderEmbOfFin hA' ⟨6, by omega⟩ ≤
          A'.orderEmbOfFin hA' ⟨4, by omega⟩ + A'.orderEmbOfFin hA' ⟨5, by omega⟩) ∧
      (75 : ℤ) < 1 + 3 + 3 ^ 2 * 54 ∧ (75 : ℤ) < 1 + 3 * 69 := by
  intro A A'
  have hA : #A = 7 := by decide
  have hA' : #A' = 7 := by decide
  have hvec : ∀ i : Fin 7, A.orderEmbOfFin hA i = (![0, 2, 7, 11, 70, 85, 91] : Fin 7 → ℤ) i :=
    orderEmbOfFin_eq_of_strictMono hA (by decide) (by decide)
  have hvec' : ∀ i : Fin 7, A'.orderEmbOfFin hA' i = (![0, 2, 7, 11, 54, 69, 75] : Fin 7 → ℤ) i :=
    orderEmbOfFin_eq_of_strictMono hA' (by decide) (by decide)
  have hgap :
      A.orderEmbOfFin hA ⟨4, by omega⟩ - A.orderEmbOfFin hA ⟨3, by omega⟩ =
        1 + 16 + (3 - 1 : ℤ) * max
          (A.orderEmbOfFin hA ⟨3, by omega⟩ - A.orderEmbOfFin hA ⟨0, by omega⟩)
          (A.orderEmbOfFin hA ⟨6, by omega⟩ - A.orderEmbOfFin hA ⟨4, by omega⟩) := by
    simp [hvec]
  obtain ⟨_, hA1, hns, hord1, _, _, _⟩ :=
    compress_delta_one_int (k := 7) (h := 3) (by omega) hA (j := 3) (by omega) (δ := 16)
      (by omega) hgap
  have hA'_eq : A' = Finset.univ.image
      (fun ℓ : Fin 7 ↦ if ℓ.1 ≤ 3 then A.orderEmbOfFin hA ℓ else A.orderEmbOfFin hA ℓ - 16) := by
    simp only [hvec]
    decide
  have hcard_eq : #((3 : ℕ) • A') = #((3 : ℕ) • A) := by
    rw [hA'_eq]
    exact hns
  have hne : (3 : ℕ) • A ≠ (3 : ℕ) • A' :=
    nsmul_ne_of_mem_of_le 3 (by decide : (91 : ℤ) ∈ A) (by decide : ∀ x ∈ A', (0 : ℤ) ≤ x ∧ x ≤ 75)
      (by omega)
  have hcard3A' : #((3 : ℕ) • A') = 80 := by
    let B : Finset ℤ := {0, 2, 7, 11}
    let C' : Finset ℤ := {54, 69, 75}
    have hBC' : A' = B ∪ C' := by decide
    have hdisj : Set.PairwiseDisjoint (Finset.range 4 : Set ℕ)
        fun i ↦ (3 - i) • B + i • C' := by
      refine pairwiseDisjoint_nsmul_slab (AddMonoidHom.id ℤ)
        (by omega : (0 : ℤ) ≤ 11) (by omega : (54 : ℤ) ≤ 75) (by decide) (by decide)
        fun i hi ↦ ?_
      simp only [nsmul_eq_mul]
      omega
    rw [hBC', nsmul_union_eq_biUnion 3 B C', card_biUnion hdisj,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    have h0 : #((3 - 0) • B + 0 • C') = 19 := by decide
    have h1 : #((3 - 1) • B + 1 • C') = 28 := by decide
    have h2 : #((3 - 2) • B + 2 • C') = 23 := by decide
    have h3 : #((3 - 3) • B + 3 • C') = 10 := by decide
    rw [h0, h1, h2, h3]
  have hcomp' : ∀ (j : ℕ) (hj : j + 1 < 7),
      A'.orderEmbOfFin hA' ⟨j + 1, hj⟩ - A'.orderEmbOfFin hA' ⟨j, by omega⟩ ≤
        1 + (3 - 1 : ℤ) * max
          (A'.orderEmbOfFin hA' ⟨j, by omega⟩ - A'.orderEmbOfFin hA' ⟨0, by omega⟩)
          (A'.orderEmbOfFin hA' ⟨6, by omega⟩ - A'.orderEmbOfFin hA' ⟨j + 1, hj⟩) := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hvec']
  have hsf := shortForm_int_repaired (k := 7) (h := 3) (by omega) hA' (by simp [hvec']) hcomp'
  have hsf4 := hsf.2 4 (by omega) (by omega) (by simp [hvec']) 4 le_rfl (by omega)
  have hsf5 := hsf.2 4 (by omega) (by omega) (by simp [hvec']) 5 (by omega) (by omega)
  simp [hvec', Finset.sum_range_succ] at hsf4 hsf5
  exact ⟨hA, hA', hne, hcard_eq.symm.trans hcard3A', hcard3A', hgap, by simp [hvec'], hcomp',
    by simp [hvec'], by omega, by omega⟩

/-- Concrete non-degenerate witness for `compress_top_int` at `k = 5`, `h = 4`: compressing
`A = {0, 1, 3, 20, 200}` replaces `200` with `1 + 4 * 20 = 81` to produce
`A' = {0, 1, 3, 20, 81}` with `#(4 • A') = #(4 • A) = 65` and `Metric.diam` strictly decreasing
from `200` to `81`. -/
theorem compress_top_int_witness :
    let A : Finset ℤ := {0, 1, 3, 20, 200}
    let A' : Finset ℤ := {0, 1, 3, 20, 81}
    ∃ hA : #A = 5, ∃ hA' : #A' = 5,
      A.orderEmbOfFin hA ⟨0, by omega⟩ = 0 ∧
      1 + (4 : ℤ) * A.orderEmbOfFin hA ⟨3, by omega⟩ < A.orderEmbOfFin hA ⟨4, by omega⟩ ∧
      A' = Finset.univ.image
        (fun ℓ : Fin 5 ↦ if ℓ.1 ≤ 3 then A.orderEmbOfFin hA ℓ else
          1 + (4 : ℤ) * A.orderEmbOfFin hA ⟨3, by omega⟩) ∧
      StrictMono (A'.orderEmbOfFin hA') ∧
      #((4 : ℕ) • A') = #((4 : ℕ) • A) ∧
      #((4 : ℕ) • A) = 65 ∧
      #((4 : ℕ) • A') = 65 ∧
      Metric.diam ((A.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) = 200 ∧
      Metric.diam ((A'.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) = 81 ∧
      Metric.diam ((A'.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) <
        Metric.diam ((A.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) := by
  intro A A'
  have hA : #A = 5 := by decide
  have hA' : #A' = 5 := by decide
  have hvec : ∀ i : Fin 5, A.orderEmbOfFin hA i = (![0, 1, 3, 20, 200] : Fin 5 → ℤ) i :=
    orderEmbOfFin_eq_of_strictMono hA (by decide) (by decide)
  have ha0 : A.orderEmbOfFin hA ⟨0, by omega⟩ = 0 := by simp [hvec]
  have hlarge : 1 + (4 : ℤ) * A.orderEmbOfFin hA ⟨3, by omega⟩ <
      A.orderEmbOfFin hA ⟨4, by omega⟩ := by simp [hvec]
  have hfn :
      (fun ℓ : Fin 5 ↦ if ℓ.1 ≤ 3 then A.orderEmbOfFin hA ℓ else
        1 + (4 : ℤ) * A.orderEmbOfFin hA ⟨3, by omega⟩) = ![0, 1, 3, 20, 81] := by
    ext ℓ
    fin_cases ℓ <;> simp [hvec]
  have hA'_eq : A' = Finset.univ.image
      (fun ℓ : Fin 5 ↦ if ℓ.1 ≤ 3 then A.orderEmbOfFin hA ℓ else
        1 + (4 : ℤ) * A.orderEmbOfFin hA ⟨3, by omega⟩) := by
    rw [hfn]
    decide
  obtain ⟨_, _, hns, _, hdiam1, hdiam_lt⟩ :=
    compress_top_int (k := 5) (h := 4) (by omega) (by omega) hA ha0 hlarge
  have hfn' :
      (fun ℓ : Fin 5 ↦ if ℓ.1 ≤ 5 - 2 then A.orderEmbOfFin hA ℓ else
        1 + ((4 : ℕ) : ℤ) * A.orderEmbOfFin hA ⟨5 - 2, by omega⟩) =
      (fun ℓ : Fin 5 ↦ if ℓ.1 ≤ 3 then A.orderEmbOfFin hA ℓ else
        1 + (4 : ℤ) * A.orderEmbOfFin hA ⟨3, by omega⟩) := rfl
  rw [hfn', ← hA'_eq] at hns hdiam1 hdiam_lt
  have hcard4A' : #((4 : ℕ) • A') = 65 := (card_four_nsmul_ge_81 81 (by omega)).2
  have hdiamA :
      Metric.diam ((A.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) = 200 := by
    rw [diam_image_intCast_of_card_eq (by omega : 1 ≤ 5) hA]
    simp [hvec]
  have hdiamA' :
      Metric.diam ((A'.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) = 81 := by
    rw [hdiam1]
    simp [hvec]
  exact ⟨hA, hA', ha0, hlarge, hA'_eq, (A'.orderEmbOfFin hA').strictMono,
    hns, hns.symm.trans hcard4A', hcard4A', hdiamA, hdiamA', hdiam_lt⟩

end SectionTwoCompression

end Papers.arxiv_2505_20998
