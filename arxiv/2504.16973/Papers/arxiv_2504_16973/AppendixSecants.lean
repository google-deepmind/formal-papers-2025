module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jozsef Solymosi, "On the Turán number of the $G_{3\times 3}$ in linear hypergraphs",
arXiv:2504.16973v3, https://arxiv.org/abs/2504.16973. Original paper copyright (c) 2025 Jozsef
Solymosi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.BlockDesign.AffineLines
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_2504_16973.ParabolaConics

import Mathlib.Tactic.FieldSimp

/-!
# Appendix Secant-Line Carrier, Canonical `Finset.affineLines` Bridge, and Incidence Bijections

Formalization of the finite affine geometry objects from the Appendix
(`main.tex`, lines 295--346) of József Solymosi,
*On the Turán number of the $G_{3\times 3}$ in linear hypergraphs* (`arXiv:2504.16973v3`):

1. **Affine lines and parabolas in $AG(2, q) = F \times F$**: `verticalLine`, `nonVerticalLine`,
   and equivalence with canonical `Finset.affineLines F (F × F)` from
   `PaperLib.Combinatorics.BlockDesign.AffineLines`
   (`mem_affineLines_iff_nonVertical_or_vertical`), together with `parabolaV1`, `parabolaV2`,
   `squareFinset`, and `squareParabola`.
2. **Secant-line counts $N_{\mathrm{two}}(F)$, $N_{\mathrm{one}}(F)$, $N(F)$**:
   `parabolaSecantLines`, `twoPointSecantCount`, `tangentSecantCount`, `intersectingSecantCount`,
   the partition identity `intersectingSecantCount_eq_twoPoint_add_tangent`, and bijections with
   `2`-element subsets of `squareFinset F` (`tangentSecantCount_eq_card_powersetCard`,
   `intersectingSecantCount_eq_card_powersetCard`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2504_16973`:

- `verticalLine`, `nonVerticalLine`, `mem_affineLines_iff_nonVertical_or_vertical`
- `parabolaV1`, `parabolaV2`, `squareFinset`, `squareParabola`, `squareParabola_subset_parabolaV1`
- `parabolaSecantLines`, `twoPointSecantCount`, `tangentSecantCount`, `intersectingSecantCount`
- `nonVerticalLine_secant_mem`, `card_inter_nonVerticalLine_parabolaV2`,
  `intersectingSecantCount_eq_twoPoint_add_tangent`,
  `tangentSecantCount_eq_card_powersetCard`,
  `intersectingSecantCount_eq_card_powersetCard`

## Source correspondence

- `main.tex` (Section 5, Appendix, lines 295--346):
  - Deterministic square-abscissa parabola subset $S = \{(a^2, a^4)\}$ and secants in $AG(2, F)$:
    `squareParabola`, `parabolaSecantLines`, `twoPointSecantCount`, `tangentSecantCount`,
    `intersectingSecantCount`.

## Formalization Notes

See `Papers/arxiv_2504_16973/AppendixIdentities.lean`, `AppendixCounterexamples.lean`, and
`Papers/arxiv_2504_16973/README.md` (`## Formalization Notes`) for discrepancies in the Appendix
secant-count evaluations.
-/

public section

namespace Papers.arxiv_2504_16973

open Finset

section VerticalLine

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- The vertical affine line `{(x₀, y) | y ∈ F}` in `F × F`. -/
def verticalLine (x₀ : F) : Finset (F × F) := univ.image fun y : F ↦ (x₀, y)

/-- Definitional unfolding of `verticalLine`. -/
lemma verticalLine_def (x₀ : F) : verticalLine x₀ = univ.image fun y : F ↦ (x₀, y) := by rfl

/-- Membership characterization for `verticalLine x₀`. -/
@[simp, grind =]
theorem mem_verticalLine_iff {x₀ : F} {p : F × F} : p ∈ verticalLine x₀ ↔ p.1 = x₀ := by
  rw [verticalLine_def, mem_image]
  exact ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ rfl, fun h ↦ ⟨p.2, mem_univ p.2, Prod.ext h.symm rfl⟩⟩

end VerticalLine

section ParabolaGeometry

variable (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]

/-- The lower parabola `V_1 = {(x, x^2) | x ∈ F}` in `F × F`. -/
def parabolaV1 : Finset (F × F) := univ.image (parabolaPt (F := F))

/-- Definitional unfolding of `parabolaV1`. -/
lemma parabolaV1_def : parabolaV1 F = univ.image (parabolaPt (F := F)) := by rfl

/-- Membership characterization for `parabolaV1 F`. -/
@[simp, grind =]
theorem mem_parabolaV1_iff {p : F × F} : p ∈ parabolaV1 F ↔ p.2 = p.1 ^ 2 := by
  rw [parabolaV1_def, mem_image]
  constructor
  · rintro ⟨x, _, rfl⟩; simp
  · intro h; exact ⟨p.1, mem_univ p.1, Prod.ext (parabolaPt_fst p.1) (by simp [h])⟩

/-- The upper parabola `V_2 = {(x, x^2 + 1) | x ∈ F}` in `F × F`. -/
def parabolaV2 : Finset (F × F) := univ.image (shiftedParabolaPt (F := F))

/-- Definitional unfolding of `parabolaV2`. -/
lemma parabolaV2_def : parabolaV2 F = univ.image (shiftedParabolaPt (F := F)) := by rfl

/-- Membership characterization for `parabolaV2 F`. -/
@[simp, grind =]
theorem mem_parabolaV2_iff {p : F × F} : p ∈ parabolaV2 F ↔ p.2 = p.1 ^ 2 + 1 := by
  rw [parabolaV2_def, mem_image]
  constructor
  · rintro ⟨x, _, rfl⟩; simp
  · intro h; exact ⟨p.1, mem_univ p.1, Prod.ext (shiftedParabolaPt_fst p.1) (by simp [h])⟩

/-- The finset of squares `{x ∈ F | IsSquare x}` in `F`. -/
def squareFinset : Finset F := univ.filter (IsSquare : F → Prop)

/-- Definitional unfolding of `squareFinset`. -/
lemma squareFinset_def : squareFinset F = univ.filter (IsSquare : F → Prop) := by rfl

/-- Membership characterization for `squareFinset F`. -/
@[simp, grind =]
theorem mem_squareFinset_iff {x : F} : x ∈ squareFinset F ↔ IsSquare x := by
  rw [squareFinset_def, mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ x, h⟩⟩

/-- The deterministic subset `S = {(a^2, a^4) | a ∈ F}` of `parabolaV1 F` (`main.tex`, line
297). -/
def squareParabola : Finset (F × F) := univ.image fun a : F ↦ parabolaPt (a ^ 2)

/-- Definitional unfolding of `squareParabola`. -/
lemma squareParabola_def :
    squareParabola F = univ.image fun a : F ↦ parabolaPt (a ^ 2) := by rfl

/-- Membership characterization for `squareParabola F`. -/
@[simp, grind =]
theorem mem_squareParabola_iff {p : F × F} :
    p ∈ squareParabola F ↔ IsSquare p.1 ∧ p.2 = p.1 ^ 2 := by
  rw [squareParabola_def, mem_image]
  constructor
  · rintro ⟨a, _, rfl⟩; exact ⟨⟨a, by simp [sq]⟩, by simp⟩
  · rintro ⟨⟨a, ha⟩, hp2⟩
    refine ⟨a, mem_univ a, Prod.ext (by simp [parabolaPt_fst, ha, sq]) ?_⟩
    simp [parabolaPt_snd, hp2, ha, sq]

/-- `squareParabola F` is a subset of `parabolaV1 F`. -/
theorem squareParabola_subset_parabolaV1 : squareParabola F ⊆ parabolaV1 F := fun _ hp ↦
  (mem_parabolaV1_iff F).mpr ((mem_squareParabola_iff F).mp hp).2

end ParabolaGeometry

section NonVerticalLine

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The non-vertical affine line `{(x, m * x + c) | x ∈ F}` in `F × F`. -/
def nonVerticalLine (m c : F) : Finset (F × F) := univ.image fun x : F ↦ (x, m * x + c)

/-- Definitional unfolding of `nonVerticalLine`. -/
lemma nonVerticalLine_def (m c : F) :
    nonVerticalLine m c = univ.image fun x : F ↦ (x, m * x + c) := by rfl

/-- Membership characterization for `nonVerticalLine m c`. -/
@[simp, grind =]
theorem mem_nonVerticalLine_iff {m c : F} {p : F × F} :
    p ∈ nonVerticalLine m c ↔ p.2 = m * p.1 + c := by
  rw [nonVerticalLine_def, mem_image]
  exact ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ rfl, fun h ↦ ⟨p.1, mem_univ p.1, Prod.ext rfl h.symm⟩⟩

/-- Canonical bridge to `PaperLib`: every line in `Finset.affineLines F (F × F)` is either a
non-vertical line `nonVerticalLine m c` or a vertical line `verticalLine x₀`. -/
theorem mem_affineLines_iff_nonVertical_or_vertical {L : Finset (F × F)} :
    L ∈ Finset.affineLines F (F × F) ↔
      (∃ m c : F, L = nonVerticalLine m c) ∨ (∃ x₀ : F, L = verticalLine x₀) := by
  rw [Finset.mem_affineLines_iff]
  constructor
  · rintro ⟨a, v, hv, rfl⟩
    by_cases hv1 : v.1 = 0
    · have hv2 : v.2 ≠ 0 := fun h2 ↦ hv (Prod.ext hv1 h2)
      refine Or.inr ⟨a.1, ?_⟩
      ext p
      rw [Finset.mem_affineLineFinset_iff, mem_verticalLine_iff]
      refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hp1 ↦ ⟨(p.2 - a.2) / v.2, Prod.ext ?_ ?_⟩⟩
      · have h1 := congrArg Prod.fst ht
        simpa [hv1] using h1.symm
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hv1, mul_zero, add_zero]
        exact hp1.symm
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp; ring
    · refine Or.inl ⟨v.2 / v.1, a.2 - (v.2 / v.1) * a.1, ?_⟩
      ext p
      rw [Finset.mem_affineLineFinset_iff, mem_nonVerticalLine_iff]
      constructor
      · rintro ⟨t, rfl⟩
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp; ring
      · intro hp2
        refine ⟨(p.1 - a.1) / v.1, Prod.ext ?_ ?_⟩
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [hp2]; field_simp; ring
  · rintro (⟨m, c, rfl⟩ | ⟨x₀, rfl⟩)
    · refine ⟨(0, c), (1, m), fun h ↦ one_ne_zero (congrArg Prod.fst h), ?_⟩
      ext p
      rw [Finset.mem_affineLineFinset_iff, mem_nonVerticalLine_iff]
      refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hp2 ↦ ⟨p.1, Prod.ext (by simp) (by simp [hp2]; ring)⟩⟩
      rcases ht with rfl
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        zero_add, mul_one]
      ring
    · refine ⟨(x₀, 0), (0, 1), fun h ↦ one_ne_zero (congrArg Prod.snd h), ?_⟩
      ext p
      rw [Finset.mem_affineLineFinset_iff, mem_verticalLine_iff]
      refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hp1 ↦ ⟨p.2, Prod.ext (by simp [hp1]) (by simp)⟩⟩
      rcases ht with rfl
      simp

end NonVerticalLine

section SecantCounts

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The finset of distinct secant lines in `Finset.affineLines F (F × F)` through pairs of distinct
points of `squareParabola F` (`main.tex`, line 297). -/
def parabolaSecantLines : Finset (Finset (F × F)) :=
  (Finset.affineLines F (F × F)).filter fun L ↦ 2 ≤ #(L ∩ squareParabola F)

/-- Definitional unfolding of `parabolaSecantLines`. -/
lemma parabolaSecantLines_def : parabolaSecantLines F =
    (Finset.affineLines F (F × F)).filter fun L ↦ 2 ≤ #(L ∩ squareParabola F) := by rfl

/-- `N_two(F)`: the number of distinct secant lines of `squareParabola F` intersecting
`parabolaV2 F` in two points (`main.tex`, line 297). -/
def twoPointSecantCount : ℕ := #((parabolaSecantLines F).filter fun L ↦ #(L ∩ parabolaV2 F) = 2)

/-- Definitional unfolding of `twoPointSecantCount`. -/
lemma twoPointSecantCount_def : twoPointSecantCount F =
    #((parabolaSecantLines F).filter fun L ↦ #(L ∩ parabolaV2 F) = 2) := by rfl

/-- `N_one(F)`: the number of distinct secant lines of `squareParabola F` intersecting
`parabolaV2 F` in one point (`main.tex`, line 297). -/
def tangentSecantCount : ℕ := #((parabolaSecantLines F).filter fun L ↦ #(L ∩ parabolaV2 F) = 1)

/-- Definitional unfolding of `tangentSecantCount`. -/
lemma tangentSecantCount_def : tangentSecantCount F =
    #((parabolaSecantLines F).filter fun L ↦ #(L ∩ parabolaV2 F) = 1) := by rfl

/-- `N(F)`: the total number of distinct secant lines of `squareParabola F` meeting
`parabolaV2 F` (`main.tex`, line 297). -/
def intersectingSecantCount : ℕ :=
  #((parabolaSecantLines F).filter fun L ↦ (L ∩ parabolaV2 F).Nonempty)

/-- Definitional unfolding of `intersectingSecantCount`. -/
lemma intersectingSecantCount_def : intersectingSecantCount F =
    #((parabolaSecantLines F).filter fun L ↦ (L ∩ parabolaV2 F).Nonempty) := by rfl

end SecantCounts

section SecantBijection

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma pair_eq_pair_iff_local {α : Type*} [DecidableEq α] {a b c d : α} :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a = c ∨ a = d := by simpa using (h ▸ mem_insert_self a {b} : a ∈ ({c, d} : Finset α))
    have hb : b = c ∨ b = d := by
      simpa using (h ▸ mem_insert_of_mem (mem_singleton_self b) : b ∈ ({c, d} : Finset α))
    have hc : c = a ∨ c = b := by
      simpa using (h.symm ▸ mem_insert_self c {d} : c ∈ ({a, b} : Finset α))
    have hd : d = a ∨ d = b := by
      simpa using (h.symm ▸ mem_insert_of_mem (mem_singleton_self d) : d ∈ ({a, b} : Finset α))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rcases hd with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases hc with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [rfl; exact pair_comm a b]

/-- Every distinct pair `x₁ ≠ x₂` in `squareFinset F` yields the secant line
`nonVerticalLine (x₁ + x₂) (-(x₁ * x₂)) ∈ parabolaSecantLines F`. -/
theorem nonVerticalLine_secant_mem {x₁ x₂ : F} (hx₁ : x₁ ∈ squareFinset F)
    (hx₂ : x₂ ∈ squareFinset F) (hne : x₁ ≠ x₂) :
    nonVerticalLine (x₁ + x₂) (-(x₁ * x₂)) ∈ parabolaSecantLines F := by
  rw [parabolaSecantLines_def, mem_filter]
  refine ⟨mem_affineLines_iff_nonVertical_or_vertical.mpr
    (Or.inl ⟨x₁ + x₂, -(x₁ * x₂), rfl⟩), ?_⟩
  have hm1 : (x₁, x₁ ^ 2) ∈ nonVerticalLine (x₁ + x₂) (-(x₁ * x₂)) ∩ squareParabola F := by
    rw [mem_inter, mem_nonVerticalLine_iff, mem_squareParabola_iff]
    exact ⟨by ring, (mem_squareFinset_iff F).mp hx₁, rfl⟩
  have hm2 : (x₂, x₂ ^ 2) ∈ nonVerticalLine (x₁ + x₂) (-(x₁ * x₂)) ∩ squareParabola F := by
    rw [mem_inter, mem_nonVerticalLine_iff, mem_squareParabola_iff]
    exact ⟨by ring, (mem_squareFinset_iff F).mp hx₂, rfl⟩
  have hpne : ((x₁, x₁ ^ 2) : F × F) ≠ (x₂, x₂ ^ 2) := fun h ↦ hne (Prod.mk.inj h).1
  have hc2 : #({(x₁, x₁ ^ 2), (x₂, x₂ ^ 2)} : Finset (F × F)) = 2 := card_pair hpne
  rw [← hc2]
  exact card_le_card (insert_subset_iff.mpr ⟨hm1, singleton_subset_iff.mpr hm2⟩)

private lemma secantLine_eq_nonVerticalLine_of_mem {L : Finset (F × F)}
    (hL : L ∈ parabolaSecantLines F) :
    ∃ x₁ ∈ squareFinset F, ∃ x₂ ∈ squareFinset F, x₁ ≠ x₂ ∧
      L = nonVerticalLine (x₁ + x₂) (-(x₁ * x₂)) := by
  rw [parabolaSecantLines_def, mem_filter] at hL
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hL.2
  rcases mem_inter.mp hp with ⟨hpL, hpS⟩
  rcases mem_inter.mp hq with ⟨hqL, hqS⟩
  rcases (mem_squareParabola_iff F).mp hpS with ⟨hpSq, hp2⟩
  rcases (mem_squareParabola_iff F).mp hqS with ⟨hqSq, hq2⟩
  have hxne : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h (by rw [hp2, hq2, h]))
  rw [mem_affineLines_iff_nonVertical_or_vertical] at hL
  rcases hL.1 with ⟨m, c, rfl⟩ | ⟨x₀, rfl⟩
  · rw [mem_nonVerticalLine_iff] at hpL hqL
    have hm : m = p.1 + q.1 := by
      have hdiff : p.2 - q.2 = m * (p.1 - q.1) := by rw [hpL, hqL]; ring
      rw [hp2, hq2] at hdiff
      exact (mul_right_cancel₀ (sub_ne_zero.mpr hxne)
        (by linear_combination hdiff : (p.1 + q.1) * (p.1 - q.1) = m * (p.1 - q.1))).symm
    have hc : c = -(p.1 * q.1) := by
      have h1 : p.1 ^ 2 = (p.1 + q.1) * p.1 + c := by rw [← hm, ← hpL, ← hp2]
      linear_combination -h1
    exact ⟨p.1, (mem_squareFinset_iff F).mpr hpSq, q.1, (mem_squareFinset_iff F).mpr hqSq,
      hxne, by rw [hm, hc]⟩
  · rw [mem_verticalLine_iff] at hpL hqL
    exact absurd (hpL.trans hqL.symm) hxne

private lemma nonVerticalLine_secant_injOn {x₁ x₂ y₁ y₂ : F} (hx : x₁ ≠ x₂)
    (hEq : nonVerticalLine (x₁ + x₂) (-(x₁ * x₂)) = nonVerticalLine (y₁ + y₂) (-(y₁ * y₂))) :
    ({x₁, x₂} : Finset F) = {y₁, y₂} := by
  have h0 : (0, -(x₁ * x₂)) ∈ nonVerticalLine (y₁ + y₂) (-(y₁ * y₂)) :=
    hEq ▸ mem_nonVerticalLine_iff.mpr (by ring)
  have h1 : (1, x₁ + x₂ - x₁ * x₂) ∈ nonVerticalLine (y₁ + y₂) (-(y₁ * y₂)) :=
    hEq ▸ mem_nonVerticalLine_iff.mpr (by ring)
  rw [mem_nonVerticalLine_iff] at h0 h1
  have hprod : x₁ * x₂ = y₁ * y₂ := by linear_combination -h0
  have hsum : x₁ + x₂ = y₁ + y₂ := by linear_combination h1 + hprod
  have hr1 : (x₁ - y₁) * (x₁ - y₂) = 0 := by linear_combination x₁ * hsum - hprod
  have hr2 : (x₂ - y₁) * (x₂ - y₂) = 0 := by linear_combination x₂ * hsum - hprod
  rcases mul_eq_zero.mp hr1 with h11 | h12 <;> rcases mul_eq_zero.mp hr2 with h21 | h22
  · exact absurd (sub_eq_zero.mp h11 |>.trans (sub_eq_zero.mp h21).symm) hx
  · rw [sub_eq_zero.mp h11, sub_eq_zero.mp h22]
  · rw [sub_eq_zero.mp h12, sub_eq_zero.mp h21, pair_comm]
  · exact absurd (sub_eq_zero.mp h12 |>.trans (sub_eq_zero.mp h22).symm) hx

/-- Intersection count of the secant `y = (x₁ + x₂) x - x₁ x₂` with `parabolaV2 F` equals
`quadraticChar F ((x₁ - x₂)^2 - 4) + 1`. -/
theorem card_inter_nonVerticalLine_parabolaV2 (hF : ringChar F ≠ 2) (x₁ x₂ : F) :
    (#(nonVerticalLine (x₁ + x₂) (-(x₁ * x₂)) ∩ parabolaV2 F) : ℤ) =
      quadraticChar F ((x₁ - x₂) ^ 2 - 4) + 1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  let σ : F ≃ F := (Equiv.mulLeft₀ (2 : F) h2).trans (Equiv.subRight (x₁ + x₂))
  have hbij : #(nonVerticalLine (x₁ + x₂) (-(x₁ * x₂)) ∩ parabolaV2 F) =
      #{w : F | w ^ 2 = (x₁ - x₂) ^ 2 - 4}.toFinset := by
    refine card_bij (fun p _ ↦ σ p.1) ?_ ?_ ?_
    · intro p hp
      rw [mem_inter, mem_nonVerticalLine_iff, mem_parabolaV2_iff] at hp
      rw [Set.mem_toFinset, Set.mem_ofPred_eq]
      simp only [σ, Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.subRight_apply]
      linear_combination 4 * (hp.1 - hp.2)
    · intro p₁ hp₁ p₂ hp₂ hEq
      rw [mem_inter, mem_parabolaV2_iff] at hp₁ hp₂
      have hx : p₁.1 = p₂.1 := σ.injective hEq
      exact Prod.ext hx (by rw [hp₁.2, hp₂.2, hx])
    · intro w hw
      rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hw
      refine ⟨(σ.symm w, (σ.symm w) ^ 2 + 1), ?_, σ.apply_symm_apply w⟩
      rw [mem_inter, mem_nonVerticalLine_iff, mem_parabolaV2_iff]
      refine ⟨?_, rfl⟩
      have hsw : 2 * σ.symm w - (x₁ + x₂) = w := by simpa [σ] using σ.apply_symm_apply w
      have hsq : (2 * σ.symm w - (x₁ + x₂)) ^ 2 = (x₁ - x₂) ^ 2 - 4 := by rw [hsw, hw]
      have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
      exact mul_left_cancel₀ h4 (by linear_combination hsq)
  rw [hbij, quadraticChar_card_sqrts hF]

/-- Every secant line meeting `parabolaV2 F` meets it in either `1` or `2` points, so
`N(F) = N_two(F) + N_one(F)` for every odd-characteristic finite field `F`. -/
theorem intersectingSecantCount_eq_twoPoint_add_tangent (hF : ringChar F ≠ 2) :
    intersectingSecantCount F = twoPointSecantCount F + tangentSecantCount F := by
  rw [intersectingSecantCount_def, twoPointSecantCount_def, tangentSecantCount_def]
  have hle : ∀ L ∈ parabolaSecantLines F, #(L ∩ parabolaV2 F) ≤ 2 := fun L hL ↦ by
    rcases secantLine_eq_nonVerticalLine_of_mem hL with ⟨x₁, _, x₂, _, _, rfl⟩
    have hc := card_inter_nonVerticalLine_parabolaV2 hF x₁ x₂
    rcases quadraticChar_isQuadratic F ((x₁ - x₂) ^ 2 - 4) with h | h | h <;> rw [h] at hc <;> omega
  have hpart : (parabolaSecantLines F).filter (fun L ↦ (L ∩ parabolaV2 F).Nonempty) =
      (parabolaSecantLines F).filter (fun L ↦ #(L ∩ parabolaV2 F) = 2) ∪
        (parabolaSecantLines F).filter (fun L ↦ #(L ∩ parabolaV2 F) = 1) := by
    ext L
    rw [mem_union, mem_filter, mem_filter, mem_filter, ← card_pos]
    constructor
    · rintro ⟨hL, hpos⟩
      have hL2 := hle L hL
      have h12 : #(L ∩ parabolaV2 F) = 2 ∨ #(L ∩ parabolaV2 F) = 1 := by omega
      exact h12.elim (fun h ↦ Or.inl ⟨hL, h⟩) (fun h ↦ Or.inr ⟨hL, h⟩)
    · rintro (⟨hL, h2⟩ | ⟨hL, h1⟩) <;> exact ⟨hL, by omega⟩
  have hdisj : Disjoint
      ((parabolaSecantLines F).filter fun L ↦ #(L ∩ parabolaV2 F) = 2)
      ((parabolaSecantLines F).filter fun L ↦ #(L ∩ parabolaV2 F) = 1) :=
    Finset.disjoint_filter.mpr fun _ _ h2 h1 ↦ by omega
  rw [hpart, card_union_of_disjoint hdisj]

private lemma filter_secant_eq_powersetCard_filter
    (P : Finset (F × F) → Prop) [DecidablePred P]
    (Q : F → F → Prop) [DecidableRel Q]
    (hQsymm : ∀ x₁ x₂ : F, Q x₁ x₂ → Q x₂ x₁)
    (hPQ : ∀ x₁ x₂ : F, x₁ ≠ x₂ →
      (P (nonVerticalLine (x₁ + x₂) (-(x₁ * x₂))) ↔ Q x₁ x₂)) :
    #((parabolaSecantLines F).filter P) =
      #(((squareFinset F).powersetCard 2).filter fun s ↦
        ∃ x₁ ∈ s, ∃ x₂ ∈ s, x₁ ≠ x₂ ∧ Q x₁ x₂) := by
  classical
  have hex : ∀ s ∈ (squareFinset F).powersetCard 2, ∃ a b : F, a ≠ b ∧ s = {a, b} :=
    fun s hs ↦ card_eq_two.mp (mem_powersetCard.mp hs).2
  choose a b hab hsab using hex
  refine (card_bij
    (fun s hs ↦ nonVerticalLine
      (a s (mem_filter.mp hs).1 + b s (mem_filter.mp hs).1)
      (-(a s (mem_filter.mp hs).1 * b s (mem_filter.mp hs).1)))
    ?_ ?_ ?_).symm
  · intro s hs
    rcases mem_filter.mp hs with ⟨hsP, x₁, hx₁, x₂, hx₂, hne, hQ⟩
    have hsub := (mem_powersetCard.mp hsP).1
    have hs_eq := hsab s hsP
    have hma : a s hsP ∈ squareFinset F :=
      hsub ((Finset.ext_iff.mp hs_eq (a s hsP)).mpr (mem_insert_self _ _))
    have hmb : b s hsP ∈ squareFinset F :=
      hsub ((Finset.ext_iff.mp hs_eq (b s hsP)).mpr (mem_insert_of_mem (mem_singleton_self _)))
    refine mem_filter.mpr ⟨nonVerticalLine_secant_mem hma hmb (hab s hsP), ?_⟩
    rw [hPQ _ _ (hab s hsP)]
    have hmem1 : x₁ = a s hsP ∨ x₁ = b s hsP := by
      have hx₁' : x₁ ∈ ({a s hsP, b s hsP} : Finset F) := by rwa [← hs_eq]
      exact mem_insert.mp hx₁' |>.imp id (fun h ↦ mem_singleton.mp h)
    have hmem2 : x₂ = a s hsP ∨ x₂ = b s hsP := by
      have hx₂' : x₂ ∈ ({a s hsP, b s hsP} : Finset F) := by rwa [← hs_eq]
      exact mem_insert.mp hx₂' |>.imp id (fun h ↦ mem_singleton.mp h)
    rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
    · exact absurd rfl hne
    · exact hQ
    · exact hQsymm _ _ hQ
    · exact absurd rfl hne
  · intro s₁ hs₁ s₂ hs₂ hEq
    have hset := nonVerticalLine_secant_injOn (hab s₁ (mem_filter.mp hs₁).1) hEq
    rwa [← hsab s₁ (mem_filter.mp hs₁).1, ← hsab s₂ (mem_filter.mp hs₂).1] at hset
  · intro L hL
    rcases mem_filter.mp hL with ⟨hLsec, hLP⟩
    rcases secantLine_eq_nonVerticalLine_of_mem hLsec with ⟨x₁, hx₁, x₂, hx₂, hne, rfl⟩
    have hsP : ({x₁, x₂} : Finset F) ∈ (squareFinset F).powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hx₁, singleton_subset_iff.mpr hx₂⟩,
        card_pair hne⟩
    refine ⟨{x₁, x₂}, mem_filter.mpr ⟨hsP, x₁, mem_insert_self _ _, x₂,
      mem_insert_of_mem (mem_singleton_self _), hne, (hPQ x₁ x₂ hne).mp hLP⟩, ?_⟩
    rcases pair_eq_pair_iff_local.mp (hsab {x₁, x₂} hsP).symm with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, add_comm, mul_comm]

/-- Bijection between tangent secants (`tangentSecantCount F`) and `2`-element subsets `{x₁, x₂}`
of `squareFinset F` with `(x₁ - x₂)^2 - 4 = 0`. -/
theorem tangentSecantCount_eq_card_powersetCard (hF : ringChar F ≠ 2) :
    tangentSecantCount F =
      #(((squareFinset F).powersetCard 2).filter fun s ↦
        ∃ x₁ ∈ s, ∃ x₂ ∈ s, x₁ ≠ x₂ ∧ (x₁ - x₂) ^ 2 - 4 = 0) := by
  rw [tangentSecantCount_def]
  refine filter_secant_eq_powersetCard_filter
    (fun L ↦ #(L ∩ parabolaV2 F) = 1) (fun x₁ x₂ ↦ (x₁ - x₂) ^ 2 - 4 = 0)
    (fun x₁ x₂ h ↦ by rwa [show (x₂ - x₁) ^ 2 - 4 = (x₁ - x₂) ^ 2 - 4 by ring])
    (fun x₁ x₂ _ ↦ ?_)
  have hc := card_inter_nonVerticalLine_parabolaV2 hF x₁ x₂
  rw [← quadraticChar_eq_zero_iff (F := F)]
  rcases quadraticChar_isQuadratic F ((x₁ - x₂) ^ 2 - 4) with h | h | h <;> rw [h] at hc ⊢ <;> omega

/-- Bijection between intersecting secants (`intersectingSecantCount F`) and `2`-element subsets
`{x₁, x₂}` of `squareFinset F` with `IsSquare ((x₁ - x₂)^2 - 4)`. -/
theorem intersectingSecantCount_eq_card_powersetCard (hF : ringChar F ≠ 2) :
    intersectingSecantCount F =
      #(((squareFinset F).powersetCard 2).filter fun s ↦
        ∃ x₁ ∈ s, ∃ x₂ ∈ s, x₁ ≠ x₂ ∧ IsSquare ((x₁ - x₂) ^ 2 - 4)) := by
  rw [intersectingSecantCount_def]
  refine filter_secant_eq_powersetCard_filter
    (fun L ↦ (L ∩ parabolaV2 F).Nonempty) (fun x₁ x₂ ↦ IsSquare ((x₁ - x₂) ^ 2 - 4))
    (fun x₁ x₂ h ↦ by rwa [show (x₂ - x₁) ^ 2 - 4 = (x₁ - x₂) ^ 2 - 4 by ring])
    (fun x₁ x₂ _ ↦ ?_)
  rw [← card_pos]
  have hc := card_inter_nonVerticalLine_parabolaV2 hF x₁ x₂
  by_cases hz : (x₁ - x₂) ^ 2 - 4 = 0
  · rw [hz, quadraticChar_zero] at hc; exact ⟨fun _ ↦ hz ▸ IsSquare.zero, fun _ ↦ by omega⟩
  · rw [← quadraticChar_one_iff_isSquare hz]
    rcases quadraticChar_dichotomy hz with h | h <;> rw [h] at hc ⊢ <;> omega

end SecantBijection

end Papers.arxiv_2504_16973
