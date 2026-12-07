module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jozsef Solymosi, "On the Turán number of the $G_{3\times 3}$ in linear hypergraphs",
arXiv:2504.16973v3, https://arxiv.org/abs/2504.16973. Original paper copyright (c) 2025 Jozsef
Solymosi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2504_16973.AppendixSecants

import PaperLib.NumberTheory.LegendreSymbol.QuadraticDiffSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
# Appendix Exact Secant-Count Identities via Quadratic Character Sums

Formalization of the finite-field quadratic-character calculations and repaired exact formulas for
`tangentSecantCount F` ($N_{\mathrm{one}}(F)$), `twoPointSecantCount F` ($N_{\mathrm{two}}(F)$),
and `intersectingSecantCount F` ($N(F)$) from the Appendix (`main.tex`, lines 341--398) of
József Solymosi, *On the Turán number of the $G_{3\times 3}$ in linear hypergraphs*
(`arXiv:2504.16973v3`):

1. **Square-abscissa subset size and secant count (`main.tex`, line 193 & Section 5)**:
   `card_squareFinset_mul_two`, `card_squareParabola` (`2 * |S| = |F| + 1`), and
   `card_parabolaSecantLines` (`|parabolaSecantLines F| = |S|.choose 2`).
2. **Off-diagonal character sum**: `sum_ne_quadraticChar_sq_sub_sq_sub_four` and
   `card_filter_ne_prod` (`∑_{a ≠ b} χ((a^2 - b^2)^2 - 4) = -(|F| - 1)` and
   `#{(a, b) : a ≠ b} = |F|(|F| - 1)`).
3. **Repaired tangent-secant formula**: `four_mul_tangentSecantCount`
   (`4 * tangentSecantCount F = |F| + 1 + χ(2) + χ(-2)`).
4. **Repaired general, residue-class, and asymptotic half-density formulas for `N(F)` and
   `N_two(F)`**: `sixteen_mul_intersectingSecantCount`,
   `sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_three` (`16 * N(F) = (|F| + 1)^2`),
   `sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_one`,
   `sixteen_mul_twoPointSecantCount_of_card_mod_four_eq_three`,
   `sixteen_mul_twoPointSecantCount_of_card_mod_four_eq_one`, and
   `sixteen_mul_intersectingSecantCount_bounds`
   (`(|F| - 1)^2 - 6 ≤ 16 * N(F) ≤ (|F| + 1)^2 + 6`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2504_16973`:

- `card_squareFinset_mul_two`, `card_squareParabola`, `card_parabolaSecantLines`
- `sum_ne_quadraticChar_sq_sub_sq_sub_four`, `card_filter_ne_prod`
- `four_mul_tangentSecantCount`, `sixteen_mul_intersectingSecantCount`
- `sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_three`,
  `sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_one`
- `sixteen_mul_twoPointSecantCount_of_card_mod_four_eq_three`,
  `sixteen_mul_twoPointSecantCount_of_card_mod_four_eq_one`
- `sixteen_mul_intersectingSecantCount_bounds`

## Source correspondence

- `main.tex` (Section 2, line 193 & Section 5, Appendix,
  lines 341--398):
  - Deterministic square-abscissa subset $S = \{(a^2, a^4) : a \in F\}$ size and total secant
    count (line 193 & lines 297--305): `card_squareFinset_mul_two`, `card_squareParabola`,
    `card_parabolaSecantLines`.
  - Off-diagonal character sum (lines 350--360): `sum_ne_quadraticChar_sq_sub_sq_sub_four`,
    `card_filter_ne_prod`.
  - Tangent secants (lines 364--383): `four_mul_tangentSecantCount`.
  - Final step for $N(p)$ and $N_{\mathrm{two}}(p)$ and asymptotic half-density of secants
    meeting $V_2$ (line 193 & lines 385--398):
    `sixteen_mul_intersectingSecantCount`,
    `sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_three`,
    `sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_one`,
    `sixteen_mul_twoPointSecantCount_of_card_mod_four_eq_three`,
    `sixteen_mul_twoPointSecantCount_of_card_mod_four_eq_one`,
    `sixteen_mul_intersectingSecantCount_bounds`.

## Formalization Notes

See `Papers/arxiv_2504_16973/AppendixCounterexamples.lean` and `Papers/arxiv_2504_16973/README.md`
(`## Formalization Notes`) for concrete counterexamples to the un-repaired formulas in
`main.tex`, lines 342--398.
-/

public section

namespace Papers.arxiv_2504_16973

open Finset

section AppendixIdentities

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Evaluation of the off-diagonal sum `∑_{a ≠ b} χ((a^2 - b^2)^2 - 4) = -(|F| - 1)`
(`main.tex`, line 356), together with `#{(a, b) : a ≠ b} = |F| * (|F| - 1)` (explaining the
missing factor of `p` in line 360). -/
theorem sum_ne_quadraticChar_sq_sub_sq_sub_four (hF : ringChar F ≠ 2) :
    ∑ p ∈ (univ ×ˢ univ).filter (fun p : F × F ↦ p.1 ≠ p.2),
        quadraticChar F ((p.1 ^ 2 - p.2 ^ 2) ^ 2 - 4) =
      -((Fintype.card F : ℤ) - 1) := by
  have hdiag : (∑ a : F, ∑ b : F, quadraticChar F ((a ^ 2 - b ^ 2) ^ 2 - 4)) =
      (∑ p ∈ (univ ×ˢ univ).filter (fun p : F × F ↦ p.1 ≠ p.2),
        quadraticChar F ((p.1 ^ 2 - p.2 ^ 2) ^ 2 - 4)) +
        (Fintype.card F : ℤ) * quadraticChar F (-1) := by
    rw [← Fintype.sum_prod_type', ← univ_product_univ,
      ← sum_filter_add_sum_filter_not (univ ×ˢ univ) (fun p : F × F ↦ p.1 ≠ p.2)]
    congr 1
    have hdiag_set : (univ ×ˢ univ).filter (fun p : F × F ↦ ¬ p.1 ≠ p.2) =
        univ.image (fun a : F ↦ (a, a)) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_univ, true_and, not_not, mem_image, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨a, rfl, h⟩, fun ⟨x, hx1, hx2⟩ ↦ hx1.symm.trans hx2⟩
    rw [hdiag_set, sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    have hterm : ∀ x : F, quadraticChar F ((x ^ 2 - x ^ 2) ^ 2 - 4) = quadraticChar F (-1) :=
      fun x ↦ by
        rw [sub_self, zero_pow two_ne_zero, zero_sub, show (-4 : F) = (-1 : F) * 2 ^ 2 by ring,
          map_mul, quadraticChar_sq_one' (Ring.two_ne_zero hF), mul_one]
    rw [sum_congr rfl fun x _ ↦ hterm x, sum_const, card_univ, nsmul_eq_mul]
  rw [FiniteField.sum_sum_quadraticChar_sq_sub_sq_sub_four hF] at hdiag; linarith

/-- The number of ordered pairs `(a, b) ∈ F × F` with `a ≠ b` is `|F| * (|F| - 1)`. -/
theorem card_filter_ne_prod :
    #((univ ×ˢ univ).filter (fun p : F × F ↦ p.1 ≠ p.2)) =
      Fintype.card F * (Fintype.card F - 1) := by
  have hsplit := (univ ×ˢ univ).card_filter_add_card_filter_not (fun p : F × F ↦ p.1 ≠ p.2)
  have hset : (univ ×ˢ univ).filter (fun p : F × F ↦ ¬ p.1 ≠ p.2) =
      univ.image (fun a : F ↦ (a, a)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_univ, true_and, not_not, mem_image, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨a, rfl, h⟩, fun ⟨x, hx1, hx2⟩ ↦ hx1.symm.trans hx2⟩
  rw [hset, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    card_product, card_univ] at hsplit
  have hmul : Fintype.card F * Fintype.card F =
      Fintype.card F * (Fintype.card F - 1) + Fintype.card F := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := F)).ne'
    rw [hn]; simp [Nat.mul_succ]
  omega

private lemma quadraticChar_add_one_eq_ite (x : F) :
    quadraticChar F x + 1 = if x ∈ squareFinset F then (if x = 0 then (1 : ℤ) else 2) else 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hsq : IsSquare x
    · have hm : x ∈ squareFinset F := (mem_squareFinset_iff F).mpr hsq
      simp [hm, hx, (quadraticChar_one_iff_isSquare hx).mpr hsq]
    · have hm : x ∉ squareFinset F := by simpa using hsq
      simp [hm, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]

private lemma pair_eq_pair_iff_id {α : Type*} [DecidableEq α] {a b c d : α} :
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

/-- **Repaired Tangent-Secant Formula (`main.tex`, lines 377--383)**: in every finite field `F` of
odd characteristic, `4 * tangentSecantCount F = |F| + 1 + χ(2) + χ(-2)`. -/
theorem four_mul_tangentSecantCount (hF : ringChar F ≠ 2) :
    4 * (tangentSecantCount F : ℤ) =
      (Fintype.card F : ℤ) + 1 + quadraticChar F 2 + quadraticChar F (-2) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hbij : tangentSecantCount F = #{x : F | IsSquare x ∧ IsSquare (x + 2)} := by
    rw [tangentSecantCount_eq_card_powersetCard hF]
    refine (card_bij (fun x _ ↦ {x, x + 2}) ?_ ?_ ?_).symm
    · intro x hx
      rw [mem_filter] at hx
      have hne : x ≠ x + 2 := fun h ↦ h2 (by linear_combination -h)
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨insert_subset_iff.mpr ⟨(mem_squareFinset_iff F).mpr hx.2.1,
        singleton_subset_iff.mpr ((mem_squareFinset_iff F).mpr hx.2.2)⟩, card_pair hne⟩,
        x, mem_insert_self _ _, x + 2, mem_insert_of_mem (mem_singleton_self _), hne, by ring⟩
    · intro x _ y _ hEq
      rcases pair_eq_pair_iff_id.mp hEq with ⟨hxy, _⟩ | ⟨h1, h2'⟩
      · exact hxy
      · exact absurd (by linear_combination h2' - h1 : (4 : F) = 0) h4
    · intro s hs
      rw [mem_filter, mem_powersetCard] at hs
      rcases hs with ⟨⟨hs_sub, hscard⟩, x₁, hx₁, x₂, hx₂, hne, hdiff⟩
      have hs_eq : s = {x₁, x₂} := (eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hx₁, singleton_subset_iff.mpr hx₂⟩)
        (by rw [hscard, card_pair hne])).symm
      rw [show (x₁ - x₂) ^ 2 - 4 = (x₁ - x₂ - 2) * (x₁ - x₂ + 2) by ring, mul_eq_zero] at hdiff
      rcases hdiff with h | h
      · have hx1 : x₁ = x₂ + 2 := by linear_combination h
        refine ⟨x₂, mem_filter.mpr ⟨mem_univ x₂, (mem_squareFinset_iff F).mp (hs_sub hx₂),
          hx1 ▸ (mem_squareFinset_iff F).mp (hs_sub hx₁)⟩, ?_⟩
        rw [hs_eq, hx1, pair_comm]
      · have hx2 : x₂ = x₁ + 2 := by linear_combination -h
        refine ⟨x₁, mem_filter.mpr ⟨mem_univ x₁, (mem_squareFinset_iff F).mp (hs_sub hx₁),
          hx2 ▸ (mem_squareFinset_iff F).mp (hs_sub hx₂)⟩, ?_⟩
        rw [hs_eq, hx2]
  have hpoint : ∀ x : F,
      4 * (if IsSquare x ∧ IsSquare (x + 2) then (1 : ℤ) else 0) =
        (1 + quadraticChar F x) * (1 + quadraticChar F (x + 2)) +
          (if x = 0 then 1 + quadraticChar F 2 else 0) +
          (if x = -2 then 1 + quadraticChar F (-2) else 0) := fun x ↦ by
    have hqc : ∀ y : F, 1 + quadraticChar F y =
        if IsSquare y then (if y = 0 then (1 : ℤ) else 2) else 0 := fun y ↦ by
      rw [add_comm, quadraticChar_add_one_eq_ite]; simp
    have hne02 : (0 : F) ≠ -2 := fun h ↦ h2 (by linear_combination h)
    have hadd0 : x + 2 = 0 ↔ x = -2 := ⟨fun h ↦ by linear_combination h, fun h ↦ by rw [h]; ring⟩
    rw [hqc x, hqc (x + 2)]
    by_cases hx0 : x = 0
    · subst hx0
      by_cases hs2 : IsSquare (2 : F) <;>
        simp [hs2, hne02, h2, (quadraticChar_one_iff_isSquare h2).mpr,
          quadraticChar_neg_one_iff_not_isSquare.mpr]
    · by_cases hx2 : x = -2
      · subst hx2
        have hneg2 : (-2 : F) ≠ 0 := neg_ne_zero.mpr h2
        by_cases hsn2 : IsSquare (-2 : F) <;>
          simp [hsn2, hx0, (quadraticChar_one_iff_isSquare hneg2).mpr,
            quadraticChar_neg_one_iff_not_isSquare.mpr]
      · have hx2ne : x + 2 ≠ 0 := fun h ↦ hx2 (hadd0.mp h)
        by_cases hs1 : IsSquare x <;> by_cases hs2 : IsSquare (x + 2) <;>
          simp [hx0, hx2, hx2ne, hs1, hs2]
  have hsum_char :
      ∑ x : F, (1 + quadraticChar F x) * (1 + quadraticChar F (x + 2)) =
        (Fintype.card F : ℤ) - 1 := by
    have hexp : ∀ x : F, (1 + quadraticChar F x) * (1 + quadraticChar F (x + 2)) =
        1 + quadraticChar F x + quadraticChar F (x + 2) + quadraticChar F (x * (x + 2)) :=
      fun x ↦ by rw [map_mul]; ring
    simp_rw [hexp, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
      quadraticChar_sum_zero hF]
    have hshift : ∑ x : F, quadraticChar F (x + 2) = 0 :=
      (Fintype.sum_equiv (Equiv.addRight (2 : F)) _ (quadraticChar F) fun _ ↦ rfl).trans
        (quadraticChar_sum_zero hF)
    rw [hshift, FiniteField.sum_quadraticChar_mul_add_self hF 2]; simp [h2]; ring
  have hLHS : 4 * (tangentSecantCount F : ℤ) =
      ∑ x : F, 4 * (if IsSquare x ∧ IsSquare (x + 2) then (1 : ℤ) else 0) := by
    rw [hbij, ← mul_sum, card_eq_sum_ones, sum_filter]; simp
  rw [hLHS, sum_congr rfl fun x _ ↦ hpoint x, sum_add_distrib, sum_add_distrib, hsum_char]
  simp only [sum_ite_eq', mem_univ, ite_true]; ring

private lemma sum_fib_sq (hF : ringChar F ≠ 2) (f : F → ℤ) :
    ∑ a : F, f (a ^ 2) = ∑ x : F, (quadraticChar F x + 1) * f x := by
  rw [← sum_fiberwise univ (fun a : F ↦ a ^ 2) (fun a ↦ f (a ^ 2))]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_congr rfl fun a ha ↦ by rw [(mem_filter.mp ha).2], sum_const,
    ← quadraticChar_card_sqrts hF x, Set.toFinset_ofPred, nsmul_eq_mul]

private lemma two_mul_ite_ne_and_isSquare {c z : F} (hcz : c = 0 → z = -4)
    (hneg4 : (-4 : F) ≠ 0) (hχneg4 : quadraticChar F (-4) = quadraticChar F (-1)) :
    2 * (if c ≠ 0 ∧ IsSquare z then (1 : ℤ) else 0) =
      1 + quadraticChar F z + (if z = 0 then (1 : ℤ) else 0) -
        (if c = 0 then 1 + quadraticChar F (-1) else 0) := by
  by_cases hc : c = 0
  · simp [hc, hcz hc, hχneg4, hneg4]
  · by_cases hz : z = 0
    · simp [hc, hz, IsSquare.zero]
    · by_cases hsq : IsSquare z
      · simp [hc, hz, hsq, (quadraticChar_one_iff_isSquare hz).mpr hsq]
      · simp [hc, hz, hsq, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]

private lemma sum_sq_indicator_eq_sum_pairs (hF : ringChar F ≠ 2) :
    (∑ a : F, ∑ b : F,
      if a ^ 2 ≠ b ^ 2 ∧ IsSquare ((a ^ 2 - b ^ 2) ^ 2 - 4) then (1 : ℤ) else 0) =
      8 * (intersectingSecantCount F : ℤ) -
        2 * ∑ b : F, (if b ≠ 0 ∧ IsSquare (b ^ 4 - 4) then (1 : ℤ) else 0) := by
  let g : F → F → ℤ := fun x y ↦ if x ≠ y ∧ IsSquare ((x - y) ^ 2 - 4) then 1 else 0
  have hfib : (∑ a : F, ∑ b : F, g (a ^ 2) (b ^ 2)) =
      ∑ x : F, ∑ y : F, (quadraticChar F x + 1) * (quadraticChar F y + 1) * g x y := by
    rw [sum_congr rfl fun a _ ↦ sum_fib_sq hF (g (a ^ 2))]
    rw [sum_fib_sq hF (fun x ↦ ∑ y : F, (quadraticChar F y + 1) * g x y)]
    refine sum_congr rfl fun x _ ↦ ?_; rw [mul_sum]; exact sum_congr rfl fun y _ ↦ by ring
  have hsplit_xy : ∀ x y : F,
      (quadraticChar F x + 1) * (quadraticChar F y + 1) * g x y =
        if x ∈ squareFinset F ∧ y ∈ squareFinset F then
          4 * g x y - (if x = 0 then 2 * g 0 y else 0) - (if y = 0 then 2 * g x 0 else 0)
        else 0 := fun x y ↦ by
    rw [quadraticChar_add_one_eq_ite x, quadraticChar_add_one_eq_ite y]
    by_cases hxy : x = y
    · subst hxy
      have hg0 : g x x = 0 := by simp [g]
      by_cases hx0 : x = 0
      · subst hx0; simp [hg0]
      · simp [hg0, hx0]
    · by_cases hxs : x ∈ squareFinset F <;> by_cases hys : y ∈ squareFinset F <;>
        by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
      all_goals try exact absurd (hx0.trans hy0.symm) hxy
      all_goals simp [hxs, hys, hx0, hy0]
      all_goals ring
  have hsum_xy : (∑ x : F, ∑ y : F,
      (quadraticChar F x + 1) * (quadraticChar F y + 1) * g x y) =
      4 * (∑ x ∈ squareFinset F, ∑ y ∈ squareFinset F, g x y) -
        4 * (∑ y ∈ squareFinset F, g 0 y) := by
    simp_rw [hsplit_xy]
    have hclean : (∑ x : F, ∑ y : F,
        if x ∈ squareFinset F ∧ y ∈ squareFinset F then
          4 * g x y - (if x = 0 then 2 * g 0 y else 0) - (if y = 0 then 2 * g x 0 else 0)
        else 0) =
        ∑ x ∈ squareFinset F, ∑ y ∈ squareFinset F,
          (4 * g x y - (if x = 0 then 2 * g 0 y else 0) - (if y = 0 then 2 * g x 0 else 0)) := by
      rw [← Fintype.sum_prod_type', sum_ite, sum_const_zero, add_zero]
      have hinter : univ.filter (fun p : F × F ↦ p.1 ∈ squareFinset F ∧ p.2 ∈ squareFinset F) =
          squareFinset F ×ˢ squareFinset F := by ext ⟨x, y⟩; simp
      rw [hinter, sum_product]
    have hsymm_g : ∀ x : F, g x 0 = g 0 x := fun x ↦ by
      simp only [g, ne_comm, show (x - 0) ^ 2 - 4 = (0 - x) ^ 2 - 4 by ring]
    have h0_mem : (0 : F) ∈ squareFinset F := (mem_squareFinset_iff F).mpr IsSquare.zero
    rw [hclean]; simp_rw [sum_sub_distrib, ← mul_sum]
    have hsum1 : (∑ x ∈ squareFinset F, ∑ y ∈ squareFinset F, if x = 0 then 2 * g 0 y else 0) =
        2 * ∑ y ∈ squareFinset F, g 0 y := by
      have hterm : ∀ x ∈ squareFinset F,
          (∑ y ∈ squareFinset F, if x = 0 then 2 * g 0 y else 0) =
            if x = 0 then 2 * ∑ y ∈ squareFinset F, g 0 y else 0 := fun x _ ↦ by
        split_ifs <;> simp [mul_sum]
      rw [sum_congr rfl hterm, sum_ite_eq']; simp [h0_mem]
    have hsum2 : (∑ x ∈ squareFinset F, ∑ y ∈ squareFinset F, if y = 0 then 2 * g x 0 else 0) =
        2 * ∑ x ∈ squareFinset F, g 0 x := by
      simp_rw [sum_ite_eq', hsymm_g]; simp [h0_mem, mul_sum]
    rw [hsum1, hsum2]; ring
  have hS_pairs : (∑ x ∈ squareFinset F, ∑ y ∈ squareFinset F, g x y) =
      2 * (intersectingSecantCount F : ℤ) := by
    rw [intersectingSecantCount_eq_card_powersetCard hF]
    have hdiag0 : (∑ x ∈ squareFinset F, ∑ y ∈ squareFinset F, g x y) =
        ∑ p ∈ (squareFinset F ×ˢ squareFinset F).filter (fun p ↦ p.1 ≠ p.2), g p.1 p.2 := by
      rw [← sum_product', sum_filter]
      refine sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_; by_cases hxy : x = y <;> simp [g, hxy]
    have hpart : (∑ p ∈ (squareFinset F ×ˢ squareFinset F).filter (fun p ↦ p.1 ≠ p.2),
        g p.1 p.2) =
        ∑ s ∈ (squareFinset F).powersetCard 2,
          if ∃ x₁ ∈ s, ∃ x₂ ∈ s, x₁ ≠ x₂ ∧ IsSquare ((x₁ - x₂) ^ 2 - 4) then (2 : ℤ) else 0 := by
      rw [← sum_fiberwise_of_maps_to (t := (squareFinset F).powersetCard 2)
        (g := fun p : F × F ↦ ({p.1, p.2} : Finset F))
        (fun ⟨x, y⟩ hp ↦ mem_powersetCard.mpr
          ⟨insert_subset_iff.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1,
            singleton_subset_iff.mpr (mem_product.mp (mem_filter.mp hp).1).2⟩,
            card_pair (mem_filter.mp hp).2⟩)]
      refine sum_congr rfl fun s hs ↦ ?_; rw [filter_filter]
      rcases card_eq_two.mp (mem_powersetCard.mp hs).2 with ⟨u, v, huv, rfl⟩
      have hset : (squareFinset F ×ˢ squareFinset F).filter
          (fun p ↦ p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset F) = {u, v}) = {(u, v), (v, u)} := by
        ext ⟨x, y⟩
        simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq,
          pair_eq_pair_iff_id]
        have hu := (mem_powersetCard.mp hs).1 (mem_insert_self _ _)
        have hv := (mem_powersetCard.mp hs).1 (mem_insert_of_mem (mem_singleton_self _))
        constructor
        · rintro ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> [exact Or.inl ⟨rfl, rfl⟩;
            exact Or.inr ⟨rfl, rfl⟩]
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hu, hv⟩, huv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hv, hu⟩, huv.symm, Or.inr ⟨rfl, rfl⟩⟩
      have hgsym : g v u = g u v := by
        simp only [g, ne_comm, show (v - u) ^ 2 - 4 = (u - v) ^ 2 - 4 by ring]
      have hsym_sq : ∀ a b : F, (a - b) ^ 2 - 4 = (b - a) ^ 2 - 4 := fun a b ↦ by ring
      have hif : (∃ x₁ ∈ ({u, v} : Finset F), ∃ x₂ ∈ ({u, v} : Finset F),
          x₁ ≠ x₂ ∧ IsSquare ((x₁ - x₂) ^ 2 - 4)) ↔ IsSquare ((u - v) ^ 2 - 4) := by
        constructor
        · rintro ⟨x₁, hx₁, x₂, hx₂, hne, hxsq⟩
          simp only [mem_insert, mem_singleton] at hx₁ hx₂
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
          · exact absurd rfl hne
          · exact hxsq
          · rwa [hsym_sq]
          · exact absurd rfl hne
        · intro hsq
          exact ⟨u, mem_insert_self _ _, v, mem_insert_of_mem (mem_singleton_self _), huv, hsq⟩
      rw [hset, sum_pair (fun h ↦ huv (Prod.mk.inj h).1)]; dsimp only; rw [hgsym]
      by_cases hsq : IsSquare ((u - v) ^ 2 - 4)
      · have hg1 : g u v = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨huv, hsq⟩ h
        have hr1 : (if ∃ x₁ ∈ ({u, v} : Finset F), ∃ x₂ ∈ ({u, v} : Finset F),
            x₁ ≠ x₂ ∧ IsSquare ((x₁ - x₂) ^ 2 - 4) then (2 : ℤ) else 0) = 2 :=
          ite_eq_left_iff.mpr fun h ↦ absurd (hif.mpr hsq) h
        rw [hg1, hr1]; norm_num
      · have hg0 : g u v = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.2 hsq
        have hr0 : (if ∃ x₁ ∈ ({u, v} : Finset F), ∃ x₂ ∈ ({u, v} : Finset F),
            x₁ ≠ x₂ ∧ IsSquare ((x₁ - x₂) ^ 2 - 4) then (2 : ℤ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd (hif.mp h) hsq
        rw [hg0, hr0]; norm_num
    rw [hdiag0, hpart, sum_ite, sum_const, nsmul_eq_mul, sum_const_zero, add_zero]; ring
  have hb4 : 2 * (∑ y ∈ squareFinset F, g 0 y) =
      ∑ b : F, (if b ≠ 0 ∧ IsSquare (b ^ 4 - 4) then (1 : ℤ) else 0) := by
    let f : F → ℤ := fun y ↦ if y ≠ 0 ∧ IsSquare (y ^ 2 - 4) then 1 else 0
    have hfb : (∑ b : F, if b ≠ 0 ∧ IsSquare (b ^ 4 - 4) then (1 : ℤ) else 0) =
        ∑ b : F, f (b ^ 2) := sum_congr rfl fun b _ ↦ by
      simp only [f, ne_eq, sq_eq_zero_iff, show (b ^ 2) ^ 2 - 4 = b ^ 4 - 4 by ring]
    have hfy : ∑ y : F, (quadraticChar F y + 1) * f y = 2 * ∑ y ∈ squareFinset F, g 0 y := by
      have hterm : ∀ y : F, (quadraticChar F y + 1) * f y =
          if y ∈ squareFinset F then 2 * g 0 y else 0 := fun y ↦ by
        rw [quadraticChar_add_one_eq_ite y]
        by_cases hy : y = 0
        · subst hy; simp [f, g]
        · by_cases hys : y ∈ squareFinset F
          · simp [f, g, hy, hys, Ne.symm hy]
          · simp [f, hys]
      rw [sum_congr rfl fun y _ ↦ hterm y, ← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]
    rw [hfb, sum_fib_sq hF f, hfy]
  rw [hfib, hsum_xy, hS_pairs, ← hb4]; ring

private lemma card_sq_sub_sq_eq_four (hF : ringChar F ≠ 2) :
    ∑ a : F, ∑ b : F, (if (a ^ 2 - b ^ 2) ^ 2 - 4 = 0 then (1 : ℤ) else 0) =
      2 * ((Fintype.card F : ℤ) - 1) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h2neg : (2 : F) ≠ -2 := fun h ↦
    (mul_ne_zero h2 h2) (by linear_combination h : (2 : F) * 2 = 0)
  have huv : (∑ a : F, ∑ b : F, if (a ^ 2 - b ^ 2) ^ 2 - 4 = 0 then (1 : ℤ) else 0) =
      ∑ u : F, ∑ v : F, if (u * v) ^ 2 - 4 = 0 then (1 : ℤ) else 0 := by
    have h1 : ∀ a : F, (∑ b : F, if (a ^ 2 - b ^ 2) ^ 2 - 4 = 0 then (1 : ℤ) else 0) =
        ∑ v : F, if ((2 * a - v) * v) ^ 2 - 4 = 0 then (1 : ℤ) else 0 := fun a ↦
      Fintype.sum_bijective (a + ·) (Equiv.addLeft a).bijective _ _ fun b ↦ by congr 2; ring
    have h2b : ∀ v : F, (∑ a : F, if ((2 * a - v) * v) ^ 2 - 4 = 0 then (1 : ℤ) else 0) =
        ∑ u : F, if (u * v) ^ 2 - 4 = 0 then (1 : ℤ) else 0 := fun v ↦
      Fintype.sum_bijective (fun a ↦ 2 * a - v)
        ((Equiv.subRight v).bijective.comp (Equiv.mulLeft₀ (2 : F) h2).bijective) _ _ fun _ ↦ rfl
    calc (∑ a : F, ∑ b : F, if (a ^ 2 - b ^ 2) ^ 2 - 4 = 0 then (1 : ℤ) else 0)
        = ∑ v : F, ∑ a : F, if ((2 * a - v) * v) ^ 2 - 4 = 0 then (1 : ℤ) else 0 := by
          rw [sum_congr rfl fun a _ ↦ h1 a, sum_comm]
      _ = ∑ u : F, ∑ v : F, if (u * v) ^ 2 - 4 = 0 then (1 : ℤ) else 0 := by
          rw [sum_congr rfl fun v _ ↦ h2b v, sum_comm]
  have h0 : (∑ v : F, if ((0 : F) * v) ^ 2 - 4 = 0 then (1 : ℤ) else 0) = 0 := by
    have h4 : (-4 : F) ≠ 0 := by
      rw [show (-4 : F) = -(2 * 2) by ring]; exact neg_ne_zero.mpr (mul_ne_zero h2 h2)
    simp [h4]
  have hne : ∀ u ∈ univ.erase (0 : F),
      (∑ v : F, if (u * v) ^ 2 - 4 = 0 then (1 : ℤ) else 0) = 2 := fun u hu ↦ by
    have hcomp : (∑ v : F, if (u * v) ^ 2 - 4 = 0 then (1 : ℤ) else 0) =
        ∑ w : F, if w ^ 2 - 4 = 0 then (1 : ℤ) else 0 :=
      Fintype.sum_bijective (u * ·) (mulLeft_bijective₀ u (mem_erase.mp hu).1) _ _ fun _ ↦ rfl
    have hpair : univ.filter (fun w : F ↦ w ^ 2 - 4 = 0) = {2, -2} := by
      ext w; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rw [show w ^ 2 - 4 = (w - 2) * (w + 2) by ring, mul_eq_zero]
      exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (by linear_combination h))
          (fun h ↦ Or.inr (by linear_combination h)),
        fun h ↦ h.elim (fun h ↦ Or.inl (by linear_combination h))
          (fun h ↦ Or.inr (by linear_combination h))⟩
    rw [hcomp, sum_ite, sum_const, nsmul_eq_mul, mul_one, sum_const_zero, add_zero, hpair,
      card_pair h2neg]; norm_num
  rw [huv, ← add_sum_erase univ (fun u : F ↦ ∑ v : F, if (u * v) ^ 2 - 4 = 0 then (1 : ℤ) else 0)
    (mem_univ 0), h0, zero_add, sum_congr rfl hne, sum_const, card_erase_of_mem (mem_univ 0),
    card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]; ring

private lemma card_sq_eq_sq (hF : ringChar F ≠ 2) :
    ∑ a : F, ∑ b : F, (if a ^ 2 = b ^ 2 then (1 : ℤ) else 0) =
      2 * (Fintype.card F : ℤ) - 1 := by
  have hterm : ∀ a : F, (∑ b : F, if a ^ 2 = b ^ 2 then (1 : ℤ) else 0) =
      quadraticChar F (a ^ 2) + 1 := fun a ↦ by
    have hc := quadraticChar_card_sqrts hF (a ^ 2)
    rw [← hc, Set.toFinset_ofPred]; simp [eq_comm]
  have ha_sq : ∀ a : F, quadraticChar F (a ^ 2) + 1 = if a = 0 then 1 else 2 := fun a ↦ by
    by_cases ha : a = 0
    · subst ha; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), quadraticChar_sq_one' ha]; norm_num
  have h0f : (univ.filter fun a : F ↦ a = 0) = {0} := by ext x; simp
  have hne0 : (univ.filter fun a : F ↦ ¬ a = 0) = univ.erase 0 := by ext x; simp
  rw [sum_congr rfl fun a _ ↦ hterm a, sum_congr rfl fun a _ ↦ ha_sq a, sum_ite, sum_const,
    sum_const, h0f, hne0, card_singleton, card_erase_of_mem (mem_univ 0), card_univ,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]; ring

/-- **Repaired General Secant-Count Identity (`main.tex`, lines 385--398)**: in every finite field
`F` of odd characteristic, `16 * N(F)` equals
`(|F| - 1)(|F| - χ(-1)) + 2 * (|F| + ∑ x, χ(x^4 - 4) + 1 - χ(-1) + (1 + χ(-1)) * χ(2))`. -/
theorem sixteen_mul_intersectingSecantCount (hF : ringChar F ≠ 2) :
    16 * (intersectingSecantCount F : ℤ) =
      ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - quadraticChar F (-1)) +
        2 * ((Fintype.card F : ℤ) + (∑ x : F, quadraticChar F (x ^ 4 - 4)) + 1 -
          quadraticChar F (-1) + (1 + quadraticChar F (-1)) * quadraticChar F 2) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hneg4 : (-4 : F) ≠ 0 := neg_ne_zero.mpr h4
  have hχneg4 : quadraticChar F (-4) = quadraticChar F (-1) := by
    rw [show (-4 : F) = (-1 : F) * 2 ^ 2 by ring, map_mul, quadraticChar_sq_one' h2, mul_one]
  have hsum1 : 2 * (∑ a : F, ∑ b : F,
      if a ^ 2 ≠ b ^ 2 ∧ IsSquare ((a ^ 2 - b ^ 2) ^ 2 - 4) then (1 : ℤ) else 0) =
      ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - quadraticChar F (-1)) := by
    have hpt : ∀ a b : F,
        2 * (if a ^ 2 ≠ b ^ 2 ∧ IsSquare ((a ^ 2 - b ^ 2) ^ 2 - 4) then (1 : ℤ) else 0) =
          1 + quadraticChar F ((a ^ 2 - b ^ 2) ^ 2 - 4) +
            (if (a ^ 2 - b ^ 2) ^ 2 - 4 = 0 then (1 : ℤ) else 0) -
            (if a ^ 2 = b ^ 2 then 1 + quadraticChar F (-1) else 0) := fun a b ↦ by
      have h := two_mul_ite_ne_and_isSquare (c := a ^ 2 - b ^ 2) (z := (a ^ 2 - b ^ 2) ^ 2 - 4)
        (fun h ↦ by rw [h, zero_pow two_ne_zero, zero_sub]) hneg4 hχneg4
      simpa only [ne_eq, sub_eq_zero] using h
    rw [mul_sum]
    simp_rw [mul_sum, hpt, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [FiniteField.sum_sum_quadraticChar_sq_sub_sq_sub_four hF, card_sq_sub_sq_eq_four hF]
    have hdiag_sum : (∑ a : F, ∑ b : F, if a ^ 2 = b ^ 2 then 1 + quadraticChar F (-1) else 0) =
        (2 * (Fintype.card F : ℤ) - 1) * (1 + quadraticChar F (-1)) := by
      have hterm : ∀ a b : F, (if a ^ 2 = b ^ 2 then 1 + quadraticChar F (-1) else 0) =
          (if a ^ 2 = b ^ 2 then (1 : ℤ) else 0) * (1 + quadraticChar F (-1)) := fun a b ↦ by
        split_ifs <;> ring
      simp_rw [hterm, ← sum_mul, card_sq_eq_sq hF]
    rw [hdiag_sum]; ring
  have hpow4_roots : ∑ b : F, (if b ^ 4 - 4 = 0 then (1 : ℤ) else 0) =
      2 + (1 + quadraticChar F (-1)) * quadraticChar F 2 := by
    have hsplit : ∀ b : F, (if b ^ 4 - 4 = 0 then (1 : ℤ) else 0) =
        (if b ^ 2 = 2 then (1 : ℤ) else 0) + (if b ^ 2 = -2 then (1 : ℤ) else 0) := fun b ↦ by
      have hdisj : ¬ (b ^ 2 = 2 ∧ b ^ 2 = -2) := fun ⟨h1, h2'⟩ ↦
        h4 (by linear_combination h2' - h1)
      have hiff : b ^ 4 - 4 = 0 ↔ b ^ 2 = 2 ∨ b ^ 2 = -2 := by
        rw [show b ^ 4 - 4 = (b ^ 2 - 2) * (b ^ 2 + 2) by ring, mul_eq_zero]
        exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (by linear_combination h))
            (fun h ↦ Or.inr (by linear_combination h)),
          fun h ↦ h.elim (fun h ↦ Or.inl (by linear_combination h))
            (fun h ↦ Or.inr (by linear_combination h))⟩
      by_cases h1 : b ^ 2 = 2 <;> by_cases h2' : b ^ 2 = -2
      · exact absurd ⟨h1, h2'⟩ hdisj
      · have h0t : (if b ^ 4 - 4 = 0 then (1 : ℤ) else 0) = 1 := by simp [hiff.mpr (Or.inl h1)]
        have h1t : (if b ^ 2 = 2 then (1 : ℤ) else 0) = 1 := by simp [h1]
        have h2f : (if b ^ 2 = -2 then (1 : ℤ) else 0) = 0 := by simp [h2']
        rw [h0t, h1t, h2f]; ring
      · have h0t : (if b ^ 4 - 4 = 0 then (1 : ℤ) else 0) = 1 := by simp [hiff.mpr (Or.inr h2')]
        have h1f : (if b ^ 2 = 2 then (1 : ℤ) else 0) = 0 := by simp [h1]
        have h2t : (if b ^ 2 = -2 then (1 : ℤ) else 0) = 1 := by simp [h2']
        rw [h0t, h1f, h2t]; ring
      · have h0f : (if b ^ 4 - 4 = 0 then (1 : ℤ) else 0) = 0 := by
          simp [mt hiff.mp (not_or.mpr ⟨h1, h2'⟩)]
        have h1f : (if b ^ 2 = 2 then (1 : ℤ) else 0) = 0 := by simp [h1]
        have h2f : (if b ^ 2 = -2 then (1 : ℤ) else 0) = 0 := by simp [h2']
        rw [h0f, h1f, h2f]; ring
    have hc2 : ∑ b : F, (if b ^ 2 = 2 then (1 : ℤ) else 0) = quadraticChar F 2 + 1 := by
      have hc := quadraticChar_card_sqrts hF (2 : F); rw [← hc, Set.toFinset_ofPred]; simp
    have hcn2 : ∑ b : F, (if b ^ 2 = -2 then (1 : ℤ) else 0) = quadraticChar F (-2) + 1 := by
      have hc := quadraticChar_card_sqrts hF (-2 : F); rw [← hc, Set.toFinset_ofPred]; simp
    simp_rw [hsplit, sum_add_distrib]
    rw [hc2, hcn2, show (-2 : F) = -1 * 2 by ring, map_mul]; ring
  have hsum2 : 4 * (∑ b : F, if b ≠ 0 ∧ IsSquare (b ^ 4 - 4) then (1 : ℤ) else 0) =
      2 * ((Fintype.card F : ℤ) + (∑ x : F, quadraticChar F (x ^ 4 - 4)) + 1 -
        quadraticChar F (-1) + (1 + quadraticChar F (-1)) * quadraticChar F 2) := by
    have hpt : ∀ b : F,
        2 * (if b ≠ 0 ∧ IsSquare (b ^ 4 - 4) then (1 : ℤ) else 0) =
          1 + quadraticChar F (b ^ 4 - 4) + (if b ^ 4 - 4 = 0 then (1 : ℤ) else 0) -
            (if b = 0 then 1 + quadraticChar F (-1) else 0) := fun b ↦
      two_mul_ite_ne_and_isSquare (fun h ↦ by rw [h, zero_pow (by decide : 4 ≠ 0), zero_sub])
        hneg4 hχneg4
    have h42 : 4 * (∑ b : F, if b ≠ 0 ∧ IsSquare (b ^ 4 - 4) then (1 : ℤ) else 0) =
        2 * ∑ b : F, 2 * (if b ≠ 0 ∧ IsSquare (b ^ 4 - 4) then (1 : ℤ) else 0) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun b _ ↦ by ring
    rw [h42]; congr 1
    simp_rw [hpt, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
      hpow4_roots, sum_ite_eq', mem_univ, ite_true]; ring
  have hmain := congrArg (2 * ·) (sum_sq_indicator_eq_sum_pairs hF); linarith

private lemma char_neg_one_mod_four (hF : ringChar F ≠ 2) {r : ℕ}
    (h4 : Fintype.card F % 4 = r) (hr : r = 1 ∨ r = 3) :
    quadraticChar F (-1) = if r = 1 then 1 else -1 := by
  rw [quadraticChar_neg_one hF, ZMod.χ₄_nat_eq_if_mod_four]
  rcases hr with rfl | rfl <;> split_ifs <;> omega

/-- Positive confirmation of the `|F| ≡ 3 (mod 4)` branch (`main.tex`, line 395): for every finite
field `F` with `|F| ≡ 3 (mod 4)`, `16 * N(F) = (|F| + 1)^2`. -/
theorem sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_three
    (hF4 : Fintype.card F % 4 = 3) :
    16 * (intersectingSecantCount F : ℤ) = ((Fintype.card F : ℤ) + 1) ^ 2 := by
  have hF : ringChar F ≠ 2 := fun h2 ↦ by
    have heven := FiniteField.even_card_of_char_two h2; omega
  rw [sixteen_mul_intersectingSecantCount hF,
    char_neg_one_mod_four hF hF4 (Or.inr rfl),
    FiniteField.sum_quadraticChar_pow_four_sub_four_of_card_mod_four_eq_three hF4]
  norm_num; ring

/-- **Repaired `|F| ≡ 1 (mod 4)` formula (`main.tex`, line 396)**: for every finite field `F` of
odd characteristic with `|F| ≡ 1 (mod 4)`,
`16 * N(F) = |F|^2 + 2 * ∑ x, χ(x^4 - 4) + 4 * χ(2) + 1`. -/
theorem sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_one (hF : ringChar F ≠ 2)
    (hF4 : Fintype.card F % 4 = 1) :
    16 * (intersectingSecantCount F : ℤ) =
      (Fintype.card F : ℤ) ^ 2 + 2 * (∑ x : F, quadraticChar F (x ^ 4 - 4)) +
        4 * quadraticChar F 2 + 1 := by
  rw [sixteen_mul_intersectingSecantCount hF,
    char_neg_one_mod_four hF hF4 (Or.inl rfl)]; norm_num; ring

/-- **Repaired `N_two(F)` formula for `|F| ≡ 3 (mod 4)` (`main.tex`, line 360)**:
`16 * N_two(F) = (|F| + 1)(|F| - 3)`. -/
theorem sixteen_mul_twoPointSecantCount_of_card_mod_four_eq_three
    (hF4 : Fintype.card F % 4 = 3) :
    16 * (twoPointSecantCount F : ℤ) =
      ((Fintype.card F : ℤ) + 1) * ((Fintype.card F : ℤ) - 3) := by
  have hF : ringChar F ≠ 2 := fun h2 ↦ by
    have heven := FiniteField.even_card_of_char_two h2; omega
  have htan := four_mul_tangentSecantCount hF
  have hneg2 : quadraticChar F (-2) = -quadraticChar F 2 := by
    rw [show (-2 : F) = -1 * 2 by ring, map_mul,
      char_neg_one_mod_four hF hF4 (Or.inr rfl)]; norm_num
  have hN16 := sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_three hF4
  have hN_z : (intersectingSecantCount F : ℤ) =
      (twoPointSecantCount F : ℤ) + (tangentSecantCount F : ℤ) := by
    exact_mod_cast intersectingSecantCount_eq_twoPoint_add_tangent hF
  rw [hneg2] at htan; linarith

/-- **Repaired `N_two(F)` formula for `|F| ≡ 1 (mod 4)` (`main.tex`, line 360)**:
`16 * N_two(F) = |F|^2 - 4|F| + 2 * ∑ x, χ(x^4 - 4) - 4 * χ(2) - 3`. -/
theorem sixteen_mul_twoPointSecantCount_of_card_mod_four_eq_one (hF : ringChar F ≠ 2)
    (hF4 : Fintype.card F % 4 = 1) :
    16 * (twoPointSecantCount F : ℤ) =
      (Fintype.card F : ℤ) ^ 2 - 4 * (Fintype.card F : ℤ) +
        2 * (∑ x : F, quadraticChar F (x ^ 4 - 4)) - 4 * quadraticChar F 2 - 3 := by
  have htan := four_mul_tangentSecantCount hF
  have hneg2 : quadraticChar F (-2) = quadraticChar F 2 := by
    rw [show (-2 : F) = -1 * 2 by ring, map_mul,
      char_neg_one_mod_four hF hF4 (Or.inl rfl)]; norm_num
  have hN16 := sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_one hF hF4
  have hN_z : (intersectingSecantCount F : ℤ) =
      (twoPointSecantCount F : ℤ) + (tangentSecantCount F : ℤ) := by
    exact_mod_cast intersectingSecantCount_eq_twoPoint_add_tangent hF
  rw [hneg2] at htan; linarith

/-- The number of squares in a finite field `F` of odd characteristic satisfies
`2 * |squareFinset F| = |F| + 1` (`main.tex`, line 193 & Section 5). -/
theorem card_squareFinset_mul_two (hF : ringChar F ≠ 2) :
    2 * #(squareFinset F) = Fintype.card F + 1 := by
  have hsum := sum_fib_sq hF (fun _ ↦ (1 : ℤ))
  have hsplit : ∀ x : F, (quadraticChar F x + 1) * 1 =
      (if x ∈ squareFinset F then (2 : ℤ) else 0) - (if x = 0 then (1 : ℤ) else 0) := fun x ↦ by
    rw [mul_one, quadraticChar_add_one_eq_ite x]
    by_cases hx : x = 0
    · subst hx; simp [(mem_squareFinset_iff F).mpr IsSquare.zero]
    · by_cases hxs : x ∈ squareFinset F <;> simp [hx, hxs]
  simp_rw [hsplit, sum_sub_distrib] at hsum
  have h1 : (∑ x : F, if x ∈ squareFinset F then (2 : ℤ) else 0) = 2 * #(squareFinset F) := by
    rw [sum_ite, sum_const, filter_mem_eq_inter, univ_inter, sum_const_zero, add_zero, nsmul_eq_mul]
    ring
  have h2 : (∑ x : F, if x = 0 then (1 : ℤ) else 0) = 1 := by simp
  rw [h1, h2, sum_const, card_univ, nsmul_eq_mul, mul_one] at hsum
  omega

/-- The deterministic square-abscissa parabola subset `S = {(a^2, a^4) | a ∈ F}` has size
`2 * |squareParabola F| = |F| + 1` in odd characteristic (`main.tex`, line 193 & Section 5). -/
theorem card_squareParabola (hF : ringChar F ≠ 2) :
    2 * #(squareParabola F) = Fintype.card F + 1 := by
  have himg : squareParabola F = (squareFinset F).image parabolaPt := by
    ext p
    rw [mem_squareParabola_iff, mem_image]
    constructor
    · rintro ⟨hsq, hp2⟩
      exact ⟨p.1, (mem_squareFinset_iff F).mpr hsq,
        Prod.ext (parabolaPt_fst p.1) (by rw [parabolaPt_snd, hp2])⟩
    · rintro ⟨x, hx, rfl⟩
      rw [parabolaPt_fst, parabolaPt_snd]
      exact ⟨(mem_squareFinset_iff F).mp hx, rfl⟩
  rw [himg, card_image_of_injective _ parabolaPt_injective, card_squareFinset_mul_two hF]

private lemma secantLine_eq_nonVerticalLine {L : Finset (F × F)}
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

private lemma nonVerticalLine_secant_inj {x₁ x₂ y₁ y₂ : F} (hx : x₁ ≠ x₂)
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

/-- The total number of secant lines determined by distinct pairs of points of
`squareParabola F` equals `(|squareFinset F|).choose 2` (`main.tex`, line 193 & Section 5). -/
theorem card_parabolaSecantLines :
    #(parabolaSecantLines F) = (#(squareFinset F)).choose 2 := by
  rw [← card_powersetCard 2 (squareFinset F)]
  have hex : ∀ s ∈ (squareFinset F).powersetCard 2, ∃ a b : F, a ≠ b ∧ s = {a, b} :=
    fun s hs ↦ card_eq_two.mp (mem_powersetCard.mp hs).2
  choose a b hab hsab using hex
  refine (card_bij
    (fun s (hs : s ∈ (squareFinset F).powersetCard 2) ↦
      nonVerticalLine (a s hs + b s hs) (-(a s hs * b s hs))) ?_ ?_ ?_).symm
  · intro s hs
    have hsub := (mem_powersetCard.mp hs).1
    have hs_eq := hsab s hs
    have hma : a s hs ∈ squareFinset F :=
      hsub ((Finset.ext_iff.mp hs_eq (a s hs)).mpr (mem_insert_self _ _))
    have hmb : b s hs ∈ squareFinset F :=
      hsub ((Finset.ext_iff.mp hs_eq (b s hs)).mpr (mem_insert_of_mem (mem_singleton_self _)))
    exact nonVerticalLine_secant_mem hma hmb (hab s hs)
  · intro s₁ hs₁ s₂ hs₂ hEq
    have hset := nonVerticalLine_secant_inj (hab s₁ hs₁) hEq
    rwa [← hsab s₁ hs₁, ← hsab s₂ hs₂] at hset
  · intro L hL
    rcases secantLine_eq_nonVerticalLine hL with ⟨x₁, hx₁, x₂, hx₂, hne, rfl⟩
    have hs : ({x₁, x₂} : Finset F) ∈ (squareFinset F).powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hx₁, singleton_subset_iff.mpr hx₂⟩,
        card_pair hne⟩
    refine ⟨{x₁, x₂}, hs, ?_⟩
    rcases pair_eq_pair_iff_id.mp (hsab {x₁, x₂} hs).symm with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, add_comm, mul_comm]

/-- **Asymptotic half-density bounds for `N(F)` (`main.tex`, line 193 & Section 5)**: in every
finite field `F` of odd characteristic, `(|F| - 1)^2 - 6 ≤ 16 * N(F) ≤ (|F| + 1)^2 + 6`,
confirming that asymptotically half of the secant lines of `S` intersect `V_2`. -/
theorem sixteen_mul_intersectingSecantCount_bounds (hF : ringChar F ≠ 2) :
    ((Fintype.card F : ℤ) - 1) ^ 2 - 6 ≤ 16 * (intersectingSecantCount F : ℤ) ∧
      16 * (intersectingSecantCount F : ℤ) ≤ ((Fintype.card F : ℤ) + 1) ^ 2 + 6 := by
  have hcard : (1 : ℤ) ≤ (Fintype.card F : ℤ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hneg1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rcases quadraticChar_dichotomy (F := F) hneg1 with hχ | hχ
  · have hsum_lo : -(Fintype.card F : ℤ) ≤ ∑ x : F, quadraticChar F (x ^ 4 - 4) := by
      calc -(Fintype.card F : ℤ) = ∑ _x : F, (-1 : ℤ) := by
            rw [sum_const, card_univ, nsmul_eq_mul]; ring
        _ ≤ ∑ x : F, quadraticChar F (x ^ 4 - 4) := sum_le_sum fun x _ ↦ by
            rcases quadraticChar_isQuadratic F (x ^ 4 - 4) with h0 | h1 | hm1 <;> omega
    have hsum_hi : ∑ x : F, quadraticChar F (x ^ 4 - 4) ≤ (Fintype.card F : ℤ) := by
      calc ∑ x : F, quadraticChar F (x ^ 4 - 4) ≤ ∑ _x : F, (1 : ℤ) := sum_le_sum fun x _ ↦ by
            rcases quadraticChar_isQuadratic F (x ^ 4 - 4) with h0 | h1 | hm1 <;> omega
        _ = (Fintype.card F : ℤ) := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    have h2_bounds : (-1 : ℤ) ≤ quadraticChar F 2 ∧ quadraticChar F 2 ≤ 1 := by
      rcases quadraticChar_isQuadratic F 2 with h0 | h1 | hm1 <;> omega
    have hmain := sixteen_mul_intersectingSecantCount hF
    rw [hχ] at hmain
    constructor
    · nlinarith [h2_bounds.1]
    · nlinarith [h2_bounds.2]
  · have hmod : Fintype.card F % 4 = 3 := by
      rw [quadraticChar_neg_one hF, ZMod.χ₄_nat_eq_if_mod_four] at hχ
      split_ifs at hχ
      exact (by omega)
    have hmain := sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_three hmod
    exact ⟨by nlinarith, by nlinarith⟩

end AppendixIdentities

end Papers.arxiv_2504_16973
