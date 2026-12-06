module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L.
   Telek, "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.PentagonSubfiguresBase

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Figure 3.1 Pentagon Subfigures Mid: Six-Vertex Triangulation & Bottom-Center Chamber

Middle module for Figure 3.1 bottom-center (`main.tex:1105-1170`) from
Feliu, Ferrer, and Telek (`arXiv:2512.07373 (v3)`), classifying the 18 full-dimensional simplices
of `pentagonSixPosSupport` and establishing interior containment for the repaired negative support
`pentagonBottomCenterNegSupport` inside `pentagonBottomCenterCell`.

## Main declarations

- **Six-vertex simplices (`main.tex:1105-1170`)**: `cross2_pentagonX1425_zero`,
  `pentagonSix_cross2_lt`, `pentagonSixTri_mem_dSimplices`,
  `mem_dSimplices_pentagonSixPosSupport_cases`.
- **Bottom-center chamber (`main.tex:1150-1169`)**: `pentagonBottomCenterSimplices`,
  `pentagonBottomCenterCell`, `pentagonBottomCenterNegSupport`,
  `pentagonBottomCenter_pt_in_interior`.
-/

public section

open Set Filter Topology
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

private lemma sqrt5_tight_bounds :
    (2236067 / 1000000 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2236068 / 1000000 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith only [hsq, hnn]

private lemma sin_pi_div_five_tight_bounds :
    (587785 / 1000000 : ℝ) < Real.sin (Real.pi / 5) ∧
      Real.sin (Real.pi / 5) < 587786 / 1000000 := by
  have hs := sin_pi_div_five_sq
  have hpos : 0 < Real.sin (Real.pi / 5) := by linarith [sin_pi_div_five_bounds.1]
  obtain ⟨hl, hu⟩ := sqrt5_tight_bounds
  constructor <;> nlinarith only [hs, hpos, hl, hu]

private lemma sqrt5_sin_pi_div_five_pack :
    ∃ R S : ℝ, Real.sqrt 5 = R ∧ Real.sin (Real.pi / 5) = S ∧ R ^ 2 = 5 ∧
      (2236067 / 1000000 : ℝ) < R ∧ R < 2236068 / 1000000 ∧
      (587785 / 1000000 : ℝ) < S ∧ S < 587786 / 1000000 := by
  obtain ⟨hl, hu⟩ := sqrt5_tight_bounds
  obtain ⟨hsl, hsu⟩ := sin_pi_div_five_tight_bounds
  exact ⟨Real.sqrt 5, Real.sin (Real.pi / 5), rfl, rfl, Real.sq_sqrt (by norm_num),
    hl, hu, hsl, hsu⟩

private lemma not_affineIndependent_triple_of_cross2_eq_zero {a b c : Fin 2 → ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hc : cross2 a b c = 0) :
    ¬ AffineIndependent ℝ (Subtype.val : ↥({a, b, c} : Finset (Fin 2 → ℝ)) → (Fin 2 → ℝ)) := by
  intro haff
  rw [cross2_def] at hc
  by_cases hbx : b 0 - a 0 = 0
  · have hby : b 1 - a 1 ≠ 0 := fun h ↦ hab (funext fun i ↦ by
      fin_cases i
      · exact (sub_eq_zero.mp hbx).symm
      · exact (sub_eq_zero.mp h).symm)
    have hcx : c 0 - a 0 = 0 := by
      rw [hbx, zero_mul, zero_sub, neg_eq_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_left hby
    let w : ↥({a, b, c} : Finset (Fin 2 → ℝ)) → ℝ := fun v ↦
      if v.1 = a then (b 1 - a 1) - (c 1 - a 1)
      else if v.1 = b then (c 1 - a 1)
      else -(b 1 - a 1)
    have hsum : ∑ v : ↥({a, b, c} : Finset (Fin 2 → ℝ)), w v = 0 := by
      rw [sum_coe_triple hab hac hbc]
      simp only [w, ↓reduceIte, hab.symm, hac.symm, hbc.symm]; ring
    have hcomb : Finset.univ.weightedVSub
        (Subtype.val : ↥({a, b, c} : Finset (Fin 2 → ℝ)) → (Fin 2 → ℝ)) w = 0 := by
      rw [Finset.univ.weightedVSub_eq_linear_combination hsum, sum_coe_triple hab hac hbc]
      simp only [w, ↓reduceIte, hab.symm, hac.symm, hbc.symm]
      have ha0 : b 0 = a 0 := sub_eq_zero.mp hbx
      have hc0 : c 0 = a 0 := sub_eq_zero.mp hcx
      ext i; fin_cases i <;> simp [ha0, hc0] <;> ring
    have h0 := haff Finset.univ w hsum hcomb ⟨c, by simp⟩ (Finset.mem_univ _)
    simp only [w, hac.symm, hbc.symm, ↓reduceIte, neg_eq_zero] at h0
    exact hby h0
  · let w : ↥({a, b, c} : Finset (Fin 2 → ℝ)) → ℝ := fun v ↦
      if v.1 = a then (b 0 - a 0) - (c 0 - a 0)
      else if v.1 = b then (c 0 - a 0)
      else -(b 0 - a 0)
    have hsum : ∑ v : ↥({a, b, c} : Finset (Fin 2 → ℝ)), w v = 0 := by
      rw [sum_coe_triple hab hac hbc]
      simp only [w, ↓reduceIte, hab.symm, hac.symm, hbc.symm]; ring
    have hcomb : Finset.univ.weightedVSub
        (Subtype.val : ↥({a, b, c} : Finset (Fin 2 → ℝ)) → (Fin 2 → ℝ)) w = 0 := by
      rw [Finset.univ.weightedVSub_eq_linear_combination hsum, sum_coe_triple hab hac hbc]
      simp only [w, ↓reduceIte, hab.symm, hac.symm, hbc.symm]
      ext i; fin_cases i <;> simp <;> [ring; linarith]
    have h0 := haff Finset.univ w hsum hcomb ⟨c, by simp⟩ (Finset.mem_univ _)
    simp only [w, hac.symm, hbc.symm, ↓reduceIte, neg_eq_zero] at h0
    exact hbx h0

/-- Collinearity of `pentagonX1425` with `(pentagonVertex 0, pentagonVertex 2)` and with
`(pentagonVertex 1, pentagonVertex 4)`. -/
theorem cross2_pentagonX1425_zero :
    cross2 (pentagonVertex 0) (pentagonVertex 2) pentagonX1425 = 0 ∧
      cross2 (pentagonVertex 1) (pentagonVertex 4) pentagonX1425 = 0 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor
  · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_two, pentagonX1425_apply_zero,
      pentagonX1425_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf; rw [hsq5]; ring
  · simp only [cross2_def, pentagonVertex_one, pentagonVertex_four, pentagonX1425_apply_zero,
      pentagonX1425_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

private def pentagonSixIndexTriples : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4},
   {0, 3, 4}, {0, 3, 5}, {0, 4, 5}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5},
   {1, 3, 4}, {1, 3, 5}, {2, 3, 4}, {2, 3, 5}, {2, 4, 5}, {3, 4, 5}}

private lemma mem_pentagonSixIndexTriples_iff {T : Finset (Fin 6)} :
    T ∈ pentagonSixIndexTriples ↔ T.card = 3 ∧ T ≠ {0, 2, 5} ∧ T ≠ {1, 4, 5} := by
  revert T; decide

private lemma pentagonSixIndexTriples_cases {T : Finset (Fin 6)}
    (hT : T ∈ pentagonSixIndexTriples) :
    ∃ i j k : Fin 6, i < j ∧ j < k ∧ T = {i, j, k} := by
  revert T hT; decide

private lemma fin6_lt3_cases {a b c : Fin 6} (hab : a < b) (hbc : b < c) :
    (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨ (a = 0 ∧ b = 1 ∧ c = 4) ∨
    (a = 0 ∧ b = 1 ∧ c = 5) ∨ (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 0 ∧ b = 2 ∧ c = 4) ∨
    (a = 0 ∧ b = 2 ∧ c = 5) ∨ (a = 0 ∧ b = 3 ∧ c = 4) ∨ (a = 0 ∧ b = 3 ∧ c = 5) ∨
    (a = 0 ∧ b = 4 ∧ c = 5) ∨ (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 4) ∨
    (a = 1 ∧ b = 2 ∧ c = 5) ∨ (a = 1 ∧ b = 3 ∧ c = 4) ∨ (a = 1 ∧ b = 3 ∧ c = 5) ∨
    (a = 1 ∧ b = 4 ∧ c = 5) ∨ (a = 2 ∧ b = 3 ∧ c = 4) ∨ (a = 2 ∧ b = 3 ∧ c = 5) ∨
    (a = 2 ∧ b = 4 ∧ c = 5) ∨ (a = 3 ∧ b = 4 ∧ c = 5) := by
  obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b; obtain ⟨c, hc⟩ := c
  rw [Fin.lt_def] at hab hbc
  dsimp only at hab hbc
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl
  · rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl
    · rcases (by omega : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5) with rfl | rfl | rfl | rfl <;>
        (simp only [Fin.ext_iff]; decide)
    · rcases (by omega : c = 3 ∨ c = 4 ∨ c = 5) with rfl | rfl | rfl <;>
        (simp only [Fin.ext_iff]; decide)
    · rcases (by omega : c = 4 ∨ c = 5) with rfl | rfl <;>
        (simp only [Fin.ext_iff]; decide)
    · obtain rfl : c = 5 := by omega
      simp only [Fin.ext_iff]; decide
  · rcases (by omega : b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl
    · rcases (by omega : c = 3 ∨ c = 4 ∨ c = 5) with rfl | rfl | rfl <;>
        (simp only [Fin.ext_iff]; decide)
    · rcases (by omega : c = 4 ∨ c = 5) with rfl | rfl <;>
        (simp only [Fin.ext_iff]; decide)
    · obtain rfl : c = 5 := by omega
      simp only [Fin.ext_iff]; decide
  · rcases (by omega : b = 3 ∨ b = 4) with rfl | rfl
    · rcases (by omega : c = 4 ∨ c = 5) with rfl | rfl <;>
        (simp only [Fin.ext_iff]; decide)
    · obtain rfl : c = 5 := by omega
      simp only [Fin.ext_iff]; decide
  · obtain rfl : b = 4 := by omega
    obtain rfl : c = 5 := by omega
    simp only [Fin.ext_iff]; decide

private lemma pentagonSix_triples_lt_cases {i j k : Fin 6}
    (hT : ({i, j, k} : Finset (Fin 6)) ∈ pentagonSixIndexTriples) (hij : i < j) (hjk : j < k) :
    (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨ (i = 0 ∧ j = 1 ∧ k = 4) ∨
    (i = 0 ∧ j = 1 ∧ k = 5) ∨ (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 0 ∧ j = 2 ∧ k = 4) ∨
    (i = 0 ∧ j = 3 ∧ k = 4) ∨ (i = 0 ∧ j = 3 ∧ k = 5) ∨ (i = 0 ∧ j = 4 ∧ k = 5) ∨
    (i = 1 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 4) ∨ (i = 1 ∧ j = 2 ∧ k = 5) ∨
    (i = 1 ∧ j = 3 ∧ k = 4) ∨ (i = 1 ∧ j = 3 ∧ k = 5) ∨ (i = 2 ∧ j = 3 ∧ k = 4) ∨
    (i = 2 ∧ j = 3 ∧ k = 5) ∨ (i = 2 ∧ j = 4 ∧ k = 5) ∨ (i = 3 ∧ j = 4 ∧ k = 5) := by
  rcases fin6_lt3_cases hij hjk with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd hT (by decide)
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd hT (by decide)
  · decide
  · decide
  · decide
  · decide

private lemma pentagonSix_cross2_lt_a {a b c : Fin 6}
    (h : (a = 0 ∧ b = 1 ∧ c = 3) ∨ (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 0 ∧ b = 2 ∧ c = 4) ∨
      (a = 0 ∧ b = 5 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 4) ∨ (a = 1 ∧ b = 3 ∧ c = 4) ∨
      (a = 2 ∧ b = 4 ∧ c = 5) ∨ (a = 3 ∧ b = 4 ∧ c = 5) ∨ (a = 0 ∧ b = 1 ∧ c = 2)) :
    cross2 (pentagonSixVert a) (pentagonSixVert b) (pentagonSixVert c) < 0 := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · simp only [pentagonSixVert_zero, pentagonSixVert_one, pentagonSixVert_two,
        pentagonSixVert_three, pentagonSixVert_four, pentagonSixVert_five, cross2_def,
        pentagonVertex_zero, pentagonVertex_one, pentagonVertex_two, pentagonVertex_three,
        pentagonVertex_four]
      (try rw [pentagonX1425_apply_zero])
      (try rw [pentagonX1425_apply_one])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]

private lemma pentagonSix_cross2_lt_b {a b c : Fin 6}
    (h : (a = 0 ∧ b = 3 ∧ c = 4) ∨ (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 3 ∧ c = 4) ∨
      (a = 0 ∧ b = 1 ∧ c = 4) ∨ (a = 0 ∧ b = 1 ∧ c = 5) ∨ (a = 0 ∧ b = 5 ∧ c = 4) ∨
      (a = 1 ∧ b = 2 ∧ c = 5) ∨ (a = 1 ∧ b = 3 ∧ c = 5) ∨ (a = 2 ∧ b = 3 ∧ c = 5)) :
    cross2 (pentagonSixVert a) (pentagonSixVert b) (pentagonSixVert c) < 0 := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · simp only [pentagonSixVert_zero, pentagonSixVert_one, pentagonSixVert_two,
        pentagonSixVert_three, pentagonSixVert_four, pentagonSixVert_five, cross2_def,
        pentagonVertex_zero, pentagonVertex_one, pentagonVertex_two, pentagonVertex_three,
        pentagonVertex_four]
      (try rw [pentagonX1425_apply_zero])
      (try rw [pentagonX1425_apply_one])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]

/-- Strict negative orientation `cross2` across all 18 non-collinear triples of
`pentagonSixVert`. -/
theorem pentagonSix_cross2_lt {a b c : Fin 6}
    (h : (a = 0 ∧ b = 1 ∧ c = 3) ∨ (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 0 ∧ b = 2 ∧ c = 4) ∨
      (a = 0 ∧ b = 5 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 4) ∨ (a = 1 ∧ b = 3 ∧ c = 4) ∨
      (a = 2 ∧ b = 4 ∧ c = 5) ∨ (a = 3 ∧ b = 4 ∧ c = 5) ∨
      (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 3 ∧ c = 4) ∨ (a = 1 ∧ b = 2 ∧ c = 3) ∨
      (a = 2 ∧ b = 3 ∧ c = 4) ∨ (a = 0 ∧ b = 1 ∧ c = 4) ∨ (a = 0 ∧ b = 1 ∧ c = 5) ∨
      (a = 0 ∧ b = 5 ∧ c = 4) ∨ (a = 1 ∧ b = 2 ∧ c = 5) ∨ (a = 1 ∧ b = 3 ∧ c = 5) ∨
      (a = 2 ∧ b = 3 ∧ c = 5)) :
    cross2 (pentagonSixVert a) (pentagonSixVert b) (pentagonSixVert c) < 0 := by
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact pentagonSix_cross2_lt_a (Or.inl h)
  · exact pentagonSix_cross2_lt_a (Or.inr (Or.inl h))
  · exact pentagonSix_cross2_lt_a (Or.inr (Or.inr (Or.inl h)))
  · exact pentagonSix_cross2_lt_a (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact pentagonSix_cross2_lt_a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact pentagonSix_cross2_lt_a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact pentagonSix_cross2_lt_a
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact pentagonSix_cross2_lt_a
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact pentagonSix_cross2_lt_a
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
  · exact pentagonSix_cross2_lt_b h

private lemma pentagonSixTri_affineIndependent {i j k : Fin 6}
    (hT : ({i, j, k} : Finset (Fin 6)) ∈ pentagonSixIndexTriples) (hij : i < j) (hjk : j < k) :
    AffineIndependent ℝ (Subtype.val : ↥({pentagonSixVert i, pentagonSixVert j,
      pentagonSixVert k} : Finset (Fin 2 → ℝ)) → (Fin 2 → ℝ)) := by
  have hne : cross2 (pentagonSixVert i) (pentagonSixVert j) (pentagonSixVert k) ≠ 0 := by
    have hlt (a b c : Fin 6)
        (h : (a = 0 ∧ b = 1 ∧ c = 3) ∨ (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 0 ∧ b = 2 ∧ c = 4) ∨
          (a = 0 ∧ b = 5 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 4) ∨ (a = 1 ∧ b = 3 ∧ c = 4) ∨
          (a = 2 ∧ b = 4 ∧ c = 5) ∨ (a = 3 ∧ b = 4 ∧ c = 5) ∨
          (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 3 ∧ c = 4) ∨ (a = 1 ∧ b = 2 ∧ c = 3) ∨
          (a = 2 ∧ b = 3 ∧ c = 4) ∨ (a = 0 ∧ b = 1 ∧ c = 4) ∨ (a = 0 ∧ b = 1 ∧ c = 5) ∨
          (a = 0 ∧ b = 5 ∧ c = 4) ∨ (a = 1 ∧ b = 2 ∧ c = 5) ∨ (a = 1 ∧ b = 3 ∧ c = 5) ∨
          (a = 2 ∧ b = 3 ∧ c = 5)) :
        cross2 (pentagonSixVert a) (pentagonSixVert b) (pentagonSixVert c) ≠ 0 :=
      (pentagonSix_cross2_lt h).ne
    rcases pentagonSix_triples_lt_cases hT hij hjk with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hlt 0 1 2 (by decide)
    · exact hlt 0 1 3 (by decide)
    · exact hlt 0 1 4 (by decide)
    · exact hlt 0 1 5 (by decide)
    · exact hlt 0 2 3 (by decide)
    · exact hlt 0 2 4 (by decide)
    · exact hlt 0 3 4 (by decide)
    · have h0 := hlt 0 5 3 (by decide)
      intro heq; apply h0; rw [cross2_def] at heq ⊢; linarith
    · have h0 := hlt 0 5 4 (by decide)
      intro heq; apply h0; rw [cross2_def] at heq ⊢; linarith
    · exact hlt 1 2 3 (by decide)
    · exact hlt 1 2 4 (by decide)
    · exact hlt 1 2 5 (by decide)
    · exact hlt 1 3 4 (by decide)
    · exact hlt 1 3 5 (by decide)
    · exact hlt 2 3 4 (by decide)
    · exact hlt 2 3 5 (by decide)
    · exact hlt 2 4 5 (by decide)
    · exact hlt 3 4 5 (by decide)
  exact affineIndependent_triple_of_cross2_ne_zero hne

/-- Any ordered triple `i < j < k` distinct from `{0, 2, 5}` and `{1, 4, 5}` spans a
2-simplex in `dSimplices pentagonSixPosSupport`. -/
theorem pentagonSixTri_mem_dSimplices {i j k : Fin 6} (hij : i < j) (hjk : j < k)
    (h025 : ({i, j, k} : Finset (Fin 6)) ≠ {0, 2, 5})
    (h145 : ({i, j, k} : Finset (Fin 6)) ≠ {1, 4, 5}) :
    pentagonSixTri i j k ∈ dSimplices pentagonSixPosSupport := by
  have hcard : ({i, j, k} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij.ne, (hij.trans hjk).ne]),
      Finset.card_insert_of_notMem (by simp [hjk.ne]), Finset.card_singleton]
  have hT : ({i, j, k} : Finset (Fin 6)) ∈ pentagonSixIndexTriples :=
    mem_pentagonSixIndexTriples_iff.mpr ⟨hcard, h025, h145⟩
  rw [pentagonSixTri_def, mem_dSimplices_iff]
  refine ⟨{pentagonSixVert i, pentagonSixVert j, pentagonSixVert k}, ?_,
    pentagonSixTri_affineIndependent hT hij hjk, ?_, rfl⟩
  · intro x hx
    rw [pentagonSixPosSupport_eq_image, Finset.mem_image]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨i, Finset.mem_univ _, rfl⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨j, Finset.mem_univ _, rfl⟩
      · rw [Finset.mem_singleton.mp hx]; exact ⟨k, Finset.mem_univ _, rfl⟩
  · rw [supportDim_pentagonSixPosSupport,
      Finset.card_insert_of_notMem (by
        simp [pentagonSixVert_injective.ne hij.ne,
          pentagonSixVert_injective.ne (hij.trans hjk).ne]),
      Finset.card_insert_of_notMem (by simp [pentagonSixVert_injective.ne hjk.ne]),
      Finset.card_singleton]

private lemma dSimplices_pentagonSixPosSupport_eq :
    dSimplices pentagonSixPosSupport =
      pentagonSixIndexTriples.image (fun T ↦ supportHull (T.image pentagonSixVert)) := by
  ext Δ; rw [mem_dSimplices_iff, Finset.mem_image]
  constructor
  · rintro ⟨V, hVA, hVaff, hVc, rfl⟩
    let T := Finset.univ.filter fun i : Fin 6 ↦ pentagonSixVert i ∈ V
    have hVT : V = T.image pentagonSixVert := by
      ext x; simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hx' := hVA hx
        rw [pentagonSixPosSupport_eq_image, Finset.mem_image] at hx'
        obtain ⟨i, -, rfl⟩ := hx'
        exact ⟨i, hx, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact hi
    have hTc : T.card = 3 := by
      rw [hVT, Finset.card_image_of_injective T pentagonSixVert_injective] at hVc
      rw [supportDim_pentagonSixPosSupport] at hVc; exact hVc
    have hne025 : T ≠ {0, 2, 5} := fun heq ↦ by
      have hV025 : V = {pentagonSixVert 0, pentagonSixVert 2, pentagonSixVert 5} := by
        rw [hVT, heq, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      rw [hV025] at hVaff
      have hcross :
          cross2 (pentagonSixVert 0) (pentagonSixVert 2) (pentagonSixVert 5) = 0 := by
        rw [pentagonSixVert_zero, pentagonSixVert_two, pentagonSixVert_five]
        exact cross2_pentagonX1425_zero.1
      exact not_affineIndependent_triple_of_cross2_eq_zero
        (pentagonSixVert_injective.ne (by decide : (0 : Fin 6) ≠ 2))
        (pentagonSixVert_injective.ne (by decide : (0 : Fin 6) ≠ 5))
        (pentagonSixVert_injective.ne (by decide : (2 : Fin 6) ≠ 5))
        hcross hVaff
    have hne145 : T ≠ {1, 4, 5} := fun heq ↦ by
      have hV145 : V = {pentagonSixVert 1, pentagonSixVert 4, pentagonSixVert 5} := by
        rw [hVT, heq, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      rw [hV145] at hVaff
      have hcross :
          cross2 (pentagonSixVert 1) (pentagonSixVert 4) (pentagonSixVert 5) = 0 := by
        rw [pentagonSixVert_one, pentagonSixVert_four, pentagonSixVert_five]
        exact cross2_pentagonX1425_zero.2
      exact not_affineIndependent_triple_of_cross2_eq_zero
        (pentagonSixVert_injective.ne (by decide : (1 : Fin 6) ≠ 4))
        (pentagonSixVert_injective.ne (by decide : (1 : Fin 6) ≠ 5))
        (pentagonSixVert_injective.ne (by decide : (4 : Fin 6) ≠ 5))
        hcross hVaff
    exact ⟨T, (mem_pentagonSixIndexTriples_iff).mpr ⟨hTc, hne025, hne145⟩, hVT ▸ rfl⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨i, j, k, hij, hjk, rfl⟩ := pentagonSixIndexTriples_cases hT
    have himg : ({i, j, k} : Finset (Fin 6)).image pentagonSixVert =
        {pentagonSixVert i, pentagonSixVert j, pentagonSixVert k} := by
      simp [Finset.image_insert, Finset.image_singleton]
    rw [himg, ← pentagonSixTri_def]
    have hm := mem_pentagonSixIndexTriples_iff.mp hT
    exact mem_dSimplices_iff.mp (pentagonSixTri_mem_dSimplices hij hjk hm.2.1 hm.2.2)

/-- Exhaustive enumeration of the 18 triangles in `dSimplices pentagonSixPosSupport`. -/
theorem mem_dSimplices_pentagonSixPosSupport_cases {Δ : Set (Fin 2 → ℝ)}
    (hΔ : Δ ∈ dSimplices pentagonSixPosSupport) :
    Δ = pentagonSixTri 0 1 2 ∨ Δ = pentagonSixTri 0 1 3 ∨ Δ = pentagonSixTri 0 1 4 ∨
    Δ = pentagonSixTri 0 1 5 ∨ Δ = pentagonSixTri 0 2 3 ∨ Δ = pentagonSixTri 0 2 4 ∨
    Δ = pentagonSixTri 0 3 4 ∨ Δ = pentagonSixTri 0 3 5 ∨ Δ = pentagonSixTri 0 4 5 ∨
    Δ = pentagonSixTri 1 2 3 ∨ Δ = pentagonSixTri 1 2 4 ∨ Δ = pentagonSixTri 1 2 5 ∨
    Δ = pentagonSixTri 1 3 4 ∨ Δ = pentagonSixTri 1 3 5 ∨ Δ = pentagonSixTri 2 3 4 ∨
    Δ = pentagonSixTri 2 3 5 ∨ Δ = pentagonSixTri 2 4 5 ∨ Δ = pentagonSixTri 3 4 5 := by
  rw [dSimplices_pentagonSixPosSupport_eq, Finset.mem_image] at hΔ
  obtain ⟨T, hT, rfl⟩ := hΔ
  obtain ⟨i, j, k, hij, hjk, rfl⟩ := pentagonSixIndexTriples_cases hT
  have himg : ({i, j, k} : Finset (Fin 6)).image pentagonSixVert =
      {pentagonSixVert i, pentagonSixVert j, pentagonSixVert k} := by
    simp [Finset.image_insert, Finset.image_singleton]
  rw [himg]
  rcases pentagonSix_triples_lt_cases hT hij hjk with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · rw [← pentagonSixTri_def]; simp

/-- The 8 simplices containing the upper-left subcell `D` in Figure 3.1 bottom-center
(`main.tex:1150-1169`). -/
noncomputable def pentagonBottomCenterSimplices : Finset (Set (Fin 2 → ℝ)) :=
  {pentagonSixTri 0 1 3, pentagonSixTri 0 2 3, pentagonSixTri 0 2 4, pentagonSixTri 0 3 5,
   pentagonSixTri 1 2 4, pentagonSixTri 1 3 4, pentagonSixTri 2 4 5, pentagonSixTri 3 4 5}

theorem pentagonBottomCenterSimplices_def : pentagonBottomCenterSimplices =
    {pentagonSixTri 0 1 3, pentagonSixTri 0 2 3, pentagonSixTri 0 2 4, pentagonSixTri 0 3 5,
     pentagonSixTri 1 2 4, pentagonSixTri 1 3 4, pentagonSixTri 2 4 5, pentagonSixTri 3 4 5} :=
  by rfl

/-- Upper-left regular chamber $D \in \mathcal{F}_2(\mathcal{A}_+)$ of Figure 3.1 bottom-center
(`main.tex:1169`). -/
noncomputable def pentagonBottomCenterCell : Set (Fin 2 → ℝ) :=
  ⋂ Δ ∈ pentagonBottomCenterSimplices, Δ

theorem pentagonBottomCenterCell_def :
    pentagonBottomCenterCell = ⋂ Δ ∈ pentagonBottomCenterSimplices, Δ := by rfl

/-- Repaired negative support $\{(-0.15, 0.1), (-0.1, 0.05)\}$ lying strictly inside
`pentagonBottomCenterCell` (`main.tex:1165-1169`). -/
noncomputable def pentagonBottomCenterNegSupport : Finset (Fin 2 → ℝ) :=
  {![-(15 / 100), 1 / 10], ![-(1 / 10), 1 / 20]}

theorem pentagonBottomCenterNegSupport_def :
    pentagonBottomCenterNegSupport = {![-(15 / 100), 1 / 10], ![-(1 / 10), 1 / 20]} := by rfl

private lemma pentagonBottomCenter_pt_013_023 {q : Fin 2 → ℝ}
    (hq : q = ![-(15 / 100), 1 / 10] ∨ q = ![-(1 / 10), 1 / 20]) :
    q ∈ interior (pentagonSixTri 0 1 3) ∧ q ∈ interior (pentagonSixTri 0 2 3) := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  rw [pentagonSixTri_def, pentagonSixTri_def]
  constructor
  · refine mem_interior_supportHull_triple_of_cross2_neg (pentagonSix_cross2_lt (by decide))
      ?_ ?_ ?_ <;>
      · simp only [pentagonSixVert_zero, pentagonSixVert_one, pentagonSixVert_three, cross2_def,
          pentagonVertex_zero, pentagonVertex_one, pentagonVertex_three, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rcases hq with rfl | rfl <;>
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]
  · refine mem_interior_supportHull_triple_of_cross2_neg (pentagonSix_cross2_lt (by decide))
      ?_ ?_ ?_ <;>
      · simp only [pentagonSixVert_zero, pentagonSixVert_two, pentagonSixVert_three, cross2_def,
          pentagonVertex_zero, pentagonVertex_two, pentagonVertex_three, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rcases hq with rfl | rfl <;>
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [hS_def, hR_def]; ring_nf; nlinarith only [hl, hu, hsl, hsu]

private lemma pentagonBottomCenter_pt_024_035 {q : Fin 2 → ℝ}
    (hq : q = ![-(15 / 100), 1 / 10] ∨ q = ![-(1 / 10), 1 / 20]) :
    q ∈ interior (pentagonSixTri 0 2 4) ∧ q ∈ interior (pentagonSixTri 0 3 5) := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  have hperm035 : pentagonSixTri 0 3 5 =
      supportHull {pentagonSixVert 0, pentagonSixVert 5, pentagonSixVert 3} := by
    rw [pentagonSixTri_def, supportHull_def, supportHull_def]
    congr 2; ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  constructor
  · rw [pentagonSixTri_def]
    refine mem_interior_supportHull_triple_of_cross2_neg (pentagonSix_cross2_lt (by decide))
      ?_ ?_ ?_ <;>
      · simp only [pentagonSixVert_zero, pentagonSixVert_two, pentagonSixVert_four, cross2_def,
          pentagonVertex_zero, pentagonVertex_two, pentagonVertex_four, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rcases hq with rfl | rfl <;>
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]
  · rw [hperm035]
    refine mem_interior_supportHull_triple_of_cross2_neg
      (pentagonSix_cross2_lt (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) ?_ ?_ ?_ <;>
      · simp only [pentagonSixVert_zero, pentagonSixVert_three, pentagonSixVert_five, cross2_def,
          pentagonVertex_zero, pentagonVertex_three]
        (try rw [pentagonX1425_apply_zero]); (try rw [pentagonX1425_apply_one])
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases hq with rfl | rfl <;>
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]

private lemma pentagonBottomCenter_pt_124_134 {q : Fin 2 → ℝ}
    (hq : q = ![-(15 / 100), 1 / 10] ∨ q = ![-(1 / 10), 1 / 20]) :
    q ∈ interior (pentagonSixTri 1 2 4) ∧ q ∈ interior (pentagonSixTri 1 3 4) := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  rw [pentagonSixTri_def, pentagonSixTri_def]
  constructor
  · refine mem_interior_supportHull_triple_of_cross2_neg (pentagonSix_cross2_lt (by decide))
      ?_ ?_ ?_ <;>
      · simp only [pentagonSixVert_one, pentagonSixVert_two, pentagonSixVert_four, cross2_def,
          pentagonVertex_one, pentagonVertex_two, pentagonVertex_four, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rcases hq with rfl | rfl <;>
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [hS_def, hR_def]; ring_nf; rw [hR2]; nlinarith only [hl, hu, hsl, hsu]
  · refine mem_interior_supportHull_triple_of_cross2_neg (pentagonSix_cross2_lt (by decide))
      ?_ ?_ ?_ <;>
      · simp only [pentagonSixVert_one, pentagonSixVert_three, pentagonSixVert_four, cross2_def,
          pentagonVertex_one, pentagonVertex_three, pentagonVertex_four, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rcases hq with rfl | rfl <;>
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [hS_def, hR_def]; ring_nf; rw [hR2]; nlinarith only [hl, hu, hsl, hsu]

private lemma pentagonBottomCenter_pt_245_345 {q : Fin 2 → ℝ}
    (hq : q = ![-(15 / 100), 1 / 10] ∨ q = ![-(1 / 10), 1 / 20]) :
    q ∈ interior (pentagonSixTri 2 4 5) ∧ q ∈ interior (pentagonSixTri 3 4 5) := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  rw [pentagonSixTri_def, pentagonSixTri_def]
  constructor
  · refine mem_interior_supportHull_triple_of_cross2_neg (pentagonSix_cross2_lt (by decide))
      ?_ ?_ ?_ <;>
      · simp only [pentagonSixVert_two, pentagonSixVert_four, pentagonSixVert_five, cross2_def,
          pentagonVertex_two, pentagonVertex_four]
        (try rw [pentagonX1425_apply_zero]); (try rw [pentagonX1425_apply_one])
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases hq with rfl | rfl <;>
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]
  · refine mem_interior_supportHull_triple_of_cross2_neg (pentagonSix_cross2_lt (by decide))
      ?_ ?_ ?_ <;>
      · simp only [pentagonSixVert_three, pentagonSixVert_four, pentagonSixVert_five, cross2_def,
          pentagonVertex_three, pentagonVertex_four]
        (try rw [pentagonX1425_apply_zero]); (try rw [pentagonX1425_apply_one])
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases hq with rfl | rfl <;>
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]

/-- Both points of `pentagonBottomCenterNegSupport` lie in the open intersection of the 8
simplices in `pentagonBottomCenterSimplices`. -/
theorem pentagonBottomCenter_pt_in_interior {q : Fin 2 → ℝ}
    (hq : q = ![-(15 / 100), 1 / 10] ∨ q = ![-(1 / 10), 1 / 20]) :
    q ∈ ⋂ Δ ∈ pentagonBottomCenterSimplices, interior Δ := by
  rw [mem_iInter₂]
  intro Δ hΔ
  simp only [pentagonBottomCenterSimplices_def, Finset.mem_insert, Finset.mem_singleton] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pentagonBottomCenter_pt_013_023 hq).1
  · exact (pentagonBottomCenter_pt_013_023 hq).2
  · exact (pentagonBottomCenter_pt_024_035 hq).1
  · exact (pentagonBottomCenter_pt_024_035 hq).2
  · exact (pentagonBottomCenter_pt_124_134 hq).1
  · exact (pentagonBottomCenter_pt_124_134 hq).2
  · exact (pentagonBottomCenter_pt_245_345 hq).1
  · exact (pentagonBottomCenter_pt_245_345 hq).2

end Papers.arxiv_2512_07373
