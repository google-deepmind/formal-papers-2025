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

public import Papers.arxiv_2512_07373.PentagonSubfiguresMid

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Remaining Figure 3.1 Pentagon Subfigures (Section 3.1)

Formalization of the top-center, bottom-left, and bottom-center pentagon panels of Figure 3.1
(`main.tex:898-1249`) from Feliu, Ferrer, and Telek
(`arXiv:2512.07373 (v3)`), proved completely under standard Lean axioms.

## Main declarations

- **Figure 3.1 top-center (`main.tex:951-1003`)**: `pentagonTopCenterNegSupport`,
  `pentagonTopCenterCell_unique`, `isNonseparable_pentagon_topCenter`.
- **Figure 3.1 bottom-left (`main.tex:1052-1103`)**: `pentagonBottomLeftNegSupport`,
  `pentagon_bottomLeft_tikz_erratum`, `pentagonBottomLeftCell_unique`,
  `isNonseparable_pentagon_bottomLeft`.
- **Figure 3.1 bottom-center (`main.tex:1105-1170`)**: `pentagonSixVert`,
  `pentagonSixPosSupport`, `supportDim_pentagonSixPosSupport`, `pentagonBottomCenterSimplices`,
  `pentagonBottomCenterCell`, `pentagonBottomCenterCell_mem_topRegularCells`,
  `pentagonBottomCenterNegSupport`, `pentagonBottomCenterCell_unique`,
  `isNonseparable_pentagon_bottomCenter`, `pentagon_bottomCenter_tikz_erratum`.

## Source correspondence

Source: Elisenda Feliu, Joan Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable
signed supports*, `arXiv:2512.07373 (v3)` (`main.tex`).

- Figure 3.1 top-center (`main.tex:951-1003`): `isNonseparable_pentagon_topCenter`.
- Figure 3.1 bottom-left (`main.tex:1052-1103`): `isNonseparable_pentagon_bottomLeft`,
  `pentagon_bottomLeft_tikz_erratum`.
- Figure 3.1 bottom-center (`main.tex:1105-1170`):
  `isNonseparable_pentagon_bottomCenter`, `pentagon_bottomCenter_tikz_erratum`.

## Formalization notes

- In Figure 3.1 bottom-left (`main.tex:1096-1098`, `arXiv:2512.07373v3`), the third TikZ
  blue coordinate `(0, -0.82)` lies strictly below the bottom pentagon edge
  `y = -(1 + \sqrt{5})/4` and outside `supportHull pentagonPosSupport`
  (`pentagon_bottomLeft_tikz_erratum`). Replacing `(0, -0.82)` with the bottom-edge midpoint
  `![0, -(1 + Real.sqrt 5) / 4]` on the boundary of `pentagonCorrCell` gives the nonseparable
  three-point configuration `pentagonBottomLeftNegSupport` (`isNonseparable_pentagon_bottomLeft`).
- In Figure 3.1 bottom-center (`main.tex:1165-1166`, `arXiv:2512.07373v3`), the plotted
  blue coordinates `(0.08, 0.1)` and `(-0.36, -0.13)` lie on opposite sides of chord `v_2 v_4`
  (`P_4 P_2` in TikZ labels), fail to lie in the upper-left subcell `D`, and form a separable pair
  (`pentagon_bottomCenter_tikz_erratum`). Choosing two points strictly inside `D`
  (`pentagonBottomCenterNegSupport`) gives the intended nonseparable configuration
  (`isNonseparable_pentagon_bottomCenter`).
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

private lemma cross2_six_self_left (u w : Fin 6) :
    cross2 (pentagonSixVert u) (pentagonSixVert w) (pentagonSixVert u) = 0 := by
  simp only [cross2_def]; ring

private lemma cross2_six_self_right (u w : Fin 6) :
    cross2 (pentagonSixVert u) (pentagonSixVert w) (pentagonSixVert w) = 0 := by
  simp only [cross2_def]; ring

private lemma pentagonSix_tri245_cross2_02 :
    ∀ x ∈ pentagonSixTri 2 4 5, cross2 (pentagonSixVert 0) (pentagonSixVert 2) x ≤ 0 := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  intro x hx
  rw [pentagonSixTri_def, supportHull_def] at hx
  refine convexHull_min (fun z hz ↦ ?_) cross2_le_convex hx
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_ofPred_eq] at hz ⊢
  rcases hz with rfl | rfl | rfl <;>
    · simp only [pentagonSixVert_zero, pentagonSixVert_two, pentagonSixVert_four,
        pentagonSixVert_five, cross2_def, pentagonVertex_zero, pentagonVertex_two,
        pentagonVertex_four]
      (try rw [pentagonX1425_apply_zero]); (try rw [pentagonX1425_apply_one])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]

private lemma pentagonSix_tri245_cross2_41 :
    ∀ x ∈ pentagonSixTri 2 4 5, cross2 (pentagonSixVert 4) (pentagonSixVert 1) x ≤ 0 := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  intro x hx
  rw [pentagonSixTri_def, supportHull_def] at hx
  refine convexHull_min (fun z hz ↦ ?_) cross2_le_convex hx
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_ofPred_eq] at hz ⊢
  rcases hz with rfl | rfl | rfl <;>
    · simp only [pentagonSixVert_one, pentagonSixVert_two, pentagonSixVert_four,
        pentagonSixVert_five, cross2_def, pentagonVertex_one, pentagonVertex_two,
        pentagonVertex_four]
      (try rw [pentagonX1425_apply_zero]); (try rw [pentagonX1425_apply_one])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]

private lemma pentagonSix_cross2_02_41_nonneg :
    (0 ≤ cross2 (pentagonSixVert 0) (pentagonSixVert 2) (pentagonSixVert 1)) ∧
    (0 ≤ cross2 (pentagonSixVert 0) (pentagonSixVert 2) (pentagonSixVert 5)) ∧
    (0 ≤ cross2 (pentagonSixVert 4) (pentagonSixVert 1) (pentagonSixVert 0)) ∧
    (0 ≤ cross2 (pentagonSixVert 4) (pentagonSixVert 1) (pentagonSixVert 5)) := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pentagonSixVert_zero, pentagonSixVert_one, pentagonSixVert_two, cross2_def,
      pentagonVertex_zero, pentagonVertex_one, pentagonVertex_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hS_def, hR_def]; ring_nf; rw [hR2]; nlinarith only [hl, hu, hsl, hsu]
  · rw [pentagonSixVert_zero, pentagonSixVert_two, pentagonSixVert_five]
    exact le_of_eq cross2_pentagonX1425_zero.1.symm
  · simp only [pentagonSixVert_zero, pentagonSixVert_one, pentagonSixVert_four, cross2_def,
      pentagonVertex_zero, pentagonVertex_one, pentagonVertex_four, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hS_def, hR_def]; ring_nf; rw [hR2]; nlinarith only [hl, hu, hsl, hsu]
  · rw [pentagonSixVert_four, pentagonSixVert_one, pentagonSixVert_five]
    have h := cross2_pentagonX1425_zero.2
    simp only [cross2_def] at h ⊢; linarith

private lemma pentagonSix_cross2_30_53_24_nonneg :
    (0 ≤ cross2 (pentagonSixVert 3) (pentagonSixVert 0) (pentagonSixVert 4)) ∧
    (0 ≤ cross2 (pentagonSixVert 5) (pentagonSixVert 3) (pentagonSixVert 1)) ∧
    (0 ≤ cross2 (pentagonSixVert 5) (pentagonSixVert 3) (pentagonSixVert 2)) ∧
    (0 ≤ cross2 (pentagonSixVert 2) (pentagonSixVert 4) (pentagonSixVert 3)) := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pentagonSixVert_zero, pentagonSixVert_three, pentagonSixVert_four, cross2_def,
      pentagonVertex_zero, pentagonVertex_three, pentagonVertex_four, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hS_def, hR_def]; ring_nf; nlinarith only [hl, hu, hsl, hsu]
  · simp only [pentagonSixVert_one, pentagonSixVert_three, pentagonSixVert_five, cross2_def,
      pentagonVertex_one, pentagonVertex_three]
    rw [pentagonX1425_apply_zero, pentagonX1425_apply_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hS_def, hR_def]; ring_nf; rw [hR2]; nlinarith only [hl, hu, hsl, hsu]
  · simp only [pentagonSixVert_two, pentagonSixVert_three, pentagonSixVert_five, cross2_def,
      pentagonVertex_two, pentagonVertex_three]
    rw [pentagonX1425_apply_zero, pentagonX1425_apply_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hS_def, hR_def]; ring_nf; nlinarith only [hl, hu, hsl, hsu]
  · simp only [pentagonSixVert_two, pentagonSixVert_three, pentagonSixVert_four, cross2_def,
      pentagonVertex_two, pentagonVertex_three, pentagonVertex_four, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hS_def, hR_def]; ring_nf; nlinarith only [hl, hu, hsl, hsu]

/-- **Figure 3.1 bottom-center chamber membership**: `pentagonBottomCenterCell ∈
topRegularCells pentagonSixPosSupport` with containing simplices `pentagonBottomCenterSimplices`,
under standard Lean axioms. -/
theorem pentagonBottomCenterCell_mem_topRegularCells :
    pentagonBottomCenterCell ∈ topRegularCells pentagonSixPosSupport ∧
      containingSimplices pentagonSixPosSupport pentagonBottomCenterCell =
        pentagonBottomCenterSimplices := by
  have hSsub : pentagonBottomCenterSimplices ⊆ dSimplices pentagonSixPosSupport := by
    intro Δ hΔ
    simp only [pentagonBottomCenterSimplices_def, Finset.mem_insert, Finset.mem_singleton] at hΔ
    rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact pentagonSixTri_mem_dSimplices (by decide) (by decide) (by decide) (by decide)
  rw [pentagonBottomCenterCell_def]
  refine topRegularCell_of_simplex_set (by simp [pentagonBottomCenterSimplices_def]) hSsub
    supportDim_pentagonSixPosSupport (pentagonBottomCenter_pt_in_interior (Or.inl rfl))
    fun Δ hΔ hnot ↦ ?_
  have hsep (a b c u w : Fin 6) (huw : u ≠ w) (Γ : Set (Fin 2 → ℝ))
      (hΓ : Γ ∈ pentagonBottomCenterSimplices)
      (hΓc : ∀ x ∈ Γ, cross2 (pentagonSixVert u) (pentagonSixVert w) x ≤ 0)
      (hva : 0 ≤ cross2 (pentagonSixVert u) (pentagonSixVert w) (pentagonSixVert a))
      (hvb : 0 ≤ cross2 (pentagonSixVert u) (pentagonSixVert w) (pentagonSixVert b))
      (hvc : 0 ≤ cross2 (pentagonSixVert u) (pentagonSixVert w) (pentagonSixVert c)) :
      ∃ (v : Fin 2 → ℝ) (α : ℝ), v ≠ 0 ∧
        (∀ x ∈ ⋂ Δ ∈ pentagonBottomCenterSimplices, Δ, ∑ l, x l * v l ≤ α) ∧
        (∀ y ∈ supportHull {pentagonSixVert a, pentagonSixVert b, pentagonSixVert c},
          α ≤ ∑ l, y l * v l) := by
    refine sep_of_cross2_sign (pentagonSixVert_injective.ne huw)
      (fun x hx ↦ hΓc x (mem_iInter₂.mp hx Γ hΓ)) fun y hy ↦ ?_
    rw [supportHull_def] at hy
    exact convexHull_min (fun z hz ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption) cross2_ge_convex hy
  have h245_neg : ∀ x ∈ pentagonSixTri 2 4 5,
      cross2 (pentagonSixVert 2) (pentagonSixVert 4) x ≤ 0 := fun x hx ↦ by
    rw [pentagonSixTri_def] at hx
    exact ((mem_supportHull_triple_iff_of_cross2_neg
      (pentagonSix_cross2_lt (by decide))).mp hx).1
  have h013_30 : ∀ x ∈ pentagonSixTri 0 1 3,
      cross2 (pentagonSixVert 3) (pentagonSixVert 0) x ≤ 0 := fun x hx ↦ by
    rw [pentagonSixTri_def] at hx
    exact ((mem_supportHull_triple_iff_of_cross2_neg
      (pentagonSix_cross2_lt (by decide))).mp hx).2.2
  have h345_53 : ∀ x ∈ pentagonSixTri 3 4 5,
      cross2 (pentagonSixVert 5) (pentagonSixVert 3) x ≤ 0 := fun x hx ↦ by
    rw [pentagonSixTri_def] at hx
    exact ((mem_supportHull_triple_iff_of_cross2_neg
      (pentagonSix_cross2_lt (by decide))).mp hx).2.2
  obtain ⟨h02_1, h02_5, h41_0, h41_5⟩ := pentagonSix_cross2_02_41_nonneg
  obtain ⟨h30_4, h53_1, h53_2, h24_3⟩ := pentagonSix_cross2_30_53_24_nonneg
  have hnot_in : ∀ {P : Prop} (a b c : Fin 6),
      pentagonSixTri a b c ∈ pentagonBottomCenterSimplices →
      pentagonSixTri a b c ∉ pentagonBottomCenterSimplices → P :=
    fun _ _ _ h h' ↦ False.elim (h' h)
  have hm013 : pentagonSixTri 0 1 3 ∈ pentagonBottomCenterSimplices := by
    simp only [pentagonBottomCenterSimplices_def, Finset.mem_insert, true_or]
  have hm245 : pentagonSixTri 2 4 5 ∈ pentagonBottomCenterSimplices := by
    simp only [pentagonBottomCenterSimplices_def, Finset.mem_insert, Finset.mem_singleton,
      true_or, or_true]
  have hm345 : pentagonSixTri 3 4 5 ∈ pentagonBottomCenterSimplices := by
    simp only [pentagonBottomCenterSimplices_def, Finset.mem_insert, Finset.mem_singleton,
      or_true]
  rcases mem_dSimplices_pentagonSixPosSupport_cases hΔ with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [pentagonSixTri_def]
    exact hsep 0 1 2 0 2 (by decide) (pentagonSixTri 2 4 5)
      hm245 pentagonSix_tri245_cross2_02
      (cross2_six_self_left 0 2).ge h02_1 (cross2_six_self_right 0 2).ge
  · exact hnot_in 0 1 3 hm013 hnot
  · rw [pentagonSixTri_def]
    exact hsep 0 1 4 4 1 (by decide) (pentagonSixTri 2 4 5)
      hm245 pentagonSix_tri245_cross2_41
      h41_0 (cross2_six_self_right 4 1).ge (cross2_six_self_left 4 1).ge
  · rw [pentagonSixTri_def]
    exact hsep 0 1 5 0 2 (by decide) (pentagonSixTri 2 4 5)
      hm245 pentagonSix_tri245_cross2_02
      (cross2_six_self_left 0 2).ge h02_1 h02_5
  · exact hnot_in 0 2 3 (by simp only [pentagonBottomCenterSimplices_def, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]) hnot
  · exact hnot_in 0 2 4 (by simp only [pentagonBottomCenterSimplices_def, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]) hnot
  · rw [pentagonSixTri_def]
    exact hsep 0 3 4 3 0 (by decide) (pentagonSixTri 0 1 3)
      hm013 h013_30
      (cross2_six_self_right 3 0).ge (cross2_six_self_left 3 0).ge h30_4
  · exact hnot_in 0 3 5 (by simp only [pentagonBottomCenterSimplices_def, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]) hnot
  · rw [pentagonSixTri_def]
    exact hsep 0 4 5 4 1 (by decide) (pentagonSixTri 2 4 5)
      hm245 pentagonSix_tri245_cross2_41
      h41_0 (cross2_six_self_left 4 1).ge h41_5
  · rw [pentagonSixTri_def]
    exact hsep 1 2 3 5 3 (by decide) (pentagonSixTri 3 4 5)
      hm345 h345_53
      h53_1 h53_2 (cross2_six_self_right 5 3).ge
  · exact hnot_in 1 2 4 (by simp only [pentagonBottomCenterSimplices_def, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]) hnot
  · rw [pentagonSixTri_def]
    exact hsep 1 2 5 0 2 (by decide) (pentagonSixTri 2 4 5)
      hm245 pentagonSix_tri245_cross2_02
      h02_1 (cross2_six_self_right 0 2).ge h02_5
  · exact hnot_in 1 3 4 (by simp only [pentagonBottomCenterSimplices_def, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]) hnot
  · rw [pentagonSixTri_def]
    exact hsep 1 3 5 5 3 (by decide) (pentagonSixTri 3 4 5)
      hm345 h345_53
      h53_1 (cross2_six_self_right 5 3).ge (cross2_six_self_left 5 3).ge
  · rw [pentagonSixTri_def]
    exact hsep 2 3 4 2 4 (by decide) (pentagonSixTri 2 4 5)
      hm245 h245_neg
      (cross2_six_self_left 2 4).ge h24_3 (cross2_six_self_right 2 4).ge
  · rw [pentagonSixTri_def]
    exact hsep 2 3 5 5 3 (by decide) (pentagonSixTri 3 4 5)
      hm345 h345_53
      h53_2 (cross2_six_self_right 5 3).ge (cross2_six_self_left 5 3).ge
  · exact hnot_in 2 4 5 hm245 hnot
  · exact hnot_in 3 4 5 hm345 hnot

/-- **Figure 3.1 bottom-center repaired configuration (`main.tex:1105-1170`)**: the 6-vertex
support `pentagonSixPosSupport` with `pentagonBottomCenterNegSupport` inside
`pentagonBottomCenterCell` is nonseparable, under standard Lean axioms. -/
theorem isNonseparable_pentagon_bottomCenter :
    IsNonseparable pentagonSixPosSupport pentagonBottomCenterNegSupport := by
  have hnot {q : Fin 2 → ℝ} (hq_sq : q 0 ^ 2 + q 1 ^ 2 < 1) (hqx : q 0 < 0) :
      q ∉ pentagonSixPosSupport := by
    rw [pentagonSixPosSupport_def, Finset.mem_insert]
    rintro (rfl | hmem)
    · obtain ⟨hl, hu⟩ := sqrt5_bounds; obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
      have h0 : 0 < pentagonX1425 0 := by
        rw [pentagonX1425_apply_zero]
        exact mul_pos (by nlinarith) (by linarith)
      linarith
    · exact pentagon_pt_notMem_posSupport hq_sq hmem
  have hsub_cell :
      (pentagonBottomCenterNegSupport : Set (Fin 2 → ℝ)) ⊆ pentagonBottomCenterCell := by
    intro b hb
    simp only [pentagonBottomCenterNegSupport_def, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rw [pentagonBottomCenterCell_def]
    rcases hb with rfl | rfl
    · exact mem_iInter₂.mpr fun Δ hΔ ↦
        interior_subset (mem_iInter₂.mp (pentagonBottomCenter_pt_in_interior (Or.inl rfl)) Δ hΔ)
    · exact mem_iInter₂.mpr fun Δ hΔ ↦
        interior_subset (mem_iInter₂.mp (pentagonBottomCenter_pt_in_interior (Or.inr rfl)) Δ hΔ)
  refine isNonseparable_iff.mpr ⟨Finset.disjoint_right.mpr fun b hb ↦ ?_, fun b hb ↦ ?_,
    pentagonBottomCenterCell, pentagonBottomCenterCell_mem_topRegularCells.1, hsub_cell⟩
  · simp only [pentagonBottomCenterNegSupport_def, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> exact hnot (by norm_num) (by norm_num)
  · have h013 : pentagonSixTri 0 1 3 = pentagonTri 0 1 3 := by
      rw [pentagonSixTri_def, pentagonTri_def, pentagonSixVert_zero, pentagonSixVert_one,
        pentagonSixVert_three]
    have hb' := hsub_cell hb
    rw [pentagonBottomCenterCell_def] at hb'
    have hm := mem_iInter₂.mp hb' (pentagonSixTri 0 1 3)
      (by simp only [pentagonBottomCenterSimplices_def, Finset.mem_insert, true_or])
    rw [h013] at hm
    exact supportHull_pentagonSixPosSupport_eq ▸ pentagonTri_subset_posSupport 0 1 3 hm

/-- **Figure 3.1 bottom-center uniqueness**: `pentagonBottomCenterCell` is the unique chamber in
`topRegularCells pentagonSixPosSupport` containing `pentagonBottomCenterNegSupport`, under standard
Lean axioms. -/
theorem pentagonBottomCenterCell_unique :
    ∀ D ∈ topRegularCells pentagonSixPosSupport,
      (pentagonBottomCenterNegSupport : Set (Fin 2 → ℝ)) ⊆ D → D = pentagonBottomCenterCell := by
  intro D hD hsub
  have hp0_int : (![-(15 / 100), 1 / 10] : Fin 2 → ℝ) ∈ interior pentagonBottomCenterCell := by
    have hsub_int : (⋂ Δ ∈ pentagonBottomCenterSimplices, interior Δ) ⊆
        pentagonBottomCenterCell := by
      rw [pentagonBottomCenterCell_def]
      exact fun y hy ↦ mem_iInter₂.mpr fun Δ hΔ ↦ interior_subset (mem_iInter₂.mp hy Δ hΔ)
    exact interior_maximal hsub_int (isOpen_biInter_finset fun _ _ ↦ isOpen_interior)
      (pentagonBottomCenter_pt_in_interior (Or.inl rfl))
  exact cell_unique_of_pt_interior supportDim_pentagonSixPosSupport
    pentagonBottomCenterCell_mem_topRegularCells.1 hp0_int hD
    (hsub (by simp only [pentagonBottomCenterNegSupport_def, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff, true_or]))

private lemma pentagon_outer_edge_le_01_12_23 {i j k : Fin 5}
    (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3)) :
    cross2 (pentagonVertex i) (pentagonVertex j) (pentagonVertex k) ≤ 0 := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_two,
        pentagonVertex_three, pentagonVertex_four, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]

private lemma pentagon_outer_edge_le_34_40 {i j k : Fin 5}
    (hij : (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 0)) :
    cross2 (pentagonVertex i) (pentagonVertex j) (pentagonVertex k) ≤ 0 := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_two,
        pentagonVertex_three, pentagonVertex_four, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]

private lemma pentagon_outer_edge_lt {y : Fin 2 → ℝ}
    (hy_intP : y ∈ interior (supportHull pentagonPosSupport)) {i j : Fin 5}
    (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 0)) :
    cross2 (pentagonVertex i) (pentagonVertex j) y < 0 := by
  have hij_ne : i ≠ j := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine cross2_lt_of_mem_interior_le (pentagonVertex_injective.ne hij_ne)
    (fun x hx ↦ ?_) hy_intP
  rw [supportHull_def] at hx
  refine convexHull_min (fun v hv ↦ ?_) cross2_le_convex hx
  obtain ⟨k, rfl⟩ := mem_pentagonPosSupport_iff.mp (Finset.mem_coe.mp hv)
  rcases hij with h | h | h | h | h
  · exact pentagon_outer_edge_le_01_12_23 (Or.inl h)
  · exact pentagon_outer_edge_le_01_12_23 (Or.inr (Or.inl h))
  · exact pentagon_outer_edge_le_01_12_23 (Or.inr (Or.inr h))
  · exact pentagon_outer_edge_le_34_40 (Or.inl h)
  · exact pentagon_outer_edge_le_34_40 (Or.inr h)

private lemma pentagonTri012_cross24_le {x : Fin 2 → ℝ} (hx : x ∈ pentagonTri 0 1 2) :
    cross2 (pentagonVertex 2) (pentagonVertex 4) x ≤ 0 := by
  rw [pentagonTri_def, supportHull_def] at hx
  refine convexHull_min (fun z hz ↦ ?_) cross2_le_convex hx
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_ofPred_eq] at hz ⊢
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  rcases hz with rfl | rfl | rfl <;>
    · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_two,
        pentagonVertex_four, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]

private lemma pentagon_cell_chord24_dichotomy {D : Set (Fin 2 → ℝ)}
    (hD : D ∈ topRegularCells pentagonSixPosSupport) :
    (∀ x ∈ D, 0 ≤ cross2 (pentagonVertex 2) (pentagonVertex 4) x) ∨
      (∀ x ∈ D, cross2 (pentagonVertex 2) (pentagonVertex 4) x ≤ 0) := by
  obtain ⟨hDconv, hDne, hDsub, hDdim, hdich, _⟩ := mem_topRegularCells_iff_simplex_chamber.mp hD
  have hDfull : Convex.affineDim D = 2 := by rw [hDdim, supportDim_pentagonSixPosSupport]
  have hDint : (interior D).Nonempty := by
    obtain ⟨x, hx⟩ := hDne.intrinsicInterior hDconv
    rw [← interior_eq_intrinsicInterior_local hDne hDfull] at hx
    exact ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ := hDint
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀)
  let e : Fin 2 → ℝ := ![1, 0]
  have he_norm : ‖e‖ = 1 :=
    le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> simp [e]) (le_trans (by simp [e]) (norm_le_pi_norm e 0))
  have mem_ball_t {t : ℝ} (ht : |t| < r) : x₀ + t • e ∈ interior D :=
    hr (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      he_norm, mul_one]; exact ht)
  obtain ⟨hl, hu⟩ := sqrt5_bounds
  have hnot24 {s t : ℝ} (hst : s ≠ t) :
      cross2 (pentagonVertex 2) (pentagonVertex 4) (x₀ + s • e) ≠
        cross2 (pentagonVertex 2) (pentagonVertex 4) (x₀ + t • e) := by
    simp only [cross2_def, pentagonVertex_two, pentagonVertex_four, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, e, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq]
    intro heq
    have hmul : (s - t) * ((Real.sqrt 5 - 1) / 4 + (1 + Real.sqrt 5) / 4) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact hst (sub_eq_zero.mp h1)
    · linarith
  have hnot02 {s t : ℝ} (hst : s ≠ t) :
      cross2 (pentagonVertex 0) (pentagonVertex 2) (x₀ + s • e) ≠
        cross2 (pentagonVertex 0) (pentagonVertex 2) (x₀ + t • e) := by
    simp only [cross2_def, pentagonVertex_zero, pentagonVertex_two, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, e, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq]
    intro heq
    have hmul : (s - t) * (1 + (1 + Real.sqrt 5) / 4) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact hst (sub_eq_zero.mp h1)
    · linarith
  have pick_avoid : ∃ y ∈ interior D,
      cross2 (pentagonVertex 2) (pentagonVertex 4) y ≠ 0 ∧
      cross2 (pentagonVertex 0) (pentagonVertex 2) y ≠ 0 := by
    have h0 := mem_ball_t (t := 0) (by simpa using hr0)
    have h1 := mem_ball_t (t := r / 4) (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 := mem_ball_t (t := r / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    by_cases a0 : cross2 (pentagonVertex 2) (pentagonVertex 4) (x₀ + (0 : ℝ) • e) = 0
    · by_cases b1 : cross2 (pentagonVertex 0) (pentagonVertex 2) (x₀ + (r / 4) • e) = 0
      · exact ⟨x₀ + (r / 2) • e, h2, fun h ↦ hnot24 (by positivity) (h.trans a0.symm),
          fun h ↦ hnot02 (by linarith) (h.trans b1.symm)⟩
      · exact ⟨x₀ + (r / 4) • e, h1, fun h ↦ hnot24 (by positivity) (h.trans a0.symm), b1⟩
    · by_cases b0 : cross2 (pentagonVertex 0) (pentagonVertex 2) (x₀ + (0 : ℝ) • e) = 0
      · by_cases a1 : cross2 (pentagonVertex 2) (pentagonVertex 4) (x₀ + (r / 4) • e) = 0
        · exact ⟨x₀ + (r / 2) • e, h2, fun h ↦ hnot24 (by linarith) (h.trans a1.symm),
            fun h ↦ hnot02 (by positivity) (h.trans b0.symm)⟩
        · exact ⟨x₀ + (r / 4) • e, h1, a1, fun h ↦ hnot02 (by positivity) (h.trans b0.symm)⟩
      · exact ⟨x₀ + (0 : ℝ) • e, h0, a0, b0⟩
  obtain ⟨y, hy_int, hy24, hy02⟩ := pick_avoid
  have hy_intP : y ∈ interior (supportHull pentagonPosSupport) :=
    interior_mono (supportHull_pentagonSixPosSupport_eq ▸ hDsub) hy_int
  have h01 := pentagon_outer_edge_lt hy_intP (Or.inl ⟨rfl, rfl⟩)
  have h12 := pentagon_outer_edge_lt hy_intP (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 := pentagon_outer_edge_lt hy_intP (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h34 := pentagon_outer_edge_lt hy_intP (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h40 := pentagon_outer_edge_lt hy_intP (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have hD_int_eq := interior_eq_intrinsicInterior_local hDne hDfull
  have hsub_of_int {i j k : Fin 5} (hij : i < j) (hjk : j < k)
      (hyΔ : y ∈ interior (pentagonTri i j k)) :
      D ⊆ pentagonTri i j k := by
    have hΔ : pentagonTri i j k ∈ dSimplices pentagonSixPosSupport := by
      have hi6 : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin 6) < ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := hij
      have hj6 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin 6) < ⟨k.1, Nat.lt_succ_of_lt k.2⟩ := hjk
      have heq : pentagonTri i j k = pentagonSixTri ⟨i.1, Nat.lt_succ_of_lt i.2⟩
          ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ⟨k.1, Nat.lt_succ_of_lt k.2⟩ := by
        rw [pentagonTri_def, pentagonSixTri_def, pentagonSixVert_castSucc,
          pentagonSixVert_castSucc, pentagonSixVert_castSucc]
      rw [heq]
      refine pentagonSixTri_mem_dSimplices hi6 hj6 ?_ ?_ <;>
        · rcases fin5_lt3_cases hij hjk with
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    have hΔfull : Convex.affineDim (pentagonTri i j k) = 2 := by
      have hc : ({pentagonVertex i, pentagonVertex j, pentagonVertex k} :
          Finset (Fin 2 → ℝ)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by
            simp [pentagonVertex_injective.ne hij.ne,
              pentagonVertex_injective.ne (hij.trans hjk).ne]),
          Finset.card_insert_of_notMem (by simp [pentagonVertex_injective.ne hjk.ne]),
          Finset.card_singleton]
      rw [pentagonTri_def]
      exact affineDim_supportHull_of_affineIndependent (pentagonTri_affineIndependent hij hjk) hc
    have hΔint := interior_eq_intrinsicInterior_local (nonempty_of_mem_dSimplices hΔ) hΔfull
    have hint_sub : interior D ⊆ interior (pentagonTri i j k) := by
      rw [hD_int_eq, hΔint]
      exact (hdich _ hΔ).resolve_right fun hdisj ↦
        Set.disjoint_left.mp hdisj (hD_int_eq ▸ hy_int) (hΔint ▸ hyΔ)
    have hΔpoly := isPolytope_of_mem_dSimplices hΔ
    rw [← Convex.closure_intrinsicInterior_eq_of_isClosed hDconv
        ((isPolyhedralSubdivision_commonRegularRefinement pentagonSixPosSupport).isPolytope_of_mem
          (mem_topRegularCells_iff.mp hD).1).isCompact.isClosed,
      ← Convex.closure_intrinsicInterior_eq_of_isClosed hΔpoly.convex hΔpoly.isCompact.isClosed,
      ← hD_int_eq, ← hΔint]
    exact closure_mono hint_sub
  rcases lt_or_gt_of_ne hy24 with hc24_neg | hc24_pos
  · right
    rcases lt_or_gt_of_ne hy02 with hc02_neg | hc02_pos
    · have hy024 : y ∈ interior (pentagonTri 0 2 4) := by
        rw [pentagonTri_def]
        exact mem_interior_supportHull_triple_of_cross2_neg
          (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide : (2 : Fin 5) < 4))
          hc02_neg hc24_neg h40
      have hsub := hsub_of_int (by decide : (0 : Fin 5) < 2) (by decide) hy024
      intro x hx
      have hxsub := hsub hx
      rw [pentagonTri_def] at hxsub
      exact ((mem_supportHull_triple_iff_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2)
          (by decide : (2 : Fin 5) < 4))).mp hxsub).2.1
    · have h20 : cross2 (pentagonVertex 2) (pentagonVertex 0) y < 0 := by
        rw [cross2_def] at hc02_pos ⊢; linarith
      have hy012 : y ∈ interior (pentagonTri 0 1 2) := by
        rw [pentagonTri_def]
        exact mem_interior_supportHull_triple_of_cross2_neg
          (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide : (1 : Fin 5) < 2))
          h01 h12 h20
      have hsub := hsub_of_int (by decide : (0 : Fin 5) < 1) (by decide) hy012
      exact fun x hx ↦ pentagonTri012_cross24_le (hsub hx)
  · left
    have h42 : cross2 (pentagonVertex 4) (pentagonVertex 2) y < 0 := by
      rw [cross2_def] at hc24_pos ⊢; linarith
    have hy234 : y ∈ interior (pentagonTri 2 3 4) := by
      rw [pentagonTri_def]
      exact mem_interior_supportHull_triple_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (2 : Fin 5) < 3) (by decide : (3 : Fin 5) < 4))
        h23 h34 h42
    have hsub := hsub_of_int (by decide : (2 : Fin 5) < 3) (by decide) hy234
    intro x hx
    have hxsub := hsub hx
    rw [pentagonTri_def] at hxsub
    have hx' := ((mem_supportHull_triple_iff_of_cross2_neg
      (cross2_pentagonVertex_neg (by decide : (2 : Fin 5) < 3)
        (by decide : (3 : Fin 5) < 4))).mp hxsub).2.2
    rw [cross2_def] at hx' ⊢; linarith

/-- **Figure 3.1 bottom-center TikZ discrepancy (`main.tex:1165-1166`)**: the literal coordinates
`(0.08, 0.1)` and `(-0.36, -0.13)` lie on opposite sides of chord `v_2 v_4` (`P_4 P_2`), neither
lies in `pentagonBottomCenterCell`, and `{![8 / 100, 1 / 10], ![-(36 / 100), -(13 / 100)]}` is
separable over `pentagonSixPosSupport`, under standard Lean axioms. -/
theorem pentagon_bottomCenter_tikz_erratum :
    let p₁ : Fin 2 → ℝ := ![8 / 100, 1 / 10]
    let p₂ : Fin 2 → ℝ := ![-(36 / 100), -(13 / 100)]
    cross2 (pentagonVertex 2) (pentagonVertex 4) p₁ < 0 ∧
      0 < cross2 (pentagonVertex 2) (pentagonVertex 4) p₂ ∧
      cross2 (pentagonVertex 3) pentagonX1425 p₁ < 0 ∧
      p₁ ∉ pentagonBottomCenterCell ∧ p₂ ∉ pentagonBottomCenterCell ∧
      IsSeparable pentagonSixPosSupport {p₁, p₂} := by
  intro p₁ p₂
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  have hc24_1 : cross2 (pentagonVertex 2) (pentagonVertex 4) p₁ < 0 := by
    simp only [p₁, cross2_def, pentagonVertex_two, pentagonVertex_four, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hS_def, hR_def]; ring_nf; nlinarith only [hl, hu, hsl, hsu]
  have hc24_2 : 0 < cross2 (pentagonVertex 2) (pentagonVertex 4) p₂ := by
    simp only [p₂, cross2_def, pentagonVertex_two, pentagonVertex_four, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hS_def, hR_def]; ring_nf; nlinarith only [hl, hu, hsl, hsu]
  have hc35_1 : cross2 (pentagonVertex 3) pentagonX1425 p₁ < 0 := by
    simp only [p₁, cross2_def, pentagonVertex_three]
    rw [pentagonX1425_apply_zero, pentagonX1425_apply_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hS_def, hR_def]; ring_nf; rw [hR2]; nlinarith only [hl, hu, hsl, hsu]
  have hp1_notCell : p₁ ∉ pentagonBottomCenterCell := fun h ↦ by
    rw [pentagonBottomCenterCell_def] at h
    have hm := mem_iInter₂.mp h (pentagonSixTri 3 4 5)
      (by simp only [pentagonBottomCenterSimplices_def, Finset.mem_insert, Finset.mem_singleton,
        or_true])
    rw [pentagonSixTri_def] at hm
    have hm2 := ((mem_supportHull_triple_iff_of_cross2_neg
      (pentagonSix_cross2_lt (by decide))).mp hm).2.2
    have h0 : cross2 (pentagonVertex 3) pentagonX1425 p₁ =
        -cross2 (pentagonSixVert 5) (pentagonSixVert 3) p₁ := by
      simp only [pentagonSixVert_three, pentagonSixVert_five, cross2_def]; ring
    linarith
  have hp2_notCell : p₂ ∉ pentagonBottomCenterCell := fun h ↦ by
    rw [pentagonBottomCenterCell_def] at h
    have hm := mem_iInter₂.mp h (pentagonSixTri 0 2 4)
      (by simp only [pentagonBottomCenterSimplices_def, Finset.mem_insert, true_or, or_true])
    rw [pentagonSixTri_def] at hm
    have hm2 := ((mem_supportHull_triple_iff_of_cross2_neg
      (pentagonSix_cross2_lt (by decide))).mp hm).2.1
    rw [pentagonSixVert_two, pentagonSixVert_four] at hm2; linarith
  have hp1_int : p₁ ∈ interior (pentagonTri 0 2 4) := by
    rw [pentagonTri_def]
    refine mem_interior_supportHull_triple_of_cross2_neg
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide)) ?_ ?_ ?_ <;>
      · simp only [p₁, cross2_def, pentagonVertex_zero, pentagonVertex_two, pentagonVertex_four,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]
  have hp2_int : p₂ ∈ interior (pentagonTri 2 3 4) := by
    rw [pentagonTri_def]
    refine mem_interior_supportHull_triple_of_cross2_neg
      (cross2_pentagonVertex_neg (by decide : (2 : Fin 5) < 3) (by decide)) ?_ ?_ ?_ <;>
      · simp only [p₂, cross2_def, pentagonVertex_two, pentagonVertex_three, pentagonVertex_four,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]
  have hnot_six {q : Fin 2 → ℝ} (hq_sq : q 0 ^ 2 + q 1 ^ 2 < 1) (hqx : q 0 < 1 / 5) :
      q ∉ pentagonSixPosSupport := by
    rw [pentagonSixPosSupport_def, Finset.mem_insert]
    rintro (rfl | hmem)
    · have hlt : 1 / 5 < pentagonX1425 0 := by
        rw [pentagonX1425_apply_zero, hR_def, hS_def]
        nlinarith only [hu, hsl]
      linarith
    · exact pentagon_pt_notMem_posSupport hq_sq hmem
  refine ⟨hc24_1, hc24_2, hc35_1, hp1_notCell, hp2_notCell, ?_⟩
  rw [isSeparable_iff]
  refine ⟨Finset.disjoint_right.mpr fun b hb ↦ ?_, fun b hb ↦ ?_, fun ⟨D, hD, hsub⟩ ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact hnot_six (by norm_num [p₁]) (by norm_num [p₁])
    · exact hnot_six (by norm_num [p₂]) (by norm_num [p₂])
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact supportHull_pentagonSixPosSupport_eq ▸
        pentagonTri_subset_posSupport 0 2 4 (interior_subset hp1_int)
    · exact supportHull_pentagonSixPosSupport_eq ▸
        pentagonTri_subset_posSupport 2 3 4 (interior_subset hp2_int)
  · rcases pentagon_cell_chord24_dichotomy hD with hpos | hneg
    · linarith only [hc24_1, hpos p₁ (hsub (by simp only [Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, true_or]))]
    · linarith only [hc24_2, hneg p₂ (hsub (by simp only [Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, or_true]))]

end Papers.arxiv_2512_07373
