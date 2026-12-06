module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L. Telek,
   "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.PentagonExamplesBase

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Regular Pentagon Wing Chamber and Shared-Edge Nonseparability (Section 3.1)

Formalization of Example 3.3 cell `D_2` and the
shared-edge nonseparability configuration for Figure 3.1 top-right from
Feliu, Ferrer, and Telek (`arXiv:2512.07373v3`,
`main.tex:1004-1051, 1245-1247, 1265-1267`), proved under standard
Lean axioms.

## Main declarations

- **Example 3.3 & Figure 3.1 top-right (nonseparable shared-edge configuration)**:
  `pentagonWingSimplices`, `pentagonWingCell`, `pentagonWingCell_mem_topRegularCells`,
  `pentagonSharedPt1`, `pentagonSharedPt2`, and `isNonseparable_pentagon_sharedEdge`.

## Source correspondence

Source: Elisenda Feliu, Joan Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable
signed supports*, `arXiv:2512.07373v3` (`main.tex`).

- Figure 3.1 top-right & caption (`main.tex:1004-1051, 1245-1247`):
  `pentagonSharedPt1`, `pentagonSharedPt2`, `isNonseparable_pentagon_sharedEdge`.
- Example 3.3 cell $D_2$ (`main.tex:1265-1267`):
  `pentagonWingSimplices`, `pentagonWingCell`, `pentagonWingCell_mem_topRegularCells`.
-/

public section

open Set Filter Topology
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### Regular pentagon wing cell and shared-edge nonseparability -/

section PentagonExampleMid

/-- The 4 simplices `{1,2,3}, {2,4,5}, {1,2,4}, {2,3,5}` (0-based `{0,1,2}, {1,3,4}, {0,1,3},
{1,2,4}`) containing the top-right wing cell `D_2` (`main.tex:1266`). -/
noncomputable def pentagonWingSimplices : Finset (Set (Fin 2 → ℝ)) :=
  {pentagonTri 0 1 2, pentagonTri 1 3 4, pentagonTri 0 1 3, pentagonTri 1 2 4}

theorem pentagonWingSimplices_def : pentagonWingSimplices =
    {pentagonTri 0 1 2, pentagonTri 1 3 4, pentagonTri 0 1 3, pentagonTri 1 2 4} := by rfl

/-- Wing regular-pentagon chamber $D_2 \in \mathcal{F}_2(\mathcal{A}_+)$ containing `(0.5, 0.2)`
(`main.tex:1050, 1266`). -/
noncomputable def pentagonWingCell : Set (Fin 2 → ℝ) :=
  ⋂ Δ ∈ pentagonWingSimplices, Δ

theorem pentagonWingCell_def : pentagonWingCell = ⋂ Δ ∈ pentagonWingSimplices, Δ := by rfl

private lemma pentagonWing_pt_in_interior :
    (![1 / 2, 1 / 5] : Fin 2 → ℝ) ∈ ⋂ Δ ∈ pentagonWingSimplices, interior Δ := by
  obtain ⟨hl, hu⟩ := sqrt5_bounds
  obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hssq : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := sin_pi_div_five_sq
  have htri (i j k : Fin 5) (hij : i < j) (hjk : j < k)
      (h1 : cross2 (pentagonVertex i) (pentagonVertex j) ![1 / 2, 1 / 5] < 0)
      (h2 : cross2 (pentagonVertex j) (pentagonVertex k) ![1 / 2, 1 / 5] < 0)
      (h3 : cross2 (pentagonVertex k) (pentagonVertex i) ![1 / 2, 1 / 5] < 0) :
      (![1 / 2, 1 / 5] : Fin 2 → ℝ) ∈ interior (pentagonTri i j k) := by
    rw [pentagonTri_def]
    exact mem_interior_supportHull_triple_of_cross2_neg (cross2_pentagonVertex_neg hij hjk) h1 h2 h3
  rw [mem_iInter₂]
  intro Δ hΔ
  simp only [pentagonWingSimplices, Finset.mem_insert, Finset.mem_singleton] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl
  · refine htri 0 1 2 (by decide) (by decide) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  · refine htri 1 3 4 (by decide) (by decide) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_one, pentagonVertex_three, pentagonVertex_four,
          Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  · refine htri 0 1 3 (by decide) (by decide) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_three,
          Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  · refine htri 1 2 4 (by decide) (by decide) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_one, pentagonVertex_two, pentagonVertex_four,
          Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith

/-- **Example 3.3 (cell $D_2$)**:
`pentagonWingCell ∈ topRegularCells pentagonPosSupport` and
`containingSimplices pentagonPosSupport pentagonWingCell = pentagonWingSimplices`,
under standard Lean axioms. -/
theorem pentagonWingCell_mem_topRegularCells :
    pentagonWingCell ∈ topRegularCells pentagonPosSupport ∧
      containingSimplices pentagonPosSupport pentagonWingCell = pentagonWingSimplices := by
  have hSsub : pentagonWingSimplices ⊆ dSimplices pentagonPosSupport := by
    intro Δ hΔ
    simp only [pentagonWingSimplices, Finset.mem_insert, Finset.mem_singleton] at hΔ
    rcases hΔ with rfl | rfl | rfl | rfl
    · exact pentagonTri_mem_dSimplices (by decide) (by decide)
    · exact pentagonTri_mem_dSimplices (by decide) (by decide)
    · exact pentagonTri_mem_dSimplices (by decide) (by decide)
    · exact pentagonTri_mem_dSimplices (by decide) (by decide)
  refine topRegularCell_of_simplex_set (by simp [pentagonWingSimplices]) hSsub
    supportDim_pentagonPosSupport pentagonWing_pt_in_interior fun Δ hΔ hnot ↦ ?_
  rw [dSimplices_pentagonPosSupport_eq, Finset.mem_image] at hΔ
  obtain ⟨T, hT, rfl⟩ := hΔ
  obtain ⟨i, j, k, hij, hjk, rfl⟩ := mem_pentagonIndexTriples_iff hT
  have himg : ({i, j, k} : Finset (Fin 5)).image pentagonVertex =
      {pentagonVertex i, pentagonVertex j, pentagonVertex k} := by
    simp [Finset.image_insert, Finset.image_singleton]
  rw [himg] at hnot ⊢
  have hcross_aa (a b : Fin 2 → ℝ) : cross2 a b a = 0 := by rw [cross2_def]; ring
  have hcross_bb (a b : Fin 2 → ℝ) : cross2 a b b = 0 := by rw [cross2_def]; ring
  have hsep_chord_opp (u w : Fin 5) (huw : u ≠ w) (Γ : Set (Fin 2 → ℝ))
      (hΓ : Γ ∈ pentagonWingSimplices)
      (hΓc : ∀ x ∈ Γ, 0 ≤ cross2 (pentagonVertex u) (pentagonVertex w) x)
      (hva : cross2 (pentagonVertex u) (pentagonVertex w) (pentagonVertex i) ≤ 0)
      (hvb : cross2 (pentagonVertex u) (pentagonVertex w) (pentagonVertex j) ≤ 0)
      (hvc : cross2 (pentagonVertex u) (pentagonVertex w) (pentagonVertex k) ≤ 0) :
      ∃ (v : Fin 2 → ℝ) (α : ℝ), v ≠ 0 ∧
        (∀ x ∈ pentagonWingCell, ∑ l, x l * v l ≤ α) ∧
        (∀ y ∈ supportHull {pentagonVertex i, pentagonVertex j, pentagonVertex k},
          α ≤ ∑ l, y l * v l) := by
    refine sep_of_cross2_sign_opp (pentagonVertex_injective.ne huw)
      (fun x hx ↦ hΓc x (mem_iInter₂.mp hx Γ hΓ)) fun y hy ↦ ?_
    rw [supportHull_def] at hy
    exact convexHull_min (fun z hz ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption)
      cross2_le_convex hy
  have hsep_chord (u w : Fin 5) (huw : u ≠ w) (Γ : Set (Fin 2 → ℝ))
      (hΓ : Γ ∈ pentagonWingSimplices)
      (hΓc : ∀ x ∈ Γ, cross2 (pentagonVertex u) (pentagonVertex w) x ≤ 0)
      (hva : 0 ≤ cross2 (pentagonVertex u) (pentagonVertex w) (pentagonVertex i))
      (hvb : 0 ≤ cross2 (pentagonVertex u) (pentagonVertex w) (pentagonVertex j))
      (hvc : 0 ≤ cross2 (pentagonVertex u) (pentagonVertex w) (pentagonVertex k)) :
      ∃ (v : Fin 2 → ℝ) (α : ℝ), v ≠ 0 ∧
        (∀ x ∈ pentagonWingCell, ∑ l, x l * v l ≤ α) ∧
        (∀ y ∈ supportHull {pentagonVertex i, pentagonVertex j, pentagonVertex k},
          α ≤ ∑ l, y l * v l) := by
    refine sep_of_cross2_sign (pentagonVertex_injective.ne huw)
      (fun x hx ↦ hΓc x (mem_iInter₂.mp hx Γ hΓ)) fun y hy ↦ ?_
    rw [supportHull_def] at hy
    exact convexHull_min (fun z hz ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption)
      cross2_ge_convex hy
  rcases fin5_lt3_cases hij hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact absurd (by simp [pentagonWingSimplices, pentagonTri_def]) hnot
  · exact absurd (by simp [pentagonWingSimplices, pentagonTri_def]) hnot
  · refine hsep_chord 4 1 (by decide) (pentagonTri 1 2 4)
      (by simp [pentagonWingSimplices]) ?_ ?_ (hcross_bb _ _).ge (hcross_aa _ _).ge
    · intro x hx; rw [pentagonTri_def] at hx
      exact ((mem_supportHull_triple_iff_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (1 : Fin 5) < 2) (by decide))).mp hx).2.2
    · rw [show cross2 (pentagonVertex 4) (pentagonVertex 1) (pentagonVertex 0) =
        -cross2 (pentagonVertex 0) (pentagonVertex 1) (pentagonVertex 4) by
        rw [cross2_def, cross2_def]; ring]
      exact neg_nonneg.mpr (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide)).le
  · refine hsep_chord_opp 0 2 (by decide) (pentagonTri 0 1 2)
      (by simp [pentagonWingSimplices]) ?_ (hcross_aa _ _).le (hcross_bb _ _).le
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide)).le
    intro x hx; rw [pentagonTri_def] at hx
    have hx' := ((mem_supportHull_triple_iff_of_cross2_neg
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide))).mp hx).2.2
    rw [cross2_def] at hx' ⊢; linarith
  · refine hsep_chord_opp 0 2 (by decide) (pentagonTri 0 1 2)
      (by simp [pentagonWingSimplices]) ?_ (hcross_aa _ _).le (hcross_bb _ _).le
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide)).le
    intro x hx; rw [pentagonTri_def] at hx
    have hx' := ((mem_supportHull_triple_iff_of_cross2_neg
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide))).mp hx).2.2
    rw [cross2_def] at hx' ⊢; linarith
  · refine hsep_chord_opp 0 2 (by decide) (pentagonTri 0 1 2)
      (by simp [pentagonWingSimplices]) ?_ (hcross_aa _ _).le
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide)).le
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide)).le
    intro x hx; rw [pentagonTri_def] at hx
    have hx' := ((mem_supportHull_triple_iff_of_cross2_neg
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide))).mp hx).2.2
    rw [cross2_def] at hx' ⊢; linarith
  · refine hsep_chord 1 3 (by decide) (pentagonTri 0 1 3)
      (by simp [pentagonWingSimplices]) ?_ (hcross_aa _ _).ge ?_ (hcross_bb _ _).ge
    · intro x hx; rw [pentagonTri_def] at hx
      exact ((mem_supportHull_triple_iff_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide))).mp hx).2.1
    · rw [show cross2 (pentagonVertex 1) (pentagonVertex 3) (pentagonVertex 2) =
        -cross2 (pentagonVertex 1) (pentagonVertex 2) (pentagonVertex 3) by
        rw [cross2_def, cross2_def]; ring]
      exact neg_nonneg.mpr (cross2_pentagonVertex_neg (by decide : (1 : Fin 5) < 2) (by decide)).le
  · exact absurd (by simp [pentagonWingSimplices, pentagonTri_def]) hnot
  · exact absurd (by simp [pentagonWingSimplices, pentagonTri_def]) hnot
  · refine hsep_chord_opp 0 2 (by decide) (pentagonTri 0 1 2)
      (by simp [pentagonWingSimplices]) ?_ (hcross_bb _ _).le
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide)).le
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide)).le
    intro x hx; rw [pentagonTri_def] at hx
    have hx' := ((mem_supportHull_triple_iff_of_cross2_neg
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide))).mp hx).2.2
    rw [cross2_def] at hx' ⊢; linarith

/-- First shared-edge point $\frac{1}{2} v_0 + \frac{1}{2} v_2 \in D_1 \cap D_2$ on chord
`v_0 v_2`. -/
noncomputable def pentagonSharedPt1 : Fin 2 → ℝ :=
  (1 / 2 : ℝ) • pentagonVertex 0 + (1 / 2 : ℝ) • pentagonVertex 2

/-- Second shared-edge point $\frac{9}{20} v_0 + \frac{11}{20} v_2 \in D_1 \cap D_2$ on chord
`v_0 v_2`. -/
noncomputable def pentagonSharedPt2 : Fin 2 → ℝ :=
  (9 / 20 : ℝ) • pentagonVertex 0 + (11 / 20 : ℝ) • pentagonVertex 2

private lemma pentagon_sharedPt_mem_center {s : ℝ} (hs1 : s = 9 / 20 ∨ s = 11 / 20) :
    (1 - s) • pentagonVertex 0 + s • pentagonVertex 2 ∈ pentagonCenterCell := by
  obtain ⟨hl, hu⟩ := sqrt5_bounds; obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp_mem (i j k : Fin 5) (hij : i < j) (hjk : j < k) (q : Fin 2 → ℝ)
      (h1 : cross2 (pentagonVertex i) (pentagonVertex j) q ≤ 0)
      (h2 : cross2 (pentagonVertex j) (pentagonVertex k) q ≤ 0)
      (h3 : cross2 (pentagonVertex k) (pentagonVertex i) q ≤ 0) :
      q ∈ pentagonTri i j k := by
    rw [pentagonTri_def]
    exact (mem_supportHull_triple_iff_of_cross2_neg (cross2_pentagonVertex_neg hij hjk)).mpr
      ⟨h1, h2, h3⟩
  rw [pentagonCenterCell_def, mem_iInter₂]
  intro Δ hΔ
  simp only [pentagonCenterSimplices_def, Finset.mem_insert, Finset.mem_singleton] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl <;>
    [refine hp_mem 0 2 3 (by decide) (by decide) _ ?_ ?_ ?_;
     refine hp_mem 1 3 4 (by decide) (by decide) _ ?_ ?_ ?_;
     (rw [pentagonTri_perm_240]; refine hp_mem 0 2 4 (by decide) (by decide) _ ?_ ?_ ?_);
     (rw [pentagonTri_perm_301]; refine hp_mem 0 1 3 (by decide) (by decide) _ ?_ ?_ ?_);
     (rw [pentagonTri_perm_412]; refine hp_mem 1 2 4 (by decide) (by decide) _ ?_ ?_ ?_)] <;>
    · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_two,
        pentagonVertex_three, pentagonVertex_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hs1 with rfl | rfl <;>
        · generalize Real.sin (Real.pi / 5) = S at hsl hsu ⊢
          ring_nf; (try simp only [hsq5]); nlinarith

private lemma pentagon_sharedPt_mem_wing {s : ℝ} (hs1 : s = 9 / 20 ∨ s = 11 / 20) :
    (1 - s) • pentagonVertex 0 + s • pentagonVertex 2 ∈ pentagonWingCell := by
  obtain ⟨hl, hu⟩ := sqrt5_bounds; obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc := pentagon_sharedPt_mem_center hs1
  rw [pentagonCenterCell_def] at hc
  rw [pentagonWingCell, mem_iInter₂]
  intro Δ hΔ
  simp only [pentagonWingSimplices, Finset.mem_insert, Finset.mem_singleton] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl
  · rw [pentagonTri_def]
    refine (mem_supportHull_triple_iff_of_cross2_neg
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide))).mpr ⟨?_, ?_, ?_⟩ <;>
      · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_two,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases hs1 with rfl | rfl <;>
          · generalize Real.sin (Real.pi / 5) = S at hsl hsu ⊢
            ring_nf; (try simp only [hsq5]); nlinarith
  · exact mem_iInter₂.mp hc (pentagonTri 1 3 4) (by simp [pentagonCenterSimplices_def])
  · rw [← pentagonTri_perm_301]
    exact mem_iInter₂.mp hc (pentagonTri 3 0 1) (by simp [pentagonCenterSimplices_def])
  · rw [← pentagonTri_perm_412]
    exact mem_iInter₂.mp hc (pentagonTri 4 1 2) (by simp [pentagonCenterSimplices_def])

private lemma pentagon_sharedPt_mem_int013 {s : ℝ} (hs1 : s = 9 / 20 ∨ s = 11 / 20) :
    (1 - s) • pentagonVertex 0 + s • pentagonVertex 2 ∈ interior (pentagonTri 0 1 3) := by
  obtain ⟨hl, hu⟩ := sqrt5_bounds; obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [pentagonTri_def]
  refine mem_interior_supportHull_triple_of_cross2_neg
    (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide)) ?_ ?_ ?_ <;>
    · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_two,
        pentagonVertex_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rcases hs1 with rfl | rfl <;>
        · generalize Real.sin (Real.pi / 5) = S at hsl hsu ⊢
          ring_nf; (try simp only [hsq5]); nlinarith

private lemma pentagon_sharedPt_mem_both {t : ℝ} (ht1 : 45 / 100 ≤ t) (ht2 : t ≤ 55 / 100) :
    let p := (1 - t) • pentagonVertex 0 + t • pentagonVertex 2
    p ∈ pentagonCenterCell ∧ p ∈ pentagonWingCell ∧
      p ∈ intrinsicInterior ℝ (supportHull pentagonPosSupport) ∧
      p ∉ pentagonPosSupport := by
  obtain ⟨hl, hu⟩ := sqrt5_bounds; obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
  intro p
  let q₁ : Fin 2 → ℝ := (1 - (9 / 20 : ℝ)) • pentagonVertex 0 + (9 / 20 : ℝ) • pentagonVertex 2
  let q₂ : Fin 2 → ℝ := (1 - (11 / 20 : ℝ)) • pentagonVertex 0 + (11 / 20 : ℝ) • pentagonVertex 2
  let u : ℝ := (11 / 20 - t) * 10
  let v : ℝ := (t - 9 / 20) * 10
  have hu_nn : 0 ≤ u := by dsimp [u]; linarith
  have hv_nn : 0 ≤ v := by dsimp [v]; linarith
  have huv : u + v = 1 := by dsimp [u, v]; ring
  have hp_eq : u • q₁ + v • q₂ = p := by dsimp [u, v, q₁, q₂, p]; module
  have hconv_center : Convex ℝ pentagonCenterCell := by
    rw [pentagonCenterCell_def]
    exact convex_iInter₂ fun Δ hΔ ↦ by
      simp only [pentagonCenterSimplices_def, Finset.mem_insert, Finset.mem_singleton] at hΔ
      rcases hΔ with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [pentagonTri_def]; exact (isPolytope_supportHull _).convex
  have hconv_wing : Convex ℝ pentagonWingCell :=
    convex_iInter₂ fun Δ hΔ ↦ by
      simp only [pentagonWingSimplices, Finset.mem_insert, Finset.mem_singleton] at hΔ
      rcases hΔ with rfl | rfl | rfl | rfl <;>
        · simp only [pentagonTri_def]; exact (isPolytope_supportHull _).convex
  have hconv_tri : Convex ℝ (interior (pentagonTri 0 1 3)) := by
    rw [pentagonTri_def]; exact (isPolytope_supportHull _).convex.interior
  have hc1 : p ∈ pentagonCenterCell :=
    hp_eq ▸ hconv_center (pentagon_sharedPt_mem_center (Or.inl rfl))
      (pentagon_sharedPt_mem_center (Or.inr rfl)) hu_nn hv_nn huv
  have hw1 : p ∈ pentagonWingCell :=
    hp_eq ▸ hconv_wing (pentagon_sharedPt_mem_wing (Or.inl rfl))
      (pentagon_sharedPt_mem_wing (Or.inr rfl)) hu_nn hv_nn huv
  have hp_int013 : p ∈ interior (pentagonTri 0 1 3) :=
    hp_eq ▸ hconv_tri (pentagon_sharedPt_mem_int013 (Or.inl rfl))
      (pentagon_sharedPt_mem_int013 (Or.inr rfl)) hu_nn hv_nn huv
  have hp_int : p ∈ intrinsicInterior ℝ (supportHull pentagonPosSupport) := by
    rw [← interior_eq_intrinsicInterior_local ⟨p, pentagonTri_subset_posSupport 0 1 3
      (interior_subset hp_int013)⟩ (by rw [← supportDim_def]; exact supportDim_pentagonPosSupport)]
    exact interior_mono (pentagonTri_subset_posSupport 0 1 3) hp_int013
  have hp_not : p ∉ pentagonPosSupport := fun h ↦ by
    obtain ⟨i, hi⟩ := mem_pentagonPosSupport_iff.mp h
    have h0 := congrFun hi 0
    simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pentagonVertex_zero,
      pentagonVertex_two, Matrix.cons_val_zero] at h0
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [pentagonVertex_zero, pentagonVertex_one, pentagonVertex_two,
        pentagonVertex_three, pentagonVertex_four, Matrix.cons_val_zero] at h0 <;> nlinarith
  exact ⟨hc1, hw1, hp_int, hp_not⟩

/-- Two points on the shared edge `D_1 ∩ D_2` form a nonseparable pair contained in both `D_1`
(`pentagonCenterCell`) and `D_2` (`pentagonWingCell`), matching the caption of Figure 3.1
(`main.tex:1245-1247`), under standard Lean axioms. -/
theorem isNonseparable_pentagon_sharedEdge :
    let Aneg : Finset (Fin 2 → ℝ) := {pentagonSharedPt1, pentagonSharedPt2}
    (Aneg : Set (Fin 2 → ℝ)) ⊆ pentagonCenterCell ∧
      (Aneg : Set (Fin 2 → ℝ)) ⊆ pentagonWingCell ∧
      IsNonseparable pentagonPosSupport Aneg := by
  have h1 := pentagon_sharedPt_mem_both (t := 1 / 2) (by norm_num) (by norm_num)
  have h2 := pentagon_sharedPt_mem_both (t := 11 / 20) (by norm_num) (by norm_num)
  have hp1 : (1 - (1 / 2 : ℝ)) • pentagonVertex 0 + (1 / 2 : ℝ) • pentagonVertex 2 =
      pentagonSharedPt1 := by
    simp only [pentagonSharedPt1]; norm_num
  have hp2 : (1 - (11 / 20 : ℝ)) • pentagonVertex 0 + (11 / 20 : ℝ) • pentagonVertex 2 =
      pentagonSharedPt2 := by simp only [pentagonSharedPt2]; norm_num
  rw [hp1] at h1; rw [hp2] at h2
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact h1.1
    · exact h2.1
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact h1.2.1
    · exact h2.2.1
  · rw [isNonseparable_iff]
    refine ⟨Finset.disjoint_right.mpr fun b hb ↦ ?_, fun b hb ↦ ?_,
      pentagonCenterCell, pentagonCenterCell_mem_topRegularCells.1, fun b hb ↦ ?_⟩
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact h1.2.2.2
      · rw [Finset.mem_singleton.mp hb]; exact h2.2.2.2
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl
      · exact intrinsicInterior_subset h1.2.2.1
      · exact intrinsicInterior_subset h2.2.2.1
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl
      · exact h1.1
      · exact h2.1

end PentagonExampleMid

end Papers.arxiv_2512_07373
