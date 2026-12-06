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

public import Papers.arxiv_2512_07373.PentagonExamplesMid

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Regular Pentagon Top-Right Discrepancy and Bottom-Right Separable Panels (Section 3.1)

Formalization of the Figure 3.1 top-right TikZ coordinate discrepancy and bottom-right separable
configurations from Feliu, Ferrer, and Telek (`arXiv:2512.07373v3`,
`main.tex:1004-1051, 1171-1249`), proved under standard Lean axioms.
All declarations from `Papers.arxiv_2512_07373.PentagonExamplesBase` and
`Papers.arxiv_2512_07373.PentagonExamplesMid` (`pentagonVertex`, `pentagonPosSupport`,
`card_dSimplices_pentagonPosSupport`, `pentagonCenterCell`, `pentagonWingCell`,
`isNonseparable_pentagon_origin`, `isNonseparable_pentagon_sharedEdge`) are re-exported here.

## Main declarations

- **Figure 3.1 top-right discrepancy & bottom-right separable pairs**:
  `pentagon_topRight_tikz_erratum`, `isSeparable_pentagon_bottomRight`, `pentagonX1425`,
  `pentagonX1425_def`, and `isSeparable_pentagon_bottomRight_six`.

## Source correspondence

Source: Elisenda Feliu, Joan Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable
signed supports*, `arXiv:2512.07373v3` (`main.tex`).

- Figure 3.1 top-right (`main.tex:1045-1046`) and bottom-right
  (`main.tex:1171-1242`): `pentagon_topRight_tikz_erratum`, `isSeparable_pentagon_bottomRight`,
  `pentagonX1425`, `isSeparable_pentagon_bottomRight_six`.

## Formalization notes

- In Figure 3.1 top-right (`main.tex:1045-1046`, `arXiv:2512.07373v3`), the plotted blue
  coordinates `(0.325, 0)` and `(0.265, 0.16)` lie strictly on opposite sides of chord `v_0 v_2`
  (`v_1 v_3` in 1-based clockwise order), so they belong to `D_2` and `D_1` respectively and
  are separable (`pentagon_topRight_tikz_erratum`); placing two points on the shared edge
  `D_1 ∩ D_2` yields a nonseparable pair contained in both `D_1` and `D_2`
  (`isNonseparable_pentagon_sharedEdge` in `PentagonExamplesMid`).
-/

public section

open Set Filter Topology
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### Regular pentagon chord-separation dichotomy and separable panels -/

section PentagonExample

private lemma pentagon_edge_cross2_le {i j k : Fin 5}
    (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 0)) :
    cross2 (pentagonVertex i) (pentagonVertex j) (pentagonVertex k) ≤ 0 := by
  obtain ⟨hl, hu⟩ := sqrt5_bounds; obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_two,
        pentagonVertex_three, pentagonVertex_four, Matrix.cons_val_zero, Matrix.cons_val_one]
      generalize Real.sin (Real.pi / 5) = S at hsl hsu ⊢
      ring_nf; (try simp only [hsq5]); nlinarith

private lemma pentagon_tri034_cross2_02_le {x : Fin 2 → ℝ} (hx : x ∈ pentagonTri 0 3 4) :
    cross2 (pentagonVertex 0) (pentagonVertex 2) x ≤ 0 := by
  rw [pentagonTri_def, supportHull_def] at hx
  refine convexHull_min (fun z hz ↦ ?_) cross2_le_convex hx
  obtain ⟨hl, hu⟩ := sqrt5_bounds; obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl <;>
    · simp only [Set.mem_ofPred_eq, cross2_def, pentagonVertex_zero, pentagonVertex_two,
        pentagonVertex_three, pentagonVertex_four, Matrix.cons_val_zero, Matrix.cons_val_one]
      generalize Real.sin (Real.pi / 5) = S at hsl hsu ⊢
      ring_nf; (try simp only [hsq5]); nlinarith

private lemma pentagon_cell_chord02_dichotomy {Apos : Finset (Fin 2 → ℝ)}
    (hhull : supportHull Apos = supportHull pentagonPosSupport)
    (h1 : pentagonTri 0 1 2 ∈ dSimplices Apos)
    (h2 : pentagonTri 0 2 3 ∈ dSimplices Apos)
    (h3 : pentagonTri 0 3 4 ∈ dSimplices Apos)
    {D : Set (Fin 2 → ℝ)} (hD : D ∈ topRegularCells Apos) :
    (∀ x ∈ D, 0 ≤ cross2 (pentagonVertex 0) (pentagonVertex 2) x) ∨
      (∀ x ∈ D, cross2 (pentagonVertex 0) (pentagonVertex 2) x ≤ 0) := by
  obtain ⟨hDconv, hDne, hDsub, hDdim, hdich, _⟩ := mem_topRegularCells_iff_simplex_chamber.mp hD
  have hDfull : Convex.affineDim D = 2 := by
    rw [hDdim, supportDim_def, hhull, ← supportDim_def, supportDim_pentagonPosSupport]
  have hDint : (interior D).Nonempty := by
    obtain ⟨x, hx⟩ := hDne.intrinsicInterior hDconv
    rw [← interior_eq_intrinsicInterior_local hDne hDfull] at hx
    exact ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ := hDint
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀)
  let e : Fin 2 → ℝ := ![1, 0]
  have he_norm : ‖e‖ = 1 :=
    le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      have hi : i = 0 ∨ i = 1 := by revert i; decide
      rcases hi with rfl | rfl <;> simp [e]) (le_trans (by simp [e]) (norm_le_pi_norm e 0))
  have mem_ball_t {t : ℝ} (ht : |t| < r) : x₀ + t • e ∈ interior D :=
    hr (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      he_norm, mul_one]; exact ht)
  have hnot_eq (i : Fin 5) (hi : i = 2 ∨ i = 3) {s t : ℝ} (hst : s ≠ t) :
      cross2 (pentagonVertex 0) (pentagonVertex i) (x₀ + s • e) ≠
        cross2 (pentagonVertex 0) (pentagonVertex i) (x₀ + t • e) := by
    obtain ⟨hl, hu⟩ := sqrt5_bounds
    rcases hi with rfl | rfl <;>
      · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_two, pentagonVertex_three,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Matrix.cons_val_zero, Matrix.cons_val_one,
          ne_eq]
        intro heq
        have hmul : (s - t) * (1 + (1 + Real.sqrt 5) / 4) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with hst' | hpos
        · exact hst (sub_eq_zero.mp hst')
        · linarith
  have h0_mem := mem_ball_t (t := 0) (by simpa using hr0)
  have h1_mem := mem_ball_t (t := r / 4) (by rw [abs_of_pos (by positivity)]; linarith)
  have h2_mem := mem_ball_t (t := r / 2) (by rw [abs_of_pos (by positivity)]; linarith)
  have pick_avoid : ∃ y ∈ interior D,
      cross2 (pentagonVertex 0) (pentagonVertex 2) y ≠ 0 ∧
      cross2 (pentagonVertex 0) (pentagonVertex 3) y ≠ 0 := by
    by_cases a0 : cross2 (pentagonVertex 0) (pentagonVertex 2) (x₀ + (0 : ℝ) • e) = 0
    · by_cases b1 : cross2 (pentagonVertex 0) (pentagonVertex 3) (x₀ + (r / 4) • e) = 0
      · exact ⟨x₀ + (r / 2) • e, h2_mem,
          fun h ↦ hnot_eq 2 (Or.inl rfl) (by positivity) (h.trans a0.symm),
          fun h ↦ hnot_eq 3 (Or.inr rfl) (by linarith) (h.trans b1.symm)⟩
      · exact ⟨x₀ + (r / 4) • e, h1_mem,
          fun h ↦ hnot_eq 2 (Or.inl rfl) (by positivity) (h.trans a0.symm), b1⟩
    · by_cases b0 : cross2 (pentagonVertex 0) (pentagonVertex 3) (x₀ + (0 : ℝ) • e) = 0
      · by_cases a1 : cross2 (pentagonVertex 0) (pentagonVertex 2) (x₀ + (r / 4) • e) = 0
        · exact ⟨x₀ + (r / 2) • e, h2_mem,
            fun h ↦ hnot_eq 2 (Or.inl rfl) (by linarith) (h.trans a1.symm),
            fun h ↦ hnot_eq 3 (Or.inr rfl) (by positivity) (h.trans b0.symm)⟩
        · exact ⟨x₀ + (r / 4) • e, h1_mem, a1,
            fun h ↦ hnot_eq 3 (Or.inr rfl) (by positivity) (h.trans b0.symm)⟩
      · exact ⟨x₀ + (0 : ℝ) • e, h0_mem, a0, b0⟩
  obtain ⟨y, hy_int, hy02, hy03⟩ := pick_avoid
  have hy_intP : y ∈ interior (supportHull pentagonPosSupport) :=
    interior_mono (hhull ▸ hDsub) hy_int
  have houter {i j : Fin 5} (hij :
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
        (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 0)) :
      cross2 (pentagonVertex i) (pentagonVertex j) y < 0 := by
    have hij_ne : i ≠ j := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    refine cross2_lt_of_mem_interior_le (pentagonVertex_injective.ne hij_ne)
      (fun x hx ↦ ?_) hy_intP
    rw [supportHull_def] at hx
    refine convexHull_min (fun v hv ↦ ?_) cross2_le_convex hx
    obtain ⟨k, rfl⟩ := mem_pentagonPosSupport_iff.mp (Finset.mem_coe.mp hv)
    exact pentagon_edge_cross2_le hij
  have h01 := houter (i := 0) (j := 1) (Or.inl ⟨rfl, rfl⟩)
  have h12 := houter (i := 1) (j := 2) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 := houter (i := 2) (j := 3) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h34 := houter (i := 3) (j := 4) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h40 := houter (i := 4) (j := 0) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have hD_int_eq := interior_eq_intrinsicInterior_local hDne hDfull
  have hsub_of_int {Δ : Set (Fin 2 → ℝ)} (hΔ : Δ ∈ dSimplices Apos)
      (hΔfull : Convex.affineDim Δ = 2) (hyΔ : y ∈ interior Δ) : D ⊆ Δ := by
    have hΔint := interior_eq_intrinsicInterior_local (nonempty_of_mem_dSimplices hΔ) hΔfull
    have hint_sub : interior D ⊆ interior Δ := by
      rw [hD_int_eq, hΔint]
      exact (hdich Δ hΔ).resolve_right fun hdisj ↦
        Set.disjoint_left.mp hdisj (hD_int_eq ▸ hy_int) (hΔint ▸ hyΔ)
    have hΔpoly := isPolytope_of_mem_dSimplices hΔ
    rw [← Convex.closure_intrinsicInterior_eq_of_isClosed hDconv
        ((isPolyhedralSubdivision_commonRegularRefinement Apos).isPolytope_of_mem
          (mem_topRegularCells_iff.mp hD).1).isCompact.isClosed,
      ← Convex.closure_intrinsicInterior_eq_of_isClosed hΔpoly.convex hΔpoly.isCompact.isClosed,
      ← hD_int_eq, ← hΔint]
    exact closure_mono hint_sub
  have hdim_tri (i j k : Fin 5) (hij : i < j) (hjk : j < k) :
      Convex.affineDim (pentagonTri i j k) = 2 := by
    have hc : ({pentagonVertex i, pentagonVertex j, pentagonVertex k} :
        Finset (Fin 2 → ℝ)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by
          simp [pentagonVertex_injective.ne hij.ne,
            pentagonVertex_injective.ne (hij.trans hjk).ne]),
        Finset.card_insert_of_notMem (by simp [pentagonVertex_injective.ne hjk.ne]),
        Finset.card_singleton]
    rw [pentagonTri_def]
    exact affineDim_supportHull_of_affineIndependent (pentagonTri_affineIndependent hij hjk) hc
  rcases lt_or_gt_of_ne hy02 with hc02_neg | hc02_pos
  · right
    rcases lt_or_gt_of_ne hy03 with hc03_neg | hc03_pos
    · have hy34 : y ∈ interior (pentagonTri 0 3 4) := by
        rw [pentagonTri_def]
        exact mem_interior_supportHull_triple_of_cross2_neg
          (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 3) (by decide)) hc03_neg h34 h40
      have hsub := hsub_of_int h3 (hdim_tri 0 3 4 (by decide) (by decide)) hy34
      exact fun x hx ↦ pentagon_tri034_cross2_02_le (hsub hx)
    · have h30 : cross2 (pentagonVertex 3) (pentagonVertex 0) y < 0 := by
        rw [cross2_def] at hc03_pos ⊢; linarith
      have hy23 : y ∈ interior (pentagonTri 0 2 3) := by
        rw [pentagonTri_def]
        exact mem_interior_supportHull_triple_of_cross2_neg
          (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide)) hc02_neg h23 h30
      have hsub := hsub_of_int h2 (hdim_tri 0 2 3 (by decide) (by decide)) hy23
      intro x hx
      exact ((mem_supportHull_triple_iff_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide))).mp
        (pentagonTri_def 0 2 3 ▸ hsub hx)).1
  · left
    have h20 : cross2 (pentagonVertex 2) (pentagonVertex 0) y < 0 := by
      rw [cross2_def] at hc02_pos ⊢; linarith
    have hy12 : y ∈ interior (pentagonTri 0 1 2) := by
      rw [pentagonTri_def]
      exact mem_interior_supportHull_triple_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide)) h01 h12 h20
    have hsub := hsub_of_int h1 (hdim_tri 0 1 2 (by decide) (by decide)) hy12
    intro x hx
    have hx' := ((mem_supportHull_triple_iff_of_cross2_neg
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide))).mp
      (pentagonTri_def 0 1 2 ▸ hsub hx)).2.2
    rw [cross2_def] at hx' ⊢; linarith

private lemma pentagon_isSeparable_of_chord02 {p₁ p₂ : Fin 2 → ℝ}
    (hp₁ : p₁ ∈ interior (pentagonTri 0 1 3)) (hp₂ : p₂ ∈ interior (pentagonTri 0 1 3))
    (hp₁_not : p₁ ∉ pentagonPosSupport) (hp₂_not : p₂ ∉ pentagonPosSupport)
    (hsep1 : 0 < cross2 (pentagonVertex 0) (pentagonVertex 2) p₁)
    (hsep2 : cross2 (pentagonVertex 0) (pentagonVertex 2) p₂ < 0) :
    IsSeparable pentagonPosSupport {p₁, p₂} := by
  rw [isSeparable_iff]
  refine ⟨Finset.disjoint_right.mpr fun b hb ↦ ?_, fun b hb ↦ ?_, fun ⟨D, hD, hsub⟩ ↦ ?_⟩
  · rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hp₁_not
    · rw [Finset.mem_singleton.mp hb]; exact hp₂_not
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact pentagonTri_subset_posSupport 0 1 3 (interior_subset hp₁)
    · exact pentagonTri_subset_posSupport 0 1 3 (interior_subset hp₂)
  · rcases pentagon_cell_chord02_dichotomy rfl
        (pentagonTri_mem_dSimplices (by decide) (by decide))
        (pentagonTri_mem_dSimplices (by decide) (by decide))
        (pentagonTri_mem_dSimplices (by decide) (by decide)) hD with hpos | hneg
    · linarith [hpos p₂ (hsub (by simp))]
    · linarith [hneg p₁ (hsub (by simp))]

/-- **Figure 3.1 top-right TikZ discrepancy (`main.tex:1045-1046`)**: the plotted coordinates
`![325 / 1000, 0]` and `![265 / 1000, 16 / 100]` lie strictly on opposite sides of chord
`v_0 v_2`, fail to belong to `D_1` and `D_2` respectively, and form a separable pair, under
standard Lean axioms. -/
theorem pentagon_topRight_tikz_erratum :
    let p₁ : Fin 2 → ℝ := ![325 / 1000, 0]
    let p₂ : Fin 2 → ℝ := ![265 / 1000, 16 / 100]
    0 < cross2 (pentagonVertex 0) (pentagonVertex 2) p₁ ∧
      cross2 (pentagonVertex 0) (pentagonVertex 2) p₂ < 0 ∧
      p₁ ∉ pentagonCenterCell ∧ p₂ ∉ pentagonWingCell ∧
      IsSeparable pentagonPosSupport {p₁, p₂} := by
  intro p₁ p₂
  obtain ⟨hl, hu⟩ := sqrt5_bounds; obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hssq : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := sin_pi_div_five_sq
  have hc1 : 0 < cross2 (pentagonVertex 0) (pentagonVertex 2) p₁ := by
    simp only [p₁, cross2_def, pentagonVertex_zero, pentagonVertex_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hlt_sq : Real.sin (Real.pi / 5) ^ 2 <
        ((325 / 1000 : ℝ) * (1 + (1 + Real.sqrt 5) / 4)) ^ 2 := by
      rw [hssq]; nlinarith
    have hrhs_pos : 0 < (325 / 1000 : ℝ) * (1 + (1 + Real.sqrt 5) / 4) := by nlinarith
    have hlt : Real.sin (Real.pi / 5) < (325 / 1000 : ℝ) * (1 + (1 + Real.sqrt 5) / 4) := by
      nlinarith [show (0 : ℝ) < Real.sin (Real.pi / 5) by linarith]
    linarith
  have hc2 : cross2 (pentagonVertex 0) (pentagonVertex 2) p₂ < 0 := by
    simp only [p₂, cross2_def, pentagonVertex_zero, pentagonVertex_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; nlinarith
  have hp1_int : p₁ ∈ interior (pentagonTri 0 1 3) := by
    rw [pentagonTri_def]
    refine mem_interior_supportHull_triple_of_cross2_neg
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide)) ?_ ?_ ?_ <;>
      · simp only [p₁, cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_three,
          Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  have hp2_int : p₂ ∈ interior (pentagonTri 0 1 3) := by
    rw [pentagonTri_def]
    refine mem_interior_supportHull_triple_of_cross2_neg
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide)) ?_ ?_ ?_ <;>
      · simp only [p₂, cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_three,
          Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  have hp_not {q : Fin 2 → ℝ} (hq : q 0 ^ 2 + q 1 ^ 2 < 1) : q ∉ pentagonPosSupport := fun h ↦ by
    obtain ⟨i, hi⟩ := mem_pentagonPosSupport_iff.mp h
    have hsq := pentagonVertex_norm_sq i; rw [hi] at hsq; linarith
  refine ⟨hc1, hc2, fun h ↦ ?_, fun h ↦ ?_, pentagon_isSeparable_of_chord02 hp1_int hp2_int
    (hp_not (by norm_num [p₁])) (hp_not (by norm_num [p₂])) hc1 hc2⟩
  · rw [pentagonCenterCell_def] at h
    have hm := mem_iInter₂.mp h (pentagonTri 0 2 3) (by simp [pentagonCenterSimplices_def])
    rw [pentagonTri_def] at hm
    have hm1 := ((mem_supportHull_triple_iff_of_cross2_neg
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide))).mp hm).1
    linarith
  · rw [pentagonWingCell_def] at h
    have hm := mem_iInter₂.mp h (pentagonTri 0 1 2) (by simp [pentagonWingSimplices_def])
    rw [pentagonTri_def] at hm
    have hm1 := ((mem_supportHull_triple_iff_of_cross2_neg
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide))).mp hm).2.2
    rw [cross2_def] at hm1 hc2; linarith

/-- **Figure 3.1 bottom-right (5-vertex support)**: `(pentagonPosSupport, {![0, 0], ![9/20, 3/20]})`
is separable, under standard Lean axioms. -/
theorem isSeparable_pentagon_bottomRight :
    IsSeparable pentagonPosSupport {![0, 0], ![9 / 20, 3 / 20]} := by
  obtain ⟨hl, hu⟩ := sqrt5_bounds; obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp1_int : (![9 / 20, 3 / 20] : Fin 2 → ℝ) ∈ interior (pentagonTri 0 1 3) := by
    rw [pentagonTri_def]
    refine mem_interior_supportHull_triple_of_cross2_neg
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide)) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_three,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        generalize Real.sin (Real.pi / 5) = S at hsl hsu ⊢
        ring_nf; (try simp only [hsq5]); nlinarith
  have hp2_int : (![0, 0] : Fin 2 → ℝ) ∈ interior (pentagonTri 0 1 3) := by
    rw [pentagonTri_def]
    refine mem_interior_supportHull_triple_of_cross2_neg
      (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide)) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_three,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        generalize Real.sin (Real.pi / 5) = S at hsl hsu ⊢
        ring_nf; (try simp only [hsq5]); nlinarith
  have hp_not {q : Fin 2 → ℝ} (hq : q 0 ^ 2 + q 1 ^ 2 < 1) : q ∉ pentagonPosSupport := fun h ↦ by
    obtain ⟨i, hi⟩ := mem_pentagonPosSupport_iff.mp h
    have hsq := pentagonVertex_norm_sq i; rw [hi] at hsq; linarith
  have hc1 : 0 < cross2 (pentagonVertex 0) (pentagonVertex 2) ![9 / 20, 3 / 20] := by
    simp only [cross2_def, pentagonVertex_zero, pentagonVertex_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; nlinarith
  have hc2 : cross2 (pentagonVertex 0) (pentagonVertex 2) ![0, 0] < 0 := by
    simp only [cross2_def, pentagonVertex_zero, pentagonVertex_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; nlinarith
  have heq_set : ({![9 / 20, 3 / 20], ![0, 0]} : Finset (Fin 2 → ℝ)) =
      {![0, 0], ![9 / 20, 3 / 20]} := by ext x; simp; tauto
  rw [← heq_set]
  exact pentagon_isSeparable_of_chord02 hp1_int hp2_int
    (hp_not (by norm_num)) (hp_not (by norm_num)) hc1 hc2

/-- Intersection point `X1425` of diagonals `v_0 v_2` and `v_1 v_4`, included as the 6th positive
vertex in the bottom-right pentagon of Figure 3.1 (`main.tex:1190, 1228`). -/
noncomputable def pentagonX1425 : Fin 2 → ℝ :=
  (1 - (3 - Real.sqrt 5) / 2) • pentagonVertex 0 + ((3 - Real.sqrt 5) / 2) • pentagonVertex 2

theorem pentagonX1425_def : pentagonX1425 =
    (1 - (3 - Real.sqrt 5) / 2) • pentagonVertex 0 +
      ((3 - Real.sqrt 5) / 2) • pentagonVertex 2 := by rfl

/-- **Figure 3.1 bottom-right (`main.tex:1228, 1237-1238`)**: adding the diagonal intersection
`pentagonX1425` still leaves `{![0, 0], ![9/20, 3/20]}` separable, under standard Lean axioms. -/
theorem isSeparable_pentagon_bottomRight_six :
    IsSeparable (insert pentagonX1425 pentagonPosSupport) {![0, 0], ![9 / 20, 3 / 20]} := by
  obtain ⟨hl, hu⟩ := sqrt5_bounds; obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
  have hmem_hull : pentagonX1425 ∈ supportHull pentagonPosSupport := by
    have h0 : pentagonVertex 0 ∈ supportHull pentagonPosSupport :=
      subset_supportHull _ (mem_pentagonPosSupport_iff.mpr ⟨0, rfl⟩)
    have h2 : pentagonVertex 2 ∈ supportHull pentagonPosSupport :=
      subset_supportHull _ (mem_pentagonPosSupport_iff.mpr ⟨2, rfl⟩)
    exact (isPolytope_supportHull pentagonPosSupport).convex h0 h2 (by nlinarith) (by nlinarith)
      (by ring)
  have hhull : supportHull (insert pentagonX1425 pentagonPosSupport) =
      supportHull pentagonPosSupport := by
    rw [supportHull_def, supportHull_def, Finset.coe_insert]
    rw [supportHull_def] at hmem_hull
    exact Subset.antisymm (convexHull_min (Set.insert_subset hmem_hull
      (subset_convexHull ℝ _)) (convex_convexHull ℝ _)) (convexHull_mono (Set.subset_insert _ _))
  have hdim6 : supportDim (insert pentagonX1425 pentagonPosSupport) = 2 := by
    rw [supportDim_def, hhull, ← supportDim_def, supportDim_pentagonPosSupport]
  have htri6 (i j k : Fin 5) (hij : i < j) (hjk : j < k) :
      pentagonTri i j k ∈ dSimplices (insert pentagonX1425 pentagonPosSupport) := by
    obtain ⟨V, hVA, hVaff, hVc, hVh⟩ := mem_dSimplices_iff.mp (pentagonTri_mem_dSimplices hij hjk)
    rw [mem_dSimplices_iff]
    refine ⟨V, hVA.trans (Finset.subset_insert _ _), hVaff, ?_, hVh⟩
    rw [hdim6]; rw [supportDim_pentagonPosSupport] at hVc; exact hVc
  have hsep_base := isSeparable_pentagon_bottomRight
  rw [isSeparable_iff] at hsep_base ⊢
  refine ⟨Finset.disjoint_insert_left.mpr ⟨?_, hsep_base.1⟩, hhull ▸ hsep_base.2.1,
    fun ⟨D, hD, hsub⟩ ↦ ?_⟩
  · intro hm
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rcases Finset.mem_insert.mp hm with heq | hm
    · have h1 := congrFun heq.symm 1
      simp only [pentagonX1425, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pentagonVertex_zero,
        pentagonVertex_two, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      ring_nf at h1; simp only [hsq5] at h1; linarith
    · rw [Finset.mem_singleton] at hm
      have h1 := congrFun hm.symm 1
      simp only [pentagonX1425, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pentagonVertex_zero,
        pentagonVertex_two, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      ring_nf at h1; simp only [hsq5] at h1; linarith
  · rcases pentagon_cell_chord02_dichotomy hhull
        (htri6 0 1 2 (by decide) (by decide)) (htri6 0 2 3 (by decide) (by decide))
        (htri6 0 3 4 (by decide) (by decide)) hD with hpos | hneg
    · have h0 := hpos ![0, 0] (hsub (by simp))
      simp only [cross2_def, pentagonVertex_zero, pentagonVertex_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0; nlinarith
    · have h1 := hneg ![9 / 20, 3 / 20] (hsub (by simp))
      simp only [cross2_def, pentagonVertex_zero, pentagonVertex_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h1; nlinarith

end PentagonExample

end Papers.arxiv_2512_07373
