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

public import Papers.arxiv_2512_07373.NonseparableExamples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Figure 3.1 Pentagon Subfigures Base: Top-Center, Bottom-Left & Six-Vertex Setup

Base formalization of the top-center and bottom-left pentagon panels of Figure 3.1
(`main.tex:898-1249`) and the six-vertex positive support setup for the
bottom-center panel from Feliu, Ferrer, and Telek (`arXiv:2512.07373 (v3)`), proved completely
under standard Lean axioms.

## Main declarations

- **Figure 3.1 top-center (`main.tex:951-1003`)**: `pentagonTopCenterNegSupport`,
  `pentagonTopCenterCell_unique`, `isNonseparable_pentagon_topCenter`.
- **Figure 3.1 bottom-left (`main.tex:1052-1103`)**: `pentagonBottomLeftNegSupport`,
  `pentagon_bottomLeft_tikz_erratum`, `pentagonBottomLeftCell_unique`,
  `isNonseparable_pentagon_bottomLeft`.
- **Six-vertex positive support (`main.tex:1105-1170`)**: `pentagonSixVert`,
  `pentagonSixPosSupport`, `pentagonSixTri`, `supportDim_pentagonSixPosSupport`.

## Formalization notes

- In Figure 3.1 bottom-left (`main.tex:1096-1098`, `arXiv:2512.07373v3`), the third TikZ
  blue point `(0, -0.82)` lies strictly below the bottom pentagon edge `y = -(1 + \sqrt{5})/4`
  and outside `supportHull pentagonPosSupport` (`pentagon_bottomLeft_tikz_erratum`). Replacing it
  with the bottom-edge midpoint `![0, -(1 + Real.sqrt 5) / 4]` on the boundary of
  `pentagonCorrCell` gives the nonseparable three-point configuration
  `pentagonBottomLeftNegSupport` (`isNonseparable_pentagon_bottomLeft`).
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

/-- Any point inside the open unit disk is absent from `pentagonPosSupport`. -/
theorem pentagon_pt_notMem_posSupport {q : Fin 2 → ℝ} (hq : q 0 ^ 2 + q 1 ^ 2 < 1) :
    q ∉ pentagonPosSupport := fun h ↦ by
  obtain ⟨i, hi⟩ := mem_pentagonPosSupport_iff.mp h
  have hsq := pentagonVertex_norm_sq i
  rw [hi] at hsq
  linarith

/-- A top-dimensional chamber `C` of `topRegularCells Apos` containing `p` in its interior is the
unique top-dimensional chamber containing `p`. -/
theorem cell_unique_of_pt_interior {Apos : Finset (Fin 2 → ℝ)} {C : Set (Fin 2 → ℝ)}
    (hAdim : supportDim Apos = 2) (hC : C ∈ topRegularCells Apos)
    {p : Fin 2 → ℝ} (hp_int : p ∈ interior C)
    {D : Set (Fin 2 → ℝ)} (hD : D ∈ topRegularCells Apos) (hp_D : p ∈ D) : D = C := by
  by_contra hne
  obtain ⟨hDconv, hDne, _, hDdim, _, _⟩ := mem_topRegularCells_iff_simplex_chamber.mp hD
  have hDpoly :=
    (isPolyhedralSubdivision_commonRegularRefinement Apos).isPolytope_of_mem
      (mem_topRegularCells_iff.mp hD).1
  have hDint_eq : interior D = intrinsicInterior ℝ D :=
    interior_eq_intrinsicInterior_local hDne (hDdim.trans hAdim)
  have hp_cl : p ∈ closure (interior D) := by
    rw [hDint_eq, Convex.closure_intrinsicInterior_eq_of_isClosed hDconv hDpoly.isCompact.isClosed]
    exact hp_D
  obtain ⟨z, hz_intC, hz_intD⟩ := mem_closure_iff.mp hp_cl (interior C) isOpen_interior hp_int
  have hCdim :=
    (mem_topRegularCells_iff_simplex_chamber.mp hC).2.2.2.1.trans hAdim
  have hCint_eq : interior C = intrinsicInterior ℝ C :=
    interior_eq_intrinsicInterior_local ⟨p, interior_subset hp_int⟩ hCdim
  exact Set.disjoint_left.mp
    ((isPolyhedralSubdivision_commonRegularRefinement Apos).disjoint_intrinsicInterior
      (mem_topRegularCells_iff.mp hD).1 (mem_topRegularCells_iff.mp hC).1 hne)
    (hDint_eq ▸ hz_intD) (hCint_eq ▸ hz_intC)

/-! ### 1. Figure 3.1 top-center (`main.tex:951-1003`) -/

section Fig31TopCenter

/-- Three-point negative support $\mathcal{A}_- = \{(0, 0), (0.27, 0.13), (0, 0.3)\}$ from the
top-center pentagon of Figure 3.1 (`main.tex:997-999`). -/
noncomputable def pentagonTopCenterNegSupport : Finset (Fin 2 → ℝ) :=
  {![0, 0], ![27 / 100, 13 / 100], ![0, 3 / 10]}

theorem pentagonTopCenterNegSupport_def :
    pentagonTopCenterNegSupport = {![0, 0], ![27 / 100, 13 / 100], ![0, 3 / 10]} := by rfl

private lemma pentagonTopCenter_tri023 {q : Fin 2 → ℝ}
    (hq : q = ![0, 0] ∨ q = ![27 / 100, 13 / 100] ∨ q = ![0, 3 / 10]) :
    q ∈ interior (pentagonTri 0 2 3) := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  rw [pentagonTri_def]
  refine mem_interior_supportHull_triple_of_cross2_neg
    (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide : (2 : Fin 5) < 3))
    ?_ ?_ ?_ <;>
    · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_two, pentagonVertex_three,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hq with rfl | rfl | rfl <;>
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hS_def, hR_def]; ring_nf; nlinarith only [hl, hu, hsl, hsu]

private lemma pentagonTopCenter_tri134 {q : Fin 2 → ℝ}
    (hq : q = ![0, 0] ∨ q = ![27 / 100, 13 / 100] ∨ q = ![0, 3 / 10]) :
    q ∈ interior (pentagonTri 1 3 4) := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  rw [pentagonTri_def]
  refine mem_interior_supportHull_triple_of_cross2_neg
    (cross2_pentagonVertex_neg (by decide : (1 : Fin 5) < 3) (by decide : (3 : Fin 5) < 4))
    ?_ ?_ ?_ <;>
    · simp only [cross2_def, pentagonVertex_one, pentagonVertex_three, pentagonVertex_four,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hq with rfl | rfl | rfl <;>
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hS_def, hR_def]; ring_nf; rw [hR2]; nlinarith only [hl, hu, hsl, hsu]

private lemma pentagonTopCenter_tri240 {q : Fin 2 → ℝ}
    (hq : q = ![0, 0] ∨ q = ![27 / 100, 13 / 100] ∨ q = ![0, 3 / 10]) :
    q ∈ interior (pentagonTri 2 4 0) := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  rw [pentagonTri_perm_240, pentagonTri_def]
  refine mem_interior_supportHull_triple_of_cross2_neg
    (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide : (2 : Fin 5) < 4))
    ?_ ?_ ?_ <;>
    · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_two, pentagonVertex_four,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hq with rfl | rfl | rfl <;>
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]

private lemma pentagonTopCenter_tri301 {q : Fin 2 → ℝ}
    (hq : q = ![0, 0] ∨ q = ![27 / 100, 13 / 100] ∨ q = ![0, 3 / 10]) :
    q ∈ interior (pentagonTri 3 0 1) := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  rw [pentagonTri_perm_301, pentagonTri_def]
  refine mem_interior_supportHull_triple_of_cross2_neg
    (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide : (1 : Fin 5) < 3))
    ?_ ?_ ?_ <;>
    · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_three,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hq with rfl | rfl | rfl <;>
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]

private lemma pentagonTopCenter_tri412 {q : Fin 2 → ℝ}
    (hq : q = ![0, 0] ∨ q = ![27 / 100, 13 / 100] ∨ q = ![0, 3 / 10]) :
    q ∈ interior (pentagonTri 4 1 2) := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  rw [pentagonTri_perm_412, pentagonTri_def]
  refine mem_interior_supportHull_triple_of_cross2_neg
    (cross2_pentagonVertex_neg (by decide : (1 : Fin 5) < 2) (by decide : (2 : Fin 5) < 4))
    ?_ ?_ ?_ <;>
    · simp only [cross2_def, pentagonVertex_one, pentagonVertex_two, pentagonVertex_four,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hq with rfl | rfl | rfl <;>
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hS_def, hR_def]; ring_nf; rw [hR2]; nlinarith only [hl, hu, hsl, hsu]

private lemma pentagonTopCenter_pt_in_interior {q : Fin 2 → ℝ}
    (hq : q = ![0, 0] ∨ q = ![27 / 100, 13 / 100] ∨ q = ![0, 3 / 10]) :
    q ∈ ⋂ Δ ∈ pentagonCenterSimplices, interior Δ := by
  rw [mem_iInter₂]
  intro Δ hΔ
  simp only [pentagonCenterSimplices_def, Finset.mem_insert, Finset.mem_singleton] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl
  · exact pentagonTopCenter_tri023 hq
  · exact pentagonTopCenter_tri134 hq
  · exact pentagonTopCenter_tri240 hq
  · exact pentagonTopCenter_tri301 hq
  · exact pentagonTopCenter_tri412 hq

/-- **Figure 3.1 top-center (`main.tex:951-1003`)**: `(pentagonPosSupport,
pentagonTopCenterNegSupport)` is nonseparable, under standard Lean axioms. -/
theorem isNonseparable_pentagon_topCenter :
    IsNonseparable pentagonPosSupport pentagonTopCenterNegSupport := by
  have hsub_cell : (pentagonTopCenterNegSupport : Set (Fin 2 → ℝ)) ⊆ pentagonCenterCell := by
    intro b hb
    simp only [pentagonTopCenterNegSupport_def, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rw [pentagonCenterCell_def]
    rcases hb with rfl | rfl | rfl
    · exact mem_iInter₂.mpr fun Δ hΔ ↦
        interior_subset (mem_iInter₂.mp (pentagonTopCenter_pt_in_interior (Or.inl rfl)) Δ hΔ)
    · exact mem_iInter₂.mpr fun Δ hΔ ↦ interior_subset
        (mem_iInter₂.mp (pentagonTopCenter_pt_in_interior (Or.inr (Or.inl rfl))) Δ hΔ)
    · exact mem_iInter₂.mpr fun Δ hΔ ↦ interior_subset
        (mem_iInter₂.mp (pentagonTopCenter_pt_in_interior (Or.inr (Or.inr rfl))) Δ hΔ)
  refine isNonseparable_iff.mpr ⟨Finset.disjoint_right.mpr fun b hb ↦ ?_, fun b hb ↦ ?_,
    pentagonCenterCell, pentagonCenterCell_mem_topRegularCells.1, hsub_cell⟩
  · simp only [pentagonTopCenterNegSupport_def, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> exact pentagon_pt_notMem_posSupport (by norm_num)
  · have hb' := hsub_cell hb
    rw [pentagonCenterCell_def] at hb'
    exact pentagonTri_subset_posSupport 0 2 3 (mem_iInter₂.mp hb' (pentagonTri 0 2 3)
      (by simp only [pentagonCenterSimplices_def, Finset.mem_insert, true_or]))

/-- **Figure 3.1 top-center cell uniqueness**: `pentagonCenterCell` is the unique chamber in
`topRegularCells pentagonPosSupport` containing `pentagonTopCenterNegSupport`, under standard Lean
axioms. -/
theorem pentagonTopCenterCell_unique :
    ∀ D ∈ topRegularCells pentagonPosSupport,
      (pentagonTopCenterNegSupport : Set (Fin 2 → ℝ)) ⊆ D → D = pentagonCenterCell := by
  intro D hD hsub
  have hp0_int : (![0, 0] : Fin 2 → ℝ) ∈ interior pentagonCenterCell := by
    have hsub_int : (⋂ Δ ∈ pentagonCenterSimplices, interior Δ) ⊆ pentagonCenterCell := by
      rw [pentagonCenterCell_def]
      exact fun y hy ↦ mem_iInter₂.mpr fun Δ hΔ ↦ interior_subset (mem_iInter₂.mp hy Δ hΔ)
    exact interior_maximal hsub_int (isOpen_biInter_finset fun _ _ ↦ isOpen_interior)
      (pentagonTopCenter_pt_in_interior (Or.inl rfl))
  exact cell_unique_of_pt_interior supportDim_pentagonPosSupport
    pentagonCenterCell_mem_topRegularCells.1 hp0_int hD
    (hsub (by simp [pentagonTopCenterNegSupport_def]))

end Fig31TopCenter

/-! ### 2. Figure 3.1 bottom-left (`main.tex:1052-1103`) -/

section Fig31BottomLeft

/-- Repaired three-point negative support
$\mathcal{A}_- = \{(-0.3, -0.6), (0.3, -0.6), (0, -(1 + \sqrt{5})/4)\}$ from the bottom-left
pentagon of Figure 3.1 (`main.tex:1096-1098`), replacing `(0, -0.82)` by the bottom-edge midpoint
lying on $\partial\mathrm{conv}(\mathcal{A}_+) \cap \partial\mathrm{pentagonCorrCell}$. -/
noncomputable def pentagonBottomLeftNegSupport : Finset (Fin 2 → ℝ) :=
  {![-(3 / 10), -(3 / 5)], ![3 / 10, -(3 / 5)], ![0, -(1 + Real.sqrt 5) / 4]}

theorem pentagonBottomLeftNegSupport_def :
    pentagonBottomLeftNegSupport =
      {![-(3 / 10), -(3 / 5)], ![3 / 10, -(3 / 5)], ![0, -(1 + Real.sqrt 5) / 4]} := by rfl

private lemma pentagonBottomLeft_pt_in_interior {x : ℝ} (hx : x = -(3 / 10) ∨ x = 3 / 10) :
    (![x, -(3 / 5)] : Fin 2 → ℝ) ∈ ⋂ Δ ∈ pentagonCorrSimplices, interior Δ := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, hu, hsl, hsu⟩ := sqrt5_sin_pi_div_five_pack
  have htri (i j k : Fin 5) (hij : i < j) (hjk : j < k)
      (h1 : cross2 (pentagonVertex i) (pentagonVertex j) ![x, -(3 / 5)] < 0)
      (h2 : cross2 (pentagonVertex j) (pentagonVertex k) ![x, -(3 / 5)] < 0)
      (h3 : cross2 (pentagonVertex k) (pentagonVertex i) ![x, -(3 / 5)] < 0) :
      (![x, -(3 / 5)] : Fin 2 → ℝ) ∈ interior (pentagonTri i j k) := by
    rw [pentagonTri_def]
    exact mem_interior_supportHull_triple_of_cross2_neg (cross2_pentagonVertex_neg hij hjk) h1 h2 h3
  rw [mem_iInter₂]
  intro Δ hΔ
  simp only [pentagonCorrSimplices_def, Finset.mem_insert, Finset.mem_singleton] at hΔ
  rcases hΔ with rfl | rfl | rfl
  · refine htri 0 2 3 (by decide) (by decide) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_two, pentagonVertex_three,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases hx with rfl | rfl <;>
          · rw [hS_def, hR_def]; ring_nf; nlinarith only [hl, hu, hsl, hsu]
  · refine htri 1 2 3 (by decide) (by decide) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_one, pentagonVertex_two, pentagonVertex_three,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases hx with rfl | rfl <;>
          · rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]
  · refine htri 2 3 4 (by decide) (by decide) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_two, pentagonVertex_three, pentagonVertex_four,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases hx with rfl | rfl <;>
          · rw [hS_def, hR_def]; ring_nf; (try rw [hR2]); nlinarith only [hl, hu, hsl, hsu]

/-- **Figure 3.1 bottom-left TikZ erratum (`main.tex:1098`)**: the literal TikZ coordinate
`(0, -0.82)` lies strictly below the bottom pentagon edge $y = -(1 + \sqrt{5})/4 \approx -0.809017$
and therefore outside `supportHull pentagonPosSupport`, under standard Lean axioms. -/
theorem pentagon_bottomLeft_tikz_erratum :
    (![0, -(82 / 100)] : Fin 2 → ℝ) ∉ supportHull pentagonPosSupport := by
  intro hmem
  rw [supportHull_def] at hmem
  have hconv : Convex ℝ {x : Fin 2 → ℝ | -(1 + Real.sqrt 5) / 4 ≤ x 1} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    have h3 : a * (-(1 + Real.sqrt 5) / 4) + b * (-(1 + Real.sqrt 5) / 4) =
        -(1 + Real.sqrt 5) / 4 := by linear_combination (-(1 + Real.sqrt 5) / 4) * hab
    linarith only [h1, h2, h3]
  have hsub : (pentagonPosSupport : Set (Fin 2 → ℝ)) ⊆
      {x : Fin 2 → ℝ | -(1 + Real.sqrt 5) / 4 ≤ x 1} := by
    intro x hx
    obtain ⟨k, rfl⟩ := mem_pentagonPosSupport_iff.mp (Finset.mem_coe.mp hx)
    have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Set.mem_ofPred_eq, pentagonVertex_zero, pentagonVertex_one,
        pentagonVertex_two, pentagonVertex_three, pentagonVertex_four,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      linarith only [hnn]
  have hle := convexHull_min hsub hconv hmem
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  obtain ⟨_, hu⟩ := sqrt5_tight_bounds
  linarith only [hle, hu]

/-- **Figure 3.1 bottom-left (`main.tex:1052-1103`)**: `(pentagonPosSupport,
pentagonBottomLeftNegSupport)` is nonseparable inside the bottom chamber `pentagonCorrCell`, under
standard Lean axioms. -/
theorem isNonseparable_pentagon_bottomLeft :
    IsNonseparable pentagonPosSupport pentagonBottomLeftNegSupport := by
  have hmid : (1 / 2 : ℝ) • pentagonVertex 2 + (1 / 2 : ℝ) • pentagonVertex 3 =
      ![0, -(1 + Real.sqrt 5) / 4] := by
    ext i
    have hi : i = 0 ∨ i = 1 := by revert i; decide
    rcases hi with rfl | rfl <;>
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pentagonVertex_two,
          pentagonVertex_three, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
  have hq3_tri {i j k : Fin 5} (h2 : i = 2 ∨ j = 2 ∨ k = 2)
      (h3 : i = 3 ∨ j = 3 ∨ k = 3) :
      (![0, -(1 + Real.sqrt 5) / 4] : Fin 2 → ℝ) ∈ pentagonTri i j k := by
    have hv2 : pentagonVertex 2 ∈
        supportHull {pentagonVertex i, pentagonVertex j, pentagonVertex k} := by
      refine subset_supportHull _ ?_
      rcases h2 with rfl | rfl | rfl <;> simp
    have hv3 : pentagonVertex 3 ∈
        supportHull {pentagonVertex i, pentagonVertex j, pentagonVertex k} := by
      refine subset_supportHull _ ?_
      rcases h3 with rfl | rfl | rfl <;> simp
    rw [pentagonTri_def, ← hmid]
    exact (isPolytope_supportHull _).convex hv2 hv3 (by norm_num) (by norm_num) (by norm_num)
  have hq3_sq : (0 : ℝ) ^ 2 + (-(1 + Real.sqrt 5) / 4) ^ 2 < 1 := by
    obtain ⟨_, hu⟩ := sqrt5_tight_bounds
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith only [hu, hsq]
  have hsub_cell : (pentagonBottomLeftNegSupport : Set (Fin 2 → ℝ)) ⊆ pentagonCorrCell := by
    intro b hb
    simp only [pentagonBottomLeftNegSupport_def, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rw [pentagonCorrCell_def, mem_iInter₂]
    intro Δ hΔ
    rcases hb with rfl | rfl | rfl
    · exact interior_subset (mem_iInter₂.mp (pentagonBottomLeft_pt_in_interior (Or.inl rfl)) Δ hΔ)
    · exact interior_subset (mem_iInter₂.mp (pentagonBottomLeft_pt_in_interior (Or.inr rfl)) Δ hΔ)
    · simp only [pentagonCorrSimplices_def, Finset.mem_insert, Finset.mem_singleton] at hΔ
      rcases hΔ with rfl | rfl | rfl
      · exact hq3_tri (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      · exact hq3_tri (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      · exact hq3_tri (Or.inl rfl) (Or.inr (Or.inl rfl))
  refine isNonseparable_iff.mpr ⟨Finset.disjoint_right.mpr fun b hb ↦ ?_, fun b hb ↦ ?_,
    pentagonCorrCell, pentagonCorrCell_mem_topRegularCells.1, hsub_cell⟩
  · simp only [pentagonBottomLeftNegSupport_def, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact pentagon_pt_notMem_posSupport (by norm_num)
    · exact pentagon_pt_notMem_posSupport (by norm_num)
    · exact pentagon_pt_notMem_posSupport (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact hq3_sq)
  · have hb' := hsub_cell hb
    rw [pentagonCorrCell_def] at hb'
    exact pentagonTri_subset_posSupport 0 2 3 (mem_iInter₂.mp hb' (pentagonTri 0 2 3)
      (by simp only [pentagonCorrSimplices_def, Finset.mem_insert, true_or]))

/-- **Figure 3.1 bottom-left cell uniqueness**: `pentagonCorrCell` is the unique chamber in
`topRegularCells pentagonPosSupport` containing `pentagonBottomLeftNegSupport`, under standard Lean
axioms. -/
theorem pentagonBottomLeftCell_unique :
    ∀ D ∈ topRegularCells pentagonPosSupport,
      (pentagonBottomLeftNegSupport : Set (Fin 2 → ℝ)) ⊆ D → D = pentagonCorrCell := by
  intro D hD hsub
  have hp0_int : (![-(3 / 10), -(3 / 5)] : Fin 2 → ℝ) ∈ interior pentagonCorrCell := by
    have hsub_int : (⋂ Δ ∈ pentagonCorrSimplices, interior Δ) ⊆ pentagonCorrCell := by
      rw [pentagonCorrCell_def]
      exact fun y hy ↦ mem_iInter₂.mpr fun Δ hΔ ↦ interior_subset (mem_iInter₂.mp hy Δ hΔ)
    exact interior_maximal hsub_int (isOpen_biInter_finset fun _ _ ↦ isOpen_interior)
      (pentagonBottomLeft_pt_in_interior (Or.inl rfl))
  exact cell_unique_of_pt_interior supportDim_pentagonPosSupport
    pentagonCorrCell_mem_topRegularCells.1 hp0_int hD
    (hsub (by simp [pentagonBottomLeftNegSupport_def]))

end Fig31BottomLeft

/-! ### 3. Figure 3.1 bottom-center six-vertex setup (`main.tex:1105-1170`) -/

section Fig31BottomCenterSetup

/-- Closed-form x-coordinate of the inner pentagram intersection vertex `pentagonX1425`. -/
theorem pentagonX1425_apply_zero :
    pentagonX1425 0 = ((3 - Real.sqrt 5) / 2) * Real.sin (Real.pi / 5) := by
  rw [pentagonX1425_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pentagonVertex_zero,
    pentagonVertex_two, Matrix.cons_val_zero]
  ring

/-- Closed-form y-coordinate of `pentagonX1425`. -/
theorem pentagonX1425_apply_one :
    pentagonX1425 1 = (Real.sqrt 5 - 1) / 4 := by
  rw [pentagonX1425_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pentagonVertex_zero,
    pentagonVertex_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ring_nf; rw [hsq5]; ring

/-- `pentagonX1425` lies strictly inside the open unit disk. -/
theorem pentagonX1425_norm_sq_lt_one : pentagonX1425 0 ^ 2 + pentagonX1425 1 ^ 2 < 1 := by
  obtain ⟨R, S, hR_def, hS_def, hR2, hl, _, _, _⟩ := sqrt5_sin_pi_div_five_pack
  have hR3 : R ^ 3 = 5 * R := by rw [pow_succ, hR2]
  have hS2 : S ^ 2 = (5 - R) / 8 := by rw [← hS_def, ← hR_def]; exact sin_pi_div_five_sq
  rw [pentagonX1425_apply_zero, pentagonX1425_apply_one, hR_def, hS_def]
  ring_nf; rw [hS2]; ring_nf; rw [hR3, hR2]; linarith only [hl]

/-- Six-vertex positive support indexing (`0..4` for pentagon vertices, `5` for `pentagonX1425`)
for Figure 3.1 bottom-center (`main.tex:1157-1162`). -/
noncomputable def pentagonSixVert : Fin 6 → Fin 2 → ℝ
  | 0 => pentagonVertex 0
  | 1 => pentagonVertex 1
  | 2 => pentagonVertex 2
  | 3 => pentagonVertex 3
  | 4 => pentagonVertex 4
  | 5 => pentagonX1425

theorem pentagonSixVert_def : pentagonSixVert = fun i : Fin 6 ↦ match i with
    | 0 => pentagonVertex 0
    | 1 => pentagonVertex 1
    | 2 => pentagonVertex 2
    | 3 => pentagonVertex 3
    | 4 => pentagonVertex 4
    | 5 => pentagonX1425 := by rfl

/-- Coordinate evaluation of `pentagonSixVert 0`. -/
theorem pentagonSixVert_zero : pentagonSixVert 0 = pentagonVertex 0 := by rfl
/-- Coordinate evaluation of `pentagonSixVert 1`. -/
theorem pentagonSixVert_one : pentagonSixVert 1 = pentagonVertex 1 := by rfl
/-- Coordinate evaluation of `pentagonSixVert 2`. -/
theorem pentagonSixVert_two : pentagonSixVert 2 = pentagonVertex 2 := by rfl
/-- Coordinate evaluation of `pentagonSixVert 3`. -/
theorem pentagonSixVert_three : pentagonSixVert 3 = pentagonVertex 3 := by rfl
/-- Coordinate evaluation of `pentagonSixVert 4`. -/
theorem pentagonSixVert_four : pentagonSixVert 4 = pentagonVertex 4 := by rfl
/-- Coordinate evaluation of `pentagonSixVert 5`. -/
theorem pentagonSixVert_five : pentagonSixVert 5 = pentagonX1425 := by rfl

/-- Embedding `Fin 5` into `Fin 6` agrees with `pentagonVertex` under `pentagonSixVert`. -/
theorem pentagonSixVert_castSucc (a : Fin 5) :
    pentagonSixVert ⟨a.1, Nat.lt_succ_of_lt a.2⟩ = pentagonVertex a := by
  fin_cases a <;> rfl

/-- `pentagonSixVert` is injective. -/
theorem pentagonSixVert_injective : Function.Injective pentagonSixVert := by
  intro i j hij
  have hnot (k : Fin 5) : pentagonVertex k ≠ pentagonX1425 := fun h ↦ by
    have hsq := pentagonVertex_norm_sq k
    rw [h] at hsq
    linarith [pentagonX1425_norm_sq_lt_one]
  fin_cases i <;> fin_cases j <;> simp only [pentagonSixVert_def] at hij
  all_goals first
    | rfl
    | exact absurd (pentagonVertex_injective hij) (by decide)
    | exact absurd hij (hnot _)
    | exact absurd hij.symm (hnot _)

/-- Six-vertex positive support `insert pentagonX1425 pentagonPosSupport` (`main.tex:1157-1162`).
-/
noncomputable def pentagonSixPosSupport : Finset (Fin 2 → ℝ) :=
  insert pentagonX1425 pentagonPosSupport

theorem pentagonSixPosSupport_def :
    pentagonSixPosSupport = insert pentagonX1425 pentagonPosSupport := by rfl

/-- `pentagonSixPosSupport` equals the image of `Finset.univ` under `pentagonSixVert`. -/
theorem pentagonSixPosSupport_eq_image :
    pentagonSixPosSupport = Finset.univ.image pentagonSixVert := by
  ext x
  rw [pentagonSixPosSupport_def, Finset.mem_insert, mem_pentagonPosSupport_iff, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨5, Finset.mem_univ _, rfl⟩
    · refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, Finset.mem_univ _, ?_⟩
      fin_cases i <;> rfl
  · rintro ⟨i, -, rfl⟩
    fin_cases i
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inr ⟨2, rfl⟩
    · exact Or.inr ⟨3, rfl⟩
    · exact Or.inr ⟨4, rfl⟩
    · exact Or.inl rfl

/-- Triangle spanned by three vertices `pentagonSixVert i`, `pentagonSixVert j`,
`pentagonSixVert k`. -/
noncomputable def pentagonSixTri (i j k : Fin 6) : Set (Fin 2 → ℝ) :=
  supportHull {pentagonSixVert i, pentagonSixVert j, pentagonSixVert k}

theorem pentagonSixTri_def (i j k : Fin 6) :
    pentagonSixTri i j k =
      supportHull {pentagonSixVert i, pentagonSixVert j, pentagonSixVert k} := by rfl

/-- Adding `pentagonX1425` leaves the convex hull `supportHull pentagonPosSupport` unchanged. -/
theorem supportHull_pentagonSixPosSupport_eq :
    supportHull pentagonSixPosSupport = supportHull pentagonPosSupport := by
  have hmem : pentagonX1425 ∈ supportHull pentagonPosSupport := by
    obtain ⟨hl, hu⟩ := sqrt5_bounds
    have h0 : pentagonVertex 0 ∈ supportHull pentagonPosSupport :=
      subset_supportHull _ (mem_pentagonPosSupport_iff.mpr ⟨0, rfl⟩)
    have h2 : pentagonVertex 2 ∈ supportHull pentagonPosSupport :=
      subset_supportHull _ (mem_pentagonPosSupport_iff.mpr ⟨2, rfl⟩)
    rw [pentagonX1425_def]
    exact (isPolytope_supportHull pentagonPosSupport).convex h0 h2 (by nlinarith) (by nlinarith)
      (by ring)
  rw [pentagonSixPosSupport_def, supportHull_def, supportHull_def, Finset.coe_insert]
  rw [supportHull_def] at hmem
  exact Subset.antisymm (convexHull_min (Set.insert_subset hmem (subset_convexHull ℝ _))
    (convex_convexHull ℝ _)) (convexHull_mono (Set.subset_insert _ _))

/-- Affine dimension of `pentagonSixPosSupport` equals `2`, under standard Lean axioms. -/
theorem supportDim_pentagonSixPosSupport : supportDim pentagonSixPosSupport = 2 := by
  rw [supportDim_def, supportHull_pentagonSixPosSupport_eq, ← supportDim_def]
  exact supportDim_pentagonPosSupport

end Fig31BottomCenterSetup

end Papers.arxiv_2512_07373
