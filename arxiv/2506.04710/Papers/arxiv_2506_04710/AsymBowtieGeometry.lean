module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Åkerstedt, Harald Hultin, B. L. G.
   Jonsson, "An Array Decomposition Method for Finite Arrays with Electrically Connected
   Elements for fast Toeplitz Solvers", arXiv:2506.04710 (v1), https://arxiv.org/abs/2506.04710,
   DOI: https://doi.org/10.1109/TAP.2025.3634975. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04710.EFIE
public import Papers.arxiv_2506_04710.ArrayGeometry
public import Papers.arxiv_2506_04710.MemoryScaling
public import Papers.arxiv_2506_04710.BlockToeplitzStructure
public import Papers.arxiv_2506_04710.SparseReconstruction

import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymmetric Bowtie RWG Element and Separated Nine-Component Array Mesh

This module constructs an explicit non-degenerate asymmetric planar bowtie Rao-Wilton-Glisson (RWG)
basis element `asymBowtieRWG` in `ℝ^3` (`areaPlus = 1 / 2`, `areaMinus = 1 / 2000000`,
`edgeLength = 1 / 1000`) together with its nine-component array mesh `asymArrayMesh`
(`dx = 10000`, `dy = 1 / 2`) under standard Lean axioms, establishing geometric bounds,
basis-function norm and surface-divergence estimates, pairwise disjointness of part supports
(`asymArrayMesh_disjoint`), and lossless `SparseADMStorage.ofMesh` reconstruction
(`asymArrayMesh_reconstructZPart_eq`).

## Main declarations

* `Papers.«arxiv-2506.04710».asymBowtieRWG`: asymmetric planar bowtie RWG basis element.
* `Papers.«arxiv-2506.04710».asymBowtieRWG_edgeLength`,
  `Papers.«arxiv-2506.04710».asymBowtieRWG_areaPlus`,
  `Papers.«arxiv-2506.04710».asymBowtieRWG_areaMinus`.
* `Papers.«arxiv-2506.04710».asymBowtie_mem_triPlus`,
  `Papers.«arxiv-2506.04710».asymBowtie_mem_triMinus`,
  `Papers.«arxiv-2506.04710».asymBowtie_mem_support`,
  `Papers.«arxiv-2506.04710».asymBowtie_norm_eval_le`,
  `Papers.«arxiv-2506.04710».asymBowtie_abs_div_le`.
* `Papers.«arxiv-2506.04710».asymArrayMesh`,
  `Papers.«arxiv-2506.04710».asymArrayMesh_disjoint`,
  `Papers.«arxiv-2506.04710».asymArrayMesh_reconstructZPart_eq`.

## Source correspondence

* Supports the genuine 3D RWG counterexample constructions for Section II.C (`eq:submatrixB34`)
  and Section II.E (`eq:efieldFF`) of Åkerstedt, Hultin, and Jonsson (`arXiv:2506.04710v1`).
-/

open MeasureTheory
open scoped Matrix RealInnerProductSpace

public section

namespace Papers.arxiv_2506_04710

private theorem affineIndependent_three_of_coords' {p0 p1 p2 : Point3}
    (h01_0 : (p1 -ᵥ p0) 0 ≠ 0) (h01_1 : (p1 -ᵥ p0) 1 = 0) (h02_1 : (p2 -ᵥ p0) 1 ≠ 0) :
    AffineIndependent ℝ ![p0, p1, p2] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  have h0 := congrArg (· (0 : Fin 3)) hg
  have h1 := congrArg (· (1 : Fin 3)) hg
  simp only [PiLp.zero_apply, huniv,
    Finset.sum_pair (by decide : (⟨1, by decide⟩ : { x : Fin 3 // x ≠ 0 }) ≠ ⟨2, by decide⟩),
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one] at h0 h1
  rw [h01_1, mul_zero, zero_add] at h1
  have hg2 : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp h1).resolve_right h02_1
  rw [hg2, zero_mul, add_zero] at h0
  have hg1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp h0).resolve_right h01_0
  fin_cases i <;> assumption

private theorem affineIndependent_three_of_coords_y {p0 p1 p2 : Point3}
    (h01_0 : (p1 -ᵥ p0) 0 = 0) (h01_1 : (p1 -ᵥ p0) 1 ≠ 0) (h02_0 : (p2 -ᵥ p0) 0 ≠ 0) :
    AffineIndependent ℝ ![p0, p1, p2] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  have h0 := congrArg (· (0 : Fin 3)) hg
  have h1 := congrArg (· (1 : Fin 3)) hg
  simp only [PiLp.zero_apply, huniv,
    Finset.sum_pair (by decide : (⟨1, by decide⟩ : { x : Fin 3 // x ≠ 0 }) ≠ ⟨2, by decide⟩),
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one] at h0 h1
  rw [h01_0, mul_zero, zero_add] at h0
  have hg2 : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp h0).resolve_right h02_0
  rw [hg2, zero_mul, add_zero] at h1
  have hg1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp h1).resolve_right h01_1
  fin_cases i <;> assumption

private lemma dist_eq_of_sq {x y : Point3} {d : ℝ} (hd : 0 ≤ d) (h : ‖x -ᵥ y‖ ^ 2 = d ^ 2) :
    dist x y = d := by
  rw [dist_eq_norm_vsub]
  nlinarith [norm_nonneg (x -ᵥ y)]

private theorem volume_of_right_angle_at_one' (s : Tri3)
    (hortho : ⟪s.points 2 -ᵥ s.points 1, s.points 0 -ᵥ s.points 1⟫ = 0) :
    s.volume = (2 : ℝ)⁻¹ * dist (s.points 0) (s.points 1) * dist (s.points 1) (s.points 2) := by
  have hface_vol : (s.faceOpposite 0).volume = dist (s.points 1) (s.points 2) := by
    rw [Affine.Simplex.volume_eq_dist]
    simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  have halt_mem : s.altitudeFoot 0 ∈ line[ℝ, s.points 1, s.points 2] := by
    have hmem := s.altitudeFoot_mem_affineSpan_image_compl 0
    have himg : s.points '' ({(0 : Fin 3)}ᶜ : Set (Fin 3)) = {s.points 1, s.points 2} := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i
        · exact False.elim (hi rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
    rwa [himg] at hmem
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp halt_mem
  have hvsub : s.altitudeFoot 0 -ᵥ s.points 1 = t • (s.points 2 -ᵥ s.points 1) := by
    rw [← ht, AffineMap.lineMap_apply, vadd_vsub]
  have hperp1 : ⟪s.altitudeFoot 0 -ᵥ s.points 1, s.points 0 -ᵥ s.altitudeFoot 0⟫ = 0 := by
    rw [← neg_vsub_eq_vsub_rev, inner_neg_left, neg_eq_zero]
    exact s.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (by decide)
  have hdecomp : s.points 0 -ᵥ s.altitudeFoot 0 =
      (s.points 0 -ᵥ s.points 1) - t • (s.points 2 -ᵥ s.points 1) := by
    rw [← hvsub, vsub_sub_vsub_cancel_right]
  simp only [hvsub, hdecomp, inner_smul_left, inner_sub_right, inner_smul_right, hortho,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real] at hperp1
  have hne21 : s.points 2 -ᵥ s.points 1 ≠ 0 :=
    vsub_ne_zero.mpr (s.independent.injective.ne (by decide))
  have ht0 : t = 0 := by
    have hmul : t * (t * ‖s.points 2 -ᵥ s.points 1‖ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact h'
      · exact False.elim (hne21 (norm_eq_zero.mp (sq_eq_zero_iff.mp h')))
  have hfoot : s.altitudeFoot 0 = s.points 1 := by
    rw [← ht, ht0, AffineMap.lineMap_apply_zero]
  rw [Affine.Simplex.volume, Affine.Simplex.height, hfoot, hface_vol]
  norm_num

/-- Area formula `(1 / 2) * d01 * d12` for a triangle in `Point3` with right angle at vertex `1`. -/
theorem rightTri3_volume {p0 p1 p2 : Point3} (hInd : AffineIndependent ℝ ![p0, p1, p2])
    (hortho : ⟪p2 -ᵥ p1, p0 -ᵥ p1⟫ = 0) {d01 d12 : ℝ} (hd01_nn : 0 ≤ d01) (hd12_nn : 0 ≤ d12)
    (hd01 : ‖p0 -ᵥ p1‖ ^ 2 = d01 ^ 2) (hd12 : ‖p1 -ᵥ p2‖ ^ 2 = d12 ^ 2) :
    (⟨![p0, p1, p2], hInd⟩ : Tri3).volume = (2 : ℝ)⁻¹ * d01 * d12 := by
  let s : Tri3 := ⟨![p0, p1, p2], hInd⟩
  change s.volume = (2 : ℝ)⁻¹ * d01 * d12
  rw [volume_of_right_angle_at_one' s hortho]
  exact congrArg₂ (· * ·) (congrArg _ (dist_eq_of_sq hd01_nn hd01))
    (dist_eq_of_sq hd12_nn hd12)

/-- Axis-aligned planar bounding box enclosure for the closed interior of a `Tri3`. -/
theorem tri3_planar_box (T : Tri3) {x0 x1 y0 y1 : ℝ}
    (hv : ∀ i : Fin 3,
      T.points i 0 ∈ Set.Icc x0 x1 ∧ T.points i 1 ∈ Set.Icc y0 y1 ∧ T.points i 2 = 0) :
    ∀ r ∈ T.closedInterior, r 0 ∈ Set.Icc x0 x1 ∧ r 1 ∈ Set.Icc y0 y1 ∧ r 2 = 0 := by
  intro r hr
  obtain ⟨w, hw1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
    (T.closedInterior_subset_affineSpan hr)
  have hw := (T.affineCombination_mem_closedInterior_iff hw1).mp hr
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  have hsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
  have hw0 := (hw 0).1
  have hw1' := (hw 1).1
  have hw2 := (hw 2).1
  obtain ⟨⟨hx00, hx01⟩, ⟨hy00, hy01⟩, hz0⟩ := hv 0
  obtain ⟨⟨hx10, hx11⟩, ⟨hy10, hy11⟩, hz1⟩ := hv 1
  obtain ⟨⟨hx20, hx21⟩, ⟨hy20, hy21⟩, hz2⟩ := hv 2
  change (∑ i : Fin 3, (w i • T.points i) 0) ∈ Set.Icc x0 x1 ∧
    (∑ i : Fin 3, (w i • T.points i) 1) ∈ Set.Icc y0 y1 ∧
    (∑ i : Fin 3, (w i • T.points i) 2) = 0
  simp only [Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by rw [hz0, hz1, hz2]; ring⟩
  · calc x0 = (w 0 + w 1 + w 2) * x0 := by rw [hsum, one_mul]
      _ ≤ w 0 * T.points 0 0 + w 1 * T.points 1 0 + w 2 * T.points 2 0 := by nlinarith
  · calc w 0 * T.points 0 0 + w 1 * T.points 1 0 + w 2 * T.points 2 0
        ≤ (w 0 + w 1 + w 2) * x1 := by nlinarith
      _ = x1 := by rw [hsum, one_mul]
  · calc y0 = (w 0 + w 1 + w 2) * y0 := by rw [hsum, one_mul]
      _ ≤ w 0 * T.points 0 1 + w 1 * T.points 1 1 + w 2 * T.points 2 1 := by nlinarith
  · calc w 0 * T.points 0 1 + w 1 * T.points 1 1 + w 2 * T.points 2 1
        ≤ (w 0 + w 1 + w 2) * y1 := by nlinarith
      _ = y1 := by rw [hsum, one_mul]

private theorem asymBowtie_inter_measure_zero (tp tm : Tri3)
    (htp : tp.points = ![!₂[(-1000 : ℝ), 0, 0], !₂[(0 : ℝ), 0, 0], !₂[(0 : ℝ), 1 / 1000, 0]])
    (htm : tm.points =
      ![!₂[(1 / 1000 : ℝ), 1 / 1000, 0], !₂[(0 : ℝ), 1 / 1000, 0], !₂[(0 : ℝ), 0, 0]]) :
    μHE[2] (tp.closedInterior ∩ tm.closedInterior) = 0 := by
  let f : ℝ → Point3 := fun t ↦ !₂[0, t, 0]
  have hf : Isometry f := isometry_iff_dist_eq.mpr fun t₁ t₂ ↦ by
    rw [dist_eq_norm, Real.dist_eq]
    have hsq : ‖f t₁ - f t₂‖ ^ 2 = |t₁ - t₂| ^ 2 := by
      simp [f, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sq_abs]
    nlinarith [norm_nonneg (f t₁ - f t₂), abs_nonneg (t₁ - t₂)]
  have hsub : tp.closedInterior ∩ tm.closedInterior ⊆ f '' Set.Icc 0 (1 / 1000) := by
    rintro x ⟨hxp, hxm⟩
    obtain ⟨wp, hwp1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (tp.closedInterior_subset_affineSpan hxp)
    have hwp := (tp.affineCombination_mem_closedInterior_iff hwp1).mp hxp
    obtain ⟨wm, hwm1, heq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (tm.closedInterior_subset_affineSpan hxm)
    have hwm := (tm.affineCombination_mem_closedInterior_iff hwm1).mp (heq ▸ hxm)
    have hcoord0 : (Finset.univ.affineCombination ℝ tp.points wp) 0 =
        (Finset.univ.affineCombination ℝ tm.points wm) 0 := congrArg (· (0 : Fin 3)) heq
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hwp1,
      Finset.affineCombination_eq_linear_combination _ _ _ hwm1] at hcoord0
    change (∑ i : Fin 3, (wp i • tp.points i) 0) = (∑ i : Fin 3, (wm i • tm.points i) 0)
      at hcoord0
    simp only [Fin.sum_univ_three, htp, htm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, PiLp.smul_apply, smul_eq_mul, mul_zero, add_zero] at hcoord0
    have hwp0 : wp 0 = 0 := by linarith [(hwp 0).1, (hwm 0).1]
    refine ⟨(1 / 1000 : ℝ) * wp 2, ⟨by have := (hwp 2).1; positivity, by
      have := (hwp 2).2; linarith⟩, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hwp1]
    ext i
    change (f ((1 / 1000 : ℝ) * wp 2)) i = (∑ j : Fin 3, (wp j • tp.points j) i)
    fin_cases i <;> simp [f, hwp0, Fin.sum_univ_three, htp, mul_comm]
  have h1_lt : μHE[1] (f '' Set.Icc 0 (1 / 1000)) < ⊤ := by
    rw [hf.euclideanHausdorffMeasure_image,
      show (1 : ℕ) = Module.finrank ℝ ℝ from (Module.finrank_self ℝ).symm,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  rcases Measure.euclideanHausdorffMeasure_zero_or_top (by decide : 1 < 2)
      (f '' Set.Icc 0 (1 / 1000)) with h0 | htop
  · exact measure_mono_null hsub h0
  · exact False.elim (h1_lt.ne htop)

/-- Non-degenerate asymmetric bowtie RWG basis element in `ℝ^3` (`areaPlus = 1 / 2`,
`areaMinus = 1 / 2000000`, `edgeLength = 1 / 1000`). -/
noncomputable def asymBowtieRWG : RWGElement :=
  let freeP : Point3 := !₂[(-1000 : ℝ), 0, 0]
  let edge0 : Point3 := !₂[(0 : ℝ), 0, 0]
  let edge1 : Point3 := !₂[(0 : ℝ), 1 / 1000, 0]
  let freeM : Point3 := !₂[(1 / 1000 : ℝ), 1 / 1000, 0]
  let tp : Tri3 := ⟨![freeP, edge0, edge1],
    affineIndependent_three_of_coords' (by simp [freeP, edge0]) (by simp [freeP, edge0])
      (by simp [freeP, edge1])⟩
  let tm : Tri3 := ⟨![freeM, edge1, edge0],
    affineIndependent_three_of_coords' (by simp [freeM, edge1]) (by simp [freeM, edge1])
      (by simp [freeM, edge0])⟩
  { triPlus := tp, triMinus := tm, edgeVert0 := edge0, edgeVert1 := edge1,
    freePlus := freeP, freeMinus := freeM, triPlus_eq := rfl, triMinus_eq := rfl,
    edge_ne := fun h ↦ by have h1 := congrArg (· (1 : Fin 3)) h; simp [edge0, edge1] at h1,
    areaPlus_pos := Affine.Simplex.volume_pos tp, areaMinus_pos := Affine.Simplex.volume_pos tm,
    inter_measure_zero := asymBowtie_inter_measure_zero tp tm rfl rfl }

/-- Vertex tuple of `asymBowtieRWG.triPlus`. -/
theorem asymBowtieRWG_triPlus_points :
    asymBowtieRWG.triPlus.points =
      ![!₂[(-1000 : ℝ), 0, 0], !₂[(0 : ℝ), 0, 0], !₂[(0 : ℝ), 1 / 1000, 0]] := by
  unfold asymBowtieRWG
  rfl

/-- Vertex tuple of `asymBowtieRWG.triMinus`. -/
theorem asymBowtieRWG_triMinus_points :
    asymBowtieRWG.triMinus.points =
      ![!₂[(1 / 1000 : ℝ), 1 / 1000, 0], !₂[(0 : ℝ), 1 / 1000, 0], !₂[(0 : ℝ), 0, 0]] := by
  unfold asymBowtieRWG
  rfl

/-- Free vertex `freePlus` of `asymBowtieRWG`. -/
theorem asymBowtieRWG_freePlus : asymBowtieRWG.freePlus = !₂[(-1000 : ℝ), 0, 0] := by
  unfold asymBowtieRWG
  rfl

/-- Free vertex `freeMinus` of `asymBowtieRWG`. -/
theorem asymBowtieRWG_freeMinus : asymBowtieRWG.freeMinus = !₂[(1 / 1000 : ℝ), 1 / 1000, 0] := by
  unfold asymBowtieRWG
  rfl

/-- Shared edge length `1 / 1000` of `asymBowtieRWG`. -/
theorem asymBowtieRWG_edgeLength : asymBowtieRWG.edgeLength = 1 / 1000 := by
  rw [RWGElement.edgeLength_def]
  have hsq : ‖asymBowtieRWG.edgeVert1 - asymBowtieRWG.edgeVert0‖ ^ 2 = (1 / 1000) ^ 2 := by
    unfold asymBowtieRWG
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  nlinarith [norm_nonneg (asymBowtieRWG.edgeVert1 - asymBowtieRWG.edgeVert0)]

/-- Area `1 / 2` of `asymBowtieRWG.triPlus`. -/
theorem asymBowtieRWG_areaPlus : asymBowtieRWG.triPlus.volume = 1 / 2 := by
  have h := rightTri3_volume asymBowtieRWG.triPlus.independent
    (by simp [EuclideanSpace.inner_eq_star_dotProduct])
    (by norm_num : (0 : ℝ) ≤ 1000) (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three])
    (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three])
  change asymBowtieRWG.triPlus.volume = (2 : ℝ)⁻¹ * 1000 * (1 / 1000) at h
  linarith

/-- Area `1 / 2000000` of `asymBowtieRWG.triMinus`. -/
theorem asymBowtieRWG_areaMinus : asymBowtieRWG.triMinus.volume = 1 / 2000000 := by
  have h := rightTri3_volume asymBowtieRWG.triMinus.independent
    (by simp [EuclideanSpace.inner_eq_star_dotProduct])
    (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three])
    (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three])
  change asymBowtieRWG.triMinus.volume = (2 : ℝ)⁻¹ * (1 / 1000) * (1 / 1000) at h
  linarith

/-- Coordinate bounds for points in `asymBowtieRWG.triPlus.closedInterior`. -/
theorem asymBowtie_mem_triPlus {r : Point3} (hr : r ∈ asymBowtieRWG.triPlus.closedInterior) :
    r 0 ∈ Set.Icc (-1000 : ℝ) 0 ∧ r 1 ∈ Set.Icc (0 : ℝ) (1 / 1000) ∧ r 2 = 0 :=
  tri3_planar_box asymBowtieRWG.triPlus (fun i ↦ by
    rw [asymBowtieRWG_triPlus_points]
    fin_cases i <;> simp [Set.mem_Icc]) r hr

/-- Coordinate bounds for points in `asymBowtieRWG.triMinus.closedInterior`. -/
theorem asymBowtie_mem_triMinus {r : Point3}
    (hr : r ∈ asymBowtieRWG.triMinus.closedInterior) :
    r 0 ∈ Set.Icc (0 : ℝ) (1 / 1000) ∧ r 1 ∈ Set.Icc (0 : ℝ) (1 / 1000) ∧ r 2 = 0 :=
  tri3_planar_box asymBowtieRWG.triMinus (fun i ↦ by
    rw [asymBowtieRWG_triMinus_points]
    fin_cases i <;> simp [Set.mem_Icc]) r hr

/-- Coordinate bounds for points in `asymBowtieRWG.support`. -/
theorem asymBowtie_mem_support {r : Point3} (hr : r ∈ asymBowtieRWG.support) :
    r 0 ∈ Set.Icc (-1000 : ℝ) (1 / 1000) ∧ r 1 ∈ Set.Icc (0 : ℝ) (1 / 1000) ∧ r 2 = 0 := by
  rcases hr with hr | hr
  · obtain ⟨h0, h1, h2⟩ := asymBowtie_mem_triPlus hr
    exact ⟨⟨h0.1, by linarith [h0.2]⟩, h1, h2⟩
  · obtain ⟨h0, h1, h2⟩ := asymBowtie_mem_triMinus hr
    exact ⟨⟨by linarith [h0.1], h0.2⟩, h1, h2⟩

/-- Pointwise Euclidean norm bound `‖asymBowtieRWG.eval r‖ ≤ 2`. -/
theorem asymBowtie_norm_eval_le (r : Point3) : ‖asymBowtieRWG.eval r‖ ≤ 2 := by
  classical
  rw [asymBowtieRWG.eval_def]
  split_ifs with h1 h2
  · obtain ⟨h0, h1', h2'⟩ := asymBowtie_mem_triPlus h1
    rw [norm_smul, asymBowtieRWG_edgeLength, asymBowtieRWG_areaPlus]
    have hcoeff : ‖((1 / 1000 : ℝ) / (2 * (1 / 2)))‖ = 1 / 1000 := by norm_num
    have hsq : ‖r - asymBowtieRWG.freePlus‖ ^ 2 ≤ 1001 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, asymBowtieRWG_freePlus]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, h2', sub_zero]
      nlinarith [h0.1, h0.2, h1'.1, h1'.2]
    rw [hcoeff]
    linarith [le_of_sq_le_sq hsq (by norm_num : (0 : ℝ) ≤ 1001)]
  · obtain ⟨h0, h1', h2'⟩ := asymBowtie_mem_triMinus h2
    rw [norm_smul, asymBowtieRWG_edgeLength, asymBowtieRWG_areaMinus]
    have hcoeff : ‖((1 / 1000 : ℝ) / (2 * (1 / 2000000)))‖ = 1000 := by norm_num
    have hsq : ‖asymBowtieRWG.freeMinus - r‖ ^ 2 ≤ (2 / 1000) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, asymBowtieRWG_freeMinus]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, h2', sub_zero]
      nlinarith [h0.1, h0.2, h1'.1, h1'.2]
    rw [hcoeff]
    linarith [le_of_sq_le_sq hsq (by norm_num : (0 : ℝ) ≤ 2 / 1000)]
  · simp

/-- Pointwise Euclidean norm bound `‖(translateRWG d asymBowtieRWG).eval r‖ ≤ 2`. -/
theorem translate_asymBowtie_eval_le (d r : Point3) :
    ‖(translateRWG d asymBowtieRWG).eval r‖ ≤ 2 := by
  rw [show r = d + (r - d) from (add_sub_cancel d r).symm, translateRWG_eval]
  exact asymBowtie_norm_eval_le (r - d)

/-- Surface divergence `1 / 500` on the positive triangle of `translateRWG d asymBowtieRWG`. -/
theorem translate_asymBowtie_div_plus {d r : Point3}
    (hr : r ∈ (translateRWG d asymBowtieRWG).triPlus.closedInterior) :
    (translateRWG d asymBowtieRWG).div r = 1 / 500 := by
  rw [translateRWG_triPlus, translateTri_closedInterior] at hr
  rcases hr with ⟨x, hx, rfl⟩
  rw [translateRWG_div, asymBowtieRWG.div_of_mem_triPlus hx, asymBowtieRWG_edgeLength,
    asymBowtieRWG_areaPlus]
  norm_num

/-- Surface divergence value `-2000` on `triMinus \ triPlus` of `translateRWG d asymBowtieRWG`. -/
theorem translate_asymBowtie_div_minus {d r : Point3}
    (hr : r ∈ (translateRWG d asymBowtieRWG).triMinus.closedInterior \
      (translateRWG d asymBowtieRWG).triPlus.closedInterior) :
    (translateRWG d asymBowtieRWG).div r = -2000 := by
  rw [show r = d + (r - d) from (add_sub_cancel d r).symm, translateRWG_div]
  rw [translateRWG_triMinus, translateTri_closedInterior,
    translateRWG_triPlus, translateTri_closedInterior] at hr
  have hmem : r - d ∈ asymBowtieRWG.triMinus.closedInterior \
      asymBowtieRWG.triPlus.closedInterior := by
    refine ⟨?_, fun h ↦ hr.2 ⟨r - d, h, add_sub_cancel d r⟩⟩
    rcases hr.1 with ⟨x, hx, h⟩
    rwa [show r - d = x by rw [← h, add_sub_cancel_left]]
  rw [asymBowtieRWG.div_of_mem_triMinus_diff hmem, asymBowtieRWG_edgeLength,
    asymBowtieRWG_areaMinus]
  norm_num

/-- Pointwise surface divergence magnitude bound `|asymBowtieRWG.div r| ≤ 2000`. -/
theorem asymBowtie_abs_div_le (r : Point3) : |asymBowtieRWG.div r| ≤ 2000 := by
  classical
  rw [asymBowtieRWG.div_def]
  split_ifs
  · rw [asymBowtieRWG_edgeLength, asymBowtieRWG_areaPlus]; norm_num
  · rw [asymBowtieRWG_edgeLength, asymBowtieRWG_areaMinus]; norm_num
  · norm_num

/-- Nine-component array mesh built from `asymBowtieRWG` with `dx = 10000` and `dy = 1 / 2`. -/
@[expose] noncomputable def asymArrayMesh : NineComponentArrayMesh where
  dx := 10000
  dy := 1 / 2
  dx_pos := by norm_num
  dy_pos := by norm_num
  numEdges := fun _ ↦ 1
  compEdges := fun _ _ ↦ asymBowtieRWG

/-- Unfolding lemma for `asymArrayMesh`. -/
theorem asymArrayMesh_def :
    asymArrayMesh =
      { dx := 10000, dy := 1 / 2, dx_pos := by norm_num, dy_pos := by norm_num,
        numEdges := fun _ ↦ 1, compEdges := fun _ _ ↦ asymBowtieRWG } := by
  unfold asymArrayMesh
  rfl

/-- Horizontal lattice spacing `10000` of `asymArrayMesh`. -/
theorem asymArrayMesh_dx : asymArrayMesh.dx = 10000 := by
  unfold asymArrayMesh
  rfl

/-- Vertical lattice spacing `1 / 2` of `asymArrayMesh`. -/
theorem asymArrayMesh_dy : asymArrayMesh.dy = 1 / 2 := by
  unfold asymArrayMesh
  rfl

/-- Component edge count `1` of `asymArrayMesh`. -/
theorem asymArrayMesh_numEdges_eq (c : Fin 9) : asymArrayMesh.numEdges c = 1 := by
  unfold asymArrayMesh
  rfl

/-- Explicit translated RWG basis function of `asymArrayMesh` on any part `b`. -/
theorem asymArrayMesh_partRWG_eq {Nx Ny : ℕ} (b : ArrayPartBlock Nx Ny)
    (a : Fin (asymArrayMesh.numEdges (partComp b))) :
    asymArrayMesh.partRWG b a =
      translateRWG (partOffset asymArrayMesh.dx asymArrayMesh.dy b) asymBowtieRWG := by
  rw [NineComponentArrayMesh.partRWG_def]
  unfold asymArrayMesh
  rfl

/-- Distinct parts of `asymArrayMesh` have pairwise disjoint RWG supports. -/
theorem asymArrayMesh_disjoint {Nx Ny : ℕ} {p q : ArrayPartBlock Nx Ny} (hpq : p ≠ q)
    (a : Fin (asymArrayMesh.numEdges (partComp p)))
    (b : Fin (asymArrayMesh.numEdges (partComp q))) :
    Disjoint (asymArrayMesh.partRWG p a).support (asymArrayMesh.partRWG q b).support := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rw [asymArrayMesh_partRWG_eq, translateRWG_support] at hy₁
  rw [asymArrayMesh_partRWG_eq, translateRWG_support] at hy₂
  rcases hy₁ with ⟨x₁, hx₁, rfl⟩
  rcases hy₂ with ⟨x₂, hx₂, heq⟩
  obtain ⟨hx₁0, hx₁1, _⟩ := asymBowtie_mem_support hx₁
  obtain ⟨hx₂0, hx₂1, _⟩ := asymBowtie_mem_support hx₂
  have hc0 : (partOffset asymArrayMesh.dx asymArrayMesh.dy p + x₁) 0 =
      (partOffset asymArrayMesh.dx asymArrayMesh.dy q + x₂) 0 := (congrArg (· 0) heq).symm
  have hc1 : (partOffset asymArrayMesh.dx asymArrayMesh.dy p + x₁) 1 =
      (partOffset asymArrayMesh.dx asymArrayMesh.dy q + x₂) 1 := (congrArg (· 1) heq).symm
  simp only [PiLp.add_apply, partOffset_zero, partOffset_one, asymArrayMesh_dx,
    asymArrayMesh_dy] at hc0 hc1
  have hgrid : partGridEquiv Nx Ny p ≠ partGridEquiv Nx Ny q :=
    (partGridEquiv Nx Ny).injective.ne hpq
  simp only [partGridEquiv_apply, ne_eq, Prod.mk.injEq, Fin.ext_iff, not_and] at hgrid
  by_cases hcol : (partCol p : ℕ) = partCol q
  · have hrow : (partRow p : ℕ) ≠ partRow q := hgrid hcol
    rcases lt_or_gt_of_ne hrow with h | h
    · have : ((partRow p : ℕ) : ℝ) + 1 ≤ (partRow q : ℕ) := by exact_mod_cast h
      linarith [hx₁1.2, hx₂1.1]
    · have : ((partRow q : ℕ) : ℝ) + 1 ≤ (partRow p : ℕ) := by exact_mod_cast h
      linarith [hx₁1.1, hx₂1.2]
  · rcases lt_or_gt_of_ne hcol with h | h
    · have : ((partCol p : ℕ) : ℝ) + 1 ≤ (partCol q : ℕ) := by exact_mod_cast h
      linarith [hx₁0.2, hx₂0.1]
    · have : ((partCol q : ℕ) : ℝ) + 1 ≤ (partCol p : ℕ) := by exact_mod_cast h
      linarith [hx₁0.1, hx₂0.2]

/-- Unconditional lossless reconstruction and exact `memTotal` entry count on `asymArrayMesh`
for any `1 ≤ Nx, 1 ≤ Ny`. -/
theorem asymArrayMesh_reconstructZPart_eq (k η : ℝ) (Nx Ny : ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    (SparseADMStorage.ofMesh asymArrayMesh k η Nx Ny).reconstructZPart =
        asymArrayMesh.ZPart k η Nx Ny ∧
      (SparseADMStorage.ofMesh asymArrayMesh k η Nx Ny).entryCount =
        memTotal Nx Ny asymArrayMesh.numEdges :=
  ⟨reconstructZPart_eq asymArrayMesh k η Nx Ny,
    sparseADMStorage_entryCount_eq_memTotal asymArrayMesh Nx Ny hNx hNy _⟩

end Papers.arxiv_2506_04710

end
