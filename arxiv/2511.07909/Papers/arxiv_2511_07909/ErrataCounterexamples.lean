module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengjun Xu, Takashi Goda, "Constructive
   quasi-uniform sequences over triangles", arXiv:2511.07909 (v2),
   https://arxiv.org/abs/2511.07909v2, DOI: https://doi.org/10.1090/mcom/4259.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Papers.arxiv_2511_07909.Defs
public import Papers.arxiv_2511_07909.PreliminaryVoronoi
public import Papers.arxiv_2511_07909.TriangularVanDerCorput

/-!
# Case-1 Errata Counterexamples and Sharp Repairs for `arXiv:2511.07909v2`

This module formalizes standard-Lean-axiom (`propext`, `Classical.choice`, `Quot.sound`)
counterexamples and sharp repairs for the three repairable source discrepancies in Hengjun Xu and
Takashi Goda, *"Constructive quasi-uniform sequences over triangles"* (`arXiv:2511.07909v2`,
`mcom-l-template_for_arxiv_v2.tex`), documented in `README.md#formalization-notes`:

1. **Heron threshold display (`mcom-l-template_for_arxiv_v2.tex:499-509`)**:
   - `vg_threshold_heron_printed_disproof`: the printed Heron threshold formula drops `1 / π` in
     front of the square root, giving `4` instead of the true `3` on the unit equilateral triangle.
   - `vg_threshold_heron_eq_repaired`: exact repaired identity for arbitrary side lengths
     `a ≥ b ≥ c`.
2. **Literal Theorem 3.9 (`\label{thm:vdC}`, `mcom-l-template_for_arxiv_v2.tex:718-763`)**:
   - `vdC_printed_meshRatio_disproof_equilateral_five`: disproof at `n = 5` on the unit
     equilateral triangle (`ρ(P_5; T) ≥ 4 > 4 / √3`).
   - `vdC_printed_meshRatio_disproof_pow_four_sixteen`: disproof at `n = 16 = 4^2` on the
     nondegenerate triangle `skewTriangle` (`(12, 0), (-6, 1), (0, 0)`), giving
     `ρ(P_{16}; T) ≥ 8 > 4 √901 / (3 √37)`.
   - `vdC_printed_separation_disproof`: disproof of the intermediate proof identity
     `q(P_{4^k}; T) = q(P_4; T) / 2^{k-1}` (`lines 750-755`) at `k = 2` on `skewTriangle`.
3. **Remark 3.10 after Theorem 3.9 (`mcom-l-template_for_arxiv_v2.tex:765-771`)**:
   - `vdC_printed_eq_equilateral_disproof`: for every equilateral planar triangle and every
     `k ≥ 1`, `ρ(P_{4^k}; T) ≠ 2 / √3` (actual value is `2`).
   - `vdC_printed_eq_general_disproof`: disproof of the general equality
     `ρ(P_{4^k}; T) = 2 m_max min{1/m_min, 2/(3 c_min)}` at `k = 1` on the unit equilateral
     triangle.
   - `vdC_printed_eq_general_disproof_skew`: disproof of the same general equality at `k = 2` on
     `skewTriangle`.
-/

public section

open EuclideanGeometry Metric Set Topology
open scoped EuclideanGeometry InnerProductSpace

namespace Papers.arxiv_2511_07909

section Helpers

private lemma isBounded_closedInterior_tri
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Bornology.IsBounded t.closedInterior := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  exact (Set.finite_range t.points).isCompact_convexHull ℝ |>.isBounded

private lemma tri_centroid_eq (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    t.centroid = (1 / 3 : ℝ) • (t.points 0 + t.points 1 + t.points 2) := by
  rw [← baryPoint_triangle_one_one_one, baryPoint_one_one_one, centroid_three_eq_smul_add]

private lemma vdCSeq_eq_of_lt4 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i : ℕ} (hi : i < 4) :
    vdCSeq T i = if i = 0 then T.centroid else (vdCSubtriangle T ⟨i, hi⟩).centroid := by
  split_ifs with h0
  · subst h0; exact vdCSeq_zero T
  · have hm : i = 4 * 0 + (⟨i, hi⟩ : Fin 4).1 := by simp
    conv_lhs => rw [hm]
    rw [vdCSeq_four_mul_add, vdCSeq_zero]

private lemma vdCSeq_eq_of_ge4_lt16 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i : ℕ} (hi4 : 4 ≤ i) (hi16 : i < 16) :
    vdCSeq T i =
      (vdCSubtriangle (vdCSubtriangle T ⟨i % 4, Nat.mod_lt i (by decide)⟩)
        ⟨i / 4, by omega⟩).centroid := by
  have hm : i = 4 * (i / 4) + (⟨i % 4, Nat.mod_lt i (by decide)⟩ : Fin 4).1 := by
    change i = 4 * (i / 4) + i % 4; omega
  have hdiv : i / 4 ≠ 0 := by omega
  conv_lhs => rw [hm]
  rw [vdCSeq_four_mul_add, vdCSeq_eq_of_lt4 _ (by omega : i / 4 < 4)]
  simp [hdiv]

private lemma separationRadius_le_half_dist {E : Type*} [PseudoMetricSpace E]
    {P : Set E} {a b : E} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) :
    Metric.separationRadius P ≤ dist a b / 2 := by
  rw [Metric.separationRadius_def]
  have hbdd : BddBelow ((fun p : P × P ↦ dist p.1.1 p.2.1) '' {p : P × P | p.1 ≠ p.2}) :=
    ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩
  have hmem : dist a b ∈ (fun p : P × P ↦ dist p.1.1 p.2.1) '' {p : P × P | p.1 ≠ p.2} :=
    ⟨(⟨a, ha⟩, ⟨b, hb⟩), fun h ↦ hab (congrArg Subtype.val h), rfl⟩
  linarith [csInf_le hbdd hmem]

private lemma vdCSeq_eq_of_lt4_sum (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i : ℕ} (hi : i < 4) :
    vdCSeq T i =
      if i = 0 then (1 / 3 : ℝ) • (T.points 0 + T.points 1 + T.points 2)
      else
        let P := vdCStepPts ⟨i, hi⟩ T.points
        (1 / 3 : ℝ) • (P 0 + P 1 + P 2) := by
  rw [vdCSeq_eq_of_lt4 T hi]
  split_ifs <;> rw [tri_centroid_eq]
  simp only [vdCSubtriangle_points]

@[simp] private lemma fin4_mk0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
@[simp] private lemma fin4_mk1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
@[simp] private lemma fin4_mk2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
@[simp] private lemma fin4_mk3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl

private lemma vdCSeq_eq_of_ge4_lt16_sum (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i : ℕ} (hi4 : 4 ≤ i) (hi16 : i < 16) :
    vdCSeq T i =
      let P :=
        vdCStepPts ⟨i / 4, by omega⟩
          (vdCStepPts ⟨i % 4, Nat.mod_lt i (by decide)⟩ T.points)
      (1 / 3 : ℝ) • (P 0 + P 1 + P 2) := by
  rw [vdCSeq_eq_of_ge4_lt16 T hi4 hi16, tri_centroid_eq]
  simp only [vdCSubtriangle_points]

private lemma abs_coord_le_norm (v : EuclideanSpace ℝ (Fin 2)) (c : Fin 2) :
    |v c| ≤ ‖v‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  fin_cases c <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma sqrt_three_bounds : (1.73 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.74 := by
  have hlo : (1.73 : ℝ) < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 3 < 1.74 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨hlo, hhi⟩

end Helpers

/-! ### Erratum 1: Heron threshold formula (Section 3.1, lines 499-509) -/

section HeronThresholdErratum

/-- **Sharp repair of the Heron threshold formula (`mcom-l-template_for_arxiv_v2.tex:499-509`)**:
for any triangle `t` with side lengths `a ≥ b ≥ c`, the Theorem 3.3 threshold equals
`⌊(1/π) * √(...) + (2/π)((a+b)/c + 1) + 1⌋`, restoring the missing `1 / π` factor before the
square root. -/
theorem vg_threshold_heron_eq_repaired
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {a b c : ℝ} (ha : a = dist (t.points 1) (t.points 2))
    (hb : b = dist (t.points 2) (t.points 0))
    (hc : c = dist (t.points 0) (t.points 1))
    (hbc : c ≤ b) (hab : b ≤ a) :
    let q₃ := Metric.separationRadius (triangleVertexSet t)
    Nat.floor ((t.area + t.perimeter * q₃ + Real.pi * q₃ ^ 2) / (Real.pi * q₃ ^ 2)) =
      Nat.floor
        ((1 / Real.pi) *
            Real.sqrt
              (((a + b) / c + 1) * ((a + b) / c - 1) *
                (1 + (a - b) / c) * (1 + (b - a) / c)) +
          (2 / Real.pi) * ((a + b) / c + 1) + 1) := by
  intro q₃
  have hq₃ : q₃ = c / 2 := by
    dsimp [q₃]; rw [initialVertices_separationRadius t (hb ▸ ha ▸ hab) (hc ▸ hb ▸ hbc), ← hc]
  have hc_pos : 0 < c := hc ▸ t.dist_points_pos (by decide)
  have hperim : t.perimeter = a + b + c := by
    rw [t.perimeter_eq_sum, ha, hb, hc]; ring
  have hsemi : t.toPolygon.semiperimeter = (a + b + c) / 2 := by
    rw [Polygon.semiperimeter_def, ← t.perimeter_def, hperim]; ring
  have he0 : t.toPolygon.edgeLength 0 = c := by rw [Polygon.edgeLength_def]; exact hc.symm
  have he1 : t.toPolygon.edgeLength 1 = a := by rw [Polygon.edgeLength_def]; exact ha.symm
  have he2 : t.toPolygon.edgeLength 2 = b := by rw [Polygon.edgeLength_def]; exact hb.symm
  have hheron := t.heron_sq_eq
  rw [Fin.prod_univ_three, hsemi, he0, he1, he2] at hheron
  set H : ℝ := ((a + b) / c + 1) * ((a + b) / c - 1) * (1 + (a - b) / c) * (1 + (b - a) / c)
  have hH_sq : (t.area * 4 / c ^ 2) ^ 2 = H := by
    have h4 : (c ^ 2 / 4) ^ 2 * H = t.area ^ 2 := by
      rw [hheron]; dsimp [H]; field_simp [hc_pos.ne']; ring
    have h16 : (t.area * 4 / c ^ 2) ^ 2 * (c ^ 2 / 4) ^ 2 = t.area ^ 2 := by
      field_simp [hc_pos.ne']
    have hpos_c : (c ^ 2 / 4) ^ 2 ≠ 0 := by positivity
    apply mul_right_cancel₀ hpos_c
    nlinarith
  have hsqrt : Real.sqrt H = t.area * 4 / c ^ 2 := by
    rw [← hH_sq, Real.sqrt_sq (by have := t.area_pos; positivity)]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  congr 1
  rw [hq₃, hperim, hsqrt]
  field_simp [hc_pos.ne', hpi_ne]
  ring

/-- **Case-1 disproof of the printed Heron threshold formula
(`mcom-l-template_for_arxiv_v2.tex:499-509`)**: on the unit equilateral triangle (`a = b = c = 1`),
the actual threshold `⌊(A_T + L_T q_3 + π q_3^2) / (π q_3^2)⌋` equals `3`, whereas the printed
formula (missing `1 / π` before `√(...)`) evaluates to `4`. -/
theorem vg_threshold_heron_printed_disproof :
    let t := modelEquilateralTriangle 1 zero_lt_one
    let a := dist (t.points 1) (t.points 2)
    let b := dist (t.points 2) (t.points 0)
    let c := dist (t.points 0) (t.points 1)
    let q₃ := Metric.separationRadius (triangleVertexSet t)
    Nat.floor ((t.area + t.perimeter * q₃ + Real.pi * q₃ ^ 2) / (Real.pi * q₃ ^ 2)) ≠
      Nat.floor
        (Real.sqrt
            (((a + b) / c + 1) * ((a + b) / c - 1) *
              (1 + (a - b) / c) * (1 + (b - a) / c)) +
          (2 / Real.pi) * ((a + b) / c + 1) + 1) := by
  intro t a b c q₃
  have ha1 : a = 1 := dist_modelEquilateralTriangle_points zero_lt_one (by decide)
  have hb1 : b = 1 := dist_modelEquilateralTriangle_points zero_lt_one (by decide)
  have hc1 : c = 1 := dist_modelEquilateralTriangle_points zero_lt_one (by decide)
  have hq₃ : q₃ = 1 / 2 := by
    dsimp [q₃]
    have hba : dist (t.points 2) (t.points 0) ≤ dist (t.points 1) (t.points 2) := by
      change b ≤ a; rw [hb1, ha1]
    have hcb : dist (t.points 0) (t.points 1) ≤ dist (t.points 2) (t.points 0) := by
      change c ≤ b; rw [hc1, hb1]
    rw [initialVertices_separationRadius t hba hcb]
    exact show c / 2 = 1 / 2 from by rw [hc1]
  have hperim : t.perimeter = 3 := by
    rw [t.perimeter_eq_sum]; change c + a + b = 3; rw [ha1, hb1, hc1]; norm_num
  have harea_sq : t.area ^ 2 = (Real.sqrt 3 / 4) ^ 2 := by
    have h := t.heron_sq_eq
    have hsemi : t.toPolygon.semiperimeter = 3 / 2 := by
      rw [Polygon.semiperimeter_def, ← t.perimeter_def, hperim]; norm_num
    have he0 : t.toPolygon.edgeLength 0 = 1 := by rw [Polygon.edgeLength_def]; exact hc1
    have he1 : t.toPolygon.edgeLength 1 = 1 := by rw [Polygon.edgeLength_def]; exact ha1
    have he2 : t.toPolygon.edgeLength 2 = 1 := by rw [Polygon.edgeLength_def]; exact hb1
    rw [Fin.prod_univ_three, hsemi, he0, he1, he2] at h
    rw [h, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have harea : t.area = Real.sqrt 3 / 4 :=
    (sq_eq_sq₀ t.area_pos.le (by positivity)).mp harea_sq
  have hLHS_eq : (t.area + t.perimeter * q₃ + Real.pi * q₃ ^ 2) / (Real.pi * q₃ ^ 2) =
      (Real.sqrt 3 + 6) / Real.pi + 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [harea, hperim, hq₃]; field_simp [hpi]; ring
  have hRHS_eq :
      Real.sqrt (((a + b) / c + 1) * ((a + b) / c - 1) * (1 + (a - b) / c) * (1 + (b - a) / c)) +
          (2 / Real.pi) * ((a + b) / c + 1) + 1 =
        Real.sqrt 3 + 6 / Real.pi + 1 := by
    rw [ha1, hb1, hc1]; norm_num; ring
  have ⟨hs3_lo, hs3_hi⟩ := sqrt_three_bounds
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hLHS_floor :
      Nat.floor ((t.area + t.perimeter * q₃ + Real.pi * q₃ ^ 2) / (Real.pi * q₃ ^ 2)) = 3 := by
    rw [hLHS_eq, Nat.floor_eq_iff (by positivity)]
    have h3 : (3 : ℝ) ≤ (Real.sqrt 3 + 6) / Real.pi + 1 := by
      rw [← sub_le_iff_le_add, show (3 : ℝ) - 1 = 2 by norm_num, le_div_iff₀ Real.pi_pos]
      linarith
    have h4 : (Real.sqrt 3 + 6) / Real.pi + 1 < 4 := by
      rw [← lt_sub_iff_add_lt, show (4 : ℝ) - 1 = 3 by norm_num, div_lt_iff₀ Real.pi_pos]
      linarith
    push_cast
    exact ⟨h3, by linarith⟩
  have hRHS_floor :
      Nat.floor
        (Real.sqrt
            (((a + b) / c + 1) * ((a + b) / c - 1) *
              (1 + (a - b) / c) * (1 + (b - a) / c)) +
          (2 / Real.pi) * ((a + b) / c + 1) + 1) = 4 := by
    rw [hRHS_eq, Nat.floor_eq_iff (by positivity)]
    have h6lo : (6 : ℝ) / 3.15 < 6 / Real.pi :=
      div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi_hi
    have h6hi : 6 / Real.pi < 6 / 3.14 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo
    push_cast
    exact ⟨by linarith, by linarith⟩
  rw [hLHS_floor, hRHS_floor]
  decide

end HeronThresholdErratum

/-! ### Errata 2 & 3: Literal Theorem 3.9 and Remark 3.10 -/

section VanDerCorputErrata

/-- Vertices `(12, 0), (-6, 1), (0, 0)` of the nondegenerate skew counterexample triangle. -/
noncomputable def skewVertices : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[12, 0], !₂[-6, 1], !₂[0, 0]]

/-- Affine independence of `skewVertices`. -/
theorem affineIndependent_skewVertices : AffineIndependent ℝ skewVertices := by
  have h0 : stdPlaneOrientation.areaForm
      (skewVertices 1 -ᵥ skewVertices 0) (skewVertices 2 -ᵥ skewVertices 0) ≠ 0 := by
    simp [skewVertices, vsub_eq_sub, stdPlaneOrientation_areaForm_apply]
  have hpts : ![skewVertices 0, skewVertices 1, skewVertices 2] = skewVertices := by
    ext i; fin_cases i <;> rfl
  exact hpts ▸
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent
      (skewVertices 0) (skewVertices 1) (skewVertices 2)).mp h0

/-- Nondegenerate planar triangle `△((12, 0), (-6, 1), (0, 0))` witnessing the counterexample at
`n = 16 = 4^2` to literal Theorem 3.9, its intermediate `q(P_{4^k})` claim, and Remark 3.10. -/
noncomputable def skewTriangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨skewVertices, affineIndependent_skewVertices⟩

@[simp] private lemma skewTriangle_points : skewTriangle.points = skewVertices := rfl

private lemma skewTriangle_dist_12 :
    dist (skewTriangle.points 1) (skewTriangle.points 2) = Real.sqrt 37 := by
  have hsq : dist (skewTriangle.points 1) (skewTriangle.points 2) ^ 2 = Real.sqrt 37 ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
    simp [skewTriangle_points, skewVertices]; norm_num
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp hsq

private lemma skewTriangle_dist_20 :
    dist (skewTriangle.points 2) (skewTriangle.points 0) = 12 := by
  have hsq : dist (skewTriangle.points 2) (skewTriangle.points 0) ^ 2 = 12 ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [skewTriangle_points, skewVertices]
  exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq

private lemma skewTriangle_dist_01 :
    dist (skewTriangle.points 0) (skewTriangle.points 1) = Real.sqrt 325 := by
  have hsq : dist (skewTriangle.points 0) (skewTriangle.points 1) ^ 2 = Real.sqrt 325 ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
    simp [skewTriangle_points, skewVertices]; norm_num
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp hsq

private lemma skewTriangle_shortestSide : skewTriangle.shortestSide = Real.sqrt 37 := by
  rw [skewTriangle.shortestSide_def, skewTriangle_dist_01, skewTriangle_dist_12,
    skewTriangle_dist_20]
  have h1 : Real.sqrt 37 ≤ 12 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have h2 : Real.sqrt 37 ≤ Real.sqrt 325 := Real.sqrt_le_sqrt (by norm_num)
  rw [min_eq_left h1, min_eq_right h2]

private lemma skewTriangle_med0 : skewTriangle.medLength 0 = Real.sqrt 901 / 2 := by
  have h := skewTriangle.apollonius_medLength (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  rw [skewTriangle_dist_01, dist_comm (skewTriangle.points 0) (skewTriangle.points 2),
    skewTriangle_dist_20, skewTriangle_dist_12, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num)] at h
  have hsq : skewTriangle.medLength 0 ^ 2 = (Real.sqrt 901 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
  exact (sq_eq_sq₀ (skewTriangle.medLength_pos 0).le (by positivity)).mp hsq

private lemma skewTriangle_med1 : skewTriangle.medLength 1 = Real.sqrt 580 / 2 := by
  have h := skewTriangle.apollonius_medLength (i := 1) (j := 2) (k := 0)
    (by decide) (by decide) (by decide)
  rw [skewTriangle_dist_12, dist_comm (skewTriangle.points 1) (skewTriangle.points 0),
    skewTriangle_dist_01, skewTriangle_dist_20, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num)] at h
  have hsq : skewTriangle.medLength 1 ^ 2 = (Real.sqrt 580 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
  exact (sq_eq_sq₀ (skewTriangle.medLength_pos 1).le (by positivity)).mp hsq

private lemma skewTriangle_med2 : skewTriangle.medLength 2 = Real.sqrt 37 / 2 := by
  have h := skewTriangle.apollonius_medLength (i := 2) (j := 0) (k := 1)
    (by decide) (by decide) (by decide)
  rw [skewTriangle_dist_20, dist_comm (skewTriangle.points 2) (skewTriangle.points 1),
    skewTriangle_dist_12, skewTriangle_dist_01, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num)] at h
  have hsq : skewTriangle.medLength 2 ^ 2 = (Real.sqrt 37 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
  exact (sq_eq_sq₀ (skewTriangle.medLength_pos 2).le (by positivity)).mp hsq

private lemma skewTriangle_maxMedLength : maxMedLength skewTriangle = Real.sqrt 901 / 2 := by
  rw [maxMedLength_def, skewTriangle_med0, skewTriangle_med1, skewTriangle_med2]
  have h21 : Real.sqrt 37 / 2 ≤ Real.sqrt 580 / 2 :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) (by norm_num)
  have h10 : Real.sqrt 580 / 2 ≤ Real.sqrt 901 / 2 :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) (by norm_num)
  rw [max_eq_left h21, max_eq_left h10]

private lemma skewTriangle_minMedLength : minMedLength skewTriangle = Real.sqrt 37 / 2 := by
  rw [minMedLength_def, skewTriangle_med0, skewTriangle_med1, skewTriangle_med2]
  have h21 : Real.sqrt 37 / 2 ≤ Real.sqrt 580 / 2 :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) (by norm_num)
  have h20 : Real.sqrt 37 / 2 ≤ Real.sqrt 901 / 2 :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) (by norm_num)
  rw [min_eq_right h21, min_eq_right h20]

/-- **Case-1 disproof of literal Theorem 3.9 at `n = 5` on an equilateral triangle
(`mcom-l-template_for_arxiv_v2.tex:718-763`)**: on the unit equilateral triangle `t` (`n = 5 ≥ 4`),
`ρ(P_5; t) ≥ 4`, violating the literal bound `4 m_max min{1/m_min, 2/(3 c_min)} = 4 / √3`. -/
theorem vdC_printed_meshRatio_disproof_equilateral_five :
    let t := modelEquilateralTriangle 1 zero_lt_one
    ¬ (Metric.meshRatio (seqPrefixSet (vdCSeq t) 5) t.closedInterior ≤
      4 * maxMedLength t * min (1 / minMedLength t) (2 / (3 * t.shortestSide))) := by
  intro t hle
  have hmed_eq : ∀ i : Fin 3, t.medLength i = Real.sqrt 3 / 2 := fun i ↦ by
    have hd : ∀ p q : Fin 3, p ≠ q → dist (t.points p) (t.points q) = 1 :=
      fun _ _ hpq ↦ dist_modelEquilateralTriangle_points zero_lt_one hpq
    have hap : 4 * t.medLength i ^ 2 = 3 := by
      fin_cases i <;> dsimp
      · have h := t.apollonius_medLength (i := 0) (j := 1) (k := 2)
          (by decide) (by decide) (by decide)
        rw [hd 0 1 (by decide), hd 0 2 (by decide), hd 1 2 (by decide)] at h; linarith
      · have h := t.apollonius_medLength (i := 1) (j := 2) (k := 0)
          (by decide) (by decide) (by decide)
        rw [hd 1 2 (by decide), hd 1 0 (by decide), hd 2 0 (by decide)] at h; linarith
      · have h := t.apollonius_medLength (i := 2) (j := 0) (k := 1)
          (by decide) (by decide) (by decide)
        rw [hd 2 0 (by decide), hd 2 1 (by decide), hd 0 1 (by decide)] at h; linarith
    have hsq : t.medLength i ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    exact (sq_eq_sq₀ (t.medLength_pos i).le (by positivity)).mp hsq
  have hmax : maxMedLength t = Real.sqrt 3 / 2 := by
    rw [maxMedLength_def, hmed_eq 0, hmed_eq 1, hmed_eq 2, max_self, max_self]
  have hmin : minMedLength t = Real.sqrt 3 / 2 := by
    rw [minMedLength_def, hmed_eq 0, hmed_eq 1, hmed_eq 2, min_self, min_self]
  have hshort : t.shortestSide = 1 := by
    rw [t.shortestSide_def, dist_modelEquilateralTriangle_points zero_lt_one (by decide),
      dist_modelEquilateralTriangle_points zero_lt_one (by decide),
      dist_modelEquilateralTriangle_points zero_lt_one (by decide), min_self, min_self]
  have hRHS : 4 * maxMedLength t * min (1 / minMedLength t) (2 / (3 * t.shortestSide)) =
      4 / Real.sqrt 3 := by
    rw [hmax, hmin, hshort]
    have h2 : (2 : ℝ) / (3 * 1) ≤ 1 / (Real.sqrt 3 / 2) := by
      rw [one_div_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by nlinarith [sqrt_three_bounds])
    rw [min_eq_right h2]
    have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h3_ne]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hx0 : vdCSeq t 0 = !₂[1 / 2, Real.sqrt 3 / 6] := by
    rw [vdCSeq_zero, tri_centroid_eq]
    ext c; fin_cases c <;> simp [t] <;> ring
  have hx4 : vdCSeq t 4 = !₂[1 / 2, Real.sqrt 3 / 12] := by
    rw [vdCSeq_eq_of_ge4_lt16_sum t (by decide) (by decide)]
    simp only [Nat.reduceMod, Nat.reduceDiv]
    ext c; fin_cases c <;> simp [t] <;> ring
  have hdist_04 : dist (vdCSeq t 0) (vdCSeq t 4) = Real.sqrt 3 / 12 := by
    rw [hx0, hx4, dist_eq_norm]
    have hsub : (!₂[1 / 2, Real.sqrt 3 / 6] : EuclideanSpace ℝ (Fin 2)) -
        !₂[1 / 2, Real.sqrt 3 / 12] = !₂[0, Real.sqrt 3 / 12] := by
      ext c; fin_cases c <;> simp; ring
    rw [hsub]
    have hsq : ‖(!₂[0, Real.sqrt 3 / 12] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (Real.sqrt 3 / 12) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hq_le : Metric.separationRadius (seqPrefixSet (vdCSeq t) 5) ≤ Real.sqrt 3 / 24 := by
    have h1 := separationRadius_le_half_dist (P := seqPrefixSet (vdCSeq t) 5)
      (mem_seqPrefixSet_iff.mpr ⟨0, by decide, rfl⟩)
      (mem_seqPrefixSet_iff.mpr ⟨4, by decide, rfl⟩)
      ((vdCSeq_injective t).ne (by decide))
    rw [hdist_04] at h1; linarith
  have hq_pos : 0 < Metric.separationRadius (seqPrefixSet (vdCSeq t) 5) :=
    Metric.separationRadius_pos (finite_seqPrefixSet _ 5)
      (seqPrefixSet_nontrivial (by decide) (vdCSeq_injective t).injOn)
  have hall_5 : ∀ i < 5, Real.sqrt 3 / 6 ≤ dist (t.points 0) (vdCSeq t i) := by
    intro i hi
    have hcoord_le : Real.sqrt 3 / 6 ≤ |(t.points 0 - vdCSeq t i) 1| := by
      have hi_le : (vdCSeq t i) 1 ≤ Real.sqrt 3 / 3 := by
        interval_cases i
        · rw [vdCSeq_zero, tri_centroid_eq]; simp [t]; linarith [Real.sqrt_nonneg 3]
        · rw [vdCSeq_eq_of_lt4_sum t (by decide)]
          simp [t]; ring_nf; linarith [Real.sqrt_nonneg 3]
        · rw [vdCSeq_eq_of_lt4_sum t (by decide)]
          simp [t]; ring_nf; linarith [Real.sqrt_nonneg 3]
        · rw [vdCSeq_eq_of_lt4_sum t (by decide)]
          simp [t]; ring_nf; linarith [Real.sqrt_nonneg 3]
        · rw [hx4]; simp; linarith [Real.sqrt_nonneg 3]
      have hp0 : (t.points 0) 1 = Real.sqrt 3 / 2 := by simp [t]
      have hdiff : Real.sqrt 3 / 6 ≤ (t.points 0 - vdCSeq t i) 1 := by
        change Real.sqrt 3 / 6 ≤ (t.points 0) 1 - (vdCSeq t i) 1; linarith
      exact hdiff.trans (le_abs_self _)
    have hle_norm : |(t.points 0 - vdCSeq t i) 1| ≤ ‖t.points 0 - vdCSeq t i‖ :=
      abs_coord_le_norm _ 1
    exact hcoord_le.trans (hle_norm.trans_eq (dist_eq_norm _ _).symm)
  have hh_ge : Real.sqrt 3 / 6 ≤
      Metric.fillDistance (seqPrefixSet (vdCSeq t) 5) t.closedInterior := by
    refine ((Metric.le_infDist (seqPrefixSet_nonempty _ (by decide))).mpr ?_).trans
      (Metric.le_fillDistance_of_mem (isBounded_closedInterior_tri t)
        (triangleVertexSet_subset_closedInterior t (mem_triangleVertexSet_iff.mpr ⟨0, rfl⟩)))
    intro y hy; rw [mem_seqPrefixSet_iff] at hy; obtain ⟨i, hi, rfl⟩ := hy
    exact hall_5 i hi
  have hρ_ge : 4 ≤ Metric.meshRatio (seqPrefixSet (vdCSeq t) 5) t.closedInterior := by
    rw [Metric.meshRatio_def, le_div_iff₀ hq_pos]
    nlinarith
  rw [hRHS] at hle
  have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hlt4 : 4 / Real.sqrt 3 < 4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

/-- **Case-1 disproof of literal Theorem 3.9 at `n = 16 = 4^2` on `skewTriangle`
(`mcom-l-template_for_arxiv_v2.tex:718-763`)**: on the nondegenerate triangle `skewTriangle`,
`ρ(P_{16}; skewTriangle) ≥ 8`, refuting the literal Theorem 3.9 upper bound
`4 m_max min{1/m_min, 2/(3 c_min)} = 4 √901 / (3 √37)` even along the filled-level subsequence
`n = 4^k`. -/
theorem vdC_printed_meshRatio_disproof_pow_four_sixteen :
    ¬ (Metric.meshRatio (seqPrefixSet (vdCSeq skewTriangle) 16) skewTriangle.closedInterior ≤
      4 * maxMedLength skewTriangle *
        min (1 / minMedLength skewTriangle) (2 / (3 * skewTriangle.shortestSide))) := by
  intro hle
  have hx7 : vdCSeq skewTriangle 7 = !₂[1 / 2, 1 / 12] := by
    rw [vdCSeq_eq_of_ge4_lt16_sum skewTriangle (by decide) (by decide)]
    simp only [Nat.reduceMod, Nat.reduceDiv]
    ext c; fin_cases c <;> simp [skewTriangle_points, skewVertices] <;> norm_num
  have hx14 : vdCSeq skewTriangle 14 = !₂[1 / 2, 7 / 12] := by
    rw [vdCSeq_eq_of_ge4_lt16_sum skewTriangle (by decide) (by decide)]
    simp only [Nat.reduceMod, Nat.reduceDiv]
    ext c; fin_cases c <;> simp [skewTriangle_points, skewVertices] <;> norm_num
  have hdist_7_14 : dist (vdCSeq skewTriangle 7) (vdCSeq skewTriangle 14) = 1 / 2 := by
    rw [hx7, hx14, dist_eq_norm]
    have hsub : (!₂[1 / 2, 1 / 12] : EuclideanSpace ℝ (Fin 2)) - !₂[1 / 2, 7 / 12] =
        !₂[0, -(1 / 2)] := by
      ext c; fin_cases c <;> simp; norm_num
    rw [hsub]
    have hsq : ‖(!₂[0, -(1 / 2)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hq_le : Metric.separationRadius (seqPrefixSet (vdCSeq skewTriangle) 16) ≤ 1 / 4 := by
    have h1 := separationRadius_le_half_dist (P := seqPrefixSet (vdCSeq skewTriangle) 16)
      (mem_seqPrefixSet_iff.mpr ⟨7, by decide, rfl⟩)
      (mem_seqPrefixSet_iff.mpr ⟨14, by decide, rfl⟩)
      ((vdCSeq_injective skewTriangle).ne (by decide))
    rw [hdist_7_14] at h1; linarith
  have hq_pos : 0 < Metric.separationRadius (seqPrefixSet (vdCSeq skewTriangle) 16) :=
    Metric.separationRadius_pos (finite_seqPrefixSet _ 16)
      (seqPrefixSet_nontrivial (by decide) (vdCSeq_injective skewTriangle).injOn)
  have hall_16 : ∀ i < 16, 2 ≤ dist (skewTriangle.points 0) (vdCSeq skewTriangle i) := by
    intro i hi
    have hcoord0_le : (vdCSeq skewTriangle i) 0 ≤ 10 := by
      have hsv0 : (skewVertices 0).ofLp 0 = 12 := by simp [skewVertices]
      have hsv1 : (skewVertices 1).ofLp 0 = -6 := by simp [skewVertices]
      have hsv2 : (skewVertices 2).ofLp 0 = 0 := by simp [skewVertices]
      interval_cases i
      · rw [vdCSeq_zero, tri_centroid_eq]
        simp only [one_div, skewTriangle_points, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hsv0, hsv1, hsv2]; norm_num
      · rw [vdCSeq_eq_of_lt4_sum skewTriangle (by decide), ite_eq_right (by decide)]
        simp only [Fin.isValue, Fin.mk_one, one_div, skewTriangle_points, vdCStepPts_one,
          Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hsv0, hsv1, hsv2]; norm_num
      · rw [vdCSeq_eq_of_lt4_sum skewTriangle (by decide), ite_eq_right (by decide)]
        simp only [Fin.isValue, fin4_mk2, one_div, skewTriangle_points, vdCStepPts_two,
          Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hsv0, hsv1, hsv2]; norm_num
      · rw [vdCSeq_eq_of_lt4_sum skewTriangle (by decide), ite_eq_right (by decide)]
        simp only [Fin.isValue, fin4_mk3, one_div, skewTriangle_points, vdCStepPts_three,
          Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hsv0, hsv1, hsv2]; norm_num
      all_goals
        rw [vdCSeq_eq_of_ge4_lt16_sum skewTriangle (by decide) (by decide)]
        simp only [Nat.reduceMod, Nat.reduceDiv, one_div, Fin.zero_eta, Fin.mk_one, fin4_mk2,
          fin4_mk3, Fin.isValue, skewTriangle_points, vdCStepPts_zero, vdCStepPts_one,
          vdCStepPts_two, vdCStepPts_three, Nat.succ_eq_add_one, Nat.reduceAdd, smul_add,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        rw [hsv0, hsv1, hsv2]; norm_num
    have hp0 : (skewTriangle.points 0) 0 = 12 := by simp [skewTriangle_points, skewVertices]
    have hdiff : (2 : ℝ) ≤ |(skewTriangle.points 0 - vdCSeq skewTriangle i) 0| :=
      (show (2 : ℝ) ≤ (skewTriangle.points 0) 0 - (vdCSeq skewTriangle i) 0 by linarith).trans
        (le_abs_self _)
    have hle_norm : |(skewTriangle.points 0 - vdCSeq skewTriangle i) 0| ≤
        ‖skewTriangle.points 0 - vdCSeq skewTriangle i‖ :=
      abs_coord_le_norm _ 0
    exact hdiff.trans (hle_norm.trans_eq (dist_eq_norm _ _).symm)
  have hh_ge : 2 ≤
      Metric.fillDistance (seqPrefixSet (vdCSeq skewTriangle) 16) skewTriangle.closedInterior := by
    refine ((Metric.le_infDist (seqPrefixSet_nonempty _ (by decide))).mpr ?_).trans
      (Metric.le_fillDistance_of_mem (isBounded_closedInterior_tri skewTriangle)
        (triangleVertexSet_subset_closedInterior skewTriangle
          (mem_triangleVertexSet_iff.mpr ⟨0, rfl⟩)))
    intro y hy; rw [mem_seqPrefixSet_iff] at hy; obtain ⟨i, hi, rfl⟩ := hy
    exact hall_16 i hi
  have hρ_ge : 8 ≤
      Metric.meshRatio (seqPrefixSet (vdCSeq skewTriangle) 16) skewTriangle.closedInterior := by
    rw [Metric.meshRatio_def, le_div_iff₀ hq_pos]; linarith
  have hRHS_eq : 4 * maxMedLength skewTriangle *
      min (1 / minMedLength skewTriangle) (2 / (3 * skewTriangle.shortestSide)) =
      4 * Real.sqrt 901 / (3 * Real.sqrt 37) := by
    rw [skewTriangle_maxMedLength, skewTriangle_minMedLength, skewTriangle_shortestSide]
    have hmin_le : 2 / (3 * Real.sqrt 37) ≤ 1 / (Real.sqrt 37 / 2) := by
      rw [one_div_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by linarith [Real.sqrt_nonneg 37])
    rw [min_eq_right hmin_le]; ring
  rw [hRHS_eq] at hle
  have hlt8 : 4 * Real.sqrt 901 / (3 * Real.sqrt 37) < 8 := by
    rw [div_lt_iff₀ (by positivity)]
    refine (sq_lt_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

/-- **Case-1 disproof of the intermediate proof claim `q(P_{4^k}; T) = q(P_4; T) / 2^{k-1}`
(`mcom-l-template_for_arxiv_v2.tex:750-755`)**: at `k = 2` on `skewTriangle`,
`q(P_{16}; skewTriangle) ≤ 1/4 < √37 / 24 = q(P_4; skewTriangle) / 2`. -/
theorem vdC_printed_separation_disproof :
    Metric.separationRadius (seqPrefixSet (vdCSeq skewTriangle) (4 ^ 2)) ≠
      Metric.separationRadius (vdCFourSet skewTriangle) / 2 ^ (2 - 1) := by
  have hq4 : Metric.separationRadius (vdCFourSet skewTriangle) = Real.sqrt 37 / 12 := by
    rw [vdC_four_separationRadius, skewTriangle_minMedLength, skewTriangle_shortestSide]
    have hle : Real.sqrt 37 / 2 / 6 ≤ Real.sqrt 37 / 4 := by linarith [Real.sqrt_nonneg 37]
    rw [min_eq_left hle]; ring
  have h16 : (4 ^ 2 : ℕ) = 16 := by norm_num
  have hx7 : vdCSeq skewTriangle 7 = !₂[1 / 2, 1 / 12] := by
    rw [vdCSeq_eq_of_ge4_lt16_sum skewTriangle (by decide) (by decide)]
    simp only [Nat.reduceMod, Nat.reduceDiv]
    ext c; fin_cases c <;> simp [skewTriangle_points, skewVertices] <;> norm_num
  have hx14 : vdCSeq skewTriangle 14 = !₂[1 / 2, 7 / 12] := by
    rw [vdCSeq_eq_of_ge4_lt16_sum skewTriangle (by decide) (by decide)]
    simp only [Nat.reduceMod, Nat.reduceDiv]
    ext c; fin_cases c <;> simp [skewTriangle_points, skewVertices] <;> norm_num
  have hdist : dist (vdCSeq skewTriangle 7) (vdCSeq skewTriangle 14) = 1 / 2 := by
    rw [hx7, hx14, dist_eq_norm]
    have hsub : (!₂[1 / 2, 1 / 12] : EuclideanSpace ℝ (Fin 2)) - !₂[1 / 2, 7 / 12] =
        !₂[0, -(1 / 2)] := by
      ext c; fin_cases c <;> simp; norm_num
    rw [hsub]
    have hsq : ‖(!₂[0, -(1 / 2)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hq16_le : Metric.separationRadius (seqPrefixSet (vdCSeq skewTriangle) (4 ^ 2)) ≤ 1 / 4 := by
    rw [h16]
    have h1 := separationRadius_le_half_dist (P := seqPrefixSet (vdCSeq skewTriangle) 16)
      (mem_seqPrefixSet_iff.mpr ⟨7, by decide, rfl⟩)
      (mem_seqPrefixSet_iff.mpr ⟨14, by decide, rfl⟩)
      ((vdCSeq_injective skewTriangle).ne (by decide))
    rw [hdist] at h1; linarith
  have hs37 : (6 : ℝ) < Real.sqrt 37 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  rw [hq4]
  have hlt : (1 / 4 : ℝ) < (Real.sqrt 37 / 12) / 2 ^ (2 - 1) := by norm_num; linarith
  linarith

/-- **Case-1 disproof of the equilateral specialization in Remark 3.10 after Theorem 3.9
(`mcom-l-template_for_arxiv_v2.tex:765-771`)**: for every equilateral planar triangle `t` and every
`k ≥ 1`, `ρ(P_{4^k}; t) = 2 ≠ 2 / √3`. -/
theorem vdC_printed_eq_equilateral_disproof
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ht : t.Equilateral)
    {k : ℕ} (hk : 1 ≤ k) :
    Metric.meshRatio (seqPrefixSet (vdCSeq t) (4 ^ k)) t.closedInterior ≠ 2 / Real.sqrt 3 := by
  rw [vdC_pow_four_meshRatio_equilateral t ht hk]
  intro h
  have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hlt2 : 2 / Real.sqrt 3 < 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

/-- **Case-1 disproof of the general equality in Remark 3.10 after Theorem 3.9 at `k = 1`
(`mcom-l-template_for_arxiv_v2.tex:765-771`)**: on the unit equilateral triangle, `ρ(P_4; t) = 2`
while `2 m_max min{1/m_min, 2/(3 c_min)} = 2 / √3`. -/
theorem vdC_printed_eq_general_disproof :
    let t := modelEquilateralTriangle 1 zero_lt_one
    Metric.meshRatio (seqPrefixSet (vdCSeq t) (4 ^ 1)) t.closedInterior ≠
      2 * maxMedLength t * min (1 / minMedLength t) (2 / (3 * t.shortestSide)) := by
  intro t
  have hmed_eq : ∀ i : Fin 3, t.medLength i = Real.sqrt 3 / 2 := fun i ↦ by
    have hd : ∀ p q : Fin 3, p ≠ q → dist (t.points p) (t.points q) = 1 :=
      fun _ _ hpq ↦ dist_modelEquilateralTriangle_points zero_lt_one hpq
    have hap : 4 * t.medLength i ^ 2 = 3 := by
      fin_cases i <;> dsimp
      · have h := t.apollonius_medLength (i := 0) (j := 1) (k := 2)
          (by decide) (by decide) (by decide)
        rw [hd 0 1 (by decide), hd 0 2 (by decide), hd 1 2 (by decide)] at h; linarith
      · have h := t.apollonius_medLength (i := 1) (j := 2) (k := 0)
          (by decide) (by decide) (by decide)
        rw [hd 1 2 (by decide), hd 1 0 (by decide), hd 2 0 (by decide)] at h; linarith
      · have h := t.apollonius_medLength (i := 2) (j := 0) (k := 1)
          (by decide) (by decide) (by decide)
        rw [hd 2 0 (by decide), hd 2 1 (by decide), hd 0 1 (by decide)] at h; linarith
    have hsq : t.medLength i ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    exact (sq_eq_sq₀ (t.medLength_pos i).le (by positivity)).mp hsq
  have hmax : maxMedLength t = Real.sqrt 3 / 2 := by
    rw [maxMedLength_def, hmed_eq 0, hmed_eq 1, hmed_eq 2, max_self, max_self]
  have hmin : minMedLength t = Real.sqrt 3 / 2 := by
    rw [minMedLength_def, hmed_eq 0, hmed_eq 1, hmed_eq 2, min_self, min_self]
  have hshort : t.shortestSide = 1 := by
    rw [t.shortestSide_def, dist_modelEquilateralTriangle_points zero_lt_one (by decide),
      dist_modelEquilateralTriangle_points zero_lt_one (by decide),
      dist_modelEquilateralTriangle_points zero_lt_one (by decide), min_self, min_self]
  have hRHS : 2 * maxMedLength t * min (1 / minMedLength t) (2 / (3 * t.shortestSide)) =
      2 / Real.sqrt 3 := by
    rw [hmax, hmin, hshort]
    have h2 : (2 : ℝ) / (3 * 1) ≤ 1 / (Real.sqrt 3 / 2) := by
      rw [one_div_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by nlinarith [sqrt_three_bounds])
    rw [min_eq_right h2]
    have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h3_ne]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hRHS]
  exact vdC_printed_eq_equilateral_disproof
    t (equilateral_modelEquilateralTriangle zero_lt_one) le_rfl

/-- **Case-1 disproof of the general equality in Remark 3.10 after Theorem 3.9 at `k = 2` on
`skewTriangle`**: `ρ(P_{16}; skewTriangle) ≥ 8 ≠ 2 √901 / (3 √37)`. -/
theorem vdC_printed_eq_general_disproof_skew :
    Metric.meshRatio (seqPrefixSet (vdCSeq skewTriangle) (4 ^ 2)) skewTriangle.closedInterior ≠
      2 * maxMedLength skewTriangle *
        min (1 / minMedLength skewTriangle) (2 / (3 * skewTriangle.shortestSide)) := by
  intro heq
  apply vdC_printed_meshRatio_disproof_pow_four_sixteen
  rw [show (16 : ℕ) = 4 ^ 2 by norm_num, heq]
  have hnn : 0 ≤ 2 * maxMedLength skewTriangle *
      min (1 / minMedLength skewTriangle) (2 / (3 * skewTriangle.shortestSide)) := by
    have := maxMedLength_pos skewTriangle
    have := minMedLength_pos skewTriangle
    have := skewTriangle.shortestSide_pos
    positivity
  linarith

end VanDerCorputErrata

end Papers.arxiv_2511_07909
