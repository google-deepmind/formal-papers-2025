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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2511_07909.Defs
public import Papers.arxiv_2511_07909.VoronoiGreedy

import PaperLib.MeasureTheory.OptimalTransport.SemiDiscreteVoronoi

/-!
# Voronoi Vertex Triangle Quality and Hölder Approximation (`arXiv:2511.07909v2`, §3.1.1)

This module formalizes Proposition 3.5 (`prop:good-sub`), Remark 3.6 (the asymptotic `π / 6` angle
bound), and the Section 3.1.1 Hölder piecewise-constant approximation bounds for Voronoi-guided
greedy packing (`arXiv:2511.07909v2`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Proposition 3.5 & Remark 3.6**: `vg_voronoiVertex_triangle_sin_angle_ge` and
  `vg_voronoiVertex_triangle_angle_ge`.
* **Piecewise-constant Hölder approximation (Section 3.1.1)**: `voronoiPiecewiseConst_sup_le`,
  `voronoiPiecewiseConst_l2_le`, `vg_fillDistance_le_const_div_sqrt`, and
  `voronoiPiecewiseConst_vg_holder_rate`.
-/

public section

open EuclideanGeometry MeasureTheory Metric Set Topology
open scoped EuclideanGeometry InnerProductSpace Pointwise

namespace Papers.arxiv_2511_07909

section Helpers

private lemma isCompact_closedInterior_tri
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsCompact t.closedInterior := by
  rw [← t.toPolygon_hull_eq_closedInterior]
  exact t.toPolygon.isCompact_hull

private lemma isClosed_closedInterior_tri
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsClosed t.closedInterior :=
  (isCompact_closedInterior_tri t).isClosed

private lemma isBounded_closedInterior_tri
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Bornology.IsBounded t.closedInterior :=
  (isCompact_closedInterior_tri t).isBounded

private lemma two_mul_separationRadius_le_dist {E : Type*} [PseudoMetricSpace E]
    {P : Set E} {a b : E} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) :
    2 * Metric.separationRadius P ≤ dist a b := by
  rw [Metric.separationRadius_def, ← mul_assoc]
  norm_num
  have hbdd : BddBelow ((fun p : P × P ↦ dist p.1.1 p.2.1) '' {p : P × P | p.1 ≠ p.2}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, -, rfl⟩
    exact dist_nonneg
  have hmem : dist a b ∈ (fun p : P × P ↦ dist p.1.1 p.2.1) '' {p : P × P | p.1 ≠ p.2} :=
    ⟨(⟨a, ha⟩, ⟨b, hb⟩), fun h ↦ hab (congrArg Subtype.val h), rfl⟩
  exact csInf_le hbdd hmem

end Helpers

/-! ### Proposition 3.5 (`prop:good-sub`) and Section 3.1.1 Hölder approximation bounds -/

section QualityAndApproximation

/-- **Proposition 3.5 (`prop:good-sub`)**: for any Voronoi vertex `c ∈ t.closedInterior`
equidistant from three sites `x i, x j, x k` (`i, j, k < n`) forming a nondegenerate triangle
`T_ijk`, every interior angle of `T_ijk` has sine at least `1 / ρ(P_n; t)`. -/
theorem vg_voronoiVertex_triangle_sin_angle_ge
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsVGSeq t x) {n : ℕ} (hn : 3 ≤ n)
    {c : EuclideanSpace ℝ (Fin 2)} (hc : c ∈ t.closedInterior)
    {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n)
    (T_ijk : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hT : T_ijk.points = ![x i, x j, x k])
    (hdi : dist (x i) c = Metric.infDist c (seqPrefixSet x n))
    (hdj : dist (x j) c = Metric.infDist c (seqPrefixSet x n))
    (hdk : dist (x k) c = Metric.infDist c (seqPrefixSet x n)) :
    1 / Metric.meshRatio (seqPrefixSet x n) t.closedInterior ≤
      min (Real.sin (∠ (x j) (x i) (x k)))
        (min (Real.sin (∠ (x i) (x j) (x k))) (Real.sin (∠ (x i) (x k) (x j)))) := by
  have hT0 : T_ijk.points 0 = x i := by simp [hT]
  have hT1 : T_ijk.points 1 = x j := by simp [hT]
  have hT2 : T_ijk.points 2 = x k := by simp [hT]
  have hspan : affineSpan ℝ (Set.range T_ijk.points) = ⊤ :=
    (T_ijk.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
  have hc_circ : c = T_ijk.circumcenter := by
    refine T_ijk.eq_circumcenter_of_dist_eq (by rw [hspan]; exact AffineSubspace.mem_top ℝ _ c)
      (r := Metric.infDist c (seqPrefixSet x n)) ?_
    intro m
    rw [dist_comm]
    fin_cases m <;> dsimp
    · simpa [hT0, dist_comm] using hdi
    · simpa [hT1, dist_comm] using hdj
    · simpa [hT2, dist_comm] using hdk
  have hR_eq : T_ijk.circumradius = Metric.infDist c (seqPrefixSet x n) := by
    have h0 := T_ijk.dist_circumcenter_eq_circumradius' 0
    rw [← hc_circ, hT0, dist_comm] at h0
    exact h0.symm.trans hdi
  have hR_le : T_ijk.circumradius ≤ Metric.fillDistance (seqPrefixSet x n) t.closedInterior := by
    rw [hR_eq]
    exact Metric.le_fillDistance_of_mem (isBounded_closedInterior_tri t) hc
  have hR_pos : 0 < T_ijk.circumradius := by
    have h01_pos : 0 < dist (T_ijk.points 0) (T_ijk.points 1) :=
      T_ijk.dist_points_pos (by decide)
    have htri : dist (T_ijk.points 0) (T_ijk.points 1) ≤
        dist (T_ijk.points 0) T_ijk.circumcenter + dist T_ijk.circumcenter (T_ijk.points 1) :=
      dist_triangle _ _ _
    rw [dist_comm (T_ijk.points 0) T_ijk.circumcenter,
      T_ijk.dist_circumcenter_eq_circumradius' 0,
      T_ijk.dist_circumcenter_eq_circumradius' 1] at htri
    linarith
  have hxi : x i ∈ seqPrefixSet x n := mem_seqPrefixSet_iff.mpr ⟨i, hi, rfl⟩
  have hxj : x j ∈ seqPrefixSet x n := mem_seqPrefixSet_iff.mpr ⟨j, hj, rfl⟩
  have hxk : x k ∈ seqPrefixSet x n := mem_seqPrefixSet_iff.mpr ⟨k, hk, rfl⟩
  have hij_ne : x i ≠ x j := by
    rw [← hT0, ← hT1]
    exact T_ijk.independent.injective.ne (by decide)
  have hjk_ne : x j ≠ x k := by
    rw [← hT1, ← hT2]
    exact T_ijk.independent.injective.ne (by decide)
  have hik_ne : x i ≠ x k := by
    rw [← hT0, ← hT2]
    exact T_ijk.independent.injective.ne (by decide)
  have hq_pos : 0 < Metric.separationRadius (seqPrefixSet x n) :=
    Metric.separationRadius_pos (finite_seqPrefixSet x n)
      (seqPrefixSet_nontrivial (by omega) (isVGSeq_injective hx).injOn)
  have hinv_le : 1 / Metric.meshRatio (seqPrefixSet x n) t.closedInterior ≤
      Metric.separationRadius (seqPrefixSet x n) / T_ijk.circumradius := by
    rw [Metric.meshRatio_def, one_div_div]
    exact div_le_div_of_nonneg_left hq_pos.le hR_pos hR_le
  have hsin_i : 1 / Metric.meshRatio (seqPrefixSet x n) t.closedInterior ≤
      Real.sin (∠ (x j) (x i) (x k)) := by
    have hlaw := dist_eq_two_mul_circumradius_mul_sin_angle T_ijk (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide)
    rw [hT0, hT1, hT2] at hlaw
    have hsep := two_mul_separationRadius_le_dist hxj hxk hjk_ne
    rw [hlaw] at hsep
    refine hinv_le.trans ((div_le_iff₀ hR_pos).mpr ?_)
    linarith
  have hsin_j : 1 / Metric.meshRatio (seqPrefixSet x n) t.closedInterior ≤
      Real.sin (∠ (x i) (x j) (x k)) := by
    have hlaw := dist_eq_two_mul_circumradius_mul_sin_angle T_ijk (i := 0) (j := 2) (k := 1)
      (by decide) (by decide) (by decide)
    rw [hT0, hT1, hT2] at hlaw
    have hsep := two_mul_separationRadius_le_dist hxi hxk hik_ne
    rw [hlaw] at hsep
    refine hinv_le.trans ((div_le_iff₀ hR_pos).mpr ?_)
    linarith
  have hsin_k : 1 / Metric.meshRatio (seqPrefixSet x n) t.closedInterior ≤
      Real.sin (∠ (x i) (x k) (x j)) := by
    have hlaw := dist_eq_two_mul_circumradius_mul_sin_angle T_ijk (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide)
    rw [hT0, hT1, hT2] at hlaw
    have hsep := two_mul_separationRadius_le_dist hxi hxj hij_ne
    rw [hlaw] at hsep
    refine hinv_le.trans ((div_le_iff₀ hR_pos).mpr ?_)
    linarith
  exact le_min hsin_i (le_min hsin_j hsin_k)

private lemma pi_div_six_le_of_sin_ge_half {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi)
    (hsin : 1 / 2 ≤ Real.sin θ) :
    Real.pi / 6 ≤ θ ∧ θ ≤ 5 * Real.pi / 6 := by
  have hpi2 : Real.pi / 6 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi6_neg : -(Real.pi / 2) ≤ Real.pi / 6 := by linarith [Real.pi_pos]
  have hsin6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  rcases le_total θ (Real.pi / 2) with hle | hgt
  · have hθ_ge : Real.pi / 6 ≤ θ := by
      by_contra! hlt
      have hlt_sin : Real.sin θ < Real.sin (Real.pi / 6) :=
        Real.strictMonoOn_sin ⟨by linarith, hle.trans (by linarith)⟩
          ⟨hpi6_neg, hpi2⟩ hlt
      linarith
    exact ⟨hθ_ge, hle.trans (by linarith [Real.pi_pos])⟩
  · have hsub_le : Real.pi - θ ≤ Real.pi / 2 := by linarith
    have hsub_ge : Real.pi / 6 ≤ Real.pi - θ := by
      by_contra! hlt
      have hsin_sub : Real.sin (Real.pi - θ) = Real.sin θ := Real.sin_pi_sub θ
      have hlt_sin : Real.sin (Real.pi - θ) < Real.sin (Real.pi / 6) :=
        Real.strictMonoOn_sin ⟨by linarith [sub_nonneg.mpr hpi], hsub_le⟩
          ⟨hpi6_neg, hpi2⟩ hlt
      linarith
    exact ⟨by linarith [Real.pi_pos], by linarith⟩

/-- **Remark 3.6 (angle bound after Proposition 3.5)**: once `n > K` in Theorem 3.3 (so
`ρ(P_n; T) ≤ 2`), every triangle `T_{ijk}` formed by three sites meeting at a Voronoi vertex
`c ∈ t.closedInterior` has all three interior angles in `[π / 6, 5π / 6]`, in particular
`≥ π / 6`. -/
theorem vg_voronoiVertex_triangle_angle_ge
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsVGSeq t x) {n : ℕ} (hn : 3 ≤ n)
    (hK : Nat.floor
      ((t.area + t.perimeter * Metric.separationRadius (seqPrefixSet x 3) +
        Real.pi * Metric.separationRadius (seqPrefixSet x 3) ^ 2) /
      (Real.pi * Metric.separationRadius (seqPrefixSet x 3) ^ 2)) < n)
    {c : EuclideanSpace ℝ (Fin 2)} (hc : c ∈ t.closedInterior)
    {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n)
    (T_ijk : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hT : T_ijk.points = ![x i, x j, x k])
    (hdi : dist (x i) c = Metric.infDist c (seqPrefixSet x n))
    (hdj : dist (x j) c = Metric.infDist c (seqPrefixSet x n))
    (hdk : dist (x k) c = Metric.infDist c (seqPrefixSet x n)) :
    (Real.pi / 6 ≤ ∠ (x j) (x i) (x k) ∧ ∠ (x j) (x i) (x k) ≤ 5 * Real.pi / 6) ∧
    (Real.pi / 6 ≤ ∠ (x i) (x j) (x k) ∧ ∠ (x i) (x j) (x k) ≤ 5 * Real.pi / 6) ∧
    (Real.pi / 6 ≤ ∠ (x i) (x k) (x j) ∧ ∠ (x i) (x k) (x j) ≤ 5 * Real.pi / 6) := by
  have hρ_le : Metric.meshRatio (seqPrefixSet x n) t.closedInterior ≤ 2 :=
    vg_meshRatio_le_two_eventually hx hn hK
  have hP_fin := finite_seqPrefixSet x n
  have hP_nt : (seqPrefixSet x n).Nontrivial :=
    seqPrefixSet_nontrivial (by omega) (isVGSeq_injective hx).injOn
  have hq_pos : 0 < Metric.separationRadius (seqPrefixSet x n) :=
    Metric.separationRadius_pos hP_fin hP_nt
  have hconn : IsPreconnected t.closedInterior := by
    rw [← t.convexHull_eq_closedInterior]
    exact (convex_convexHull ℝ (Set.range t.points)).isPreconnected
  have hq_le_h : Metric.separationRadius (seqPrefixSet x n) ≤
      Metric.fillDistance (seqPrefixSet x n) t.closedInterior :=
    Metric.separationRadius_le_fillDistance hconn (isBounded_closedInterior_tri t)
      ((isVGSeq_seqPrefixSet_subset hx n).trans subset_closure) hP_nt
  have hρ_pos : 0 < Metric.meshRatio (seqPrefixSet x n) t.closedInterior := by
    rw [Metric.meshRatio_def]
    exact div_pos (hq_pos.trans_le hq_le_h) hq_pos
  have hhalf : (1 / 2 : ℝ) ≤ 1 / Metric.meshRatio (seqPrefixSet x n) t.closedInterior :=
    one_div_le_one_div_of_le hρ_pos hρ_le
  have hsin := hhalf.trans
    (vg_voronoiVertex_triangle_sin_angle_ge hx hn hc hi hj hk T_ijk hT hdi hdj hdk)
  refine ⟨pi_div_six_le_of_sin_ge_half (angle_nonneg _ _ _) (angle_le_pi _ _ _) ?_,
    pi_div_six_le_of_sin_ge_half (angle_nonneg _ _ _) (angle_le_pi _ _ _) ?_,
    pi_div_six_le_of_sin_ge_half (angle_nonneg _ _ _) (angle_le_pi _ _ _) ?_⟩
  · exact hsin.trans (min_le_left _ _)
  · exact hsin.trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact hsin.trans ((min_le_right _ _).trans (min_le_right _ _))

/-- **Section 3.1.1 (Hölder `L^∞` error bound for Voronoi piecewise-constant approximation)**:
if `f` is `(C_H, α)`-Hölder on `t.closedInterior` and `g y = f p` on each restricted Voronoi cell
`voronoiCellIn P t.closedInterior p`, then `|f y - g y| ≤ C_H * h(P; t)^α` on
`t.closedInterior`. -/
theorem voronoiPiecewiseConst_sup_le
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP_sub : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ t.closedInterior)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {C_H α : ℝ} (hC : 0 ≤ C_H) (hα : 0 < α)
    (hf : ∀ y ∈ t.closedInterior, ∀ z ∈ t.closedInterior, |f y - f z| ≤ C_H * dist y z ^ α)
    (hg : ∀ y ∈ t.closedInterior,
      ∃ p ∈ P, y ∈ voronoiCellIn (P : Set (EuclideanSpace ℝ (Fin 2))) t.closedInterior p ∧
        g y = f p) :
    ∀ y ∈ t.closedInterior,
      |f y - g y| ≤
        C_H * Metric.fillDistance (P : Set (EuclideanSpace ℝ (Fin 2))) t.closedInterior ^ α := by
  intro y hy
  obtain ⟨p, hpP, hy_cell, hgp⟩ := hg y hy
  have hp_tri : p ∈ t.closedInterior := hP_sub hpP
  have hp_vor : y ∈ Metric.voronoiCell (P : Set (EuclideanSpace ℝ (Fin 2))) p :=
    Metric.mem_voronoiCell_iff.mpr (mem_voronoiCellIn_iff.mp hy_cell).2
  have hdist_eq : dist y p = Metric.infDist y (P : Set (EuclideanSpace ℝ (Fin 2))) :=
    Metric.dist_eq_infDist_of_mem_voronoiCell hpP hp_vor
  have hinf_le : Metric.infDist y (P : Set (EuclideanSpace ℝ (Fin 2))) ≤
      Metric.fillDistance (P : Set (EuclideanSpace ℝ (Fin 2))) t.closedInterior :=
    Metric.le_fillDistance_of_mem (isBounded_closedInterior_tri t) hy
  have hrpow_le : dist y p ^ α ≤
      Metric.fillDistance (P : Set (EuclideanSpace ℝ (Fin 2))) t.closedInterior ^ α := by
    rw [hdist_eq]
    exact Real.rpow_le_rpow Metric.infDist_nonneg hinf_le hα.le
  calc |f y - g y|
      = |f y - f p| := by rw [hgp]
    _ ≤ C_H * dist y p ^ α := hf y hy p hp_tri
    _ ≤ C_H * Metric.fillDistance (P : Set (EuclideanSpace ℝ (Fin 2))) t.closedInterior ^ α :=
        mul_le_mul_of_nonneg_left hrpow_le hC

/-- **Section 3.1.1 (Hölder `L^2` error bound for Voronoi piecewise-constant approximation)**:
under the hypotheses of `voronoiPiecewiseConst_sup_le`, the normalized `L^2` error on
`t.closedInterior` is at most `C_H * h(P; t)^α` without requiring extra measurability or
integrability assumptions on `g`. -/
theorem voronoiPiecewiseConst_l2_le
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP_sub : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ t.closedInterior)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {C_H α : ℝ} (hC : 0 ≤ C_H) (hα : 0 < α)
    (hf : ∀ y ∈ t.closedInterior, ∀ z ∈ t.closedInterior, |f y - f z| ≤ C_H * dist y z ^ α)
    (hg : ∀ y ∈ t.closedInterior,
      ∃ p ∈ P, y ∈ voronoiCellIn (P : Set (EuclideanSpace ℝ (Fin 2))) t.closedInterior p ∧
        g y = f p) :
    Real.sqrt ((1 / t.area) * ∫ y in t.closedInterior, |f y - g y| ^ 2) ≤
      C_H * Metric.fillDistance (P : Set (EuclideanSpace ℝ (Fin 2))) t.closedInterior ^ α := by
  let M : ℝ :=
    C_H * Metric.fillDistance (P : Set (EuclideanSpace ℝ (Fin 2))) t.closedInterior ^ α
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg hC (Real.rpow_nonneg (Metric.fillDistance_nonneg _ _) α)
  have hsup := voronoiPiecewiseConst_sup_le t hP_sub hC hα hf hg
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ M ^ 2)
      t.closedInterior volume :=
    MeasureTheory.integrableOn_const (hs := (isBounded_closedInterior_tri t).measure_lt_top.ne)
  have hP_ne : P.Nonempty := by
    have hpt0 : t.points 0 ∈ t.closedInterior :=
      triangleVertexSet_subset_closedInterior t (mem_triangleVertexSet_iff.mpr ⟨0, rfl⟩)
    obtain ⟨p, hpP, _⟩ := hg (t.points 0) hpt0
    exact ⟨p, hpP⟩
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    ∑ p ∈ P, (MeasureTheory.disjointVoronoiCellIn t.closedInterior P p).indicator
      (fun _ ↦ f p) y
  have hg₀_meas : Measurable g₀ := Finset.measurable_sum P fun p _ ↦
    measurable_const.indicator
      (MeasureTheory.measurableSet_disjointVoronoiCellIn
        (isClosed_closedInterior_tri t).measurableSet P p)
  have hf_cont : ContinuousOn f t.closedInterior := by
    rw [Metric.continuousOn_iff]
    intro y₀ hy₀ ε hε
    by_cases hC0 : C_H = 0
    · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
      have hle := hf y hy y₀ hy₀
      rw [hC0, zero_mul] at hle
      simpa [Real.dist_eq] using hle.trans_lt hε
    · have hC_pos : 0 < C_H := lt_of_le_of_ne hC (Ne.symm hC0)
      let δ : ℝ := (ε / (2 * C_H)) ^ (1 / α)
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
      refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
      have hdist_rpow : dist y y₀ ^ α < δ ^ α :=
        Real.rpow_lt_rpow dist_nonneg hdist hα
      have hδ_pow : δ ^ α = ε / (2 * C_H) := by
        dsimp [δ]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
      rw [hδ_pow] at hdist_rpow
      have h1 : C_H * dist y y₀ ^ α < C_H * (ε / (2 * C_H)) :=
        mul_lt_mul_of_pos_left hdist_rpow hC_pos
      have h2 : C_H * (ε / (2 * C_H)) = ε / 2 := by
        field_simp [hC_pos.ne']
      have hle := hf y hy y₀ hy₀
      rw [Real.dist_eq]
      linarith
  have hf_asm : AEStronglyMeasurable f (volume.restrict t.closedInterior) :=
    hf_cont.aestronglyMeasurable (isClosed_closedInterior_tri t).measurableSet
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ p ∈ P, ⋃ q ∈ P.erase p, {y : EuclideanSpace ℝ (Fin 2) | dist y p = dist y q}
  have hB_vol : volume B = 0 := by
    refine le_antisymm ?_ zero_le
    refine (measure_biUnion_finset_le P _).trans (le_of_eq (Finset.sum_eq_zero fun p _ ↦ ?_))
    refine le_antisymm ?_ zero_le
    refine (measure_biUnion_finset_le (P.erase p) _).trans
      (le_of_eq (Finset.sum_eq_zero fun q hq ↦ ?_))
    exact MeasureTheory.volume_bisector_euclidean_eq_zero (Finset.ne_of_mem_erase hq).symm
  have hB_ae : ∀ᵐ y ∂(volume.restrict t.closedInterior), y ∉ B :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hB_vol)
  have hg_ae : g =ᵐ[volume.restrict t.closedInterior] g₀ := by
    filter_upwards [ae_restrict_mem (isClosed_closedInterior_tri t).measurableSet, hB_ae]
      with y hy hyB
    obtain ⟨p₁, hp₁P, hy_cell₁, hgp₁⟩ := hg y hy
    have hy_union : y ∈ ⋃ p ∈ P, MeasureTheory.disjointVoronoiCellIn t.closedInterior P p := by
      rw [MeasureTheory.biUnion_disjointVoronoiCellIn t.closedInterior hP_ne]
      exact hy
    simp only [Set.mem_iUnion, exists_prop] at hy_union
    obtain ⟨p₂, hp₂P, hy_disj₂⟩ := hy_union
    have hg₀_eq : g₀ y = f p₂ := by
      dsimp only [g₀]
      rw [Finset.sum_eq_single p₂]
      · exact Set.indicator_of_mem hy_disj₂ _
      · intro p hpP hp_ne
        have hdisj :=
          MeasureTheory.pairwiseDisjoint_disjointVoronoiCellIn t.closedInterior P hpP hp₂P hp_ne
        exact Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hy_disj₂) _
      · intro hp₂_nmem
        exact absurd hp₂P hp₂_nmem
    have hle₁₂ : dist y p₁ ≤ dist y p₂ :=
      (Papers.arxiv_2511_07909.mem_voronoiCellIn_iff.mp hy_cell₁).2 p₂ hp₂P
    have hle₂₁ : dist y p₂ ≤ dist y p₁ :=
      (MeasureTheory.mem_disjointVoronoiCellIn_iff.mp hy_disj₂).2.1 p₁ hp₁P
    have hp_eq : p₁ = p₂ := by
      by_contra hne
      apply hyB
      exact Set.mem_biUnion hp₁P
        (Set.mem_biUnion (Finset.mem_erase.mpr ⟨Ne.symm hne, hp₂P⟩) (le_antisymm hle₁₂ hle₂₁))
    rw [hgp₁, hg₀_eq, hp_eq]
  have hg_asm : AEStronglyMeasurable g (volume.restrict t.closedInterior) :=
    hg₀_meas.aestronglyMeasurable.congr hg_ae.symm
  have hfg_asm : AEStronglyMeasurable (fun y ↦ |f y - g y| ^ 2)
      (volume.restrict t.closedInterior) :=
    (continuous_abs.pow 2).comp_aestronglyMeasurable (hf_asm.sub hg_asm)
  have hint : IntegrableOn (fun y ↦ |f y - g y| ^ 2) t.closedInterior volume := by
    refine hconst_int.mono' hfg_asm ?_
    filter_upwards [ae_restrict_mem (isClosed_closedInterior_tri t).measurableSet] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hsup y hy) 2
  have hint_le : ∫ y in t.closedInterior, |f y - g y| ^ 2 ≤
      ∫ _ in t.closedInterior, M ^ 2 := by
    refine MeasureTheory.setIntegral_mono_on hint hconst_int
      (isClosed_closedInterior_tri t).measurableSet fun y hy ↦ ?_
    exact pow_le_pow_left₀ (abs_nonneg _) (hsup y hy) 2
  have hconst_eq : ∫ _ in t.closedInterior, M ^ 2 = t.area * M ^ 2 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, t.measureReal_closedInterior_eq_area]
  have harea_pos : 0 < t.area := t.area_pos
  have havg_le : (1 / t.area) * ∫ y in t.closedInterior, |f y - g y| ^ 2 ≤ M ^ 2 := by
    calc (1 / t.area) * ∫ y in t.closedInterior, |f y - g y| ^ 2
        ≤ (1 / t.area) * (t.area * M ^ 2) := by
          gcongr
          exact hint_le.trans_eq hconst_eq
      _ = M ^ 2 := by
          field_simp [harea_pos.ne']
  calc Real.sqrt ((1 / t.area) * ∫ y in t.closedInterior, |f y - g y| ^ 2)
      ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt havg_le
    _ = M := Real.sqrt_sq hM_nonneg

/-- **Section 3.1.1 (covering radius decay `O(n^{-1/2})`)**: along any VG sequence `x` on `t`,
there exists a constant `C_h > 0` such that `h(P_n; t) ≤ C_h * n^(-1/2)` for all `n ≥ 2`. -/
theorem vg_fillDistance_le_const_div_sqrt
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsVGSeq t x) :
    ∃ C_h : ℝ, 0 < C_h ∧ ∀ n : ℕ, 2 ≤ n →
      Metric.fillDistance (seqPrefixSet x n) t.closedInterior ≤
        C_h * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨_, _, C, hC_pos, hC_bound⟩ := isQuasiUniformSeq_iff.mp (vg_isQuasiUniformSeq t hx)
  let H₂ : ℝ := Metric.fillDistance (seqPrefixSet x 2) t.closedInterior
  have hconn : IsPreconnected t.closedInterior := by
    rw [← t.convexHull_eq_closedInterior]
    exact (convex_convexHull ℝ (Set.range t.points)).isPreconnected
  have hH₂_pos : 0 < H₂ := by
    have hP₂_fin := finite_seqPrefixSet x 2
    have hP₂_nt : (seqPrefixSet x 2).Nontrivial :=
      seqPrefixSet_nontrivial le_rfl (isVGSeq_injective hx).injOn
    have hq₂ := Metric.separationRadius_pos hP₂_fin hP₂_nt
    exact hq₂.trans_le
      (Metric.separationRadius_le_fillDistance hconn (isBounded_closedInterior_tri t)
        ((isVGSeq_seqPrefixSet_subset hx 2).trans subset_closure) hP₂_nt)
  let M₀ : ℝ := t.area + t.perimeter * H₂ + Real.pi * H₂ ^ 2
  have hM₀_pos : 0 < M₀ := by
    have := t.area_pos; have := t.perimeter_pos; positivity
  refine ⟨C * Real.sqrt (M₀ / Real.pi), mul_pos hC_pos (Real.sqrt_pos.mpr (by positivity)), ?_⟩
  intro n hn
  let P := seqPrefixSet x n
  let q : ℝ := Metric.separationRadius P
  let h : ℝ := Metric.fillDistance P t.closedInterior
  have hP_fin : P.Finite := finite_seqPrefixSet x n
  have hP_nt : P.Nontrivial := seqPrefixSet_nontrivial hn (isVGSeq_injective hx).injOn
  have hq_pos : 0 < q := Metric.separationRadius_pos hP_fin hP_nt
  have hP_sub : P ⊆ t.closedInterior := isVGSeq_seqPrefixSet_subset hx n
  have hq_le_h : q ≤ h :=
    Metric.separationRadius_le_fillDistance hconn (isBounded_closedInterior_tri t)
      (hP_sub.trans subset_closure) hP_nt
  have hh_le_H₂ : h ≤ H₂ :=
    Metric.fillDistance_anti_left (seqPrefixSet_nonempty x (by decide))
      (seqPrefixSet_mono x hn) (isBounded_closedInterior_tri t)
  have hq_le_H₂ : q ≤ H₂ := hq_le_h.trans hh_le_H₂
  have hpack := packing_card_le_volume_div (by decide) (isCompact_closedInterior_tri t) hq_pos
    (fun i _ ↦ isVGSeq_mem_closedInterior hx i)
    (fun i j hij hjn ↦ two_mul_separationRadius_le_dist
      (mem_seqPrefixSet_iff.mpr ⟨i, hij.trans hjn, rfl⟩)
      (mem_seqPrefixSet_iff.mpr ⟨j, hjn, rfl⟩)
      ((isVGSeq_injective hx).ne hij.ne))
  have hvol_sum :
      volume.real (t.closedInterior + Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) q) =
        t.area + t.perimeter * q + Real.pi * q ^ 2 :=
    t.measureReal_closedInterior_add_ball hq_pos
  have hvol_ball :
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) q) = Real.pi * q ^ 2 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  have hn_pos : (0 : ℝ) < n := by positivity
  have hvol_le : volume.real (t.closedInterior + Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) q) ≤
      M₀ := by
    rw [hvol_sum]
    dsimp only [M₀]
    have := t.perimeter_pos
    have := Real.pi_pos
    have hq_sq_le_H₂ : q ^ 2 ≤ H₂ ^ 2 := (sq_le_sq₀ hq_pos.le hH₂_pos.le).mpr hq_le_H₂
    nlinarith
  have hn_le_div : (n : ℝ) ≤ M₀ / (Real.pi * q ^ 2) := by
    have hn_le_floor : (n : ℝ) ≤
        volume.real (t.closedInterior + Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) q) /
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) q) := by
      have h1 : (n : ℝ) ≤ (Nat.floor
          (volume.real (t.closedInterior + Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) q) /
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) q)) : ℝ) := by
        exact_mod_cast hpack
      exact h1.trans (Nat.floor_le (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
    rw [hvol_ball] at hn_le_floor
    exact hn_le_floor.trans (div_le_div_of_nonneg_right hvol_le (by positivity))
  have hq_sq_le : q ^ 2 ≤ M₀ / (Real.pi * n) := by
    have h1 : (n : ℝ) * (Real.pi * q ^ 2) ≤ M₀ := (le_div_iff₀ (by positivity)).mp hn_le_div
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hq_le_sqrt : q ≤ Real.sqrt (M₀ / Real.pi) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt (1 / (n : ℝ)) := by
      rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]
    rw [hrpow, ← Real.sqrt_mul (by positivity), show M₀ / Real.pi * (1 / (n : ℝ)) =
      M₀ / (Real.pi * n) by ring]
    calc q = Real.sqrt (q ^ 2) := (Real.sqrt_sq hq_pos.le).symm
      _ ≤ Real.sqrt (M₀ / (Real.pi * n)) := Real.sqrt_le_sqrt hq_sq_le
  calc h = Metric.meshRatio P t.closedInterior * q := by
        rw [Metric.meshRatio_def, div_mul_cancel₀ _ hq_pos.ne']
    _ ≤ C * q := mul_le_mul_of_nonneg_right (hC_bound n hn) hq_pos.le
    _ ≤ C * (Real.sqrt (M₀ / Real.pi) * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hq_le_sqrt hC_pos.le
    _ = C * Real.sqrt (M₀ / Real.pi) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

/-- **Section 3.1.1 (optimal `O(n^{-α/2})` Hölder `L^∞` and `L^2` convergence rate along VG
sequences)**: combining `vg_fillDistance_le_const_div_sqrt` with `voronoiPiecewiseConst_sup_le` and
`voronoiPiecewiseConst_l2_le` gives a uniform constant `C_err ≥ 0` such that both the `L^∞` and
normalized `L^2` approximation errors are bounded by `C_err * n^(-α / 2)` for all `n ≥ 2`. -/
theorem voronoiPiecewiseConst_vg_holder_rate
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsVGSeq t x)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {C_H α : ℝ} (hC : 0 ≤ C_H) (hα : 0 < α)
    (hf : ∀ y ∈ t.closedInterior, ∀ z ∈ t.closedInterior, |f y - f z| ≤ C_H * dist y z ^ α) :
    ∃ C_err : ℝ, 0 ≤ C_err ∧
      ∀ n : ℕ, 2 ≤ n → ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ,
        (∀ y ∈ t.closedInterior, ∃ p ∈ seqPrefixFinset x n,
          y ∈ voronoiCellIn (seqPrefixFinset x n : Set (EuclideanSpace ℝ (Fin 2)))
            t.closedInterior p ∧ g y = f p) →
        (∀ y ∈ t.closedInterior, |f y - g y| ≤ C_err * (n : ℝ) ^ (-α / 2)) ∧
        Real.sqrt ((1 / t.area) * ∫ y in t.closedInterior, |f y - g y| ^ 2) ≤
          C_err * (n : ℝ) ^ (-α / 2) := by
  obtain ⟨C_h, hCh_pos, hCh_bound⟩ := vg_fillDistance_le_const_div_sqrt t hx
  refine ⟨C_H * C_h ^ α, mul_nonneg hC (Real.rpow_nonneg hCh_pos.le α), fun n hn g hg ↦ ?_⟩
  have hP_sub : (seqPrefixFinset x n : Set (EuclideanSpace ℝ (Fin 2))) ⊆ t.closedInterior := by
    rw [coe_seqPrefixFinset]; exact isVGSeq_seqPrefixSet_subset hx n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hh_rpow : Metric.fillDistance (seqPrefixFinset x n : Set (EuclideanSpace ℝ (Fin 2)))
      t.closedInterior ^ α ≤ C_h ^ α * (n : ℝ) ^ (-α / 2) := by
    rw [coe_seqPrefixFinset]
    have hr := Real.rpow_le_rpow (Metric.fillDistance_nonneg _ _) (hCh_bound n hn) hα.le
    rw [Real.mul_rpow hCh_pos.le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le] at hr
    rw [show (-(1 / 2 : ℝ)) * α = -α / 2 by ring] at hr
    exact hr
  have hbound : C_H * Metric.fillDistance (seqPrefixFinset x n : Set (EuclideanSpace ℝ (Fin 2)))
      t.closedInterior ^ α ≤ (C_H * C_h ^ α) * (n : ℝ) ^ (-α / 2) := by
    calc C_H * Metric.fillDistance (seqPrefixFinset x n : Set (EuclideanSpace ℝ (Fin 2)))
          t.closedInterior ^ α
        ≤ C_H * (C_h ^ α * (n : ℝ) ^ (-α / 2)) := mul_le_mul_of_nonneg_left hh_rpow hC
      _ = (C_H * C_h ^ α) * (n : ℝ) ^ (-α / 2) := by ring
  exact ⟨fun y hy ↦ (voronoiPiecewiseConst_sup_le t hP_sub hC hα hf hg y hy).trans hbound,
    (voronoiPiecewiseConst_l2_le t hP_sub hC hα hf hg).trans hbound⟩

end QualityAndApproximation

end Papers.arxiv_2511_07909
