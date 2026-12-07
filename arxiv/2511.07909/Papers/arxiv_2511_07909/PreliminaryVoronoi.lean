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

public import Papers.arxiv_2511_07909.Defs

/-!
# Preliminary Voronoi Geometry and Initial Vertex Mesh Ratio (`arXiv:2511.07909v2`, Section 2.2)

This module formalizes the Voronoi candidate classification and initial three-vertex mesh ratio
analysis from Section 2.2 of Hengjun Xu and Takashi Goda, *"Constructive quasi-uniform sequences
over triangles"* (`arXiv:2511.07909v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Voronoi candidates (Remark 2.7; `IsVoronoiVertex`, `IsVoronoiBoundaryIntersection`,
  `vgCandidates`)**: Voronoi vertices of `P`, intersections of Voronoi edges with
  `frontier t.closedInterior`, and the candidate set `vgCandidates t P`.
* **Lemma 2.8 (`lem:circle_center`)**: `largestEmptyDiskCenter_classification`,
  `vgCandidates_finite`, and `exists_largestEmptyDiskCenter_mem_vgCandidates`.
* **Lemma 2.9 (`lem:initial`)**: `initialVertices_separationRadius` and
  `initialVertices_fillDistance` for an arbitrary nondegenerate triangle ordered by side lengths
  `a ≥ b ≥ c`.
* **Corollary 2.10 (`cor:mesh_ratio_vertices`)**: `initialVertices_meshRatio_le`, bounding the
  initial three-vertex mesh ratio by `1 / Real.sin (minAngle t)`.
-/

public section

open EuclideanGeometry Metric Set Topology
open scoped EuclideanGeometry InnerProductSpace

namespace Papers.arxiv_2511_07909

/-! ### Voronoi candidate points (Remark 2.7) and Lemma 2.8 (`lem:circle_center`) -/

section VoronoiCandidates

/-- A point `x` is a **Voronoi vertex** of `P` if it is equidistant from at least three
affinely independent sites `p₁, p₂, p₃ ∈ P` attaining `Metric.infDist x P`. -/
def IsVoronoiVertex (P : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)),
    p₁ ∈ P ∧ p₂ ∈ P ∧ p₃ ∈ P ∧ AffineIndependent ℝ ![p₁, p₂, p₃] ∧
      dist x p₁ = Metric.infDist x P ∧
      dist x p₂ = Metric.infDist x P ∧
      dist x p₃ = Metric.infDist x P

/-- Definitional unfolding of `IsVoronoiVertex`. -/
theorem isVoronoiVertex_def (P : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsVoronoiVertex P x =
      (∃ (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)),
        p₁ ∈ P ∧ p₂ ∈ P ∧ p₃ ∈ P ∧ AffineIndependent ℝ ![p₁, p₂, p₃] ∧
          dist x p₁ = Metric.infDist x P ∧
          dist x p₂ = Metric.infDist x P ∧
          dist x p₃ = Metric.infDist x P) := by rfl

/-- Characterization of `IsVoronoiVertex`. -/
@[simp] theorem isVoronoiVertex_iff {P : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} :
    IsVoronoiVertex P x ↔
      ∃ (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)),
        p₁ ∈ P ∧ p₂ ∈ P ∧ p₃ ∈ P ∧ AffineIndependent ℝ ![p₁, p₂, p₃] ∧
          dist x p₁ = Metric.infDist x P ∧
          dist x p₂ = Metric.infDist x P ∧
          dist x p₃ = Metric.infDist x P :=
  Iff.rfl

/-- A point `x` is a **Voronoi boundary intersection** for `(t, P)` if `x` lies on the
boundary `frontier t.closedInterior` and belongs to two distinct Voronoi cells of `P`. -/
def IsVoronoiBoundaryIntersection (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  x ∈ frontier t.closedInterior ∧
    ∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ≠ p₂ ∧ x ∈ Metric.voronoiCell P p₁ ∩ Metric.voronoiCell P p₂

/-- Definitional unfolding of `IsVoronoiBoundaryIntersection`. -/
theorem isVoronoiBoundaryIntersection_def
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    IsVoronoiBoundaryIntersection t P x =
      (x ∈ frontier t.closedInterior ∧
        ∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ≠ p₂ ∧
          x ∈ Metric.voronoiCell P p₁ ∩ Metric.voronoiCell P p₂) := by rfl

/-- Characterization of `IsVoronoiBoundaryIntersection`. -/
@[simp] theorem isVoronoiBoundaryIntersection_iff
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)} :
    IsVoronoiBoundaryIntersection t P x ↔
      x ∈ frontier t.closedInterior ∧
        ∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ≠ p₂ ∧
          (∀ z ∈ P, dist x p₁ ≤ dist x z) ∧ (∀ z ∈ P, dist x p₂ ≤ dist x z) := by
  simp [IsVoronoiBoundaryIntersection, Metric.mem_voronoiCell_iff]

/-- Voronoi-cell intersection form of `IsVoronoiBoundaryIntersection`. -/
theorem isVoronoiBoundaryIntersection_iff_voronoiCell
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)} :
    IsVoronoiBoundaryIntersection t P x ↔
      x ∈ frontier t.closedInterior ∧
        ∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ≠ p₂ ∧
          x ∈ Metric.voronoiCell P p₁ ∩ Metric.voronoiCell P p₂ :=
  Iff.rfl

/-- The Voronoi-guided candidate set `C(t, P)` in `t.closedInterior`, consisting of Voronoi
vertices of `P` and Voronoi-edge boundary intersections with `frontier t.closedInterior`. -/
def vgCandidates (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ t.closedInterior | IsVoronoiVertex P x ∨ IsVoronoiBoundaryIntersection t P x}

/-- Definitional unfolding of `vgCandidates`. -/
theorem vgCandidates_def (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : Set (EuclideanSpace ℝ (Fin 2))) :
    vgCandidates t P =
      {x ∈ t.closedInterior | IsVoronoiVertex P x ∨ IsVoronoiBoundaryIntersection t P x} := by
  rfl

/-- Membership characterization for `vgCandidates`. -/
@[simp] theorem mem_vgCandidates_iff
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ vgCandidates t P ↔
      x ∈ t.closedInterior ∧
        ((∃ (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)),
            p₁ ∈ P ∧ p₂ ∈ P ∧ p₃ ∈ P ∧ AffineIndependent ℝ ![p₁, p₂, p₃] ∧
              dist x p₁ = Metric.infDist x P ∧
              dist x p₂ = Metric.infDist x P ∧
              dist x p₃ = Metric.infDist x P) ∨
          (x ∈ frontier t.closedInterior ∧
            ∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ≠ p₂ ∧
              (∀ z ∈ P, dist x p₁ ≤ dist x z) ∧ (∀ z ∈ P, dist x p₂ ≤ dist x z))) := by
  simp only [vgCandidates_def, Set.mem_sep_iff, isVoronoiVertex_iff,
    isVoronoiBoundaryIntersection_iff]

/-- Disjunctive membership characterization for `vgCandidates`. -/
theorem mem_vgCandidates_iff_or
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ vgCandidates t P ↔
      x ∈ t.closedInterior ∧ (IsVoronoiVertex P x ∨ IsVoronoiBoundaryIntersection t P x) :=
  Iff.rfl

private noncomputable def posOrientation
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
  if 0 < t.toPolygon.signedArea stdPlaneOrientation then stdPlaneOrientation
  else -stdPlaneOrientation

private lemma posOrientation_signedArea_pos
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < t.toPolygon.signedArea (posOrientation t) := by
  rw [posOrientation]
  split_ifs with h
  · exact h
  · rw [Polygon.signedArea_neg_orientation]
    have hne := t.signedArea_toPolygon_ne_zero stdPlaneOrientation
    exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hne)

private lemma posOrientation_isStrictlyPosConvex
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    t.toPolygon.IsStrictlyPosConvex (posOrientation t) :=
  (t.toPolygon_isStrictlyPosConvex_iff (posOrientation t)).mpr
    (posOrientation_signedArea_pos t)

private lemma frontier_closedInterior_eq_boundary
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    frontier t.closedInterior = t.toPolygon.boundary ℝ := by
  rw [← t.toPolygon_hull_eq_closedInterior]
  exact (posOrientation_isStrictlyPosConvex t).frontier_hull_eq_boundary

private lemma closedInterior_subset_closedEdgeHalfPlane
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    t.closedInterior ⊆ t.toPolygon.closedEdgeHalfPlane (posOrientation t) i := by
  rw [← t.toPolygon_hull_eq_closedInterior,
    (posOrientation_isStrictlyPosConvex t).hull_eq_iInter_closedEdgeHalfPlane]
  exact Set.iInter_subset _ i

private lemma nonempty_interior_closedInterior
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (interior t.closedInterior).Nonempty := by
  rw [← t.convexHull_eq_closedInterior]
  exact t.nonempty_interior_convexHull

private lemma isClosed_closedInterior
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsClosed t.closedInterior := by
  rw [← t.toPolygon_hull_eq_closedInterior]
  exact t.toPolygon.isCompact_hull.isClosed

private lemma isBounded_closedInterior
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Bornology.IsBounded t.closedInterior := by
  rw [← t.toPolygon_hull_eq_closedInterior]
  exact t.toPolygon.isBounded_hull

private lemma fillDistance_pos_of_finite
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP_fin : P.Finite) (hP_ne : P.Nonempty) :
    0 < Metric.fillDistance P t.closedInterior := by
  obtain ⟨y₀, hy₀⟩ := nonempty_interior_closedInterior t
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy₀)
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [e₀]
    nlinarith [norm_nonneg e₀]
  let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ y₀ + (δ / ((n : ℝ) + 2)) • e₀
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmn
    dsimp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
    have h1 : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      have h0' : δ / ((m : ℝ) + 2) * e₀ 0 = δ / ((n : ℝ) + 2) * e₀ 0 := by linarith
      have he0 : e₀ 0 = 1 := by simp [e₀]
      rw [he0, mul_one, mul_one] at h0'
      have hm : (m : ℝ) + 2 ≠ 0 := by positivity
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hδ_pos.ne', hm, hn] at h0'
      linarith
    exact_mod_cast (add_right_cancel h1)
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf_inj
  have hdiff : (Set.range f \ P).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hinf (hP_fin.subset hemp)
  obtain ⟨y, ⟨n, rfl⟩, hyP⟩ := hdiff
  have hy_ball : f n ∈ Metric.ball y₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm, show f n - y₀ = (δ / ((n : ℝ) + 2)) • e₀ by
      dsimp only [f]; abel]
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
    have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_lt_self hδ_pos hn1
  have hy_mem : f n ∈ t.closedInterior := interior_subset (hball hy_ball)
  have hy_pos : 0 < Metric.infDist (f n) P :=
    (hP_fin.isClosed.notMem_iff_infDist_pos hP_ne).mp hyP
  exact hy_pos.trans_le (Metric.le_fillDistance_of_mem (isBounded_closedInterior t) hy_mem)

private lemma affineIndependent_of_three_dist_eq
    {x p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (h₁₂ : p₁ ≠ p₂) (h₂₃ : p₂ ≠ p₃) (h₁₃ : p₁ ≠ p₃)
    (hd₁₂ : dist x p₁ = dist x p₂) (hd₁₃ : dist x p₁ = dist x p₃) :
    AffineIndependent ℝ ![p₁, p₂, p₃] := by
  rw [affineIndependent_fin_three_iff_linearIndependent_vsub]
  by_contra hnot
  obtain ⟨c, hc_eq, hc_ne⟩ := Fintype.not_linearIndependent_iff.mp hnot
  rw [Fin.sum_univ_two] at hc_eq
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, vsub_eq_sub] at hc_eq
  have hc1_ne : c 1 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hc_eq
    have hc0_ne : c 0 ≠ 0 := by
      intro h00
      obtain ⟨i, hi⟩ := hc_ne
      fin_cases i
      · exact hi h00
      · exact hi h0
    have hv : p₂ - p₁ = 0 := (smul_eq_zero.mp hc_eq).resolve_left hc0_ne
    exact h₁₂ (sub_eq_zero.mp hv).symm
  let s : ℝ := -(c 0 / c 1)
  have hp3 : p₃ - p₁ = s • (p₂ - p₁) := by
    have h1 : c 1 • (p₃ - p₁) = -(c 0 • (p₂ - p₁)) := eq_neg_of_add_eq_zero_right hc_eq
    have h2 : (c 1)⁻¹ • (c 1 • (p₃ - p₁)) = (c 1)⁻¹ • (-(c 0 • (p₂ - p₁))) :=
      congrArg (fun v ↦ (c 1)⁻¹ • v) h1
    rw [smul_smul, inv_mul_cancel₀ hc1_ne, one_smul, smul_neg, smul_smul] at h2
    simpa [s, neg_div, div_eq_inv_mul] using h2
  let u : EuclideanSpace ℝ (Fin 2) := p₁ - x
  let v : EuclideanSpace ℝ (Fin 2) := p₂ - p₁
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have h2 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 := by
    have hu2 : p₂ - x = u + v := by dsimp only [u, v]; abel
    rw [← hu2, ← dist_eq_norm p₂ x, ← dist_eq_norm p₁ x, dist_comm p₂ x, dist_comm p₁ x, hd₁₂]
  have h3 : ‖u + s • v‖ ^ 2 = ‖u‖ ^ 2 := by
    have hu3 : p₃ - x = u + s • v := by rw [← hp3]; dsimp only [u]; abel
    rw [← hu3, ← dist_eq_norm p₃ x, ← dist_eq_norm p₁ x, dist_comm p₃ x, dist_comm p₁ x, hd₁₃]
  rw [norm_add_sq_real] at h2 h3
  have huv : 2 * ⟪u, v⟫_ℝ = -‖v‖ ^ 2 := by linarith
  have hquad : s * (s - 1) * ‖v‖ ^ 2 = 0 := by
    have h3' : ‖u‖ ^ 2 + s * (2 * ⟪u, v⟫_ℝ) + s ^ 2 * ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
      have hinner : ⟪u, s • v⟫_ℝ = s * ⟪u, v⟫_ℝ := real_inner_smul_right u v s
      rw [hinner, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h3
      linarith
    rw [huv] at h3'
    linarith
  have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
  rcases mul_eq_zero.mp (mul_eq_zero.mp hquad |>.resolve_right hvn) with hs0 | hs1
  · rw [hs0, zero_smul] at hp3
    exact h₁₃ (sub_eq_zero.mp hp3).symm
  · have hs1' : s = 1 := sub_eq_zero.mp hs1
    rw [hs1', one_smul] at hp3
    exact h₂₃ (sub_left_inj.mp hp3).symm

/-- **Lemma 2.8 (`lem:circle_center`, classification)**: any center of a largest empty disk for
a nonempty finite site set `P` in `t.closedInterior` is a Voronoi vertex, a Voronoi boundary
intersection, or a vertex of `t`. -/
theorem largestEmptyDiskCenter_classification
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP_fin : P.Finite) (hP_ne : P.Nonempty)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : IsLargestEmptyDiskCenter P t.closedInterior x) :
    x ∈ vgCandidates t P ∨ x ∈ triangleVertexSet t := by
  classical
  have hP_closed : IsClosed P := hP_fin.isClosed
  obtain ⟨hx_mem, hx_eq⟩ := isLargestEmptyDiskCenter_iff.mp hx
  set r : ℝ := Metric.infDist x P
  have hr_eq_fill : r = Metric.fillDistance P t.closedInterior := by
    rw [fillDistance_eq_maxEmptyRadius hP_closed hP_ne, ← hx_eq,
      emptyRadius_eq_infDist hP_closed hP_ne]
  have hr_pos : 0 < r := hr_eq_fill ▸ fillDistance_pos_of_finite t hP_fin hP_ne
  have hmax : ∀ y ∈ t.closedInterior, Metric.infDist y P ≤ r := by
    intro y hy
    rw [hr_eq_fill]
    exact Metric.le_fillDistance_of_mem (isBounded_closedInterior t) hy
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {p ∈ P | dist x p = r}
  have hS_ne : S.Nonempty := by
    obtain ⟨p₀, hp₀P, hp₀⟩ := hP_fin.isCompact.exists_infDist_eq_dist hP_ne x
    exact ⟨p₀, hp₀P, hp₀.symm⟩
  let T : Set (EuclideanSpace ℝ (Fin 2)) := P \ S
  have hT_fin : T.Finite := hP_fin.sdiff
  let δ : ℝ := if T.Nonempty then (Metric.infDist x T - r) / 2 else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hT
    · obtain ⟨q₀, hq₀T, hq₀⟩ := hT_fin.isCompact.exists_infDist_eq_dist hT x
      have hr_le : r ≤ dist x q₀ := Metric.infDist_le_dist_of_mem hq₀T.1
      have hne_r : dist x q₀ ≠ r := fun heq ↦ hq₀T.2 ⟨hq₀T.1, heq⟩
      rw [hq₀]
      linarith [lt_of_le_of_ne hr_le hne_r.symm]
    · norm_num
  have hT_far : ∀ y : EuclideanSpace ℝ (Fin 2), dist y x < δ →
      ∀ q ∈ P, q ∉ S → r < dist y q := by
    intro y hyx q hqP hqS
    have hqT : q ∈ T := ⟨hqP, hqS⟩
    have hT_ne : T.Nonempty := ⟨q, hqT⟩
    have hδ_eq : δ = (Metric.infDist x T - r) / 2 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hT_ne h
    have hinf_le : Metric.infDist x T ≤ dist x q := Metric.infDist_le_dist_of_mem hqT
    have htri : dist x q ≤ dist x y + dist y q := dist_triangle x y q
    rw [dist_comm x y] at htri
    linarith [hδ_eq]
  obtain ⟨p₁, hp₁S⟩ := hS_ne
  by_cases h1 : ∀ p ∈ S, p = p₁
  · right
    by_contra hxV
    by_cases hx_int : x ∈ interior t.closedInterior
    · obtain ⟨η, hη_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx_int)
      let ε : ℝ := min (η / (2 * r)) (δ / (2 * r))
      have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
      let y : EuclideanSpace ℝ (Fin 2) := x + ε • (x - p₁)
      have hyx_norm : dist y x = ε * r := by
        rw [dist_eq_norm, show y - x = ε • (x - p₁) by dsimp only [y]; abel,
          norm_smul, Real.norm_of_nonneg hε_pos.le, ← dist_eq_norm, hp₁S.2]
      have hy_ball : y ∈ Metric.ball x η := by
        rw [Metric.mem_ball, hyx_norm]
        calc ε * r ≤ (η / (2 * r)) * r :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hr_pos.le
          _ = η / 2 := by field_simp [hr_pos.ne']
          _ < η := half_lt_self hη_pos
      have hyx_lt : dist y x < δ := by
        rw [hyx_norm]
        calc ε * r ≤ (δ / (2 * r)) * r :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hr_pos.le
          _ = δ / 2 := by field_simp [hr_pos.ne']
          _ < δ := half_lt_self hδ_pos
      have hyp₁ : r < dist y p₁ := by
        have hy_sub : y - p₁ = (1 + ε) • (x - p₁) := by dsimp only [y]; module
        rw [dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg (by linarith),
          ← dist_eq_norm, hp₁S.2]
        nlinarith
      have hy_mem : y ∈ t.closedInterior := interior_subset (hball hy_ball)
      obtain ⟨q, hqP, hq_inf⟩ := hP_fin.isCompact.exists_infDist_eq_dist hP_ne y
      have hq_gt : r < dist y q := by
        by_cases hqS : q ∈ S
        · rwa [h1 q hqS]
        · exact hT_far y hyx_lt q hqP hqS
      linarith [hmax y hy_mem, hq_inf]
    · have hx_front : x ∈ frontier t.closedInterior := by
        rw [frontier, (isClosed_closedInterior t).closure_eq]
        exact ⟨hx_mem, hx_int⟩
      rw [frontier_closedInterior_eq_boundary, Polygon.mem_boundary_iff] at hx_front
      obtain ⟨i, s, hsI, hs_eq⟩ := hx_front
      have hs0 : s ≠ 0 := by
        rintro rfl
        rw [Polygon.edgePath, AffineMap.lineMap_apply_zero] at hs_eq
        exact hxV (mem_triangleVertexSet_iff.mpr ⟨i, by simpa using hs_eq⟩)
      have hs1 : s ≠ 1 := by
        rintro rfl
        rw [Polygon.edgePath, AffineMap.lineMap_apply_one] at hs_eq
        exact hxV (mem_triangleVertexSet_iff.mpr ⟨finRotate 3 i, by simpa using hs_eq⟩)
      have hs_pos : 0 < s := lt_of_le_of_ne hsI.1 hs0.symm
      have hs_lt1 : s < 1 := lt_of_le_of_ne hsI.2 hs1
      let e : EuclideanSpace ℝ (Fin 2) := t.toPolygon.edgeVec i
      have he_ne : e ≠ 0 := by
        dsimp only [e]
        rw [Polygon.edgeVec_def, vsub_ne_zero]
        exact t.independent.injective.ne (by fin_cases i <;> decide)
      have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he_ne
      let σ : ℝ := if 0 ≤ ⟪x - p₁, e⟫_ℝ then 1 else -1
      have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
      have hσ_inner : 0 ≤ ⟪x - p₁, σ • e⟫_ℝ := by
        rw [real_inner_smul_right]
        dsimp only [σ]
        split_ifs with h
        · linarith
        · nlinarith [not_le.mp h]
      let ε : ℝ := min (min s (1 - s)) (δ / (2 * ‖e‖))
      have hε_pos : 0 < ε := lt_min (lt_min hs_pos (sub_pos.mpr hs_lt1)) (by positivity)
      let y : EuclideanSpace ℝ (Fin 2) := t.toPolygon.edgePath ℝ i (s + ε * σ)
      have hs'_mem : s + ε * σ ∈ Set.Icc (0 : ℝ) 1 := by
        have hε_bnd : ε ≤ min s (1 - s) := min_le_left _ _
        have hε_s : ε ≤ s := hε_bnd.trans (min_le_left _ _)
        have hε_1s : ε ≤ 1 - s := hε_bnd.trans (min_le_right _ _)
        have hσ_le : ε * σ ≤ ε := by
          dsimp only [σ]; split_ifs <;> linarith
        have hσ_ge : -ε ≤ ε * σ := by
          dsimp only [σ]; split_ifs <;> linarith
        exact ⟨by linarith, by linarith⟩
      have hy_mem : y ∈ t.closedInterior := by
        rw [← t.toPolygon_hull_eq_closedInterior]
        exact t.toPolygon.edgeSet_subset_hull ℝ i (t.toPolygon.edgePath_mem_edgeSet i hs'_mem)
      have hyx_sub : y - x = (ε * σ) • e := by
        dsimp only [y, e]
        rw [Polygon.edgeVec_def, t.toPolygon.edgePath_add i s (ε * σ), hs_eq, vadd_eq_add]
        abel
      have hyx_lt : dist y x < δ := by
        rw [dist_eq_norm, hyx_sub, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_pos hε_pos, hσ_abs, mul_one]
        calc ε * ‖e‖ ≤ (δ / (2 * ‖e‖)) * ‖e‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) he_pos.le
          _ = δ / 2 := by field_simp [he_pos.ne']
          _ < δ := half_lt_self hδ_pos
      have hyp₁ : r < dist y p₁ := by
        have hyp₁_sq : r ^ 2 < dist y p₁ ^ 2 := by
          have hy_sub : y - p₁ = (x - p₁) + ε • (σ • e) := by
            rw [show y - p₁ = (x - p₁) + (y - x) by abel, hyx_sub, smul_smul]
          rw [dist_eq_norm, hy_sub, norm_add_sq_real, ← dist_eq_norm, hp₁S.2,
            norm_smul, norm_smul, Real.norm_of_nonneg hε_pos.le, Real.norm_eq_abs,
            hσ_abs, one_mul, mul_pow]
          have hpos_term : 0 < ε ^ 2 * ‖e‖ ^ 2 := by positivity
          have hin : ⟪x - p₁, ε • (σ • e)⟫_ℝ = ε * ⟪x - p₁, σ • e⟫_ℝ :=
            real_inner_smul_right _ _ _
          linarith [mul_nonneg (by positivity : 0 ≤ 2 * ε) hσ_inner]
        nlinarith [dist_nonneg (x := y) (y := p₁)]
      obtain ⟨q, hqP, hq_inf⟩ := hP_fin.isCompact.exists_infDist_eq_dist hP_ne y
      have hq_gt : r < dist y q := by
        by_cases hqS : q ∈ S
        · rwa [h1 q hqS]
        · exact hT_far y hyx_lt q hqP hqS
      linarith [hmax y hy_mem, hq_inf]
  · push Not at h1
    obtain ⟨p₂, hp₂S, hp₂₁⟩ := h1
    by_cases h2 : ∀ p ∈ S, p = p₁ ∨ p = p₂
    · left
      by_cases hx_front : x ∈ frontier t.closedInterior
      · exact ⟨hx_mem, Or.inr ⟨hx_front, p₁, hp₁S.1, p₂, hp₂S.1, hp₂₁.symm,
          (Metric.mem_voronoiCell_iff_dist_eq_infDist hp₁S.1).mpr hp₁S.2,
          (Metric.mem_voronoiCell_iff_dist_eq_infDist hp₂S.1).mpr hp₂S.2⟩⟩
      · exfalso
        have hx_int : x ∈ interior t.closedInterior := by
          by_contra hx_nint
          apply hx_front
          rw [frontier, (isClosed_closedInterior t).closure_eq]
          exact ⟨hx_mem, hx_nint⟩
        obtain ⟨η, hη_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx_int)
        let m : EuclideanSpace ℝ (Fin 2) := midpoint ℝ p₁ p₂
        let w : EuclideanSpace ℝ (Fin 2) :=
          if x = m then stdPlaneOrientation.rightAngleRotation (p₂ - p₁) else x - m
        have hxm_inner : ⟪x - m, p₂ - p₁⟫_ℝ = 0 := by
          have hm1 : x - p₁ = (x - m) + (1 / 2 : ℝ) • (p₂ - p₁) := by
            dsimp only [m]
            rw [midpoint_eq_smul_add, invOf_eq_inv]
            module
          have hm2 : x - p₂ = (x - m) - (1 / 2 : ℝ) • (p₂ - p₁) := by
            dsimp only [m]
            rw [midpoint_eq_smul_add, invOf_eq_inv]
            module
          have hsq : ‖x - p₁‖ ^ 2 = ‖x - p₂‖ ^ 2 := by
            rw [← dist_eq_norm, ← dist_eq_norm, hp₁S.2, hp₂S.2]
          rw [hm1, hm2, norm_add_sq_real (x - m) ((1 / 2 : ℝ) • (p₂ - p₁)),
            norm_sub_sq_real (x - m) ((1 / 2 : ℝ) • (p₂ - p₁)), real_inner_smul_right] at hsq
          linarith
        have hw_ne : w ≠ 0 := by
          dsimp only [w]
          split_ifs with hxm
          · rw [ne_eq, LinearIsometryEquiv.map_eq_zero_iff]
            exact sub_ne_zero.mpr hp₂₁
          · exact sub_ne_zero.mpr hxm
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        have hw_orth : ⟪p₂ - p₁, w⟫_ℝ = 0 := by
          rw [real_inner_comm]
          dsimp only [w]
          split_ifs
          · exact stdPlaneOrientation.inner_rightAngleRotation_self (p₂ - p₁)
          · exact hxm_inner
        have hw_inner : 0 ≤ ⟪x - m, w⟫_ℝ := by
          dsimp only [w]
          split_ifs with hxm
          · simp [hxm]
          · exact real_inner_self_nonneg
        let ε : ℝ := min (η / (2 * ‖w‖)) (δ / (2 * ‖w‖))
        have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
        let y : EuclideanSpace ℝ (Fin 2) := x + ε • w
        have hyx_norm : dist y x = ε * ‖w‖ := by
          rw [dist_eq_norm, show y - x = ε • w by dsimp only [y]; abel,
            norm_smul, Real.norm_of_nonneg hε_pos.le]
        have hy_ball : y ∈ Metric.ball x η := by
          rw [Metric.mem_ball, hyx_norm]
          calc ε * ‖w‖ ≤ (η / (2 * ‖w‖)) * ‖w‖ :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) hw_pos.le
            _ = η / 2 := by field_simp [hw_pos.ne']
            _ < η := half_lt_self hη_pos
        have hyx_lt : dist y x < δ := by
          rw [hyx_norm]
          calc ε * ‖w‖ ≤ (δ / (2 * ‖w‖)) * ‖w‖ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hw_pos.le
            _ = δ / 2 := by field_simp [hw_pos.ne']
            _ < δ := half_lt_self hδ_pos
        have hm1 : x - p₁ = (x - m) + (1 / 2 : ℝ) • (p₂ - p₁) := by
          dsimp only [m]; rw [midpoint_eq_smul_add, invOf_eq_inv]; module
        have hm2 : x - p₂ = (x - m) - (1 / 2 : ℝ) • (p₂ - p₁) := by
          dsimp only [m]; rw [midpoint_eq_smul_add, invOf_eq_inv]; module
        have hxp₁_w : 0 ≤ ⟪x - p₁, w⟫_ℝ := by
          rw [hm1, inner_add_left, real_inner_smul_left, hw_orth]
          linarith
        have hxp₂_w : 0 ≤ ⟪x - p₂, w⟫_ℝ := by
          rw [hm2, inner_sub_left, real_inner_smul_left, hw_orth]
          linarith
        have hyp₁ : r < dist y p₁ := by
          have hsq : r ^ 2 < dist y p₁ ^ 2 := by
            rw [dist_eq_norm, show y - p₁ = (x - p₁) + ε • w by dsimp only [y]; abel,
              norm_add_sq_real, ← dist_eq_norm, hp₁S.2, real_inner_smul_right, norm_smul,
              Real.norm_of_nonneg hε_pos.le, mul_pow]
            have hw2 : 0 < ε ^ 2 * ‖w‖ ^ 2 := by positivity
            linarith [mul_nonneg (by positivity : 0 ≤ 2 * ε) hxp₁_w]
          nlinarith [dist_nonneg (x := y) (y := p₁)]
        have hyp₂ : r < dist y p₂ := by
          have hsq : r ^ 2 < dist y p₂ ^ 2 := by
            rw [dist_eq_norm, show y - p₂ = (x - p₂) + ε • w by dsimp only [y]; abel,
              norm_add_sq_real, ← dist_eq_norm, hp₂S.2, real_inner_smul_right, norm_smul,
              Real.norm_of_nonneg hε_pos.le, mul_pow]
            have hw2 : 0 < ε ^ 2 * ‖w‖ ^ 2 := by positivity
            linarith [mul_nonneg (by positivity : 0 ≤ 2 * ε) hxp₂_w]
          nlinarith [dist_nonneg (x := y) (y := p₂)]
        have hy_mem : y ∈ t.closedInterior := interior_subset (hball hy_ball)
        obtain ⟨q, hqP, hq_inf⟩ := hP_fin.isCompact.exists_infDist_eq_dist hP_ne y
        have hq_gt : r < dist y q := by
          by_cases hqS : q ∈ S
          · rcases h2 q hqS with rfl | rfl
            · exact hyp₁
            · exact hyp₂
          · exact hT_far y hyx_lt q hqP hqS
        linarith [hmax y hy_mem, hq_inf]
    · push Not at h2
      obtain ⟨p₃, hp₃S, hp₃₁, hp₃₂⟩ := h2
      left
      refine ⟨hx_mem, Or.inl ⟨p₁, p₂, p₃, hp₁S.1, hp₂S.1, hp₃S.1, ?_,
        hp₁S.2, hp₂S.2, hp₃S.2⟩⟩
      exact affineIndependent_of_three_dist_eq hp₂₁.symm hp₃₂.symm hp₃₁.symm
        (hp₁S.2.trans hp₂S.2.symm) (hp₁S.2.trans hp₃S.2.symm)

private lemma inner_edgeVec_ne_zero_of_dist_eq
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP_sub : P ⊆ t.closedInterior)
    {i : Fin 3} {p₁ p₂ x : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hne : p₁ ≠ p₂)
    (hx : x ∈ t.toPolygon.edgeSet ℝ i) (hdist : dist x p₁ = dist x p₂) :
    ⟪t.toPolygon.edgeVec i, p₂ - p₁⟫_ℝ ≠ 0 := by
  intro hperp
  let o := posOrientation t
  let e := t.toPolygon.edgeVec i
  have he_ne : e ≠ 0 := by
    dsimp only [e]
    rw [Polygon.edgeVec_def, vsub_ne_zero]
    exact t.independent.injective.ne (by fin_cases i <;> decide)
  rw [Polygon.edgeSet_eq_image_edgePath] at hx
  obtain ⟨s, -, rfl⟩ := hx
  have hxe : t.toPolygon.edgePath ℝ i s - t.toPolygon i = s • e := by
    dsimp only [e]
    rw [Polygon.edgePath, AffineMap.lineMap_apply, vadd_eq_add, add_sub_cancel_right,
      Polygon.edgeVec_def, vsub_eq_sub]
  have ha_x : o.areaForm e (t.toPolygon.edgePath ℝ i s - t.toPolygon i) = 0 := by
    rw [hxe, map_smul, o.areaForm_apply_self, smul_zero]
  have ha1_nonneg : 0 ≤ o.areaForm e (p₁ - t.toPolygon.edgePath ℝ i s) := by
    have hp₁h : p₁ ∈ t.toPolygon.closedEdgeHalfPlane o i :=
      closedInterior_subset_closedEdgeHalfPlane t i (hP_sub hp₁)
    rw [Polygon.mem_closedEdgeHalfPlane_iff] at hp₁h
    have hsplit : p₁ - t.toPolygon i =
        (p₁ - t.toPolygon.edgePath ℝ i s) + (t.toPolygon.edgePath ℝ i s - t.toPolygon i) := by
      abel
    rw [vsub_eq_sub, hsplit, map_add, ha_x, add_zero] at hp₁h
    exact hp₁h
  have ha2_nonneg : 0 ≤ o.areaForm e (p₂ - t.toPolygon.edgePath ℝ i s) := by
    have hp₂h : p₂ ∈ t.toPolygon.closedEdgeHalfPlane o i :=
      closedInterior_subset_closedEdgeHalfPlane t i (hP_sub hp₂)
    rw [Polygon.mem_closedEdgeHalfPlane_iff] at hp₂h
    have hsplit : p₂ - t.toPolygon i =
        (p₂ - t.toPolygon.edgePath ℝ i s) + (t.toPolygon.edgePath ℝ i s - t.toPolygon i) := by
      abel
    rw [vsub_eq_sub, hsplit, map_add, ha_x, add_zero] at hp₂h
    exact hp₂h
  have hin_eq : ⟪e, p₁ - t.toPolygon.edgePath ℝ i s⟫_ℝ =
      ⟪e, p₂ - t.toPolygon.edgePath ℝ i s⟫_ℝ := by
    have hsub :
        p₂ - t.toPolygon.edgePath ℝ i s - (p₁ - t.toPolygon.edgePath ℝ i s) = p₂ - p₁ := by
      abel
    linarith [show ⟪e, p₂ - t.toPolygon.edgePath ℝ i s⟫_ℝ -
        ⟪e, p₁ - t.toPolygon.edgePath ℝ i s⟫_ℝ = 0 by
      rw [← inner_sub_right, hsub]; exact hperp]
  have hnorm_eq : ‖p₁ - t.toPolygon.edgePath ℝ i s‖ ^ 2 =
      ‖p₂ - t.toPolygon.edgePath ℝ i s‖ ^ 2 := by
    rw [← dist_eq_norm p₁ _, ← dist_eq_norm p₂ _, dist_comm p₁ _, dist_comm p₂ _, hdist]
  have hsq1 := o.inner_sq_add_areaForm_sq e (p₁ - t.toPolygon.edgePath ℝ i s)
  have hsq2 := o.inner_sq_add_areaForm_sq e (p₂ - t.toPolygon.edgePath ℝ i s)
  rw [hin_eq, hnorm_eq] at hsq1
  have ha_sq : o.areaForm e (p₁ - t.toPolygon.edgePath ℝ i s) ^ 2 =
      o.areaForm e (p₂ - t.toPolygon.edgePath ℝ i s) ^ 2 := by
    linarith
  have ha_eq : o.areaForm e (p₁ - t.toPolygon.edgePath ℝ i s) =
      o.areaForm e (p₂ - t.toPolygon.edgePath ℝ i s) :=
    (sq_eq_sq₀ ha1_nonneg ha2_nonneg).mp ha_sq
  have ha_diff : o.areaForm e (p₂ - p₁) = 0 := by
    rw [show p₂ - p₁ = (p₂ - t.toPolygon.edgePath ℝ i s) - (p₁ - t.toPolygon.edgePath ℝ i s) by
      abel, map_sub, ha_eq, sub_self]
  have htot := o.inner_sq_add_areaForm_sq e (p₂ - p₁)
  rw [hperp, ha_diff] at htot
  have he_sq : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he_ne)
  have hp_sq : ‖p₂ - p₁‖ ^ 2 = 0 := by
    have : ‖e‖ ^ 2 * ‖p₂ - p₁‖ ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left he_sq
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp_sq))).symm

/-- **Lemma 2.8 (`lem:circle_center`, finiteness)**: for any finite subset `P ⊆ t.closedInterior`,
the Voronoi-guided candidate set `vgCandidates t P` is finite. -/
theorem vgCandidates_finite
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP_fin : P.Finite) (hP_sub : P ⊆ t.closedInterior) :
    (vgCandidates t P).Finite := by
  have : Finite P := hP_fin.to_subtype
  let VIdx := {q : P × P × P // AffineIndependent ℝ ![q.1.1, q.2.1.1, q.2.2.1]}
  let VSet : Set (EuclideanSpace ℝ (Fin 2)) :=
    Set.range fun q : VIdx ↦
      (⟨![q.1.1.1, q.1.2.1.1, q.1.2.2.1], q.2⟩ :
        Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).circumcenter
  have hV_fin : VSet.Finite := Set.finite_range _
  let edgePair (i : Fin 3) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
      Set (EuclideanSpace ℝ (Fin 2)) :=
    {x ∈ t.toPolygon.edgeSet ℝ i | p₁ ≠ p₂ ∧ dist x p₁ = dist x p₂}
  have hedge_subsing (i : Fin 3) (p₁ : EuclideanSpace ℝ (Fin 2)) (hp₁ : p₁ ∈ P)
      (p₂ : EuclideanSpace ℝ (Fin 2)) (hp₂ : p₂ ∈ P) :
      (edgePair i p₁ p₂).Subsingleton := by
    intro x₁ hx₁ x₂ hx₂
    have hperp : ⟪t.toPolygon.edgeVec i, p₂ - p₁⟫_ℝ ≠ 0 :=
      inner_edgeVec_ne_zero_of_dist_eq t hP_sub hp₁ hp₂ hx₁.2.1 hx₁.1 hx₁.2.2
    have hx₁_edge := hx₁.1
    have hx₂_edge := hx₂.1
    rw [Polygon.edgeSet_eq_image_edgePath] at hx₁_edge hx₂_edge
    obtain ⟨s₁, -, rfl⟩ := hx₁_edge
    obtain ⟨s₂, -, rfl⟩ := hx₂_edge
    have hdiff_s : (s₁ - s₂) * ⟪t.toPolygon.edgeVec i, p₂ - p₁⟫_ℝ = 0 := by
      have hx12 : t.toPolygon.edgePath ℝ i s₁ - t.toPolygon.edgePath ℝ i s₂ =
          (s₁ - s₂) • t.toPolygon.edgeVec i := by
        have hadd := t.toPolygon.edgePath_add i s₂ (s₁ - s₂)
        rw [add_sub_cancel, vadd_eq_add, ← Polygon.edgeVec_def] at hadd
        rw [hadd, add_sub_cancel_right]
      have hsq1 : dist (t.toPolygon.edgePath ℝ i s₁) p₁ ^ 2 =
          dist (t.toPolygon.edgePath ℝ i s₁) p₂ ^ 2 := congrArg (· ^ 2) hx₁.2.2
      have hsq2 : dist (t.toPolygon.edgePath ℝ i s₂) p₁ ^ 2 =
          dist (t.toPolygon.edgePath ℝ i s₂) p₂ ^ 2 := congrArg (· ^ 2) hx₂.2.2
      have hd (y : EuclideanSpace ℝ (Fin 2)) (hy : dist y p₁ ^ 2 = dist y p₂ ^ 2) :
          2 * ⟪y, p₂ - p₁⟫_ℝ = ‖p₂‖ ^ 2 - ‖p₁‖ ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real] at hy
        rw [inner_sub_right]
        linarith
      have h1 := hd _ hsq1
      have h2 := hd _ hsq2
      have h3 : 2 * ⟪t.toPolygon.edgePath ℝ i s₁ - t.toPolygon.edgePath ℝ i s₂, p₂ - p₁⟫_ℝ =
          0 := by
        rw [inner_sub_left]; linarith
      rw [hx12, real_inner_smul_left] at h3
      linarith
    have hs_eq : s₁ = s₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff_s).resolve_right hperp)
    rw [hs_eq]
  let BSet : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ i : Fin 3, ⋃ p₁ ∈ P, ⋃ p₂ ∈ P, edgePair i p₁ p₂
  have hB_fin : BSet.Finite := by
    refine Set.finite_iUnion fun i ↦ hP_fin.biUnion fun p₁ hp₁ ↦ hP_fin.biUnion fun p₂ hp₂ ↦ ?_
    exact (hedge_subsing i p₁ hp₁ p₂ hp₂).finite
  refine (hV_fin.union hB_fin).subset fun x hx ↦ ?_
  rcases mem_vgCandidates_iff_or.mp hx with ⟨_, hxV | hxB⟩
  · left
    rcases hxV with ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hind, hd₁, hd₂, hd₃⟩
    let s : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![p₁, p₂, p₃], hind⟩
    have hspan : affineSpan ℝ (Set.range s.points) = ⊤ :=
      (hind.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
    have hcirc : x = s.circumcenter := by
      refine s.eq_circumcenter_of_dist_eq (by rw [hspan]; exact AffineSubspace.mem_top ℝ _ x)
        (r := Metric.infDist x P) ?_
      intro k
      rw [dist_comm]
      fin_cases k
      · exact hd₁
      · exact hd₂
      · exact hd₃
    exact ⟨⟨(⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, ⟨p₃, hp₃⟩), hind⟩, hcirc.symm⟩
  · right
    rcases hxB with ⟨hx_front, p₁, hp₁, p₂, hp₂, hne, hx_mem₁, hx_mem₂⟩
    rw [frontier_closedInterior_eq_boundary, Polygon.mem_boundary_iff] at hx_front
    obtain ⟨i, r, hr, rfl⟩ := hx_front
    have hd1 : dist (t.toPolygon.edgePath ℝ i r) p₁ =
        Metric.infDist (t.toPolygon.edgePath ℝ i r) P :=
      Metric.dist_eq_infDist_of_mem_voronoiCell hp₁ hx_mem₁
    have hd2 : dist (t.toPolygon.edgePath ℝ i r) p₂ =
        Metric.infDist (t.toPolygon.edgePath ℝ i r) P :=
      Metric.dist_eq_infDist_of_mem_voronoiCell hp₂ hx_mem₂
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨p₁, Set.mem_iUnion.mpr ⟨hp₁,
      Set.mem_iUnion.mpr ⟨p₂, Set.mem_iUnion.mpr ⟨hp₂,
        t.toPolygon.edgePath_mem_edgeSet i hr, hne, hd1.trans hd2.symm⟩⟩⟩⟩⟩

/-- **Lemma 2.8 (`lem:circle_center`, existence in `vgCandidates`)**: whenever `P` is a finite
point set containing the three vertices of `t`, there exists a largest empty disk center
belonging to `vgCandidates t P`. -/
theorem exists_largestEmptyDiskCenter_mem_vgCandidates
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP_fin : P.Finite)
    (hV_sub : triangleVertexSet t ⊆ P) :
    ∃ x ∈ vgCandidates t P, IsLargestEmptyDiskCenter P t.closedInterior x := by
  have hP_ne : P.Nonempty := ⟨t.points 0, hV_sub (mem_triangleVertexSet_iff.mpr ⟨0, rfl⟩)⟩
  have ht_comp : IsCompact t.closedInterior := by
    rw [← t.toPolygon_hull_eq_closedInterior]
    exact t.toPolygon.isCompact_hull
  have ht_ne : t.closedInterior.Nonempty :=
    ⟨t.points 0,
      triangleVertexSet_subset_closedInterior t (mem_triangleVertexSet_iff.mpr ⟨0, rfl⟩)⟩
  obtain ⟨x, -, hx⟩ := exists_isLargestEmptyDiskCenter ht_comp ht_ne hP_fin.isClosed hP_ne
  rcases largestEmptyDiskCenter_classification t hP_fin hP_ne hx with hx_cand | hx_vert
  · exact ⟨x, hx_cand, hx⟩
  · exfalso
    have hxP : x ∈ P := hV_sub hx_vert
    have h0 : Metric.infDist x P = 0 := Metric.infDist_zero_of_mem hxP
    obtain ⟨-, hx_eq⟩ := isLargestEmptyDiskCenter_iff.mp hx
    have hfill : Metric.fillDistance P t.closedInterior = 0 := by
      rw [fillDistance_eq_maxEmptyRadius hP_fin.isClosed hP_ne, ← hx_eq,
        emptyRadius_eq_infDist hP_fin.isClosed hP_ne, h0]
    exact (fillDistance_pos_of_finite t hP_fin hP_ne).ne' hfill

end VoronoiCandidates

/-! ### Initial three-vertex configuration: Lemma 2.9 and Corollary 2.10 -/

section InitialVertices

private lemma dist_convex_comb_three_le {p₁ p₂ p₃ q : EuclideanSpace ℝ (Fin 2)}
    {w₁ w₂ w₃ r : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hsum : w₁ + w₂ + w₃ = 1)
    (hd₁ : dist p₁ q ≤ r) (hd₂ : dist p₂ q ≤ r) (hd₃ : dist p₃ q ≤ r) :
    dist (w₁ • p₁ + w₂ • p₂ + w₃ • p₃) q ≤ r := by
  have hsub : w₁ • p₁ + w₂ • p₂ + w₃ • p₃ - q =
      w₁ • (p₁ - q) + w₂ • (p₂ - q) + w₃ • (p₃ - q) := by
    have hq : q = (w₁ + w₂ + w₃) • q := by rw [hsum, one_smul]
    nth_rw 1 [hq]
    module
  rw [dist_eq_norm, hsub]
  calc ‖w₁ • (p₁ - q) + w₂ • (p₂ - q) + w₃ • (p₃ - q)‖
      ≤ ‖w₁ • (p₁ - q) + w₂ • (p₂ - q)‖ + ‖w₃ • (p₃ - q)‖ := norm_add_le _ _
    _ ≤ ‖w₁ • (p₁ - q)‖ + ‖w₂ • (p₂ - q)‖ + ‖w₃ • (p₃ - q)‖ := by
        gcongr; exact norm_add_le _ _
    _ = w₁ * dist p₁ q + w₂ * dist p₂ q + w₃ * dist p₃ q := by
        simp only [norm_smul, Real.norm_of_nonneg hw₁, Real.norm_of_nonneg hw₂,
          Real.norm_of_nonneg hw₃, ← dist_eq_norm]
    _ ≤ w₁ * r + w₂ * r + w₃ * r := by gcongr
    _ = r := by linear_combination r * hsum

private lemma mem_closedInterior_iff_convex_comb_three
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ t.closedInterior) :
    ∃ u₀ u₁ u₂ : ℝ, 0 ≤ u₀ ∧ 0 ≤ u₁ ∧ 0 ≤ u₂ ∧ u₀ + u₁ + u₂ = 1 ∧
      x = u₀ • t.points 0 + u₁ • t.points 1 + u₂ • t.points 2 := by
  rw [Affine.Simplex.closedInterior, Affine.Simplex.setInterior, Set.mem_ofPred_eq] at hx
  obtain ⟨w, hw1, hwI, rfl⟩ := hx
  refine ⟨w 0, w 1, w 2, (hwI 0).1, (hwI 1).1, (hwI 2).1, ?_, ?_⟩
  · simpa [Fin.sum_univ_three, add_assoc] using hw1
  · rw [Finset.univ.affineCombination_eq_linear_combination t.points w hw1, Fin.sum_univ_three]

private lemma infDist_triangleVertexSet_eq_min
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist x (triangleVertexSet t) =
      min (dist x (t.points 0)) (min (dist x (t.points 1)) (dist x (t.points 2))) := by
  obtain ⟨p, hp, hinf⟩ :=
    (triangleVertexSet_finite t).isCompact.exists_infDist_eq_dist (triangleVertexSet_nonempty t) x
  have hle : min (dist x (t.points 0)) (min (dist x (t.points 1)) (dist x (t.points 2))) ≤
      Metric.infDist x (triangleVertexSet t) := by
    rw [hinf]
    rw [mem_triangleVertexSet_iff] at hp
    rcases hp with ⟨i, rfl⟩
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hge : Metric.infDist x (triangleVertexSet t) ≤
      min (dist x (t.points 0)) (min (dist x (t.points 1)) (dist x (t.points 2))) :=
    le_min (Metric.infDist_le_dist_of_mem (mem_triangleVertexSet_iff.mpr ⟨0, rfl⟩))
      (le_min (Metric.infDist_le_dist_of_mem (mem_triangleVertexSet_iff.mpr ⟨1, rfl⟩))
        (Metric.infDist_le_dist_of_mem (mem_triangleVertexSet_iff.mpr ⟨2, rfl⟩)))
  exact le_antisymm hge hle

private lemma circumcenter_dist_bound_of_mem_closedInterior
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ t.closedInterior) :
    Metric.infDist x (triangleVertexSet t) ≤ t.circumradius := by
  have hcov : x ∈ ⋃ p ∈ triangleVertexSet t, Metric.voronoiCell (triangleVertexSet t) p := by
    rw [Metric.iUnion_voronoiCell_of_finite (triangleVertexSet_finite t)
      (triangleVertexSet_nonempty t)]
    exact Set.mem_univ x
  simp only [Set.mem_iUnion, mem_triangleVertexSet_iff, Metric.mem_voronoiCell_iff] at hcov
  obtain ⟨p, ⟨i, rfl⟩, hvor⟩ := hcov
  rw [Affine.Simplex.closedInterior, Affine.Simplex.setInterior, Set.mem_ofPred_eq] at hx
  obtain ⟨w, hw1, hwI, rfl⟩ := hx
  let y : EuclideanSpace ℝ (Fin 2) := Finset.univ.affineCombination ℝ t.points w
  have hy_eq : y = ∑ j : Fin 3, w j • t.points j :=
    Finset.univ.affineCombination_eq_linear_combination t.points w hw1
  have hy_sub : y - t.points i = ∑ j : Fin 3, w j • (t.points j - t.points i) := by
    calc y - t.points i
        = (∑ j : Fin 3, w j • t.points j) - (∑ j : Fin 3, w j • t.points i) := by
            rw [hy_eq, ← Finset.sum_smul, hw1, one_smul]
      _ = ∑ j : Fin 3, (w j • t.points j - w j • t.points i) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ j : Fin 3, w j • (t.points j - t.points i) :=
            Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
  have hterm : ∀ j : Fin 3,
      0 ≤ ⟪t.circumcenter - y, t.points j - t.points i⟫_ℝ := by
    intro j
    have hvorj : dist y (t.points i) ≤ dist y (t.points j) := hvor (t.points j) ⟨j, rfl⟩
    have hO_eq : ‖t.circumcenter - t.points i‖ ^ 2 = ‖t.circumcenter - t.points j‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, t.dist_circumcenter_eq_circumradius' i,
        t.dist_circumcenter_eq_circumradius' j]
    have h2 : ‖y - t.points j‖ ^ 2 - ‖y - t.points i‖ ^ 2 =
        2 * ⟪t.circumcenter - y, t.points j - t.points i⟫_ℝ := by
      have hj : y - t.points j = (t.circumcenter - t.points j) - (t.circumcenter - y) := by abel
      have hi : y - t.points i = (t.circumcenter - t.points i) - (t.circumcenter - y) := by abel
      rw [hj, hi, norm_sub_sq_real (t.circumcenter - t.points j) (t.circumcenter - y),
        norm_sub_sq_real (t.circumcenter - t.points i) (t.circumcenter - y), hO_eq]
      have hdiff : ⟪t.circumcenter - t.points i, t.circumcenter - y⟫_ℝ -
          ⟪t.circumcenter - t.points j, t.circumcenter - y⟫_ℝ =
          ⟪t.circumcenter - y, t.points j - t.points i⟫_ℝ := by
        rw [← inner_sub_left,
          show (t.circumcenter - t.points i) - (t.circumcenter - t.points j) =
            t.points j - t.points i by abel,
          real_inner_comm]
      linarith
    have hsq : ‖y - t.points i‖ ^ 2 ≤ ‖y - t.points j‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact sq_le_sq₀ dist_nonneg dist_nonneg |>.mpr hvorj
    linarith
  have hinner_nonneg : 0 ≤ ⟪t.circumcenter - y, y - t.points i⟫_ℝ := by
    rw [hy_sub, inner_sum]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [real_inner_smul_right]
    exact mul_nonneg (hwI j).1 (hterm j)
  have hdist_sq : dist y (t.points i) ^ 2 ≤ t.circumradius ^ 2 := by
    have hsplit : t.circumcenter - t.points i = (t.circumcenter - y) + (y - t.points i) := by abel
    have hO : t.circumradius ^ 2 = ‖t.circumcenter - t.points i‖ ^ 2 := by
      rw [← dist_eq_norm, t.dist_circumcenter_eq_circumradius' i]
    rw [hO, hsplit, norm_add_sq_real, dist_eq_norm]
    have hnorm_sq : 0 ≤ ‖t.circumcenter - y‖ ^ 2 := sq_nonneg _
    linarith
  have hdist_le : dist y (t.points i) ≤ t.circumradius := by
    nlinarith [dist_nonneg (x := y) (y := t.points i), t.circumradius_nonneg]
  exact (Metric.infDist_le_dist_of_mem (mem_triangleVertexSet_iff.mpr ⟨i, rfl⟩)).trans hdist_le

private lemma obtuse_at_zero_of_ordered
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hb : dist (t.points 2) (t.points 0) ≤ dist (t.points 1) (t.points 2))
    (hc : dist (t.points 0) (t.points 1) ≤ dist (t.points 2) (t.points 0))
    (hobt : t.isObtuse) :
    Real.pi / 2 < ∠ (t.points 1) (t.points 0) (t.points 2) ∧
      ∠ (t.points 2) (t.points 1) (t.points 0) < Real.pi / 2 ∧
      ∠ (t.points 0) (t.points 2) (t.points 1) < Real.pi / 2 ∧
      dist (t.points 2) (t.points 0) ^ 2 + dist (t.points 0) (t.points 1) ^ 2 <
        dist (t.points 1) (t.points 2) ^ 2 := by
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  set a := dist B C
  set b := dist C A
  set c := dist A B
  have hb_pos : 0 < b := t.dist_points_pos (by decide)
  have hc_pos : 0 < c := t.dist_points_pos (by decide)
  have hAB : A ≠ B := t.independent.injective.ne (by decide)
  have hBC : B ≠ C := t.independent.injective.ne (by decide)
  have hCA : C ≠ A := t.independent.injective.ne (by decide)
  have hB_pos : 0 < ⟪C - B, A - B⟫_ℝ := by
    have h2 : 2 * ⟪C - B, A - B⟫_ℝ = a ^ 2 + c ^ 2 - b ^ 2 := by
      simpa [a, b, c, innerFactorB_apply, vsub_eq_sub, dist_comm] using two_mul_innerFactorB A B C
    nlinarith [sq_pos_of_pos hc_pos, sq_le_sq' (by linarith [dist_nonneg (x := C) (y := A)]) hb]
  have hC_pos : 0 < ⟪A - C, B - C⟫_ℝ := by
    have h2 : 2 * ⟪A - C, B - C⟫_ℝ = b ^ 2 + a ^ 2 - c ^ 2 := by
      simpa [a, b, c, innerFactorC_apply, vsub_eq_sub, dist_comm] using two_mul_innerFactorC A B C
    have hca : c ≤ a := hc.trans hb
    nlinarith [sq_pos_of_pos hb_pos, sq_le_sq' (by linarith [dist_nonneg (x := A) (y := B)]) hca]
  have hcos_pos_iff (p q s : EuclideanSpace ℝ (Fin 2)) (hpq : p ≠ q) (hsq : s ≠ q) :
      0 < ⟪p - q, s - q⟫_ℝ → ∠ p q s < Real.pi / 2 := by
    intro hin
    have hnorm : 0 < ‖p - q‖ * ‖s - q‖ :=
      mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq)) (norm_pos_iff.mpr (sub_ne_zero.mpr hsq))
    have hcos : 0 < Real.cos (∠ p q s) := by
      rw [EuclideanGeometry.angle, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm] at *
      exact pos_of_mul_pos_left hin hnorm.le
    by_contra! hge
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (angle_le_pi _ _ _) hge
    rw [Real.cos_pi_div_two] at hle
    linarith
  have hB_lt : ∠ C B A < Real.pi / 2 := hcos_pos_iff C B A hBC.symm hAB hB_pos
  have hC_lt : ∠ A C B < Real.pi / 2 := hcos_pos_iff A C B hCA.symm hBC hC_pos
  have hA_gt : Real.pi / 2 < ∠ B A C := by
    rcases (t.isObtuse_iff).mp hobt with ⟨i, j, k, hij, hjk, hik, hgt⟩
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hjk hik hgt
    all_goals try exact (hij rfl).elim
    all_goals try exact (hjk rfl).elim
    all_goals try exact (hik rfl).elim
    · exact absurd (by rwa [angle_comm] at hgt) (not_lt.mpr hB_lt.le)
    · exact absurd hgt (not_lt.mpr hC_lt.le)
    · exact hgt
    · exact absurd (by rwa [angle_comm] at hgt) (not_lt.mpr hC_lt.le)
    · rwa [angle_comm] at hgt
    · exact absurd hgt (not_lt.mpr hB_lt.le)
  have hA_neg : ⟪B - A, C - A⟫_ℝ < 0 := by
    have hcos : Real.cos (∠ B A C) < 0 := by
      have hlt := Real.strictAntiOn_cos
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ hA_gt
      rwa [Real.cos_pi_div_two] at hlt
    rw [EuclideanGeometry.angle] at hcos
    have hnorm : 0 < ‖B - A‖ * ‖C - A‖ :=
      mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hAB.symm))
        (norm_pos_iff.mpr (sub_ne_zero.mpr hCA))
    have hmul : ⟪B - A, C - A⟫_ℝ = Real.cos (InnerProductGeometry.angle (B - A) (C - A)) *
        (‖B - A‖ * ‖C - A‖) := by
      rw [InnerProductGeometry.cos_angle_mul_norm_mul_norm]
    rw [hmul]
    exact mul_neg_of_neg_of_pos hcos hnorm
  have h2A : 2 * ⟪B - A, C - A⟫_ℝ = c ^ 2 + b ^ 2 - a ^ 2 := by
    simpa [a, b, c, innerFactorA_apply, vsub_eq_sub, dist_comm] using two_mul_innerFactorA A B C
  exact ⟨hA_gt, hB_lt, hC_lt, by linarith⟩

/-- **Lemma 2.9 (`lem:initial`, separation radius)**: for any triangle `t` with side lengths
`a ≥ b ≥ c`, the separation radius of `triangleVertexSet t` is `c / 2`. -/
theorem initialVertices_separationRadius
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hb : dist (t.points 2) (t.points 0) ≤ dist (t.points 1) (t.points 2))
    (hc : dist (t.points 0) (t.points 1) ≤ dist (t.points 2) (t.points 0)) :
    Metric.separationRadius (triangleVertexSet t) = dist (t.points 0) (t.points 1) / 2 := by
  let S : Set ℝ :=
    (fun p : triangleVertexSet t × triangleVertexSet t ↦ dist p.1.1 p.2.1) ''
      {p : triangleVertexSet t × triangleVertexSet t | p.1 ≠ p.2}
  have hc_mem : dist (t.points 0) (t.points 1) ∈ S := by
    refine ⟨(⟨t.points 0, mem_triangleVertexSet_iff.mpr ⟨0, rfl⟩⟩,
      ⟨t.points 1, mem_triangleVertexSet_iff.mpr ⟨1, rfl⟩⟩), ?_, rfl⟩
    intro heq
    exact t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1) (congrArg Subtype.val heq)
  have hc_le : ∀ d ∈ S, dist (t.points 0) (t.points 1) ≤ d := by
    rintro _ ⟨⟨⟨_, hi⟩, ⟨_, hj⟩⟩, hij, rfl⟩
    dsimp only
    rw [mem_triangleVertexSet_iff] at hi hj
    rcases hi with ⟨i, rfl⟩
    rcases hj with ⟨j, rfl⟩
    have hij' : i ≠ j := fun h ↦ hij (by subst h; rfl)
    fin_cases i <;> fin_cases j
    all_goals try exact (hij' rfl).elim
    · exact le_rfl
    · exact hc.trans (le_of_eq (dist_comm _ _))
    · exact le_of_eq (dist_comm _ _)
    · exact hc.trans hb
    · exact hc
    · exact (hc.trans hb).trans (le_of_eq (dist_comm _ _))
  have hsInf : sInf S = dist (t.points 0) (t.points 1) :=
    le_antisymm (csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩ hc_mem)
      (le_csInf ⟨_, hc_mem⟩ hc_le)
  rw [Metric.separationRadius_def]
  change (1 / 2 : ℝ) * sInf S = _
  rw [hsInf]
  ring

/-- **Lemma 2.9 (`lem:initial`, covering radius)**: for any triangle `t` with side lengths
`a ≥ b ≥ c`, the covering radius `fillDistance (triangleVertexSet t) t.closedInterior` equals
`a * b ^ 2 / (a ^ 2 + b ^ 2 - c ^ 2)` when `t` is obtuse and `t.circumradius` otherwise. -/
theorem initialVertices_fillDistance
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hb : dist (t.points 2) (t.points 0) ≤ dist (t.points 1) (t.points 2))
    (hc : dist (t.points 0) (t.points 1) ≤ dist (t.points 2) (t.points 0)) :
    Metric.fillDistance (triangleVertexSet t) t.closedInterior =
      @ite ℝ t.isObtuse (Classical.propDecidable _)
        (dist (t.points 1) (t.points 2) * dist (t.points 2) (t.points 0) ^ 2 /
          (dist (t.points 1) (t.points 2) ^ 2 + dist (t.points 2) (t.points 0) ^ 2 -
            dist (t.points 0) (t.points 1) ^ 2))
        t.circumradius := by
  classical
  by_cases hobt : t.isObtuse
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hobt h]
    set A := t.points 0
    set B := t.points 1
    set C := t.points 2
    set a := dist B C
    set b := dist C A
    set c := dist A B
    have ha_pos : 0 < a := t.dist_points_pos (by decide)
    have hb_pos : 0 < b := t.dist_points_pos (by decide)
    have hc_pos : 0 < c := t.dist_points_pos (by decide)
    have hobt_ineq : b ^ 2 + c ^ 2 < a ^ 2 := (obtuse_at_zero_of_ordered hb hc hobt).2.2.2
    let Δ : ℝ := a ^ 2 + b ^ 2 - c ^ 2
    have hΔ_pos : 0 < Δ := by dsimp only [Δ]; nlinarith [sq_pos_of_pos hb_pos]
    let r₀ : ℝ := a * b ^ 2 / Δ
    have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
    let t₀ : ℝ := (a ^ 2 - c ^ 2) / Δ
    have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; exact div_pos (by nlinarith) hΔ_pos
    have h1t₀ : 1 - t₀ = b ^ 2 / Δ :=
      (one_sub_div hΔ_pos.ne').trans (by dsimp only [Δ]; ring)
    have h1t₀_pos : 0 < 1 - t₀ := by rw [h1t₀]; positivity
    let D : EuclideanSpace ℝ (Fin 2) := (1 - t₀) • B + t₀ • C
    have hD_mem : D ∈ t.closedInterior := by
      have hBC : D ∈ segment ℝ B C :=
        ⟨1 - t₀, t₀, h1t₀_pos.le, ht₀_pos.le, by ring, rfl⟩
      rw [← t.convexHull_eq_closedInterior]
      exact segment_subset_convexHull (Set.mem_range_self 1) (Set.mem_range_self 2) hBC
    have hDC : dist D C = r₀ := by
      have hsub : D - C = -(1 - t₀) • (C - B) := by dsimp only [D]; module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos h1t₀_pos, ← dist_eq_norm C B, dist_comm C B, h1t₀]
      dsimp only [r₀]
      ring
    have hDA : dist D A = r₀ := by
      have h2A : 2 * ⟪B - A, C - A⟫_ℝ = b ^ 2 + c ^ 2 - a ^ 2 := by
        have h := two_mul_innerFactorA A B C
        rw [innerFactorA_apply, vsub_eq_sub, vsub_eq_sub] at h
        change 2 * ⟪B - A, C - A⟫_ℝ = c ^ 2 + b ^ 2 - a ^ 2 at h
        linarith
      have hsq : dist D A ^ 2 = r₀ ^ 2 := by
        have hsub : D - A = (1 - t₀) • (B - A) + t₀ • (C - A) := by
          dsimp only [D]; module
        rw [dist_eq_norm, hsub, norm_add_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg h1t₀_pos.le, Real.norm_of_nonneg ht₀_pos.le,
          real_inner_smul_left, real_inner_smul_right,
          ← dist_eq_norm B A, ← dist_eq_norm C A, dist_comm B A]
        have heq1 : (1 - t₀) * dist A B = b ^ 2 * c / Δ := by
          rw [h1t₀]; dsimp only [c]; ring
        have heq2 : t₀ * dist C A = (a ^ 2 - c ^ 2) * b / Δ := by dsimp only [t₀, b]; ring
        rw [heq1, heq2, show 2 * ((1 - t₀) * (t₀ * ⟪B - A, C - A⟫_ℝ)) =
          (1 - t₀) * t₀ * (2 * ⟪B - A, C - A⟫_ℝ) by ring, h2A, h1t₀]
        have hΔ_ne : a ^ 2 + b ^ 2 - c ^ 2 ≠ 0 := hΔ_pos.ne'
        dsimp only [t₀, r₀, Δ]
        field_simp [hΔ_ne]
        ring
      exact (sq_eq_sq₀ dist_nonneg hr₀_pos.le).mp hsq
    have hDB : r₀ ≤ dist D B := by
      have hsub : D - B = t₀ • (C - B) := by dsimp only [D]; module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht₀_pos.le,
        ← dist_eq_norm C B, dist_comm C B]
      dsimp only [r₀, t₀]
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hΔ_pos]
      nlinarith
    have hD_inf : Metric.infDist D (triangleVertexSet t) = r₀ := by
      rw [infDist_triangleVertexSet_eq_min, hDA, hDC]
      change min r₀ (min (dist D B) r₀) = r₀
      rw [min_eq_right hDB, min_self]
    refine le_antisymm ?_ ?_
    · rw [Metric.fillDistance_le_iff
        ⟨A, triangleVertexSet_subset_closedInterior t (mem_triangleVertexSet_iff.mpr ⟨0, rfl⟩)⟩
        (isBounded_closedInterior t)]
      intro x hx
      obtain ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, rfl⟩ :=
        mem_closedInterior_iff_convex_comb_three hx
      have hb_half : b / 2 ≤ r₀ := by
        have htri : a ≤ b + c := by
          have h := dist_triangle B A C
          rw [dist_comm B A, dist_comm A C] at h
          change a ≤ c + b at h
          linarith
        have hsq : (a - b) ^ 2 ≤ c ^ 2 := by
          nlinarith [sq_nonneg (a - b)]
        dsimp only [r₀, Δ]
        rw [div_le_div_iff₀ (by norm_num) hΔ_pos]
        nlinarith
      have hc_half : c / 2 ≤ r₀ := (div_le_div_of_nonneg_right hc (by norm_num)).trans hb_half
      let s₀ : ℝ := c ^ 2 / (a ^ 2 - b ^ 2 + c ^ 2)
      let ΔQ : ℝ := a ^ 2 - b ^ 2 + c ^ 2
      have hΔQ_pos : 0 < ΔQ := by dsimp only [ΔQ]; nlinarith [sq_pos_of_pos hc_pos]
      have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
      have hs₀_lt : s₀ < t₀ := by
        dsimp only [s₀, t₀]
        rw [div_lt_div_iff₀ hΔQ_pos hΔ_pos]
        have hpoly : (a ^ 2 - c ^ 2) * ΔQ - c ^ 2 * Δ = a ^ 2 * (a ^ 2 - b ^ 2 - c ^ 2) := by
          dsimp only [Δ, ΔQ]; ring
        have hpos : 0 < a ^ 2 * (a ^ 2 - b ^ 2 - c ^ 2) :=
          mul_pos (sq_pos_of_pos ha_pos) (by linarith)
        linarith
      let Q : EuclideanSpace ℝ (Fin 2) := (1 - s₀) • B + s₀ • C
      have hQB : dist Q B = a * c ^ 2 / ΔQ := by
        have hsub : Q - B = s₀ • (C - B) := by dsimp only [Q]; module
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hs₀_pos.le,
          ← dist_eq_norm C B, dist_comm C B]
        dsimp only [s₀, ΔQ]
        ring
      have hQA : dist Q A = dist Q B := by
        have h2B : 2 * ⟪C - B, A - B⟫_ℝ = a ^ 2 + c ^ 2 - b ^ 2 := by
          simpa [a, b, c, innerFactorB_apply, vsub_eq_sub, dist_comm] using
            two_mul_innerFactorB A B C
        have hsq : dist Q A ^ 2 = dist Q B ^ 2 := by
          have hsub : Q - A = (B - A) + s₀ • (C - B) := by dsimp only [Q]; module
          rw [dist_eq_norm, hsub, norm_add_sq_real, norm_smul,
            Real.norm_of_nonneg hs₀_pos.le, real_inner_smul_right,
            real_inner_comm (C - B) (B - A), ← dist_eq_norm B A, dist_comm B A,
            ← dist_eq_norm C B, dist_comm C B, hQB]
          have hcross : 2 * (s₀ * ⟪C - B, B - A⟫_ℝ) = -s₀ * (2 * ⟪C - B, A - B⟫_ℝ) := by
            rw [show B - A = -(A - B) by abel, inner_neg_right]; ring
          rw [hcross, h2B]
          have hΔQ_ne : a ^ 2 - b ^ 2 + c ^ 2 ≠ 0 := hΔQ_pos.ne'
          dsimp only [s₀, ΔQ]
          field_simp [hΔQ_ne]
          ring
        exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
      have hQB_le : dist Q B ≤ r₀ := by
        rw [hQB]
        dsimp only [r₀]
        rw [div_le_div_iff₀ hΔQ_pos hΔ_pos]
        have hdiff : a * b ^ 2 * ΔQ - a * c ^ 2 * Δ =
            a * (b ^ 2 - c ^ 2) * (a ^ 2 - b ^ 2 - c ^ 2) := by
          dsimp only [Δ, ΔQ]; ring
        have hbc2 : 0 ≤ b ^ 2 - c ^ 2 := by
          nlinarith [sq_le_sq' (by linarith [dist_nonneg (x := A) (y := B)]) hc]
        have hnonneg : 0 ≤ a * (b ^ 2 - c ^ 2) * (a ^ 2 - b ^ 2 - c ^ 2) :=
          mul_nonneg (mul_nonneg ha_pos.le hbc2) (by linarith)
        linarith
      have hQA_le : dist Q A ≤ r₀ := hQA ▸ hQB_le
      let M_AC : EuclideanSpace ℝ (Fin 2) := midpoint ℝ A C
      have hnorm2 : ‖(2 : ℝ)‖ = 2 := Real.norm_of_nonneg (by norm_num)
      have hMAC_A : dist M_AC A = b / 2 := by
        rw [dist_midpoint_left, hnorm2, dist_comm A C]; dsimp only [b]; ring
      have hMAC_C : dist M_AC C = b / 2 := by
        rw [dist_midpoint_right, hnorm2, dist_comm A C]; dsimp only [b]; ring
      let M_AB : EuclideanSpace ℝ (Fin 2) := midpoint ℝ A B
      have hMAB_A : dist M_AB A = c / 2 := by
        rw [dist_midpoint_left, hnorm2]; dsimp only [c]; ring
      have hMAB_B : dist M_AB B = c / 2 := by
        rw [dist_midpoint_right, hnorm2]; dsimp only [c]; ring
      rw [infDist_triangleVertexSet_eq_min]
      change min (dist (u₀ • A + u₁ • B + u₂ • C) A)
          (min (dist (u₀ • A + u₁ • B + u₂ • C) B) (dist (u₀ • A + u₁ • B + u₂ • C) C)) ≤ r₀
      by_cases hsplit1 : t₀ * u₁ ≤ (1 - t₀) * u₂
      · let wA : ℝ := u₀
        let wD : ℝ := u₁ / (1 - t₀)
        let wC : ℝ := u₂ - (t₀ / (1 - t₀)) * u₁
        have hwD : 0 ≤ wD := div_nonneg hu₁ h1t₀_pos.le
        have hwC : 0 ≤ wC := by
          dsimp only [wC]
          rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ h1t₀_pos]
          linarith
        have hwsum : wA + wD + wC = 1 := by
          dsimp only [wA, wD, wC]; field_simp [h1t₀_pos.ne']
          linear_combination (1 - t₀) * husum
        have hx_ADC : u₀ • A + u₁ • B + u₂ • C = wA • A + wD • D + wC • C := by
          ext k
          simp only [D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, wA, wD, wC]
          field_simp [h1t₀_pos.ne']
          ring
        rw [hx_ADC]
        by_cases hAC : wC ≤ wA
        · have hx_rep : wA • A + wD • D + wC • C =
              (wA - wC) • A + (2 * wC) • M_AC + wD • D := by
            ext k
            simp only [M_AC, midpoint_eq_smul_add, invOf_eq_inv, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul]
            ring
          rw [hx_rep]
          refine (min_le_left _ _).trans (dist_convex_comb_three_le (sub_nonneg.mpr hAC)
            (mul_nonneg (by norm_num) hwC) hwD (by linarith) (by simp [hr₀_pos.le])
            (hMAC_A ▸ hb_half) hDA.le)
        · have hAC' : wA ≤ wC := le_of_not_ge hAC
          have hx_rep : wA • A + wD • D + wC • C =
              (wC - wA) • C + (2 * wA) • M_AC + wD • D := by
            ext k
            simp only [M_AC, midpoint_eq_smul_add, invOf_eq_inv, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul]
            ring
          rw [hx_rep]
          refine (min_le_right _ _).trans ((min_le_right _ _).trans
            (dist_convex_comb_three_le (sub_nonneg.mpr hAC') (mul_nonneg (by norm_num) hu₀)
              hwD (by linarith) (by simp [hr₀_pos.le]) (hMAC_C ▸ hb_half) hDC.le))
      · have hsplit1' : (1 - t₀) * u₂ ≤ t₀ * u₁ := le_of_not_ge hsplit1
        let vA : ℝ := u₀
        let vB : ℝ := u₁ - ((1 - t₀) / t₀) * u₂
        let vD : ℝ := u₂ / t₀
        have hvB : 0 ≤ vB := by
          dsimp only [vB]
          rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ ht₀_pos]
          linarith
        have hvD : 0 ≤ vD := div_nonneg hu₂ ht₀_pos.le
        have hvsum : vA + vB + vD = 1 := by
          dsimp only [vA, vB, vD]; field_simp [ht₀_pos.ne']
          linear_combination t₀ * husum
        have hx_ABD : u₀ • A + u₁ • B + u₂ • C = vA • A + vB • B + vD • D := by
          ext k
          simp only [D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vA, vB, vD]
          field_simp [ht₀_pos.ne']
          ring
        rw [hx_ABD]
        let α : ℝ := s₀ / t₀
        have hα_pos : 0 < α := div_pos hs₀_pos ht₀_pos
        have hα_lt1 : α < 1 := (div_lt_one ht₀_pos).mpr hs₀_lt
        have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
        have hQ_BD : Q = (1 - α) • B + α • D := by
          ext k
          simp only [Q, D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α]
          field_simp [ht₀_pos.ne']
          ring
        by_cases hsplit2 : (1 - α) * vD ≤ α * vB
        · let yA : ℝ := vA
          let yB : ℝ := vB - ((1 - α) / α) * vD
          let yQ : ℝ := vD / α
          have hyB : 0 ≤ yB := by
            dsimp only [yB]
            rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hα_pos]
            linarith
          have hyQ : 0 ≤ yQ := div_nonneg hvD hα_pos.le
          have hysum : yA + yB + yQ = 1 := by
            dsimp only [yA, yB, yQ]; field_simp [hα_pos.ne']
            linear_combination α * hvsum
          have hx_ABQ : vA • A + vB • B + vD • D = yA • A + yB • B + yQ • Q := by
            ext k
            simp only [hQ_BD, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, yA, yB, yQ]
            field_simp [hα_pos.ne']
            ring
          rw [hx_ABQ]
          by_cases hAB : yB ≤ yA
          · have hx_rep : yA • A + yB • B + yQ • Q =
                (yA - yB) • A + (2 * yB) • M_AB + yQ • Q := by
              ext k
              simp only [M_AB, midpoint_eq_smul_add, invOf_eq_inv, PiLp.add_apply,
                PiLp.smul_apply, smul_eq_mul]
              ring
            rw [hx_rep]
            refine (min_le_left _ _).trans (dist_convex_comb_three_le (sub_nonneg.mpr hAB)
              (mul_nonneg (by norm_num) hyB) hyQ (by linarith) (by simp [hr₀_pos.le])
              (hMAB_A ▸ hc_half) hQA_le)
          · have hAB' : yA ≤ yB := le_of_not_ge hAB
            have hx_rep : yA • A + yB • B + yQ • Q =
                (yB - yA) • B + (2 * yA) • M_AB + yQ • Q := by
              ext k
              simp only [M_AB, midpoint_eq_smul_add, invOf_eq_inv, PiLp.add_apply,
                PiLp.smul_apply, smul_eq_mul]
              ring
            rw [hx_rep]
            refine (min_le_right _ _).trans ((min_le_left _ _).trans
              (dist_convex_comb_three_le (sub_nonneg.mpr hAB') (mul_nonneg (by norm_num) hu₀)
                hyQ (by linarith) (by simp [hr₀_pos.le]) (hMAB_B ▸ hc_half) hQB_le))
        · have hsplit2' : α * vB ≤ (1 - α) * vD := le_of_not_ge hsplit2
          let zA : ℝ := vA
          let zQ : ℝ := vB / (1 - α)
          let zD : ℝ := vD - (α / (1 - α)) * vB
          have hzQ : 0 ≤ zQ := div_nonneg hvB h1α_pos.le
          have hzD : 0 ≤ zD := by
            dsimp only [zD]
            rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ h1α_pos]
            linarith
          have hzsum : zA + zQ + zD = 1 := by
            dsimp only [zA, zQ, zD]; field_simp [h1α_pos.ne']
            linear_combination (1 - α) * hvsum
          have hx_AQD : vA • A + vB • B + vD • D = zA • A + zQ • Q + zD • D := by
            ext k
            simp only [hQ_BD, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zA, zQ, zD]
            field_simp [h1α_pos.ne']
            ring
          rw [hx_AQD]
          refine (min_le_left _ _).trans (dist_convex_comb_three_le hu₀ hzQ hzD hzsum
            (by simp [hr₀_pos.le]) hQA_le hDA.le)
    · change r₀ ≤ _; rw [← hD_inf]
      exact Metric.le_fillDistance_of_mem (isBounded_closedInterior t) hD_mem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hobt]
    have hO_mem : t.circumcenter ∈ t.closedInterior :=
      t.circumcenter_mem_closedInterior_iff.mpr hobt
    have hO_inf : Metric.infDist t.circumcenter (triangleVertexSet t) = t.circumradius := by
      rw [infDist_triangleVertexSet_eq_min, t.dist_circumcenter_eq_circumradius' 0,
        t.dist_circumcenter_eq_circumradius' 1, t.dist_circumcenter_eq_circumradius' 2]
      simp
    refine le_antisymm ?_ ?_
    · rw [Metric.fillDistance_le_iff
        ⟨t.points 0,
          triangleVertexSet_subset_closedInterior t (mem_triangleVertexSet_iff.mpr ⟨0, rfl⟩)⟩
        (isBounded_closedInterior t)]
      exact fun x hx ↦ circumcenter_dist_bound_of_mem_closedInterior t hx
    · rw [← hO_inf]
      exact Metric.le_fillDistance_of_mem (isBounded_closedInterior t) hO_mem

private lemma exists_reindex_ordered (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ e : Fin 3 ≃ Fin 3,
      dist ((t.reindex e).points 2) ((t.reindex e).points 0) ≤
        dist ((t.reindex e).points 1) ((t.reindex e).points 2) ∧
      dist ((t.reindex e).points 0) ((t.reindex e).points 1) ≤
        dist ((t.reindex e).points 2) ((t.reindex e).points 0) := by
  set d₀ := dist (t.points 1) (t.points 2)
  set d₁ := dist (t.points 2) (t.points 0)
  set d₂ := dist (t.points 0) (t.points 1)
  rcases le_total d₁ d₀ with h01 | h10
  · rcases le_total d₂ d₁ with h12 | h21
    · exact ⟨Equiv.refl _, h01, h12⟩
    · rcases le_total d₂ d₀ with h02 | h20
      · have h0 : (Equiv.swap (1 : Fin 3) 2).symm 0 = 0 := by decide
        have h1 : (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 := by decide
        have h2 : (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 := by decide
        refine ⟨Equiv.swap 1 2, ?_, ?_⟩ <;>
          simp only [Affine.Simplex.reindex_points, Function.comp_apply, h0, h1, h2]
        · rw [dist_comm (t.points 1) (t.points 0), dist_comm (t.points 2) (t.points 1)]
          exact h02
        · rw [dist_comm (t.points 0) (t.points 2), dist_comm (t.points 1) (t.points 0)]
          exact h21
      · have h0 : (finRotate 3).symm 0 = 2 := by decide
        have h1 : (finRotate 3).symm 1 = 0 := by decide
        have h2 : (finRotate 3).symm 2 = 1 := by decide
        refine ⟨finRotate 3, ?_, ?_⟩ <;>
          simp only [Affine.Simplex.reindex_points, Function.comp_apply, h0, h1, h2]
        · exact h20
        · exact h01
  · rcases le_total d₂ d₀ with h02 | h20
    · have h0 : (Equiv.swap (0 : Fin 3) 1).symm 0 = 1 := by decide
      have h1 : (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 := by decide
      have h2 : (Equiv.swap (0 : Fin 3) 1).symm 2 = 2 := by decide
      refine ⟨Equiv.swap 0 1, ?_, ?_⟩ <;>
        simp only [Affine.Simplex.reindex_points, Function.comp_apply, h0, h1, h2]
      · rw [dist_comm (t.points 2) (t.points 1), dist_comm (t.points 0) (t.points 2)]
        exact h10
      · rw [dist_comm (t.points 1) (t.points 0), dist_comm (t.points 2) (t.points 1)]
        exact h02
    · rcases le_total d₂ d₁ with h12 | h21
      · have h0 : ((finRotate 3).symm).symm 0 = 1 := by decide
        have h1 : ((finRotate 3).symm).symm 1 = 2 := by decide
        have h2 : ((finRotate 3).symm).symm 2 = 0 := by decide
        refine ⟨(finRotate 3).symm, ?_, ?_⟩ <;>
          simp only [Affine.Simplex.reindex_points, Function.comp_apply, h0, h1, h2]
        · exact h12
        · exact h20
      · have h0 : (Equiv.swap (0 : Fin 3) 2).symm 0 = 2 := by decide
        have h1 : (Equiv.swap (0 : Fin 3) 2).symm 1 = 1 := by decide
        have h2 : (Equiv.swap (0 : Fin 3) 2).symm 2 = 0 := by decide
        refine ⟨Equiv.swap 0 2, ?_, ?_⟩ <;>
          simp only [Affine.Simplex.reindex_points, Function.comp_apply, h0, h1, h2]
        · rw [dist_comm (t.points 0) (t.points 2), dist_comm (t.points 1) (t.points 0)]
          exact h21
        · rw [dist_comm (t.points 2) (t.points 1), dist_comm (t.points 0) (t.points 2)]
          exact h10

private lemma triangleVertexSet_reindex
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3 ≃ Fin 3) :
    triangleVertexSet (t.reindex e) = triangleVertexSet t := by
  rw [triangleVertexSet_def, triangleVertexSet_def, Affine.Simplex.reindex_range_points]

private lemma closedInterior_reindex
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3 ≃ Fin 3) :
    (t.reindex e).closedInterior = t.closedInterior := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior,
    ← Affine.Simplex.convexHull_eq_closedInterior, Affine.Simplex.reindex_range_points]

private lemma minAngle_reindex
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Fin 3 ≃ Fin 3) :
    minAngle (t.reindex e) = minAngle t := by
  have hle (s : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (f : Fin 3 ≃ Fin 3) :
      minAngle s ≤ minAngle (s.reindex f) := by
    rw [minAngle_def (s.reindex f)]
    simp only [Affine.Simplex.reindex_points, Function.comp_apply]
    refine le_min
      (minAngle_le_angle s (i := f.symm 1) (j := f.symm 0) (k := f.symm 2)
        (f.symm.injective.ne (by decide)) (f.symm.injective.ne (by decide))
        (f.symm.injective.ne (by decide)))
      (le_min
        (minAngle_le_angle s (i := f.symm 2) (j := f.symm 1) (k := f.symm 0)
          (f.symm.injective.ne (by decide)) (f.symm.injective.ne (by decide))
          (f.symm.injective.ne (by decide)))
        (minAngle_le_angle s (i := f.symm 0) (j := f.symm 2) (k := f.symm 1)
          (f.symm.injective.ne (by decide)) (f.symm.injective.ne (by decide))
          (f.symm.injective.ne (by decide))))
  refine le_antisymm ?_ (hle t e)
  have heq : (t.reindex e).reindex e.symm = t := Affine.Simplex.reindex_reindex_symm t e
  simpa [heq] using hle (t.reindex e) e.symm

/-- **Corollary 2.10 (`cor:mesh_ratio_vertices`)**: for any nondegenerate triangle `t` in `ℝ²`,
the mesh ratio of its three vertices satisfies `meshRatio (triangleVertexSet t) t.closedInterior ≤
1 / Real.sin (minAngle t)`. -/
theorem initialVertices_meshRatio_le
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Metric.meshRatio (triangleVertexSet t) t.closedInterior ≤ 1 / Real.sin (minAngle t) := by
  classical
  obtain ⟨e, hb, hc⟩ := exists_reindex_ordered t
  let t' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := t.reindex e
  have hmesh : Metric.meshRatio (triangleVertexSet t) t.closedInterior =
      Metric.meshRatio (triangleVertexSet t') t'.closedInterior := by
    rw [Metric.meshRatio_def, Metric.meshRatio_def, triangleVertexSet_reindex,
      closedInterior_reindex]
  have hang : minAngle t = minAngle t' := (minAngle_reindex t e).symm
  rw [hmesh, hang, Metric.meshRatio_def, initialVertices_separationRadius t' hb hc,
    initialVertices_fillDistance t' hb hc]
  set a := dist (t'.points 1) (t'.points 2)
  set b := dist (t'.points 2) (t'.points 0)
  set c := dist (t'.points 0) (t'.points 1)
  have ha_pos : 0 < a := t'.dist_points_pos (by decide)
  have hb_pos : 0 < b := t'.dist_points_pos (by decide)
  have hc_pos : 0 < c := t'.dist_points_pos (by decide)
  have hc_law := dist_eq_two_mul_circumradius_mul_sin_angle t' (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  have hθmin_pos : 0 < minAngle t' := minAngle_pos t'
  have hsin_min_pos : 0 < Real.sin (minAngle t') := sin_minAngle_pos t'
  have hθ2_le_min : minAngle t' ≤ ∠ (t'.points 0) (t'.points 2) (t'.points 1) :=
    minAngle_le_angle t' (by decide) (by decide) (by decide)
  have hR_pos : 0 < t'.circumradius := by
    by_contra! hR_le
    have hsin_nn : 0 ≤ Real.sin (∠ (t'.points 0) (t'.points 2) (t'.points 1)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _)
    have hc_le0 : c ≤ 0 := by
      dsimp only [c]; rw [hc_law]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hR_le)
        hsin_nn
    linarith
  by_cases hobt : t'.isObtuse
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hobt h]
    obtain ⟨_, _, hθ2_lt, hobt_ineq⟩ := obtuse_at_zero_of_ordered hb hc hobt
    have hsin2_le : Real.sin (minAngle t') ≤
        Real.sin (∠ (t'.points 0) (t'.points 2) (t'.points 1)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ2_lt.le hθ2_le_min
    have hsin2_pos : 0 < Real.sin (∠ (t'.points 0) (t'.points 2) (t'.points 1)) :=
      hsin_min_pos.trans_le hsin2_le
    have ha_law := dist_eq_two_mul_circumradius_mul_sin_angle t' (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide)
    have hΔ_pos : 0 < a ^ 2 + b ^ 2 - c ^ 2 := by nlinarith [sq_pos_of_pos hb_pos]
    have h2b_le : 2 * b ^ 2 ≤ a ^ 2 + b ^ 2 - c ^ 2 := by linarith
    have hh_le : a * b ^ 2 / (a ^ 2 + b ^ 2 - c ^ 2) ≤ a / 2 := by
      rw [div_le_div_iff₀ hΔ_pos (by norm_num)]
      nlinarith
    calc (a * b ^ 2 / (a ^ 2 + b ^ 2 - c ^ 2)) / (c / 2)
        ≤ (a / 2) / (c / 2) := div_le_div_of_nonneg_right hh_le (by positivity)
      _ = a / c := by field_simp [hc_pos.ne']
      _ = Real.sin (∠ (t'.points 1) (t'.points 0) (t'.points 2)) /
            Real.sin (∠ (t'.points 0) (t'.points 2) (t'.points 1)) := by
          dsimp only [a, c]; rw [ha_law, hc_law]
          field_simp [hR_pos.ne', hsin2_pos.ne']
      _ ≤ 1 / Real.sin (∠ (t'.points 0) (t'.points 2) (t'.points 1)) :=
          div_le_div_of_nonneg_right (Real.sin_le_one _) hsin2_pos.le
      _ ≤ 1 / Real.sin (minAngle t') :=
          one_div_le_one_div_of_le hsin_min_pos hsin2_le
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hobt]
    have hθ2_le_pi2 : ∠ (t'.points 0) (t'.points 2) (t'.points 1) ≤ Real.pi / 2 := by
      by_contra! hgt
      exact hobt (t'.isObtuse_iff.mpr ⟨0, 2, 1, by decide, by decide, by decide, hgt⟩)
    have hsin2_le : Real.sin (minAngle t') ≤
        Real.sin (∠ (t'.points 0) (t'.points 2) (t'.points 1)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ2_le_pi2 hθ2_le_min
    have hsin2_pos : 0 < Real.sin (∠ (t'.points 0) (t'.points 2) (t'.points 1)) :=
      hsin_min_pos.trans_le hsin2_le
    calc t'.circumradius / (c / 2)
        = (2 * t'.circumradius) / c := by ring
      _ = 1 / Real.sin (∠ (t'.points 0) (t'.points 2) (t'.points 1)) := by
          dsimp only [c]; rw [hc_law]
          field_simp [hR_pos.ne', hsin2_pos.ne']
      _ ≤ 1 / Real.sin (minAngle t') :=
          one_div_le_one_div_of_le hsin_min_pos hsin2_le

end InitialVertices

end Papers.arxiv_2511_07909
