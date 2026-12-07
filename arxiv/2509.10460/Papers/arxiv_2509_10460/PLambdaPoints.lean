module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Wyrzykowski, "Cycling along Euler
   road", arXiv:2509.10460v2, https://arxiv.org/abs/2509.10460, DOI:
   https://doi.org/10.1007/s00022-025-00782-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.Geometry.Euclidean.NinePointCircle
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Centroid
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# $P_\lambda$ Points and the Inductive Euler Line of Cyclic Polygons

This module formalizes Sections 1 and 2 of Dylan Wyrzykowski, *"Cycling along Euler road"*
(`arXiv:2509.10460v2`), introducing $P_\lambda$ points for multidimensional polygons inscribed in
the unit hypersphere $\mathbb{S}^{d-1}(O, 1) \subset \mathbb{R}^d$, identifying classical
triangle and simplex centers (circumcenter, centroid, orthocenter, Monge point, nine-point sphere)
on the Euler line, and proving the inductive sphere, homothety, and concurrency theorem
(Theorem 2.2; parts 1 and 2 hold for all $\lambda \in \mathbb{R}$, while parts 3 and 4 require
the sharp hypothesis $\lambda \neq -1$).

## Main declarations

- `IsInscribedUnitSphere`: predicate that a family of vertices lies on `Metric.sphere 0 1` in
  `EuclideanSpace ℝ (Fin d)`.
- `affineIndependent_of_isInscribedUnitSphere`: any three pairwise distinct points on the unit
  hypersphere are affinely independent.
- `pLambdaPoint`: the $P_\lambda$ point $\lambda \sum_{j=1}^n a_j$ of an $n$-tuple of vertices
  (Definition 2.1, Eq. 2.1).
- `simplex_circumsphere_eq_unitSphere`, `simplex_circumcenter_eq_zero`,
  `simplex_circumradius_eq_one`, `simplex_mongePoint_eq_pLambdaPoint`,
  `simplex_ninePointCircle_eq_sphere`: general $d$-simplex identifications on the unit sphere.
- `triangle_ninePointCircle_eq_sphere`, `triangle_ninePointCircle_center_eq_midpoint`,
  `pLambdaPoint_half_eq_triangle_ninePointCenter`: nine-point circle and center identifications for
  planar triangles.
- `eulerLine`, `centroid_mem_eulerLine`: the Euler line $\{P_\lambda : \lambda \in \mathbb{R}\}$
  of a polygon and membership of the centroid (Section 2).
- `subPolygonPLambdaPoint`: the $P_\lambda$ point $P_{\lambda, i}^{n-1}$ of the sub-polygon
  obtained by omitting vertex $i$.
- `homothetyCenter`: the center $\mathbf{T} = P_{\lambda / (\lambda + 1)}^n$ of the homothety
  $\Phi_{\mathbf{T}}^{-\lambda}$ (Eq. 2.3).
- `subPolygonPLambdaPoint_mem_sphere`, `pLambdaPoint_mem_subPolygon_sphere`,
  `homothety_maps_vertices_to_subPolygonPLambda`, `lines_concur_on_eulerLine`, and
  `theorem_2_2_inductive_euler_line`: the four assertions of Theorem 2.2.

## Source correspondence

- Section 1, Eq. (1.1): `pLambdaPoint_one_eq_triangle_orthocenter`.
- Section 2, Definition 2.1 (`$P_\lambda$ points`, Eq. 2.1): `pLambdaPoint`.
- Section 2, Classical centers (`P_{1/n} = G`, `P_0 = O`, `P_1 = H`, `P_{1/2} = E`, and
  higher-dimensional Monge point / nine-point sphere):
  `pLambdaPoint_zero_eq_circumcenter`, `pLambdaPoint_inv_nat_eq_centroid`,
  `pLambdaPoint_one_eq_triangle_orthocenter`, `pLambdaPoint_half_eq_triangle_ninePointCenter`,
  `simplex_mongePoint_eq_pLambdaPoint`, `simplex_ninePointCircle_eq_sphere`.
- Section 2, Theorem 2.2 (Eqs. 2.2–2.4):
  `theorem_2_2_inductive_euler_line`.
- Section 2, Remark 2.3 (single point $n = 1$): `pLambdaPoint_single`, `eulerLine_single_eq`.
-/

public section

namespace Papers.arxiv_2509_10460

open AffineSubspace Finset

/-- A configuration of `n` vertices in `EuclideanSpace ℝ (Fin d)` is inscribed in the unit
hypersphere $\mathbb{S}^{d-1}(O, 1)$ centered at the origin when every vertex has distance `1`
from `0`. -/
def IsInscribedUnitSphere {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin n, A i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- Unfolding lemma for `IsInscribedUnitSphere`. -/
theorem isInscribedUnitSphere_def {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsInscribedUnitSphere A ↔ ∀ i : Fin n, A i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  Iff.rfl

@[simp]
theorem isInscribedUnitSphere_iff {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsInscribedUnitSphere A ↔ ∀ i : Fin n, ‖A i‖ = 1 := by
  simp [IsInscribedUnitSphere]

theorem IsInscribedUnitSphere.norm_eq_one {d n : ℕ} {A : Fin n → EuclideanSpace ℝ (Fin d)}
    (hA : IsInscribedUnitSphere A) (i : Fin n) : ‖A i‖ = 1 :=
  (isInscribedUnitSphere_iff A).mp hA i

theorem IsInscribedUnitSphere.dist_zero_eq_one {d n : ℕ} {A : Fin n → EuclideanSpace ℝ (Fin d)}
    (hA : IsInscribedUnitSphere A) (i : Fin n) :
    dist (A i) (0 : EuclideanSpace ℝ (Fin d)) = 1 :=
  hA i

/-- Any three pairwise distinct points on the unit hypersphere $\mathbb{S}^{d-1}(O, 1)$ are
affinely independent. -/
theorem affineIndependent_of_isInscribedUnitSphere {d : ℕ}
    {P : Fin 3 → EuclideanSpace ℝ (Fin d)} (hP : Function.Injective P)
    (hS : IsInscribedUnitSphere P) :
    AffineIndependent ℝ P := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum
  have hw_sum : w 0 + w 1 + w 2 = 0 := by
    simpa [Fin.sum_univ_three] using hw
  have hvec_sum : w 0 • P 0 + w 1 • P 1 + w 2 • P 2 = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : _)] at hsum
    simpa [Fin.sum_univ_three] using hsum
  have hpair : ∀ {i j : Fin 3}, i ≠ j → w i + w j = 0 → w i • P i + w j • P j = 0 →
      w i = 0 ∧ w j = 0 := by
    intro i j hij hw_ij hv_ij
    have hwj : w j = -w i := by linarith
    have hsmul : w i • (P i - P j) = 0 := by
      calc
        w i • (P i - P j) = w i • P i + (-w i) • P j := by module
        _ = w i • P i + w j • P j := by rw [← hwj]
        _ = 0 := hv_ij
    rcases smul_eq_zero.mp hsmul with hwi | hdiff
    · exact ⟨hwi, by simp [hwj, hwi]⟩
    · exact False.elim (hij (hP (sub_eq_zero.mp hdiff)))
  by_cases hw0 : w 0 = 0
  · obtain ⟨hw1, hw2⟩ := hpair (by decide : (1 : Fin 3) ≠ 2) (by linarith)
      (by simpa [hw0] using hvec_sum)
    intro i; fin_cases i <;> assumption
  by_cases hw1 : w 1 = 0
  · obtain ⟨hw0', hw2⟩ := hpair (by decide : (0 : Fin 3) ≠ 2) (by linarith)
      (by simpa [hw1] using hvec_sum)
    intro i; fin_cases i <;> assumption
  exfalso
  have hw2 : w 2 = -(w 0 + w 1) := by linarith
  have hP2 : w 2 • P 2 = -(w 0 • P 0 + w 1 • P 1) := by
    calc
      w 2 • P 2 = (w 0 • P 0 + w 1 • P 1 + w 2 • P 2) - (w 0 • P 0 + w 1 • P 1) := by abel
      _ = -(w 0 • P 0 + w 1 • P 1) := by rw [hvec_sum, zero_sub]
  have hnorm_lhs : ‖w 2 • P 2‖ ^ 2 = (w 0 + w 1) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, hS.norm_eq_one 2, mul_one, sq_abs, hw2, neg_sq]
  have hnorm_rhs : ‖w 0 • P 0 + w 1 • P 1‖ ^ 2 =
      w 0 ^ 2 + 2 * w 0 * w 1 * inner ℝ (P 0) (P 1) + w 1 ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hS.norm_eq_one 0, hS.norm_eq_one 1, mul_one, mul_one, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have heq_norm : ‖w 2 • P 2‖ ^ 2 = ‖w 0 • P 0 + w 1 • P 1‖ ^ 2 := by
    rw [hP2, norm_neg]
  rw [hnorm_lhs, hnorm_rhs] at heq_norm
  have hinner : inner ℝ (P 0) (P 1) = 1 := by
    have hprod : w 0 * w 1 * (1 - inner ℝ (P 0) (P 1)) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h01 | h1m
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact False.elim (hw0 h0)
      · exact False.elim (hw1 h1)
    · linarith
  have hdist : ‖P 0 - P 1‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hS.norm_eq_one 0, hS.norm_eq_one 1, hinner]
    ring
  have hP01 : P 0 = P 1 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdist))
  exact (by decide : (0 : Fin 3) ≠ 1) (hP hP01)

/-- Definition 2.1 (Eq. 2.1): for vertices $A_1, \ldots, A_n \in \mathbb{R}^d$ and $\lambda \in
\mathbb{R}$, the $P_\lambda$ point of $A_1 \ldots A_n$ has position vector
$p_\lambda = \lambda \sum_{j=1}^n a_j$. -/
noncomputable def pLambdaPoint {d n : ℕ}
    (A : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) : EuclideanSpace ℝ (Fin d) :=
  lam • ∑ j : Fin n, A j

/-- Definitional equation for `pLambdaPoint`. -/
theorem pLambdaPoint_def {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    pLambdaPoint A lam = lam • ∑ j : Fin n, A j := by
  rfl

@[simp]
theorem pLambdaPoint_zero {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) :
    pLambdaPoint A 0 = 0 := by
  simp [pLambdaPoint]

theorem pLambdaPoint_one {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) :
    pLambdaPoint A 1 = ∑ j : Fin n, A j := by
  simp [pLambdaPoint]

@[simp]
theorem pLambdaPoint_add {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) (lam mu : ℝ) :
    pLambdaPoint A (lam + mu) = pLambdaPoint A lam + pLambdaPoint A mu := by
  simp [pLambdaPoint, add_smul]

@[simp]
theorem pLambdaPoint_sub {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) (lam mu : ℝ) :
    pLambdaPoint A (lam - mu) = pLambdaPoint A lam - pLambdaPoint A mu := by
  simp [pLambdaPoint, sub_smul]

@[simp]
theorem pLambdaPoint_smul {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) (c lam : ℝ) :
    pLambdaPoint A (c * lam) = c • pLambdaPoint A lam := by
  simp [pLambdaPoint, mul_smul]

@[simp]
theorem pLambdaPoint_neg {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    pLambdaPoint A (-lam) = -pLambdaPoint A lam := by
  simp [pLambdaPoint]

/-- Remark 2.3: for a single vertex $A$ ($n = 1$), $P_\lambda = \lambda a$. -/
@[simp]
theorem pLambdaPoint_single {d : ℕ} (A : Fin 1 → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    pLambdaPoint A lam = lam • A 0 := by
  simp [pLambdaPoint]

/-- Section 2: $P_0 = O$, the circumcenter at the origin. -/
theorem pLambdaPoint_zero_eq_circumcenter {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) :
    pLambdaPoint A 0 = (0 : EuclideanSpace ℝ (Fin d)) :=
  pLambdaPoint_zero A

/-- Section 2: for $n > 0$, $P_{1/n} = G$, the centroid $\frac{1}{n} \sum_{j=1}^n a_j$. -/
theorem pLambdaPoint_inv_nat_eq_centroid {d n : ℕ} (hn : 0 < n)
    (A : Fin n → EuclideanSpace ℝ (Fin d)) :
    pLambdaPoint A ((n : ℝ)⁻¹) = Finset.univ.centroid ℝ A := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin n)), Finset.univ.centroidWeights ℝ i = 1 :=
    Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ hne
  rw [pLambdaPoint, Finset.centroid_def,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum (0 : _)]
  simp [Finset.centroidWeights, Finset.smul_sum]

/-- A non-degenerate `d`-simplex inscribed in the unit hypersphere `Metric.sphere 0 1` in
`EuclideanSpace ℝ (Fin d)` has circumsphere centered at `0` with radius `1`. -/
theorem simplex_circumsphere_eq_unitSphere {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (hS : IsInscribedUnitSphere s.points) :
    s.circumsphere = EuclideanGeometry.Sphere.mk 0 1 := by
  have hspan : affineSpan ℝ (Set.range s.points) = ⊤ :=
    s.affineSpan_eq_top (by simp)
  refine (s.circumsphere_unique_dist_eq.2 (EuclideanGeometry.Sphere.mk 0 1) ⟨?_, ?_⟩).symm
  · rw [hspan]
    exact mem_top ℝ _ _
  · rintro _ ⟨i, rfl⟩
    exact hS i

/-- A non-degenerate `d`-simplex inscribed in the unit hypersphere has circumcenter `0`. -/
theorem simplex_circumcenter_eq_zero {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (hS : IsInscribedUnitSphere s.points) :
    s.circumcenter = 0 := by
  rw [← s.circumsphere_center, simplex_circumsphere_eq_unitSphere s hS]

/-- A non-degenerate `d`-simplex inscribed in the unit hypersphere has circumradius `1`. -/
theorem simplex_circumradius_eq_one {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (hS : IsInscribedUnitSphere s.points) :
    s.circumradius = 1 := by
  rw [← s.circumsphere_radius, simplex_circumsphere_eq_unitSphere s hS]

/-- A non-degenerate planar triangle inscribed in the unit circle `Metric.sphere 0 1` has
circumsphere centered at `0` with radius `1`. -/
theorem triangle_circumsphere_eq_unitSphere
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hS : IsInscribedUnitSphere t.points) :
    t.circumsphere = EuclideanGeometry.Sphere.mk 0 1 :=
  simplex_circumsphere_eq_unitSphere t hS

/-- A non-degenerate planar triangle inscribed in the unit circle has circumcenter `0`. -/
theorem triangle_circumcenter_eq_zero
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hS : IsInscribedUnitSphere t.points) :
    t.circumcenter = 0 :=
  simplex_circumcenter_eq_zero t hS

/-- For a non-degenerate `(d + 2)`-simplex inscribed in the unit hypersphere in
$\mathbb{R}^{d+2}$, its Monge point equals $P_{1 / (d + 1)}$. -/
theorem simplex_mongePoint_eq_pLambdaPoint {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (d + 2))) (d + 2))
    (hS : IsInscribedUnitSphere s.points) :
    s.mongePoint = pLambdaPoint s.points (1 / (d + 1 : ℝ)) := by
  have hO := simplex_circumcenter_eq_zero s hS
  have hM := s.smul_mongePoint_vsub_circumcenter_eq_sum_vsub
  rw [hO] at hM
  simp only [vsub_eq_sub, sub_zero] at hM
  have hne : (d + 1 : ℝ) ≠ 0 := by positivity
  have hM' : (d + 1 : ℝ) • s.mongePoint = ∑ i, s.points i := by
    rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_smul_eq_nsmul ℝ (d + 1) s.mongePoint]
    exact hM
  calc
    s.mongePoint = ((1 / (d + 1 : ℝ)) * (d + 1 : ℝ)) • s.mongePoint := by
      rw [one_div_mul_cancel hne, one_smul]
    _ = (1 / (d + 1 : ℝ)) • ((d + 1 : ℝ) • s.mongePoint) := by
      rw [mul_smul]
    _ = pLambdaPoint s.points (1 / (d + 1 : ℝ)) := by
      rw [hM', pLambdaPoint_def]

/-- For a non-degenerate `(d + 1)`-simplex inscribed in the unit hypersphere in
$\mathbb{R}^{d+1}$, its nine-point sphere is centered at $P_{1 / (d + 1)}$ with radius
$1 / (d + 1)$. -/
theorem simplex_ninePointCircle_eq_sphere {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (d + 1))) (d + 1))
    (hS : IsInscribedUnitSphere s.points) :
    s.ninePointCircle =
      EuclideanGeometry.Sphere.mk (pLambdaPoint s.points (1 / (d + 1 : ℝ))) (1 / (d + 1 : ℝ)) := by
  have hO := simplex_circumcenter_eq_zero s hS
  have hR := simplex_circumradius_eq_one s hS
  refine EuclideanGeometry.Sphere.ext ?_ ?_
  · rw [s.ninePointCircle_center, hO, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
    have hG : Finset.univ.centroid ℝ s.points =
        pLambdaPoint s.points (((d + 2 : ℕ) : ℝ)⁻¹) :=
      (pLambdaPoint_inv_nat_eq_centroid (Nat.succ_pos (d + 1)) s.points).symm
    change (((d + 1 : ℕ) + 1) / (d + 1 : ℕ) : ℝ) • Finset.univ.centroid ℝ s.points = _
    rw [hG, pLambdaPoint_def, pLambdaPoint_def, smul_smul]
    congr 1
    have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
    have hd2 : (d + 2 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hd1, hd2]
    ring
  · rw [s.ninePointCircle_radius, hR]
    push_cast
    rfl

/-- For a non-degenerate planar triangle inscribed in the unit circle, its nine-point circle is
centered at $P_{1/2}$ with radius $1/2$. -/
theorem triangle_ninePointCircle_eq_sphere
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hS : IsInscribedUnitSphere t.points) :
    t.ninePointCircle = EuclideanGeometry.Sphere.mk (pLambdaPoint t.points (1 / 2)) (1 / 2) := by
  simpa [show (1 + 1 : ℝ) = 2 by norm_num] using
    simplex_ninePointCircle_eq_sphere (d := 1) t hS

/-- For any non-degenerate planar triangle, the nine-point center is the midpoint of its
circumcenter and orthocenter. -/
theorem triangle_ninePointCircle_center_eq_midpoint
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    t.ninePointCircle.center = midpoint ℝ t.circumcenter t.orthocenter := by
  rw [t.ninePointCircle_center, midpoint_eq_smul_add, vadd_eq_add, vsub_eq_sub,
    t.orthocenter_eq_smul_vsub_vadd_circumcenter]
  change ((2 + 1) / 2 : ℝ) • (Finset.univ.centroid ℝ t.points - t.circumcenter) + t.circumcenter =
    (2 : ℝ)⁻¹ • (t.circumcenter +
      ((3 : ℝ) • (Finset.univ.centroid ℝ t.points - t.circumcenter) + t.circumcenter))
  rw [show ((2 + 1) / 2 : ℝ) = (3 / 2 : ℝ) by norm_num]
  module

/-- Section 1 (Eq. 1.1) and Section 2: for a non-degenerate triangle inscribed in the unit
circle, $P_1 = H$, the triangle's orthocenter. -/
theorem pLambdaPoint_one_eq_triangle_orthocenter
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hS : IsInscribedUnitSphere t.points) :
    pLambdaPoint t.points 1 = t.orthocenter := by
  have hO := triangle_circumcenter_eq_zero t hS
  have hH := t.orthocenter_vsub_circumcenter_eq_sum_vsub
  rw [hO, vsub_eq_sub, sub_zero] at hH
  simpa [pLambdaPoint, vsub_eq_sub] using hH.symm

/-- Section 2: for a non-degenerate triangle inscribed in the unit circle, $P_{1/2} = E$, the
nine-point center `t.ninePointCircle.center`. -/
theorem pLambdaPoint_half_eq_triangle_ninePointCenter
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hS : IsInscribedUnitSphere t.points) :
    pLambdaPoint t.points (1 / 2) = t.ninePointCircle.center :=
  (congrArg EuclideanGeometry.Sphere.center (triangle_ninePointCircle_eq_sphere t hS)).symm

/-- Section 2: the Euler line $\ell = \{P_\lambda : \lambda \in \mathbb{R}\}$ of a polygon
$A_1 \ldots A_n$ inscribed in the unit hypersphere. -/
noncomputable def eulerLine {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (pLambdaPoint A)

/-- Unfolding lemma for `eulerLine`. -/
theorem eulerLine_def {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) :
    eulerLine A = Set.range (pLambdaPoint A) := by
  rfl

@[simp]
theorem mem_eulerLine_iff {d n : ℕ} {A : Fin n → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ eulerLine A ↔ ∃ lam : ℝ, pLambdaPoint A lam = x :=
  Iff.rfl

theorem pLambdaPoint_mem_eulerLine {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    pLambdaPoint A lam ∈ eulerLine A :=
  ⟨lam, rfl⟩

theorem zero_mem_eulerLine {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ eulerLine A :=
  ⟨0, pLambdaPoint_zero A⟩

/-- For $n > 0$, the centroid $G = P_{1/n}$ lies on the Euler line of $A$. -/
theorem centroid_mem_eulerLine {d n : ℕ} (hn : 0 < n) (A : Fin n → EuclideanSpace ℝ (Fin d)) :
    Finset.univ.centroid ℝ A ∈ eulerLine A :=
  ⟨(n : ℝ)⁻¹, pLambdaPoint_inv_nat_eq_centroid hn A⟩

/-- `eulerLine A` coincides with the affine line spanned by $O = P_0$ and $H = P_1$. -/
theorem eulerLine_eq_lineSpan {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) :
    eulerLine A = (line[ℝ, (0 : EuclideanSpace ℝ (Fin d)), pLambdaPoint A 1] : Set _) := by
  ext x
  simp only [mem_eulerLine_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨lam, rfl⟩
    have hmem := smul_vsub_vadd_mem_affineSpan_pair lam
      (0 : EuclideanSpace ℝ (Fin d)) (pLambdaPoint A 1)
    simpa [pLambdaPoint_def, vsub_eq_sub, vadd_eq_add] using hmem
  · intro hx
    rw [← vsub_vadd x (0 : EuclideanSpace ℝ (Fin d)), vadd_left_mem_affineSpan_pair] at hx
    rcases hx with ⟨lam, hlam⟩
    refine ⟨lam, ?_⟩
    simpa [pLambdaPoint_def, vsub_eq_sub] using hlam

/-- Remark 2.3: for a single vertex $A$ ($n = 1$), the Euler line is $\{\lambda a : \lambda \in
\mathbb{R}\}$. -/
theorem eulerLine_single_eq {d : ℕ} (A : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    eulerLine A = {x | ∃ lam : ℝ, lam • A 0 = x} := by
  ext x
  simp [mem_eulerLine_iff]

/-- The $(n-1)$-vertex sub-polygon $A_0 \ldots A_n \setminus A_i$ obtained by omitting the
`i`-th vertex via `Fin.succAbove`. -/
@[expose] def subPolygon {d n : ℕ} (A : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (n + 1)) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ A (i.succAbove j)

theorem IsInscribedUnitSphere.subPolygon {d n : ℕ}
    {A : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} (hA : IsInscribedUnitSphere A)
    (i : Fin (n + 1)) : IsInscribedUnitSphere (subPolygon A i) :=
  fun j ↦ hA (i.succAbove j)

/-- The $P_\lambda$ point $P_{\lambda, i}^{n-1}$ of the sub-polygon $A_0 \ldots A_n \setminus
A_i$ (Theorem 2.2). -/
noncomputable def subPolygonPLambdaPoint {d n : ℕ}
    (A : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  pLambdaPoint (subPolygon A i) lam

/-- Definitional equation for `subPolygonPLambdaPoint`. -/
theorem subPolygonPLambdaPoint_def {d n : ℕ}
    (A : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (i : Fin (n + 1)) :
    subPolygonPLambdaPoint A lam i = pLambdaPoint (subPolygon A i) lam := by
  rfl

/-- Algebraic relation $p_{\lambda, i}^{n-1} = p_\lambda^n - \lambda a_i$ (Eq. 2.2). -/
theorem subPolygonPLambdaPoint_eq_sub {d n : ℕ}
    (A : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (i : Fin (n + 1)) :
    subPolygonPLambdaPoint A lam i = pLambdaPoint A lam - lam • A i := by
  have hsum : ∑ j : Fin (n + 1), A j = A i + ∑ k : Fin n, A (i.succAbove k) :=
    Fin.sum_univ_succAbove A i
  simp only [subPolygonPLambdaPoint, subPolygon, pLambdaPoint, hsum, smul_add]
  abel

/-- Equivalent erased-sum form $p_{\lambda, i}^{n-1} = \lambda \sum_{j \neq i} a_j$. -/
theorem subPolygonPLambdaPoint_eq_sum_erase {d n : ℕ}
    (A : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (i : Fin (n + 1)) :
    subPolygonPLambdaPoint A lam i = lam • ∑ j ∈ Finset.univ.erase i, A j := by
  rw [subPolygonPLambdaPoint_eq_sub, pLambdaPoint, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    smul_add, add_sub_cancel_left]

/-- Eq. (2.3): the center $\mathbf{T} = P_{\frac{\lambda}{\lambda + 1}}^n$ of the homothety
$\Phi_{\mathbf{T}}^{-\lambda}$ mapping $A_i \mapsto P_{\lambda, i}^{n-1}$. -/
noncomputable def homothetyCenter {d n : ℕ}
    (A : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) : EuclideanSpace ℝ (Fin d) :=
  pLambdaPoint A (lam / (lam + 1))

/-- Definitional equation for `homothetyCenter`. -/
theorem homothetyCenter_def {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    homothetyCenter A lam = pLambdaPoint A (lam / (lam + 1)) := by
  rfl

/-- Theorem 2.2, Part 1 (Eq. 2.2): for every $\lambda \in \mathbb{R}$, the
sub-polygon $P_\lambda$ points $P_{\lambda, i}^{n-1}$ lie on the hypersphere
$\mathbb{S}^{d-1}(P_\lambda^n, |\lambda|)$. -/
theorem subPolygonPLambdaPoint_mem_sphere {d n : ℕ}
    {A : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} (hA : IsInscribedUnitSphere A)
    (lam : ℝ) (i : Fin (n + 1)) :
    subPolygonPLambdaPoint A lam i ∈ Metric.sphere (pLambdaPoint A lam) |lam| := by
  rw [Metric.mem_sphere, dist_eq_norm, subPolygonPLambdaPoint_eq_sub, sub_sub_cancel_left,
    norm_neg, norm_smul, Real.norm_eq_abs, hA.norm_eq_one i, mul_one]

/-- Theorem 2.2, Part 2: for every $\lambda \in \mathbb{R}$, each hypersphere
$\mathbb{S}^{d-1}(P_{\lambda, i}^{n-1}, |\lambda|)$ passes through $P_\lambda^n$. -/
theorem pLambdaPoint_mem_subPolygon_sphere {d n : ℕ}
    {A : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} (hA : IsInscribedUnitSphere A)
    (lam : ℝ) (i : Fin (n + 1)) :
    pLambdaPoint A lam ∈ Metric.sphere (subPolygonPLambdaPoint A lam i) |lam| := by
  rw [Metric.mem_sphere, dist_comm]
  exact subPolygonPLambdaPoint_mem_sphere hA lam i

/-- Theorem 2.2, Part 3 (Eq. 2.3–2.4): for $\lambda \neq -1$, the homothety
$\Phi_{\mathbf{T}}^{-\lambda}$ centered at $\mathbf{T} = P_{\lambda / (\lambda + 1)}^n$ with
ratio $-\lambda$ maps each vertex $A_i$ to $P_{\lambda, i}^{n-1}$. -/
theorem homothety_maps_vertices_to_subPolygonPLambda {d n : ℕ}
    (A : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : lam ≠ -1)
    (i : Fin (n + 1)) :
    AffineMap.homothety (homothetyCenter A lam) (-lam) (A i) =
      subPolygonPLambdaPoint A lam i := by
  have hne : lam + 1 ≠ 0 := by
    intro h
    apply hlam
    linarith
  have hcoeff : lam * (lam / (lam + 1)) + lam / (lam + 1) = lam := by
    field_simp [hne]
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, homothetyCenter_def,
    subPolygonPLambdaPoint_eq_sub, pLambdaPoint_def, pLambdaPoint_def]
  calc
    (-lam) • (A i - (lam / (lam + 1)) • ∑ j, A j) + (lam / (lam + 1)) • ∑ j, A j
      = (-lam) • A i + (lam * (lam / (lam + 1)) + lam / (lam + 1)) • ∑ j, A j := by
        module
    _ = lam • ∑ j, A j - lam • A i := by
        rw [hcoeff]
        module

/-- When $\lambda \neq -1$, $\mathbf{T} = P_{\lambda / (\lambda + 1)}^n$ is the unique center
of a homothety of ratio $-\lambda$ mapping any vertex $A_i$ to $P_{\lambda, i}^{n-1}$. -/
theorem homothetyCenter_unique {d n : ℕ}
    (A : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : lam ≠ -1)
    (T : EuclideanSpace ℝ (Fin d)) (i : Fin (n + 1))
    (hT : AffineMap.homothety T (-lam) (A i) = subPolygonPLambdaPoint A lam i) :
    T = homothetyCenter A lam := by
  have hne : lam + 1 ≠ 0 := by
    intro h
    apply hlam
    linarith
  have h0 := homothety_maps_vertices_to_subPolygonPLambda A hlam i
  rw [← h0, AffineMap.homothety_apply, AffineMap.homothety_apply, vsub_eq_sub, vsub_eq_sub,
    vadd_eq_add, vadd_eq_add] at hT
  have hdiff : (lam + 1) • (T - homothetyCenter A lam) = 0 := by
    have hsub : (-lam) • (A i - T) + T - ((-lam) • (A i - homothetyCenter A lam) +
        homothetyCenter A lam) = 0 := sub_eq_zero.mpr hT
    calc
      (lam + 1) • (T - homothetyCenter A lam)
        = (-lam) • (A i - T) + T -
            ((-lam) • (A i - homothetyCenter A lam) + homothetyCenter A lam) := by
          module
      _ = 0 := hsub
  rcases smul_eq_zero.mp hdiff with hzero | hvec
  · exact False.elim (hne hzero)
  · exact sub_eq_zero.mp hvec

/-- Theorem 2.2, Part 4: for $\lambda \neq -1$, the lines
$A_i P_{\lambda, i}^{n-1}$ all pass through $\mathbf{T} = P_{\lambda / (\lambda + 1)}^n$, which
lies on the Euler line of $A_0 \ldots A_n$. -/
theorem lines_concur_on_eulerLine {d n : ℕ}
    (A : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : lam ≠ -1) :
    homothetyCenter A lam ∈ eulerLine A ∧
      ∀ i : Fin (n + 1),
        homothetyCenter A lam ∈ line[ℝ, A i, subPolygonPLambdaPoint A lam i] := by
  refine ⟨pLambdaPoint_mem_eulerLine A (lam / (lam + 1)), fun i ↦ ?_⟩
  have hne : lam + 1 ≠ 0 := by
    intro h
    apply hlam
    linarith
  have hmem := smul_vsub_vadd_mem_affineSpan_pair (lam + 1)⁻¹
    (A i) (subPolygonPLambdaPoint A lam i)
  have hcomb : (lam + 1)⁻¹ * lam = lam / (lam + 1) := div_eq_inv_mul lam (lam + 1) |>.symm
  have heq : (lam + 1)⁻¹ • (subPolygonPLambdaPoint A lam i -ᵥ A i) +ᵥ A i =
      homothetyCenter A lam := by
    rw [vsub_eq_sub, vadd_eq_add, subPolygonPLambdaPoint_eq_sub, homothetyCenter_def,
      pLambdaPoint_def, pLambdaPoint_def]
    calc
      (lam + 1)⁻¹ • (lam • ∑ j, A j - lam • A i - A i) + A i
        = ((lam + 1)⁻¹ * lam) • ∑ j, A j + (1 - (lam + 1)⁻¹ * (lam + 1)) • A i := by
          module
      _ = (lam / (lam + 1)) • ∑ j, A j := by
          rw [hcomb, inv_mul_cancel₀ hne, sub_self, zero_smul, add_zero]
  rwa [heq] at hmem

/-- Bundled Theorem 2.2: for vertices $A_0, \ldots, A_n \in
\mathbb{S}^{d-1}(O, 1)$ and $\lambda \neq -1$, all four geometric properties of the $P_\lambda$
points $P_{\lambda, i}^{n-1}$ and $P_\lambda^n$ hold (generalizing the paper's $n > 2, d > 1$
hypotheses to arbitrary $n, d \in \mathbb{N}$). -/
theorem theorem_2_2_inductive_euler_line {d n : ℕ}
    {A : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} (hA : IsInscribedUnitSphere A)
    {lam : ℝ} (hlam : lam ≠ -1) :
    (∀ i : Fin (n + 1),
      subPolygonPLambdaPoint A lam i ∈ Metric.sphere (pLambdaPoint A lam) |lam|) ∧
    (∀ i : Fin (n + 1),
      pLambdaPoint A lam ∈ Metric.sphere (subPolygonPLambdaPoint A lam i) |lam|) ∧
    (∃ T : EuclideanSpace ℝ (Fin d),
      ∀ i : Fin (n + 1),
        AffineMap.homothety T (-lam) (A i) = subPolygonPLambdaPoint A lam i) ∧
    (∃ T ∈ eulerLine A,
      ∀ i : Fin (n + 1), T ∈ line[ℝ, A i, subPolygonPLambdaPoint A lam i]) := by
  refine ⟨subPolygonPLambdaPoint_mem_sphere hA lam,
    pLambdaPoint_mem_subPolygon_sphere hA lam,
    ⟨homothetyCenter A lam, homothety_maps_vertices_to_subPolygonPLambda A hlam⟩,
    ⟨homothetyCenter A lam, lines_concur_on_eulerLine A hlam⟩⟩

end Papers.arxiv_2509_10460
