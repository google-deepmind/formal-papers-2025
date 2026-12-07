module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swantje Mahncke, Malte Ott, Lars C.
   Reining, Thomas S. A. Wallis, "Ideal Observer for Segmentation of Dead Leaves Images",
   arXiv:2512.05539 (v3), https://arxiv.org/abs/2512.05539. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Sort
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Papers.arxiv_2512_05539.RelevantIntersections

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Radii and Intersection Relevance Constancy

Formalization of pairwise and triple critical radii (Lemma 5)
and open-interval constancy of intersection relevance indicators from Section 3.1.2 (`prior.tex`) of
Mahncke, Ott, Reining, and Wallis, *"Ideal Observer for Segmentation of Dead Leaves Images"*
(`arXiv:2512.05539v3`), proved under standard Lean axioms.

## Main declarations

* `pairCriticalRadius`, `tripleCriticalRadius`, `tripleCriticalRadius_eq_heron`,
  `no_three_collinear_on_sphere`, `criticalRadiusSet`, `sortedCriticalRadii`: pairwise kissing
  radii `r^*_{ij}`, Heron triangle circumradii `r^*_{ijk}`, and sorted critical-radius partition
  of `[rMin, rMax]`.
* `dist_ne_two_mul_on_Ioo`, `dist_lt_two_mul_const_on_Ioo`, `no_three_cospherical_on_Ioo`:
  non-degeneracy invariants on open intervals `(r_l, r_{l+1})` disjoint from `criticalRadiusSet`.
* `relevantIPBool_pos_const_on_Ioo`, `relevantIPBool_neg_const_on_Ioo`,
  `nonEmptyRelevantIPBool_pos_const_on_Ioo`, `nonEmptyRelevantIPBool_neg_const_on_Ioo`,
  `relevantCircleInterBool`, `nonEmptyRelevantCircleInterBool`,
  `relevantCircleInterBool_const_on_Ioo`, `nonEmptyRelevantCircleInterBool_const_on_Ioo`:
  open-interval constancy of distance signs and relevance booleans.

## Source correspondence

* Section 3.1.2 (`prior.tex`): Lemma 5 (`prior.tex:753-765`).
-/

public section

namespace Papers.arxiv_2512_05539

open Metric Set
open scoped EuclideanGeometry InnerProductSpace

/-! ### Critical radii and intersection constancy (`lem:constant number of subcurves`) -/

section CriticalRadii

/-- Pairwise kissing critical radius `r^*_{ij} = dist x y / 2`. -/
noncomputable def pairCriticalRadius (x y : EuclideanSpace ℝ (Fin 2)) : ℝ := dist x y / 2

lemma pairCriticalRadius_def (x y : EuclideanSpace ℝ (Fin 2)) :
    pairCriticalRadius x y = dist x y / 2 := by rfl

lemma pairCriticalRadius_symm (x y : EuclideanSpace ℝ (Fin 2)) :
    pairCriticalRadius y x = pairCriticalRadius x y := by
  rw [pairCriticalRadius_def, pairCriticalRadius_def, dist_comm]

lemma pairCriticalRadius_nonneg (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ pairCriticalRadius x y := div_nonneg dist_nonneg (by norm_num)

lemma pairCriticalRadius_pos {x y : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ y) :
    0 < pairCriticalRadius x y := div_pos (dist_pos.mpr hne) (by norm_num)

private lemma fin2_norm_sq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← dist_zero_right u, EuclideanGeometry.dist_sq_eq]; simp

/-- Three collinear distinct planar points cannot lie on a common circle `Metric.sphere p r`. -/
theorem no_three_collinear_on_sphere {x y z p : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hcol : Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ¬ (dist p x = r ∧ dist p y = r ∧ dist p z = r) := by
  rintro ⟨hx, hy, hz⟩
  have hcross : EuclideanGeometry.planarCross (y - x) (z - x) = 0 := by
    by_contra hne
    exact absurd hcol ((EuclideanGeometry.planarCross_ne_zero_iff_not_collinear x y z).mp hne)
  let u := y - x; let v := z - x
  have hu : u ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hu2 : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    rw [← fin2_norm_sq u]; exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  let t : ℝ := (u 0 * v 0 + u 1 * v 1) / (u 0 ^ 2 + u 1 ^ 2)
  have hdet : u 0 * v 1 - u 1 * v 0 = 0 := by
    simpa [EuclideanGeometry.planarCross_def, u, v] using hcross
  have hvt : v = t • u := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, t]
      field_simp [hu2.ne']; linear_combination -u 1 * hdet
    · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, t]
      field_simp [hu2.ne']; linear_combination u 0 * hdet
  have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, zero_smul] at hvt; exact hxz (sub_eq_zero.mp hvt).symm
  have ht1 : t ≠ 1 := fun h1 ↦ by
    rw [h1, one_smul] at hvt
    have hdiff : z - y = v - u := by dsimp [u, v]; abel
    exact hyz (sub_eq_zero.mp (by rw [hdiff, hvt, sub_self])).symm
  let w := x - p
  have hw2 : ‖w‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, dist_comm, hx]
  have hwu2 : ‖w + u‖ ^ 2 = r ^ 2 := by
    rw [show w + u = y - p by dsimp only [w, u]; abel, ← dist_eq_norm, dist_comm, hy]
  have hwv2 : ‖w + t • u‖ ^ 2 = r ^ 2 := by
    rw [← hvt, show w + v = z - p by dsimp only [w, v]; abel, ← dist_eq_norm, dist_comm, hz]
  have hwu_exp : ‖w + u‖ ^ 2 = ‖w‖ ^ 2 + 2 * ⟪w, u⟫_ℝ + ‖u‖ ^ 2 := norm_add_sq_real w u
  have hwt_exp : ‖w + t • u‖ ^ 2 = ‖w‖ ^ 2 + 2 * t * ⟪w, u⟫_ℝ + t ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hprod : t * (t - 1) * ‖u‖ ^ 2 = 0 := by
    linear_combination t * hwu_exp - hwt_exp + hwv2 - t * hwu2 + (t - 1) * hw2
  rcases mul_eq_zero.mp hprod with hmul | hu0
  · rcases mul_eq_zero.mp hmul with ht_zero | hsub1
    · exact ht0 ht_zero
    · exact ht1 (sub_eq_zero.mp hsub1)
  · exact hu (norm_eq_zero.mp (sq_eq_zero_iff.mp hu0))

/-- Triple critical radius `r^*_{ijk}`: circumradius of `(x, y, z)` when non-collinear
(else `0`). -/
noncomputable def tripleCriticalRadius (x y z : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical
  exact if h : ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) then
    (Affine.Simplex.mk ![x, y, z]
      ((EuclideanGeometry.planarCross_ne_zero_iff_affineIndependent x y z).mp
        ((EuclideanGeometry.planarCross_ne_zero_iff_not_collinear x y z).mpr h))).circumradius
  else 0

lemma tripleCriticalRadius_of_not_collinear {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) :
    tripleCriticalRadius x y z =
      (Affine.Simplex.mk ![x, y, z]
        ((EuclideanGeometry.planarCross_ne_zero_iff_affineIndependent x y z).mp
          ((EuclideanGeometry.planarCross_ne_zero_iff_not_collinear
            x y z).mpr h))).circumradius := by
  classical simp [tripleCriticalRadius, h]

lemma tripleCriticalRadius_of_collinear {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) :
    tripleCriticalRadius x y z = 0 := by classical simp [tripleCriticalRadius, h]

lemma tripleCriticalRadius_nonneg (x y z : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ tripleCriticalRadius x y z := by
  by_cases h : ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))
  · rw [tripleCriticalRadius_of_not_collinear h]; exact Affine.Simplex.circumradius_nonneg _
  · rw [tripleCriticalRadius_of_collinear (not_not.mp h)]

lemma tripleCriticalRadius_pos {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) :
    0 < tripleCriticalRadius x y z := by
  rw [tripleCriticalRadius_of_not_collinear h]; exact Affine.Simplex.circumradius_pos _

theorem tripleCriticalRadius_eq_of_dist_eq {x y z p : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx : dist p x = r) (hy : dist p y = r) (hz : dist p z = r) :
    r = tripleCriticalRadius x y z := by
  have hnc : ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) := fun hcol ↦
    no_three_collinear_on_sphere hxy hyz hxz hcol ⟨hx, hy, hz⟩
  rw [tripleCriticalRadius_of_not_collinear hnc]
  have hind : AffineIndependent ℝ ![x, y, z] :=
    (EuclideanGeometry.planarCross_ne_zero_iff_affineIndependent x y z).mp
      ((EuclideanGeometry.planarCross_ne_zero_iff_not_collinear x y z).mpr hnc)
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := Affine.Simplex.mk ![x, y, z] hind
  have hspan : affineSpan ℝ (Set.range T.points) = ⊤ := by
    rw [hind.affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_fin,
      finrank_euclideanSpace_fin]
  refine T.eq_circumradius_of_dist_eq (hspan ▸ AffineSubspace.mem_top ℝ _ p) fun i ↦ ?_
  fin_cases i <;> [simpa [T, dist_comm] using hx; simpa [T, dist_comm] using hy;
    simpa [T, dist_comm] using hz]

/-- Heron circumradius formula (`prior.tex:761-762`). -/
theorem tripleCriticalRadius_eq_heron {x y z : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) :
    let a := dist y z; let b := dist z x; let c := dist x y; let s := (a + b + c) / 2
    tripleCriticalRadius x y z =
      (a * b * c) / (4 * Real.sqrt (s * (s - a) * (s - b) * (s - c))) := by
  intro a b c s
  have hcross : EuclideanGeometry.planarCross (y - x) (z - x) ≠ 0 :=
    (EuclideanGeometry.planarCross_ne_zero_iff_not_collinear x y z).mpr hnc
  have hind : AffineIndependent ℝ ![x, y, z] :=
    (EuclideanGeometry.planarCross_ne_zero_iff_affineIndependent x y z).mp hcross
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := Affine.Simplex.mk ![x, y, z] hind
  let O := T.circumcenter; let R := T.circumradius
  have hR_pos : 0 < R := T.circumradius_pos
  have hOx : dist O x = R := T.dist_circumcenter_eq_circumradius' 0
  have hOy : dist O y = R := T.dist_circumcenter_eq_circumradius' 1
  have hOz : dist O z = R := T.dist_circumcenter_eq_circumradius' 2
  have hO := EuclideanGeometry.trilaterateThreeAnchors_eq_self hcross O
  rw [hOx, hOy, hOz, EuclideanGeometry.trilaterateThreeAnchors_def] at hO
  set v := y - x; set w := z - x
  have hv_norm : ‖v‖ ^ 2 = c ^ 2 := by rw [← dist_eq_norm, dist_comm]
  have hw_norm : ‖w‖ ^ 2 = b ^ 2 := by rw [← dist_eq_norm]
  have hc2 : v 0 ^ 2 + v 1 ^ 2 = c ^ 2 := by rw [← fin2_norm_sq v, hv_norm]
  have hb2 : w 0 ^ 2 + w 1 ^ 2 = b ^ 2 := by rw [← fin2_norm_sq w, hw_norm]
  have ha2 : (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 = a ^ 2 := by
    rw [← EuclideanGeometry.dist_sq_eq v w, dist_eq_norm,
      show v - w = y - z by dsimp [v, w]; abel, ← dist_eq_norm]
  let D := ((b ^ 2 / 2) • EuclideanGeometry.rot90 v - (c ^ 2 / 2) • EuclideanGeometry.rot90 w)
  have hOsub : O - x = (EuclideanGeometry.planarCross v w)⁻¹ • D := by
    have hb_eq : (R ^ 2 + ‖w‖ ^ 2 - R ^ 2) / 2 = b ^ 2 / 2 := by rw [hw_norm]; ring
    have hc_eq : (R ^ 2 + ‖v‖ ^ 2 - R ^ 2) / 2 = c ^ 2 / 2 := by rw [hv_norm]; ring
    rw [← hO]; dsimp only [D]; rw [hb_eq, hc_eq]; abel
  have hD_sq : ‖D‖ ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 / 4 := by
    rw [fin2_norm_sq D]; simp only [D, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanGeometry.rot90_apply_zero, EuclideanGeometry.rot90_apply_one]
    rw [← ha2, ← hb2, ← hc2]; ring
  have hKR : EuclideanGeometry.planarCross v w ^ 2 * R ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 / 4 := by
    have hnorm_Ox : ‖O - x‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, hOx]
    rw [hOsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, hD_sq] at hnorm_Ox
    field_simp [hcross] at hnorm_Ox ⊢; linarith
  have h16 : 16 * (s * (s - a) * (s - b) * (s - c)) =
      2 * (a ^ 2) * (b ^ 2) + 2 * (b ^ 2) * (c ^ 2) + 2 * (c ^ 2) * (a ^ 2) -
        (a ^ 2) ^ 2 - (b ^ 2) ^ 2 - (c ^ 2) ^ 2 := by dsimp only [s]; ring
  have hheron_poly : 4 * EuclideanGeometry.planarCross v w ^ 2 =
      16 * (s * (s - a) * (s - b) * (s - c)) := by
    rw [EuclideanGeometry.planarCross_def, h16, ← ha2, ← hb2, ← hc2]; ring
  have hrad_pos : 0 < s * (s - a) * (s - b) * (s - c) := by
    have h4K := mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_ne_zero hcross); linarith
  have hsq_eq : (4 * R * Real.sqrt (s * (s - a) * (s - b) * (s - c))) ^ 2 = (a * b * c) ^ 2 := by
    calc (4 * R * Real.sqrt (s * (s - a) * (s - b) * (s - c))) ^ 2
        = R ^ 2 * (16 * (Real.sqrt (s * (s - a) * (s - b) * (s - c))) ^ 2) := by ring
      _ = R ^ 2 * (16 * (s * (s - a) * (s - b) * (s - c))) := by rw [Real.sq_sqrt hrad_pos.le]
      _ = R ^ 2 * (4 * EuclideanGeometry.planarCross v w ^ 2) := by rw [hheron_poly]
      _ = (a * b * c) ^ 2 := by linarith
  have hsqrt_pos : 0 < 4 * Real.sqrt (s * (s - a) * (s - b) * (s - c)) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr hrad_pos)
  have hprod_eq : 4 * R * Real.sqrt (s * (s - a) * (s - b) * (s - c)) = a * b * c := by
    nlinarith [show 0 ≤ 4 * R * Real.sqrt (s * (s - a) * (s - b) * (s - c)) by positivity,
      show 0 ≤ a * b * c by positivity]
  rw [tripleCriticalRadius_of_not_collinear hnc]
  change R = (a * b * c) / (4 * Real.sqrt (s * (s - a) * (s - b) * (s - c)))
  rw [eq_div_iff hsqrt_pos.ne']; linarith

/-- Finite set of critical radii in `[rMin, rMax]` for `a` (Lemma 5). -/
noncomputable def criticalRadiusSet (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (rMin rMax : ℝ) : Finset ℝ := by
  classical
  let pairs := a.offDiag.image (fun p ↦ pairCriticalRadius p.1 p.2)
  let triples := ((a ×ˢ (a ×ˢ a)).filter fun q ↦ q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2).image
    fun q ↦ tripleCriticalRadius q.1 q.2.1 q.2.2
  exact ({rMin, rMax} : Finset ℝ) ∪ (pairs ∪ triples).filter (fun r ↦ r ∈ Set.Icc rMin rMax)

/-- Membership characterization for `criticalRadiusSet`. -/
@[simp]
lemma mem_criticalRadiusSet_iff {a : Finset (EuclideanSpace ℝ (Fin 2))} {rMin rMax r : ℝ} :
    r ∈ criticalRadiusSet a rMin rMax ↔
      r = rMin ∨ r = rMax ∨
        (r ∈ Set.Icc rMin rMax ∧
          ((∃ x ∈ a, ∃ y ∈ a, x ≠ y ∧ pairCriticalRadius x y = r) ∨
            (∃ x ∈ a, ∃ y ∈ a, ∃ z ∈ a,
              x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ tripleCriticalRadius x y z = r))) := by
  classical
  simp only [criticalRadiusSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_image, Finset.mem_offDiag, Finset.mem_product]
  constructor
  · rintro ((rfl | rfl) | ⟨(⟨⟨x, y⟩, ⟨hx, hy, hne⟩, rfl⟩ |
        ⟨⟨x, y, z⟩, ⟨⟨hx, hy, hz⟩, hxy, hxz, hyz⟩, rfl⟩), hIcc⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hIcc, Or.inl ⟨x, hx, y, hy, hne, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨hIcc, Or.inr ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, rfl⟩⟩)
  · rintro (rfl | rfl | ⟨hIcc, ⟨x, hx, y, hy, hxy, rfl⟩ |
        ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, rfl⟩⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨Or.inl ⟨(x, y), ⟨hx, hy, hxy⟩, rfl⟩, hIcc⟩
    · exact Or.inr ⟨Or.inr ⟨(x, y, z), ⟨⟨hx, hy, hz⟩, hxy, hxz, hyz⟩, rfl⟩, hIcc⟩

lemma left_mem_criticalRadiusSet (a : Finset (EuclideanSpace ℝ (Fin 2))) (rMin rMax : ℝ) :
    rMin ∈ criticalRadiusSet a rMin rMax := by classical simp [criticalRadiusSet]

lemma right_mem_criticalRadiusSet (a : Finset (EuclideanSpace ℝ (Fin 2))) (rMin rMax : ℝ) :
    rMax ∈ criticalRadiusSet a rMin rMax := by classical simp [criticalRadiusSet]

lemma pairCriticalRadius_mem_criticalRadiusSet {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax : ℝ} {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) (hy : y ∈ a) (hne : x ≠ y)
    (hIcc : pairCriticalRadius x y ∈ Set.Icc rMin rMax) :
    pairCriticalRadius x y ∈ criticalRadiusSet a rMin rMax := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩), hIcc⟩)

lemma tripleCriticalRadius_mem_criticalRadiusSet {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax : ℝ} {x y z : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) (hy : y ∈ a) (hz : z ∈ a)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hIcc : tripleCriticalRadius x y z ∈ Set.Icc rMin rMax) :
    tripleCriticalRadius x y z ∈ criticalRadiusSet a rMin rMax := by
  classical
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, hIcc⟩)
  exact Finset.mem_image.mpr ⟨(x, y, z), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hy, hz⟩⟩, hxy, hxz, hyz⟩, rfl⟩

lemma mem_criticalRadiusSet_mem_Icc {a : Finset (EuclideanSpace ℝ (Fin 2))} {rMin rMax r : ℝ}
    (hle : rMin ≤ rMax) (hr : r ∈ criticalRadiusSet a rMin rMax) :
    r ∈ Set.Icc rMin rMax := by
  classical
  simp only [criticalRadiusSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter] at hr
  rcases hr with (rfl | rfl) | ⟨_, hIcc⟩ <;> [exact ⟨le_rfl, hle⟩; exact ⟨hle, le_rfl⟩; exact hIcc]

/-- Ordered sequence `{r^*_l}` of critical radii in `[rMin, rMax]`. -/
noncomputable def sortedCriticalRadii (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (rMin rMax : ℝ) : List ℝ := (criticalRadiusSet a rMin rMax).sort (· ≤ ·)

lemma sortedCriticalRadii_def (a : Finset (EuclideanSpace ℝ (Fin 2))) (rMin rMax : ℝ) :
    sortedCriticalRadii a rMin rMax = (criticalRadiusSet a rMin rMax).sort (· ≤ ·) := by rfl

lemma sortedLT_sortedCriticalRadii (a : Finset (EuclideanSpace ℝ (Fin 2))) (rMin rMax : ℝ) :
    (sortedCriticalRadii a rMin rMax).SortedLT := Finset.sortedLT_sort _

@[simp]
lemma mem_sortedCriticalRadii_iff {a : Finset (EuclideanSpace ℝ (Fin 2))} {rMin rMax r : ℝ} :
    r ∈ sortedCriticalRadii a rMin rMax ↔ r ∈ criticalRadiusSet a rMin rMax := Finset.mem_sort _

theorem disjoint_Ioo_criticalRadiusSet_of_adj {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax : ℝ} {l : ℕ} (hl : l + 1 < (sortedCriticalRadii a rMin rMax).length) :
    let L := sortedCriticalRadii a rMin rMax
    L[l] < L[l + 1] ∧ Disjoint (Set.Ioo L[l] L[l + 1]) (criticalRadiusSet a rMin rMax : Set ℝ) := by
  intro L
  have hsort := sortedLT_sortedCriticalRadii a rMin rMax
  refine ⟨List.sortedLT_iff_getElem_lt_getElem_of_lt.mp hsort (Nat.lt_succ_self l),
    Set.disjoint_left.mpr fun r hr hmem ↦ ?_⟩
  rcases List.mem_iff_getElem.mp (mem_sortedCriticalRadii_iff.mpr hmem) with ⟨k, hk, rfl⟩
  rcases lt_or_ge k (l + 1) with hklt | hkge
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hklt) with rfl | hkl'
    · exact hr.1.ne rfl
    · have := List.sortedLT_iff_getElem_lt_getElem_of_lt.mp hsort
        (hi := hk) (hj := Nat.lt_of_succ_lt hl) hkl'; linarith [hr.1]
  · rcases eq_or_lt_of_le hkge with rfl | hkgt
    · exact hr.2.ne rfl
    · have := List.sortedLT_iff_getElem_lt_getElem_of_lt.mp hsort
        (hi := hl) (hj := hk) hkgt; linarith [hr.2]

theorem dist_ne_two_mul_on_Ioo {a : Finset (EuclideanSpace ℝ (Fin 2))} {rMin rMax r_l r_r : ℝ}
    (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) (hy : y ∈ a) (hne : x ≠ y)
    {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) : dist x y ≠ 2 * r := by
  intro heq
  have hpair : pairCriticalRadius x y = r := by rw [pairCriticalRadius_def, heq]; ring
  exact Set.disjoint_left.mp hdisj hr (hpair ▸ pairCriticalRadius_mem_criticalRadiusSet hx hy hne
    ⟨by linarith [hr.1], by linarith [hr.2]⟩)

theorem dist_lt_two_mul_const_on_Ioo {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) (hy : y ∈ a) (hne : x ≠ y)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    dist x y < 2 * r₁ ↔ dist x y < 2 * r₂ := by
  have haux : ∀ u v : ℝ, u ∈ Set.Ioo r_l r_r → v ∈ Set.Ioo r_l r_r →
      dist x y < 2 * u → dist x y < 2 * v := fun u v hu hv hlt ↦ by
    by_contra hle; push Not at hle
    have hgt : 2 * v < dist x y :=
      lt_of_le_of_ne hle (dist_ne_two_mul_on_Ioo hlo hhi hdisj hx hy hne hv).symm
    have hmid : pairCriticalRadius x y ∈ Set.Ioo r_l r_r :=
      ⟨by rw [pairCriticalRadius_def]; linarith [hv.1],
       by rw [pairCriticalRadius_def]; linarith [hu.2]⟩
    exact Set.disjoint_left.mp hdisj hmid (pairCriticalRadius_mem_criticalRadiusSet hx hy hne
      ⟨by linarith [hmid.1], by linarith [hmid.2]⟩)
  exact ⟨haux r₁ r₂ hr₁ hr₂, haux r₂ r₁ hr₂ hr₁⟩

theorem no_three_cospherical_on_Ioo {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x y z : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) (hy : y ∈ a) (hz : z ∈ a)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) :
    ¬ ∃ p : EuclideanSpace ℝ (Fin 2), dist p x = r ∧ dist p y = r ∧ dist p z = r := by
  rintro ⟨p, hpx, hpy, hpz⟩
  have htr : tripleCriticalRadius x y z = r :=
    (tripleCriticalRadius_eq_of_dist_eq hxy hyz hxz hpx hpy hpz).symm
  exact Set.disjoint_left.mp hdisj hr (htr ▸
    tripleCriticalRadius_mem_criticalRadiusSet hx hy hz hxy hxz hyz
      (by rw [htr]; exact ⟨by linarith [hr.1, hlo], by linarith [hr.2, hhi]⟩))

lemma sign_const_on_Ioo_of_continuousOn_ne_zero {f : ℝ → ℝ} {r_l r_r : ℝ}
    (hcont : ContinuousOn f (Set.Ioo r_l r_r)) (hne : ∀ r ∈ Set.Ioo r_l r_r, f r ≠ 0)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    Real.sign (f r₁) = Real.sign (f r₂) := by
  have haux : ∀ u v : ℝ, u ∈ Set.Ioo r_l r_r → v ∈ Set.Ioo r_l r_r → u ≤ v →
      Real.sign (f u) = Real.sign (f v) := fun u v hu hv huv ↦ by
    have hsub : Set.Icc u v ⊆ Set.Ioo r_l r_r := fun t ht ↦
      ⟨lt_of_lt_of_le hu.1 ht.1, lt_of_le_of_lt ht.2 hv.2⟩
    rcases lt_or_gt_of_ne (hne u hu) with hu_n | hu_p <;>
      rcases lt_or_gt_of_ne (hne v hv) with hv_n | hv_p
    · rw [Real.sign_of_neg hu_n, Real.sign_of_neg hv_n]
    · rcases intermediate_value_Icc huv (hcont.mono hsub) ⟨hu_n.le, hv_p.le⟩ with ⟨c, hc, hfc⟩
      exact absurd hfc (hne c (hsub hc))
    · rcases intermediate_value_Icc' huv (hcont.mono hsub) ⟨hv_n.le, hu_p.le⟩ with ⟨c, hc, hfc⟩
      exact absurd hfc (hne c (hsub hc))
    · rw [Real.sign_of_pos hu_p, Real.sign_of_pos hv_p]
  rcases le_total r₁ r₂ with h | h
  · exact haux r₁ r₂ hr₁ hr₂ h
  · exact (haux r₂ r₁ hr₂ hr₁ h).symm

lemma neg_of_sign_eq_of_neg {u v : ℝ} (h : Real.sign u = Real.sign v) (hu : u < 0) :
    v < 0 := by
  rw [Real.sign_of_neg hu] at h
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · exact hv
  · simp at h
  · rw [Real.sign_of_pos hv] at h; norm_num at h

lemma pos_of_sign_eq_of_pos {u v : ℝ} (h : Real.sign u = Real.sign v) (hu : 0 < u) :
    0 < v := by
  rw [Real.sign_of_pos hu] at h
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [Real.sign_of_neg hv] at h; norm_num at h
  · simp at h
  · exact hv

private lemma ite_one_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℝ) else 0) = if Q then 1 else 0 := by
  by_cases hp : P
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hp hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd (h.mp hp) hn]
  · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hp,
      ite_eq_right_iff.mpr fun hn ↦ absurd (h.mpr hn) hp]

lemma isRelevantPoint_mono_of_sign_eq {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    (hva : v ⊆ a) {p q : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hz_le : ∀ z ∈ v, dist p z = r₁ → dist q z ≤ r₂)
    (hz_ge : ∀ z ∈ a \ v, dist p z = r₁ → r₂ ≤ dist q z)
    (hsign : ∀ z ∈ a, dist p z ≠ r₁ → Real.sign (dist p z - r₁) = Real.sign (dist q z - r₂))
    (hrel : IsRelevantPoint a v r₁ p) : IsRelevantPoint a v r₂ q := by
  rw [isRelevantPoint_iff] at hrel ⊢
  refine ⟨fun z hzv ↦ ?_, fun z hzav ↦ ?_⟩
  · by_cases heq : dist p z = r₁
    · exact hz_le z hzv heq
    · linarith [neg_of_sign_eq_of_neg (hsign z (hva hzv) heq)
        (sub_neg.mpr (lt_of_le_of_ne (hrel.1 z hzv) heq))]
  · by_cases heq : dist p z = r₁
    · exact hz_ge z hzav heq
    · linarith [pos_of_sign_eq_of_pos (hsign z (Finset.mem_sdiff.mp hzav).1 heq)
        (sub_pos.mpr (lt_of_le_of_ne (hrel.2 z hzav) (Ne.symm heq)))]

lemma circleInterPointSigned_dist_sign_const_on_Ioo
    {a : Finset (EuclideanSpace ℝ (Fin 2))} {rMin rMax r_l r_r : ℝ}
    (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x y z : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) (hy : y ∈ a) (hz : z ∈ a)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (isPos : Bool)
    (hlt_all : ∀ r ∈ Set.Ioo r_l r_r, dist x y < 2 * r)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    Real.sign (dist (circleInterPointSigned x y r₁ isPos) z - r₁) =
      Real.sign (dist (circleInterPointSigned x y r₂ isPos) z - r₂) := by
  have hIoo_pos : Set.Ioo r_l r_r ⊆ Set.Ioi 0 := fun r hr ↦
    Set.mem_Ioi.mpr (by linarith [hr.1, hrMin, hlo])
  have hcont : ContinuousOn (fun r ↦ dist (circleInterPointSigned x y r isPos) z - r)
      (Set.Ioo r_l r_r) :=
    ((continuous_id.dist continuous_const).comp_continuousOn
      ((continuousOn_circleInterPointSigned x y isPos).mono hIoo_pos)).sub continuousOn_id
  refine sign_const_on_Ioo_of_continuousOn_ne_zero hcont (fun r hr hzero ↦ ?_) hr₁ hr₂
  exact no_three_cospherical_on_Ioo hlo hhi hdisj hx hy hz hxy hxz hyz hr
    ⟨circleInterPointSigned x y r isPos,
      dist_circleInterPointSigned_left isPos hxy (hIoo_pos hr) (hlt_all r hr).le,
      dist_circleInterPointSigned_right isPos hxy (hIoo_pos hr) (hlt_all r hr).le,
      sub_eq_zero.mp hzero⟩

theorem circleInterPointPos_dist_sign_const_on_Ioo {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x y z : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) (hy : y ∈ a) (hz : z ∈ a)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hlt_all : ∀ r ∈ Set.Ioo r_l r_r, dist x y < 2 * r)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    Real.sign (dist (circleInterPointPos x y r₁) z - r₁) =
      Real.sign (dist (circleInterPointPos x y r₂) z - r₂) := by
  simpa [circleInterPointSigned_def] using
    circleInterPointSigned_dist_sign_const_on_Ioo hrMin hlo hhi hdisj hx hy hz hxy hxz hyz true
      hlt_all hr₁ hr₂

theorem circleInterPointNeg_dist_sign_const_on_Ioo {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x y z : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) (hy : y ∈ a) (hz : z ∈ a)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hlt_all : ∀ r ∈ Set.Ioo r_l r_r, dist x y < 2 * r)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    Real.sign (dist (circleInterPointNeg x y r₁) z - r₁) =
      Real.sign (dist (circleInterPointNeg x y r₂) z - r₂) := by
  simpa [circleInterPointSigned_def] using
    circleInterPointSigned_dist_sign_const_on_Ioo hrMin hlo hhi hdisj hx hy hz hxy hxz hyz false
      hlt_all hr₁ hr₂

lemma isRelevantPoint_circleInterSigned_iff_on_Ioo
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) (hy : y ∈ a) (hne : x ≠ y) (isPos : Bool)
    (hlt_all : ∀ r ∈ Set.Ioo r_l r_r, dist x y < 2 * r)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    IsRelevantPoint a v r₁ (circleInterPointSigned x y r₁ isPos) ↔
      IsRelevantPoint a v r₂ (circleInterPointSigned x y r₂ isPos) := by
  have haux : ∀ u w : ℝ, u ∈ Set.Ioo r_l r_r → w ∈ Set.Ioo r_l r_r →
      IsRelevantPoint a v u (circleInterPointSigned x y u isPos) →
      IsRelevantPoint a v w (circleInterPointSigned x y w isPos) := fun u w hu hw ↦ by
    have hup : 0 < u := by linarith [hu.1, hrMin, hlo]
    have hwp : 0 < w := by linarith [hw.1, hrMin, hlo]
    have hne_z : ∀ z ∈ a, z ≠ x → z ≠ y → dist (circleInterPointSigned x y u isPos) z ≠ u :=
      fun z hza hzx hzy heq ↦ no_three_cospherical_on_Ioo hlo hhi hdisj hx hy hza hne
        hzx.symm hzy.symm hu ⟨circleInterPointSigned x y u isPos,
          dist_circleInterPointSigned_left isPos hne hup (hlt_all u hu).le,
          dist_circleInterPointSigned_right isPos hne hup (hlt_all u hu).le, heq⟩
    refine isRelevantPoint_mono_of_sign_eq hva (fun z hzv heq ↦ ?_) (fun z hzav heq ↦ ?_)
      (fun z hza hne' ↦ ?_)
    · rcases eq_or_ne z x with rfl | hzx
      · exact (dist_circleInterPointSigned_left isPos hne hwp (hlt_all w hw).le).le
      · rcases eq_or_ne z y with rfl | hzy
        · exact (dist_circleInterPointSigned_right isPos hne hwp (hlt_all w hw).le).le
        · exact absurd heq (hne_z z (hva hzv) hzx hzy)
    · rcases eq_or_ne z x with rfl | hzx
      · exact (dist_circleInterPointSigned_left isPos hne hwp (hlt_all w hw).le).ge
      · rcases eq_or_ne z y with rfl | hzy
        · exact (dist_circleInterPointSigned_right isPos hne hwp (hlt_all w hw).le).ge
        · exact absurd heq (hne_z z (Finset.mem_sdiff.mp hzav).1 hzx hzy)
    · by_cases hzx : z = x
      · subst hzx
        exact absurd (dist_circleInterPointSigned_left isPos hne hup (hlt_all u hu).le) hne'
      · by_cases hzy : z = y
        · subst hzy
          exact absurd (dist_circleInterPointSigned_right isPos hne hup (hlt_all u hu).le) hne'
        · exact circleInterPointSigned_dist_sign_const_on_Ioo hrMin hlo hhi hdisj hx hy hza hne
            (Ne.symm hzx) (Ne.symm hzy) isPos hlt_all hu hw
  exact ⟨haux r₁ r₂ hr₁ hr₂, haux r₂ r₁ hr₂ hr₁⟩

theorem relevantIPBool_pos_const_on_Ioo {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) (hy : y ∈ a) (hne : x ≠ y)
    (hlt_all : ∀ r ∈ Set.Ioo r_l r_r, dist x y < 2 * r)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    relevantIPBool a v r₁ (circleInterPointPos x y r₁) =
      relevantIPBool a v r₂ (circleInterPointPos x y r₂) := by
  classical
  have hiff := isRelevantPoint_circleInterSigned_iff_on_Ioo hva hrMin hlo hhi hdisj
    hx hy hne true hlt_all hr₁ hr₂
  simp only [circleInterPointSigned_def, ↓reduceIte] at hiff
  simp only [relevantIPBool_def, hiff]

theorem relevantIPBool_neg_const_on_Ioo {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) (hy : y ∈ a) (hne : x ≠ y)
    (hlt_all : ∀ r ∈ Set.Ioo r_l r_r, dist x y < 2 * r)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    relevantIPBool a v r₁ (circleInterPointNeg x y r₁) =
      relevantIPBool a v r₂ (circleInterPointNeg x y r₂) := by
  classical
  have hiff := isRelevantPoint_circleInterSigned_iff_on_Ioo hva hrMin hlo hhi hdisj
    hx hy hne false hlt_all hr₁ hr₂
  simp only [circleInterPointSigned_def, Bool.false_eq_true, ↓reduceIte] at hiff
  simp only [relevantIPBool_def, hiff]

theorem nonEmptyRelevantIPBool_pos_const_on_Ioo {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) (hy : y ∈ a) (hne : x ≠ y)
    (hlt_all : ∀ r ∈ Set.Ioo r_l r_r, dist x y < 2 * r)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    nonEmptyRelevantIPBool a r₁ (circleInterPointPos x y r₁) =
      nonEmptyRelevantIPBool a r₂ (circleInterPointPos x y r₂) := by
  simp_rw [nonEmptyRelevantIPBool_eq_relevantIPBool_empty]
  exact relevantIPBool_pos_const_on_Ioo (Finset.empty_subset a) hrMin hlo hhi hdisj
    hx hy hne hlt_all hr₁ hr₂

theorem nonEmptyRelevantIPBool_neg_const_on_Ioo {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) (hy : y ∈ a) (hne : x ≠ y)
    (hlt_all : ∀ r ∈ Set.Ioo r_l r_r, dist x y < 2 * r)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    nonEmptyRelevantIPBool a r₁ (circleInterPointNeg x y r₁) =
      nonEmptyRelevantIPBool a r₂ (circleInterPointNeg x y r₂) := by
  simp_rw [nonEmptyRelevantIPBool_eq_relevantIPBool_empty]
  exact relevantIPBool_neg_const_on_Ioo (Finset.empty_subset a) hrMin hlo hhi hdisj
    hx hy hne hlt_all hr₁ hr₂

/-- Unconditional relevance indicator `δ_{r,v}(x, y, ±) ∈ {0, 1}` (`prior.tex:727-732`). -/
noncomputable def relevantCircleInterBool (a v : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool) : ℝ := by
  classical
  exact if x ∈ a ∧ y ∈ a ∧ x ≠ y ∧ 0 < r ∧ dist x y < 2 * r ∧
      IsRelevantPoint a v r (circleInterPointSigned x y r isPos) then 1 else 0

lemma relevantCircleInterBool_def (a v : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool) :
    relevantCircleInterBool a v r x y isPos =
      by
        classical
        exact if x ∈ a ∧ y ∈ a ∧ x ≠ y ∧ 0 < r ∧ dist x y < 2 * r ∧
            IsRelevantPoint a v r (circleInterPointSigned x y r isPos) then 1 else 0 := by rfl

/-- Unconditional relevance indicator for `nonEmptyPos a r` (`prior.tex:676-679, 727-732`). -/
noncomputable def nonEmptyRelevantCircleInterBool (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool) : ℝ := by
  classical
  exact if x ∈ a ∧ y ∈ a ∧ x ≠ y ∧ 0 < r ∧ dist x y < 2 * r ∧
      IsNonEmptyRelevantPoint a r (circleInterPointSigned x y r isPos) then 1 else 0

lemma nonEmptyRelevantCircleInterBool_def (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool) :
    nonEmptyRelevantCircleInterBool a r x y isPos =
      by
        classical
        exact if x ∈ a ∧ y ∈ a ∧ x ≠ y ∧ 0 < r ∧ dist x y < 2 * r ∧
            IsNonEmptyRelevantPoint a r (circleInterPointSigned x y r isPos) then 1 else 0 := by rfl

theorem relevantCircleInterBool_const_on_Ioo {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    (hva : v ⊆ a) {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    relevantCircleInterBool a v r₁ x y isPos = relevantCircleInterBool a v r₂ x y isPos := by
  classical
  have hr1 : 0 < r₁ := by linarith [hr₁.1, hrMin, hlo]
  have hr2 : 0 < r₂ := by linarith [hr₂.1, hrMin, hlo]
  rw [relevantCircleInterBool_def, relevantCircleInterBool_def]
  refine ite_one_zero_congr ?_
  by_cases hbase : x ∈ a ∧ y ∈ a ∧ x ≠ y
  · rcases hbase with ⟨hx, hy, hne⟩
    have hlt_iff := dist_lt_two_mul_const_on_Ioo hlo hhi hdisj hx hy hne hr₁ hr₂
    by_cases hlt1 : dist x y < 2 * r₁
    · have hrel := isRelevantPoint_circleInterSigned_iff_on_Ioo hva hrMin hlo hhi hdisj
        hx hy hne isPos (fun r hr ↦
          (dist_lt_two_mul_const_on_Ioo hlo hhi hdisj hx hy hne hr₁ hr).mp hlt1)
        hr₁ hr₂
      exact ⟨fun ⟨_, _, _, _, _, h⟩ ↦ ⟨hx, hy, hne, hr2, hlt_iff.mp hlt1, hrel.mp h⟩,
        fun ⟨_, _, _, _, _, h⟩ ↦ ⟨hx, hy, hne, hr1, hlt1, hrel.mpr h⟩⟩
    · have hlt2 : ¬ dist x y < 2 * r₂ := mt hlt_iff.mpr hlt1
      exact iff_of_false (fun ⟨_, _, _, _, h, _⟩ ↦ hlt1 h) (fun ⟨_, _, _, _, h, _⟩ ↦ hlt2 h)
  · exact iff_of_false (fun ⟨hx, hy, hne, _⟩ ↦ hbase ⟨hx, hy, hne⟩)
      (fun ⟨hx, hy, hne, _⟩ ↦ hbase ⟨hx, hy, hne⟩)

theorem nonEmptyRelevantCircleInterBool_const_on_Ioo {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    nonEmptyRelevantCircleInterBool a r₁ x y isPos =
      nonEmptyRelevantCircleInterBool a r₂ x y isPos := by
  classical
  have h1 : nonEmptyRelevantCircleInterBool a r₁ x y isPos =
      relevantCircleInterBool a ∅ r₁ x y isPos := by
    rw [nonEmptyRelevantCircleInterBool_def, relevantCircleInterBool_def]
    exact ite_one_zero_congr (by simp [isRelevantPoint_iff, isNonEmptyRelevantPoint_iff])
  have h2 : nonEmptyRelevantCircleInterBool a r₂ x y isPos =
      relevantCircleInterBool a ∅ r₂ x y isPos := by
    rw [nonEmptyRelevantCircleInterBool_def, relevantCircleInterBool_def]
    exact ite_one_zero_congr (by simp [isRelevantPoint_iff, isNonEmptyRelevantPoint_iff])
  rw [h1, h2]
  exact relevantCircleInterBool_const_on_Ioo (Finset.empty_subset a) hrMin hlo hhi hdisj
    x y isPos hr₁ hr₂

end CriticalRadii

end Papers.arxiv_2512_05539
