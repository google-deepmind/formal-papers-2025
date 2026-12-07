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

public import Papers.arxiv_2509_10460.PLambdaPoints

import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Cyclic Quadrilateral Corollaries, Dimensional Shadows, and Counterexamples

This module formalizes the geometric specializations of Theorem 2.2 and related remarks and
formalization notes in Sections 1 and 2 of Dylan Wyrzykowski, *"Cycling along Euler road"*
(`arXiv:2509.10460v2`):

1. **Cyclic quadrilaterals ($d = 2, n = 4$)**: the Poncelet/Euler point $E = P_{1/2}^4$, the
   nine-point circles of the four sub-triangles (for $\lambda = 1/2$, passing through $E$), the
   centroids of the four sub-triangles (for $\lambda = 1/3$, centered at the quadrilateral
   centroid $G = P_{1/4}^4$), and the unit circle through the four sub-triangle orthocenters
   together with concurrency of the lines $A_i H_i$ at $E$ (Section 1 Eq. 1.2 and Section 2,
   $\lambda = 1$).
2. **Equatorial shadows**: isometric embeddings $\mathbb{R}^{d_1} \hookrightarrow \mathbb{R}^{d_2}$
   ($d_1 \le d_2$) realize lower-dimensional cyclic polygons, $P_\lambda$ points, homothety centers,
   and Euler lines as shadows of higher-dimensional configurations (Section 2).
3. **Counterexamples and non-vacuity witness**: an explicit inscribed triangle demonstrating that
   parts 3 and 4 of Theorem 2.2 fail at $\lambda = -1$, an explicit orthocentric tetrahedron
   demonstrating that the Monge point/orthocenter in $\mathbb{R}^3$ is $P_{1/2}$ rather than $P_1$
   (Section 2, Footnote 2), and a non-degenerate inscribed pentagon witness confirming
   joint satisfiability of the main theorem's hypotheses.

## Main declarations

- `subTriangle`: the non-degenerate sub-triangle formed by omitting vertex `i` of a cyclic
  quadrilateral with distinct vertices.
- `subTriangle_ninePointCircle_eq`, `subTriangle_ninePointCircle_center_eq`: identification of
  each sub-triangle's Mathlib `ninePointCircle` with $\mathbb{S}^1(P_{1/2, i}^3, 1/2)$.
- `cyclicQuad_ninePointCenters_on_circle`: the $(\lambda, n, d) = (1/2, 4, 2)$ corollary for
  sub-triangle nine-point circles and the Poncelet/Euler point $E = P_{1/2}^4$ (Footnote 4 &
  Figure 2).
- `subTriangle_centroid_eq`, `cyclicQuad_centroids_on_circle`: the $(\lambda, n, d) = (1/3, 4, 2)$
  corollary for sub-triangle centroids and the quadrilateral centroid $G = P_{1/4}^4$.
- `cyclicQuad_orthocenters_on_unit_circle`: Eq. (1.2) and the $(\lambda, n, d) = (1, 4, 2)$
  corollary for sub-triangle orthocenters and lines $A_i H_i$.
- `equatorialEmbed`, `pLambdaPoint_equatorialEmbed`, `homothetyCenter_equatorialEmbed`,
  `eulerLine_equatorialEmbed`: equatorial embedding of lower-dimensional configurations into
  higher dimensions.
- `cexVertices_no_homothety_neg_one`, `cexVertices_lines_disjoint_neg_one`,
  `cexVertices_not_theorem_2_2_parts_3_4`: counterexamples at $\lambda = -1$ for Theorem 2.2
  parts 3 and 4.
- `orthocentricTetrahedron`, `orthocentricTetrahedron_mongePoint_mem_altitude`,
  `orthocentricTetrahedron_mongePoint_eq_half_ne_one`: Footnote-2 orthocentric tetrahedron
  counterexample showing $M = P_{1/2} \neq P_1$ for $d = 3$.
- `sampleInscribedPentagon_inscribed`, `sampleInscribedPentagon_nondegenerate`: intended-domain
  joint non-vacuity witness.

## Source correspondence

- Section 1, Eq. (1.2): `cyclicQuad_orthocenters_on_unit_circle`.
- Section 2, cyclic quadrilateral corollaries (`(\lambda, n, d) = (1/2, 4, 2)`, `(1/3, 4, 2)`,
  and `(1, 4, 2)`): `cyclicQuad_ninePointCenters_on_circle`, `cyclicQuad_centroids_on_circle`,
  `cyclicQuad_orthocenters_on_unit_circle`.
- Section 2, lower-dimensional shadows: `equatorialEmbed`, `pLambdaPoint_equatorialEmbed`,
  `subPolygonPLambdaPoint_equatorialEmbed`, `homothetyCenter_equatorialEmbed`,
  `eulerLine_equatorialEmbed`.
-/

public section

namespace Papers.arxiv_2509_10460

open AffineSubspace Finset

/-- The non-degenerate sub-triangle $A_0 A_1 A_2 A_3 \setminus A_i$ of a cyclic quadrilateral
with pairwise distinct vertices on the unit circle. -/
def subTriangle {A : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hA : Function.Injective A) (hS : IsInscribedUnitSphere A) (i : Fin 4) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨subPolygon A i,
    affineIndependent_of_isInscribedUnitSphere (hA.comp (Fin.succAbove_right_injective))
      (hS.subPolygon i)⟩

/-- Each sub-triangle of a cyclic quadrilateral has orthocenter equal to $P_{1, i}^3$. -/
theorem subTriangle_orthocenter_eq {A : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hA : Function.Injective A) (hS : IsInscribedUnitSphere A) (i : Fin 4) :
    (subTriangle hA hS i).orthocenter = subPolygonPLambdaPoint A 1 i := by
  rw [subPolygonPLambdaPoint_def]
  exact (pLambdaPoint_one_eq_triangle_orthocenter (subTriangle hA hS i) (hS.subPolygon i)).symm

/-- Each sub-triangle of a cyclic quadrilateral has nine-point circle centered at
$P_{1/2, i}^3$ with radius $1/2$. -/
theorem subTriangle_ninePointCircle_eq {A : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hA : Function.Injective A) (hS : IsInscribedUnitSphere A) (i : Fin 4) :
    (subTriangle hA hS i).ninePointCircle =
      EuclideanGeometry.Sphere.mk (subPolygonPLambdaPoint A (1 / 2) i) (1 / 2) := by
  rw [subPolygonPLambdaPoint_def]
  exact triangle_ninePointCircle_eq_sphere (subTriangle hA hS i) (hS.subPolygon i)

/-- Each sub-triangle of a cyclic quadrilateral has nine-point center equal to
$P_{1/2, i}^3$. -/
theorem subTriangle_ninePointCircle_center_eq {A : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hA : Function.Injective A) (hS : IsInscribedUnitSphere A) (i : Fin 4) :
    (subTriangle hA hS i).ninePointCircle.center = subPolygonPLambdaPoint A (1 / 2) i := by
  rw [subPolygonPLambdaPoint_def]
  exact (pLambdaPoint_half_eq_triangle_ninePointCenter (subTriangle hA hS i)
    (hS.subPolygon i)).symm

/-- Section 2 (`(\lambda, n, d) = (1/2, 4, 2)`, Footnote 4 & Figure 2 of `arXiv:2509.10460v2`):
for a cyclic quadrilateral $A_0 A_1 A_2 A_3$ on the unit circle, the nine-point centers $N_i$ of
the four sub-triangles lie on the circle of radius $1/2$ centered at the Poncelet/Euler point
$E = P_{1/2}^4$, the nine-point circles of all four sub-triangles pass through $E$, the homothety
$\Phi_{\mathbf{T}}^{-1/2}$ centered at $\mathbf{T} = P_{1/3}^4$ maps $A_i$ to $N_i$, and the
lines $A_i N_i$ concur at $\mathbf{T} = P_{1/3}^4$. -/
theorem cyclicQuad_ninePointCenters_on_circle {A : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hA : Function.Injective A) (hS : IsInscribedUnitSphere A) :
    (∀ i : Fin 4,
      (subTriangle hA hS i).ninePointCircle.center ∈
        Metric.sphere (pLambdaPoint A (1 / 2)) (1 / 2)) ∧
    (∀ i : Fin 4,
      pLambdaPoint A (1 / 2) ∈ (subTriangle hA hS i).ninePointCircle) ∧
    (∀ i : Fin 4,
      AffineMap.homothety (pLambdaPoint A (1 / 3)) (-(1 / 2 : ℝ)) (A i) =
        (subTriangle hA hS i).ninePointCircle.center) ∧
    (∀ i : Fin 4,
      pLambdaPoint A (1 / 3) ∈
        line[ℝ, A i, (subTriangle hA hS i).ninePointCircle.center]) := by
  have hT : pLambdaPoint A (1 / 3) = homothetyCenter A (1 / 2) := by
    simp only [homothetyCenter_def]
    norm_num
  have hne : (1 / 2 : ℝ) ≠ -1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [subTriangle_ninePointCircle_center_eq hA hS i]
    simpa using subPolygonPLambdaPoint_mem_sphere hS (1 / 2) i
  · intro i
    rw [subTriangle_ninePointCircle_eq hA hS i, EuclideanGeometry.mem_sphere]
    have hmem := pLambdaPoint_mem_subPolygon_sphere hS (1 / 2) i
    rw [Metric.mem_sphere, abs_of_pos (by norm_num)] at hmem
    exact hmem
  · intro i
    rw [subTriangle_ninePointCircle_center_eq hA hS i, hT]
    exact homothety_maps_vertices_to_subPolygonPLambda A hne i
  · intro i
    rw [subTriangle_ninePointCircle_center_eq hA hS i, hT]
    exact (lines_concur_on_eulerLine A hne).2 i

/-- Each sub-triangle of a cyclic quadrilateral has centroid equal to $P_{1/3, i}^3$. -/
theorem subTriangle_centroid_eq {A : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hA : Function.Injective A) (hS : IsInscribedUnitSphere A) (i : Fin 4) :
    (subTriangle hA hS i).centroid = subPolygonPLambdaPoint A (1 / 3) i := by
  rw [Affine.Simplex.centroid, subPolygonPLambdaPoint_def,
    ← pLambdaPoint_inv_nat_eq_centroid (by decide : 0 < 3) (subTriangle hA hS i).points]
  norm_num
  rfl

/-- Section 2 (`(\lambda, n, d) = (1/3, 4, 2)` of `arXiv:2509.10460v2`): for a cyclic
quadrilateral $A_0 A_1 A_2 A_3$ on the unit circle, the centroids $G_i$ of the four sub-triangles
lie on the circle of radius $1/3$ centered at $P_{1/3}^4$, each circle $\mathbb{S}^1(G_i, 1/3)$
passes through $P_{1/3}^4$, the homothety $\Phi_G^{-1/3}$ centered at the quadrilateral's
centroid $G = P_{1/4}^4$ maps $A_i$ to $G_i$, and the lines $A_i G_i$ concur at $G$. -/
theorem cyclicQuad_centroids_on_circle {A : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hA : Function.Injective A) (hS : IsInscribedUnitSphere A) :
    (∀ i : Fin 4,
      (subTriangle hA hS i).centroid ∈ Metric.sphere (pLambdaPoint A (1 / 3)) (1 / 3)) ∧
    (∀ i : Fin 4,
      pLambdaPoint A (1 / 3) ∈ Metric.sphere (subTriangle hA hS i).centroid (1 / 3)) ∧
    (∀ i : Fin 4,
      AffineMap.homothety (Finset.univ.centroid ℝ A) (-(1 / 3 : ℝ)) (A i) =
        (subTriangle hA hS i).centroid) ∧
    (∀ i : Fin 4,
      Finset.univ.centroid ℝ A ∈ line[ℝ, A i, (subTriangle hA hS i).centroid]) := by
  have hG : Finset.univ.centroid ℝ A = homothetyCenter A (1 / 3) := by
    rw [← pLambdaPoint_inv_nat_eq_centroid (by decide : 0 < 4) A, homothetyCenter_def]
    norm_num
  have hne : (1 / 3 : ℝ) ≠ -1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [subTriangle_centroid_eq hA hS i]
    simpa using subPolygonPLambdaPoint_mem_sphere hS (1 / 3) i
  · intro i
    rw [subTriangle_centroid_eq hA hS i]
    simpa using pLambdaPoint_mem_subPolygon_sphere hS (1 / 3) i
  · intro i
    rw [subTriangle_centroid_eq hA hS i, hG]
    exact homothety_maps_vertices_to_subPolygonPLambda A hne i
  · intro i
    rw [subTriangle_centroid_eq hA hS i, hG]
    exact (lines_concur_on_eulerLine A hne).2 i

/-- Section 1 (Eq. 1.2) and Section 2 (`(\lambda, n, d) = (1, 4, 2)` of `arXiv:2509.10460v2`):
for a cyclic quadrilateral $A_0 A_1 A_2 A_3$ on the unit circle, the orthocenters $H_i$ of the
four sub-triangles lie on the circle of radius $1$ centered at $H = P_1^4$, the reflection
(homothety of ratio $-1$) centered at the Euler point $E = P_{1/2}^4$ maps $A_i$ to $H_i$, and
the lines $A_i H_i$ concur at $E$. -/
theorem cyclicQuad_orthocenters_on_unit_circle {A : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hA : Function.Injective A) (hS : IsInscribedUnitSphere A) :
    (∀ i : Fin 4, (subTriangle hA hS i).orthocenter ∈ Metric.sphere (pLambdaPoint A 1) 1) ∧
    (∀ i : Fin 4,
      AffineMap.homothety (pLambdaPoint A (1 / 2)) (-(1 : ℝ)) (A i) =
        (subTriangle hA hS i).orthocenter) ∧
    (∀ i : Fin 4,
      pLambdaPoint A (1 / 2) ∈ line[ℝ, A i, (subTriangle hA hS i).orthocenter]) := by
  have hE : pLambdaPoint A (1 / 2) = homothetyCenter A 1 := by
    simp only [homothetyCenter_def]
    norm_num
  have hne : (1 : ℝ) ≠ -1 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [subTriangle_orthocenter_eq hA hS i]
    simpa using subPolygonPLambdaPoint_mem_sphere hS 1 i
  · intro i
    rw [subTriangle_orthocenter_eq hA hS i, hE]
    exact homothety_maps_vertices_to_subPolygonPLambda A hne i
  · intro i
    rw [subTriangle_orthocenter_eq hA hS i, hE]
    exact (lines_concur_on_eulerLine A hne).2 i

/-- Canonical isometric linear embedding $\mathbb{R}^{d_1} \hookrightarrow \mathbb{R}^{d_2}$
($d_1 \le d_2$) padding trailing coordinates with `0` (Section 2, lower-dimensional shadows). -/
noncomputable def equatorialEmbed {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    EuclideanSpace ℝ (Fin d₁) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂) where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun j : Fin d₂ ↦
        if hj : j.val < d₁ then x.ofLp ⟨j.val, hj⟩ else 0)
      map_add' := fun x y ↦ by
        ext j
        by_cases hj : j.val < d₁ <;> simp [hj]
      map_smul' := fun r x ↦ by
        ext j
        by_cases hj : j.val < d₁ <;> simp [hj] }
  norm_map' := fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hsq : ‖WithLp.toLp 2 (fun j : Fin d₂ ↦
        if hj : j.val < d₁ then x.ofLp ⟨j.val, hj⟩ else 0)‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hd)))]
      · rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hd hab)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [i.isLt]
      · intro j _ hj
        have hnot : ¬ j.val < d₁ := by
          intro hlt
          apply hj
          exact Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩
        simp [hnot]
    nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2 (fun j : Fin d₂ ↦
      if hj : j.val < d₁ then x.ofLp ⟨j.val, hj⟩ else 0))]

/-- Section 2: an equatorial embedding maps $\mathbb{S}^{d_1 - 1}(O, 1)$ into
$\mathbb{S}^{d_2 - 1}(O, 1)$. -/
theorem isInscribedUnitSphere_equatorialEmbed {d₁ d₂ n : ℕ} (hd : d₁ ≤ d₂)
    (A : Fin n → EuclideanSpace ℝ (Fin d₁)) :
    IsInscribedUnitSphere (fun i ↦ equatorialEmbed hd (A i)) ↔ IsInscribedUnitSphere A := by
  simp [isInscribedUnitSphere_iff]

/-- Section 2: $P_\lambda$ points commute with the equatorial embedding
$\mathbb{R}^{d_1} \hookrightarrow \mathbb{R}^{d_2}$. -/
theorem pLambdaPoint_equatorialEmbed {d₁ d₂ n : ℕ} (hd : d₁ ≤ d₂)
    (A : Fin n → EuclideanSpace ℝ (Fin d₁)) (lam : ℝ) :
    pLambdaPoint (fun i ↦ equatorialEmbed hd (A i)) lam =
      equatorialEmbed hd (pLambdaPoint A lam) := by
  simp [pLambdaPoint_def, map_sum, map_smul]

/-- Section 2: sub-polygon $P_\lambda$ points commute with the equatorial embedding. -/
theorem subPolygonPLambdaPoint_equatorialEmbed {d₁ d₂ n : ℕ} (hd : d₁ ≤ d₂)
    (A : Fin (n + 1) → EuclideanSpace ℝ (Fin d₁)) (lam : ℝ) (i : Fin (n + 1)) :
    subPolygonPLambdaPoint (fun k ↦ equatorialEmbed hd (A k)) lam i =
      equatorialEmbed hd (subPolygonPLambdaPoint A lam i) := by
  rw [subPolygonPLambdaPoint_def, subPolygonPLambdaPoint_def]
  exact pLambdaPoint_equatorialEmbed hd (subPolygon A i) lam

/-- Section 2: homothety centers $\mathbf{T} = P_{\lambda / (\lambda + 1)}^n$ commute with the
equatorial embedding $\mathbb{R}^{d_1} \hookrightarrow \mathbb{R}^{d_2}$. -/
theorem homothetyCenter_equatorialEmbed {d₁ d₂ n : ℕ} (hd : d₁ ≤ d₂)
    (A : Fin n → EuclideanSpace ℝ (Fin d₁)) (lam : ℝ) :
    homothetyCenter (fun i ↦ equatorialEmbed hd (A i)) lam =
      equatorialEmbed hd (homothetyCenter A lam) := by
  rw [homothetyCenter_def, homothetyCenter_def]
  exact pLambdaPoint_equatorialEmbed hd A (lam / (lam + 1))

/-- Section 2: the Euler line of a $(d_1 - 1)$-spherical polygon is the equatorial shadow of
the Euler line of its image in $\mathbb{S}^{d_2 - 1}(O, 1)$. -/
theorem eulerLine_equatorialEmbed {d₁ d₂ n : ℕ} (hd : d₁ ≤ d₂)
    (A : Fin n → EuclideanSpace ℝ (Fin d₁)) :
    eulerLine (fun i ↦ equatorialEmbed hd (A i)) = equatorialEmbed hd '' eulerLine A := by
  ext y
  simp only [mem_eulerLine_iff, Set.mem_image, pLambdaPoint_equatorialEmbed]
  constructor
  · rintro ⟨lam, rfl⟩
    exact ⟨pLambdaPoint A lam, ⟨lam, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨lam, rfl⟩, rfl⟩
    exact ⟨lam, rfl⟩

/-- Counterexample configuration for Theorem 2.2 (`CyclingAlongEulerRoad_ArXiv.tex:158-166`,
`arXiv:2509.10460v2`) parts 3 and 4 at $\lambda = -1$: three vertices $A_0 = (1, 0)$,
$A_1 = (0, 1)$, $A_2 = (-1, 0)$ on the unit circle $\mathbb{S}^1(O, 1) \subset \mathbb{R}^2$
($n = 3 > 2, d = 2 > 1$). -/
noncomputable def cexVertices : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![-1, 0]

/-- `cexVertices` lies on the unit circle $\mathbb{S}^1(O, 1)$. -/
theorem cexVertices_inscribed : IsInscribedUnitSphere cexVertices := by
  rw [isInscribedUnitSphere_iff]
  intro i
  have hsq : ‖cexVertices i‖ ^ 2 = 1 := by
    fin_cases i <;>
      simp [cexVertices, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  nlinarith [norm_nonneg (cexVertices i)]

/-- `cexVertices` has pairwise distinct vertices. -/
theorem cexVertices_injective : Function.Injective cexVertices := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exfalso
  all_goals
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    norm_num [cexVertices] at h0

/-- Discrepancy counterexample for Theorem 2.2 part 3 at $\lambda = -1$: no homothety
$\Phi_{\mathbf{T}}^{-(-1)} = \Phi_{\mathbf{T}}^1$ maps $A_0$ to $P_{-1, 0}^2 = (1, -1)$. -/
theorem cexVertices_no_homothety_neg_one (T : EuclideanSpace ℝ (Fin 2)) :
    AffineMap.homothety T (-(-1 : ℝ)) (cexVertices 0) ≠
      subPolygonPLambdaPoint cexVertices (-1) 0 := by
  rw [neg_neg, AffineMap.homothety_one, AffineMap.id_apply, subPolygonPLambdaPoint_def,
    pLambdaPoint_def]
  intro h
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp [subPolygon, cexVertices, Fin.sum_univ_two, Fin.succAbove] at h1

/-- Discrepancy counterexample for Theorem 2.2 part 4 at $\lambda = -1$: the lines
$A_0 P_{-1, 0}^2$ ($x = 1$) and $A_2 P_{-1, 2}^2$ ($x = -1$) are disjoint parallel lines, so
the lines $A_i P_{-1, i}^2$ do not concur. -/
theorem cexVertices_lines_disjoint_neg_one :
    Disjoint
      (line[ℝ, cexVertices 0, subPolygonPLambdaPoint cexVertices (-1) 0] :
        Set (EuclideanSpace ℝ (Fin 2)))
      (line[ℝ, cexVertices 2, subPolygonPLambdaPoint cexVertices (-1) 2] :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Set.disjoint_left]
  intro p hp0 hp2
  simp only [SetLike.mem_coe] at hp0 hp2
  rw [← vsub_vadd p (cexVertices 0), vadd_left_mem_affineSpan_pair] at hp0
  rw [← vsub_vadd p (cexVertices 2), vadd_left_mem_affineSpan_pair] at hp2
  rcases hp0 with ⟨r0, hr0⟩
  rcases hp2 with ⟨r2, hr2⟩
  have hx0 : p 0 = 1 := by
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hr0
    simp [subPolygonPLambdaPoint_def, subPolygon, pLambdaPoint_def, cexVertices,
      Fin.sum_univ_two, Fin.succAbove] at h
    linarith
  have hx2 : p 0 = -1 := by
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hr2
    simp [subPolygonPLambdaPoint_def, subPolygon, pLambdaPoint_def, cexVertices,
      Fin.sum_univ_two, Fin.succAbove] at h
    linarith
  linarith

/-- Discrepancy counterexample bundling the direct negations of Theorem 2.2
(`CyclingAlongEulerRoad_ArXiv.tex:158-166`, `arXiv:2509.10460v2`) parts 3 and 4 at
$\lambda = -1$ for `cexVertices`. -/
theorem cexVertices_not_theorem_2_2_parts_3_4 :
    ¬ (∃ T : EuclideanSpace ℝ (Fin 2),
      ∀ i : Fin 3,
        AffineMap.homothety T (-(-1 : ℝ)) (cexVertices i) =
          subPolygonPLambdaPoint cexVertices (-1) i) ∧
    ¬ (∃ T ∈ eulerLine cexVertices,
      ∀ i : Fin 3,
        T ∈ line[ℝ, cexVertices i, subPolygonPLambdaPoint cexVertices (-1) i]) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, hT⟩
    exact cexVertices_no_homothety_neg_one T (hT 0)
  · rintro ⟨T, -, hT⟩
    exact Set.disjoint_left.mp cexVertices_lines_disjoint_neg_one (hT 0) (hT 2)

/-- Discrepancy counterexample for Section 2 (`CyclingAlongEulerRoad_ArXiv.tex:95`, Footnote 2
of `arXiv:2509.10460v2`): vertices of an orthocentric tetrahedron ($d = 3$) inscribed in
$\mathbb{S}^2(O, 1)$, whose four altitudes concur at the Monge point/orthocenter
$M = (0, 0, 1/2) = P_{1/2}$, whereas $P_1 = (0, 0, 1) \neq M$. -/
noncomputable def orthocentricTetrahedronPoints : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, 0, 1]
  | 1 => WithLp.toLp 2 ![1, 0, 0]
  | 2 => WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2, 0]
  | 3 => WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2, 0]

/-- `orthocentricTetrahedronPoints` lies on the unit sphere $\mathbb{S}^2(O, 1)$. -/
theorem orthocentricTetrahedron_inscribed :
    IsInscribedUnitSphere orthocentricTetrahedronPoints := by
  rw [isInscribedUnitSphere_iff]
  intro i
  have hsq : ‖orthocentricTetrahedronPoints i‖ ^ 2 = 1 := by
    fin_cases i <;>
      simp [orthocentricTetrahedronPoints, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] <;>
      ring_nf <;>
      simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;>
      norm_num
  nlinarith [norm_nonneg (orthocentricTetrahedronPoints i)]

/-- `orthocentricTetrahedronPoints` is affinely independent in $\mathbb{R}^3$. -/
theorem orthocentricTetrahedron_affineIndependent :
    AffineIndependent ℝ orthocentricTetrahedronPoints := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : _)] at hsum
  have hsum' : w 0 • orthocentricTetrahedronPoints 0 + w 1 • orthocentricTetrahedronPoints 1 +
      w 2 • orthocentricTetrahedronPoints 2 + w 3 • orthocentricTetrahedronPoints 3 = 0 := by
    simpa [Fin.sum_univ_four] using hsum
  rw [Fin.sum_univ_four] at hw
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hsum'
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hsum'
  have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hsum'
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    orthocentricTetrahedronPoints] at h0 h1 h2
  norm_num at h0 h1 h2
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have hw23 : w 2 = w 3 := by
    have hdiff : (w 2 - w 3) * Real.sqrt 3 = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h | h
    · linarith
    · exact False.elim (hsqrt h)
  have hw2 : w 2 = 0 := by linarith
  have hw1 : w 1 = 0 := by linarith
  have hw3 : w 3 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

/-- Non-degenerate 3-simplex (tetrahedron) formed by `orthocentricTetrahedronPoints`. -/
noncomputable def orthocentricTetrahedron :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  ⟨orthocentricTetrahedronPoints, orthocentricTetrahedron_affineIndependent⟩

private lemma orthocentricTetrahedron_mongePoint_eq_half :
    orthocentricTetrahedron.mongePoint =
      pLambdaPoint orthocentricTetrahedron.points (1 / 2) := by
  have hM := simplex_mongePoint_eq_pLambdaPoint (d := 1)
    orthocentricTetrahedron orthocentricTetrahedron_inscribed
  simpa [show (1 / (1 + 1 : ℝ)) = 1 / 2 by norm_num] using hM

private lemma orthocentricTetrahedron_mongePoint_coords :
    orthocentricTetrahedron.mongePoint = WithLp.toLp 2 ![0, 0, 1 / 2] := by
  rw [orthocentricTetrahedron_mongePoint_eq_half]
  ext k
  fin_cases k <;>
    simp [pLambdaPoint_def, orthocentricTetrahedron, orthocentricTetrahedronPoints,
      Fin.sum_univ_four] <;>
    ring

/-- The four altitudes of `orthocentricTetrahedron` concur at its Monge point, verifying that
`orthocentricTetrahedron` is an orthocentric 3-simplex. -/
theorem orthocentricTetrahedron_mongePoint_mem_altitude (i : Fin 4) :
    orthocentricTetrahedron.mongePoint ∈ orthocentricTetrahedron.altitude i := by
  rw [Affine.Simplex.altitude_def, AffineSubspace.mem_inf_iff]
  refine ⟨?_, orthocentricTetrahedron.mongePoint_mem_affineSpan⟩
  rw [AffineSubspace.mem_mk', direction_affineSpan, vectorSpan_def, Submodule.mem_orthogonal']
  intro u hu
  induction hu using Submodule.span_induction with
  | mem w hw =>
    rcases Set.mem_vsub.mp hw with ⟨x, ⟨j, hj, rfl⟩, y, ⟨k, hk, rfl⟩, rfl⟩
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [vsub_eq_sub, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    rw [orthocentricTetrahedron_mongePoint_coords]
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hj hk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [orthocentricTetrahedron, orthocentricTetrahedronPoints] <;>
      ring_nf <;>
      simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;>
      norm_num
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- Footnote-2 discrepancy counterexample (`arXiv:2509.10460v2`, Section 2,
`CyclingAlongEulerRoad_ArXiv.tex:95`, Footnote 2): for the orthocentric tetrahedron
`orthocentricTetrahedron` in $\mathbb{R}^3$, its Monge point/orthocenter equals $P_{1/2}$ rather
than $P_1$. -/
theorem orthocentricTetrahedron_mongePoint_eq_half_ne_one :
    orthocentricTetrahedron.mongePoint =
        pLambdaPoint orthocentricTetrahedron.points (1 / 2) ∧
      orthocentricTetrahedron.mongePoint ≠
        pLambdaPoint orthocentricTetrahedron.points 1 := by
  refine ⟨orthocentricTetrahedron_mongePoint_eq_half, ?_⟩
  rw [orthocentricTetrahedron_mongePoint_coords]
  intro h
  have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  simp [pLambdaPoint_def, orthocentricTetrahedron, orthocentricTetrahedronPoints,
    Fin.sum_univ_four] at h2

/-- Non-degenerate inscribed pentagon witness ($n = 5 > 2, d = 2 > 1$) on $\mathbb{S}^1(O, 1)$
with rational Pythagorean coordinates, certifying joint satisfiability of Theorem 2.2. -/
noncomputable def sampleInscribedPentagon : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![3 / 5, 4 / 5]
  | 2 => WithLp.toLp 2 ![-3 / 5, 4 / 5]
  | 3 => WithLp.toLp 2 ![-4 / 5, -3 / 5]
  | 4 => WithLp.toLp 2 ![4 / 5, -3 / 5]

/-- `sampleInscribedPentagon` lies on the unit circle $\mathbb{S}^1(O, 1)$. -/
theorem sampleInscribedPentagon_inscribed : IsInscribedUnitSphere sampleInscribedPentagon := by
  rw [isInscribedUnitSphere_iff]
  intro i
  have hsq : ‖sampleInscribedPentagon i‖ ^ 2 = 1 := by
    fin_cases i <;>
      norm_num [sampleInscribedPentagon, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  nlinarith [norm_nonneg (sampleInscribedPentagon i)]

/-- `sampleInscribedPentagon` has pairwise distinct vertices. -/
theorem sampleInscribedPentagon_injective : Function.Injective sampleInscribedPentagon := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exfalso
  all_goals
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    norm_num [sampleInscribedPentagon] at h0

/-- Non-degeneracy check for `sampleInscribedPentagon` at $\lambda = 1/2 \neq -1$: the Euler
line is non-trivial ($P_{1/2}^5 \neq 0$) and the concurrency center $\mathbf{T}$ equals
$P_{1/3}^5$. -/
theorem sampleInscribedPentagon_nondegenerate :
    pLambdaPoint sampleInscribedPentagon (1 / 2) ≠ 0 ∧
      homothetyCenter sampleInscribedPentagon (1 / 2) =
        pLambdaPoint sampleInscribedPentagon (1 / 3) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [pLambdaPoint_def, sampleInscribedPentagon, Fin.sum_univ_five] at h0
  · simp only [homothetyCenter_def]
    norm_num

end Papers.arxiv_2509_10460
