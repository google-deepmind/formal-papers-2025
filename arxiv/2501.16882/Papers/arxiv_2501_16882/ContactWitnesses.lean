module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Burman, Peter Hansbo, Mats G. Larson,
   "Hybridized Augmented Lagrangian Methods for Contact Problems", arXiv:2501.16882 (v1),
   https://arxiv.org/abs/2501.16882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.BoundaryTrace
public import Papers.arxiv_2501_16882.HybridConvergence
public import Papers.arxiv_2501_16882.InterfaceModels

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Concrete 2D Conforming Elastic Contact Witnesses

This module constructs a concrete two-dimensional conforming simplicial `P₁` elastic contact
system on two non-overlapping right triangles sharing a vertical contact interface and proves joint
intended-domain non-vacuity of the discrete well-posedness, stability, and best-approximation
theorems for plane-strain Hertz elastic bodies under standard Lean axioms:

1. **Concrete 2D `P₁` two-triangle conforming contact geometry and surface measure**:
   `FiniteElement.refTriangle2D` (`conv{(0,0), (1,0), (0,1)}`) and its reflected partner
   `leftRefTriangle2D` (`conv{(0,0), (-1,0), (0,1)}`) have disjoint open interiors, share the
   vertical contact facet `contactInterface = {0} × [0, 1]` with opposing outward unit normals
   `(-1, 0)` and `(1, 0)`, carry Dirichlet--Neumann/contact boundary facet partitions clamping the
   bottom edges `y = 0`, and induce the unit-length `1`-dimensional Hausdorff interface measure
   `μContact`.
2. **Clamped `P₁` finite element isomorphism, genuine Hooke forms, and sharp inverse constant**:
   `clampedBodyEquiv` identifies each clamped `P₁` displacement space `ClampedBodySpace i` with
   `ℝ × ℝ` via `(β, δ) ↦ (x ↦ (β x_1, δ x_1))`. Pulling `elasticBodyBilinearForm` back from
   `TauCeti.PDE.SobolevH1Vec` yields `contactBodyBilin` with exact evaluation
   `(1 / 2) * (μ_i β₁ β₂ + (λ_i + 2 μ_i) δ₁ δ₂)`, strict coercivity, exact normal stress
   `contactBodyNormalStress ... (β, δ) = constContactLp (λ_i δ)`, and the sharp discrete inverse
   constant `sharpInverseConst`.
3. **Joint intended-domain non-vacuity on plane-strain Hertz elastic bodies**:
   `hertz_two_triangle_contact_wellPosed` instantiates both Case 2 and Case 1 discrete
   well-posedness, stability, augmented Lagrangian global optimality, and best approximation for
   the Section 4.1 plane-strain Hertz moduli (`hertzSphereLambda`, `hertzBlockLambda`,
   `hertzSphereMu`, `hertzBlockMu`).

Sharp threshold counterexamples (`γ₀ = C₁ > 0` and the Case 1 tangential hybrid kernel) live in
`Papers.arxiv_2501_16882.ContactCounterexamples`.

## Main declarations

* Geometry & interface measure: `leftRefTriangle2D`,
  `disjoint_interior_refTriangle2D_leftRefTriangle2D`, `contactInterface`,
  `simplexFace_leftRefTriangle2D_one`, `simplexOutwardNormal_leftRefTriangle2D_one_eq_neg`,
  `contactBodySimplex`, `contactBodyDomain`, `isBoundaryFacetPartition_contactBody`,
  `contactMeshSize`, `μContact`, `contactMeasureFam`, `constContactLp`, `constContactSubmodule`,
  `constContactVecLp`, `constContactVecSubmodule`.
* Clamped `P₁` spaces & Hooke operators: `ClampedBodySpace`, `clampedBodyEquiv`,
  `clampedBodyToSobolevL`, `contactBodyBilin`, `contactBodyBilin_clampedBodyEquiv`,
  `contactBodyBilin_coercive`, `contactBodyJump`, `contactBodyNormalStress`,
  `contactBodyNormalStress_clampedBodyEquiv`, `sharpInverseConst`,
  `stressSeminormSq_le_sharpInverseConst`.
* Hertz non-vacuity witness: `hertzLambda`, `hertzMu`, `scalarHybridJump`, `scalarHybridBilin`,
  `hertz_two_triangle_contact_wellPosed`.

## Source correspondence

Corresponds to `contact-hybrid-arXiv.tex` (`arXiv:2501.16882v1`):
* Section 2.1--2.2 (Remark 2.1, eqs. (17), (23), lines 167--305):
  `leftRefTriangle2D`, `simplexOutwardNormal_leftRefTriangle2D_one_eq_neg`, `μContact`,
  `ClampedBodySpace`, `contactBodyBilin`, `contactBodyJump`, `contactBodyNormalStress`.
* Section 3.2 (Proposition 3.1, Theorem 3.1, lines 441--588):
  `sharpInverseConst`, `stressSeminormSq_le_sharpInverseConst`.
* Section 4.1 (2D plane-strain Hertz problem, lines 650--675):
  `hertzLambda`, `hertzMu`, `hertz_two_triangle_contact_wellPosed`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_16882

open Filter Function MeasureTheory Metric Module Set Submodule TopologicalSpace WithLp
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix NNReal Topology

local notation "Euc2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Non-Overlapping 2D Triangles, Boundary Partitions, and Contact Surface Measure -/

/-- Vertices `(0, 0)`, `(-1, 0)`, `(0, 1)` of the reflected left 2D right triangle. -/
@[expose]
def leftRefTriangle2DPoints : Fin 3 → Euc2 :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 1]]

/-- Definitional unfolding of `leftRefTriangle2DPoints`. -/
theorem leftRefTriangle2DPoints_def :
    leftRefTriangle2DPoints =
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 1]] := rfl

/-- Reflected left 2D right triangle `conv{(0, 0), (-1, 0), (0, 1)}` sharing the vertical edge
`{0} × [0, 1]` with `FiniteElement.refTriangle2D`. -/
@[expose]
def leftRefTriangle2D : Affine.Simplex ℝ Euc2 2 where
  points := leftRefTriangle2DPoints
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ leftRefTriangle2DPoints 0,
      Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v : Euc2 ↦ v.ofLp 0) hc
    have h1 := congrArg (fun v : Euc2 ↦ v.ofLp 1) hc
    let i1 : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i2 : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i1, i2} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [i1, i2] at hx ⊢
    rw [huniv, Finset.sum_pair (by decide : i1 ≠ i2)] at h0 h1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, WithLp.ofLp_sub,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.sub_apply, smul_eq_mul, vsub_eq_sub,
      leftRefTriangle2DPoints_def, i1, i2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_zero, mul_one, mul_zero,
      add_zero, zero_add] at h0 h1
    rcases i with ⟨x, hx⟩; fin_cases x
    · exact (hx rfl).elim
    · have hc1 : -c i1 = 0 := by simpa [i1] using h0
      simpa [i1] using neg_eq_zero.mp hc1
    · exact h1

/-- Zeroth vertex `(0, 0)` of `leftRefTriangle2D`. -/
@[simp, grind =]
theorem leftRefTriangle2D_points_zero :
    leftRefTriangle2D.points 0 = WithLp.toLp 2 ![(0 : ℝ), 0] := rfl

/-- First vertex `(-1, 0)` of `leftRefTriangle2D`. -/
@[simp, grind =]
theorem leftRefTriangle2D_points_one :
    leftRefTriangle2D.points 1 = WithLp.toLp 2 ![(-1 : ℝ), 0] := rfl

/-- Second vertex `(0, 1)` of `leftRefTriangle2D`. -/
@[simp, grind =]
theorem leftRefTriangle2D_points_two :
    leftRefTriangle2D.points 2 = WithLp.toLp 2 ![(0 : ℝ), 1] := rfl

private def reflectX : Euc2 ≃ₗᵢ[ℝ] Euc2 where
  toFun x := WithLp.toLp 2 ![-x.ofLp 0, x.ofLp 1]
  invFun x := WithLp.toLp 2 ![-x.ofLp 0, x.ofLp 1]
  left_inv x := by ext j; fin_cases j <;> simp
  right_inv x := by ext j; fin_cases j <;> simp
  map_add' x y := by ext j; fin_cases j <;> simp [add_comm]
  map_smul' c x := by ext j; fin_cases j <;> simp [mul_neg]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two]

private theorem leftRefTriangle2D_points_eq_reflectX (i : Fin 3) :
    leftRefTriangle2D.points i = 0 + (1 : ℝ) • reflectX (FiniteElement.refTriangle2D.points i) := by
  ext j; fin_cases i <;> fin_cases j <;> simp [reflectX]

private theorem affineMap_ext_vertices_two (T : Affine.Simplex ℝ Euc2 2)
    {f g : Euc2 →ᵃ[ℝ] ℝ} (h : ∀ j : Fin 3, f (T.points j) = g (T.points j)) : f = g := by
  ext y
  have hy := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self y
  have hw := (FiniteElement.simplexAffineBasis T).sum_coord_apply_eq_one y
  have hf := Finset.univ.map_affineCombination (FiniteElement.simplexAffineBasis T)
    (fun i ↦ (FiniteElement.simplexAffineBasis T).coord i y) hw f
  have hg := Finset.univ.map_affineCombination (FiniteElement.simplexAffineBasis T)
    (fun i ↦ (FiniteElement.simplexAffineBasis T).coord i y) hw g
  rw [hy] at hf hg
  rw [hf, hg, Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [comp_apply, FiniteElement.simplexAffineBasis_apply, h j]

/-- Explicit barycentric coordinates `(1 + x_0 - x_1, -x_0, x_1)` on `leftRefTriangle2D`. -/
theorem barycentricCoord_leftRefTriangle2D (x : Euc2) :
    FiniteElement.barycentricCoord leftRefTriangle2D 0 x = 1 + x.ofLp 0 - x.ofLp 1 ∧
      FiniteElement.barycentricCoord leftRefTriangle2D 1 x = -x.ofLp 0 ∧
      FiniteElement.barycentricCoord leftRefTriangle2D 2 x = x.ofLp 1 := by
  have h1 : FiniteElement.barycentricCoord leftRefTriangle2D 1 =
      (-EuclideanSpace.projₗ (0 : Fin 2)).toAffineMap :=
    affineMap_ext_vertices_two leftRefTriangle2D fun j ↦ by
      rw [FiniteElement.barycentricCoord_apply_vertex]; fin_cases j <;> simp
  have h2 : FiniteElement.barycentricCoord leftRefTriangle2D 2 =
      (EuclideanSpace.projₗ (1 : Fin 2)).toAffineMap :=
    affineMap_ext_vertices_two leftRefTriangle2D fun j ↦ by
      rw [FiniteElement.barycentricCoord_apply_vertex]; fin_cases j <;> simp
  have hx1 : FiniteElement.barycentricCoord leftRefTriangle2D 1 x = -x.ofLp 0 := by
    rw [h1]; rfl
  have hx2 : FiniteElement.barycentricCoord leftRefTriangle2D 2 x = x.ofLp 1 := by
    rw [h2]; rfl
  have hsum := FiniteElement.sum_barycentricCoord leftRefTriangle2D x
  rw [Fin.sum_univ_three, hx1, hx2] at hsum
  exact ⟨by linarith, hx1, hx2⟩

private theorem barycentricCoord_pos_of_mem_interior (T : Affine.Simplex ℝ Euc2 2)
    {x : Euc2} (hx : x ∈ interior T.closedInterior) (i : Fin 3) :
    0 < FiniteElement.barycentricCoord T i x := by
  rw [FiniteElement.interior_closedInterior_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff] at hx
  have hpos : 0 < ‖FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)‖ :=
    norm_pos_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero T i)
  rw [FiniteElement.barycentricCoord_apply_eq_norm_mul_sub]
  exact mul_pos hpos (sub_pos.mpr (hx i))

/-- Non-overlapping property of the two elastic bodies: the open interiors of `refTriangle2D`
(`x_0 > 0`) and `leftRefTriangle2D` (`x_0 < 0`) are disjoint. -/
theorem disjoint_interior_refTriangle2D_leftRefTriangle2D :
    Disjoint (interior FiniteElement.refTriangle2D.closedInterior)
      (interior leftRefTriangle2D.closedInterior) := by
  refine Set.disjoint_left.mpr fun x hxR hxL ↦ ?_
  have hR := barycentricCoord_pos_of_mem_interior FiniteElement.refTriangle2D hxR 1
  have hL := barycentricCoord_pos_of_mem_interior leftRefTriangle2D hxL 1
  rw [(FiniteElement.barycentricCoord_refTriangle2D x).2.1] at hR
  rw [(barycentricCoord_leftRefTriangle2D x).2.1] at hL
  linarith

/-- Shared vertical contact interface `Ω₀ = {0} × [0, 1]`, realized as facet `1` of
`FiniteElement.refTriangle2D`. -/
@[expose]
def contactInterface : Set Euc2 :=
  FiniteElement.simplexFace FiniteElement.refTriangle2D 1

/-- Definitional unfolding of `contactInterface`. -/
theorem contactInterface_def :
    contactInterface = FiniteElement.simplexFace FiniteElement.refTriangle2D 1 := rfl

/-- Coordinate characterization `x ∈ contactInterface ↔ x_0 = 0 ∧ 0 ≤ x_1 ∧ x_1 ≤ 1`. -/
theorem mem_contactInterface_iff {x : Euc2} :
    x ∈ contactInterface ↔ x.ofLp 0 = 0 ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 1 := by
  rw [contactInterface_def, FiniteElement.mem_simplexFace_iff,
    FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg]
  constructor
  · rintro ⟨hcl, h1⟩
    have hb0 := hcl 0; have hb2 := hcl 2
    rw [(FiniteElement.barycentricCoord_refTriangle2D x).1] at hb0
    rw [(FiniteElement.barycentricCoord_refTriangle2D x).2.1] at h1
    rw [(FiniteElement.barycentricCoord_refTriangle2D x).2.2] at hb2
    exact ⟨h1, hb2, by linarith⟩
  · rintro ⟨hx0, hx1_nn, hx1_le⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ FiniteElement.barycentricCoord FiniteElement.refTriangle2D 0 x
        rw [(FiniteElement.barycentricCoord_refTriangle2D x).1]; linarith
      · change 0 ≤ FiniteElement.barycentricCoord FiniteElement.refTriangle2D 1 x
        rw [(FiniteElement.barycentricCoord_refTriangle2D x).2.1]; linarith
      · change 0 ≤ FiniteElement.barycentricCoord FiniteElement.refTriangle2D 2 x
        rw [(FiniteElement.barycentricCoord_refTriangle2D x).2.2]; exact hx1_nn
    · rw [(FiniteElement.barycentricCoord_refTriangle2D x).2.1]; exact hx0

/-- Facet `1` of `leftRefTriangle2D` coincides with `contactInterface = {0} × [0, 1]`. -/
theorem simplexFace_leftRefTriangle2D_one :
    FiniteElement.simplexFace leftRefTriangle2D 1 = contactInterface := by
  ext x
  rw [FiniteElement.mem_simplexFace_iff,
    FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg, mem_contactInterface_iff]
  constructor
  · rintro ⟨hcl, h1⟩
    have hb0 := hcl 0; have hb2 := hcl 2
    rw [(barycentricCoord_leftRefTriangle2D x).1] at hb0
    rw [(barycentricCoord_leftRefTriangle2D x).2.1] at h1
    rw [(barycentricCoord_leftRefTriangle2D x).2.2] at hb2
    exact ⟨by linarith, hb2, by linarith⟩
  · rintro ⟨hx0, hx1_nn, hx1_le⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ FiniteElement.barycentricCoord leftRefTriangle2D 0 x
        rw [(barycentricCoord_leftRefTriangle2D x).1]; linarith
      · change 0 ≤ FiniteElement.barycentricCoord leftRefTriangle2D 1 x
        rw [(barycentricCoord_leftRefTriangle2D x).2.1]; linarith
      · change 0 ≤ FiniteElement.barycentricCoord leftRefTriangle2D 2 x
        rw [(barycentricCoord_leftRefTriangle2D x).2.2]; exact hx1_nn
    · rw [(barycentricCoord_leftRefTriangle2D x).2.1]; linarith

/-- Outward unit normal `(-1, 0)` on the vertical contact facet of `refTriangle2D`. -/
theorem simplexOutwardNormal_refTriangle2D_one :
    FiniteElement.simplexOutwardNormal FiniteElement.refTriangle2D 1 =
      WithLp.toLp 2 ![(-1 : ℝ), 0] := by
  have hgrad : FiniteElement.affineGrad (FiniteElement.barycentricCoord
      FiniteElement.refTriangle2D 1) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
    ext c
    have h := FiniteElement.inner_affineGrad_sub
      (FiniteElement.barycentricCoord FiniteElement.refTriangle2D 1) 0
      (EuclideanSpace.single c (1 : ℝ))
    rw [sub_zero, EuclideanSpace.inner_single_right, one_mul,
      (FiniteElement.barycentricCoord_refTriangle2D _).2.1,
      (FiniteElement.barycentricCoord_refTriangle2D _).2.1] at h
    fin_cases c <;> simpa using h
  have halt : FiniteElement.simplexAltitude FiniteElement.refTriangle2D 1 = 1 := by
    rw [FiniteElement.simplexAltitude_def, hgrad, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  rw [FiniteElement.simplexOutwardNormal_def, halt, hgrad]
  ext c; fin_cases c <;> simp

/-- Exact normal opposition on the shared contact facet: the outward unit normal of
`leftRefTriangle2D` on `contactInterface` is the negative of that of `refTriangle2D`. -/
theorem simplexOutwardNormal_leftRefTriangle2D_one_eq_neg :
    FiniteElement.simplexOutwardNormal leftRefTriangle2D 1 =
      -FiniteElement.simplexOutwardNormal FiniteElement.refTriangle2D 1 :=
  FiniteElement.simplexOutwardNormal_eq_neg_of_simplexFace_eq
    disjoint_interior_refTriangle2D_leftRefTriangle2D.symm simplexFace_leftRefTriangle2D_one

/-- Outward unit normal `(1, 0)` on the vertical contact facet of `leftRefTriangle2D`. -/
theorem simplexOutwardNormal_leftRefTriangle2D_one :
    FiniteElement.simplexOutwardNormal leftRefTriangle2D 1 = WithLp.toLp 2 ![(1 : ℝ), 0] := by
  rw [simplexOutwardNormal_leftRefTriangle2D_one_eq_neg, simplexOutwardNormal_refTriangle2D_one]
  ext c; fin_cases c <;> simp

/-- Euclidean diameter `√2` of `leftRefTriangle2D.closedInterior`. -/
theorem diam_closedInterior_leftRefTriangle2D :
    Metric.diam leftRefTriangle2D.closedInterior = Real.sqrt 2 := by
  rw [FiniteElement.diam_closedInterior_of_similarity zero_lt_one
    leftRefTriangle2D_points_eq_reflectX, one_mul, FiniteElement.diam_closedInterior_refTriangle2D]

/-- Indexed family of two-body contact triangles: `0` is `refTriangle2D`, `1` is
`leftRefTriangle2D`. -/
@[expose]
def contactBodySimplex : Fin 2 → Affine.Simplex ℝ Euc2 2 :=
  ![FiniteElement.refTriangle2D, leftRefTriangle2D]

/-- Definitional unfolding of `contactBodySimplex`. -/
theorem contactBodySimplex_def :
    contactBodySimplex = ![FiniteElement.refTriangle2D, leftRefTriangle2D] := rfl

/-- Open elastic body domain `Ω_i = interior (contactBodySimplex i).closedInterior`. -/
@[expose]
def contactBodyDomain (i : Fin 2) : Set Euc2 :=
  interior (contactBodySimplex i).closedInterior

/-- Definitional unfolding of `contactBodyDomain`. -/
theorem contactBodyDomain_def (i : Fin 2) :
    contactBodyDomain i = interior (contactBodySimplex i).closedInterior := rfl

/-- Singleton conforming mesh `{contactBodySimplex i}` on `contactBodyDomain i`. -/
@[expose]
def contactBodyMesh (i : Fin 2) : Finset (Affine.Simplex ℝ Euc2 2) :=
  {contactBodySimplex i}

/-- Definitional unfolding of `contactBodyMesh`. -/
theorem contactBodyMesh_def (i : Fin 2) :
    contactBodyMesh i = {contactBodySimplex i} := rfl

/-- Conforming mesh witness on `contactBodyDomain i`. -/
theorem isConformingMesh_contactBody (i : Fin 2) :
    FiniteElement.IsConformingMesh (contactBodyDomain i) (contactBodyMesh i)
      (Metric.diam (contactBodySimplex i).closedInterior /
        FiniteElement.simplexInradius (contactBodySimplex i)) 1 :=
  FiniteElement.isConformingMesh_singleton (contactBodySimplex i)

/-- Clamped bottom Dirichlet facet `{(contactBodySimplex i, 2)}` (`y = 0`) of body `i`. -/
@[expose]
def dirichletFacets (i : Fin 2) : Finset (Affine.Simplex ℝ Euc2 2 × Fin 3) :=
  {(contactBodySimplex i, 2)}

/-- Definitional unfolding of `dirichletFacets`. -/
theorem dirichletFacets_def (i : Fin 2) :
    dirichletFacets i = {(contactBodySimplex i, 2)} := rfl

/-- Complement boundary facets `{(T_i, 0), (T_i, 1)}` (free hypotenuse `0` and vertical contact
facet `1`) of body `i`. -/
@[expose]
def neumannContactFacets (i : Fin 2) : Finset (Affine.Simplex ℝ Euc2 2 × Fin 3) :=
  Finset.disjUnion {(contactBodySimplex i, (0 : Fin 3))}
    {(contactBodySimplex i, (1 : Fin 3))}
    (Finset.disjoint_singleton.mpr (by intro h; cases (congrArg Prod.snd h)))

/-- Definitional unfolding of `neumannContactFacets`. -/
theorem neumannContactFacets_def (i : Fin 2) :
    neumannContactFacets i =
      Finset.disjUnion {(contactBodySimplex i, (0 : Fin 3))}
        {(contactBodySimplex i, (1 : Fin 3))}
        (Finset.disjoint_singleton.mpr (by intro h; cases (congrArg Prod.snd h))) := rfl

/-- Exact boundary facet partition of `contactBodyMesh i` into the clamped bottom edge
`dirichletFacets i` and the free/contact complement `neumannContactFacets i`. -/
theorem isBoundaryFacetPartition_contactBody (i : Fin 2) :
    FiniteElement.IsBoundaryFacetPartition (contactBodyDomain i) (contactBodyMesh i)
      (dirichletFacets i) (neumannContactFacets i) := by
  let T := contactBodySimplex i
  have hfr : frontier (contactBodyDomain i) = frontier T.closedInterior := by
    rw [contactBodyDomain_def, frontier, frontier, FiniteElement.closure_interior_closedInterior,
      interior_interior, (FiniteElement.isClosed_closedInterior T).closure_eq]
  have hsub : ∀ j : Fin 3, FiniteElement.simplexFace T j ⊆ frontier (contactBodyDomain i) := by
    intro j
    rw [hfr, FiniteElement.frontier_closedInterior_eq_iUnion_simplexFace]
    exact subset_iUnion _ j
  refine
    { subset_dirichlet := fun b hb ↦ ?_
      subset_neumann := fun b hb ↦ ?_
      disjoint := ?_
      mem_or_mem := fun {b} hb ↦ ?_ }
  · rw [dirichletFacets_def, Finset.mem_singleton] at hb
    subst hb
    exact FiniteElement.mem_boundaryMeshFacets_iff.mpr ⟨Finset.mem_singleton_self T, hsub 2⟩
  · rw [neumannContactFacets_def, Finset.mem_disjUnion, Finset.mem_singleton,
      Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact FiniteElement.mem_boundaryMeshFacets_iff.mpr ⟨Finset.mem_singleton_self T, hsub 0⟩
    · exact FiniteElement.mem_boundaryMeshFacets_iff.mpr ⟨Finset.mem_singleton_self T, hsub 1⟩
  · rw [dirichletFacets_def, neumannContactFacets_def, Finset.disjoint_singleton_left,
      Finset.mem_disjUnion, Finset.mem_singleton, Finset.mem_singleton]
    rintro (h | h) <;> cases congrArg Prod.snd h
  · obtain ⟨hbT, -⟩ := FiniteElement.mem_boundaryMeshFacets_iff.mp hb
    rcases b with ⟨S, j⟩
    have hST : S = T := Finset.mem_singleton.mp hbT
    subst hST
    rw [dirichletFacets_def, neumannContactFacets_def, Finset.mem_singleton,
      Finset.mem_disjUnion, Finset.mem_singleton, Finset.mem_singleton]
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl

/-- Mesh size parameter `h_i = simplexMeshDiam (contactBodyMesh i)` for each body `i : Fin 2`. -/
@[expose]
def contactMeshSize (i : Fin 2) : ℝ :=
  FiniteElement.simplexMeshDiam (contactBodyMesh i)

/-- Definitional unfolding of `contactMeshSize`. -/
theorem contactMeshSize_def (i : Fin 2) :
    contactMeshSize i = FiniteElement.simplexMeshDiam (contactBodyMesh i) := rfl

/-- Both singleton right-triangle meshes have exact diameter `contactMeshSize i = √2`. -/
@[simp, grind =]
theorem contactMeshSize_apply (i : Fin 2) : contactMeshSize i = Real.sqrt 2 := by
  rw [contactMeshSize_def, contactBodyMesh_def,
    FiniteElement.simplexMeshDiam_eq_sup' (Finset.singleton_nonempty _), Finset.sup'_singleton]
  fin_cases i
  · exact FiniteElement.diam_closedInterior_refTriangle2D
  · exact diam_closedInterior_leftRefTriangle2D

/-- Strict positivity of `contactMeshSize`. -/
theorem contactMeshSize_pos (i : Fin 2) : 0 < contactMeshSize i := by
  rw [contactMeshSize_apply]; positivity

/-- Exact `1`-dimensional Hausdorff measure `1` of the shared vertical contact interface
`contactInterface = {0} × [0, 1]`. -/
theorem euclideanHausdorffMeasure_contactInterface :
    (μHE[1] : Measure Euc2) contactInterface = 1 := by
  let ι_vert : ℝ → Euc2 := fun t ↦ WithLp.toLp 2 ![0, t]
  have hiso : Isometry ι_vert := Isometry.of_dist_eq fun s t ↦ by
    rw [dist_eq_norm, Real.dist_eq, EuclideanSpace.norm_eq]
    simp only [ι_vert, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
    exact Real.sqrt_sq_eq_abs (s - t)
  have heq : contactInterface = ι_vert '' Set.Icc (0 : ℝ) 1 := by
    ext x
    rw [mem_contactInterface_iff]
    constructor
    · rintro ⟨hx0, hx1_nn, hx1_le⟩
      refine ⟨x.ofLp 1, ⟨hx1_nn, hx1_le⟩, ?_⟩
      ext c; fin_cases c <;> simp [ι_vert, hx0]
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨rfl, ht0, ht1⟩
  rw [heq, hiso.euclideanHausdorffMeasure_image]
  have hdim1 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [← hdim1, InnerProductSpace.euclideanHausdorffMeasure_eq_volume, Real.volume_Icc]
  simp

private theorem setIntegral_leftRefTriangle2D_const_one :
    ∫ _x in leftRefTriangle2D.closedInterior, (1 : ℝ) ^ 2 = 1 / 2 := by
  have hgrad : FiniteElement.affineGrad (FiniteElement.barycentricCoord leftRefTriangle2D 1) =
      WithLp.toLp 2 ![(-1 : ℝ), 0] := by
    ext c
    have h := FiniteElement.inner_affineGrad_sub
      (FiniteElement.barycentricCoord leftRefTriangle2D 1) 0
      (EuclideanSpace.single c (1 : ℝ))
    rw [sub_zero, EuclideanSpace.inner_single_right, one_mul,
      (barycentricCoord_leftRefTriangle2D _).2.1,
      (barycentricCoord_leftRefTriangle2D _).2.1] at h
    fin_cases c <;> simpa using h
  have halt : FiniteElement.simplexAltitude leftRefTriangle2D 1 = 1 := by
    rw [FiniteElement.simplexAltitude_def, hgrad, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have hface : ∫ _x in FiniteElement.simplexFace leftRefTriangle2D 1, (1 : ℝ) ^ 2 ∂μHE[2 - 1] =
      1 := by
    rw [simplexFace_leftRefTriangle2D_one]
    simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one]
    change (μHE[1] : Measure Euc2).real contactInterface = 1
    rw [Measure.real, euclideanHausdorffMeasure_contactInterface]
    simp
  have hrad := FiniteElement.simplexAltitude_mul_setIntegral_simplexFace_sq leftRefTriangle2D 1
    (contDiff_const (c := (1 : ℝ)))
  have hfd : ∀ x : Euc2, fderiv ℝ (fun _ : Euc2 ↦ (1 : ℝ)) x = 0 := fun _ ↦ fderiv_const_apply 1
  rw [halt, hface] at hrad
  simp_rw [hfd] at hrad
  simp only [Nat.cast_ofNat, one_pow, mul_one, zero_apply, mul_zero, add_zero, setIntegral_const,
    smul_eq_mul] at hrad
  have hvol : ∫ _x in leftRefTriangle2D.closedInterior, (1 : ℝ) ^ 2 =
      volume.real leftRefTriangle2D.closedInterior := by simp [one_pow, smul_eq_mul]
  rw [hvol]
  linarith

/-- Real Lebesgue area `1 / 2` of each open triangular body `contactBodyDomain i`. -/
theorem volume_contactBodyDomain_real (i : Fin 2) :
    volume.real (contactBodyDomain i) = 1 / 2 := by
  have hcl : volume.real (contactBodySimplex i).closedInterior = 1 / 2 := by
    have hvol : ∀ T : Affine.Simplex ℝ Euc2 2,
        volume.real T.closedInterior = ∫ _x in T.closedInterior, (1 : ℝ) ^ 2 := fun T ↦ by
      simp [one_pow, smul_eq_mul]
    rw [hvol]
    fin_cases i
    · change ∫ _x in FiniteElement.refTriangle2D.closedInterior, (1 : ℝ) ^ 2 = 1 / 2
      rw [← FiniteElement.thinTriangle2D_one_eq_refTriangle2D]
      exact FiniteElement.setIntegral_closedInterior_thinTriangle2D_const_one zero_lt_one
    · exact setIntegral_leftRefTriangle2D_const_one
  have heq : volume (contactBodyDomain i) = volume (contactBodySimplex i).closedInterior :=
    measure_congr (FiniteElement.ae_eq_volume_interior_closedInterior (contactBodySimplex i))
  rw [Measure.real, heq, ← Measure.real, hcl]

/-- Restriction of the `1`-dimensional Hausdorff measure `μHE[1]` to the shared contact interface
`contactInterface = {0} × [0, 1]`. -/
@[expose]
def μContact : Measure Euc2 :=
  (μHE[1] : Measure Euc2).restrict contactInterface
theorem μContact_def : μContact = (μHE[1] : Measure Euc2).restrict contactInterface := rfl

/-- Indexed interface measure family assigning `μContact` to both bodies' shared contact face. -/
abbrev contactMeasureFam : Fin 2 → Measure Euc2 := fun _ ↦ μContact

@[simp, grind =] theorem μContact_univ : μContact Set.univ = 1 := by
  rw [μContact_def, Measure.restrict_apply_univ, euclideanHausdorffMeasure_contactInterface]

/-- Finiteness of the unit-length contact interface measure `μContact`. -/
scoped instance instIsFiniteMeasureMuContact : IsFiniteMeasure μContact :=
  ⟨by rw [μContact_univ]; exact ENNReal.one_lt_top⟩

@[simp, grind =] theorem μContact_real_univ : μContact.real Set.univ = 1 := by
  rw [Measure.real, μContact_univ, ENNReal.toReal_one]

/-- Continuous linear isometric embedding of constants `ℝ →L[ℝ] Lp ℝ 2 μContact`. -/
@[expose]
def constContactLp : ℝ →L[ℝ] Lp ℝ 2 μContact :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ (memLp_const c (μ := μContact)).toLp (fun _ ↦ c)
      map_add' := fun c₁ c₂ ↦ by
        rw [← (memLp_const c₁ (μ := μContact)).toLp_add (memLp_const c₂ (μ := μContact)),
          MemLp.toLp_eq_toLp_iff]
        rfl
      map_smul' := fun r c ↦ by
        rw [RingHom.id_apply, ← (memLp_const c (μ := μContact)).toLp_const_smul r,
          MemLp.toLp_eq_toLp_iff]
        rfl }
    1 fun c ↦ by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg c)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcoe := (memLp_const (μ := μContact) c (p := 2)).coeFn_toLp
      have hint : ∫ x, inner ℝ (((memLp_const (μ := μContact) c (p := 2)).toLp (fun _ ↦ c)) x)
          (((memLp_const (μ := μContact) c (p := 2)).toLp (fun _ ↦ c)) x) ∂μContact = c ^ 2 := by
        have hc : (∫ x, inner ℝ (((memLp_const (μ := μContact) c (p := 2)).toLp (fun _ ↦ c)) x)
            (((memLp_const (μ := μContact) c (p := 2)).toLp (fun _ ↦ c)) x) ∂μContact) =
            ∫ _x, c ^ 2 ∂μContact := by
          refine integral_congr_ae ?_
          filter_upwards [hcoe] with x hx
          simp only [hx, RCLike.inner_apply, conj_trivial]; ring
        rw [hc, integral_const, μContact_real_univ, one_smul]
      rw [hint, Real.norm_eq_abs, sq_abs]

/-- Almost-everywhere constant representative of `constContactLp c`. -/
theorem coeFn_constContactLp (c : ℝ) : constContactLp c =ᵐ[μContact] fun _ ↦ c :=
  (memLp_const c (μ := μContact) (p := 2)).coeFn_toLp

@[simp, grind =] theorem inner_constContactLp (c₁ c₂ : ℝ) :
    inner ℝ (constContactLp c₁) (constContactLp c₂) = c₁ * c₂ := by
  rw [L2.inner_def]
  have hcongr : (∫ x, inner ℝ (constContactLp c₁ x) (constContactLp c₂ x) ∂μContact) =
      ∫ _x, (c₁ * c₂) ∂μContact := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_constContactLp c₁, coeFn_constContactLp c₂] with x hx₁ hx₂
    simp only [hx₁, hx₂, RCLike.inner_apply, conj_trivial]; ring
  rw [hcongr, integral_const, μContact_real_univ, one_smul]

/-- Squared `L²` norm of `constContactLp c`. -/
@[grind =] theorem norm_constContactLp_sq (c : ℝ) : ‖constContactLp c‖ ^ 2 = c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_constContactLp, sq]

/-- `L²` norm of `constContactLp c`. -/
@[simp, grind =] theorem norm_constContactLp (c : ℝ) : ‖constContactLp c‖ = |c| :=
  (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [norm_constContactLp_sq, sq_abs])

/-- `1`-dimensional submodule of constant scalar hybrid functions in `Lp ℝ 2 μContact`. -/
@[expose]
def constContactSubmodule : Submodule ℝ (Lp ℝ 2 μContact) :=
  LinearMap.range constContactLp.toLinearMap
theorem constContactSubmodule_def :
    constContactSubmodule = LinearMap.range constContactLp.toLinearMap := rfl
/-- Finite-dimensionality of `constContactSubmodule`. -/
scoped instance instFiniteDimensionalConstContactSubmodule :
    FiniteDimensional ℝ constContactSubmodule :=
  Module.Finite.range constContactLp.toLinearMap

/-- Continuous linear isometric embedding of constant `ℝ²` vectors into `Lp Euc2 2 μContact`. -/
@[expose]
def constContactVecLp : Euc2 →L[ℝ] Lp Euc2 2 μContact :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (memLp_const w (μ := μContact)).toLp (fun _ ↦ w)
      map_add' := fun w₁ w₂ ↦ by
        rw [← (memLp_const w₁ (μ := μContact)).toLp_add (memLp_const w₂ (μ := μContact)),
          MemLp.toLp_eq_toLp_iff]
        rfl
      map_smul' := fun r w ↦ by
        rw [RingHom.id_apply, ← (memLp_const w (μ := μContact)).toLp_const_smul r,
          MemLp.toLp_eq_toLp_iff]
        rfl }
    1 fun w ↦ by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg w)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcoe := (memLp_const (μ := μContact) w (p := 2)).coeFn_toLp
      have hw : (∫ x, inner ℝ (((memLp_const (μ := μContact) w (p := 2)).toLp (fun _ ↦ w)) x)
          (((memLp_const (μ := μContact) w (p := 2)).toLp (fun _ ↦ w)) x) ∂μContact) =
          ∫ _x, ‖w‖ ^ 2 ∂μContact := by
        refine integral_congr_ae ?_
        filter_upwards [hcoe] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      rw [hw, integral_const, μContact_real_univ, one_smul]

/-- Almost-everywhere constant representative of `constContactVecLp w`. -/
theorem coeFn_constContactVecLp (w : Euc2) : constContactVecLp w =ᵐ[μContact] fun _ ↦ w :=
  (memLp_const w (μ := μContact) (p := 2)).coeFn_toLp

/-- Squared `L²` norm of `constContactVecLp w`. -/
@[grind =] theorem norm_constContactVecLp_sq (w : Euc2) :
    ‖constContactVecLp w‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hw : (∫ x, inner ℝ (constContactVecLp w x) (constContactVecLp w x) ∂μContact) =
      ∫ _x, ‖w‖ ^ 2 ∂μContact := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_constContactVecLp w] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  rw [hw, integral_const, μContact_real_univ, one_smul]

@[simp, grind =] theorem norm_constContactVecLp (w : Euc2) : ‖constContactVecLp w‖ = ‖w‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_constContactVecLp_sq w)

/-- `2`-dimensional submodule of constant `ℝ²`-valued hybrid displacements in
`Lp Euc2 2 μContact`. -/
@[expose]
def constContactVecSubmodule : Submodule ℝ (Lp Euc2 2 μContact) :=
  LinearMap.range constContactVecLp.toLinearMap
theorem constContactVecSubmodule_def :
    constContactVecSubmodule = LinearMap.range constContactVecLp.toLinearMap := rfl
/-- Finite-dimensionality of `constContactVecSubmodule`. -/
scoped instance instFiniteDimensionalConstContactVecSubmodule :
    FiniteDimensional ℝ constContactVecSubmodule :=
  Module.Finite.range constContactVecLp.toLinearMap

/-! ### 2. Clamped `P₁` Spaces, Genuine Hooke Operators, and Sharp Inverse Inequality -/

private def affinePoly2D (a b c : ℝ) (x : Euc2) : ℝ :=
  a + b * x.ofLp 0 + c * x.ofLp 1

private theorem affinePoly2D_mem_polyFunSubmodule (a b c : ℝ) :
    affinePoly2D a b c ∈ Module.polyFunSubmodule Euc2 1 := by
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr
    ⟨MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
      MvPolynomial.C c * MvPolynomial.X 1, ?_, fun x ↦ by simp [affinePoly2D]⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  have hC : ∀ r : ℝ, (MvPolynomial.C r : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := fun r ↦ by
    rw [MvPolynomial.totalDegree_C]; exact zero_le_one
  have hCX : ∀ (r : ℝ) (j : Fin 2),
      (MvPolynomial.C r * MvPolynomial.X j : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    fun r j ↦ (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_X j).le
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le (hC a) (hCX b 0))) (hCX c 1))

private theorem gradient_affinePoly2D (a b c : ℝ) (x : Euc2) :
    gradient (affinePoly2D a b c) x = WithLp.toLp 2 ![b, c] := by
  let g : Euc2 := WithLp.toLp 2 ![b, c]
  have hfun : affinePoly2D a b c = fun z : Euc2 ↦ a + innerSL ℝ g z := by
    ext z
    simp only [affinePoly2D, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, g, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hfd : HasFDerivAt (affinePoly2D a b c) (innerSL ℝ g) x := by
    rw [hfun]
    simpa using ((innerSL ℝ g).hasFDerivAt (x := x)).const_add a
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, hfd.fderiv, innerSL_apply_apply]

private theorem polyFun_fin2_one_eq_affine (q : Module.polyFunSubmodule Euc2 1) (x : Euc2) :
    (q : Euc2 → ℝ) x =
      (q : Euc2 → ℝ) 0 +
        ((q : Euc2 → ℝ) (EuclideanSpace.single 0 1) - (q : Euc2 → ℝ) 0) * x.ofLp 0 +
        ((q : Euc2 → ℝ) (EuclideanSpace.single 1 1) - (q : Euc2 → ℝ) 0) * x.ofLp 1 := by
  let φ : (ℝ × ℝ × ℝ) →ₗ[ℝ] Module.polyFunSubmodule Euc2 1 :=
    { toFun := fun p ↦ ⟨affinePoly2D p.1 p.2.1 p.2.2,
        affinePoly2D_mem_polyFunSubmodule p.1 p.2.1 p.2.2⟩
      map_add' := fun p₁ p₂ ↦ by ext z; simp [affinePoly2D]; ring
      map_smul' := fun r p ↦ by ext z; simp [affinePoly2D]; ring }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨a, b, c⟩ h0
    have hz : ∀ z : Euc2, affinePoly2D a b c z = 0 := fun z ↦
      congrFun (congrArg Subtype.val h0) z
    have h_orig := hz 0
    have h_e0 := hz (EuclideanSpace.single 0 1)
    have h_e1 := hz (EuclideanSpace.single 1 1)
    simp only [affinePoly2D, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, add_zero] at *
    have h00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = 1 := by simp
    have h01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0 := by simp
    have h10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = 0 := by simp
    have h11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1 := by simp
    rw [h00, h01] at h_e0; rw [h10, h11] at h_e1
    ext <;> dsimp <;> linarith
  have hrange : LinearMap.range φ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_polyFunSubmodule,
      finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
    norm_num
  obtain ⟨⟨a, b, c⟩, hp⟩ := LinearMap.mem_range.mp (hrange.symm ▸ Submodule.mem_top : q ∈ _)
  have hval : ∀ z : Euc2, (q : Euc2 → ℝ) z = affinePoly2D a b c z := fun z ↦ by
    rw [← hp]; rfl
  have h00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = 1 := by simp
  have h01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0 := by simp
  have h10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = 0 := by simp
  have h11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1 := by simp
  simp only [hval, affinePoly2D, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, add_zero,
    h00, h01, h10, h11]
  ring

/-- Clamped `P₁` vector finite element space on body `i`, vanishing on the bottom edge `y = 0`. -/
abbrev ClampedBodySpace (i : Fin 2) : Type :=
  FiniteElement.zeroOnFacetsVecSubmodule (isConformingMesh_contactBody i) 1 (dirichletFacets i)

/-- Auxiliary `P₁` vector Lagrange element `x ↦ (p.1 * x_1, p.2 * x_1)` on body `i`. -/
@[expose]
def linearYVecSubmoduleElem (i : Fin 2) (p : ℝ × ℝ) :
    FiniteElement.lagrangeVecSubmodule (contactBodyDomain i) (contactBodyMesh i) 1 :=
  ⟨fun x ↦ WithLp.toLp 2 ![p.1 * x.ofLp 1, p.2 * x.ofLp 1], fun c ↦ by
    refine FiniteElement.mem_lagrangeSimplexSubmodule_iff.mpr ⟨?_, fun T _ ↦ ?_⟩
    · fin_cases c <;> exact continuousOn_const.mul ((PiLp.continuous_apply 2 _ 1).continuousOn)
    · fin_cases c
      · exact ⟨affinePoly2D 0 0 p.1, affinePoly2D_mem_polyFunSubmodule 0 0 p.1,
          fun x _ ↦ by simp [affinePoly2D]⟩
      · exact ⟨affinePoly2D 0 0 p.2, affinePoly2D_mem_polyFunSubmodule 0 0 p.2,
          fun x _ ↦ by simp [affinePoly2D]⟩⟩

private theorem barycentricCoord_contactBody_two (i : Fin 2) (x : Euc2) :
    FiniteElement.barycentricCoord (contactBodySimplex i) 2 x = x.ofLp 1 := by
  fin_cases i
  · exact (FiniteElement.barycentricCoord_refTriangle2D x).2.2
  · exact (barycentricCoord_leftRefTriangle2D x).2.2

/-- Exact linear isomorphism `(ℝ × ℝ) ≃ₗ[ℝ] ClampedBodySpace i` sending `(β, δ)` to the clamped
`P₁` displacement field `x ↦ (β x_1, δ x_1)` on `closure (contactBodyDomain i)`. -/
@[expose]
def clampedBodyEquiv (i : Fin 2) : (ℝ × ℝ) ≃ₗ[ℝ] ClampedBodySpace i where
  toFun p :=
    ⟨FiniteElement.toConformingVecFE (isConformingMesh_contactBody i)
        (linearYVecSubmoduleElem i p), by
      rw [FiniteElement.mem_zeroOnFacetsVecSubmodule_iff]
      intro b hb x hx
      rw [dirichletFacets_def, Finset.mem_singleton] at hb; subst hb
      have hx_cl : x ∈ closure (contactBodyDomain i) :=
        (isConformingMesh_contactBody i).closedInterior_subset_closure
          (Finset.mem_singleton_self _) hx.1
      have hy0 : x.ofLp 1 = 0 := by
        have hb2 := hx.2; rwa [mem_ofPred_eq, barycentricCoord_contactBody_two i x] at hb2
      rw [FiniteElement.toConformingVecFE_apply_of_mem_closure _ _ hx_cl]
      ext c; fin_cases c <;> simp [linearYVecSubmoduleElem, hy0]⟩
  map_add' p₁ p₂ := by
    ext x c
    by_cases hx : x ∈ closure (contactBodyDomain i)
    · change ((FiniteElement.toConformingVecFE (isConformingMesh_contactBody i)
          (linearYVecSubmoduleElem i (p₁ + p₂)) x).ofLp c) =
        (FiniteElement.toConformingVecFE (isConformingMesh_contactBody i)
          (linearYVecSubmoduleElem i p₁) x).ofLp c +
        (FiniteElement.toConformingVecFE (isConformingMesh_contactBody i)
          (linearYVecSubmoduleElem i p₂) x).ofLp c
      simp only [FiniteElement.toConformingVecFE_apply_of_mem_closure _ _ hx]
      fin_cases c <;> simp [linearYVecSubmoduleElem, add_mul]
    · change ((FiniteElement.toConformingVecFE (isConformingMesh_contactBody i)
          (linearYVecSubmoduleElem i (p₁ + p₂)) x).ofLp c) =
        (FiniteElement.toConformingVecFE (isConformingMesh_contactBody i)
          (linearYVecSubmoduleElem i p₁) x).ofLp c +
        (FiniteElement.toConformingVecFE (isConformingMesh_contactBody i)
          (linearYVecSubmoduleElem i p₂) x).ofLp c
      simp [FiniteElement.toConformingVecFE_apply_of_notMem_closure _ _ hx]
  map_smul' r p := by
    ext x c
    by_cases hx : x ∈ closure (contactBodyDomain i)
    · change ((FiniteElement.toConformingVecFE (isConformingMesh_contactBody i)
          (linearYVecSubmoduleElem i (r • p)) x).ofLp c) =
        r * (FiniteElement.toConformingVecFE (isConformingMesh_contactBody i)
          (linearYVecSubmoduleElem i p) x).ofLp c
      simp only [FiniteElement.toConformingVecFE_apply_of_mem_closure _ _ hx]
      fin_cases c <;> simp [linearYVecSubmoduleElem, mul_assoc]
    · change ((FiniteElement.toConformingVecFE (isConformingMesh_contactBody i)
          (linearYVecSubmoduleElem i (r • p)) x).ofLp c) =
        r * (FiniteElement.toConformingVecFE (isConformingMesh_contactBody i)
          (linearYVecSubmoduleElem i p) x).ofLp c
      simp [FiniteElement.toConformingVecFE_apply_of_notMem_closure _ _ hx]
  invFun v := ((v.1 (WithLp.toLp 2 ![0, 1])).ofLp 0, (v.1 (WithLp.toLp 2 ![0, 1])).ofLp 1)
  left_inv p := by
    have hv2 : WithLp.toLp 2 ![(0 : ℝ), 1] = (contactBodySimplex i).points 2 := by
      fin_cases i <;> rfl
    have hx_cl : WithLp.toLp 2 ![(0 : ℝ), 1] ∈ closure (contactBodyDomain i) := by
      rw [hv2]
      exact (isConformingMesh_contactBody i).closedInterior_subset_closure
        (Finset.mem_singleton_self _) ((contactBodySimplex i).point_mem_closedInterior 2)
    ext <;> simp [FiniteElement.toConformingVecFE_apply_of_mem_closure _ _ hx_cl,
      linearYVecSubmoduleElem]
  right_inv v := by
    apply Subtype.ext; rw [FiniteElement.ConformingFE.ext_iff_eqOn_closure]; intro x hx
    have hxT : x ∈ (contactBodySimplex i).closedInterior :=
      FiniteElement.closure_interior_closedInterior (contactBodySimplex i) ▸ hx
    rw [FiniteElement.toConformingVecFE_apply_of_mem_closure _ _ hx]; ext c
    let T := contactBodySimplex i
    have hT : T ∈ contactBodyMesh i := Finset.mem_singleton_self T
    let q := FiniteElement.localPolyRep hT (FiniteElement.ConformingFE.toSubmoduleLM (v.1.coord c))
    have heqOn := FiniteElement.eqOn_localPolyRep hT
      (FiniteElement.ConformingFE.toSubmoduleLM (v.1.coord c))
    have hv_p0 : (v.1 (T.points 0)).ofLp c = 0 := by
      have hp0_face : T.points 0 ∈ FiniteElement.simplexFace T 2 :=
        ⟨T.point_mem_closedInterior 0, by
          rw [mem_ofPred_eq, FiniteElement.barycentricCoord_apply_vertex]; simp⟩
      rw [v.2 (T, 2) (Finset.mem_singleton_self _) (T.points 0) hp0_face]; rfl
    have hv_p1 : (v.1 (T.points 1)).ofLp c = 0 := by
      have hp1_face : T.points 1 ∈ FiniteElement.simplexFace T 2 :=
        ⟨T.point_mem_closedInterior 1, by
          rw [mem_ofPred_eq, FiniteElement.barycentricCoord_apply_vertex]; simp⟩
      rw [v.2 (T, 2) (Finset.mem_singleton_self _) (T.points 1) hp1_face]; rfl
    have hq0 : (q : Euc2 → ℝ) 0 = 0 := by
      have hp0_eq : T.points 0 = 0 := by
        fin_cases i <;> (ext j; fin_cases j <;> simp [T, contactBodySimplex_def])
      rw [← hp0_eq, ← heqOn (T.point_mem_closedInterior 0)]; exact hv_p0
    have hq_e0 : (q : Euc2 → ℝ) (EuclideanSpace.single 0 1) = 0 := by
      have haff := polyFun_fin2_one_eq_affine q (T.points 1)
      have hq_p1 : (q : Euc2 → ℝ) (T.points 1) = 0 := by
        rw [← heqOn (T.point_mem_closedInterior 1)]; exact hv_p1
      rw [hq_p1, hq0] at haff
      fin_cases i
      · have hpt : T.points 1 = WithLp.toLp 2 ![(1 : ℝ), 0] := rfl
        rw [hpt] at haff; simp at haff; linarith
      · have hpt : T.points 1 = WithLp.toLp 2 ![(-1 : ℝ), 0] := rfl
        rw [hpt] at haff; simp at haff; linarith
    have hq_e1 : (q : Euc2 → ℝ) (EuclideanSpace.single 1 1) =
        (v.1 (WithLp.toLp 2 ![0, 1])).ofLp c := by
      have hp2_eq : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = T.points 2 := by
        fin_cases i <;> (ext j; fin_cases j <;> simp [T, contactBodySimplex_def])
      have hp2_val : T.points 2 = WithLp.toLp 2 ![(0 : ℝ), 1] := by fin_cases i <;> rfl
      rw [hp2_eq, ← heqOn (T.point_mem_closedInterior 2), hp2_val]; rfl
    have hqx := polyFun_fin2_one_eq_affine q x
    rw [hq0, hq_e0, hq_e1] at hqx
    have hvx : (v.1 x).ofLp c = (q : Euc2 → ℝ) x := heqOn hxT
    change ((linearYVecSubmoduleElem i
      ((v.1 (WithLp.toLp 2 ![0, 1])).ofLp 0, (v.1 (WithLp.toLp 2 ![0, 1])).ofLp 1)).1 x).ofLp c =
      (v.1 x).ofLp c
    rw [hvx, hqx]; fin_cases c <;> simp [linearYVecSubmoduleElem]

/-- Pointwise formula for `clampedBodyEquiv i p` on `(contactBodySimplex i).closedInterior`. -/
theorem clampedBodyEquiv_apply_closedInterior (i : Fin 2) (p : ℝ × ℝ) {x : Euc2}
    (hx : x ∈ (contactBodySimplex i).closedInterior) :
    ((clampedBodyEquiv i p).1 : Euc2 → Euc2) x =
      WithLp.toLp 2 ![p.1 * x.ofLp 1, p.2 * x.ofLp 1] := by
  have hx_cl : x ∈ closure (contactBodyDomain i) :=
    (isConformingMesh_contactBody i).closedInterior_subset_closure
      (Finset.mem_singleton_self _) hx
  exact FiniteElement.toConformingVecFE_apply_of_mem_closure _ _ hx_cl

/-- Squared `L²(Ω_i)` norm upper bound `‖clampedBodyEquiv i p‖ ^ 2 ≤ (1 / 2) * (p.1 ^ 2 + p.2 ^ 2)`.
-/
theorem norm_clampedBodyEquiv_sq_le (i : Fin 2) (p : ℝ × ℝ) :
    ‖clampedBodyEquiv i p‖ ^ 2 ≤ (1 / 2 : ℝ) * (p.1 ^ 2 + p.2 ^ 2) := by
  change ‖(clampedBodyEquiv i p).1‖ ^ 2 ≤ (1 / 2 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)
  rw [FiniteElement.ConformingFE.norm_sq_eq_setIntegral]
  have hcont : ContinuousOn (fun x : Euc2 ↦ ‖(clampedBodyEquiv i p).1 x‖ ^ 2)
      (closure (contactBodyDomain i)) :=
    ((clampedBodyEquiv i p).1.continuousOn_closure.norm).pow 2
  have hint : IntegrableOn (fun x : Euc2 ↦ ‖(clampedBodyEquiv i p).1 x‖ ^ 2)
      (contactBodyDomain i) volume :=
    (hcont.integrableOn_compact (isConformingMesh_contactBody i).isCompact_closure).mono_set
      subset_closure
  have hint_c : IntegrableOn (fun _ : Euc2 ↦ p.1 ^ 2 + p.2 ^ 2) (contactBodyDomain i) volume :=
    integrableOn_const (isConformingMesh_contactBody i).isBounded.measure_lt_top.ne
  have hle : ∫ x in contactBodyDomain i, ‖(clampedBodyEquiv i p).1 x‖ ^ 2 ≤
      ∫ _x in contactBodyDomain i, (p.1 ^ 2 + p.2 ^ 2) := by
    refine setIntegral_mono_on hint hint_c isOpen_interior.measurableSet fun x hx ↦ ?_
    have hxT : x ∈ (contactBodySimplex i).closedInterior := interior_subset hx
    have hcl := (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg
      (contactBodySimplex i) x).mp hxT
    have hy_nn : 0 ≤ x.ofLp 1 := by
      simpa [barycentricCoord_contactBody_two i x] using hcl 2
    have hy_le1 : x.ofLp 1 ≤ 1 := by
      have hsum := FiniteElement.sum_barycentricCoord (contactBodySimplex i) x
      rw [Fin.sum_univ_three, barycentricCoord_contactBody_two i x] at hsum
      linarith [hcl 0, hcl 1]
    have hy_sq : (x.ofLp 1) ^ 2 ≤ 1 := by nlinarith
    rw [clampedBodyEquiv_apply_closedInterior i p hxT, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  rw [setIntegral_const, volume_contactBodyDomain_real, smul_eq_mul] at hle; exact hle

/-- Canonical continuous linear Sobolev embedding
`ClampedBodySpace i →L[ℝ] TauCeti.PDE.SobolevH1Vec ⟨contactBodyDomain i, _⟩`. -/
@[expose]
def clampedBodyToSobolevL (i : Fin 2) :
    ClampedBodySpace i →L[ℝ]
      TauCeti.PDE.SobolevH1Vec ⟨contactBodyDomain i, (isConformingMesh_contactBody i).isOpen⟩ :=
  LinearMap.toContinuousLinearMap <|
    ((WithLp.linearEquiv 2 ℝ
        (Fin 2 → TauCeti.W1p volume
          ⟨contactBodyDomain i, (isConformingMesh_contactBody i).isOpen⟩ 2)).symm.toLinearMap.comp
      (FiniteElement.vecFEToW1p (isConformingMesh_contactBody i))).comp
      (Submodule.subtype
        (FiniteElement.zeroOnFacetsVecSubmodule (isConformingMesh_contactBody i) 1
          (dirichletFacets i)))

@[simp, grind =] theorem clampedBodyToSobolevL_apply (i : Fin 2) (v : ClampedBodySpace i)
    (c : Fin 2) :
    clampedBodyToSobolevL i v c =
      FiniteElement.scalarFEToW1p (isConformingMesh_contactBody i) (v.1.coord c) := by
  change (WithLp.linearEquiv 2 ℝ (Fin 2 → TauCeti.W1p volume
    ⟨contactBodyDomain i, (isConformingMesh_contactBody i).isOpen⟩ 2)).symm
      (FiniteElement.vecFEToW1p (isConformingMesh_contactBody i) v.1) c = _
  rfl

/-- Genuine isotropic Hooke elastic bilinear form on `ClampedBodySpace i`, pulled back directly
from `elasticBodyBilinearForm (lam i) (μ i)` on `TauCeti.PDE.SobolevH1Vec`. -/
@[expose]
def contactBodyBilin (lam μ : Fin 2 → ℝ) (i : Fin 2) :
    ClampedBodySpace i →L[ℝ] ClampedBodySpace i →L[ℝ] ℝ :=
  (((elasticBodyBilinearForm (lam i) (μ i)).comp (clampedBodyToSobolevL i)).flip.comp
    (clampedBodyToSobolevL i)).flip

theorem contactBodyBilin_apply (lam μ : Fin 2 → ℝ) (i : Fin 2) (v w : ClampedBodySpace i) :
    contactBodyBilin lam μ i v w =
      elasticBodyBilinearForm (lam i) (μ i)
        (clampedBodyToSobolevL i v) (clampedBodyToSobolevL i w) := rfl

/-- Symmetry of `contactBodyBilin lam μ i`. -/
theorem contactBodyBilin_symm (lam μ : Fin 2 → ℝ) (i : Fin 2) (v w : ClampedBodySpace i) :
    contactBodyBilin lam μ i v w = contactBodyBilin lam μ i w v :=
  elasticBodyBilinearForm_symm (lam i) (μ i) _ _

private theorem localPolyRep_clampedBodyEquiv (i : Fin 2) (p : ℝ × ℝ) (c : Fin 2)
    (hmem : contactBodySimplex i ∈ contactBodyMesh i := Finset.mem_singleton_self _) :
    FiniteElement.localPolyRep hmem
        (FiniteElement.ConformingFE.toSubmoduleLM ((clampedBodyEquiv i p).1.coord c)) =
      ⟨affinePoly2D 0 0 (if c = 0 then p.1 else p.2),
        affinePoly2D_mem_polyFunSubmodule 0 0 (if c = 0 then p.1 else p.2)⟩ := by
  apply FiniteElement.localPolyRep_eq_of_eqOn
  intro x hx
  change ((clampedBodyEquiv i p).1 x).ofLp c = affinePoly2D 0 0 (if c = 0 then p.1 else p.2) x
  rw [clampedBodyEquiv_apply_closedInterior i p hx]
  fin_cases c <;> simp [affinePoly2D]

private theorem compGrad_clampedBodyEquiv_of_mem (i : Fin 2) (p : ℝ × ℝ) (c : Fin 2) {x : Euc2}
    (hx : x ∈ contactBodyDomain i) :
    (clampedBodyEquiv i p).1.compGrad c x =
      WithLp.toLp 2 ![0, if c = 0 then p.1 else p.2] := by
  have hmem : contactBodySimplex i ∈ contactBodyMesh i := Finset.mem_singleton_self _
  change FiniteElement.piecewiseGrad
      (FiniteElement.ConformingFE.toSubmoduleLM ((clampedBodyEquiv i p).1.coord c)) x = _
  rw [(isConformingMesh_contactBody i).piecewiseGrad_eq_of_mem_interior hmem _ hx,
    localPolyRep_clampedBodyEquiv i p c hmem]
  exact gradient_affinePoly2D 0 0 (if c = 0 then p.1 else p.2) x

private theorem sobolevStrainMat_clampedBodyEquiv_ae (i : Fin 2) (p : ℝ × ℝ) :
    ∀ᵐ x ∂volume.restrict (contactBodyDomain i),
      sobolevStrainMat (clampedBodyToSobolevL i (clampedBodyEquiv i p)) x =
        symmStrainMat !![(0 : ℝ), p.1; 0, p.2] := by
  let Ωo : Opens Euc2 := ⟨contactBodyDomain i, (isConformingMesh_contactBody i).isOpen⟩
  let u := clampedBodyToSobolevL i (clampedBodyEquiv i p)
  have hpderiv : ∀ r s : Fin 2,
      ∀ᵐ x ∂volume.restrict (Ωo : Set Euc2),
        TauCeti.PDE.w1pPartialDerivL s (u r) x =
          (if s = 0 then 0 else if r = 0 then p.1 else p.2) := fun r s ↦ by
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae s (u r),
      FiniteElement.gradient_scalarFEToW1p_ae (isConformingMesh_contactBody i)
        ((clampedBodyEquiv i p).1.coord r),
      ae_restrict_mem (isConformingMesh_contactBody i).isOpen.measurableSet] with x h1 h2 hx
    rw [h1, clampedBodyToSobolevL_apply, h2]
    change inner ℝ (((clampedBodyEquiv i p).1).compGrad r x) (EuclideanSpace.single s 1) = _
    rw [compGrad_clampedBodyEquiv_of_mem i p r hx, EuclideanSpace.inner_single_right, one_mul]
    fin_cases s <;> simp
  have hstrain : ∀ r s : Fin 2,
      ∀ᵐ x ∂volume.restrict (Ωo : Set Euc2),
        sobolevStrainMat u x r s = symmStrainMat !![(0 : ℝ), p.1; 0, p.2] r s := fun r s ↦ by
    have hsmul := Lp.coeFn_smul (1 / 2 : ℝ)
      (TauCeti.PDE.w1pPartialDerivL s (u r) + TauCeti.PDE.w1pPartialDerivL r (u s))
    have hadd := Lp.coeFn_add (TauCeti.PDE.w1pPartialDerivL s (u r))
      (TauCeti.PDE.w1pPartialDerivL r (u s))
    filter_upwards [hsmul, hadd, hpderiv r s, hpderiv s r] with x hsm ha hrs hsr
    rw [sobolevStrainMat_apply, TauCeti.PDE.sobolevSymmStrainL_apply, hsm, Pi.smul_apply, ha,
      Pi.add_apply, hrs, hsr, smul_eq_mul, symmStrainMat_apply]
    fin_cases r <;> fin_cases s <;> simp
  filter_upwards [ae_all_iff.mpr fun r : Fin 2 ↦ ae_all_iff.mpr fun s : Fin 2 ↦ hstrain r s]
    with x hx
  ext r s
  exact hx r s

/-- Exact closed-form evaluation of `contactBodyBilin` on `clampedBodyEquiv`:
`contactBodyBilin lam μ i (clampedBodyEquiv i p) (clampedBodyEquiv i q) =
  (1 / 2) * (μ i * p.1 * q.1 + (lam i + 2 * μ i) * p.2 * q.2)`. -/
theorem contactBodyBilin_clampedBodyEquiv (lam μ : Fin 2 → ℝ) (i : Fin 2) (p q : ℝ × ℝ) :
    contactBodyBilin lam μ i (clampedBodyEquiv i p) (clampedBodyEquiv i q) =
      (1 / 2 : ℝ) * (μ i * p.1 * q.1 + (lam i + 2 * μ i) * p.2 * q.2) := by
  rw [contactBodyBilin_apply, elasticBodyBilinearForm_eq_integral_hookeStressMat]
  let E₁ : Matrix (Fin 2) (Fin 2) ℝ := symmStrainMat !![(0 : ℝ), p.1; 0, p.2]
  let E₂ : Matrix (Fin 2) (Fin 2) ℝ := symmStrainMat !![(0 : ℝ), q.1; 0, q.2]
  have hcongr :
      (∫ x in (⟨contactBodyDomain i, (isConformingMesh_contactBody i).isOpen⟩ : Opens Euc2),
        ∑ r : Fin 2, ∑ s : Fin 2,
          hookeStressMat (lam i) (μ i)
            (sobolevStrainMat (clampedBodyToSobolevL i (clampedBodyEquiv i p)) x) r s *
            sobolevStrainMat (clampedBodyToSobolevL i (clampedBodyEquiv i q)) x r s) =
      ∫ _x in contactBodyDomain i,
        (∑ r : Fin 2, ∑ s : Fin 2, hookeStressMat (lam i) (μ i) E₁ r s * E₂ r s) := by
    refine integral_congr_ae ?_
    filter_upwards [sobolevStrainMat_clampedBodyEquiv_ae i p,
      sobolevStrainMat_clampedBodyEquiv_ae i q] with x hp hq
    rw [hp, hq]
  rw [hcongr, setIntegral_const, volume_contactBodyDomain_real, smul_eq_mul,
    sum_hookeStressMat_mul]
  simp only [E₁, E₂, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
    symmStrainMat_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Strict Korn/Hooke coercivity of `contactBodyBilin` on `ClampedBodySpace i`: whenever
`0 ≤ lam i` and `0 < μ i` for each `i`, `min (μ 0) (μ 1) * ‖w‖ ^ 2 ≤ contactBodyBilin lam μ i w w`.
-/
theorem contactBodyBilin_coercive {lam μ : Fin 2 → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hμ : ∀ i, 0 < μ i) (i : Fin 2) (w : ClampedBodySpace i) :
    min (μ 0) (μ 1) * ‖w‖ ^ 2 ≤ contactBodyBilin lam μ i w w := by
  let p := (clampedBodyEquiv i).symm w
  have hw : w = clampedBodyEquiv i p := ((clampedBodyEquiv i).apply_symm_apply w).symm
  rw [hw, contactBodyBilin_clampedBodyEquiv]
  have hnorm := norm_clampedBodyEquiv_sq_le i p
  have hmin : min (μ 0) (μ 1) ≤ μ i := by
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hmin_nn : 0 ≤ min (μ 0) (μ 1) := le_min (hμ 0).le (hμ 1).le
  have h1 : min (μ 0) (μ 1) * ‖clampedBodyEquiv i p‖ ^ 2 ≤
      μ i * ((1 / 2 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) :=
    (mul_le_mul_of_nonneg_left hnorm hmin_nn).trans
      (mul_le_mul_of_nonneg_right hmin (by positivity))
  have hlami := hlam i
  have hμi := (hμ i).le
  nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- Positive semidefiniteness of `contactBodyBilin` when `0 ≤ μ i` and `0 ≤ lam i + 2 * μ i`. -/
theorem contactBodyBilin_nonneg {lam μ : Fin 2 → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hmod : ∀ i, 0 ≤ lam i + 2 * μ i) (i : Fin 2) (w : ClampedBodySpace i) :
    0 ≤ contactBodyBilin lam μ i w w := by
  let p := (clampedBodyEquiv i).symm w
  rw [((clampedBodyEquiv i).apply_symm_apply w).symm, contactBodyBilin_clampedBodyEquiv]
  nlinarith [hμ i, hmod i, sq_nonneg p.1, sq_nonneg p.2]

/-- Normal vector `n_{i,0} = -n_i` on `contactInterface` pointing from `Ω₀` into `Ω_i` (`(1, 0)`
for `i = 0`, `(-1, 0)` for `i = 1`). -/
@[expose]
def interfaceNormalToBody (i : Fin 2) : Euc2 :=
  -FiniteElement.simplexOutwardNormal (contactBodySimplex i) 1
theorem interfaceNormalToBody_def (i : Fin 2) :
    interfaceNormalToBody i = -FiniteElement.simplexOutwardNormal (contactBodySimplex i) 1 := rfl

/-- Explicit values `(1, 0)` and `(-1, 0)` of `interfaceNormalToBody` at `0` and `1`. -/
theorem interfaceNormalToBody_apply :
    interfaceNormalToBody 0 = WithLp.toLp 2 ![(1 : ℝ), 0] ∧
      interfaceNormalToBody 1 = WithLp.toLp 2 ![(-1 : ℝ), 0] := by
  refine ⟨?_, ?_⟩
  · change -FiniteElement.simplexOutwardNormal FiniteElement.refTriangle2D 1 = _
    rw [simplexOutwardNormal_refTriangle2D_one]
    ext c; fin_cases c <;> simp
  · change -FiniteElement.simplexOutwardNormal leftRefTriangle2D 1 = _
    rw [simplexOutwardNormal_leftRefTriangle2D_one]
    ext c; fin_cases c <;> simp

private theorem contactInterface_subset_closure (i : Fin 2) :
    contactInterface ⊆ closure (contactBodyDomain i) := by
  have hface : contactInterface = FiniteElement.simplexFace (contactBodySimplex i) 1 := by
    fin_cases i
    · rfl
    · exact simplexFace_leftRefTriangle2D_one.symm
  rw [hface]
  exact Set.inter_subset_left.trans
    ((isConformingMesh_contactBody i).closedInterior_subset_closure (Finset.mem_singleton_self _))

theorem memLp_contactBodyJump (i : Fin 2) (v : ClampedBodySpace i) :
    MemLp (fun x : Euc2 ↦ inner ℝ (interfaceNormalToBody i) (v.1 x)) 2 μContact := by
  have hcont : ContinuousOn (fun x : Euc2 ↦ inner ℝ (interfaceNormalToBody i) (v.1 x))
      contactInterface :=
    continuousOn_const.inner (v.1.continuousOn_closure.mono (contactInterface_subset_closure i))
  have hcpt : IsCompact contactInterface :=
    FiniteElement.isCompact_simplexFace FiniteElement.refTriangle2D 1
  have hmeas : MeasurableSet contactInterface :=
    FiniteElement.measurableSet_simplexFace FiniteElement.refTriangle2D 1
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hcont
  refine (memLp_top_of_bound ?_ M ?_).mono_exponent le_top
  · exact hcont.aestronglyMeasurable_of_subset_isCompact hcpt hmeas Subset.rfl
  · rw [μContact_def]
    exact (ae_restrict_iff' hmeas).mpr (Eventually.of_forall hM)

/-- Continuous linear normal boundary trace map `ClampedBodySpace i →L[ℝ] Lp ℝ 2 μContact`
evaluating `x ↦ ⟪interfaceNormalToBody i, v(x)⟫_ℝ` on `contactInterface`. -/
@[expose]
def contactBodyJump (i : Fin 2) : ClampedBodySpace i →L[ℝ] Lp ℝ 2 μContact :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (memLp_contactBodyJump i v).toLp
          (fun x ↦ inner ℝ (interfaceNormalToBody i) (v.1 x))
      map_add' := fun v₁ v₂ ↦ by
        rw [← (memLp_contactBodyJump i v₁).toLp_add (memLp_contactBodyJump i v₂),
          MemLp.toLp_eq_toLp_iff]
        exact Eventually.of_forall fun x ↦ by simp [inner_add_right]
      map_smul' := fun r v ↦ by
        rw [RingHom.id_apply, ← (memLp_contactBodyJump i v).toLp_const_smul r,
          MemLp.toLp_eq_toLp_iff]
        exact Eventually.of_forall fun x ↦ by simp [real_inner_smul_right] }

/-- Almost-everywhere evaluation of `contactBodyJump i v`. -/
theorem coeFn_contactBodyJump (i : Fin 2) (v : ClampedBodySpace i) :
    contactBodyJump i v =ᵐ[μContact] fun x ↦ inner ℝ (interfaceNormalToBody i) (v.1 x) :=
  MemLp.coeFn_toLp (memLp_contactBodyJump i v)

@[simp, grind =] theorem contactBodyJump_vertical_eq_zero (i : Fin 2) (δ : ℝ) :
    contactBodyJump i (clampedBodyEquiv i (0, δ)) = 0 := by
  refine Lp.ext ?_
  have hmem : ∀ᵐ x ∂μContact, x ∈ (contactBodySimplex i).closedInterior := by
    rw [μContact_def]
    refine (ae_restrict_iff'
      (FiniteElement.measurableSet_simplexFace FiniteElement.refTriangle2D 1)).mpr
      (Eventually.of_forall fun x hx ↦ ?_)
    have hcl := contactInterface_subset_closure i hx
    rwa [contactBodyDomain_def, FiniteElement.closure_interior_closedInterior] at hcl
  filter_upwards [coeFn_contactBodyJump i (clampedBodyEquiv i (0, δ)), hmem,
    Lp.coeFn_zero ℝ 2 μContact] with x hx hxT hz0
  rw [hx, hz0, Pi.zero_apply, clampedBodyEquiv_apply_closedInterior i (0, δ) hxT]
  fin_cases i
  · change inner ℝ (interfaceNormalToBody 0) (WithLp.toLp 2 ![0 * x.ofLp 1, δ * x.ofLp 1]) = 0
    rw [interfaceNormalToBody_apply.1, PiLp.inner_apply, Fin.sum_univ_two]; simp
  · change inner ℝ (interfaceNormalToBody 1) (WithLp.toLp 2 ![0 * x.ofLp 1, δ * x.ofLp 1]) = 0
    rw [interfaceNormalToBody_apply.2, PiLp.inner_apply, Fin.sum_univ_two]; simp

/-- Constant elementwise `2 × 2` Jacobian matrix of a `ClampedBodySpace i` field. -/
@[expose]
def p1GradMatrix (i : Fin 2) : ClampedBodySpace i →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun v r c :=
    (gradient (FiniteElement.localPolyRep (Finset.mem_singleton_self (contactBodySimplex i) :
        contactBodySimplex i ∈ contactBodyMesh i)
      (FiniteElement.ConformingFE.toSubmoduleLM (v.1.coord r)) : Euc2 → ℝ) 0).ofLp c
  map_add' v₁ v₂ := by
    ext r c
    have hmem : contactBodySimplex i ∈ contactBodyMesh i := Finset.mem_singleton_self _
    have hcoord : (v₁ + v₂).1.coord r = v₁.1.coord r + v₂.1.coord r := rfl
    change (gradient (FiniteElement.localPolyRep hmem
        (FiniteElement.ConformingFE.toSubmoduleLM ((v₁ + v₂).1.coord r)) : Euc2 → ℝ) 0).ofLp c =
      (gradient (FiniteElement.localPolyRep hmem
        (FiniteElement.ConformingFE.toSubmoduleLM (v₁.1.coord r)) : Euc2 → ℝ) 0).ofLp c +
      (gradient (FiniteElement.localPolyRep hmem
        (FiniteElement.ConformingFE.toSubmoduleLM (v₂.1.coord r)) : Euc2 → ℝ) 0).ofLp c
    rw [hcoord, map_add, map_add, FiniteElement.gradient_polyFun_add, WithLp.ofLp_add, Pi.add_apply]
  map_smul' k v := by
    ext r c
    have hmem : contactBodySimplex i ∈ contactBodyMesh i := Finset.mem_singleton_self _
    have hcoord : (k • v).1.coord r = k • v.1.coord r := rfl
    change (gradient (FiniteElement.localPolyRep hmem
        (FiniteElement.ConformingFE.toSubmoduleLM ((k • v).1.coord r)) : Euc2 → ℝ) 0).ofLp c =
      k * (gradient (FiniteElement.localPolyRep hmem
        (FiniteElement.ConformingFE.toSubmoduleLM (v.1.coord r)) : Euc2 → ℝ) 0).ofLp c
    rw [hcoord, map_smul, map_smul, FiniteElement.gradient_polyFun_smul, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]

/-- Genuine linear normal surface stress operator `σ_n : ClampedBodySpace i →ₗ[ℝ] Lp ℝ 2 μContact`
built from `scalarNormalStress (lam i) (μ i)` and the exterior unit normal on `contactInterface`. -/
@[expose]
def contactBodyNormalStress (lam μ : Fin 2 → ℝ) (i : Fin 2) :
    ClampedBodySpace i →ₗ[ℝ] Lp ℝ 2 μContact where
  toFun v := constContactLp
    (scalarNormalStress (lam i) (μ i)
      (FiniteElement.simplexOutwardNormal (contactBodySimplex i) 1) (p1GradMatrix i v))
  map_add' v₁ v₂ := by rw [map_add, scalarNormalStress_add, map_add]
  map_smul' r v := by
    rw [map_smul, scalarNormalStress_smul, RingHom.id_apply, ← smul_eq_mul, map_smul]

/-- Exact evaluation of `contactBodyNormalStress` on `clampedBodyEquiv`:
`contactBodyNormalStress lam μ i (clampedBodyEquiv i p) = constContactLp (lam i * p.2)`. -/
@[simp, grind =]
theorem contactBodyNormalStress_clampedBodyEquiv (lam μ : Fin 2 → ℝ) (i : Fin 2) (p : ℝ × ℝ) :
    contactBodyNormalStress lam μ i (clampedBodyEquiv i p) = constContactLp (lam i * p.2) := by
  have hmem : contactBodySimplex i ∈ contactBodyMesh i := Finset.mem_singleton_self _
  have hmat : p1GradMatrix i (clampedBodyEquiv i p) = !![(0 : ℝ), p.1; 0, p.2] := by
    ext r c
    change (gradient (FiniteElement.localPolyRep hmem
        (FiniteElement.ConformingFE.toSubmoduleLM ((clampedBodyEquiv i p).1.coord r)) : Euc2 → ℝ)
        0).ofLp c = _
    rw [localPolyRep_clampedBodyEquiv i p r hmem, gradient_affinePoly2D]
    fin_cases r <;> fin_cases c <;> simp
  change constContactLp (scalarNormalStress (lam i) (μ i)
    (FiniteElement.simplexOutwardNormal (contactBodySimplex i) 1)
    (p1GradMatrix i (clampedBodyEquiv i p))) = constContactLp (lam i * p.2)
  congr 1
  rw [hmat, scalarNormalStress_eq_quadratic,
    FiniteElement.norm_simplexOutwardNormal (contactBodySimplex i) 1]
  fin_cases i
  · have hn0 : FiniteElement.simplexOutwardNormal (contactBodySimplex 0) 1 =
        WithLp.toLp 2 ![(-1 : ℝ), 0] := by
      simpa [contactBodySimplex_def] using simplexOutwardNormal_refTriangle2D_one
    simp [hn0, Matrix.trace, Matrix.diag, Fin.sum_univ_two, symmStrainMat_apply]
  · have hn1 : FiniteElement.simplexOutwardNormal (contactBodySimplex 1) 1 =
        WithLp.toLp 2 ![(1 : ℝ), 0] := by
      simpa [contactBodySimplex_def] using simplexOutwardNormal_leftRefTriangle2D_one
    simp [hn1, Matrix.trace, Matrix.diag, Fin.sum_univ_two, symmStrainMat_apply]

/-- Exact sharp discrete inverse constant
`C₁ = max (2 * √2 * λ₀² / (λ₀ + 2 μ₀)) (2 * √2 * λ₁² / (λ₁ + 2 μ₁))` for the two-triangle
clamped `P₁` contact system. -/
@[expose]
def sharpInverseConst (lam μ : Fin 2 → ℝ) : ℝ :=
  max (2 * Real.sqrt 2 * (lam 0) ^ 2 / (lam 0 + 2 * μ 0))
    (2 * Real.sqrt 2 * (lam 1) ^ 2 / (lam 1 + 2 * μ 1))

/-- Definitional unfolding of `sharpInverseConst`. -/
theorem sharpInverseConst_def (lam μ : Fin 2 → ℝ) :
    sharpInverseConst lam μ =
      max (2 * Real.sqrt 2 * (lam 0) ^ 2 / (lam 0 + 2 * μ 0))
        (2 * Real.sqrt 2 * (lam 1) ^ 2 / (lam 1 + 2 * μ 1)) := rfl

/-- Strict positivity of `sharpInverseConst` when `0 < lam 0` and `0 < lam 0 + 2 * μ 0`. -/
theorem sharpInverseConst_pos {lam μ : Fin 2 → ℝ} (hlam0 : 0 < lam 0)
    (hmod0 : 0 < lam 0 + 2 * μ 0) : 0 < sharpInverseConst lam μ :=
  lt_of_lt_of_le (div_pos (by positivity) hmod0) (le_max_left _ _)

/-- Nonnegativity of `sharpInverseConst` when `0 < lam 0 + 2 * μ 0`. -/
theorem sharpInverseConst_nonneg {lam μ : Fin 2 → ℝ} (hmod0 : 0 < lam 0 + 2 * μ 0) :
    0 ≤ sharpInverseConst lam μ :=
  le_trans (div_nonneg (by positivity) hmod0.le) (le_max_left _ _)

/-- Sharp discrete inverse inequality `‖w‖_c² ≤ sharpInverseConst lam μ * γ₀⁻¹ * ‖w‖_a²` in both
`HybridCase.case1` and `HybridCase.case2` on `ProductDisp V₀ ClampedBodySpace`. -/
theorem stressSeminormSq_le_sharpInverseConst {V₀ : Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) {lam μ : Fin 2 → ℝ} {γ₀ : ℝ}
    (hγ : 0 < γ₀) (hμ : ∀ i, 0 ≤ μ i) (hmod : ∀ i, 0 < lam i + 2 * μ i)
    (ha₀_nn : hc = .case2 → ∀ v₀ : V₀, 0 ≤ a₀ v₀ v₀)
    (w : ProductDisp V₀ ClampedBodySpace) :
    stressSeminormSq contactMeasureFam (contactBodyNormalStress lam μ) γ₀ contactMeshSize w ≤
      sharpInverseConst lam μ * γ₀⁻¹ * activeEnergyNormSq hc a₀ (contactBodyBilin lam μ) w := by
  rw [stressSeminormSq_def]
  have hterm : ∀ i : Fin 2,
      γ₀⁻¹ * meshBoundaryNormSq (contactMeshSize i) (-(1 / 2))
          (contactBodyNormalStress lam μ i (w.snd i)) ≤
        sharpInverseConst lam μ * γ₀⁻¹ * contactBodyBilin lam μ i (w.snd i) (w.snd i) := by
    intro i
    let p := (clampedBodyEquiv i).symm (w.snd i)
    have hw : w.snd i = clampedBodyEquiv i p := ((clampedBodyEquiv i).apply_symm_apply _).symm
    rw [hw, contactBodyNormalStress_clampedBodyEquiv, contactBodyBilin_clampedBodyEquiv,
      meshBoundaryNormSq_neg_half, contactMeshSize_apply, norm_constContactLp_sq]
    have hci_le : 2 * Real.sqrt 2 * (lam i) ^ 2 / (lam i + 2 * μ i) ≤ sharpInverseConst lam μ := by
      rw [sharpInverseConst_def]
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hpos_mod := hmod i
    have hstep1 : Real.sqrt 2 * (lam i * p.2) ^ 2 =
        (2 * Real.sqrt 2 * (lam i) ^ 2 / (lam i + 2 * μ i)) *
          ((1 / 2 : ℝ) * (lam i + 2 * μ i) * p.2 ^ 2) := by
      field_simp [hpos_mod.ne']
    have hstep2 : (1 / 2 : ℝ) * (lam i + 2 * μ i) * p.2 ^ 2 ≤
        (1 / 2 : ℝ) * (μ i * p.1 * p.1 + (lam i + 2 * μ i) * p.2 * p.2) := by
      nlinarith [hμ i, sq_nonneg p.1]
    have hstep3 : Real.sqrt 2 * (lam i * p.2) ^ 2 ≤
        sharpInverseConst lam μ *
          ((1 / 2 : ℝ) * (μ i * p.1 * p.1 + (lam i + 2 * μ i) * p.2 * p.2)) := by
      rw [hstep1]
      have hquad : 0 ≤ (1 / 2 : ℝ) * (μ i * p.1 * p.1 + (lam i + 2 * μ i) * p.2 * p.2) := by
        nlinarith [hμ i, hpos_mod.le, sq_nonneg p.1, sq_nonneg p.2]
      exact (mul_le_mul_of_nonneg_left hstep2 (div_nonneg (by positivity) hpos_mod.le)).trans
        (mul_le_mul_of_nonneg_right hci_le hquad)
    calc
      γ₀⁻¹ * (Real.sqrt 2 * (lam i * p.2) ^ 2) ≤
          γ₀⁻¹ * (sharpInverseConst lam μ *
            ((1 / 2 : ℝ) * (μ i * p.1 * p.1 + (lam i + 2 * μ i) * p.2 * p.2))) :=
        mul_le_mul_of_nonneg_left hstep3 (inv_nonneg.mpr hγ.le)
      _ = sharpInverseConst lam μ * γ₀⁻¹ *
            ((1 / 2 : ℝ) * (μ i * p.1 * p.1 + (lam i + 2 * μ i) * p.2 * p.2)) := by ring
  have hsum :
      ∑ i : Fin 2, γ₀⁻¹ * meshBoundaryNormSq (contactMeshSize i) (-(1 / 2))
          (contactBodyNormalStress lam μ i (w.snd i)) ≤
        sharpInverseConst lam μ * γ₀⁻¹ *
          ∑ i : Fin 2, contactBodyBilin lam μ i (w.snd i) (w.snd i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  cases hc
  · simpa [activeEnergyNormSq_def] using hsum
  · have ha0 := ha₀_nn rfl w.fst
    have hm : 0 ≤ sharpInverseConst lam μ * γ₀⁻¹ * a₀ w.fst w.fst :=
      mul_nonneg (mul_nonneg (sharpInverseConst_nonneg (hmod 0)) (inv_nonneg.mpr hγ.le)) ha0
    rw [activeEnergyNormSq_def, activeFormA_case2, mul_add]
    linarith

/-! ### 3. Joint Non-Vacuity on Plane-Strain Hertz Elastic Bodies -/

/-- Plane-strain Lamé parameters `λ_i` for the Hertz benchmark moduli
`(E₁, ν₁) = (2000, 0.3)` and `(E₂, ν₂) = (7000, 0.3)`. -/
@[expose]
def hertzLambda : Fin 2 → ℝ := ![hertzSphereLambda, hertzBlockLambda]
theorem hertzLambda_def : hertzLambda = ![hertzSphereLambda, hertzBlockLambda] := rfl

/-- Plane-strain shear moduli `μ_i` for the Hertz benchmark moduli
`(E₁, ν₁) = (2000, 0.3)` and `(E₂, ν₂) = (7000, 0.3)`. -/
@[expose]
def hertzMu : Fin 2 → ℝ := ![hertzSphereMu, hertzBlockMu]
theorem hertzMu_def : hertzMu = ![hertzSphereMu, hertzBlockMu] := rfl

/-- Strict positivity of `hertzLambda i` for both bodies. -/
theorem hertzLambda_pos (i : Fin 2) : 0 < hertzLambda i := by
  fin_cases i
  · exact hertzSphereLambda_pos
  · exact hertzBlockLambda_pos

/-- Strict positivity of `hertzMu i` for both bodies. -/
theorem hertzMu_pos (i : Fin 2) : 0 < hertzMu i := by
  fin_cases i
  · exact hertzSphereMu_pos
  · exact hertzBlockMu_pos

/-- Scalar hybrid jump operator on `Lp ℝ 2 μContact` (`id` on body `0`, `-id` on body `1`,
matching opposing normals across `contactInterface`). -/
@[expose]
def scalarHybridJump : Fin 2 → (Lp ℝ 2 μContact →L[ℝ] Lp ℝ 2 μContact) :=
  ![ContinuousLinearMap.id ℝ (Lp ℝ 2 μContact), -ContinuousLinearMap.id ℝ (Lp ℝ 2 μContact)]

@[simp, grind =] theorem scalarHybridJump_zero_apply (v₀ : Lp ℝ 2 μContact) :
    scalarHybridJump 0 v₀ = v₀ := rfl
@[simp, grind =] theorem scalarHybridJump_one_apply (v₀ : Lp ℝ 2 μContact) :
    scalarHybridJump 1 v₀ = -v₀ := rfl

/-- Injectivity of `scalarHybridJump 0` on `constContactSubmodule`. -/
theorem scalarHybridJump_zero_injective :
    ∀ v₀ ∈ constContactSubmodule, scalarHybridJump 0 v₀ = 0 → v₀ = 0 := fun _ _ h ↦ h

/-- Coercive symmetric `L²(μContact)` bilinear form `a₀(u₀, v₀) = α₀ * ⟪u₀, v₀⟫_ℝ` for physical
hybrid modeling (`HybridCase.case2`). -/
@[expose]
def scalarHybridBilin (α₀ : ℝ) : Lp ℝ 2 μContact →L[ℝ] Lp ℝ 2 μContact →L[ℝ] ℝ :=
  α₀ • LinearMap.mkContinuous₂
    { toFun := fun u₀ ↦
        { toFun := fun v₀ ↦ inner ℝ u₀ v₀
          map_add' := fun v₁ v₂ ↦ inner_add_right u₀ v₁ v₂
          map_smul' := fun c v₀ ↦ by simp [real_inner_smul_right] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v₀ ↦ inner_add_left u₁ u₂ v₀
      map_smul' := fun c u₀ ↦ LinearMap.ext fun v₀ ↦ by simp [real_inner_smul_left] }
    1 fun u₀ v₀ ↦ by simpa [one_mul] using abs_real_inner_le_norm u₀ v₀

@[simp, grind =] theorem scalarHybridBilin_apply (α₀ : ℝ) (u₀ v₀ : Lp ℝ 2 μContact) :
    scalarHybridBilin α₀ u₀ v₀ = α₀ * inner ℝ u₀ v₀ := rfl
/-- Symmetry of `scalarHybridBilin α₀`. -/
theorem scalarHybridBilin_symm (α₀ : ℝ) (u₀ v₀ : Lp ℝ 2 μContact) :
    scalarHybridBilin α₀ u₀ v₀ = scalarHybridBilin α₀ v₀ u₀ := by simp [real_inner_comm]
/-- Diagonal evaluation `scalarHybridBilin α₀ v₀ v₀ = α₀ * ‖v₀‖ ^ 2`. -/
theorem scalarHybridBilin_self (α₀ : ℝ) (v₀ : Lp ℝ 2 μContact) :
    scalarHybridBilin α₀ v₀ v₀ = α₀ * ‖v₀‖ ^ 2 := by simp

/-- Joint intended-domain non-vacuity witness for the plane-strain Hertz two-triangle contact
system (`(E₁, ν₁) = (2000, 0.3)` and `(E₂, ν₂) = (7000, 0.3)`): for every `γ₀` satisfying
`12 * sharpInverseConst hertzLambda hertzMu ≤ γ₀`, arbitrary external forcing `(l₀, lBody)`, and
arbitrary initial gap `ρ`, both the Case 2 unilateral contact system (`mode = fun _ ↦ .inequality`)
and the Case 1 tied-hybrid contact system (`mode = ![.equality, .inequality]`, `l₀ = 0`) admit
unique discrete solutions in `discreteProductSubmodule constContactSubmodule (fun _ ↦ ⊤)`, satisfy
discrete stability and global augmented Lagrangian optimality, and satisfy the uniform
best-approximation estimate against every consistent solution `u`. -/
theorem hertz_two_triangle_contact_wellPosed
    (l₀ : StrongDual ℝ (Lp ℝ 2 μContact))
    (lBody : ∀ i : Fin 2, StrongDual ℝ (ClampedBodySpace i))
    (ρ : ∀ _ : Fin 2, Lp ℝ 2 μContact) {γ₀ : ℝ}
    (hγ_large : 12 * sharpInverseConst hertzLambda hertzMu ≤ γ₀) :
    let Vh : ∀ i : Fin 2, Submodule ℝ (ClampedBodySpace i) := fun _ ↦ ⊤
    let Wh := discreteProductSubmodule constContactSubmodule Vh
    let α_coer := min (hertzMu 0) (hertzMu 1)
    let a₀ := scalarHybridBilin α_coer
    let aBody := contactBodyBilin hertzLambda hertzMu
    let σn := contactBodyNormalStress hertzLambda hertzMu
    let C₁ := sharpInverseConst hertzLambda hertzMu
    let mode2 : Fin 2 → ConstraintMode := fun _ ↦ .inequality
    let mode1 : Fin 2 → ConstraintMode := ![.equality, .inequality]
    0 < γ₀ ∧ 0 < α_coer ∧ C₁ < γ₀ ∧
      (∃! u_h2 : Wh,
        ∀ v : Wh,
          formA contactMeasureFam .case2 a₀ aBody σn scalarHybridJump contactBodyJump ρ γ₀
              contactMeshSize mode2 u_h2.1 v.1 =
            formL l₀ lBody v.1) ∧
      (∀ u_h2 : Wh,
        (∀ v : Wh,
          formA contactMeasureFam .case2 a₀ aBody σn scalarHybridJump contactBodyJump ρ γ₀
              contactMeshSize mode2 u_h2.1 v.1 =
            formL l₀ lBody v.1) →
        IsMinOn (augmentedLagrangian contactMeasureFam .case2 a₀ aBody l₀ lBody σn scalarHybridJump
            contactBodyJump ρ γ₀ contactMeshSize mode2)
          (Wh : Set (ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace)) u_h2.1 ∧
        ∀ (u : ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace),
          (∀ v ∈ Wh,
            formA contactMeasureFam .case2 a₀ aBody σn scalarHybridJump contactBodyJump ρ γ₀
                contactMeshSize mode2 u v =
              formL l₀ lBody v) →
          ∀ v_h ∈ Wh,
            activeEnergyNormSq .case2 a₀ aBody (u - u_h2.1) +
                ∑ i : Fin 2,
                  γ₀⁻¹ * meshBoundaryNormSq (contactMeshSize i) (-(1 / 2))
                    (nitscheStressOp contactMeasureFam σn scalarHybridJump contactBodyJump ρ γ₀
                        contactMeshSize mode2 i u -
                      nitscheStressOp contactMeasureFam σn scalarHybridJump contactBodyJump ρ γ₀
                        contactMeshSize mode2 i u_h2.1) ≤
              (8 + 12 * C₁) *
                ((1 + γ₀⁻¹) * activeEnergyNormSq .case2 a₀ aBody (u - v_h) +
                  ∑ i : Fin 2,
                    (γ₀⁻¹ * meshBoundaryNormSq (contactMeshSize i) (-(1 / 2))
                        (σn i ((u - v_h).snd i)) +
                      γ₀ * meshBoundaryNormSq (contactMeshSize i) (1 / 2)
                        (jumpDisp contactMeasureFam scalarHybridJump contactBodyJump i
                          (u - v_h))))) ∧
      (∃! u_h1 : Wh,
        ∀ v : Wh,
          formA contactMeasureFam .case1 0 aBody σn scalarHybridJump contactBodyJump ρ γ₀
              contactMeshSize mode1 u_h1.1 v.1 =
            formL (0 : StrongDual ℝ (Lp ℝ 2 μContact)) lBody v.1) := by
  intro Vh Wh α_coer a₀ aBody σn C₁ mode2 mode1
  have hlam_pos : ∀ i, 0 < hertzLambda i := hertzLambda_pos
  have hμ_pos : ∀ i, 0 < hertzMu i := hertzMu_pos
  have hmod_pos : ∀ i, 0 < hertzLambda i + 2 * hertzMu i := fun i ↦ by
    linarith [hlam_pos i, hμ_pos i]
  have hC₁_pos : 0 < C₁ := sharpInverseConst_pos (hlam_pos 0) (hmod_pos 0)
  have hγ_pos : 0 < γ₀ := by linarith
  have hα_pos : 0 < α_coer := lt_min (hμ_pos 0) (hμ_pos 1)
  have hC₁_lt : C₁ < γ₀ := by linarith
  have ha₀_coer : ∀ v₀ : Lp ℝ 2 μContact, α_coer * ‖v₀‖ ^ 2 ≤ a₀ v₀ v₀ := fun v₀ ↦
    (scalarHybridBilin_self α_coer v₀).ge
  have ha₀_nn : ∀ v₀ : Lp ℝ 2 μContact, 0 ≤ a₀ v₀ v₀ := fun v₀ ↦
    le_trans (mul_nonneg hα_pos.le (sq_nonneg _)) (ha₀_coer v₀)
  have haBody_coer : ∀ i (w : ClampedBodySpace i), α_coer * ‖w‖ ^ 2 ≤ aBody i w w :=
    contactBodyBilin_coercive (fun i ↦ (hlam_pos i).le) hμ_pos
  have haBody_nn : ∀ i (w : ClampedBodySpace i), 0 ≤ aBody i w w := fun i w ↦
    le_trans (mul_nonneg hα_pos.le (sq_nonneg _)) (haBody_coer i w)
  have hinv2 : ∀ w ∈ Wh,
      stressSeminormSq contactMeasureFam σn γ₀ contactMeshSize w ≤
        C₁ * γ₀⁻¹ * activeEnergyNormSq .case2 a₀ aBody w := fun w _ ↦
    stressSeminormSq_le_sharpInverseConst .case2 a₀ hγ_pos (fun i ↦ (hμ_pos i).le) hmod_pos
      (fun _ ↦ ha₀_nn) w
  have hinv1 : ∀ w ∈ Wh,
      stressSeminormSq contactMeasureFam σn γ₀ contactMeshSize w ≤
        C₁ * γ₀⁻¹ * activeEnergyNormSq .case1 0 aBody w := fun w _ ↦
    stressSeminormSq_le_sharpInverseConst .case1 0 hγ_pos (fun i ↦ (hμ_pos i).le) hmod_pos
      (fun hc ↦ by cases hc) w
  refine ⟨hγ_pos, hα_pos, hC₁_lt, ?_, ?_, ?_⟩
  · exact (existsUnique_discrete_solution_case2 contactMeasureFam a₀ aBody l₀ lBody
      constContactSubmodule Vh σn scalarHybridJump contactBodyJump ρ hγ_pos hC₁_lt hα_pos
      contactMeshSize_pos mode2 ha₀_coer haBody_coer hinv2).1
  · intro u_h2 hsol2
    have hsol2' : ∀ v ∈ Wh,
        formA contactMeasureFam .case2 a₀ aBody σn scalarHybridJump contactBodyJump ρ γ₀
            contactMeshSize mode2 u_h2.1 v =
          formL l₀ lBody v := fun v hv ↦ hsol2 ⟨v, hv⟩
    refine ⟨(isMinOn_augmentedLagrangian_iff_forall_formA_eq contactMeasureFam .case2 a₀ aBody l₀
        lBody constContactSubmodule Vh σn scalarHybridJump contactBodyJump ρ hγ_pos
        contactMeshSize_pos mode2 (fun _ ↦ scalarHybridBilin_symm α_coer) (fun _ ↦ ha₀_nn)
        (contactBodyBilin_symm hertzLambda hertzMu) haBody_nn hC₁_lt.le hinv2 u_h2.2).mpr hsol2',
      fun u hu_sol v_h hv_h ↦
        best_approximation_estimate_uniform contactMeasureFam .case2 a₀ aBody l₀ lBody
          constContactSubmodule Vh σn scalarHybridJump contactBodyJump ρ hγ_pos hC₁_pos.le
          hγ_large contactMeshSize_pos mode2 (fun _ ↦ scalarHybridBilin_symm α_coer)
          (fun _ ↦ ha₀_nn) (contactBodyBilin_symm hertzLambda hertzMu) haBody_nn hinv2 u_h2.2
          hu_sol hsol2' hv_h⟩
  · exact (existsUnique_discrete_solution_case1 contactMeasureFam 0 aBody lBody
      constContactSubmodule Vh σn scalarHybridJump contactBodyJump ρ hγ_pos hC₁_lt hα_pos
      contactMeshSize_pos mode1 0 rfl scalarHybridJump_zero_injective haBody_coer hinv1).1

end Papers.arxiv_2501_16882
