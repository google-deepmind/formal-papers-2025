module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Bleiler, Shanyan Chen, Emma O'Neil,
   J. Eliot Reich, Julia Rezvani, Elijah Whitham-Powell, Ali Al-Bayaty, Jerzy Jegier, Sonia
   Yang, Marek Perkowski, "Visualizing the state space and transformations of higher order
   quantum logics via toric geometry", arXiv:2510.01455 (v3), https://arxiv.org/abs/2510.01455v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2510_01455.ToricStateSpace

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Coordinate Projections and Induced Fubini–Study Orbit Geometry

This module formalizes the geometric coordinate models and induced Fubini–Study torus-orbit
geometry of Section 1.2 of Bleiler, Chen, O'Neil, Reich, Rezvani, Whitham-Powell, Al-Bayaty,
Jegier, Yang, and Perkowski (`arXiv:2510.01455v3`), including:
* the coordinatewise Born square map `(x₀, …, xₙ) ↦ (x₀², …, xₙ²)` into the standard `n`-simplex
  and its failure to map great-circle geodesics in `nonnegUnitSphere 2` to straight line segments;
* gnomonic and stereographic coordinate projections onto simplices and intervals;
* the Mercator projection `(λ, φ) ↦ (R(λ - λ₀), R ln tan(π/4 + φ/2))` with extended-real polar
  values `±∞`, odd latitude symmetry, strict monotonicity on `(-π/2, π/2)`, and polar divergence;
* the induced Fubini–Study flat Riemannian metric `orbitGramMatrix` on torus orbits, fundamental
  parallelepiped side lengths and repaired angles, exact Gram determinant `∏ i, x i`, and the
  `n = 3` ququadit counterexamples to the sign-omitted angle formula.

## Main declarations

* `Papers.arxiv_2510_01455.nonnegUnitSphere`, `bornSquareMap`, `bornSquareMap_mem_stdSimplex`,
  `not_isLinearMap_bornSquareMap`, `bornSquareMap_midpoint_notMem_affineSpan`,
  `not_exists_affine_comb_bornSquareMap_midpoint`: the non-negative unit sphere, coordinatewise
  Born square map, nonlinearity, and explicit geodesic-midpoint counterexample in `ℝ³`.
* `Papers.arxiv_2510_01455.gnomonicProj`, `gnomonicHomeomorph`, `gnomonicProj_uniform`,
  `gnomonicProj_greatCircle`, `stereoNorthProj`, `stereoAxisProj`, `stereoAxisQuadrantEquiv`,
  `stereoWestProj`: gnomonic and stereographic projections onto simplices and intervals.
* `Papers.arxiv_2510_01455.mercatorX`, `mercatorYReal`, `mercatorY`, `mercatorYReal_neg`,
  `strictMonoOn_mercatorYReal`, `tendsto_mercatorYReal_pi_div_two`,
  `tendsto_mercatorYReal_neg_pi_div_two`: Mercator projection formulas, symmetry, monotonicity,
  and polar divergence limits.
* `Papers.arxiv_2510_01455.torusOrbitImmersion`, `innerNorm_sq_torusOrbitImmersion`,
  `orbitGramMatrix`, `tendsto_fubiniStudyDist_sq_div_sq_torusOrbitImmersion`,
  `orbitSideLength`, `orbitAngle`, `orbitSideLength_sq`, `cos_orbitAngle_mul_sideLengths`,
  `det_orbitGramMatrix`: induced Fubini–Study flat metric on torus orbits, repaired side lengths
  and angles, and exact Gram determinant `∏ i, x i`.
* `Papers.arxiv_2510_01455.unsignedOrbitGramMatrix`, `det_orbitGramMatrix_uniform_three`,
  `det_unsignedOrbitGramMatrix_uniform_three`, `not_exists_gl_congr_unsignedOrbitGramMatrix`:
  exact `n = 3` ququadit counterexamples for the omitted minus sign in `orbitAngle`.

## Source correspondence

* `manuscript.tex` Section 1.2 (`arXiv:2510.01455v3`, line 245): `bornSquareMap`,
  `bornSquareMap_mem_stdSimplex`, `not_isLinearMap_bornSquareMap`,
  `bornSquareMap_midpoint_notMem_affineSpan`.
* `manuscript.tex` Section 1.2 (`arXiv:2510.01455v3`, lines 247–267): `gnomonicProj`,
  `gnomonicHomeomorph`, `gnomonicProj_uniform`, `gnomonicProj_greatCircle`, `stereoNorthProj`,
  `stereoAxisProj`, `stereoAxisQuadrantEquiv`, `stereoWestProj`.
* `manuscript.tex` Section 1.2 (`arXiv:2510.01455v3`, lines 269–279): `mercatorX`,
  `mercatorYReal`, `mercatorY`, `mercatorYReal_neg`, `strictMonoOn_mercatorYReal`,
  `tendsto_mercatorYReal_pi_div_two`, `tendsto_mercatorYReal_neg_pi_div_two`.
* `manuscript.tex` Section 1.2 (`arXiv:2510.01455v3`, lines 313–335): `torusOrbitImmersion`,
  `orbitGramMatrix`, `tendsto_fubiniStudyDist_sq_div_sq_torusOrbitImmersion`, `orbitSideLength`,
  `orbitAngle`, `det_orbitGramMatrix`, `qutrit_barycenter_orbit_geometry`,
  `ququadit_barycenter_orbit_geometry`.

## Formalization Notes

* In Section 1.2 (`arXiv:2510.01455v3`, line 316), the displayed angle formula for the fundamental
  parallelepiped of a torus orbit above `(x₀, …, xₙ)` omits a minus sign inside `arccos`: the
  off-diagonal metric entries of `torusOrbitImmersion` are `G_{ab} = -x_a x_b` (`1 ≤ a ≠ b ≤ n`),
  giving `θ_{ab} = arccos(-√(x_a x_b) / (√(1 - x_a) √(1 - x_b)))`. For `n = 2` a sign reversal on
  one torus generator hides the discrepancy, whereas for `n = 3` at `x = (1/4, 1/4, 1/4, 1/4)` the
  true Gram determinant is `1 / 256` while the unsigned Gram determinant is `5 / 1024`, so no
  `GL(3, ℤ)` change of basis relates them (`not_exists_gl_congr_unsignedOrbitGramMatrix`).
-/

public section

noncomputable section

open Complex Convexity Filter Matrix Metric Set TauCeti TauCeti.ComplexProjectiveSpace Topology

namespace Papers.arxiv_2510_01455

/-! ### 1. Born Square Map, Gnomonic, Stereographic, and Mercator Projections -/

section Projections

/-- The non-negative unit sphere `{x ∈ ℝⁿ⁺¹ | x_i ≥ 0, ∑ x_i² = 1}`. -/
def nonnegUnitSphere (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ^ 2 = 1}

theorem nonnegUnitSphere_def (n : ℕ) :
    nonnegUnitSphere n = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ^ 2 = 1} := by rfl

@[simp, grind =]
theorem mem_nonnegUnitSphere_iff {n : ℕ} {x : Fin (n + 1) → ℝ} :
    x ∈ nonnegUnitSphere n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ^ 2 = 1 := by rfl

/-- Coordinatewise Born probability map `(x₀, …, xₙ) ↦ (x₀², …, xₙ²)`. -/
def bornSquareMap {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ := x i ^ 2

theorem bornSquareMap_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    bornSquareMap x = fun i ↦ x i ^ 2 := by rfl

@[simp, grind =]
theorem bornSquareMap_apply {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    bornSquareMap x i = x i ^ 2 := by rfl

/-- On `nonnegUnitSphere n`, the Born probability vector of `polarToricPoint x t` coincides with
`bornSquareMap x`. -/
theorem bornProb_polarToricPoint_eq_bornSquareMap {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ nonnegUnitSphere n) (t : Torus n) :
    bornProb (polarToricPoint x t) = bornSquareMap x :=
  funext fun k ↦ bornProb_polarToricPoint hx.2 t k

/-- Coordinatewise squaring sends `nonnegUnitSphere n` into the standard `n`-simplex weight
range. -/
theorem bornSquareMap_mem_stdSimplex {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ nonnegUnitSphere n) :
    bornSquareMap x ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑t.weights) :=
  (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).2 ⟨fun i ↦ sq_nonneg (x i), hx.2⟩

/-- The coordinatewise Born square map `bornSquareMap` is not `ℝ`-linear in any dimension. -/
theorem not_isLinearMap_bornSquareMap (n : ℕ) :
    ¬ IsLinearMap ℝ (bornSquareMap (n := n)) := by
  intro hlin
  have h := congrFun (hlin.map_smul (2 : ℝ) (fun _ : Fin (n + 1) ↦ (1 : ℝ))) 0
  simp [bornSquareMap] at h
  norm_num at h

/-- First endpoint `u = (3/5, 4/5, 0)` on `nonnegUnitSphere 2` for testing geodesic linearity. -/
def bornGeodesicLeft : Fin 3 → ℝ := ![3 / 5, 4 / 5, 0]

/-- Second endpoint `v = (0, 4/5, 3/5)` on `nonnegUnitSphere 2` for testing geodesic linearity. -/
def bornGeodesicRight : Fin 3 → ℝ := ![0, 4 / 5, 3 / 5]

/-- Normalized great-circle midpoint `(u + v) / √(82 / 25)` on `nonnegUnitSphere 2`. -/
def bornGeodesicMidpoint : Fin 3 → ℝ :=
  fun i ↦ (bornGeodesicLeft i + bornGeodesicRight i) / Real.sqrt (82 / 25)

/-- The endpoint `bornGeodesicLeft` lies in `nonnegUnitSphere 2`. -/
theorem bornGeodesicLeft_mem_nonnegUnitSphere : bornGeodesicLeft ∈ nonnegUnitSphere 2 := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [bornGeodesicLeft], ?_⟩
  simp [Fin.sum_univ_three, bornGeodesicLeft]; norm_num

/-- The endpoint `bornGeodesicRight` lies in `nonnegUnitSphere 2`. -/
theorem bornGeodesicRight_mem_nonnegUnitSphere : bornGeodesicRight ∈ nonnegUnitSphere 2 := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [bornGeodesicRight], ?_⟩
  simp [Fin.sum_univ_three, bornGeodesicRight]; norm_num

/-- The normalized midpoint `bornGeodesicMidpoint` lies on the great-circle arc in
`nonnegUnitSphere 2`. -/
theorem bornGeodesicMidpoint_mem_nonnegUnitSphere :
    bornGeodesicMidpoint ∈ nonnegUnitSphere 2 := by
  have hpos : (0 : ℝ) < 82 / 25 := by norm_num
  have hrt : 0 < Real.sqrt (82 / 25) := Real.sqrt_pos.2 hpos
  refine ⟨fun i ↦ div_nonneg (add_nonneg (bornGeodesicLeft_mem_nonnegUnitSphere.1 i)
    (bornGeodesicRight_mem_nonnegUnitSphere.1 i)) hrt.le, ?_⟩
  change ∑ i : Fin 3, ((bornGeodesicLeft i + bornGeodesicRight i) / Real.sqrt (82 / 25)) ^ 2 = 1
  simp only [div_pow, ← Finset.sum_div, Real.sq_sqrt hpos.le, Fin.sum_univ_three]
  norm_num [bornGeodesicLeft, bornGeodesicRight]

private lemma bornSquareMap_left_coord_one : bornSquareMap bornGeodesicLeft 1 = 16 / 25 := by
  norm_num [bornSquareMap, bornGeodesicLeft]

private lemma bornSquareMap_right_coord_one : bornSquareMap bornGeodesicRight 1 = 16 / 25 := by
  norm_num [bornSquareMap, bornGeodesicRight]

private lemma bornSquareMap_midpoint_coord_one :
    bornSquareMap bornGeodesicMidpoint 1 = 32 / 41 := by
  have hpos : (0 : ℝ) ≤ 82 / 25 := by norm_num
  simp only [bornSquareMap_apply, bornGeodesicMidpoint, div_pow, Real.sq_sqrt hpos]
  norm_num [bornGeodesicLeft, bornGeodesicRight]

/-- No affine combination of `bornSquareMap bornGeodesicLeft` and `bornSquareMap bornGeodesicRight`
equals `bornSquareMap bornGeodesicMidpoint`. -/
theorem not_exists_affine_comb_bornSquareMap_midpoint :
    ¬ ∃ α β : ℝ, α + β = 1 ∧
      bornSquareMap bornGeodesicMidpoint =
        α • bornSquareMap bornGeodesicLeft + β • bornSquareMap bornGeodesicRight := by
  rintro ⟨α, β, hab, hcomb⟩
  have h1 := congrFun hcomb 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bornSquareMap_midpoint_coord_one,
    bornSquareMap_left_coord_one, bornSquareMap_right_coord_one] at h1
  linarith

/-- Failure of `bornSquareMap` to carry great-circle geodesics in `nonnegUnitSphere 2` to straight
lines: `bornSquareMap bornGeodesicMidpoint` does not lie in the affine span of the images of its
endpoints. -/
theorem bornSquareMap_midpoint_notMem_affineSpan :
    bornSquareMap bornGeodesicMidpoint ∉
      affineSpan ℝ {bornSquareMap bornGeodesicLeft, bornSquareMap bornGeodesicRight} := by
  intro hmem
  let proj1 : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).toAffineMap
  have hmap : proj1 (bornSquareMap bornGeodesicMidpoint) ∈
      (affineSpan ℝ {bornSquareMap bornGeodesicLeft, bornSquareMap bornGeodesicRight}).map proj1 :=
    AffineSubspace.mem_map_of_mem proj1 hmem
  rw [AffineSubspace.map_span] at hmap
  have himg : proj1 '' {bornSquareMap bornGeodesicLeft, bornSquareMap bornGeodesicRight} =
      {(16 / 25 : ℝ)} := by
    ext y
    simp only [proj1, LinearMap.coe_toAffineMap, LinearMap.proj_apply, Set.mem_image,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, rfl | rfl, rfl⟩
      · exact bornSquareMap_left_coord_one
      · exact bornSquareMap_right_coord_one
    · rintro rfl
      exact ⟨bornSquareMap bornGeodesicLeft, Or.inl rfl, bornSquareMap_left_coord_one⟩
  rw [himg, AffineSubspace.mem_affineSpan_singleton] at hmap
  change bornSquareMap bornGeodesicMidpoint 1 = 16 / 25 at hmap
  rw [bornSquareMap_midpoint_coord_one] at hmap
  norm_num at hmap

/-- Gnomonic projection onto the unit-sum hyperplane: `gnomonicProj x i = x i / ∑ k, x k`. -/
def gnomonicProj {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ := x i / ∑ k, x k

theorem gnomonicProj_def {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    gnomonicProj x i = x i / ∑ k, x k := by rfl

/-- On `nonnegUnitSphere n`, the coordinate sum satisfies `1 ≤ ∑ k, x k`. -/
theorem one_le_sum_of_mem_nonnegUnitSphere {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ nonnegUnitSphere n) : 1 ≤ ∑ k, x k := by
  have hsum_nn : 0 ≤ ∑ k, x k := Finset.sum_nonneg fun k _ ↦ hx.1 k
  have hsq : (1 : ℝ) ≤ (∑ k, x k) ^ 2 := by
    calc (1 : ℝ) = ∑ k, x k ^ 2 := hx.2.symm
      _ = ∑ k, x k * x k := by simp [sq]
      _ ≤ ∑ k, x k * (∑ j, x j) := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ k))
          (hx.1 k)
      _ = (∑ k, x k) ^ 2 := by rw [← Finset.sum_mul, sq]
  nlinarith

/-- Gnomonic projection maps `nonnegUnitSphere n` into the standard `n`-simplex weight range. -/
theorem gnomonicProj_mem_stdSimplex {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ nonnegUnitSphere n) :
    gnomonicProj x ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑t.weights) := by
  have hS : 0 < ∑ k, x k := lt_of_lt_of_le zero_lt_one (one_le_sum_of_mem_nonnegUnitSphere hx)
  refine (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).2
    ⟨fun i ↦ div_nonneg (hx.1 i) hS.le, ?_⟩
  simp only [gnomonicProj, ← Finset.sum_div, div_self hS.ne']

/-- Gnomonic projection into `Convexity.StdSimplex ℝ (Fin (n + 1))`. -/
def gnomonicSimplex {n : ℕ} (x : nonnegUnitSphere n) : Convexity.StdSimplex ℝ (Fin (n + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (gnomonicProj x.1)
  nonneg i := by simpa using (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.1
    (gnomonicProj_mem_stdSimplex x.2)).1 i
  total := by simpa [Finsupp.sum_fintype] using
    (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.1 (gnomonicProj_mem_stdSimplex x.2)).2

@[simp, grind =]
theorem gnomonicSimplex_weights {n : ℕ} (x : nonnegUnitSphere n) (i : Fin (n + 1)) :
    (gnomonicSimplex x).weights i = gnomonicProj x.1 i := by rfl

private lemma sum_sq_pos_of_stdSimplex {n : ℕ} (w : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    0 < ∑ i : Fin (n + 1), w.weights i ^ 2 := by
  by_contra hle; push Not at hle
  have h0 : ∑ i : Fin (n + 1), w.weights i ^ 2 = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hw0 : ∀ i : Fin (n + 1), w.weights i = 0 := fun i ↦
    sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1 h0 i
      (Finset.mem_univ i))
  have htot := w.total_of_fintype
  simp [hw0] at htot

private def gnomonicInv {n : ℕ} (w : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    nonnegUnitSphere n :=
  let s2 := ∑ i : Fin (n + 1), w.weights i ^ 2
  have hs2 : 0 < s2 := sum_sq_pos_of_stdSimplex w
  have hr : 0 < Real.sqrt s2 := Real.sqrt_pos.2 hs2
  ⟨fun i ↦ w.weights i / Real.sqrt s2, fun i ↦ div_nonneg (w.weights_nonneg i) hr.le, by
    have hr2 : Real.sqrt s2 ^ 2 = s2 := Real.sq_sqrt hs2.le
    have hdiv : (∑ i : Fin (n + 1), w.weights i ^ 2) / s2 = 1 := div_self hs2.ne'
    simpa [div_pow, ← Finset.sum_div, hr2] using hdiv⟩

/-- Homeomorphism `nonnegUnitSphere n ≃ₜ Convexity.StdSimplex ℝ (Fin (n + 1))`. -/
def gnomonicHomeomorph (n : ℕ) :
    nonnegUnitSphere n ≃ₜ Convexity.StdSimplex ℝ (Fin (n + 1)) where
  toFun := gnomonicSimplex
  invFun := gnomonicInv
  left_inv x := by
    ext i
    have hS : 0 < ∑ k, x.1 k :=
      lt_of_lt_of_le zero_lt_one (one_le_sum_of_mem_nonnegUnitSphere x.2)
    have hsq : ∑ k, (x.1 k / ∑ j, x.1 j) ^ 2 = (∑ j, x.1 j)⁻¹ ^ 2 := by
      simp only [div_pow, ← Finset.sum_div, x.2.2, one_div, inv_pow]
    have hr : Real.sqrt (∑ k, (x.1 k / ∑ j, x.1 j) ^ 2) = (∑ j, x.1 j)⁻¹ := by
      rw [hsq, Real.sqrt_sq (inv_nonneg.2 hS.le)]
    change (x.1 i / ∑ k, x.1 k) / Real.sqrt (∑ k, (x.1 k / ∑ j, x.1 j) ^ 2) = x.1 i
    rw [hr, div_inv_eq_mul, div_mul_cancel₀ _ hS.ne']
  right_inv w := by
    ext i
    set s2 := ∑ k : Fin (n + 1), w.weights k ^ 2
    set r := Real.sqrt s2
    have hr : 0 < r := Real.sqrt_pos.2 (sum_sq_pos_of_stdSimplex w)
    have hsum : ∑ k : Fin (n + 1), w.weights k / r = r⁻¹ := by
      rw [← Finset.sum_div, w.total_of_fintype, one_div]
    change (w.weights i / r) / (∑ k : Fin (n + 1), w.weights k / r) = w.weights i
    rw [hsum, div_inv_eq_mul, div_mul_cancel₀ _ hr.ne']
  continuous_toFun := by
    refine (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff.2 ?_
    have hne : ∀ x : nonnegUnitSphere n, ∑ k, x.1 k ≠ 0 := fun x ↦
      (lt_of_lt_of_le zero_lt_one (one_le_sum_of_mem_nonnegUnitSphere x.2)).ne'
    have hcont : Continuous (fun x : nonnegUnitSphere n ↦ gnomonicProj x.1) :=
      continuous_pi fun i ↦ ((continuous_apply i).comp continuous_subtype_val).div
        (continuous_finsetSum _ fun k _ ↦ (continuous_apply k).comp continuous_subtype_val) hne
    exact hcont.congr fun x ↦ (Finsupp.coe_equivFunOnFinite_symm (gnomonicProj x.1)).symm
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    have hcont_w : ∀ k : Fin (n + 1),
        Continuous (fun w : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ w.weights k) :=
      fun k ↦ Convexity.StdSimplex.continuous_weights_apply (R := ℝ) k
    exact (hcont_w i).div
      (Real.continuous_sqrt.comp (continuous_finsetSum _ fun k _ ↦ (hcont_w k).pow 2))
      fun w ↦ (Real.sqrt_pos.2 (sum_sq_pos_of_stdSimplex w)).ne'

/-- The uniform point `(1/√(n+1), …, 1/√(n+1))` on `nonnegUnitSphere n`. -/
def uniformSpherePoint (n : ℕ) : Fin (n + 1) → ℝ := fun _ ↦ 1 / Real.sqrt ((n : ℝ) + 1)

/-- The uniform point `uniformSpherePoint n` belongs to `nonnegUnitSphere n`. -/
theorem uniformSpherePoint_mem_nonnegUnitSphere (n : ℕ) :
    uniformSpherePoint n ∈ nonnegUnitSphere n := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨fun _ ↦ div_nonneg zero_le_one (Real.sqrt_nonneg _), ?_⟩
  simp [uniformSpherePoint, Real.sq_sqrt hn.le, mul_inv_cancel₀ hn.ne']

/-- Gnomonic projection sends `uniformSpherePoint n` to the barycenter `1 / (n + 1)`. -/
@[simp]
theorem gnomonicProj_uniform (n : ℕ) (i : Fin (n + 1)) :
    gnomonicProj (uniformSpherePoint n) i = 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hrt : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  simp only [gnomonicProj, uniformSpherePoint, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hn.ne', hrt]

/-- Gnomonic projection maps positive linear combinations `a • u + b • v` (normalized onto
`nonnegUnitSphere n`) to convex combinations in the standard `n`-simplex. -/
theorem gnomonicProj_greatCircle {n : ℕ} {u v : Fin (n + 1) → ℝ}
    (hu : u ∈ nonnegUnitSphere n) (hv : v ∈ nonnegUnitSphere n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    let r := Real.sqrt (∑ k, (a * u k + b * v k) ^ 2)
    let w : Fin (n + 1) → ℝ := fun i ↦ (a * u i + b * v i) / r
    w ∈ nonnegUnitSphere n ∧
      ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧
        gnomonicProj w = α • gnomonicProj u + β • gnomonicProj v := by
  intro r w
  have hSu : 1 ≤ ∑ k, u k := one_le_sum_of_mem_nonnegUnitSphere hu
  have hSv : 1 ≤ ∑ k, v k := one_le_sum_of_mem_nonnegUnitSphere hv
  have hSw_unnorm : 0 < a * (∑ k, u k) + b * (∑ k, v k) := by nlinarith
  have hr2_pos : 0 < ∑ k, (a * u k + b * v k) ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : ∑ k, (a * u k + b * v k) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    have hterm : ∀ k, a * u k + b * v k = 0 := fun k ↦
      sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1 h0 k
        (Finset.mem_univ k))
    have hsum0 : a * (∑ k, u k) + b * (∑ k, v k) = 0 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, hterm, Finset.sum_const_zero]
    linarith
  have hr_pos : 0 < r := Real.sqrt_pos.2 hr2_pos
  have hr2 : r ^ 2 = ∑ k, (a * u k + b * v k) ^ 2 := Real.sq_sqrt hr2_pos.le
  have hw_mem : w ∈ nonnegUnitSphere n := by
    refine ⟨fun i ↦ div_nonneg (add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)))
      hr_pos.le, ?_⟩
    have hdiv : (∑ i, (a * u i + b * v i) ^ 2) / (∑ k, (a * u k + b * v k) ^ 2) = 1 :=
      div_self hr2_pos.ne'
    simpa [w, div_pow, ← Finset.sum_div, hr2] using hdiv
  refine ⟨hw_mem, (a * ∑ k, u k) / (a * ∑ k, u k + b * ∑ k, v k),
    (b * ∑ k, v k) / (a * ∑ k, u k + b * ∑ k, v k),
    div_nonneg (mul_nonneg ha (by linarith)) hSw_unnorm.le,
    div_nonneg (mul_nonneg hb (by linarith)) hSw_unnorm.le, ?_, funext fun i ↦ ?_⟩
  · rw [← add_div, div_self hSw_unnorm.ne']
  · have hsum_w : ∑ k, w k = (a * ∑ k, u k + b * ∑ k, v k) / r := by
      simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [gnomonicProj, w, hsum_w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hSu_ne : ∑ k, u k ≠ 0 := by linarith
    have hSv_ne : ∑ k, v k ≠ 0 := by linarith
    field_simp [hr_pos.ne', hSw_unnorm.ne', hSu_ne, hSv_ne]

/-- Stereographic projection from `(0, -1)` onto the North tangent line `x₁ = 1`. -/
def stereoNorthProj (x₀ x₁ : ℝ) : ℝ := 2 * x₀ / (1 + x₁)

/-- Stereographic projection from `(0, -1)` onto the `X₀`-axis `x₁ = 0`. -/
def stereoAxisProj (x₀ x₁ : ℝ) : ℝ := x₀ / (1 + x₁)

/-- Rational inverse of `stereoAxisProj`. -/
def stereoAxisInv (t : ℝ) : ℝ × ℝ := (2 * t / (1 + t ^ 2), (1 - t ^ 2) / (1 + t ^ 2))

/-- Rational inverse of `stereoNorthProj`. -/
def stereoNorthInv (u : ℝ) : ℝ × ℝ := stereoAxisInv (u / 2)

/-- Stereographic projection onto `x₁ = 1` equals twice stereographic projection onto `x₁ = 0`. -/
theorem stereoNorthProj_eq_two_mul_stereoAxisProj (x₀ x₁ : ℝ) :
    stereoNorthProj x₀ x₁ = 2 * stereoAxisProj x₀ x₁ := by
  simp [stereoNorthProj, stereoAxisProj, mul_div_assoc]

/-- Every point `stereoAxisInv t` lies on the unit circle `x₀² + x₁² = 1`. -/
theorem stereoAxisInv_mem_unitCircle (t : ℝ) :
    (stereoAxisInv t).1 ^ 2 + (stereoAxisInv t).2 ^ 2 = 1 := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  simp only [stereoAxisInv]; field_simp [hden]; ring

/-- No point in the image of `stereoAxisInv` equals the South pole `(0, -1)`. -/
theorem stereoAxisInv_ne_southPole (t : ℝ) : stereoAxisInv t ≠ (0, -1) := by
  intro h; have h2 := congrArg Prod.snd h; have hden : 1 + t ^ 2 ≠ 0 := by positivity
  simp only [stereoAxisInv] at h2; rw [div_eq_iff hden] at h2; linarith [sq_nonneg t]

private lemma one_add_ne_zero_of_unitCircle_ne {x₀ x₁ : ℝ}
    (hcirc : x₀ ^ 2 + x₁ ^ 2 = 1) (hne : (x₀, x₁) ≠ (0, -1)) : 1 + x₁ ≠ 0 := fun h0 ↦
  hne (Prod.ext (by nlinarith) (by linarith))

/-- Exact rational left inverse of `stereoAxisProj` on the unit circle away from `(0, -1)`. -/
theorem stereoAxisInv_stereoAxisProj {x₀ x₁ : ℝ}
    (hcirc : x₀ ^ 2 + x₁ ^ 2 = 1) (hne : (x₀, x₁) ≠ (0, -1)) :
    stereoAxisInv (stereoAxisProj x₀ x₁) = (x₀, x₁) := by
  have h1 : 1 + x₁ ≠ 0 := one_add_ne_zero_of_unitCircle_ne hcirc hne
  have hsum : (1 + x₁) ^ 2 + x₀ ^ 2 = 2 * (1 + x₁) := by linear_combination hcirc
  have hdiff : (1 + x₁) ^ 2 - x₀ ^ 2 = 2 * x₁ * (1 + x₁) := by linear_combination -hcirc
  ext
  · simp only [stereoAxisInv, stereoAxisProj]; field_simp [h1]; rw [hsum]; field_simp [h1]
  · simp only [stereoAxisInv, stereoAxisProj]; field_simp [h1]; rw [hdiff, hsum]; field_simp [h1]

@[simp]
theorem stereoAxisProj_stereoAxisInv (t : ℝ) :
    stereoAxisProj (stereoAxisInv t).1 (stereoAxisInv t).2 = t := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  simp only [stereoAxisProj, stereoAxisInv]; field_simp [hden]; ring

/-- Exact rational left inverse of `stereoNorthProj` on the unit circle away from `(0, -1)`. -/
theorem stereoNorthInv_stereoNorthProj {x₀ x₁ : ℝ}
    (hcirc : x₀ ^ 2 + x₁ ^ 2 = 1) (hne : (x₀, x₁) ≠ (0, -1)) :
    stereoNorthInv (stereoNorthProj x₀ x₁) = (x₀, x₁) := by
  simp only [stereoNorthInv, stereoNorthProj_eq_two_mul_stereoAxisProj]
  have hhalf : 2 * stereoAxisProj x₀ x₁ / 2 = stereoAxisProj x₀ x₁ := by ring
  rw [hhalf]
  exact stereoAxisInv_stereoAxisProj hcirc hne

@[simp]
theorem stereoNorthProj_stereoNorthInv (u : ℝ) :
    stereoNorthProj (stereoNorthInv u).1 (stereoNorthInv u).2 = u := by
  simp only [stereoNorthInv, stereoNorthProj_eq_two_mul_stereoAxisProj,
    stereoAxisProj_stereoAxisInv]
  ring

/-- Bijection of the non-negative unit circle quadrant onto `[0, 1]` via `stereoAxisProj`. -/
def stereoAxisQuadrantEquiv :
    {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 1} ≃ Set.Icc (0 : ℝ) 1 where
  toFun p := ⟨stereoAxisProj p.1.1 p.1.2,
    div_nonneg p.2.1 (by linarith [p.2.2.1]),
    (div_le_one (by linarith [p.2.2.1])).2 (by nlinarith [p.2.1, p.2.2.1, p.2.2.2])⟩
  invFun t := ⟨stereoAxisInv t.1,
    div_nonneg (by linarith [t.2.1]) (by positivity),
    div_nonneg (by nlinarith [t.2.1, t.2.2]) (by positivity),
    stereoAxisInv_mem_unitCircle t.1⟩
  left_inv p := Subtype.ext <| stereoAxisInv_stereoAxisProj p.2.2.2 fun h ↦ by
    have h2 := congrArg Prod.snd h; linarith [p.2.2.1]
  right_inv t := Subtype.ext <| stereoAxisProj_stereoAxisInv t.1

/-- Swapped-coordinate stereographic projection `(x, y) ↦ y / (1 + x)` away from `(-1, 0)`. -/
def stereoWestProj (x y : ℝ) : ℝ := y / (1 + x)

/-- Rational reconstruction of `(x, y)` on the unit circle away from `(-1, 0)` via
`stereoWestProj`. -/
theorem stereoWestInv_stereoWestProj {x y : ℝ}
    (hcirc : x ^ 2 + y ^ 2 = 1) (hne : (x, y) ≠ (-1, 0)) :
    let t := stereoWestProj x y
    ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)) = (x, y) := by
  have h := stereoAxisInv_stereoAxisProj (x₀ := y) (x₁ := x) (by linear_combination hcirc)
    fun hxy ↦ hne (Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy))
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- Horizontal Mercator coordinate `x = R * (lam - lam0)` for sphere radius `R` and reference
meridian `lam0`. -/
def mercatorX (R lam0 lam : ℝ) : ℝ := R * (lam - lam0)

theorem mercatorX_def (R lam0 lam : ℝ) : mercatorX R lam0 lam = R * (lam - lam0) := by rfl

@[simp]
theorem mercatorX_self (R lam0 : ℝ) : mercatorX R lam0 lam0 = 0 := by simp [mercatorX]

/-- Real-valued vertical Mercator coordinate `R * ln(tan(π / 4 + φ / 2))` on `(-π / 2, π / 2)`. -/
def mercatorYReal (R phi : ℝ) : ℝ := R * Real.log (Real.tan (Real.pi / 4 + phi / 2))

theorem mercatorYReal_def (R phi : ℝ) :
    mercatorYReal R phi = R * Real.log (Real.tan (Real.pi / 4 + phi / 2)) := by rfl

/-- Extended-real vertical Mercator coordinate sending `φ = ±π / 2` to `±∞` and interior latitudes
to `(mercatorYReal R φ : EReal)`. -/
def mercatorY (R phi : ℝ) : EReal :=
  if phi = Real.pi / 2 then ⊤
  else if phi = -(Real.pi / 2) then ⊥
  else (mercatorYReal R phi : EReal)

theorem mercatorY_def (R phi : ℝ) :
    mercatorY R phi =
      if phi = Real.pi / 2 then ⊤
      else if phi = -(Real.pi / 2) then ⊥
      else (mercatorYReal R phi : EReal) := by rfl

@[simp]
theorem mercatorY_pi_div_two (R : ℝ) : mercatorY R (Real.pi / 2) = ⊤ := by simp [mercatorY]

@[simp]
theorem mercatorY_neg_pi_div_two (R : ℝ) : mercatorY R (-(Real.pi / 2)) = ⊥ := by
  have hne : -(Real.pi / 2) ≠ Real.pi / 2 := by linarith [Real.pi_pos]
  simp [mercatorY, hne]

/-- On `(-π / 2, π / 2)`, the extended-real Mercator coordinate coincides with
`mercatorYReal R phi`. -/
theorem mercatorY_of_mem_Ioo (R : ℝ) {phi : ℝ}
    (hphi : phi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    mercatorY R phi = (mercatorYReal R phi : EReal) := by
  have hne1 : phi ≠ Real.pi / 2 := hphi.2.ne
  have hne2 : phi ≠ -(Real.pi / 2) := hphi.1.ne'
  simp [mercatorY, hne1, hne2]

@[simp]
theorem mercatorYReal_zero (R : ℝ) : mercatorYReal R 0 = 0 := by
  simp [mercatorYReal, Real.tan_pi_div_four]

@[simp]
theorem mercatorY_zero (R : ℝ) : mercatorY R 0 = 0 := by
  rw [mercatorY_of_mem_Ioo R ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    mercatorYReal_zero, EReal.coe_zero]

private lemma tan_mercator_arg_pos {phi : ℝ}
    (hphi : phi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < Real.tan (Real.pi / 4 + phi / 2) := by
  have hlo : 0 < Real.pi / 4 + phi / 2 := by linarith [hphi.1]
  have hhi : Real.pi / 4 + phi / 2 < Real.pi / 2 := by linarith [hphi.2]
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hlo (by linarith [Real.pi_pos]))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhi⟩)

/-- Odd latitude symmetry of the Mercator ordinate:
`mercatorYReal R (-phi) = -mercatorYReal R phi`. -/
@[simp]
theorem mercatorYReal_neg (R phi : ℝ) :
    mercatorYReal R (-phi) = -mercatorYReal R phi := by
  have harg : Real.pi / 4 + (-phi) / 2 = Real.pi / 2 - (Real.pi / 4 + phi / 2) := by ring
  have htan : Real.tan (Real.pi / 2 - (Real.pi / 4 + phi / 2)) =
      (Real.tan (Real.pi / 4 + phi / 2))⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      Real.tan_eq_sin_div_cos, inv_div]
  simp only [mercatorYReal, harg, htan, Real.log_inv, mul_neg]

/-- Odd latitude symmetry of the extended-real Mercator ordinate:
`mercatorY R (-phi) = -mercatorY R phi`. -/
theorem mercatorY_neg (R phi : ℝ) : mercatorY R (-phi) = -mercatorY R phi := by
  by_cases h1 : phi = Real.pi / 2
  · subst h1; simp
  · by_cases h2 : phi = -(Real.pi / 2)
    · subst h2; simp
    · have hn1 : -phi ≠ Real.pi / 2 := fun h ↦ h2 (by linarith)
      have hn2 : -phi ≠ -(Real.pi / 2) := fun h ↦ h1 (by linarith)
      simp [mercatorY, h1, h2, hn1, hn2, EReal.coe_neg]

/-- For `0 < R`, `mercatorYReal R` is strictly increasing on `(-π / 2, π / 2)`. -/
theorem strictMonoOn_mercatorYReal {R : ℝ} (hR : 0 < R) :
    StrictMonoOn (mercatorYReal R) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro a ha b hb hab
  have ha_arg : Real.pi / 4 + a / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2]⟩
  have hb_arg : Real.pi / 4 + b / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2]⟩
  have hlt_tan : Real.tan (Real.pi / 4 + a / 2) < Real.tan (Real.pi / 4 + b / 2) :=
    Real.strictMonoOn_tan ha_arg hb_arg (by linarith)
  have hlt_log : Real.log (Real.tan (Real.pi / 4 + a / 2)) <
      Real.log (Real.tan (Real.pi / 4 + b / 2)) :=
    Real.log_lt_log (tan_mercator_arg_pos ha) hlt_tan
  exact mul_lt_mul_of_pos_left hlt_log hR

/-- North polar divergence of the Mercator projection: for `0 < R`, `mercatorYReal R phi → +∞` as
`phi → (π / 2)⁻`. -/
theorem tendsto_mercatorYReal_pi_div_two {R : ℝ} (hR : 0 < R) :
    Tendsto (mercatorYReal R) (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) atTop := by
  have harg : Tendsto (fun phi : ℝ ↦ Real.pi / 4 + phi / 2)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun phi : ℝ ↦ Real.pi / 4 + phi / 2) := by fun_prop
      have hcw : ContinuousWithinAt (fun phi : ℝ ↦ Real.pi / 4 + phi / 2)
          (Set.Iio (Real.pi / 2)) (Real.pi / 2) :=
        hcont.continuousAt.continuousWithinAt
      have heval : Real.pi / 4 + (Real.pi / 2) / 2 = Real.pi / 2 := by ring
      rwa [ContinuousWithinAt, heval] at hcw
    · filter_upwards [self_mem_nhdsWithin] with phi hphi
      change Real.pi / 4 + phi / 2 < Real.pi / 2
      have hlt : phi < Real.pi / 2 := hphi
      linarith
  have hlog : Tendsto (fun phi : ℝ ↦ Real.log (Real.tan (Real.pi / 4 + phi / 2)))
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_tan_pi_div_two.comp harg)
  exact Tendsto.const_mul_atTop hR hlog

/-- South polar divergence of the Mercator projection: for `0 < R`, `mercatorYReal R phi → -∞` as
`phi → (-π / 2)⁺`. -/
theorem tendsto_mercatorYReal_neg_pi_div_two {R : ℝ} (hR : 0 < R) :
    Tendsto (mercatorYReal R) (nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2)))) atBot := by
  have hneg : Tendsto (fun phi : ℝ ↦ -phi)
      (nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2))))
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcw : ContinuousWithinAt (fun phi : ℝ ↦ -phi)
          (Set.Ioi (-(Real.pi / 2))) (-(Real.pi / 2)) :=
        continuous_neg.continuousAt.continuousWithinAt
      rwa [ContinuousWithinAt, neg_neg] at hcw
    · filter_upwards [self_mem_nhdsWithin] with phi hphi
      change -phi < Real.pi / 2
      have hgt : -(Real.pi / 2) < phi := hphi
      linarith
  have hbot : Tendsto (fun phi : ℝ ↦ -mercatorYReal R (-phi))
      (nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2)))) atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_mercatorYReal_pi_div_two hR).comp hneg)
  exact hbot.congr fun phi ↦ by rw [mercatorYReal_neg, neg_neg]

end Projections

/-! ### 2. Induced Fubini–Study Orbit Metric and the `n = 3` Erratum Counterexample -/

section OrbitMetricAndErratum

/-- Angular torus immersion `Φ : ℝⁿ → ℂPⁿ` above probability vector `x = (x₀, …, xₙ)`. -/
def torusOrbitImmersion {n : ℕ} (x : Fin (n + 1) → ℝ) (θ : Fin n → ℝ) :
    ComplexProjectiveSpace n :=
  polarToricPoint (fun i ↦ Real.sqrt (x i)) (torusExp θ)

theorem torusOrbitImmersion_def {n : ℕ} (x : Fin (n + 1) → ℝ) (θ : Fin n → ℝ) :
    torusOrbitImmersion x θ = polarToricPoint (fun i ↦ Real.sqrt (x i)) (torusExp θ) := by rfl

private lemma sum_sqrt_sq_eq_one {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i : Fin (n + 1), x i = 1) : ∑ i : Fin (n + 1), Real.sqrt (x i) ^ 2 = 1 := by
  simp_rw [Real.sq_sqrt (hx _)]; exact hsum

/-- Exact closed-form Hermitian overlap modulus squared along `torusOrbitImmersion`. -/
theorem innerNorm_sq_torusOrbitImmersion {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i : Fin (n + 1), x i = 1) (θ : Fin n → ℝ) :
    innerNorm (torusOrbitImmersion x 0) (torusOrbitImmersion x θ) ^ 2 =
      (x 0 + ∑ a : Fin n, x a.succ * Real.cos (θ a)) ^ 2 +
        (∑ a : Fin n, x a.succ * Real.sin (θ a)) ^ 2 := by
  have hsq := sum_sqrt_sq_eq_one hx hsum
  simp only [torusOrbitImmersion]
  rw [polarToricPoint_eq_mk hsq (torusExp 0), polarToricPoint_eq_mk hsq (torusExp θ), innerNorm_mk]
  let v0 : EuclideanSpace ℂ (Fin (n + 1)) := polarToricVec (fun i ↦ Real.sqrt (x i)) (torusExp 0)
  let vθ : EuclideanSpace ℂ (Fin (n + 1)) := polarToricVec (fun i ↦ Real.sqrt (x i)) (torusExp θ)
  have hinner : inner ℂ v0 vθ =
      ((x 0 + ∑ a : Fin n, x a.succ * Real.cos (θ a) : ℝ) : ℂ) +
        ((∑ a : Fin n, x a.succ * Real.sin (θ a) : ℝ) : ℂ) * Complex.I := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
    change vθ 0 * star (v0 0) + ∑ a : Fin n, vθ a.succ * star (v0 a.succ) = _
    have h0 : vθ 0 * star (v0 0) = (x 0 : ℂ) := by
      simp only [v0, vθ, polarToricVec_zero, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (hx 0)]
    have hsucc : ∀ a : Fin n, vθ a.succ * star (v0 a.succ) =
        (x a.succ : ℂ) * (Real.cos (θ a) : ℂ) +
          ((x a.succ : ℂ) * (Real.sin (θ a) : ℂ)) * Complex.I := by
      intro a
      dsimp only [v0, vθ]
      rw [polarToricVec_succ, polarToricVec_succ]
      simp only [torusExp_apply, Pi.zero_apply, Circle.exp_zero, Circle.coe_one, one_mul,
        Complex.star_def, Complex.conj_ofReal, Circle.coe_exp, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hrt : (Real.sqrt (x a.succ) : ℂ) * (Real.sqrt (x a.succ) : ℂ) = (x a.succ : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hx a.succ)
      linear_combination ((Real.cos (θ a) : ℂ) + (Real.sin (θ a) : ℂ) * Complex.I) * hrt
    rw [h0, Finset.sum_congr rfl fun a _ ↦ hsucc a, Finset.sum_add_distrib, ← Finset.sum_mul]
    push_cast
    ring
  change ‖inner ℂ v0 vθ‖ ^ 2 = _
  rw [hinner, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]

/-- Induced Fubini–Study Riemannian metric Gram matrix `G(x)` on the torus orbit above `x`. -/
def orbitGramMatrix {n : ℕ} (x : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b ↦ if a = b then x a.succ * (1 - x a.succ) else -(x a.succ * x b.succ)

@[simp, grind =]
theorem orbitGramMatrix_apply {n : ℕ} (x : Fin (n + 1) → ℝ) (a b : Fin n) :
    orbitGramMatrix x a b =
      if a = b then x a.succ * (1 - x a.succ) else -(x a.succ * x b.succ) := by rfl

private def realSinc (y : ℝ) : ℝ := if y = 0 then 1 else Real.sin y / y

private lemma mul_realSinc (y : ℝ) : y * realSinc y = Real.sin y := by
  by_cases hy : y = 0 <;> simp [hy, realSinc, mul_div_cancel₀]

private lemma continuous_realSinc : Continuous realSinc := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    rw [ContinuousAt, realSinc, ite_eq_left rfl]
    have hlim : Tendsto (fun z : ℝ ↦ Real.sin z / z) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      simpa [div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hlim ε hε
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · simpa [realSinc, hz0] using hε
    · simpa [realSinc, hz0] using hball hz0 hz
  · have hev : realSinc =ᶠ[nhds y] fun z ↦ Real.sin z / z := by
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz; simp [realSinc, hz]
    exact (Real.continuous_sin.continuousAt.div continuousAt_id hy).congr hev.symm

private lemma one_sub_innerNorm_sq_torusOrbitImmersion {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i : Fin (n + 1), x i = 1) (θ : Fin n → ℝ) :
    1 - innerNorm (torusOrbitImmersion x 0) (torusOrbitImmersion x θ) ^ 2 =
      2 * x 0 * ∑ a : Fin n, x a.succ * (1 - Real.cos (θ a)) +
        ∑ a : Fin n, ∑ b : Fin n, x a.succ * x b.succ * (1 - Real.cos (θ a - θ b)) := by
  rw [innerNorm_sq_torusOrbitImmersion x hx hsum θ]
  have h1 : (1 : ℝ) = (x 0 + ∑ a : Fin n, x a.succ) ^ 2 := by
    have hs := hsum; rw [Fin.sum_univ_succ] at hs; rw [hs, one_pow]
  have hcos_sq : (∑ a : Fin n, x a.succ * Real.cos (θ a)) ^ 2 =
      ∑ a : Fin n, ∑ b : Fin n, (x a.succ * Real.cos (θ a)) * (x b.succ * Real.cos (θ b)) := by
    rw [sq, Finset.sum_mul_sum]
  have hsin_sq : (∑ a : Fin n, x a.succ * Real.sin (θ a)) ^ 2 =
      ∑ a : Fin n, ∑ b : Fin n, (x a.succ * Real.sin (θ a)) * (x b.succ * Real.sin (θ b)) := by
    rw [sq, Finset.sum_mul_sum]
  have hS_sq : (∑ a : Fin n, x a.succ) ^ 2 =
      ∑ a : Fin n, ∑ b : Fin n, x a.succ * x b.succ := by
    rw [sq, Finset.sum_mul_sum]
  conv_lhs => rw [h1]
  rw [add_sq, add_sq, hcos_sq, hsin_sq, hS_sq]
  have hA : 2 * x 0 * (∑ a : Fin n, x a.succ) -
      2 * x 0 * (∑ a : Fin n, x a.succ * Real.cos (θ a)) =
      2 * x 0 * ∑ a : Fin n, x a.succ * (1 - Real.cos (θ a)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (2 * x 0 * ·) (Finset.sum_congr rfl fun a _ ↦ by ring)
  have hB : (∑ a : Fin n, ∑ b : Fin n, x a.succ * x b.succ) -
      ((∑ a : Fin n, ∑ b : Fin n, (x a.succ * Real.cos (θ a)) * (x b.succ * Real.cos (θ b))) +
        ∑ a : Fin n, ∑ b : Fin n, (x a.succ * Real.sin (θ a)) * (x b.succ * Real.sin (θ b))) =
      ∑ a : Fin n, ∑ b : Fin n, x a.succ * x b.succ * (1 - Real.cos (θ a - θ b)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Real.cos_sub]; ring
  linarith [hA, hB]

private lemma one_sub_cos_mul_eq (c t : ℝ) :
    1 - Real.cos (t * c) = t ^ 2 * (c ^ 2 / 2 * realSinc (t * c / 2) ^ 2) := by
  have h2 : t * c = 2 * (t * c / 2) := by ring
  have hcs := Real.cos_sq_add_sin_sq (t * c / 2)
  have h1 : 1 - Real.cos (t * c) = 2 * Real.sin (t * c / 2) ^ 2 := by
    conv_lhs => rw [h2, Real.cos_two_mul]
    linarith
  rw [h1, ← mul_realSinc (t * c / 2)]
  ring

private lemma quadForm_orbitGramMatrix_eq {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hsum : ∑ i : Fin (n + 1), x i = 1) (u : Fin n → ℝ) :
    ∑ a : Fin n, ∑ b : Fin n, orbitGramMatrix x a b * u a * u b =
      x 0 * ∑ a : Fin n, x a.succ * u a ^ 2 +
        (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, x a.succ * x b.succ * (u a - u b) ^ 2 := by
  have hx0 : x 0 = 1 - ∑ b : Fin n, x b.succ := by
    have hs := hsum; rw [Fin.sum_univ_succ] at hs; linarith
  have hdiag : ∀ a : Fin n,
      (∑ b : Fin n, orbitGramMatrix x a b * u a * u b) =
        x a.succ * u a ^ 2 - x a.succ * u a * ∑ b : Fin n, x b.succ * u b := by
    intro a
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have herase : (∑ b ∈ Finset.univ.erase a, orbitGramMatrix x a b * u a * u b) =
        - (x a.succ * u a * ∑ b ∈ Finset.univ.erase a, x b.succ * u b) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hne : a ≠ b := (Finset.mem_erase.1 hb).1.symm
      simp [orbitGramMatrix_apply, hne]; ring
    rw [herase, ← Finset.add_sum_erase Finset.univ (fun b ↦ x b.succ * u b) (Finset.mem_univ a)]
    simp only [orbitGramMatrix_apply, ↓reduceIte]; ring
  have hcross : (∑ a : Fin n, ∑ b : Fin n, x a.succ * x b.succ * (u a - u b) ^ 2) =
      2 * (∑ b : Fin n, x b.succ) * (∑ a : Fin n, x a.succ * u a ^ 2) -
        2 * (∑ a : Fin n, x a.succ * u a) ^ 2 := by
    have hterm : ∀ a b : Fin n, x a.succ * x b.succ * (u a - u b) ^ 2 =
        x b.succ * (x a.succ * u a ^ 2) + x a.succ * (x b.succ * u b ^ 2) -
          2 * (x a.succ * u a) * (x b.succ * u b) := fun a b ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sq (∑ a : Fin n, x a.succ * u a)]
    ring
  simp_rw [hdiag, Finset.sum_sub_distrib, ← Finset.sum_mul, hcross, hx0]
  ring

/-- Infinitesimal Fubini–Study metric on torus orbits: along `t ↦ Φ (t • u)`,
`fubiniStudyDist (Φ 0) (Φ (t • u)) ^ 2 / t ^ 2` converges as `t → 0` (`t ≠ 0`) to
`∑ a, ∑ b, orbitGramMatrix x a b * u a * u b`. -/
theorem tendsto_fubiniStudyDist_sq_div_sq_torusOrbitImmersion {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i : Fin (n + 1), x i = 1) (u : Fin n → ℝ) :
    Tendsto
      (fun t : ℝ ↦
        fubiniStudyDist (torusOrbitImmersion x 0)
          (torusOrbitImmersion x (t • u)) ^ 2 / t ^ 2)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (∑ a : Fin n, ∑ b : Fin n, orbitGramMatrix x a b * u a * u b)) := by
  let Φ := torusOrbitImmersion x
  let G : ℝ → ℝ := fun t ↦
    2 * x 0 * ∑ a : Fin n, x a.succ * (u a ^ 2 / 2 * realSinc (t * u a / 2) ^ 2) +
      ∑ a : Fin n, ∑ b : Fin n,
        x a.succ * x b.succ * ((u a - u b) ^ 2 / 2 * realSinc (t * (u a - u b) / 2) ^ 2)
  have hG_cont : Continuous G := Continuous.add
    (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (continuous_const.mul
        ((continuous_realSinc.comp ((continuous_id.mul continuous_const).div_const 2)).pow 2))))
    (continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
      continuous_const.mul (continuous_const.mul
        ((continuous_realSinc.comp ((continuous_id.mul continuous_const).div_const 2)).pow 2)))
  have hG0 : G 0 = ∑ a : Fin n, ∑ b : Fin n, orbitGramMatrix x a b * u a * u b := by
    rw [quadForm_orbitGramMatrix_eq x hsum u]
    simp only [G, zero_mul, zero_div, realSinc, ↓reduceIte, one_pow, mul_one]
    have h1 : ∀ a : Fin n, x a.succ * (u a ^ 2 / 2) = (1 / 2 : ℝ) * (x a.succ * u a ^ 2) :=
      fun a ↦ by ring
    have h2 : ∀ a b : Fin n, x a.succ * x b.succ * ((u a - u b) ^ 2 / 2) =
        (1 / 2 : ℝ) * (x a.succ * x b.succ * (u a - u b) ^ 2) := fun a b ↦ by ring
    simp_rw [h1, h2, ← Finset.mul_sum]; ring
  have hΦ_cont : Continuous Φ := by
    have hsq := sum_sqrt_sq_eq_one hx hsum
    have heq : Φ = fun θ ↦ ComplexProjectiveSpace.mk n
        ⟨polarToricVec (fun i ↦ Real.sqrt (x i)) (torusExp θ),
          mem_sphere_zero_iff_norm.2 (norm_polarToricVec_eq_one hsq _)⟩ :=
      funext fun θ ↦ polarToricPoint_eq_mk hsq _
    rw [heq]
    exact (continuous_mk n).comp (Continuous.subtype_mk
      ((continuous_polarToricVec (fun i ↦ Real.sqrt (x i))).comp (continuous_torusExp n)) _)
  have hd_cont : Continuous (fun t : ℝ ↦ fubiniStudyDist (Φ 0) (Φ (t • u))) :=
    continuous_fubiniStudyDist.comp (continuous_const.prodMk
      (hΦ_cont.comp (continuous_id.smul continuous_const)))
  have hsinc_0 : realSinc (fubiniStudyDist (Φ 0) (Φ ((0 : ℝ) • u))) = 1 := by
    rw [zero_smul ℝ u, fubiniStudyDist_self]; simp [realSinc]
  have hratio_tend : Tendsto
      (fun t : ℝ ↦ G t / realSinc (fubiniStudyDist (Φ 0) (Φ (t • u))) ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (G 0)) := by
    have hcw : Tendsto
        (fun t : ℝ ↦ G t / realSinc (fubiniStudyDist (Φ 0) (Φ (t • u))) ^ 2)
        (nhdsWithin 0 {0}ᶜ)
        (nhds (G 0 / realSinc (fubiniStudyDist (Φ 0) (Φ ((0 : ℝ) • u))) ^ 2)) :=
      (hG_cont.continuousAt.div ((continuous_realSinc.comp hd_cont).continuousAt.pow 2)
        (pow_ne_zero 2 (by simp only [Function.comp_apply]; rw [hsinc_0]; exact one_ne_zero))
      ).continuousWithinAt
    rwa [hsinc_0, one_pow, div_one] at hcw
  rw [← hG0]
  refine hratio_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have hsin_sq : fubiniStudyDist (Φ 0) (Φ (t • u)) ^ 2 *
      realSinc (fubiniStudyDist (Φ 0) (Φ (t • u))) ^ 2 =
      1 - innerNorm (Φ 0) (Φ (t • u)) ^ 2 := by
    rw [← mul_pow, mul_realSinc, sin_fubiniStudyDist, chordalDist_sq]
  have h1sub : 1 - innerNorm (Φ 0) (Φ (t • u)) ^ 2 = t ^ 2 * G t := by
    rw [one_sub_innerNorm_sq_torusOrbitImmersion x hx hsum (t • u)]
    have hterm1 : ∀ a : Fin n, x a.succ * (1 - Real.cos ((t • u) a)) =
        t ^ 2 * (x a.succ * (u a ^ 2 / 2 * realSinc (t * u a / 2) ^ 2)) := fun a ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, one_sub_cos_mul_eq]; ring
    have hterm2 : ∀ a b : Fin n, x a.succ * x b.succ * (1 - Real.cos ((t • u) a - (t • u) b)) =
        t ^ 2 * (x a.succ * x b.succ *
          ((u a - u b) ^ 2 / 2 * realSinc (t * (u a - u b) / 2) ^ 2)) := fun a b ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub t (u a) (u b), one_sub_cos_mul_eq]; ring
    simp_rw [hterm1, hterm2, ← Finset.mul_sum]; simp only [G]; ring
  have hsinc_ne : realSinc (fubiniStudyDist (Φ 0) (Φ (t • u))) ≠ 0 := by
    by_cases hd0 : fubiniStudyDist (Φ 0) (Φ (t • u)) = 0
    · simp [realSinc, hd0]
    · simp only [realSinc, hd0, ↓reduceIte]
      have hd_pos : 0 < fubiniStudyDist (Φ 0) (Φ (t • u)) :=
        lt_of_le_of_ne (fubiniStudyDist_nonneg _ _) (Ne.symm hd0)
      have hd_le : fubiniStudyDist (Φ 0) (Φ (t • u)) ≤ Real.pi / 2 :=
        fubiniStudyDist_le_pi_div_two _ _
      exact div_ne_zero (Real.sin_pos_of_pos_of_lt_pi hd_pos (by linarith [Real.pi_pos])).ne' hd0
  field_simp [ht0, hsinc_ne]
  calc G t * t ^ 2 = t ^ 2 * G t := mul_comm _ _
    _ = 1 - innerNorm (Φ 0) (Φ (t • u)) ^ 2 := h1sub.symm
    _ = fubiniStudyDist (Φ 0) (Φ (t • u)) ^ 2 *
          realSinc (fubiniStudyDist (Φ 0) (Φ (t • u))) ^ 2 := hsin_sq.symm
    _ = realSinc (fubiniStudyDist (Φ 0) (Φ (t • u))) ^ 2 *
          fubiniStudyDist (Φ 0) (Φ (t • u)) ^ 2 := mul_comm _ _

/-- Fundamental parallelepiped side length `L_a = 2π √(x_{a+1}) √(1 - x_{a+1})`. -/
def orbitSideLength {n : ℕ} (x : Fin (n + 1) → ℝ) (a : Fin n) : ℝ :=
  2 * Real.pi * Real.sqrt (x a.succ) * Real.sqrt (1 - x a.succ)

/-- Repaired angle `θ_{ab} = arccos(-√(x_{a+1} x_{b+1}) / (√(1 - x_{a+1}) √(1 - x_{b+1})))`. -/
def orbitAngle {n : ℕ} (x : Fin (n + 1) → ℝ) (a b : Fin n) : ℝ :=
  Real.arccos
    (-(Real.sqrt (x a.succ * x b.succ) /
      (Real.sqrt (1 - x a.succ) * Real.sqrt (1 - x b.succ))))

/-- Squared side length `orbitSideLength x a ^ 2` equals `(2π)²` times the diagonal Gram entry
`orbitGramMatrix x a a`. -/
theorem orbitSideLength_sq {n : ℕ} {x : Fin (n + 1) → ℝ} {a : Fin n}
    (ha0 : 0 ≤ x a.succ) (ha1 : x a.succ ≤ 1) :
    orbitSideLength x a ^ 2 = (2 * Real.pi) ^ 2 * orbitGramMatrix x a a := by
  simp only [orbitSideLength, orbitGramMatrix_apply, ↓reduceIte]
  rw [mul_pow, mul_pow, Real.sq_sqrt ha0, Real.sq_sqrt (sub_nonneg.2 ha1)]; ring

/-- For interior probability vectors (`∀ i, 0 < x i`, `∑ i, x i = 1`) and `a ≠ b`, the Euclidean
dot product `L_a L_b cos(θ_{ab})` equals `(2π)² * orbitGramMatrix x a b`. -/
theorem cos_orbitAngle_mul_sideLengths {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∀ i, 0 < x i) (hsum : ∑ i : Fin (n + 1), x i = 1) {a b : Fin n} (hab : a ≠ b) :
    orbitSideLength x a * orbitSideLength x b * Real.cos (orbitAngle x a b) =
      (2 * Real.pi) ^ 2 * orbitGramMatrix x a b := by
  have hle : x a.succ + x b.succ ≤ 1 := by
    rw [← hsum]
    have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({a.succ, b.succ} : Finset (Fin (n + 1)))) fun i _ _ ↦ (hx i).le
    rwa [Finset.sum_pair (Fin.succ_injective n |>.ne hab)] at hsum_pair
  have ha1 : 0 < 1 - x a.succ := by linarith [hx b.succ]
  have hb1 : 0 < 1 - x b.succ := by linarith [hx a.succ]
  have hden_pos : 0 < Real.sqrt (1 - x a.succ) * Real.sqrt (1 - x b.succ) :=
    mul_pos (Real.sqrt_pos.2 ha1) (Real.sqrt_pos.2 hb1)
  have hnum_le : Real.sqrt (x a.succ * x b.succ) ≤
      Real.sqrt (1 - x a.succ) * Real.sqrt (1 - x b.succ) := by
    rw [← Real.sqrt_mul ha1.le]; exact Real.sqrt_le_sqrt (by nlinarith [hx a.succ, hx b.succ])
  have hcos : Real.cos (orbitAngle x a b) =
      -(Real.sqrt (x a.succ * x b.succ) /
        (Real.sqrt (1 - x a.succ) * Real.sqrt (1 - x b.succ))) := by
    apply Real.cos_arccos
    · linarith [(div_le_one hden_pos).2 hnum_le]
    · linarith [div_nonneg (Real.sqrt_nonneg (x a.succ * x b.succ)) hden_pos.le]
  rw [hcos, Real.sqrt_mul (hx a.succ).le (x b.succ)]
  simp only [orbitSideLength, orbitGramMatrix_apply, hab, ↓reduceIte]
  field_simp [hden_pos.ne']
  rw [Real.sq_sqrt (hx a.succ).le, Real.sq_sqrt (hx b.succ).le]

private def borderedGram {n : ℕ} (x : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun b ↦ x b.succ) j)
      (fun a ↦ Fin.cases (x a.succ) (fun b ↦ if a = b then x a.succ else 0) j) i

private def borderedGramRowElim {n : ℕ} (x : Fin (n + 1) → ℝ) (s : Finset (Fin n)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 - ∑ a ∈ s, x a.succ) (fun b ↦ if b ∈ s then 0 else x b.succ) j)
      (fun a ↦ Fin.cases (x a.succ) (fun b ↦ if a = b then x a.succ else 0) j) i

private lemma det_borderedGramRowElim {n : ℕ} (x : Fin (n + 1) → ℝ) (s : Finset (Fin n)) :
    (borderedGramRowElim x s).det = (borderedGram x).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    congr 1; ext i j
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j <;>
      simp [borderedGramRowElim, borderedGram]
  | insert c s hcs ih =>
    rw [← ih]
    have hrow : borderedGramRowElim x (insert c s) =
        (borderedGramRowElim x s).updateRow 0
          (borderedGramRowElim x s 0 + (-1 : ℝ) • borderedGramRowElim x s c.succ) := by
      ext i j
      refine Fin.cases ?_ (fun a ↦ ?_) i
      · simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine Fin.cases ?_ (fun b ↦ ?_) j
        · simp [borderedGramRowElim, Finset.sum_insert hcs]; ring
        · by_cases hbc : b = c
          · subst hbc; simp [borderedGramRowElim, hcs]
          · simp [borderedGramRowElim, hbc, Ne.symm hbc]
      · simp [borderedGramRowElim]
    rw [hrow, Matrix.det_updateRow_add_smul_self _ (Fin.succ_ne_zero c).symm]

private def borderedGramColElim {n : ℕ} (x : Fin (n + 1) → ℝ) (s : Finset (Fin n)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun b ↦ if b ∈ s then 0 else x b.succ) j)
      (fun a ↦ Fin.cases (x a.succ)
        (fun b ↦ (if a = b then x a.succ else 0) - if b ∈ s then x a.succ * x b.succ else 0) j)
      i

private lemma det_borderedGramColElim {n : ℕ} (x : Fin (n + 1) → ℝ) (s : Finset (Fin n)) :
    (borderedGramColElim x s).det = (borderedGram x).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    congr 1; ext i j
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j <;>
      simp [borderedGramColElim, borderedGram]
  | insert c s hcs ih =>
    rw [← ih]
    have hcol : borderedGramColElim x (insert c s) =
        (borderedGramColElim x s).updateCol c.succ
          (fun i ↦ borderedGramColElim x s i c.succ +
            (-x c.succ) • borderedGramColElim x s i 0) := by
      ext i j
      by_cases hj : j = c.succ
      · subst hj
        simp only [Matrix.updateCol_self, smul_eq_mul, borderedGramColElim, Matrix.of_apply]
        refine Fin.cases ?_ (fun a ↦ ?_) i
        · simp [hcs]
        · simp [hcs]; ring
      · rw [Matrix.updateCol_ne hj]
        cases j using Fin.cases with
        | zero => simp [borderedGramColElim]
        | succ b =>
          have hbc : b ≠ c := fun h ↦ hj (congrArg Fin.succ h)
          cases i using Fin.cases <;> simp [borderedGramColElim, hbc]
    rw [hcol, Matrix.det_updateCol_add_smul_self _ (Fin.succ_ne_zero c)]

/-- Exact determinant of the induced Fubini–Study orbit Gram matrix:
`(orbitGramMatrix x).det = ∏ i : Fin (n + 1), x i`. -/
theorem det_orbitGramMatrix {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hsum : ∑ i : Fin (n + 1), x i = 1) :
    (orbitGramMatrix x).det = ∏ i : Fin (n + 1), x i := by
  have h1 : (borderedGram x).det = ∏ i : Fin (n + 1), x i := by
    rw [← det_borderedGramRowElim x Finset.univ, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hx0 : 1 - ∑ a : Fin n, x a.succ = x 0 := by rw [Fin.sum_univ_succ] at hsum; linarith
    have htop0 : borderedGramRowElim x Finset.univ 0 0 = x 0 := by
      simpa [borderedGramRowElim] using hx0
    have htop_succ : ∀ j : Fin n, borderedGramRowElim x Finset.univ 0 j.succ = 0 := fun j ↦ by
      simp [borderedGramRowElim]
    have hsub : (borderedGramRowElim x Finset.univ).submatrix Fin.succ Fin.succ =
        Matrix.diagonal (fun a : Fin n ↦ x a.succ) := by
      ext a b; simp [borderedGramRowElim, Matrix.diagonal_apply]
    simp [htop0, htop_succ, hsub, Fin.prod_univ_succ]
  have h2 : (borderedGram x).det = (orbitGramMatrix x).det := by
    rw [← det_borderedGramColElim x Finset.univ, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have htop0 : borderedGramColElim x Finset.univ 0 0 = 1 := by simp [borderedGramColElim]
    have htop_succ : ∀ j : Fin n, borderedGramColElim x Finset.univ 0 j.succ = 0 := fun j ↦ by
      simp [borderedGramColElim]
    have hsub : (borderedGramColElim x Finset.univ).submatrix Fin.succ Fin.succ =
        orbitGramMatrix x := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [borderedGramColElim, orbitGramMatrix_apply]; ring
      · simp [borderedGramColElim, orbitGramMatrix_apply, hab]
    simp [htop0, htop_succ, hsub]
  exact h2.symm.trans h1

/-- Unsigned Gram matrix corresponding to the sign-omitted angle formula in the source paper. -/
def unsignedOrbitGramMatrix {n : ℕ} (x : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b ↦ if a = b then x a.succ * (1 - x a.succ) else x a.succ * x b.succ

/-- Uniform Born probability distribution `(1/4, 1/4, 1/4, 1/4)` at the ququadit barycenter. -/
def uniformQuquaditProb : Fin 4 → ℝ := fun _ ↦ (1 / 4 : ℝ)

/-- Uniform Born probability distribution `(1/3, 1/3, 1/3)` at the qutrit barycenter. -/
def uniformQutritProb : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)

/-- Boundary Born probability distribution `(0, 1/3, 1/3, 1/3)` on a face of the 3-simplex. -/
def boundaryQuquaditProb : Fin 4 → ℝ := ![0, 1 / 3, 1 / 3, 1 / 3]

/-- At the ququadit barycenter `uniformQuquaditProb`, `(orbitGramMatrix x).det = 1 / 256`. -/
theorem det_orbitGramMatrix_uniform_three :
    (orbitGramMatrix uniformQuquaditProb).det = 1 / 256 := by
  rw [det_orbitGramMatrix uniformQuquaditProb (by norm_num [uniformQuquaditProb])]
  norm_num [uniformQuquaditProb]

/-- At the ququadit barycenter `uniformQuquaditProb`,
`(unsignedOrbitGramMatrix x).det = 5 / 1024`. -/
theorem det_unsignedOrbitGramMatrix_uniform_three :
    (unsignedOrbitGramMatrix uniformQuquaditProb).det = 5 / 1024 := by
  rw [Matrix.det_fin_three]; norm_num [unsignedOrbitGramMatrix, uniformQuquaditProb]

private lemma not_exists_gl_congr_of_det_ne {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hne : M₁.det ≠ M₂.det) :
    ¬ ∃ A : GL (Fin 3) ℤ,
      let Aℝ : Matrix (Fin 3) (Fin 3) ℝ := (A : Matrix (Fin 3) (Fin 3) ℤ).map Int.cast
      Aℝᵀ * M₁ * Aℝ = M₂ := by
  rintro ⟨A, hA⟩
  set AZ : Matrix (Fin 3) (Fin 3) ℤ := (A : Matrix (Fin 3) (Fin 3) ℤ)
  set Aℝ : Matrix (Fin 3) (Fin 3) ℝ := AZ.map Int.cast
  change Aℝᵀ * M₁ * Aℝ = M₂ at hA
  have hdet : Aℝ.det * M₁.det * Aℝ.det = M₂.det := by
    have h := congrArg Matrix.det hA
    simpa [Matrix.det_mul, Matrix.det_transpose] using h
  have hmul_inv : AZ * (↑A⁻¹ : Matrix (Fin 3) (Fin 3) ℤ) = 1 := by
    exact_mod_cast Units.mul_inv A
  have hdet_mul_inv : AZ.det * (↑A⁻¹ : Matrix (Fin 3) (Fin 3) ℤ).det = 1 := by
    rw [← Matrix.det_mul, hmul_inv, Matrix.det_one]
  have hsqZ : AZ.det ^ 2 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hdet_mul_inv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  have hdet_map : Aℝ.det = (AZ.det : ℝ) := ((Int.castRingHom ℝ).map_det AZ).symm
  have hsqR : Aℝ.det ^ 2 = 1 := by rw [hdet_map]; exact_mod_cast hsqZ
  have hmul_eq : Aℝ.det * M₁.det * Aℝ.det = Aℝ.det ^ 2 * M₁.det := by ring
  rw [hmul_eq, hsqR, one_mul] at hdet
  exact hne hdet

/-- Ququadit barycenter counterexample: no `A : GL (Fin 3) ℤ` satisfies
`Aᵀ * unsignedOrbitGramMatrix x * A = orbitGramMatrix x` at `x = (1/4, 1/4, 1/4, 1/4)`. -/
theorem not_exists_gl_congr_unsignedOrbitGramMatrix :
    ¬ ∃ A : GL (Fin 3) ℤ,
      let Aℝ : Matrix (Fin 3) (Fin 3) ℝ := (A : Matrix (Fin 3) (Fin 3) ℤ).map Int.cast
      Aℝᵀ * unsignedOrbitGramMatrix uniformQuquaditProb * Aℝ =
        orbitGramMatrix uniformQuquaditProb :=
  not_exists_gl_congr_of_det_ne <| by
    rw [det_unsignedOrbitGramMatrix_uniform_three, det_orbitGramMatrix_uniform_three]; norm_num

/-- On the boundary face `boundaryQuquaditProb = (0, 1/3, 1/3, 1/3)`, the true 3-torus Gram
determinant vanishes as the orbit collapses to a 2-torus. -/
theorem det_orbitGramMatrix_boundary_three :
    (orbitGramMatrix boundaryQuquaditProb).det = 0 := by
  rw [det_orbitGramMatrix boundaryQuquaditProb (by
    simp [boundaryQuquaditProb, Fin.sum_univ_four]; norm_num)]
  simp [boundaryQuquaditProb, Fin.prod_univ_four]

/-- On `boundaryQuquaditProb = (0, 1/3, 1/3, 1/3)`, the unsigned Gram determinant equals
`4 / 729 ≠ 0`, failing to degenerate on the boundary face. -/
theorem det_unsignedOrbitGramMatrix_boundary_three :
    (unsignedOrbitGramMatrix boundaryQuquaditProb).det = 4 / 729 := by
  rw [Matrix.det_fin_three]; norm_num [unsignedOrbitGramMatrix, boundaryQuquaditProb]

/-- Boundary counterexample: no `A : GL (Fin 3) ℤ` relates `unsignedOrbitGramMatrix` and
`orbitGramMatrix` at `boundaryQuquaditProb = (0, 1/3, 1/3, 1/3)`. -/
theorem not_exists_gl_congr_unsignedOrbitGramMatrix_boundary :
    ¬ ∃ A : GL (Fin 3) ℤ,
      let Aℝ : Matrix (Fin 3) (Fin 3) ℝ := (A : Matrix (Fin 3) (Fin 3) ℤ).map Int.cast
      Aℝᵀ * unsignedOrbitGramMatrix boundaryQuquaditProb * Aℝ =
        orbitGramMatrix boundaryQuquaditProb :=
  not_exists_gl_congr_of_det_ne <| by
    rw [det_unsignedOrbitGramMatrix_boundary_three, det_orbitGramMatrix_boundary_three]; norm_num

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

/-- Exact side length, angle `2π / 3`, and Gram determinant `1 / 27` for the 2-torus orbit above
the qutrit barycenter `(1/3, 1/3, 1/3)`. -/
theorem qutrit_barycenter_orbit_geometry :
    orbitSideLength uniformQutritProb 0 = 2 * Real.pi * Real.sqrt 2 / 3 ∧
      orbitAngle uniformQutritProb 0 1 = 2 * Real.pi / 3 ∧
      (orbitGramMatrix uniformQutritProb).det = 1 / 27 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [orbitSideLength, uniformQutritProb]
    have h1 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    rw [h1, mul_assoc, ← Real.sqrt_mul (by norm_num)]
    have h2 : (1 / 3 : ℝ) * (2 / 3) = 2 * (1 / 3) ^ 2 := by norm_num
    rw [h2, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  · simp only [orbitAngle, uniformQutritProb]
    have h1 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    have hnum : (1 / 3 : ℝ) * (1 / 3) = (1 / 3) ^ 2 := by ring
    have hden : (2 / 3 : ℝ) * (2 / 3) = (2 / 3) ^ 2 := by ring
    rw [h1, hnum, Real.sqrt_sq (by norm_num), ← Real.sqrt_mul (by norm_num), hden,
      Real.sqrt_sq (by norm_num)]
    have hneg : -((1 / 3 : ℝ) / (2 / 3)) = -(1 / 2 : ℝ) := by norm_num
    rw [hneg, Real.arccos_neg, ← Real.cos_pi_div_three,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]; ring
  · rw [det_orbitGramMatrix uniformQutritProb (by norm_num [uniformQutritProb])]
    norm_num [uniformQutritProb]

/-- Exact side length, angle `arccos(-1 / 3)`, and Gram determinant `1 / 256` for the 3-torus orbit
above the ququadit barycenter `(1/4, 1/4, 1/4, 1/4)`. -/
theorem ququadit_barycenter_orbit_geometry :
    orbitSideLength uniformQuquaditProb 0 = Real.pi * Real.sqrt 3 / 2 ∧
      orbitAngle uniformQuquaditProb 0 1 = Real.arccos (-1 / 3) ∧
      (orbitGramMatrix uniformQuquaditProb).det = 1 / 256 := by
  refine ⟨?_, ?_, det_orbitGramMatrix_uniform_three⟩
  · simp only [orbitSideLength, uniformQuquaditProb]
    have h1 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [h1, mul_assoc, ← Real.sqrt_mul (by norm_num)]
    have h2 : (1 / 4 : ℝ) * (3 / 4) = 3 * (1 / 4) ^ 2 := by norm_num
    rw [h2, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  · simp only [orbitAngle, uniformQuquaditProb]
    have h1 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    have hnum : (1 / 4 : ℝ) * (1 / 4) = (1 / 4) ^ 2 := by ring
    have hden : (3 / 4 : ℝ) * (3 / 4) = (3 / 4) ^ 2 := by ring
    rw [h1, hnum, Real.sqrt_sq (by norm_num), ← Real.sqrt_mul (by norm_num), hden,
      Real.sqrt_sq (by norm_num)]; norm_num

end OrbitMetricAndErratum

end Papers.arxiv_2510_01455
