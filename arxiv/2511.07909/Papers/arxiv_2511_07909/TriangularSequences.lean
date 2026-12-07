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
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Geometry.Euclidean.EquilateralTriangle

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Triangular Kronecker Lattices for `arXiv:2511.07909v2`

This module formalizes Section 3.2.2 of Hengjun Xu and Takashi Goda,
*"Constructive quasi-uniform sequences over triangles"* (`arXiv:2511.07909v2`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Integer lattice covering in rotated right triangles (Lemma 3.12, `lem:T_contains_integer`)**:
  `scaledRightTriangle`, `exists_int_mem_isoscelesRightTriangle_sqrtTwoAddOne`, and
  `dist_nearest_int_mem_isoscelesRightTriangle_le`.
* **Triangular Kronecker lattices (Algorithm 4, `alg:Kronecker`; Remark 3.11)**:
  `refRightTriangle`, `kroneckerGridBound`, `kroneckerLinearMatrix`, `kroneckerAffineMap`,
  `kroneckerRotMatrix`, `kroneckerRefSet`, `kroneckerPointSet`, and
  `kroneckerPointSet_subset_closedInterior`.
* **Quasi-uniformity of Kronecker lattices (Theorem 3.13, `thm:Kronecker`, and Remark 3.14)**:
  `kronecker_meshRatio_le` and `kronecker_isQuasiUniformSetSeq`.
-/

public section

open EuclideanGeometry Metric Set Topology
open scoped EuclideanGeometry InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2511_07909

private lemma triangle_closedInterior_isBounded
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Bornology.IsBounded t.closedInterior := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  exact (Set.finite_range t.points).isCompact_convexHull ℝ |>.isBounded

/-! ### Triangular Kronecker lattices (§3.2.2, Rem. 3.11, Lem. 3.12, Alg. 4, Thm. 3.13) -/

section Kronecker

/-- Right isosceles triangle `{x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ L}` with leg length `L`. -/
def scaledRightTriangle (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ L}

/-- Definitional unfolding of `scaledRightTriangle`. -/
theorem scaledRightTriangle_def (L : ℝ) :
    scaledRightTriangle L =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ L} := by rfl

/-- Membership characterization for `scaledRightTriangle`. -/
@[simp] theorem mem_scaledRightTriangle_iff {L : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ scaledRightTriangle L ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ L := Iff.rfl

private lemma dist_sq_finTwo (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq]

private lemma norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

private lemma closedBall_incenter_subset_scaledRightTriangle :
    Metric.closedBall (!₂[1 / Real.sqrt 2, 1 / Real.sqrt 2] : EuclideanSpace ℝ (Fin 2))
        (1 / Real.sqrt 2) ⊆ scaledRightTriangle (Real.sqrt 2 + 1) := by
  intro p hp; rw [Metric.mem_closedBall] at hp
  set r : ℝ := 1 / Real.sqrt 2; have hr_pos : 0 < r := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2 : r ^ 2 = 1 / 2 := by dsimp [r]; rw [div_pow, one_pow, hsq2]
  have hp_sq : (p 0 - r) ^ 2 + (p 1 - r) ^ 2 ≤ 1 / 2 := by
    have h := (sq_le_sq₀ dist_nonneg hr_pos.le).mpr hp
    rw [dist_sq_finTwo, hr2] at h; simpa [r] using h
  have hp0 : 0 ≤ p 0 := by
    nlinarith [abs_le_of_sq_le_sq' (show (p 0 - r) ^ 2 ≤ r ^ 2 by linarith [sq_nonneg (p 1 - r)])
      hr_pos.le]
  have hp1 : 0 ≤ p 1 := by
    nlinarith [abs_le_of_sq_le_sq' (show (p 1 - r) ^ 2 ≤ r ^ 2 by linarith [sq_nonneg (p 0 - r)])
      hr_pos.le]
  have hsum_sq : (p 0 + p 1 - 2 * r) ^ 2 ≤ 1 := by
    have h : (p 0 + p 1 - 2 * r) ^ 2 = ((p 0 - r) + (p 1 - r)) ^ 2 := by ring
    nlinarith [sq_nonneg ((p 0 - r) - (p 1 - r))]
  have h2r : 2 * r = Real.sqrt 2 := by
    dsimp [r]; rw [← mul_div_assoc, mul_one, div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))]
    linarith [hsq2]
  have hsum : p 0 + p 1 - 2 * r ≤ 1 :=
    (abs_le_of_sq_le_sq' (by simpa using hsum_sq) zero_le_one).2
  exact ⟨hp0, hp1, by linarith⟩

private lemma dist_incenter_le_of_mem_scaledRightTriangle {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ scaledRightTriangle (Real.sqrt 2 + 1)) :
    dist p (!₂[1 / Real.sqrt 2, 1 / Real.sqrt 2] : EuclideanSpace ℝ (Fin 2)) ≤
      Real.sqrt (2 + Real.sqrt 2) := by
  rcases hp with ⟨hp0, hp1, hsum⟩
  set r : ℝ := 1 / Real.sqrt 2; have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2r : 2 * r = Real.sqrt 2 := by
    dsimp [r]; rw [← mul_div_assoc, mul_one, div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))]
    linarith [hsq2]
  have hr2 : 2 * r ^ 2 = 1 := by dsimp [r]; rw [div_pow, one_pow, hsq2]; ring
  have hid : (p 0 - r) ^ 2 + (p 1 - r) ^ 2 =
      (p 0 + p 1 - (Real.sqrt 2 + 1)) * (p 0 + p 1 + 1) + (2 + Real.sqrt 2) - 2 * p 0 * p 1 := by
    linear_combination (-(p 0 + p 1)) * h2r + hr2
  have hle : (p 0 - r) ^ 2 + (p 1 - r) ^ 2 ≤ 2 + Real.sqrt 2 := by
    rw [hid]
    have h1 := mul_nonpos_of_nonpos_of_nonneg (show p 0 + p 1 - (Real.sqrt 2 + 1) ≤ 0 by linarith)
      (show 0 ≤ p 0 + p 1 + 1 by linarith)
    nlinarith [mul_nonneg hp0 hp1]
  rw [← Real.sqrt_sq dist_nonneg]; refine Real.sqrt_le_sqrt ?_
  rw [dist_sq_finTwo]; simpa [r] using hle

/-- **Lemma 3.12 (`lem:T_contains_integer`, nearest-lattice bound)**: for any congruent image
`g '' scaledRightTriangle (√2 + 1)` of a right isosceles triangle with legs `√2 + 1` and any
point `x` in it, there exists `z ∈ ℤ²` in that triangle at distance `≤ √(2 + √2) + 1 / √2`. -/
theorem dist_nearest_int_mem_isoscelesRightTriangle_le
    (g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ g '' scaledRightTriangle (Real.sqrt 2 + 1)) :
    ∃ z : ℤ × ℤ, !₂[(z.1 : ℝ), (z.2 : ℝ)] ∈ g '' scaledRightTriangle (Real.sqrt 2 + 1) ∧
      dist x !₂[(z.1 : ℝ), (z.2 : ℝ)] ≤ Real.sqrt (2 + Real.sqrt 2) + 1 / Real.sqrt 2 := by
  obtain ⟨p, hp, rfl⟩ := hx
  let I₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2]
  let c₀ : EuclideanSpace ℝ (Fin 2) := g I₀
  let z : ℤ × ℤ := (round (c₀ 0), round (c₀ 1))
  let q : EuclideanSpace ℝ (Fin 2) := !₂[(z.1 : ℝ), (z.2 : ℝ)]
  have hcq : dist c₀ q ≤ 1 / Real.sqrt 2 := by
    have h0 : |c₀ 0 - z.1| ≤ 1 / 2 := abs_sub_round (c₀ 0)
    have h1 : |c₀ 1 - z.2| ≤ 1 / 2 := abs_sub_round (c₀ 1)
    have hq0 : q 0 = (z.1 : ℝ) := rfl
    have hq1 : q 1 = (z.2 : ℝ) := rfl
    refine (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_sq_finTwo, hq0, hq1, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [abs_nonneg (c₀ 0 - z.1), sq_abs (c₀ 0 - z.1),
      abs_nonneg (c₀ 1 - z.2), sq_abs (c₀ 1 - z.2)]
  have hq_ball : g.symm q ∈ Metric.closedBall I₀ (1 / Real.sqrt 2) := by
    rw [Metric.mem_closedBall, show dist (g.symm q) I₀ = dist q c₀ from by
      simpa [c₀] using g.symm.dist_eq q c₀, dist_comm]; exact hcq
  refine ⟨z, ⟨g.symm q, closedBall_incenter_subset_scaledRightTriangle hq_ball, by simp [q]⟩, ?_⟩
  exact (dist_triangle (g p) c₀ q).trans (add_le_add
    (by simpa [c₀] using (g.dist_eq p I₀).le.trans (dist_incenter_le_of_mem_scaledRightTriangle hp))
    hcq)

/-- **Lemma 3.12 (`lem:T_contains_integer`)**: any congruent image of the right isosceles triangle
with legs `√2 + 1` contains at least one integer lattice point `z ∈ ℤ²`. -/
theorem exists_int_mem_isoscelesRightTriangle_sqrtTwoAddOne
    (g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) :
    ∃ z : ℤ × ℤ, !₂[(z.1 : ℝ), (z.2 : ℝ)] ∈ g '' scaledRightTriangle (Real.sqrt 2 + 1) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ scaledRightTriangle (Real.sqrt 2 + 1) := by
    rw [mem_scaledRightTriangle_iff]; refine ⟨le_rfl, le_rfl, ?_⟩
    simp only [PiLp.zero_apply, add_zero]; positivity
  exact let ⟨z, hz, _⟩ := dist_nearest_int_mem_isoscelesRightTriangle_le g ⟨0, h0, rfl⟩; ⟨z, hz⟩

/-- The reference right isosceles triangle `R = Δ((0,0), (1,0), (0,1))` of Algorithm 4. -/
noncomputable def refRightTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanGeometry.rightIsoscelesTriangle.closedInterior

/-- Definitional unfolding of `refRightTriangle`. -/
theorem refRightTriangle_def :
    refRightTriangle = EuclideanGeometry.rightIsoscelesTriangle.closedInterior := by rfl

/-- `refRightTriangle` coincides with `scaledRightTriangle 1`. -/
theorem refRightTriangle_eq_scaledRightTriangle : refRightTriangle = scaledRightTriangle 1 := by
  ext x; rw [refRightTriangle_def, Affine.Simplex.closedInterior, Affine.Simplex.setInterior,
    Set.mem_ofPred_eq, mem_scaledRightTriangle_iff]; constructor
  · rintro ⟨w, hw_sum, hw_mem, rfl⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ w hw_sum, Fin.sum_univ_three]
    rw [Fin.sum_univ_three] at hw_sum
    have hw0 := Set.mem_Icc.mp (hw_mem 0); have hw1 := Set.mem_Icc.mp (hw_mem 1)
    have hw2 := Set.mem_Icc.mp (hw_mem 2)
    simp only [EuclideanGeometry.rightIsoscelesTriangle_points,
      EuclideanGeometry.rightIsoscelesVertices_zero, EuclideanGeometry.rightIsoscelesVertices_one,
      EuclideanGeometry.rightIsoscelesVertices_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx0, hx1, hsum⟩
    let w : Fin 3 → ℝ := ![1 - x 0 - x 1, x 0, x 1]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
    refine ⟨w, hw_sum, fun i ↦ by fin_cases i <;> simp [w] <;> constructor <;> linarith, ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ w hw_sum, Fin.sum_univ_three]
    ext c; fin_cases c <;> simp [w]

/-- Grid bound `n = ⌈√(2N)⌉ + 1` in Algorithm 4 (`alg:Kronecker`). -/
noncomputable def kroneckerGridBound (N : ℕ) : ℕ :=
  Nat.ceil (Real.sqrt (2 * (N : ℝ))) + 1

/-- Definitional unfolding of `kroneckerGridBound`. -/
theorem kroneckerGridBound_def (N : ℕ) :
    kroneckerGridBound N = Nat.ceil (Real.sqrt (2 * (N : ℝ))) + 1 := by rfl

/-- Linear part `M` (columns `C - A` and `B - A`) of the affine map `F : R → T` in Algorithm 4. -/
noncomputable def kroneckerLinearMatrix
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(t.points 2 - t.points 0) 0, (t.points 1 - t.points 0) 0],
    ![(t.points 2 - t.points 0) 1, (t.points 1 - t.points 0) 1]]

/-- Definitional unfolding of `kroneckerLinearMatrix`. -/
theorem kroneckerLinearMatrix_def (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    kroneckerLinearMatrix t =
      Matrix.of ![![(t.points 2 - t.points 0) 0, (t.points 1 - t.points 0) 0],
        ![(t.points 2 - t.points 0) 1, (t.points 1 - t.points 0) 1]] := by rfl

/-- For any nondegenerate planar triangle `t`, `kroneckerLinearMatrix t` is invertible. -/
theorem kroneckerLinearMatrix_isUnit (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsUnit (kroneckerLinearMatrix t) := by
  have hpts_eq : ![t.points 0, t.points 1, t.points 2] = t.points := by
    ext i; fin_cases i <;> rfl
  have harea : stdPlaneOrientation.areaForm (t.points 1 -ᵥ t.points 0)
      (t.points 2 -ᵥ t.points 0) ≠ 0 :=
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent
      (t.points 0) (t.points 1) (t.points 2)).mpr (hpts_eq ▸ t.independent)
  have hdet : (kroneckerLinearMatrix t).det =
      -stdPlaneOrientation.areaForm (t.points 1 -ᵥ t.points 0) (t.points 2 -ᵥ t.points 0) := by
    rw [kroneckerLinearMatrix_def, Matrix.det_fin_two]
    simp [vsub_eq_sub, stdPlaneOrientation_areaForm_apply]; ring
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (Ne.isUnit (by rw [hdet]; exact neg_ne_zero.mpr harea))

/-- Affine map `F(x) = A + M x` from `refRightTriangle` onto `t.closedInterior` in Algorithm 4. -/
noncomputable def kroneckerAffineMap (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  t.points 0 + Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (kroneckerLinearMatrix t) x

/-- Definitional unfolding of `kroneckerAffineMap`. -/
theorem kroneckerAffineMap_def (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    kroneckerAffineMap t = fun x ↦
      t.points 0 + Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (kroneckerLinearMatrix t) x := by
  rfl

/-- Pointwise evaluation of `kroneckerAffineMap`. -/
@[simp] theorem kroneckerAffineMap_apply (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    kroneckerAffineMap t x =
      t.points 0 + Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (kroneckerLinearMatrix t) x := by
  rfl

/-- The affine map `kroneckerAffineMap t` is injective for any nondegenerate triangle `t`. -/
theorem kroneckerAffineMap_injective (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Function.Injective (kroneckerAffineMap t) := by
  intro x y hxy
  have hlin : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (kroneckerLinearMatrix t) (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]; exact add_left_cancel hxy
  have h0 : (kroneckerLinearMatrix t) *ᵥ (x - y).ofLp = 0 := by
    have h' := congrArg WithLp.ofLp hlin; rwa [Matrix.ofLp_toEuclideanCLM] at h'
  have h1 : ((kroneckerLinearMatrix t)⁻¹ * kroneckerLinearMatrix t) *ᵥ (x - y).ofLp = 0 := by
    rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (kroneckerLinearMatrix_isUnit t)), Matrix.one_mulVec] at h1
  exact sub_eq_zero.mp (WithLp.ofLp_injective 2 h1)

private lemma kroneckerAffineMap_image_refRightTriangle
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    kroneckerAffineMap t '' refRightTriangle = t.closedInterior := by
  rw [refRightTriangle_eq_scaledRightTriangle]
  have hF : ∀ x : EuclideanSpace ℝ (Fin 2), kroneckerAffineMap t x =
      (1 - x 0 - x 1) • t.points 0 + x 1 • t.points 1 + x 0 • t.points 2 := fun x ↦ by
    ext c; fin_cases c <;>
      · simp [kroneckerAffineMap_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, kroneckerLinearMatrix_def]
        ring
  ext y; simp only [Set.mem_image, mem_scaledRightTriangle_iff, Affine.Simplex.closedInterior,
    Affine.Simplex.setInterior, Set.mem_ofPred_eq]; constructor
  · rintro ⟨x, ⟨hx0, hx1, hsum⟩, rfl⟩
    let w : Fin 3 → ℝ := ![1 - x 0 - x 1, x 1, x 0]
    have hw : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_three]
    refine ⟨w, hw, fun i ↦ by fin_cases i <;> simp [w] <;> constructor <;> linarith, ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ w hw, Fin.sum_univ_three, hF x]
    simp [w]
  · rintro ⟨w, hw_sum, hw_mem, rfl⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ w hw_sum, Fin.sum_univ_three]
    rw [Fin.sum_univ_three] at hw_sum
    have hw0 := Set.mem_Icc.mp (hw_mem 0); have hw1 := Set.mem_Icc.mp (hw_mem 1)
    have hw2 := Set.mem_Icc.mp (hw_mem 2)
    refine ⟨!₂[w 2, w 1], ⟨hw2.1, hw1.1, by simp; linarith⟩, ?_⟩
    rw [hF]; simp [show 1 - w 2 - w 1 = w 0 by linarith]

/-- `2 × 2` planar rotation matrix by angle `α`. -/
noncomputable def kroneckerRotMatrix (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos α, -Real.sin α], ![Real.sin α, Real.cos α]]

/-- Definitional unfolding of `kroneckerRotMatrix`. -/
theorem kroneckerRotMatrix_def (α : ℝ) :
    kroneckerRotMatrix α =
      Matrix.of ![![Real.cos α, -Real.sin α], ![Real.sin α, Real.cos α]] := by rfl

private lemma rotCLM_inv (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (kroneckerRotMatrix θ)
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (kroneckerRotMatrix (-θ)) x) = x := by
  apply WithLp.ofLp_injective 2; ext c; fin_cases c <;>
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      kroneckerRotMatrix_def, Matrix.of_apply]
  · linear_combination (x.ofLp 0) * Real.cos_sq_add_sin_sq θ
  · linear_combination (x.ofLp 1) * Real.cos_sq_add_sin_sq θ

private noncomputable def rotEquiv (α : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun x := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (kroneckerRotMatrix α) x
  invFun x := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (kroneckerRotMatrix (-α)) x
  left_inv x := by simpa using rotCLM_inv (-α) x
  right_inv x := rotCLM_inv α x
  isometry_toFun := isometry_iff_dist_eq.mpr fun x y ↦ by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_sq_finTwo, dist_sq_finTwo]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      kroneckerRotMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    change (Real.cos α * x.ofLp 0 + -Real.sin α * x.ofLp 1 -
        (Real.cos α * y.ofLp 0 + -Real.sin α * y.ofLp 1)) ^ 2 +
      (Real.sin α * x.ofLp 0 + Real.cos α * x.ofLp 1 -
        (Real.sin α * y.ofLp 0 + Real.cos α * y.ofLp 1)) ^ 2 =
      (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2
    linear_combination ((x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2) * hc

private lemma rotEquiv_apply (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotEquiv α x = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (kroneckerRotMatrix α) x := rfl

private lemma rotEquiv_smul (α r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotEquiv α (r • x) = r • rotEquiv α x := by simp [rotEquiv_apply]

/-- The reference-triangle Kronecker lattice points `P_R` produced in lines 2–7 of Algorithm 4. -/
noncomputable def kroneckerRefSet (N : ℕ) (α : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.propDecidable
  let n : ℤ := (kroneckerGridBound N : ℤ)
  let S : ℝ := 1 / Real.sqrt (2 * (N : ℝ))
  ((Finset.Icc (-n) n ×ˢ Finset.Icc (-n) n).filter fun z ↦
    S • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (kroneckerRotMatrix α)
      !₂[(z.1 : ℝ), (z.2 : ℝ)] ∈ refRightTriangle).image fun z ↦
    S • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (kroneckerRotMatrix α)
      !₂[(z.1 : ℝ), (z.2 : ℝ)]

/-- Definitional unfolding of `kroneckerRefSet`. -/
theorem kroneckerRefSet_def (N : ℕ) (α : ℝ) :
    kroneckerRefSet N α =
      let _ := Classical.propDecidable
      let n : ℤ := (kroneckerGridBound N : ℤ)
      let S : ℝ := 1 / Real.sqrt (2 * (N : ℝ))
      ((Finset.Icc (-n) n ×ˢ Finset.Icc (-n) n).filter fun z ↦
        S • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (kroneckerRotMatrix α)
          !₂[(z.1 : ℝ), (z.2 : ℝ)] ∈ refRightTriangle).image fun z ↦
        S • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (kroneckerRotMatrix α)
          !₂[(z.1 : ℝ), (z.2 : ℝ)] := by rfl

private lemma rotEquiv_norm (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ‖rotEquiv α x‖ = ‖x‖ := by
  have h0 : rotEquiv α 0 = 0 := by rw [rotEquiv_apply, map_zero]
  simpa [dist_zero_right, h0] using (rotEquiv α).dist_eq x 0

private lemma norm_le_of_mem_scaledRightTriangle {s : ℝ} (hs : 0 ≤ s)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ scaledRightTriangle s) : ‖x‖ ≤ s := by
  rcases hx with ⟨h0, h1, hsum⟩
  refine (sq_le_sq₀ (norm_nonneg _) hs).mp ?_
  rw [norm_sq_finTwo]; nlinarith [mul_nonneg h0 h1]

/-- Membership characterization for `kroneckerRefSet`: for `1 ≤ N`, `kroneckerRefSet N α`
captures every scaled rotated integer lattice point inside `refRightTriangle`. -/
theorem mem_kroneckerRefSet_iff {N : ℕ} (hN : 1 ≤ N) (α : ℝ) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (kroneckerRefSet N α : Set (EuclideanSpace ℝ (Fin 2))) ↔
      x ∈ refRightTriangle ∧ ∃ z : ℤ × ℤ,
        (1 / Real.sqrt (2 * (N : ℝ))) •
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (kroneckerRotMatrix α)
            !₂[(z.1 : ℝ), (z.2 : ℝ)] = x := by
  let _ := Classical.propDecidable
  rw [Finset.mem_coe, kroneckerRefSet_def, Finset.mem_image]; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨(Finset.mem_filter.mp hz).2, z, rfl⟩
  · rintro ⟨hx_ref, z, rfl⟩
    refine ⟨z, Finset.mem_filter.mpr ⟨?_, hx_ref⟩, rfl⟩
    have hs_pos : 0 < Real.sqrt (2 * (N : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    let v : EuclideanSpace ℝ (Fin 2) :=
      (1 / Real.sqrt (2 * (N : ℝ))) • rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]
    have hnorm_y : ‖v‖ ≤ 1 :=
      norm_le_of_mem_scaledRightTriangle zero_le_one
        (refRightTriangle_eq_scaledRightTriangle ▸ hx_ref)
    have hnorm_z : ‖(!₂[(z.1 : ℝ), (z.2 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ ≤
        Real.sqrt (2 * (N : ℝ)) := by
      have hsmul : ‖v‖ =
          ‖(!₂[(z.1 : ℝ), (z.2 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ / Real.sqrt (2 * (N : ℝ)) := by
        dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (by positivity), rotEquiv_norm, one_div,
          inv_mul_eq_div]
      rwa [hsmul, div_le_one hs_pos] at hnorm_y
    have hsq_sum : (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 ≤ Real.sqrt (2 * (N : ℝ)) ^ 2 := by
      have h := (sq_le_sq₀ (norm_nonneg _) hs_pos.le).mpr hnorm_z; rwa [norm_sq_finTwo] at h
    have hceil : Real.sqrt (2 * (N : ℝ)) ≤ (kroneckerGridBound N : ℝ) := by
      rw [kroneckerGridBound_def]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
    have hbnd : ∀ r : ℝ, r ^ 2 ≤ Real.sqrt (2 * (N : ℝ)) ^ 2 →
        -(kroneckerGridBound N : ℝ) ≤ r ∧ r ≤ (kroneckerGridBound N : ℝ) := fun r hr ↦ by
      have ⟨hlo, hhi⟩ := abs_le_of_sq_le_sq' hr hs_pos.le; exact ⟨by linarith, by linarith⟩
    have h0 := hbnd (z.1 : ℝ) (by linarith [sq_nonneg (z.2 : ℝ)])
    have h1 := hbnd (z.2 : ℝ) (by linarith [sq_nonneg (z.1 : ℝ)])
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩,
       Finset.mem_Icc.mpr ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩⟩

/-- The triangular Kronecker lattice point set generated by Algorithm 4 (`alg:Kronecker`, omitting
optional step 8) on triangle `t` with parameter `N` and rotation angle `α`. -/
noncomputable def kroneckerPointSet (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (N : ℕ) (α : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (kroneckerRefSet N α).map ⟨kroneckerAffineMap t, kroneckerAffineMap_injective t⟩

/-- Definitional unfolding of `kroneckerPointSet`. -/
theorem kroneckerPointSet_def (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (N : ℕ) (α : ℝ) :
    kroneckerPointSet t N α =
      (kroneckerRefSet N α).map ⟨kroneckerAffineMap t, kroneckerAffineMap_injective t⟩ := by
  rfl

/-- Membership characterization for `kroneckerPointSet`. -/
@[simp] theorem mem_kroneckerPointSet_iff {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {α : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ kroneckerPointSet t N α ↔
      ∃ x ∈ kroneckerRefSet N α, kroneckerAffineMap t x = y := by
  simp [kroneckerPointSet_def]

/-- Every point of `kroneckerPointSet t N α` lies in `t.closedInterior`. -/
theorem kroneckerPointSet_subset_closedInterior
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (N : ℕ) (α : ℝ) :
    (kroneckerPointSet t N α : Set (EuclideanSpace ℝ (Fin 2))) ⊆ t.closedInterior := by
  let _ := Classical.propDecidable
  rintro y hy; obtain ⟨x, hx, rfl⟩ := mem_kroneckerPointSet_iff.mp hy
  rw [← kroneckerAffineMap_image_refRightTriangle t]; refine ⟨x, ?_, rfl⟩
  rw [kroneckerRefSet_def, Finset.mem_image] at hx
  obtain ⟨z, hz, rfl⟩ := hx; exact (Finset.mem_filter.mp hz).2

private lemma exists_unit_lattice_in_firstQuadrant (α : ℝ) :
    ∃ e : ℤ × ℤ, ‖(!₂[(e.1 : ℝ), (e.2 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧
      0 ≤ (rotEquiv α !₂[(e.1 : ℝ), (e.2 : ℝ)]) 0 ∧
      0 ≤ (rotEquiv α !₂[(e.1 : ℝ), (e.2 : ℝ)]) 1 ∧
      (rotEquiv α !₂[(e.1 : ℝ), (e.2 : ℝ)]) 0 +
        (rotEquiv α !₂[(e.1 : ℝ), (e.2 : ℝ)]) 1 ≤ Real.sqrt 2 := by
  have hrot : ∀ a b : ℝ, (rotEquiv α !₂[a, b]) 0 = Real.cos α * a - Real.sin α * b ∧
      (rotEquiv α !₂[a, b]) 1 = Real.sin α * a + Real.cos α * b := fun a b ↦ by
    constructor <;>
      simp only [rotEquiv_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, kroneckerRotMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    ring
  obtain ⟨e, he_sq, he0, he1⟩ : ∃ e : ℤ × ℤ, (e.1 : ℝ) ^ 2 + (e.2 : ℝ) ^ 2 = 1 ∧
      0 ≤ (rotEquiv α !₂[(e.1 : ℝ), (e.2 : ℝ)]) 0 ∧
      0 ≤ (rotEquiv α !₂[(e.1 : ℝ), (e.2 : ℝ)]) 1 := by
    rcases le_total 0 (Real.cos α) with hc | hc <;> rcases le_total 0 (Real.sin α) with hs | hs
    · exact ⟨(1, 0), by norm_num, by dsimp; rw [(hrot _ _).1]; norm_num; linarith,
        by dsimp; rw [(hrot _ _).2]; norm_num; linarith⟩
    · exact ⟨(0, 1), by norm_num, by dsimp; rw [(hrot _ _).1]; norm_num; linarith,
        by dsimp; rw [(hrot _ _).2]; norm_num; linarith⟩
    · exact ⟨(0, -1), by norm_num, by dsimp; rw [(hrot _ _).1]; norm_num; linarith,
        by dsimp; rw [(hrot _ _).2]; norm_num; linarith⟩
    · exact ⟨(-1, 0), by norm_num, by dsimp; rw [(hrot _ _).1]; norm_num; linarith,
        by dsimp; rw [(hrot _ _).2]; norm_num; linarith⟩
  have hn : ‖(!₂[(e.1 : ℝ), (e.2 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_finTwo, one_pow]; exact he_sq)
  have hsq : ((rotEquiv α !₂[(e.1 : ℝ), (e.2 : ℝ)]) 0 +
      (rotEquiv α !₂[(e.1 : ℝ), (e.2 : ℝ)]) 1) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
    have h1' : (rotEquiv α !₂[(e.1 : ℝ), (e.2 : ℝ)]) 0 ^ 2 +
        (rotEquiv α !₂[(e.1 : ℝ), (e.2 : ℝ)]) 1 ^ 2 = 1 := by
      rw [← norm_sq_finTwo, rotEquiv_norm, hn, one_pow]
    rw [Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg ((rotEquiv α !₂[(e.1 : ℝ), (e.2 : ℝ)]) 0 -
      (rotEquiv α !₂[(e.1 : ℝ), (e.2 : ℝ)]) 1)]
  exact ⟨e, hn, he0, he1, (sq_le_sq₀ (add_nonneg he0 he1) (Real.sqrt_nonneg 2)).mp hsq⟩

private noncomputable def addConstEquiv (c : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun p := p + c
  invFun p := p - c
  left_inv := (add_sub_cancel_right · c)
  right_inv := (sub_add_cancel · c)
  isometry_toFun := isometry_iff_dist_eq.mpr fun p q ↦ by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]

private noncomputable def negVaddConst (c : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun p := c - p
  invFun p := c - p
  left_inv := sub_sub_cancel c
  right_inv := sub_sub_cancel c
  isometry_toFun := isometry_iff_dist_eq.mpr fun p q ↦ by
    rw [dist_eq_norm, dist_eq_norm, show (c - p) - (c - q) = -(p - q) by abel, norm_neg]

private lemma exists_isometry_subtriangle_of_mem_scaledRightTriangle_mul
    {L : ℝ} (hL : 0 < L) {u : ℕ} (hu : 1 ≤ u) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ scaledRightTriangle (L * u)) :
    ∃ g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2),
      y ∈ g '' scaledRightTriangle L ∧
        g '' scaledRightTriangle L ⊆ scaledRightTriangle (L * u) := by
  rcases hy with ⟨hy0, hy1, hysum⟩
  set a : ℤ := ⌊y 0 / L⌋; set b : ℤ := ⌊y 1 / L⌋
  have ha0 : (0 : ℤ) ≤ a := Int.floor_nonneg.mpr (div_nonneg hy0 hL.le)
  have hb0 : (0 : ℤ) ≤ b := Int.floor_nonneg.mpr (div_nonneg hy1 hL.le)
  have ha_le : (a : ℝ) * L ≤ y 0 := (le_div_iff₀ hL).mp (Int.floor_le (y 0 / L))
  have ha_lt : y 0 < ((a : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (y 0 / L))
  have hb_le : (b : ℝ) * L ≤ y 1 := (le_div_iff₀ hL).mp (Int.floor_le (y 1 / L))
  have hb_lt : y 1 < ((b : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (y 1 / L))
  have hab_le : a + b ≤ (u : ℤ) := by
    have h1 : ((a + b : ℤ) : ℝ) * L ≤ (u : ℝ) * L := by push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_right h1 hL
  have hupright : ∀ (i j : ℤ), 0 ≤ i → 0 ≤ j → i + j + 1 ≤ (u : ℤ) →
      (i : ℝ) * L ≤ y 0 → (j : ℝ) * L ≤ y 1 → (y 0 - i * L) + (y 1 - j * L) ≤ L →
      ∃ g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2),
        y ∈ g '' scaledRightTriangle L ∧
          g '' scaledRightTriangle L ⊆ scaledRightTriangle (L * u) :=
      fun i j hi hj hij h0 h1 hs ↦ by
    let c : EuclideanSpace ℝ (Fin 2) := !₂[(i : ℝ) * L, (j : ℝ) * L]
    have hiR : (0 : ℝ) ≤ (i : ℝ) * L := mul_nonneg (by exact_mod_cast hi) hL.le
    have hjR : (0 : ℝ) ≤ (j : ℝ) * L := mul_nonneg (by exact_mod_cast hj) hL.le
    have hijR : ((i : ℝ) + (j : ℝ) + 1) * L ≤ L * (u : ℝ) := by
      have h : ((i + j + 1 : ℤ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hij
      push_cast at h; nlinarith
    refine ⟨addConstEquiv c, ⟨y - c, ⟨?_, ?_, ?_⟩, sub_add_cancel y c⟩, ?_⟩
    · change 0 ≤ y 0 - (i : ℝ) * L; linarith
    · change 0 ≤ y 1 - (j : ℝ) * L; linarith
    · change (y 0 - (i : ℝ) * L) + (y 1 - (j : ℝ) * L) ≤ L; linarith
    · rintro _ ⟨p, ⟨hp0, hp1, hps⟩, rfl⟩
      exact ⟨show 0 ≤ p 0 + (i : ℝ) * L by linarith, show 0 ≤ p 1 + (j : ℝ) * L by linarith,
        show (p 0 + (i : ℝ) * L) + (p 1 + (j : ℝ) * L) ≤ L * u by linarith⟩
  rcases hab_le.lt_or_eq with hab_lt | hab_eq
  · by_cases hsum : (y 0 - a * L) + (y 1 - b * L) ≤ L
    · exact hupright a b ha0 hb0 (by omega) ha_le hb_le hsum
    · have hab2 : a + b + 2 ≤ (u : ℤ) := by
        have h1 : ((a + b + 1 : ℤ) : ℝ) * L < (u : ℝ) * L := by push_cast; linarith
        have h2 : (a + b + 1 : ℤ) < (u : ℤ) := by exact_mod_cast lt_of_mul_lt_mul_right h1 hL.le
        omega
      let c : EuclideanSpace ℝ (Fin 2) := !₂[((a : ℝ) + 1) * L, ((b : ℝ) + 1) * L]
      have haR : (0 : ℝ) ≤ (a : ℝ) * L := mul_nonneg (by exact_mod_cast ha0) hL.le
      have hbR : (0 : ℝ) ≤ (b : ℝ) * L := mul_nonneg (by exact_mod_cast hb0) hL.le
      have hab2R : ((a : ℝ) + (b : ℝ) + 2) * L ≤ L * (u : ℝ) := by
        have h : ((a + b + 2 : ℤ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hab2
        push_cast at h; nlinarith
      refine ⟨negVaddConst c, ⟨c - y, ⟨?_, ?_, ?_⟩, sub_sub_cancel c y⟩, ?_⟩
      · change 0 ≤ ((a : ℝ) + 1) * L - y 0; linarith
      · change 0 ≤ ((b : ℝ) + 1) * L - y 1; linarith
      · change (((a : ℝ) + 1) * L - y 0) + (((b : ℝ) + 1) * L - y 1) ≤ L; linarith
      · rintro _ ⟨p, ⟨hp0, hp1, hps⟩, rfl⟩
        exact ⟨show 0 ≤ ((a : ℝ) + 1) * L - p 0 by linarith,
          show 0 ≤ ((b : ℝ) + 1) * L - p 1 by linarith,
          show (((a : ℝ) + 1) * L - p 0) + (((b : ℝ) + 1) * L - p 1) ≤ L * u by linarith⟩
  · have hsum_eq : (a : ℝ) * L + (b : ℝ) * L = L * (u : ℝ) := by
      have h : ((a + b : ℤ) : ℝ) = (u : ℝ) := by exact_mod_cast hab_eq
      push_cast at h; nlinarith
    rcases (show 1 ≤ a ∨ 1 ≤ b by omega) with ha1 | hb1
    · exact hupright (a - 1) b (by omega) hb0 (by omega) (by push_cast; linarith)
        (by linarith) (by push_cast; linarith)
    · exact hupright a (b - 1) ha0 (by omega) (by omega) (by linarith)
        (by push_cast; linarith) (by push_cast; linarith)

/-- **Theorem 3.13 (`thm:Kronecker`)**: for `N ≥ 2`, any angle `α`, and any planar triangle `t`,
the Kronecker lattice point set generated by Algorithm 4 satisfies
`ρ(P_N; T) ≤ (2 √(2 + √2) + 3 √2 + 2) κ₂(M)`. -/
theorem kronecker_meshRatio_le (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    Metric.meshRatio (kroneckerPointSet t N α : Set (EuclideanSpace ℝ (Fin 2)))
        t.closedInterior ≤
      (2 * Real.sqrt (2 + Real.sqrt 2) + 3 * Real.sqrt 2 + 2) *
        (kroneckerLinearMatrix t).l2CondNumber := by
  set M := kroneckerLinearMatrix t
  have hMu := kroneckerLinearMatrix_isUnit t
  have hcond_pos : 0 < M.l2CondNumber := lt_of_lt_of_le zero_lt_one (Matrix.one_le_l2CondNumber hMu)
  have hM_pos : 0 < ‖M‖ := lt_of_le_of_ne (norm_nonneg _) fun h ↦ by
    rw [Matrix.l2CondNumber_def, ← h, zero_mul] at hcond_pos; exact lt_irrefl 0 hcond_pos
  have hMinv_pos : 0 < ‖M⁻¹‖ := lt_of_le_of_ne (norm_nonneg _) fun h ↦ by
    rw [Matrix.l2CondNumber_def, ← h, mul_zero] at hcond_pos; exact lt_irrefl 0 hcond_pos
  set s : ℝ := Real.sqrt (2 * (N : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hN1 : 1 ≤ N := by omega
  have hF_lip : ∀ x₁ x₂, dist (kroneckerAffineMap t x₁) (kroneckerAffineMap t x₂) ≤
      ‖M‖ * dist x₁ x₂ := fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, kroneckerAffineMap_apply, kroneckerAffineMap_apply,
      add_sub_add_left_eq_sub, ← map_sub,
      ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)]
    exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M).le_opNorm (x₁ - x₂)
  have hF_coercive : ∀ x₁ x₂, dist x₁ x₂ ≤
      ‖M⁻¹‖ * dist (kroneckerAffineMap t x₁) (kroneckerAffineMap t x₂) := fun x₁ x₂ ↦ by
    have hinv : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M⁻¹
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M (x₁ - x₂)) = x₁ - x₂ := by
      apply WithLp.ofLp_injective 2
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMu), Matrix.one_mulVec]
    rw [dist_eq_norm, dist_eq_norm, kroneckerAffineMap_apply, kroneckerAffineMap_apply,
      add_sub_add_left_eq_sub, ← map_sub,
      ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)]
    calc ‖x₁ - x₂‖ = ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M⁻¹
          (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M (x₁ - x₂))‖ := by rw [hinv]
      _ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M⁻¹‖ *
          ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M (x₁ - x₂)‖ :=
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M⁻¹).le_opNorm _
  have h0_ref : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      (kroneckerRefSet N α : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [mem_kroneckerRefSet_iff hN1]
    refine ⟨refRightTriangle_eq_scaledRightTriangle.symm ▸
      ⟨le_rfl, le_rfl, by simp only [PiLp.zero_apply, add_zero]; norm_num⟩, (0, 0), ?_⟩
    have hvec : (!₂[((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)] : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext c; fin_cases c <;> simp
    rw [hvec, map_zero, smul_zero]
  have hP_nt : (kroneckerPointSet t N α : Set (EuclideanSpace ℝ (Fin 2))).Nontrivial := by
    obtain ⟨e, he_n, he0, he1, hesum⟩ := exists_unit_lattice_in_firstQuadrant α
    have hsq2_le : Real.sqrt 2 ≤ s :=
      Real.sqrt_le_sqrt (by have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
                            linarith)
    let p₁ : EuclideanSpace ℝ (Fin 2) := (1 / s) • rotEquiv α !₂[(e.1 : ℝ), (e.2 : ℝ)]
    have hp₁_ref : p₁ ∈ (kroneckerRefSet N α : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [mem_kroneckerRefSet_iff hN1]
      refine ⟨refRightTriangle_eq_scaledRightTriangle.symm ▸
        ⟨mul_nonneg (by positivity) he0, mul_nonneg (by positivity) he1, ?_⟩, e, rfl⟩
      change (1 / s) * (rotEquiv α !₂[(e.1 : ℝ), (e.2 : ℝ)]) 0 +
        (1 / s) * (rotEquiv α !₂[(e.1 : ℝ), (e.2 : ℝ)]) 1 ≤ 1
      rw [← mul_add, one_div, inv_mul_le_iff₀ hs_pos, mul_one]; exact hesum.trans hsq2_le
    have hp₁_ne : p₁ ≠ 0 := fun h0 ↦ by
      have hnorm : ‖p₁‖ = 1 / s := by
        dsimp [p₁]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), rotEquiv_norm, he_n, mul_one]
      rw [h0, norm_zero] at hnorm; exact absurd hnorm.symm (by positivity)
    exact ⟨kroneckerAffineMap t 0, mem_kroneckerPointSet_iff.mpr ⟨0, h0_ref, rfl⟩,
      kroneckerAffineMap t p₁, mem_kroneckerPointSet_iff.mpr ⟨p₁, hp₁_ref, rfl⟩,
      fun h ↦ hp₁_ne (kroneckerAffineMap_injective t h).symm⟩
  have hq : 1 / (2 * s * ‖M⁻¹‖) ≤
      Metric.separationRadius (kroneckerPointSet t N α : Set (EuclideanSpace ℝ (Fin 2))) := by
    let X := (kroneckerPointSet t N α : Set (EuclideanSpace ℝ (Fin 2)))
    let S := (fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}
    have hS_ne : S.Nonempty := by
      obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := hP_nt
      exact ⟨dist y₁ y₂, ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩, fun h ↦ hne (congrArg Subtype.val h), rfl⟩
    have hsInf : 1 / (s * ‖M⁻¹‖) ≤ sInf S := by
      refine le_csInf hS_ne ?_
      rintro _ ⟨⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩, hne, rfl⟩
      obtain ⟨x₁, hx₁, rfl⟩ := mem_kroneckerPointSet_iff.mp hy₁
      obtain ⟨x₂, hx₂, rfl⟩ := mem_kroneckerPointSet_iff.mp hy₂
      obtain ⟨-, z₁, rfl⟩ := (mem_kroneckerRefSet_iff hN1 α).mp hx₁
      obtain ⟨-, z₂, rfl⟩ := (mem_kroneckerRefSet_iff hN1 α).mp hx₂
      have hz_ne : z₁ ≠ z₂ := fun h ↦ hne (Subtype.ext (by subst h; rfl))
      have hdist_z : (1 : ℝ) ≤ dist (!₂[(z₁.1 : ℝ), (z₁.2 : ℝ)] : EuclideanSpace ℝ (Fin 2))
          !₂[(z₂.1 : ℝ), (z₂.2 : ℝ)] := by
        refine (sq_le_sq₀ zero_le_one dist_nonneg).mp ?_
        rw [dist_sq_finTwo, one_pow]
        have hor : z₁.1 ≠ z₂.1 ∨ z₁.2 ≠ z₂.2 := by
          by_contra h; push Not at h; exact hz_ne (Prod.ext h.1 h.2)
        change 1 ≤ ((z₁.1 : ℝ) - (z₂.1 : ℝ)) ^ 2 + ((z₁.2 : ℝ) - (z₂.2 : ℝ)) ^ 2
        rcases hor with h1 | h2
        · have : (1 : ℝ) ≤ |(z₁.1 : ℝ) - (z₂.1 : ℝ)| := by
            exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h1)
          nlinarith [sq_abs ((z₁.1 : ℝ) - (z₂.1 : ℝ)), sq_nonneg ((z₁.2 : ℝ) - (z₂.2 : ℝ))]
        · have : (1 : ℝ) ≤ |(z₁.2 : ℝ) - (z₂.2 : ℝ)| := by
            exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h2)
          nlinarith [sq_abs ((z₁.2 : ℝ) - (z₂.2 : ℝ)), sq_nonneg ((z₁.1 : ℝ) - (z₂.1 : ℝ))]
      have hdist_x : 1 / s ≤ dist ((1 / s) • rotEquiv α !₂[(z₁.1 : ℝ), (z₁.2 : ℝ)])
          ((1 / s) • rotEquiv α !₂[(z₂.1 : ℝ), (z₂.2 : ℝ)]) := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
          ← dist_eq_norm, (rotEquiv α).dist_eq]
        exact le_mul_of_one_le_right (by positivity) hdist_z
      have hle := hdist_x.trans (hF_coercive ((1 / s) • rotEquiv α !₂[(z₁.1 : ℝ), (z₁.2 : ℝ)])
        ((1 / s) • rotEquiv α !₂[(z₂.1 : ℝ), (z₂.2 : ℝ)]))
      change 1 / (s * ‖M⁻¹‖) ≤ dist (kroneckerAffineMap t ((1 / s) • rotEquiv α
          !₂[(z₁.1 : ℝ), (z₁.2 : ℝ)])) (kroneckerAffineMap t ((1 / s) • rotEquiv α
          !₂[(z₂.1 : ℝ), (z₂.2 : ℝ)]))
      rw [div_le_iff₀ (mul_pos hs_pos hMinv_pos)]
      linarith [(div_le_iff₀ hs_pos).mp hle]
    rw [Metric.separationRadius_def]
    calc 1 / (2 * s * ‖M⁻¹‖) = (1 / 2) * (1 / (s * ‖M⁻¹‖)) := by ring
      _ ≤ (1 / 2) * sInf S := mul_le_mul_of_nonneg_left hsInf (by norm_num)
  let C₀ : ℝ := Real.sqrt (2 + Real.sqrt 2) + 3 / Real.sqrt 2 + 1
  have h2div : 2 / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))]
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hh : Metric.fillDistance (kroneckerPointSet t N α : Set (EuclideanSpace ℝ (Fin 2)))
      t.closedInterior ≤ ‖M‖ * (C₀ / s) := by
    have hne_ci : t.closedInterior.Nonempty :=
      ⟨t.points 0, triangleVertexSet_subset_closedInterior t
        (mem_triangleVertexSet_iff.mpr ⟨0, rfl⟩)⟩
    rw [Metric.fillDistance_le_iff hne_ci (triangle_closedInterior_isBounded t)]
    intro y hy; rw [← kroneckerAffineMap_image_refRightTriangle t] at hy
    obtain ⟨x, hx_ref, rfl⟩ := hy
    have hx_sc : x ∈ scaledRightTriangle 1 := refRightTriangle_eq_scaledRightTriangle ▸ hx_ref
    have hx_norm : ‖x‖ ≤ 1 := norm_le_of_mem_scaledRightTriangle zero_le_one hx_sc
    have hex_p : ∃ p ∈ (kroneckerRefSet N α : Set (EuclideanSpace ℝ (Fin 2))),
        dist x p ≤ C₀ / s := by
      set L : ℝ := Real.sqrt 2 + 1
      have hL_pos : 0 < L := by positivity
      set u : ℕ := Nat.floor (s / L)
      rcases Nat.eq_zero_or_pos u with hu0 | hu_pos
      · refine ⟨0, h0_ref, ?_⟩
        have hs_lt : s < L := (div_lt_one hL_pos).mp (by
          have h1 : s / L < (u : ℝ) + 1 := Nat.lt_floor_add_one (s / L)
          rw [hu0] at h1; simpa using h1)
        have hs_le_C : s ≤ C₀ := by
          dsimp [C₀, L] at hs_lt ⊢
          have : 0 ≤ Real.sqrt (2 + Real.sqrt 2) := Real.sqrt_nonneg _
          have : 0 ≤ 1 / Real.sqrt 2 := by positivity
          linarith [show 3 / Real.sqrt 2 = 2 / Real.sqrt 2 + 1 / Real.sqrt 2 by ring]
        rw [dist_zero_right]; exact hx_norm.trans ((one_le_div hs_pos).mpr hs_le_C)
      · set r : ℝ := L * (u : ℝ)
        have hr_le : r ≤ s := by
          dsimp [r, u]; rw [mul_comm]; exact (le_div_iff₀ hL_pos).mp (Nat.floor_le (by positivity))
        have hsr_lt : s - r < L := by
          have := (div_lt_iff₀ hL_pos).mp (Nat.lt_floor_add_one (s / L)); dsimp [r]; linarith
        let x₀ : EuclideanSpace ℝ (Fin 2) := (r / s) • x
        have hdx0 : dist x x₀ ≤ L / s := by
          rw [dist_eq_norm, show x - x₀ = ((s - r) / s) • x by
            dsimp [x₀]; rw [sub_div, div_self hs_pos.ne', sub_smul, one_smul],
            norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hs_pos.le)]
          exact (mul_le_of_le_one_right (div_nonneg (by linarith) hs_pos.le) hx_norm).trans
            (div_le_div_of_nonneg_right hsr_lt.le hs_pos.le)
        have hy'_mem : r • x ∈ scaledRightTriangle (L * u) := by
          rcases hx_sc with ⟨hx0, hx1, hxs⟩
          have hr_nn : 0 ≤ r := by positivity
          refine ⟨mul_nonneg hr_nn hx0, mul_nonneg hr_nn hx1, ?_⟩
          change r * x 0 + r * x 1 ≤ r
          rw [← mul_add]; exact mul_le_of_le_one_right hr_nn hxs
        obtain ⟨g, ⟨q₀, hq₀, hq₀_eq⟩, hg_sub⟩ :=
          exists_isometry_subtriangle_of_mem_scaledRightTriangle_mul hL_pos hu_pos hy'_mem
        have hrot_in : rotEquiv (-α) (r • x) ∈
            (g.trans (rotEquiv (-α))) '' scaledRightTriangle (Real.sqrt 2 + 1) :=
          ⟨q₀, hq₀, by simp [IsometryEquiv.trans_apply, hq₀_eq]⟩
        obtain ⟨z, ⟨q, hq, hq_eq⟩, hdz⟩ :=
          dist_nearest_int_mem_isoscelesRightTriangle_le (g.trans (rotEquiv (-α))) hrot_in
        have hz_rot_mem : rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)] ∈ scaledRightTriangle s := by
          have hgq : rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)] = g q := by
            rw [← hq_eq]; change rotEquiv α (rotEquiv (-α) (g q)) = g q
            exact (rotEquiv α).apply_symm_apply (g q)
          have hmem_r : rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)] ∈ scaledRightTriangle (L * u) :=
            hg_sub ⟨q, hq, hgq.symm⟩
          exact ⟨hmem_r.1, hmem_r.2.1, hmem_r.2.2.trans hr_le⟩
        let p : EuclideanSpace ℝ (Fin 2) := (1 / s) • rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]
        have hp_ref : p ∈ (kroneckerRefSet N α : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [mem_kroneckerRefSet_iff hN1]
          refine ⟨refRightTriangle_eq_scaledRightTriangle.symm ▸
            ⟨mul_nonneg (by positivity) hz_rot_mem.1, mul_nonneg (by positivity) hz_rot_mem.2.1,
              ?_⟩, z, rfl⟩
          change (1 / s) * (rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) 0 +
            (1 / s) * (rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) 1 ≤ 1
          rw [← mul_add, one_div, inv_mul_le_iff₀ hs_pos, mul_one]; exact hz_rot_mem.2.2
        have hdx0p : dist x₀ p ≤ (Real.sqrt (2 + Real.sqrt 2) + 1 / Real.sqrt 2) / s := by
          have h1 : dist (r • x) (rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) ≤
              Real.sqrt (2 + Real.sqrt 2) + 1 / Real.sqrt 2 := by
            have hiso := (rotEquiv α).dist_eq (rotEquiv (-α) (r • x)) !₂[(z.1 : ℝ), (z.2 : ℝ)]
            rw [show rotEquiv α (rotEquiv (-α) (r • x)) = r • x from
              (rotEquiv α).apply_symm_apply (r • x)] at hiso
            exact hiso.trans_le hdz
          have hscale : x₀ - p = (1 / s) • (r • x - rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) := by
            dsimp [x₀, p]; rw [smul_sub, smul_smul, one_div, inv_mul_eq_div]
          rw [dist_eq_norm, hscale, norm_smul, Real.norm_of_nonneg (by positivity),
            ← dist_eq_norm, one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right h1 hs_pos.le
        have hsum : L + (Real.sqrt (2 + Real.sqrt 2) + 1 / Real.sqrt 2) = C₀ := by
          dsimp [C₀, L]; linear_combination -h2div
        refine ⟨p, hp_ref, (dist_triangle x x₀ p).trans ((add_le_add hdx0 hdx0p).trans_eq ?_)⟩
        rw [← add_div, hsum]
    obtain ⟨p, hp_ref, hxp⟩ := hex_p
    exact (Metric.infDist_le_dist_of_mem (mem_kroneckerPointSet_iff.mpr ⟨p, hp_ref, rfl⟩)).trans
      ((hF_lip x p).trans (mul_le_mul_of_nonneg_left hxp (norm_nonneg _)))
  have hC0_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  rw [Metric.meshRatio_def]
  calc Metric.fillDistance (kroneckerPointSet t N α : Set (EuclideanSpace ℝ (Fin 2)))
        t.closedInterior /
        Metric.separationRadius (kroneckerPointSet t N α : Set (EuclideanSpace ℝ (Fin 2)))
      ≤ (‖M‖ * (C₀ / s)) / (1 / (2 * s * ‖M⁻¹‖)) :=
        div_le_div₀ (mul_nonneg (norm_nonneg _) (div_nonneg hC0_nn hs_pos.le)) hh (by positivity) hq
    _ = (2 * Real.sqrt (2 + Real.sqrt 2) + 3 * Real.sqrt 2 + 2) * M.l2CondNumber := by
        rw [Matrix.l2CondNumber_def]
        have hs_ne : s ≠ 0 := hs_pos.ne'
        have h2C : 2 * C₀ = 2 * Real.sqrt (2 + Real.sqrt 2) + 3 * Real.sqrt 2 + 2 := by
          dsimp [C₀]; linear_combination 3 * h2div
        calc (‖M‖ * (C₀ / s)) / (1 / (2 * s * ‖M⁻¹‖))
            = (2 * C₀) * (‖M‖ * ‖M⁻¹‖) := by field_simp [hs_ne]
          _ = _ := by rw [h2C]

/-- **Remark 3.14**: for any planar triangle `t` and rotation angle `α`, the Kronecker lattice
point sets at doubling resolutions `N_k = 2 * 4 ^ k` form a quasi-uniform sequence of point sets
over `t.closedInterior`. -/
theorem kronecker_isQuasiUniformSetSeq (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (α : ℝ) :
    IsQuasiUniformSetSeq (fun k ↦ kroneckerPointSet t (2 * 4 ^ k) α) t.closedInterior := by
  rw [isQuasiUniformSetSeq_iff]
  have hN_ge : ∀ k : ℕ, 2 ≤ 2 * 4 ^ k := fun k ↦ by
    have : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num); omega
  refine ⟨fun k ↦ kroneckerPointSet_subset_closedInterior t _ α,
    ⟨5184, by norm_num, fun k ↦ ?_⟩,
    ⟨(2 * Real.sqrt (2 + Real.sqrt 2) + 3 * Real.sqrt 2 + 2) *
        (kroneckerLinearMatrix t).l2CondNumber,
      mul_pos (by positivity)
        (lt_of_lt_of_le zero_lt_one (Matrix.one_le_l2CondNumber (kroneckerLinearMatrix_isUnit t))),
      fun k ↦ kronecker_meshRatio_le t (hN_ge k) α⟩⟩
  classical
  have hsqrt : ∀ j : ℕ, Real.sqrt (2 * ((2 * 4 ^ j : ℕ) : ℝ)) = 2 * (2 : ℝ) ^ j := fun j ↦ by
    have h1 : (2 : ℝ) * ((2 * 4 ^ j : ℕ) : ℝ) = (2 * (2 : ℝ) ^ j) ^ 2 := by
      push_cast; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 j, pow_mul]; ring
    rw [h1, Real.sqrt_sq (by positivity)]
  let Z : ℕ → Finset (ℤ × ℤ) := fun j ↦
    let B : ℤ := 2 * (2 : ℤ) ^ j
    (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter fun z ↦
      rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)] ∈ scaledRightTriangle (2 * (2 : ℝ) ^ j)
  have hmem_Z : ∀ j z, z ∈ Z j ↔
      rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)] ∈ scaledRightTriangle (2 * (2 : ℝ) ^ j) := fun j z ↦ by
    dsimp [Z]; rw [Finset.mem_filter]; refine ⟨And.right, fun hz ↦ ⟨?_, hz⟩⟩
    set s : ℝ := 2 * (2 : ℝ) ^ j
    have hs_pos : 0 < s := by positivity
    have hnz : ‖(!₂[(z.1 : ℝ), (z.2 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ ≤ s := by
      rw [← rotEquiv_norm α]; exact norm_le_of_mem_scaledRightTriangle hs_pos.le hz
    have hsq : (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 ≤ s ^ 2 := by
      have h := (sq_le_sq₀ (norm_nonneg _) hs_pos.le).mpr hnz; rwa [norm_sq_finTwo] at h
    have hb0 := abs_le_of_sq_le_sq' (show (z.1 : ℝ) ^ 2 ≤ s ^ 2 by linarith [sq_nonneg (z.2 : ℝ)])
      hs_pos.le
    have hb1 := abs_le_of_sq_le_sq' (show (z.2 : ℝ) ^ 2 ≤ s ^ 2 by linarith [sq_nonneg (z.1 : ℝ)])
      hs_pos.le
    have hsZ : s = ((2 * (2 : ℤ) ^ j : ℤ) : ℝ) := by dsimp [s]; push_cast; rfl
    rw [hsZ] at hb0 hb1
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hb0.1, by exact_mod_cast hb0.2⟩,
       Finset.mem_Icc.mpr ⟨by exact_mod_cast hb1.1, by exact_mod_cast hb1.2⟩⟩
  have hcard : ∀ j : ℕ, (kroneckerPointSet t (2 * 4 ^ j) α).card = (Z j).card := fun j ↦ by
    rw [kroneckerPointSet_def, Finset.card_map]; symm
    refine Finset.card_bij
      (fun z _ ↦ (1 / (2 * (2 : ℝ) ^ j)) • rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) ?_ ?_ ?_
    · intro z hz
      have hmem := (hmem_Z j z).mp hz
      rw [← Finset.mem_coe, mem_kroneckerRefSet_iff (by have := hN_ge j; omega), hsqrt j]
      refine ⟨refRightTriangle_eq_scaledRightTriangle.symm ▸
        ⟨mul_nonneg (by positivity) hmem.1, mul_nonneg (by positivity) hmem.2.1, ?_⟩, z, rfl⟩
      have hs_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ j := by positivity
      change (1 / (2 * (2 : ℝ) ^ j)) * (rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) 0 +
        (1 / (2 * (2 : ℝ) ^ j)) * (rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) 1 ≤ 1
      rw [← mul_add, one_div, inv_mul_le_iff₀ hs_pos, mul_one]; exact hmem.2.2
    · intro z₁ _ z₂ _ heq
      have hne : (1 / (2 * (2 : ℝ) ^ j)) ≠ 0 := by positivity
      have hv : (!₂[(z₁.1 : ℝ), (z₁.2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) =
          !₂[(z₂.1 : ℝ), (z₂.2 : ℝ)] := (rotEquiv α).injective (smul_right_injective _ hne heq)
      have h0 : (z₁.1 : ℝ) = (z₂.1 : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hv
      have h1 : (z₁.2 : ℝ) = (z₂.2 : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hv
      exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)
    · intro x hx
      rw [← Finset.mem_coe, mem_kroneckerRefSet_iff (by have := hN_ge j; omega), hsqrt j] at hx
      obtain ⟨hx_ref, z, rfl⟩ := hx
      have hs_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ j := by positivity
      refine ⟨z, (hmem_Z j z).mpr ?_, rfl⟩
      rcases refRightTriangle_eq_scaledRightTriangle ▸ hx_ref with ⟨h0, h1, hs⟩
      refine ⟨nonneg_of_mul_nonneg_right h0 (by positivity),
        nonneg_of_mul_nonneg_right h1 (by positivity), ?_⟩
      change (1 / (2 * (2 : ℝ) ^ j)) * (rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) 0 +
        (1 / (2 * (2 : ℝ) ^ j)) * (rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) 1 ≤ 1 at hs
      rw [← mul_add, one_div, inv_mul_le_iff₀ hs_pos, mul_one] at hs; exact hs
  obtain ⟨e, he_n, he0, he1, hesum⟩ := exists_unit_lattice_in_firstQuadrant α
  have he_sq : (e.1 : ℝ) ^ 2 + (e.2 : ℝ) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) he_n; rwa [norm_sq_finTwo, one_pow] at h
  have he_mem : ∀ j : ℕ, e ∈ Z j := fun j ↦ (hmem_Z j e).mpr ⟨he0, he1, hesum.trans (by
    have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    linarith)⟩
  have h0_mem : ∀ j : ℕ, ((0 : ℤ), (0 : ℤ)) ∈ Z j := fun j ↦ (hmem_Z j (0, 0)).mpr (by
    have hv : (!₂[((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)] : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext c; fin_cases c <;> simp
    rw [hv, show rotEquiv α 0 = 0 from by rw [rotEquiv_apply, map_zero],
      mem_scaledRightTriangle_iff]
    exact ⟨le_rfl, le_rfl, by simp only [PiLp.zero_apply, add_zero]; positivity⟩)
  have he_ne0 : e ≠ (0, 0) := fun h ↦ by rw [h] at he_sq; norm_num at he_sq
  have hcard_ge2 : ∀ j : ℕ, 2 ≤ (Z j).card := fun j ↦ by
    have hsub : ({((0 : ℤ), (0 : ℤ)), e} : Finset (ℤ × ℤ)) ⊆ Z j := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact h0_mem j
      · exact he_mem j
    calc 2 = ({((0 : ℤ), (0 : ℤ)), e} : Finset (ℤ × ℤ)).card :=
          (Finset.card_pair he_ne0.symm).symm
      _ ≤ (Z j).card := Finset.card_le_card hsub
  rw [hcard k, hcard (k + 1)]
  refine ⟨by have := hcard_ge2 k; omega, ?_, ?_⟩
  · let dbl : ℤ × ℤ → ℤ × ℤ := fun z ↦ (2 * z.1, 2 * z.2)
    have hdbl_inj : Function.Injective dbl := fun z₁ z₂ h ↦ by
      simp only [dbl, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
    have hsub : (Z k).image dbl ⊆ Z (k + 1) := by
      intro w hw; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      have hzm := (hmem_Z k z).mp hz
      rw [hmem_Z (k + 1), show (!₂[((2 * z.1 : ℤ) : ℝ), ((2 * z.2 : ℤ) : ℝ)] :
        EuclideanSpace ℝ (Fin 2)) = (2 : ℝ) • !₂[(z.1 : ℝ), (z.2 : ℝ)] by
          ext c; fin_cases c <;> simp, rotEquiv_smul]
      refine ⟨mul_nonneg (by norm_num) hzm.1, mul_nonneg (by norm_num) hzm.2.1, ?_⟩
      change 2 * (rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) 0 +
        2 * (rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) 1 ≤ 2 * (2 : ℝ) ^ (k + 1)
      rw [pow_succ']; linarith [hzm.2.2]
    have he_not : e ∉ (Z k).image dbl := by
      intro h; obtain ⟨z, -, hz_eq⟩ := Finset.mem_image.mp h
      have h1 : e.1 = 2 * z.1 := (Prod.mk.inj hz_eq).1.symm
      have h2 : e.2 = 2 * z.2 := (Prod.mk.inj hz_eq).2.symm
      have hint : e.1 ^ 2 + e.2 ^ 2 = 1 := by exact_mod_cast he_sq
      rw [h1, h2] at hint
      have heven : (2 : ℤ) ∣ 1 := ⟨2 * z.1 ^ 2 + 2 * z.2 ^ 2, by linarith⟩
      omega
    have hss : (Z k).image dbl ⊂ Z (k + 1) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ he_not (h ▸ he_mem (k + 1))⟩
    calc (Z k).card = ((Z k).image dbl).card := (Finset.card_image_of_injective _ hdbl_inj).symm
      _ < (Z (k + 1)).card := Finset.card_lt_card hss
  · have hup : (Z (k + 1)).card ≤ 81 * 4 ^ k := by
      let B : ℤ := 2 * (2 : ℤ) ^ (k + 1)
      have hIcc : (Finset.Icc (-B) B).card = 8 * 2 ^ k + 1 := by
        rw [Int.card_Icc]; dsimp [B]; rw [pow_succ']
        have h1 : (2 * (2 * (2 : ℤ) ^ k) + 1 - -(2 * (2 * (2 : ℤ) ^ k))) =
            ((8 * 2 ^ k + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h1, Int.toNat_natCast]
      have hle_side : 8 * 2 ^ k + 1 ≤ 9 * 2 ^ k := by
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num); omega
      calc (Z (k + 1)).card ≤ (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = (8 * 2 ^ k + 1) * (8 * 2 ^ k + 1) := by rw [Finset.card_product, hIcc]
        _ ≤ (9 * 2 ^ k) * (9 * 2 ^ k) := Nat.mul_le_mul hle_side hle_side
        _ = 81 * 4 ^ k := by rw [show 4 ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]; ring
    have hlow : 4 ^ k ≤ 64 * (Z k).card := by
      by_cases hk3 : k < 3
      · have h4 : 4 ^ k ≤ 16 := by interval_cases k <;> norm_num
        have := hcard_ge2 k; omega
      · push Not at hk3
        set m : ℕ := 2 ^ (k - 3); set L : ℝ := Real.sqrt 2 + 1
        have hL_pos : 0 < L := by positivity
        have hL_lt3 : L < 3 := by
          have : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
          dsimp [L]; linarith
        have h8m : (8 * (m : ℝ)) = (2 : ℝ) ^ k := by
          dsimp [m]; norm_cast
          calc 8 * 2 ^ (k - 3) = 2 ^ 3 * 2 ^ (k - 3) := by norm_num
            _ = 2 ^ (3 + (k - 3)) := (pow_add 2 3 (k - 3)).symm
            _ = 2 ^ k := by rw [Nat.add_sub_of_le hk3]
        have hex_box : ∀ p : ℕ × ℕ, ∃ z : ℤ × ℤ, p ∈ Finset.range m ×ˢ Finset.range m →
            z ∈ Z k ∧
              (2 * (p.1 : ℝ)) * L ≤ (rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) 0 ∧
              (rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) 0 ≤ (2 * (p.1 : ℝ) + 1) * L ∧
              (2 * (p.2 : ℝ)) * L ≤ (rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) 1 ∧
              (rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) 1 ≤ (2 * (p.2 : ℝ) + 1) * L := fun p ↦ by
          by_cases hp : p ∈ Finset.range m ×ˢ Finset.range m
          · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
            let v : EuclideanSpace ℝ (Fin 2) := !₂[(2 * (p.1 : ℝ)) * L, (2 * (p.2 : ℝ)) * L]
            obtain ⟨z, ⟨q, ⟨hq0, hq1, hqs⟩, hq_eq⟩⟩ :=
              exists_int_mem_isoscelesRightTriangle_sqrtTwoAddOne
                ((addConstEquiv v).trans (rotEquiv (-α)))
            have hrot_eq : rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)] = q + v := by
              rw [← hq_eq]; change rotEquiv α (rotEquiv (-α) (q + v)) = q + v
              exact (rotEquiv α).apply_symm_apply (q + v)
            have hp1R : (p.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hp.1
            have hp2R : (p.2 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hp.2
            have hcoord0 : (rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) 0 = q 0 + (2 * (p.1 : ℝ)) * L := by
              rw [hrot_eq]; rfl
            have hcoord1 : (rotEquiv α !₂[(z.1 : ℝ), (z.2 : ℝ)]) 1 = q 1 + (2 * (p.2 : ℝ)) * L := by
              rw [hrot_eq]; rfl
            refine ⟨z, fun _ ↦ ⟨(hmem_Z k z).mpr ⟨by rw [hcoord0]; positivity,
              by rw [hcoord1]; positivity, by rw [hcoord0, hcoord1]; nlinarith⟩,
              by rw [hcoord0]; linarith, by rw [hcoord0]; linarith,
              by rw [hcoord1]; linarith, by rw [hcoord1]; linarith⟩⟩
          · exact ⟨(0, 0), fun h ↦ absurd h hp⟩
        choose f hf using hex_box
        have hcard_m : m * m ≤ (Z k).card := by
          have hinj := Finset.card_le_card_of_injOn f (fun p hp ↦ (hf p hp).1)
            (fun p hp q hq hpq ↦ by
              have h0eq : (rotEquiv α !₂[((f p).1 : ℝ), ((f p).2 : ℝ)]) 0 =
                  (rotEquiv α !₂[((f q).1 : ℝ), ((f q).2 : ℝ)]) 0 := by rw [hpq]
              have h1eq : (rotEquiv α !₂[((f p).1 : ℝ), ((f p).2 : ℝ)]) 1 =
                  (rotEquiv α !₂[((f q).1 : ℝ), ((f q).2 : ℝ)]) 1 := by rw [hpq]
              have hp1q1 : p.1 = q.1 := by
                by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · have : (p.1 : ℝ) + 1 ≤ (q.1 : ℝ) := by exact_mod_cast hlt
                  nlinarith [(hf p hp).2.2.1, (hf q hq).2.1]
                · have : (q.1 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast hgt
                  nlinarith [(hf q hq).2.2.1, (hf p hp).2.1]
              have hp2q2 : p.2 = q.2 := by
                by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · have : (p.2 : ℝ) + 1 ≤ (q.2 : ℝ) := by exact_mod_cast hlt
                  nlinarith [(hf p hp).2.2.2.2, (hf q hq).2.2.2.1]
                · have : (q.2 : ℝ) + 1 ≤ (p.2 : ℝ) := by exact_mod_cast hgt
                  nlinarith [(hf q hq).2.2.2.2, (hf p hp).2.2.2.1]
              exact Prod.ext hp1q1 hp2q2)
          simpa [Finset.card_product, Finset.card_range] using hinj
        have h64 : 64 * (m * m) = 4 ^ k := by
          dsimp [m]; rw [← mul_pow, show 2 * 2 = 4 by norm_num,
            show (64 : ℕ) = 4 ^ 3 by norm_num, ← pow_add, Nat.add_sub_of_le hk3]
        nlinarith
    have hnat : (Z (k + 1)).card ≤ 5184 * (Z k).card := by omega
    exact_mod_cast hnat

end Kronecker

end Papers.arxiv_2511_07909
