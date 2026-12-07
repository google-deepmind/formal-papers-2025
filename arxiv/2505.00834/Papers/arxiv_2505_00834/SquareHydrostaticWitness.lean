/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. K. Cocke, A. Akerson, S. F. Gorske, K.
   T. Faber, K. Bhattacharya, "On recovering intragranular strain fields from grain-averaged
   strains obtained by high-energy X-ray diffraction microscopy", arXiv:2505.00834 (v1),
   https://arxiv.org/abs/2505.00834. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00834.ZeroOrInfinite

import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hydrostatic Existence Counterexample on the Unit Square

Constructs an explicit bounded connected Lipschitz domain `unitSquare2 = (-1, 1)² ⊆ ℝ²` and an
admissible traction `t ∈ 𝒯_F` (with zero traction on the lateral edges `x₀ = ±1`, nonzero axial
load `F = 4/5`, and tangential shear traction `t₀(x₀, ±1) = (2F / I_xx) x₀` on the top and bottom
edges `x₁ = ±1`) for a homogeneous isotropic single-grain body (`Y = 1 > 0`, `ν = 1/4 > 0`) whose
elastic solution `u = 𝒮(t)` satisfies `ℒ(t) 0 = I` (nonzero hydrostatic grain-averaged strain).

This witnesses **Erratum 4**: the unqualified non-existence sentence at
`hedm_strain_recovery.tex:120` fails when `(zTop - zBot) * F = (2 λ + Y / (1 + ν)) ε` and
transverse shear end tractions are permitted on `∂_t Ω`, confirming the necessity of the extra
hypotheses in `not_exists_isotropic_hydrostatic_of_ne`,
`not_exists_isotropic_hydrostatic_zero_force`, and
`not_exists_isotropic_hydrostatic_of_zero_transverse`.

## Main declarations

* `Papers.arxiv_2505_00834.unitSquare2`, `isBoundedLipschitzDomain_unitSquare2`,
  `erratum_hydrostatic_compatible_existence_witness`.

## Source correspondence

* Section 2 (`hedm_strain_recovery.tex:120`): counterexample witness
  `erratum_hydrostatic_compatible_existence_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_00834

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

/-! ### 1. Open Unit Square `(-1, 1)²` and Bounded Lipschitz Regularity -/

section UnitSquareGeometry

/-- The open unit square `(-1, 1)² ⊆ ℝ²`. -/
def unitSquare2 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | |x 0| < 1 ∧ |x 1| < 1}
  is_open' :=
    (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
        continuous_const).inter
      (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
        continuous_const)

/-- Membership characterization for `unitSquare2`. -/
theorem mem_unitSquare2 {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) ↔ |x 0| < 1 ∧ |x 1| < 1 := by rfl

/-- The open unit square `unitSquare2` is connected. -/
theorem isConnected_unitSquare2 :
    IsConnected (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hconv : Convex ℝ (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx y hy a b ha hb hab
    rw [mem_unitSquare2] at hx hy ⊢
    have hcoord (i : Fin 2) : |(a • x + b • y) i| < 1 := by
      have hi_x : |x i| < 1 := by
        fin_cases i
        · exact hx.1
        · exact hx.2
      have hi_y : |y i| < 1 := by
        fin_cases i
        · exact hy.1
        · exact hy.2
      change |a * x i + b * y i| < 1
      have htri : |a * x i + b * y i| ≤ a * |x i| + b * |y i| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      rcases lt_or_eq_of_le ha with ha_pos | rfl
      · have h1 : a * |x i| < a * 1 := mul_lt_mul_of_pos_left hi_x ha_pos
        have h2 : b * |y i| ≤ b * 1 := mul_le_mul_of_nonneg_left hi_y.le hb
        linarith
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hi_y
    exact ⟨hcoord 0, hcoord 1⟩
  exact hconv.isConnected ⟨0, by rw [mem_unitSquare2]; norm_num⟩

/-- The open unit square `unitSquare2` is bounded. -/
theorem isBounded_unitSquare2 :
    Bornology.IsBounded (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset fun x hx ↦ ?_
  rw [mem_unitSquare2] at hx
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg x) (by norm_num),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  have h0 : |x 0| ^ 2 < 1 := by nlinarith [abs_nonneg (x 0), hx.1]
  have h1 : |x 1| ^ 2 < 1 := by nlinarith [abs_nonneg (x 1), hx.2]
  linarith

/-- Closure of `unitSquare2` is `[-1, 1]²`. -/
theorem closure_unitSquare2 :
    closure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) = {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
  apply Subset.antisymm
  · refine closure_minimal (fun x hx ↦ ?_) ?_
    · rw [mem_unitSquare2] at hx; exact ⟨hx.1.le, hx.2.le⟩
    · exact (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
          continuous_const).inter
        (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
          continuous_const)
  · intro x hx
    rw [mem_ofPred_eq] at hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2) (ε / (2 * (‖x‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    refine ⟨(1 - t) • x, ?_, ?_⟩
    · rw [mem_unitSquare2]
      have h1mt_nn : 0 ≤ 1 - t := by linarith
      have h1mt_lt : 1 - t < 1 := by linarith
      constructor
      · change |(1 - t) * x 0| < 1
        rw [abs_mul, abs_of_nonneg h1mt_nn]
        exact (mul_le_of_le_one_right h1mt_nn hx.1).trans_lt h1mt_lt
      · change |(1 - t) * x 1| < 1
        rw [abs_mul, abs_of_nonneg h1mt_nn]
        exact (mul_le_of_le_one_right h1mt_nn hx.2).trans_lt h1mt_lt
    · rw [dist_eq_norm, show x - (1 - t) • x = t • x by rw [sub_smul, one_smul]; abel,
        norm_smul, Real.norm_of_nonneg ht_pos.le]
      have ht_le_eps : t ≤ ε / (2 * (‖x‖ + 1)) := min_le_right _ _
      calc t * ‖x‖ ≤ (ε / (2 * (‖x‖ + 1))) * ‖x‖ :=
            mul_le_mul_of_nonneg_right ht_le_eps (norm_nonneg x)
        _ < (ε / (2 * (‖x‖ + 1))) * (‖x‖ + 1) :=
            mul_lt_mul_of_pos_left (lt_add_one ‖x‖) (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε

/-- Frontier of `unitSquare2` is the union of the four edges of `[-1, 1]²`. -/
theorem frontier_unitSquare2 :
    frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ (|x 0| = 1 ∨ |x 1| = 1)} := by
  change closure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) \
      interior (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) = _
  rw [unitSquare2.isOpen.interior_eq, closure_unitSquare2]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq]
  rw [mem_unitSquare2]
  constructor
  · rintro ⟨⟨h0, h1⟩, hnot⟩
    rw [not_and, not_lt] at hnot
    refine ⟨h0, h1, ?_⟩
    rcases lt_or_eq_of_le h0 with h0lt | h0eq
    · exact Or.inr (le_antisymm h1 (hnot h0lt))
    · exact Or.inl h0eq
  · rintro ⟨h0, h1, heq⟩
    refine ⟨⟨h0, h1⟩, fun ⟨h0lt, h1lt⟩ ↦ ?_⟩
    rcases heq with h0eq | h1eq <;> linarith

private def squareRot (s0 s1 : ℝ) (hs0 : s0 ^ 2 = 1) (hs1 : s1 ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : 2 * c ^ 2 = 1 := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt (by norm_num), mul_inv_cancel₀ (by norm_num)]
  { toFun := fun u ↦ WithLp.toLp 2 ![c * (s0 * u 0 - s1 * u 1), -c * (s0 * u 0 + s1 * u 1)]
    invFun := fun y ↦ WithLp.toLp 2 ![s0 * c * (y 0 - y 1), -s1 * c * (y 0 + y 1)]
    map_add' := fun u v ↦ by
      ext i
      rcases eq_or_ne i 0 with rfl | hi
      · change c * (s0 * (u + v) 0 - s1 * (u + v) 1) =
          c * (s0 * u 0 - s1 * u 1) + c * (s0 * v 0 - s1 * v 1)
        simp only [PiLp.add_apply]; ring
      · have hi1 : i = 1 := by omega
        subst hi1
        change -c * (s0 * (u + v) 0 + s1 * (u + v) 1) =
          -c * (s0 * u 0 + s1 * u 1) + -c * (s0 * v 0 + s1 * v 1)
        simp only [PiLp.add_apply]; ring
    map_smul' := fun r u ↦ by
      ext i
      rcases eq_or_ne i 0 with rfl | hi
      · change c * (s0 * (r • u) 0 - s1 * (r • u) 1) = r * (c * (s0 * u 0 - s1 * u 1))
        simp only [PiLp.smul_apply, smul_eq_mul]; ring
      · have hi1 : i = 1 := by omega
        subst hi1
        change -c * (s0 * (r • u) 0 + s1 * (r • u) 1) = r * (-c * (s0 * u 0 + s1 * u 1))
        simp only [PiLp.smul_apply, smul_eq_mul]; ring
    left_inv := fun u ↦ by
      ext i
      rcases eq_or_ne i 0 with rfl | hi
      · change s0 * c * (c * (s0 * u 0 - s1 * u 1) - -c * (s0 * u 0 + s1 * u 1)) = u 0
        have h : s0 * c * (c * (s0 * u 0 - s1 * u 1) - -c * (s0 * u 0 + s1 * u 1)) =
            (2 * c ^ 2) * (s0 ^ 2) * u 0 := by ring
        rw [h, hc2, hs0, one_mul, one_mul]
      · have hi1 : i = 1 := by omega
        subst hi1
        change -s1 * c * (c * (s0 * u 0 - s1 * u 1) + -c * (s0 * u 0 + s1 * u 1)) = u 1
        have h : -s1 * c * (c * (s0 * u 0 - s1 * u 1) + -c * (s0 * u 0 + s1 * u 1)) =
            (2 * c ^ 2) * (s1 ^ 2) * u 1 := by ring
        rw [h, hc2, hs1, one_mul, one_mul]
    right_inv := fun y ↦ by
      ext i
      rcases eq_or_ne i 0 with rfl | hi
      · change c * (s0 * (s0 * c * (y 0 - y 1)) - s1 * (-s1 * c * (y 0 + y 1))) = y 0
        have h : c * (s0 * (s0 * c * (y 0 - y 1)) - s1 * (-s1 * c * (y 0 + y 1))) =
            c ^ 2 * (s0 ^ 2 + s1 ^ 2) * y 0 + c ^ 2 * (s1 ^ 2 - s0 ^ 2) * y 1 := by ring
        rw [h, hs0, hs1, show c ^ 2 * (1 + 1) = 2 * c ^ 2 by ring, hc2]; ring
      · have hi1 : i = 1 := by omega
        subst hi1
        change -c * (s0 * (s0 * c * (y 0 - y 1)) + s1 * (-s1 * c * (y 0 + y 1))) = y 1
        have h : -c * (s0 * (s0 * c * (y 0 - y 1)) + s1 * (-s1 * c * (y 0 + y 1))) =
            c ^ 2 * (s1 ^ 2 - s0 ^ 2) * y 0 + c ^ 2 * (s0 ^ 2 + s1 ^ 2) * y 1 := by ring
        rw [h, hs0, hs1, show c ^ 2 * (1 + 1) = 2 * c ^ 2 by ring, hc2]; ring
    norm_map' := fun u ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (c * (s0 * u 0 - s1 * u 1)) ^ 2 + (-c * (s0 * u 0 + s1 * u 1)) ^ 2 =
        u 0 ^ 2 + u 1 ^ 2
      have h : (c * (s0 * u 0 - s1 * u 1)) ^ 2 + (-c * (s0 * u 0 + s1 * u 1)) ^ 2 =
          (2 * c ^ 2) * (s0 ^ 2 * u 0 ^ 2 + s1 ^ 2 * u 1 ^ 2) := by ring
      rw [h, hc2, hs0, hs1]; ring }

private lemma squareRot_symm_apply (s0 s1 : ℝ) (hs0 : s0 ^ 2 = 1) (hs1 : s1 ^ 2 = 1)
    (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (squareRot s0 s1 hs0 hs1).symm y i =
      if i = 0 then s0 * (Real.sqrt 2)⁻¹ * (y 0 - y 1)
      else -s1 * (Real.sqrt 2)⁻¹ * (y 0 + y 1) := by
  rcases eq_or_ne i 0 with rfl | hi
  · rfl
  · have hi1 : i = 1 := by omega
    subst hi1; rfl

/-- The open unit square `(-1, 1)²` is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_unitSquare2 :
    IsBoundedLipschitzDomain (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine isBoundedLipschitzDomain_iff.mpr ⟨isBounded_unitSquare2, 1 / 12, 1,
    hasLipschitzBoundary_iff.mpr ⟨by norm_num, by norm_num, by norm_num, unitSquare2.isOpen, ?_⟩⟩
  intro z hz
  rw [frontier_unitSquare2, mem_ofPred_eq] at hz
  rcases hz with ⟨hz0_le, hz1_le, hz_eq⟩
  let s0 : ℝ := if 0 ≤ z 0 then 1 else -1
  let s1 : ℝ := if 0 ≤ z 1 then 1 else -1
  have hs0_sq : s0 ^ 2 = 1 := by dsimp only [s0]; split_ifs <;> norm_num
  have hs1_sq : s1 ^ 2 = 1 := by dsimp only [s1]; split_ifs <;> norm_num
  have hs0_z : s0 * z 0 = |z 0| := by
    dsimp only [s0]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  have hs1_z : s1 * z 1 = |z 1| := by
    dsimp only [s1]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  let C : BoundaryGraphChart 2 :=
    { center := z
      rotation := squareRot s0 s1 hs0_sq hs1_sq
      profile := fun y' ↦
        max (y' 0 + Real.sqrt 2 * (|z 0| - 1)) (-y' 0 + Real.sqrt 2 * (|z 1| - 1)) }
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hprof0 : C.profile 0 = 0 := by
    dsimp only [C]
    simp only [PiLp.zero_apply, zero_add, neg_zero]
    rcases hz_eq with h0 | h1
    · rw [h0, sub_self, mul_zero]
      exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hsqrt2_pos.le (by linarith))
    · rw [h1, sub_self, mul_zero]
      exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hsqrt2_pos.le (by linarith))
  have hlip : ∀ a b : EuclideanSpace ℝ (Fin 1), |C.profile a - C.profile b| ≤ 1 * ‖a - b‖ := by
    intro a b
    dsimp only [C]
    have hnorm : |a 0 - b 0| = ‖a - b‖ := by
      have hsq : ‖a - b‖ ^ 2 = (a 0 - b 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, sq_abs]
      exact (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by rw [sq_abs, hsq])
    rw [one_mul, ← hnorm]
    have hmax_le (p₁ q₁ p₂ q₂ : ℝ) : |max p₁ q₁ - max p₂ q₂| ≤ max |p₁ - p₂| |q₁ - q₂| := by
      have h₁ : p₁ - p₂ ≤ max |p₁ - p₂| |q₁ - q₂| := (le_abs_self _).trans (le_max_left _ _)
      have h₂ : q₁ - q₂ ≤ max |p₁ - p₂| |q₁ - q₂| := (le_abs_self _).trans (le_max_right _ _)
      have h₃ : p₂ - p₁ ≤ max |p₁ - p₂| |q₁ - q₂| :=
        (le_abs_self _).trans (by rw [abs_sub_comm]; exact le_max_left _ _)
      have h₄ : q₂ - q₁ ≤ max |p₁ - p₂| |q₁ - q₂| :=
        (le_abs_self _).trans (by rw [abs_sub_comm]; exact le_max_right _ _)
      have hp₂ : p₂ ≤ max p₂ q₂ := le_max_left _ _
      have hq₂ : q₂ ≤ max p₂ q₂ := le_max_right _ _
      have hp₁ : p₁ ≤ max p₁ q₁ := le_max_left _ _
      have hq₁ : q₁ ≤ max p₁ q₁ := le_max_right _ _
      rw [abs_sub_le_iff]
      exact ⟨sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith)),
        sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))⟩
    refine (hmax_le _ _ _ _).trans (max_le ?_ ?_)
    · rw [show (a 0 + Real.sqrt 2 * (|z 0| - 1)) - (b 0 + Real.sqrt 2 * (|z 0| - 1)) =
          a 0 - b 0 by ring]
    · rw [show (-a 0 + Real.sqrt 2 * (|z 1| - 1)) - (-b 0 + Real.sqrt 2 * (|z 1| - 1)) =
          -(a 0 - b 0) by ring, abs_neg]
  have hy_tan (y : EuclideanSpace ℝ (Fin 2)) : (tangentialCoord y) 0 = y 0 := by
    rw [tangentialCoord_apply]; rfl
  have hy_vert (y : EuclideanSpace ℝ (Fin 2)) : verticalCoord y = y 1 := by
    rw [verticalCoord_apply_of_pos (n := 2) (by norm_num)]; rfl
  have hfrom0 (y : EuclideanSpace ℝ (Fin 2)) :
      C.fromCoord y 0 - z 0 = s0 * (Real.sqrt 2)⁻¹ * (y 0 - y 1) := by
    rw [BoundaryGraphChart.fromCoord_apply]
    dsimp only [C]
    rw [PiLp.add_apply, squareRot_symm_apply]
    simp only [↓reduceIte]
    ring
  have hfrom1 (y : EuclideanSpace ℝ (Fin 2)) :
      C.fromCoord y 1 - z 1 = -s1 * (Real.sqrt 2)⁻¹ * (y 0 + y 1) := by
    rw [BoundaryGraphChart.fromCoord_apply]
    dsimp only [C]
    rw [PiLp.add_apply, squareRot_symm_apply]
    simp only [Fin.reduceEq, ↓reduceIte]
    ring
  have hcoord_lt {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ boundaryCylinder 2 (1 / 12) 1) :
      |C.fromCoord y 0 - z 0| < 1 / 2 ∧ |C.fromCoord y 1 - z 1| < 1 / 2 := by
    rw [mem_boundaryCylinder] at hy
    have hy0_norm : |y 0| = ‖tangentialCoord y‖ := by
      have hsq : ‖tangentialCoord y‖ ^ 2 = (y 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, sq_abs]
      exact (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by rw [sq_abs, hsq])
    have hy0 : |y 0| < 1 / 12 := hy0_norm.symm ▸ hy.1
    have hy1 : |y 1| < 1 / 3 := by
      have hv : |y 1| < (2 * 1 + 2) * (1 / 12) := by simpa [hy_vert] using hy.2
      linarith
    have hc_le : (Real.sqrt 2)⁻¹ ≤ 1 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact inv_le_one_of_one_le₀ h1
    have hc_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr hsqrt2_pos
    have hs0_abs : |s0| = 1 := by dsimp only [s0]; split_ifs <;> norm_num
    have hs1_abs : |s1| = 1 := by dsimp only [s1]; split_ifs <;> norm_num
    constructor
    · rw [hfrom0 y, abs_mul, abs_mul, hs0_abs, one_mul, abs_of_pos hc_pos]
      calc (Real.sqrt 2)⁻¹ * |y 0 - y 1| ≤ 1 * (|y 0| + |y 1|) :=
            mul_le_mul hc_le (abs_sub _ _) (abs_nonneg _) zero_le_one
        _ < 1 / 2 := by linarith
    · rw [hfrom1 y, abs_mul, abs_mul, abs_neg, hs1_abs, one_mul, abs_of_pos hc_pos]
      calc (Real.sqrt 2)⁻¹ * |y 0 + y 1| ≤ 1 * (|y 0| + |y 1|) :=
            mul_le_mul hc_le (abs_add_le _ _) (abs_nonneg _) zero_le_one
        _ < 1 / 2 := by linarith
  have hrel (y : EuclideanSpace ℝ (Fin 2)) :
      s0 * (C.fromCoord y 0 - z 0) = (Real.sqrt 2)⁻¹ * (y 0 - y 1) ∧
      s1 * (C.fromCoord y 1 - z 1) = (Real.sqrt 2)⁻¹ * (-y 0 - y 1) := by
    constructor
    · rw [hfrom0 y, show s0 * (s0 * (Real.sqrt 2)⁻¹ * (y 0 - y 1)) =
          s0 ^ 2 * (Real.sqrt 2)⁻¹ * (y 0 - y 1) by ring, hs0_sq, one_mul]
    · rw [hfrom1 y, show s1 * (-s1 * (Real.sqrt 2)⁻¹ * (y 0 + y 1)) =
          s1 ^ 2 * ((Real.sqrt 2)⁻¹ * (-y 0 - y 1)) by ring, hs1_sq, one_mul]
  have hcoord_abs_lt {w v s : ℝ} (hs : s ^ 2 = 1) (hsz : s * w = |w|) (huv : |v - w| < 1 / 2) :
      (|v| < 1 ↔ s * (v - w) + |w| < 1) ∧ (|v| ≤ 1 ↔ s * (v - w) + |w| ≤ 1) := by
    have hprod : s * v = s * (v - w) + |w| := by rw [← hsz]; ring
    have hlow : -1 < s * v := by
      have h1 : -(1 / 2 : ℝ) < s * (v - w) := by
        have habs : |s * (v - w)| < 1 / 2 := by
          rw [abs_mul, show |s| = 1 from (sq_eq_one_iff.mp hs).elim (by rintro rfl; norm_num)
            (by rintro rfl; norm_num), one_mul]; exact huv
        exact (abs_lt.mp habs).1
      linarith [abs_nonneg w]
    have habs_sv : |v| = |s * v| := by
      rw [abs_mul, show |s| = 1 from (sq_eq_one_iff.mp hs).elim (by rintro rfl; norm_num)
        (by rintro rfl; norm_num), one_mul]
    rw [habs_sv, ← hprod]
    constructor
    · exact ⟨fun h ↦ (abs_lt.mp h).2, fun h ↦ abs_lt.mpr ⟨hlow, h⟩⟩
    · exact ⟨fun h ↦ (abs_le.mp h).2, fun h ↦ abs_le.mpr ⟨hlow.le, h⟩⟩
  refine ⟨C, rfl, hprof0, hlip, (BoundaryGraphChart.matchesCylinder_iff).mpr ⟨?_, ?_⟩⟩
  · ext y
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
    refine ⟨fun ⟨hxΩ, hy⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hprof⟩ ↦ ⟨?_, hy⟩⟩
    · have h0 := ((hcoord_abs_lt hs0_sq hs0_z (hcoord_lt hy).1).1.mp (mem_unitSquare2.mp hxΩ).1)
      have h1 := ((hcoord_abs_lt hs1_sq hs1_z (hcoord_lt hy).2).1.mp (mem_unitSquare2.mp hxΩ).2)
      rw [(hrel y).1] at h0; rw [(hrel y).2] at h1
      have h0' : y 0 + Real.sqrt 2 * (|z 0| - 1) < y 1 := by
        have hmul := mul_lt_mul_of_pos_left h0 hsqrt2_pos
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hsqrt2_pos.ne', one_mul, mul_one] at hmul
        linarith
      have h1' : -y 0 + Real.sqrt 2 * (|z 1| - 1) < y 1 := by
        have hmul := mul_lt_mul_of_pos_left h1 hsqrt2_pos
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hsqrt2_pos.ne', one_mul, mul_one] at hmul
        linarith
      dsimp only [C]
      rw [hy_tan, hy_vert, max_lt_iff]
      exact ⟨h0', h1'⟩
    · dsimp only [C] at hprof
      rw [hy_tan, hy_vert, max_lt_iff] at hprof
      have h0' : (Real.sqrt 2)⁻¹ * (y 0 - y 1) + |z 0| < 1 := by
        have hmul := mul_lt_mul_of_pos_left hprof.1 (inv_pos.mpr hsqrt2_pos)
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hsqrt2_pos.ne', one_mul] at hmul
        linarith
      have h1' : (Real.sqrt 2)⁻¹ * (-y 0 - y 1) + |z 1| < 1 := by
        have hmul := mul_lt_mul_of_pos_left hprof.2 (inv_pos.mpr hsqrt2_pos)
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hsqrt2_pos.ne', one_mul] at hmul
        linarith
      rw [← (hrel y).1] at h0'; rw [← (hrel y).2] at h1'
      exact mem_unitSquare2.mpr ⟨(hcoord_abs_lt hs0_sq hs0_z (hcoord_lt hy).1).1.mpr h0',
        (hcoord_abs_lt hs1_sq hs1_z (hcoord_lt hy).2).1.mpr h1'⟩
  · ext y
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, frontier_unitSquare2]
    refine ⟨fun ⟨hxf, hy⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hprof⟩ ↦ ⟨?_, hy⟩⟩
    · have h0 := ((hcoord_abs_lt hs0_sq hs0_z (hcoord_lt hy).1).2.mp hxf.1)
      have h1 := ((hcoord_abs_lt hs1_sq hs1_z (hcoord_lt hy).2).2.mp hxf.2.1)
      rw [(hrel y).1] at h0; rw [(hrel y).2] at h1
      have h0le : y 0 + Real.sqrt 2 * (|z 0| - 1) ≤ y 1 := by
        have hmul := mul_le_mul_of_nonneg_left h0 hsqrt2_pos.le
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hsqrt2_pos.ne', one_mul, mul_one] at hmul
        linarith
      have h1le : -y 0 + Real.sqrt 2 * (|z 1| - 1) ≤ y 1 := by
        have hmul := mul_le_mul_of_nonneg_left h1 hsqrt2_pos.le
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hsqrt2_pos.ne', one_mul, mul_one] at hmul
        linarith
      have hmax_le : max (y 0 + Real.sqrt 2 * (|z 0| - 1)) (-y 0 + Real.sqrt 2 * (|z 1| - 1)) ≤
          y 1 := max_le h0le h1le
      have hmax_ge : y 1 ≤
          max (y 0 + Real.sqrt 2 * (|z 0| - 1)) (-y 0 + Real.sqrt 2 * (|z 1| - 1)) := by
        rcases hxf.2.2 with heq0 | heq1
        · have h0lt :=
            (hcoord_abs_lt hs0_sq hs0_z (hcoord_lt hy).1).1.not.mp (by rw [heq0]; norm_num)
          rw [(hrel y).1] at h0lt
          have hmul := mul_le_mul_of_nonneg_left (not_lt.mp h0lt) hsqrt2_pos.le
          rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hsqrt2_pos.ne', one_mul, mul_one] at hmul
          exact (by linarith : y 1 ≤ y 0 + Real.sqrt 2 * (|z 0| - 1)).trans (le_max_left _ _)
        · have h1lt :=
            (hcoord_abs_lt hs1_sq hs1_z (hcoord_lt hy).2).1.not.mp (by rw [heq1]; norm_num)
          rw [(hrel y).2] at h1lt
          have hmul := mul_le_mul_of_nonneg_left (not_lt.mp h1lt) hsqrt2_pos.le
          rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hsqrt2_pos.ne', one_mul, mul_one] at hmul
          exact (by linarith : y 1 ≤ -y 0 + Real.sqrt 2 * (|z 1| - 1)).trans (le_max_right _ _)
      dsimp only [C]
      rw [hy_vert, hy_tan]
      exact le_antisymm hmax_ge hmax_le
    · dsimp only [C] at hprof
      rw [hy_vert, hy_tan] at hprof
      have h0le : y 0 + Real.sqrt 2 * (|z 0| - 1) ≤ y 1 := hprof ▸ le_max_left _ _
      have h1le : -y 0 + Real.sqrt 2 * (|z 1| - 1) ≤ y 1 := hprof ▸ le_max_right _ _
      have h0' : (Real.sqrt 2)⁻¹ * (y 0 - y 1) + |z 0| ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left h0le (inv_pos.mpr hsqrt2_pos).le
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hsqrt2_pos.ne', one_mul] at hmul
        linarith
      have h1' : (Real.sqrt 2)⁻¹ * (-y 0 - y 1) + |z 1| ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left h1le (inv_pos.mpr hsqrt2_pos).le
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hsqrt2_pos.ne', one_mul] at hmul
        linarith
      rw [← (hrel y).1] at h0'; rw [← (hrel y).2] at h1'
      refine ⟨(hcoord_abs_lt hs0_sq hs0_z (hcoord_lt hy).1).2.mpr h0',
        (hcoord_abs_lt hs1_sq hs1_z (hcoord_lt hy).2).2.mpr h1', ?_⟩
      rcases max_choice (y 0 + Real.sqrt 2 * (|z 0| - 1))
          (-y 0 + Real.sqrt 2 * (|z 1| - 1)) with hL | hR
      · rw [hL] at hprof
        have h0_eq : (Real.sqrt 2)⁻¹ * (y 0 - y 1) + |z 0| = 1 := by
          have hmul := congrArg (fun t : ℝ ↦ (Real.sqrt 2)⁻¹ * t) hprof
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hsqrt2_pos.ne', one_mul] at hmul
          linarith
        rw [← (hrel y).1] at h0_eq
        exact Or.inl (le_antisymm ((hcoord_abs_lt hs0_sq hs0_z (hcoord_lt hy).1).2.mpr h0_eq.le)
          (not_lt.mp ((hcoord_abs_lt hs0_sq hs0_z (hcoord_lt hy).1).1.not.mpr (by linarith))))
      · rw [hR] at hprof
        have h1_eq : (Real.sqrt 2)⁻¹ * (-y 0 - y 1) + |z 1| = 1 := by
          have hmul := congrArg (fun t : ℝ ↦ (Real.sqrt 2)⁻¹ * t) hprof
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hsqrt2_pos.ne', one_mul] at hmul
          linarith
        rw [← (hrel y).2] at h1_eq
        exact Or.inr (le_antisymm ((hcoord_abs_lt hs1_sq hs1_z (hcoord_lt hy).2).2.mpr h1_eq.le)
          (not_lt.mp ((hcoord_abs_lt hs1_sq hs1_z (hcoord_lt hy).2).1.not.mpr (by linarith))))

end UnitSquareGeometry

/-! ### 2. Symmetries of Surface Integrals and Positivity on Top/Bottom Edges -/

section SquareSurfaceIntegrals

private def flipX0 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![-x 0, x 1]
  invFun x := WithLp.toLp 2 ![-x 0, x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [PiLp.add_apply]; ring
  map_smul' r x := by ext i; fin_cases i <;> simp [PiLp.smul_apply]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]

private def flipX1 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0, -x 1]
  invFun x := WithLp.toLp 2 ![x 0, -x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [PiLp.add_apply]; ring
  map_smul' r x := by ext i; fin_cases i <;> simp [PiLp.smul_apply]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]

private def swapX01 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 1, x 0]
  invFun x := WithLp.toLp 2 ![x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp [PiLp.add_apply]
  map_smul' r x := by ext i; fin_cases i <;> simp [PiLp.smul_apply]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, add_comm]

private lemma measurePreserving_isometry_frontier
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (he_fr : e '' frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) =
      frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) :
    MeasurePreserving e (euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))))
      (euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hmp : MeasurePreserving e (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
      (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) :=
    e.measurePreserving_euclideanHausdorffMeasure 1
  have hpre : e ⁻¹' frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) =
      frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) := by
    calc e ⁻¹' frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))
        = e ⁻¹' (e '' frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) :=
          congrArg (e ⁻¹' ·) he_fr.symm
      _ = frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) :=
          Set.preimage_image_eq _ e.injective
  rw [euclideanSurfaceMeasure_def]
  refine ⟨e.continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply e.continuous.measurable hs,
    Measure.restrict_apply' isClosed_frontier.measurableSet,
    Measure.restrict_apply' isClosed_frontier.measurableSet,
    ← hmp.measure_preimage (hs.inter isClosed_frontier.measurableSet).nullMeasurableSet,
    Set.preimage_inter, hpre]

private lemma squareSurface_map_set
    {e : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)}
    (he_fr : e '' frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) =
      frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hS : MeasurableSet S) :
    euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) (e '' S) =
      euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) S := by
  have hsymm_fr : e.symm '' frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) =
      frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      rw [← he_fr] at hy
      obtain ⟨w, hw, hw_eq⟩ := hy
      simpa [← hw_eq] using hw
    · intro hx
      exact ⟨e x, he_fr ▸ ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  have hmp := measurePreserving_isometry_frontier e.symm hsymm_fr
  rw [Set.image_eq_preimage_of_inverse e.symm_apply_apply e.apply_symm_apply]
  exact hmp.measure_preimage hS.nullMeasurableSet

private lemma flipX0_frontier :
    (flipX0 : EuclideanSpace ℝ (Fin 2) → _) ''
        frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) =
      frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x; simp only [mem_image, frontier_unitSquare2, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨hy0, hy1, hy_eq⟩, rfl⟩
    have hx0 : |(flipX0 y) 0| = |y 0| := by simp [flipX0]
    have hx1 : |(flipX0 y) 1| = |y 1| := by simp [flipX0]
    rw [hx0, hx1]; exact ⟨hy0, hy1, hy_eq⟩
  · intro hx
    refine ⟨flipX0 x, ?_, flipX0.left_inv x⟩
    have hx0 : |(flipX0 x) 0| = |x 0| := by simp [flipX0]
    have hx1 : |(flipX0 x) 1| = |x 1| := by simp [flipX0]
    rw [hx0, hx1]; exact ⟨hx.1, hx.2.1, hx.2.2⟩

private lemma flipX1_frontier :
    (flipX1 : EuclideanSpace ℝ (Fin 2) → _) ''
        frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) =
      frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x; simp only [mem_image, frontier_unitSquare2, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨hy0, hy1, hy_eq⟩, rfl⟩
    have hx0 : |(flipX1 y) 0| = |y 0| := by simp [flipX1]
    have hx1 : |(flipX1 y) 1| = |y 1| := by simp [flipX1]
    rw [hx0, hx1]; exact ⟨hy0, hy1, hy_eq⟩
  · intro hx
    refine ⟨flipX1 x, ?_, flipX1.left_inv x⟩
    have hx0 : |(flipX1 x) 0| = |x 0| := by simp [flipX1]
    have hx1 : |(flipX1 x) 1| = |x 1| := by simp [flipX1]
    rw [hx0, hx1]; exact ⟨hx.1, hx.2.1, hx.2.2⟩

private lemma swapX01_frontier :
    (swapX01 : EuclideanSpace ℝ (Fin 2) → _) ''
        frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) =
      frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x; simp only [mem_image, frontier_unitSquare2, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨hy0, hy1, hy_eq⟩, rfl⟩
    have hx0 : |(swapX01 y) 0| = |y 1| := by simp [swapX01]
    have hx1 : |(swapX01 y) 1| = |y 0| := by simp [swapX01]
    rw [hx0, hx1]; exact ⟨hy1, hy0, hy_eq.symm⟩
  · intro hx
    refine ⟨swapX01 x, ?_, swapX01.left_inv x⟩
    have hx0 : |(swapX01 x) 0| = |x 1| := by simp [swapX01]
    have hx1 : |(swapX01 x) 1| = |x 0| := by simp [swapX01]
    rw [hx0, hx1]; exact ⟨hx.2.1, hx.1, hx.2.2.symm⟩

private lemma integral_flipX0_odd {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : MeasurableSet Γ) (hflip : flipX0.toIsometryEquiv '' Γ = Γ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hodd : ∀ x, f (flipX0 x) = -f x) :
    ∫ x in Γ, f x ∂(euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) =
      0 := by
  have hmp_base := measurePreserving_isometry_frontier flipX0.toIsometryEquiv flipX0_frontier
  have hpre : flipX0.toIsometryEquiv ⁻¹' Γ = Γ := by
    calc flipX0.toIsometryEquiv ⁻¹' Γ
        = flipX0.toIsometryEquiv ⁻¹' (flipX0.toIsometryEquiv '' Γ) := by rw [hflip]
      _ = Γ := Set.preimage_image_eq _ flipX0.toIsometryEquiv.injective
  let Φ : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    flipX0.toIsometryEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving Φ
      ((euclideanSurfaceMeasure (unitSquare2 : Set _)).restrict Γ)
      ((euclideanSurfaceMeasure (unitSquare2 : Set _)).restrict Γ) := by
    refine ⟨Φ.measurable, Measure.ext fun s hs ↦ ?_⟩
    change Measure.map flipX0.toIsometryEquiv
        ((euclideanSurfaceMeasure (unitSquare2 : Set _)).restrict Γ) s = _
    rw [Measure.map_apply flipX0.toIsometryEquiv.continuous.measurable hs,
      Measure.restrict_apply' hΓ, Measure.restrict_apply' hΓ,
      ← hmp_base.measure_preimage (hs.inter hΓ).nullMeasurableSet,
      Set.preimage_inter, hpre]
  have hodd' : ∀ x, f (Φ x) = -f x := hodd
  have heq : ∫ x in Γ, f (Φ x)
      ∂(euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) =
      ∫ x in Γ, f x ∂(euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    hmp.integral_comp' f
  simp_rw [hodd', integral_neg] at heq
  linarith

end SquareSurfaceIntegrals

/-! ### 3. Erratum 4 Witness: Hydrostatic Existence Under Transverse End Shear -/

section HydrostaticWitness

private lemma crystalAxisStiffness_eq_walpole_lame_sq {d : ℕ} (Y ν : ℝ) :
    crystalAxisStiffness (d := d) Y ν 0 =
      ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) • Elasticity.outerProd 1 1 +
        (Y / (1 + ν)) • Elasticity.symmIdentity := by
  funext i j k l
  simp only [crystalAxisStiffness_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Elasticity.outerProd_apply, Elasticity.symmIdentity_apply, zero_mul, add_zero,
    div_eq_mul_inv, mul_inv]
  ring

private lemma frobenius_one_left_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ⟪(1 : Matrix (Fin d) (Fin d) ℝ), A⟫_ℝ = A.trace := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma mat_inner_smul_right_sq {ι : Type*} [Fintype ι] (r : ℝ) (A B : Matrix ι ι ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]

private lemma quad_crystalAxis_iso_sq {d : ℕ} (Y ν : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      crystalAxisStiffness Y ν 0 i j k l * A i j * B k l =
      ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) * A.trace * B.trace +
        (Y / (1 + ν)) * ⟪A, Matrix.infinitesimalStrain B⟫_ℝ := by
  have h1 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        crystalAxisStiffness Y ν 0 i j k l * A i j * B k l =
      ⟪A, Elasticity.applyMatrix (crystalAxisStiffness (d := d) Y ν 0) B⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Elasticity.applyMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h1, crystalAxisStiffness_eq_walpole_lame_sq, Elasticity.applyMatrix_add_left,
    Elasticity.applyMatrix_smul_left, Elasticity.applyMatrix_smul_left,
    Elasticity.applyMatrix_outerProd, Elasticity.applyMatrix_symmIdentity,
    frobenius_one_left_sq, inner_add_right, mat_inner_smul_right_sq,
    mat_inner_smul_right_sq, mat_inner_smul_right_sq, real_inner_comm, frobenius_one_left_sq]
  ring

private def squareCoordW1p (i : Fin 2) :
    W1p volume unitSquare2 2 :=
  have _ : IsFiniteMeasure (volume.restrict (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_unitSquare2.measure_lt_top⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x i
  let gVec : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i (1 : ℝ)
  let hmem : MemLp f 2 (volume.restrict (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) := by
    obtain ⟨R, hR⟩ := isBounded_unitSquare2.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    refine MemLp.mono' (memLp_const (max R 0))
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem unitSquare2.isOpen.measurableSet] with x hx
    have h1 := hR hx; rw [mem_closedBall_zero_iff] at h1
    rw [Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans (h1.trans (le_max_left R 0))
  W1p.mk (hmem.toLp f) (Lp.const 2 _ gVec) <| by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have hfderiv : ∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt f L x := fun _ ↦ L.hasFDerivAt
    have hL_eq : L = innerSL ℝ gVec := by
      ext v; simp [L, gVec, EuclideanSpace.inner_single_left]
    have hloc : LocallyIntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ f x)
        (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) volume := by
      rw [show (fun x ↦ fderiv ℝ f x) = fun _ ↦ L from funext fun x ↦ (hfderiv x).fderiv]
      exact locallyIntegrableOn_const L
    refine ((hasWeakFDerivOn_of_differentiableOn hloc
        fun x _ ↦ (hfderiv x).differentiableAt).congr_ae hmem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_const 2
      (volume.restrict (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) gVec] with x hx
    rw [(hfderiv x).fderiv, hL_eq, hx]; rfl

private def basisTestH1Vec (p k : Fin 2) : SobolevH1Vec unitSquare2 :=
  WithLp.toLp 2 (Pi.single (M := fun _ : Fin 2 ↦ W1p volume unitSquare2 2) p (squareCoordW1p k))

private lemma basisTestH1Vec_coord (p k i : Fin 2) :
    basisTestH1Vec p k i = if i = p then squareCoordW1p k else 0 := by
  change Pi.single (M := fun _ : Fin 2 ↦ W1p volume unitSquare2 2) p (squareCoordW1p k) i = _
  rw [Pi.single_apply]

private lemma sobolevSymmStrainL_basisTestH1Vec_ae (p k i j : Fin 2) :
    (sobolevSymmStrainL (basisTestH1Vec p k) i j : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun _ ↦ (if i = p ∧ j = k then (1 / 2 : ℝ) else 0) +
        (if j = p ∧ i = k then (1 / 2 : ℝ) else 0) := by
  have _ : IsFiniteMeasure (volume.restrict (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_unitSquare2.measure_lt_top⟩
  have hderiv (a b : Fin 2) :
      (w1pPartialDerivL b (basisTestH1Vec p k a) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))]
        fun _ ↦ if a = p ∧ b = k then 1 else 0 := by
    rw [basisTestH1Vec_coord p k a]
    by_cases hap : a = p
    · subst hap
      simp only [↓reduceIte, true_and]
      have hg_ae : (W1p.gradient (squareCoordW1p k) :
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
            volume.restrict (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))]
            fun _ ↦ EuclideanSpace.single k (1 : ℝ) := by
        dsimp only [squareCoordW1p]; rw [W1p.gradient_mk]
        exact Lp.coeFn_const 2
          (volume.restrict (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) _
      filter_upwards [w1pPartialDerivL_apply_ae b (squareCoordW1p k), hg_ae] with x hx1 hx2
      rw [hx1, hx2, EuclideanSpace.inner_single_right, PiLp.single_apply]
      by_cases hbk : b = k
      · subst hbk; simp
      · simp [hbk]
    · simp only [hap, ↓reduceIte, false_and, map_zero]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))))
  rw [sobolevSymmStrainL_apply]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ)
      (w1pPartialDerivL j (basisTestH1Vec p k i) + w1pPartialDerivL i (basisTestH1Vec p k j)),
    Lp.coeFn_add (w1pPartialDerivL j (basisTestH1Vec p k i))
      (w1pPartialDerivL i (basisTestH1Vec p k j)),
    hderiv i j, hderiv j i] with x h1 h2 hij hji
  change ((1 / 2 : ℝ) •
    (w1pPartialDerivL j (basisTestH1Vec p k i) + w1pPartialDerivL i (basisTestH1Vec p k j))) x = _
  rw [h1, Pi.smul_apply, h2, Pi.add_apply, hij, hji, smul_eq_mul]
  split_ifs <;> norm_num

private lemma quad_crystalAxis_basis (Y ν : ℝ) (s : Fin 2 → Fin 2 → ℝ) (hs : s 1 0 = s 0 1)
    (p k : Fin 2) :
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun a b ↦ (if a = p ∧ b = k then (1 / 2 : ℝ) else 0) +
        (if b = p ∧ a = k then (1 / 2 : ℝ) else 0)
    ∑ i : Fin 2, ∑ j : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
      crystalAxisStiffness Y ν 0 i j a b * s i j * B a b =
      if p = k then
        ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) * (s 0 0 + s 1 1) + (Y / (1 + ν)) * s p p
      else (Y / (1 + ν)) * s p k := by
  intro B
  have hB_symm : B.IsSymm := by
    ext a b; simp [B, add_comm, and_comm]
  have hB_tr : B.trace = if p = k then (1 : ℝ) else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, B, Matrix.of_apply]
    rcases eq_or_ne p 0 with rfl | hp <;> rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · have hk1 : k = 1 := by omega
      subst hk1; norm_num
    · have hp1 : p = 1 := by omega
      subst hp1; norm_num
    · have hp1 : p = 1 := by omega
      have hk1 : k = 1 := by omega
      subst hp1; subst hk1; norm_num
  have hB_inner (A : Matrix (Fin 2) (Fin 2) ℝ) (h10 : A 1 0 = A 0 1) :
      ⟪A, B⟫_ℝ = A p k := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, B, Matrix.of_apply]
    rcases eq_or_ne p 0 with rfl | hp <;> rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · have hk1 : k = 1 := by omega
      subst hk1; simp only [Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      rw [h10]; ring
    · have hp1 : p = 1 := by omega
      subst hp1; simp only [Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
      rw [h10]; ring
    · have hp1 : p = 1 := by omega
      have hk1 : k = 1 := by omega
      subst hp1; subst hk1; norm_num
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of s
  have hq := quad_crystalAxis_iso_sq Y ν A B
  rw [Matrix.infinitesimalStrain_eq_self_of_isSymm hB_symm, hB_tr, hB_inner A hs] at hq
  have hAtr : A.trace = s 0 0 + s 1 1 := by
    rw [Matrix.trace, Fin.sum_univ_two]; rfl
  have hA_eq :
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
        crystalAxisStiffness Y ν 0 i j a b * s i j * B a b) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
        crystalAxisStiffness Y ν 0 i j a b * A i j * B a b := rfl
  rw [hA_eq, hq, hAtr]
  by_cases hpk : p = k
  · subst hpk; simp only [↓reduceIte, mul_one]; rfl
  · simp only [hpk, ↓reduceIte, mul_zero, zero_add]; rfl

private lemma heteroElasticBilin_iso_basisTestH1Vec
    {Y ν : ℝ} (hY : 0 < Y) (hν0 : 0 ≤ ν) (hνhalf : ν < 1 / 2)
    (u : SobolevH1Vec unitSquare2) (p k : Fin 2) :
    let lam := (Y * ν) / ((1 + ν) * (1 - 2 * ν))
    let mu := Y / (1 + ν)
    let Eij (i j : Fin 2) :=
      ∫ x in (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))), sobolevSymmStrainL u i j x
    heteroElasticBilin (isotropicCrystalField 2 Y ν hY hν0 hνhalf) u (basisTestH1Vec p k) =
      if p = k then lam * (Eij 0 0 + Eij 1 1) + mu * Eij p p else mu * Eij p k := by
  have _ : IsFiniteMeasure (volume.restrict (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_unitSquare2.measure_lt_top⟩
  rw [heteroElasticBilin_apply]
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun a b ↦ (if a = p ∧ b = k then (1 / 2 : ℝ) else 0) +
      (if b = p ∧ a = k then (1 / 2 : ℝ) else 0)
  have hv_ae : ∀ᵐ x ∂volume.restrict (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ a b : Fin 2,
        (sobolevSymmStrainL (basisTestH1Vec p k) a b : EuclideanSpace ℝ (Fin 2) → ℝ) x = B a b := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro b
    exact sobolevSymmStrainL_basisTestH1Vec_ae p k a b
  have hsym_ae : (sobolevSymmStrainL u 1 0 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))]
      (sobolevSymmStrainL u 0 1 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    rw [sobolevSymmStrainL_symm u 0 1]
  have hint_ae :
      (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
        (isotropicCrystalField 2 Y ν hY hν0 hνhalf).tensor x i j a b *
          (sobolevSymmStrainL u i j x) * (sobolevSymmStrainL (basisTestH1Vec p k) a b x)) =ᵐ[
        volume.restrict (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦
        if p = k then
          ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) *
              (sobolevSymmStrainL u 0 0 x + sobolevSymmStrainL u 1 1 x) +
            (Y / (1 + ν)) * sobolevSymmStrainL u p p x
        else (Y / (1 + ν)) * sobolevSymmStrainL u p k x := by
    filter_upwards [hv_ae, hsym_ae] with x hv h10
    simp only [isotropicCrystalField_tensor, hv]
    exact quad_crystalAxis_basis Y ν
      (fun i j ↦ (sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin 2) → ℝ) x) h10 p k
  rw [integral_congr_ae hint_ae]
  have hint_ij (i j : Fin 2) :
      IntegrableOn (fun x ↦ (sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    (Lp.memLp (sobolevSymmStrainL u i j)).integrable one_le_two
  dsimp only
  by_cases hpk : p = k
  · subst hpk
    simp only [↓reduceIte]
    have h0011 : IntegrableOn (fun x ↦
        (sobolevSymmStrainL u 0 0 : EuclideanSpace ℝ (Fin 2) → ℝ) x +
        (sobolevSymmStrainL u 1 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) volume :=
      (hint_ij 0 0).add (hint_ij 1 1)
    have h1 :
        (∫ x in (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))),
          (((Y * ν) / ((1 + ν) * (1 - 2 * ν))) *
            ((sobolevSymmStrainL u 0 0 : EuclideanSpace ℝ (Fin 2) → ℝ) x +
              (sobolevSymmStrainL u 1 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x) +
          (Y / (1 + ν)) * (sobolevSymmStrainL u p p : EuclideanSpace ℝ (Fin 2) → ℝ) x)) =
        (∫ x in (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))),
          ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) *
            ((sobolevSymmStrainL u 0 0 : EuclideanSpace ℝ (Fin 2) → ℝ) x +
              (sobolevSymmStrainL u 1 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) +
        (∫ x in (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))),
          (Y / (1 + ν)) * (sobolevSymmStrainL u p p : EuclideanSpace ℝ (Fin 2) → ℝ) x) :=
      integral_add (h0011.const_mul _) ((hint_ij p p).const_mul _)
    have h2 :
        (∫ x in (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))),
          ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) *
            ((sobolevSymmStrainL u 0 0 : EuclideanSpace ℝ (Fin 2) → ℝ) x +
              (sobolevSymmStrainL u 1 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) =
        ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) *
          ((∫ x in (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))),
              (sobolevSymmStrainL u 0 0 : EuclideanSpace ℝ (Fin 2) → ℝ) x) +
            (∫ x in (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))),
              (sobolevSymmStrainL u 1 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) :=
      (integral_const_mul ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) _).trans
        (congrArg (((Y * ν) / ((1 + ν) * (1 - 2 * ν))) * ·)
          (integral_add (hint_ij 0 0) (hint_ij 1 1)))
    have h3 :
        (∫ x in (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))),
          (Y / (1 + ν)) * (sobolevSymmStrainL u p p : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
        (Y / (1 + ν)) *
          (∫ x in (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))),
            (sobolevSymmStrainL u p p : EuclideanSpace ℝ (Fin 2) → ℝ) x) :=
      integral_const_mul (Y / (1 + ν)) _
    exact h1.trans (congrArg₂ (· + ·) h2 h3)
  · simp only [hpk, ↓reduceIte]
    exact integral_const_mul (Y / (1 + ν)) _

private def sqΓtop : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1 ∧ x 1 = 1}

private def sqΓbot : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1 ∧ x 1 = -1}

private lemma sqΓtop_measurable : MeasurableSet sqΓtop :=
  ((isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
      continuous_const).inter
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
      continuous_const)).measurableSet

private lemma sqΓbot_measurable : MeasurableSet sqΓbot :=
  ((isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
      continuous_const).inter
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
      continuous_const)).measurableSet

private lemma sqΓtop_bot_disjoint : Disjoint sqΓtop sqΓbot :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.2]

private lemma sqSurface_bot_eq_top :
    euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) sqΓbot =
      euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) sqΓtop := by
  have himg : flipX1.toIsometryEquiv '' sqΓtop = sqΓbot := by
    ext x; simp only [mem_image, sqΓtop, sqΓbot, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
      exact ⟨by simpa [flipX1] using hy0, by simp [flipX1, hy1]⟩
    · intro ⟨hx0, hx1⟩
      refine ⟨flipX1 x, ⟨by simpa [flipX1] using hx0, by simp [flipX1, hx1]⟩,
        flipX1.left_inv x⟩
  rw [← himg]
  exact squareSurface_map_set flipX1_frontier sqΓtop sqΓtop_measurable

private lemma sqSurface_top_pos :
    0 < euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) sqΓtop := by
  let σ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))
  have hΩ := isBoundedLipschitzDomain_unitSquare2
  have hright_eq_top : σ {x | x 0 = 1 ∧ |x 1| ≤ 1} = σ sqΓtop := by
    have himg : swapX01.toIsometryEquiv '' sqΓtop = {x | x 0 = 1 ∧ |x 1| ≤ 1} := by
      ext x; simp only [mem_image, sqΓtop, mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
        exact ⟨by simp [swapX01, hy1], by simpa [swapX01] using hy0⟩
      · intro ⟨hx0, hx1⟩
        refine ⟨swapX01 x, ⟨by simpa [swapX01] using hx1, by simp [swapX01, hx0]⟩,
          swapX01.left_inv x⟩
    rw [← himg]
    exact squareSurface_map_set swapX01_frontier sqΓtop sqΓtop_measurable
  have hleft_eq_bot : σ {x | x 0 = -1 ∧ |x 1| ≤ 1} = σ sqΓbot := by
    have himg : swapX01.toIsometryEquiv '' sqΓbot = {x | x 0 = -1 ∧ |x 1| ≤ 1} := by
      ext x; simp only [mem_image, sqΓbot, mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
        exact ⟨by simp [swapX01, hy1], by simpa [swapX01] using hy0⟩
      · intro ⟨hx0, hx1⟩
        refine ⟨swapX01 x, ⟨by simpa [swapX01] using hx1, by simp [swapX01, hx0]⟩,
          swapX01.left_inv x⟩
    rw [← himg]
    exact squareSurface_map_set swapX01_frontier sqΓbot sqΓbot_measurable
  have hfr_sub : frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      sqΓtop ∪ sqΓbot ∪ {x | x 0 = 1 ∧ |x 1| ≤ 1} ∪ {x | x 0 = -1 ∧ |x 1| ≤ 1} := by
    intro x hx
    rw [frontier_unitSquare2, mem_ofPred_eq] at hx
    rcases hx with ⟨h0, h1, heq⟩
    rcases heq with h0abs | h1abs
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h0abs with hx1 | hx1
      · left; right; exact ⟨hx1, h1⟩
      · right; exact ⟨hx1, h1⟩
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h1abs with hy1 | hy1
      · left; left; left; exact ⟨h0, hy1⟩
      · left; left; right; exact ⟨h0, hy1⟩
  have hσ_fr_pos : 0 < σ (frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ
      isConnected_unitSquare2.nonempty
  by_contra h0
  have htop0 : σ sqΓtop = 0 := le_antisymm (not_lt.mp h0) zero_le
  have hle : σ (frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      σ sqΓtop + σ sqΓbot + σ {x | x 0 = 1 ∧ |x 1| ≤ 1} + σ {x | x 0 = -1 ∧ |x 1| ≤ 1} := by
    calc σ (frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))))
        ≤ σ (sqΓtop ∪ sqΓbot ∪ {x | x 0 = 1 ∧ |x 1| ≤ 1} ∪
            {x | x 0 = -1 ∧ |x 1| ≤ 1}) := measure_mono hfr_sub
      _ ≤ σ (sqΓtop ∪ sqΓbot ∪ {x | x 0 = 1 ∧ |x 1| ≤ 1}) +
            σ {x | x 0 = -1 ∧ |x 1| ≤ 1} := measure_union_le _ _
      _ ≤ (σ (sqΓtop ∪ sqΓbot) + σ {x | x 0 = 1 ∧ |x 1| ≤ 1}) +
            σ {x | x 0 = -1 ∧ |x 1| ≤ 1} := by gcongr; exact measure_union_le _ _
      _ ≤ σ sqΓtop + σ sqΓbot + σ {x | x 0 = 1 ∧ |x 1| ≤ 1} +
            σ {x | x 0 = -1 ∧ |x 1| ≤ 1} := by gcongr; exact measure_union_le _ _
  rw [hright_eq_top, hleft_eq_bot, sqSurface_bot_eq_top, htop0] at hle
  simp only [add_zero, nonpos_iff_eq_zero] at hle
  exact hσ_fr_pos.ne' hle

private lemma sqSurface_univ_lt_top :
    euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) univ < ⊤ := by
  let σ := euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))
  calc σ univ = μHE[1] (frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) :=
        euclideanSurfaceMeasure_univ _
    _ = σ (frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) := by
        dsimp only [σ]
        rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
    _ < ⊤ := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
        isBoundedLipschitzDomain_unitSquare2

private lemma sqIxx_int :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2) (sqΓtop ∪ sqΓbot)
      (euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let σ := euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))
  have _ : IsFiniteMeasure σ := ⟨sqSurface_univ_lt_top⟩
  refine IntegrableOn.mono_set ?_ (subset_univ (sqΓtop ∪ sqΓbot))
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).aestronglyMeasurable) ?_
  rw [Measure.restrict_univ]
  have hK_sub : frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1} := fun x hx ↦ by
    rw [frontier_unitSquare2, mem_ofPred_eq] at hx; exact hx.1
  dsimp only [σ]
  rw [euclideanSurfaceMeasure_def]
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  have hx0 : |x 0| ≤ 1 := hK_sub hx
  rw [Real.norm_eq_abs, abs_pow]; nlinarith [abs_nonneg (x 0)]

private lemma sqIxx_pos :
    0 < ∫ x in sqΓtop ∪ sqΓbot, (x 0) ^ 2
      ∂(euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let σ := euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))
  let Γt := sqΓtop ∪ sqΓbot
  have hΓt : MeasurableSet Γt := sqΓtop_measurable.union sqΓbot_measurable
  have _ : IsFiniteMeasure σ := ⟨sqSurface_univ_lt_top⟩
  have hnn : 0 ≤ ∫ x in Γt, (x 0) ^ 2 ∂σ := integral_nonneg fun _ ↦ sq_nonneg _
  rcases lt_or_eq_of_le hnn with hpos | heq0
  · exact hpos
  · exfalso
    let μΓ := σ.restrict Γt
    have _ : IsFiniteMeasure μΓ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_lt_top _ _⟩
    have hae0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2) =ᵐ[μΓ] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) sqIxx_int]; exact heq0.symm
    have hae_x0 : ∀ᵐ x ∂μΓ, x 0 = 0 := by
      filter_upwards [hae0] with x hx; exact sq_eq_zero_iff.mp hx
    have hatom : IsAtomless μΓ :=
      isAtomless_euclideanSurfaceMeasure_restrict (by norm_num)
        isBoundedLipschitzDomain_unitSquare2 Γt
    have _ : NullSingletonClass μΓ := isAtomless_iff_nullSingletonClass.mp hatom
    let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let p2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    have hsub_pts : Γt ∩ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} ⊆ ({p1, p2} : Set _) := by
      rintro x ⟨hxΓ, hx0⟩
      rcases hxΓ with htop | hbot
      · left; ext i; fin_cases i
        · exact hx0
        · exact htop.2
      · right; ext i; fin_cases i
        · exact hx0
        · exact hbot.2
    have hmeas_zero : μΓ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = 0 := by
      refine le_antisymm ?_ zero_le
      calc μΓ {x | x 0 = 0} = σ (Γt ∩ {x | x 0 = 0}) := by
            rw [Measure.restrict_apply' hΓt, Set.inter_comm]
        _ = μΓ (Γt ∩ {x | x 0 = 0}) := by
            rw [Measure.restrict_apply' hΓt, Set.inter_comm, Set.inter_assoc, Set.inter_self]
        _ ≤ μΓ ({p1, p2} : Set _) := measure_mono hsub_pts
        _ ≤ μΓ {p1} + μΓ {p2} := by rw [Set.insert_eq]; exact measure_union_le _ _
        _ = 0 := by rw [measure_singleton, measure_singleton, add_zero]
    have hmeas_nz : μΓ {x : EuclideanSpace ℝ (Fin 2) | x 0 ≠ 0} = 0 := by
      rw [ae_iff] at hae_x0; exact hae_x0
    have huniv0 : μΓ univ = 0 := by
      have hun : (univ : Set (EuclideanSpace ℝ (Fin 2))) =
          {x | x 0 = 0} ∪ {x | x 0 ≠ 0} := by ext x; simp [em]
      have hle := (measure_mono (μ := μΓ) hun.le).trans (measure_union_le _ _)
      rw [hmeas_zero, hmeas_nz, add_zero] at hle
      exact le_antisymm hle zero_le
    rw [Measure.restrict_apply_univ] at huniv0
    have hσ_pos : 0 < σ Γt := sqSurface_top_pos.trans_le (measure_mono subset_union_left)
    exact hσ_pos.ne' huniv0

private lemma sqCoord_memLp (i : Fin 2) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) 2
      ((euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))).restrict
        (sqΓtop ∪ sqΓbot)) := by
  let σ := euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))
  have _ : IsFiniteMeasure σ := ⟨sqSurface_univ_lt_top⟩
  have _ : IsFiniteMeasure (σ.restrict (sqΓtop ∪ sqΓbot)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_lt_top _ _⟩
  obtain ⟨R, hR⟩ := isBounded_unitSquare2.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  have hfr : frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) R :=
    frontier_subset_closure.trans (closure_minimal hR isClosed_closedBall)
  refine MemLp.mono' (memLp_const (max R 0))
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).aestronglyMeasurable ?_
  refine ae_restrict_of_ae ?_
  dsimp only [σ]; rw [euclideanSurfaceMeasure_def]
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  have h1 := hfr hx; rw [mem_closedBall_zero_iff] at h1
  rw [Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x i).trans (h1.trans (le_max_left R 0))

private lemma sqFlipX0_top : flipX0.toIsometryEquiv '' sqΓtop = sqΓtop := by
  ext x; simp only [mem_image, sqΓtop, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
    exact ⟨by simpa [flipX0] using hy0, by simp [flipX0, hy1]⟩
  · intro ⟨hx0, hx1⟩
    refine ⟨flipX0 x, ⟨by simpa [flipX0] using hx0, by simp [flipX0, hx1]⟩,
      flipX0.left_inv x⟩

private lemma sqFlipX0_bot : flipX0.toIsometryEquiv '' sqΓbot = sqΓbot := by
  ext x; simp only [mem_image, sqΓbot, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
    exact ⟨by simpa [flipX0] using hy0, by simp [flipX0, hy1]⟩
  · intro ⟨hx0, hx1⟩
    refine ⟨flipX0 x, ⟨by simpa [flipX0] using hx0, by simp [flipX0, hx1]⟩,
      flipX0.left_inv x⟩

private lemma sqFlipX0_union : flipX0.toIsometryEquiv '' (sqΓtop ∪ sqΓbot) = sqΓtop ∪ sqΓbot := by
  rw [Set.image_union, sqFlipX0_top, sqFlipX0_bot]

private lemma sqSurface_bot_real :
    (euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))).real sqΓbot =
      (euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))).real sqΓtop := by
  rw [Measure.real_def, Measure.real_def, sqSurface_bot_eq_top]

private def sqWitnessTraction : TractionL2 unitSquare2 (sqΓtop ∪ sqΓbot) :=
  let σ := euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))
  let A := σ.real sqΓtop
  let Ixx := ∫ x in sqΓtop ∪ sqΓbot, (x 0) ^ 2 ∂σ
  let F : ℝ := 4 / 5
  let lp0 : Lp ℝ 2 (σ.restrict (sqΓtop ∪ sqΓbot)) := (sqCoord_memLp 0).toLp (fun x ↦ x 0)
  let lp1 : Lp ℝ 2 (σ.restrict (sqΓtop ∪ sqΓbot)) := (sqCoord_memLp 1).toLp (fun x ↦ x 1)
  WithLp.toLp 2 ![((2 * F / Ixx) • lp0), ((F / A) • lp1)]

private lemma sqWitnessTraction_t0_ae :
    let σ := euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))
    let Ixx := ∫ x in sqΓtop ∪ sqΓbot, (x 0) ^ 2 ∂σ
    let F : ℝ := 4 / 5
    (sqWitnessTraction 0 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[σ.restrict (sqΓtop ∪ sqΓbot)]
      fun x ↦ (2 * F / Ixx) * x 0 := by
  let σ := euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))
  let Ixx := ∫ x in sqΓtop ∪ sqΓbot, (x 0) ^ 2 ∂σ
  let F : ℝ := 4 / 5
  let lp0 : Lp ℝ 2 (σ.restrict (sqΓtop ∪ sqΓbot)) := (sqCoord_memLp 0).toLp (fun x ↦ x 0)
  have ht0 : sqWitnessTraction 0 = (2 * F / Ixx) • lp0 := rfl
  rw [ht0]
  filter_upwards [Lp.coeFn_smul (2 * F / Ixx) lp0, (sqCoord_memLp 0).coeFn_toLp] with x h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]

private lemma sqWitnessTraction_t1_ae :
    let σ := euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))
    let A := σ.real sqΓtop
    let F : ℝ := 4 / 5
    (sqWitnessTraction 1 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[σ.restrict (sqΓtop ∪ sqΓbot)]
      fun x ↦ (F / A) * x 1 := by
  let σ := euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))
  let A := σ.real sqΓtop
  let F : ℝ := 4 / 5
  let lp1 : Lp ℝ 2 (σ.restrict (sqΓtop ∪ sqΓbot)) := (sqCoord_memLp 1).toLp (fun x ↦ x 1)
  have ht1 : sqWitnessTraction 1 = (F / A) • lp1 := rfl
  rw [ht1]
  filter_upwards [Lp.coeFn_smul (F / A) lp1, (sqCoord_memLp 1).coeFn_toLp] with x h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]

private lemma sqWitnessTraction_admissible :
    sqWitnessTraction ∈ admissibleTractionSet isBoundedLipschitzDomain_unitSquare2
      sqΓtop sqΓbot sqΓtop_measurable sqΓbot_measurable (EuclideanSpace.single 1 1) (4 / 5) := by
  let σ := euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))
  let Γt := sqΓtop ∪ sqΓbot
  have hΓt : MeasurableSet Γt := sqΓtop_measurable.union sqΓbot_measurable
  have _ : IsFiniteMeasure σ := ⟨sqSurface_univ_lt_top⟩
  let A : ℝ := σ.real sqΓtop
  have hA_pos : 0 < A := ENNReal.toReal_pos sqSurface_top_pos.ne' (measure_lt_top σ sqΓtop).ne
  have hx0_zero : ∫ x in Γt, x 0 ∂σ = 0 :=
    integral_flipX0_odd hΓt sqFlipX0_union fun x ↦ by simp [flipX0]
  have hx01_zero : ∫ x in Γt, x 0 * x 1 ∂σ = 0 :=
    integral_flipX0_odd hΓt sqFlipX0_union fun x ↦ by simp [flipX0]
  have hx1_top : ∫ x in sqΓtop, x 1 ∂σ = A := by
    have hae : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) =ᵐ[σ.restrict sqΓtop]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_restrict_mem sqΓtop_measurable] with x hx; exact hx.2
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one]
  have hx1_bot : ∫ x in sqΓbot, x 1 ∂σ = -A := by
    have hae : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) =ᵐ[σ.restrict sqΓbot]
        fun _ ↦ (-1 : ℝ) := by
      filter_upwards [ae_restrict_mem sqΓbot_measurable] with x hx; exact hx.2
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_neg_one, sqSurface_bot_real]
  rw [mem_admissibleTractionSet_iff, mem_equilibratedTractionSubmodule_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp only
    · change ∫ x in Γt, (sqWitnessTraction 0 : EuclideanSpace ℝ (Fin 2) → ℝ) x ∂σ = 0
      rw [integral_congr_ae sqWitnessTraction_t0_ae, integral_const_mul, hx0_zero, mul_zero]
    · change ∫ x in Γt, (sqWitnessTraction 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x ∂σ = 0
      rw [integral_congr_ae sqWitnessTraction_t1_ae, integral_const_mul]
      have hx1_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) Γt σ :=
        (sqCoord_memLp 1).integrable one_le_two
      dsimp only [Γt]
      rw [setIntegral_union sqΓtop_bot_disjoint sqΓbot_measurable
          (hx1_int.mono_set subset_union_left) (hx1_int.mono_set subset_union_right),
        hx1_top, hx1_bot, add_neg_cancel, mul_zero]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> try exact absurd hij (by decide)
    change ∫ x in Γt, (x 0 * (sqWitnessTraction 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x -
        x 1 * (sqWitnessTraction 0 : EuclideanSpace ℝ (Fin 2) → ℝ) x) ∂σ = 0
    have hae_mom : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        x 0 * (sqWitnessTraction 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x -
        x 1 * (sqWitnessTraction 0 : EuclideanSpace ℝ (Fin 2) → ℝ) x) =ᵐ[σ.restrict Γt]
        fun x ↦ ((4 / 5 : ℝ) / A - 2 * (4 / 5 : ℝ) / (∫ y in Γt, (y 0) ^ 2 ∂σ)) *
          (x 0 * x 1) := by
      filter_upwards [sqWitnessTraction_t1_ae, sqWitnessTraction_t0_ae] with x h1 h0
      rw [h1, h0]; ring
    rw [integral_congr_ae hae_mom, integral_const_mul, hx01_zero, mul_zero]
  · rw [axialForceFunctionalL_apply, Fin.sum_univ_two]
    have he0 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by simp
    have he1 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by simp
    rw [he0, zero_mul, zero_add, he1, one_mul, Set.union_inter_cancel_left]
    have hae : (sqWitnessTraction 1 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[σ.restrict sqΓtop]
        fun x ↦ ((4 / 5 : ℝ) / A) * x 1 :=
      ae_mono (Measure.restrict_mono subset_union_left le_rfl) sqWitnessTraction_t1_ae
    change ∫ x in sqΓtop, (sqWitnessTraction 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x ∂σ = 4 / 5
    rw [integral_congr_ae hae, integral_const_mul, hx1_top]
    field_simp [hA_pos.ne']
  · rw [axialForceFunctionalL_apply, Fin.sum_univ_two]
    have he0 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by simp
    have he1 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by simp
    rw [he0, zero_mul, zero_add, he1, one_mul, Set.union_inter_cancel_right]
    have hae : (sqWitnessTraction 1 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[σ.restrict sqΓbot]
        fun x ↦ ((4 / 5 : ℝ) / A) * x 1 :=
      ae_mono (Measure.restrict_mono subset_union_right le_rfl) sqWitnessTraction_t1_ae
    change -∫ x in sqΓbot, (sqWitnessTraction 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x ∂σ = 4 / 5
    rw [integral_congr_ae hae, integral_const_mul, hx1_bot]
    field_simp [hA_pos.ne']

private lemma sqWitnessTraction_pairing_basis (p k : Fin 2) :
    tractionPairingL (by norm_num) isBoundedLipschitzDomain_unitSquare2 (sqΓtop ∪ sqΓbot)
        sqWitnessTraction (basisTestH1Vec p k) =
      if p = 0 ∧ k = 0 then (8 / 5 : ℝ) else if p = 1 ∧ k = 1 then 8 / 5 else 0 := by
  let σ := euclideanSurfaceMeasure (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))
  let Γt := sqΓtop ∪ sqΓbot
  have hΓt : MeasurableSet Γt := sqΓtop_measurable.union sqΓbot_measurable
  have hΩ := isBoundedLipschitzDomain_unitSquare2
  have _ : IsFiniteMeasure σ := ⟨sqSurface_univ_lt_top⟩
  let A : ℝ := σ.real sqΓtop
  have hA_pos : 0 < A := ENNReal.toReal_pos sqSurface_top_pos.ne' (measure_lt_top σ sqΓtop).ne
  have hσ_union_real : σ.real Γt = 2 * A := by
    dsimp only [Γt]
    rw [measureReal_union sqΓtop_bot_disjoint sqΓbot_measurable, sqSurface_bot_real]; ring
  let Ixx : ℝ := ∫ x in Γt, (x 0) ^ 2 ∂σ
  have hIxx_pos : 0 < Ixx := sqIxx_pos
  have hx01_zero : ∫ x in Γt, x 0 * x 1 ∂σ = 0 :=
    integral_flipX0_odd hΓt sqFlipX0_union fun x ↦ by simp [flipX0]
  rw [tractionPairingL_apply]
  have hsum_eq : ∑ i : Fin 2,
      ⟪sqWitnessTraction i, partialBoundaryTraceL (by norm_num) hΩ Γt
        (basisTestH1Vec p k i)⟫_ℝ =
      ⟪sqWitnessTraction p, partialBoundaryTraceL (by norm_num) hΩ Γt (squareCoordW1p k)⟫_ℝ := by
    rw [Finset.sum_eq_single p]
    · rw [basisTestH1Vec_coord]; simp only [↓reduceIte]
    · intro i _ hip
      rw [basisTestH1Vec_coord]; simp only [hip, ↓reduceIte, map_zero, inner_zero_right]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  rw [hsum_eq, L2.inner_def]
  have hval_ae : W1p.value (squareCoordW1p k) =ᵐ[
      volume.restrict (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x : EuclideanSpace ℝ (Fin 2) ↦ x k := by
    dsimp only [squareCoordW1p]; rw [W1p.value_mk]; exact MemLp.coeFn_toLp _
  have hfr := frontierTraceEuclidL_ae_eq_of_continuousOn (by norm_num) hΩ
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) k).continuousOn hval_ae
  have htr_ae :
      (partialBoundaryTraceL (by norm_num) hΩ Γt (squareCoordW1p k) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[σ.restrict Γt] fun x ↦ x k := by
    filter_upwards [partialBoundaryTraceL_ae_eq (by norm_num) hΩ Γt (squareCoordW1p k),
      ae_restrict_of_ae hfr] with x h1 h2
    exact h1.trans h2
  have hcongr :
      (∫ x in Γt,
        ⟪(sqWitnessTraction p : EuclideanSpace ℝ (Fin 2) → ℝ) x,
          (partialBoundaryTraceL (by norm_num) hΩ Γt (squareCoordW1p k) :
            EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ ∂σ) =
      ∫ x in Γt, (sqWitnessTraction p : EuclideanSpace ℝ (Fin 2) → ℝ) x * x k ∂σ := by
    refine integral_congr_ae ?_
    filter_upwards [htr_ae] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  change (∫ x in Γt,
        ⟪(sqWitnessTraction p : EuclideanSpace ℝ (Fin 2) → ℝ) x,
          (partialBoundaryTraceL (by norm_num) hΩ Γt (squareCoordW1p k) :
            EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ ∂σ) = _
  rw [hcongr]
  rcases eq_or_ne p 0 with rfl | hp <;> rcases eq_or_ne k 0 with rfl | hk
  · simp only [↓reduceIte, and_self]
    have hae : (fun x ↦ (sqWitnessTraction 0 : EuclideanSpace ℝ (Fin 2) → ℝ) x * x 0) =ᵐ[
        σ.restrict Γt] fun x ↦ (2 * (4 / 5 : ℝ) / Ixx) * (x 0) ^ 2 := by
      filter_upwards [sqWitnessTraction_t0_ae] with x hx; rw [hx]; ring
    rw [integral_congr_ae hae, integral_const_mul]
    change (2 * (4 / 5 : ℝ) / Ixx) * Ixx = 8 / 5
    field_simp [hIxx_pos.ne']; norm_num
  · have hk1 : k = 1 := by omega
    subst hk1
    simp only [Fin.reduceEq, and_false, false_and, ↓reduceIte]
    have hae : (fun x ↦ (sqWitnessTraction 0 : EuclideanSpace ℝ (Fin 2) → ℝ) x * x 1) =ᵐ[
        σ.restrict Γt] fun x ↦ (2 * (4 / 5 : ℝ) / Ixx) * (x 0 * x 1) := by
      filter_upwards [sqWitnessTraction_t0_ae] with x hx; rw [hx]; ring
    rw [integral_congr_ae hae, integral_const_mul, hx01_zero, mul_zero]
  · have hp1 : p = 1 := by omega
    subst hp1
    simp only [Fin.reduceEq, and_false, false_and, ↓reduceIte]
    have hae : (fun x ↦ (sqWitnessTraction 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x * x 0) =ᵐ[
        σ.restrict Γt] fun x ↦ ((4 / 5 : ℝ) / A) * (x 0 * x 1) := by
      filter_upwards [sqWitnessTraction_t1_ae] with x hx; rw [hx]; ring
    rw [integral_congr_ae hae, integral_const_mul, hx01_zero, mul_zero]
  · have hp1 : p = 1 := by omega
    have hk1 : k = 1 := by omega
    subst hp1; subst hk1
    simp only [Fin.reduceEq, and_self, ↓reduceIte]
    have hx1_sq_ae : (fun x ↦ (sqWitnessTraction 1 : EuclideanSpace ℝ (Fin 2) → ℝ) x * x 1) =ᵐ[
        σ.restrict Γt] fun _ ↦ (4 / 5 : ℝ) / A := by
      filter_upwards [sqWitnessTraction_t1_ae, ae_restrict_mem hΓt] with x hx hxΓ
      rw [hx]
      have hx1_sq : x 1 * x 1 = 1 := by
        rcases hxΓ with htop | hbot
        · rw [htop.2]; norm_num
        · rw [hbot.2]; norm_num
      calc ((4 / 5 : ℝ) / A) * x 1 * x 1 = ((4 / 5 : ℝ) / A) * (x 1 * x 1) := by ring
        _ = (4 / 5 : ℝ) / A := by rw [hx1_sq, mul_one]
    rw [integral_congr_ae hx1_sq_ae, setIntegral_const, smul_eq_mul, hσ_union_real]
    field_simp [hA_pos.ne']; norm_num

private lemma solve_sq_strain_system_fn (E : Fin 2 → Fin 2 → ℝ)
    (h : ∀ a b : Fin 2,
      (if a = b then
          ((1 : ℝ) * (1 / 4) / ((1 + 1 / 4) * (1 - 2 * (1 / 4)))) * (E 0 0 + E 1 1) +
            ((1 : ℝ) / (1 + 1 / 4)) * E a a
        else ((1 : ℝ) / (1 + 1 / 4)) * E a b) =
      (if a = 0 ∧ b = 0 then (8 / 5 : ℝ) else if a = 1 ∧ b = 1 then 8 / 5 else 0)) :
    E 0 0 = 1 ∧ E 1 1 = 1 ∧ E 0 1 = 0 := by
  have h00 := h 0 0
  have h11 := h 1 1
  have h01 := h 0 1
  simp only [↓reduceIte, Fin.reduceEq, and_self, and_false, false_and] at h00 h11 h01
  norm_num at h00 h11 h01
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma sqWitness_solution_strain_eq (u : SobolevH1Vec unitSquare2)
    (hnu0 : (0 : ℝ) ≤ 1 / 4) (hnu1 : (1 / 4 : ℝ) < 1 / 2)
    (hu : ∀ a b : Fin 2,
      heteroElasticBilin (isotropicCrystalField 2 1 (1 / 4) one_pos hnu0 hnu1) u
          (basisTestH1Vec a b) =
        tractionPairingL (by norm_num) isBoundedLipschitzDomain_unitSquare2 (sqΓtop ∪ sqΓbot)
          sqWitnessTraction (basisTestH1Vec a b)) (i j : Fin 2) :
    ∫ x in (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))), sobolevSymmStrainL u i j x =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  obtain ⟨hE00, hE11, hE01⟩ := solve_sq_strain_system_fn
    (fun a b ↦ ∫ x in (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))), sobolevSymmStrainL u a b x)
    fun a b ↦ (heteroElasticBilin_iso_basisTestH1Vec one_pos hnu0 hnu1 u a b).symm.trans
      ((hu a b).trans (sqWitnessTraction_pairing_basis a b))
  have hE10 : ∫ x in (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))),
      sobolevSymmStrainL u 1 0 x = 0 := by
    have hae : (sobolevSymmStrainL u 1 0 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))]
        (sobolevSymmStrainL u 0 1 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      rw [sobolevSymmStrainL_symm u 0 1]
    rw [integral_congr_ae hae]; exact hE01
  rw [Matrix.one_apply]
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · exact hE00
  · have hj1 : j = 1 := by omega
    subst hj1; simpa only [Fin.reduceEq, ↓reduceIte] using hE01
  · have hi1 : i = 1 := by omega
    subst hi1; simpa only [Fin.reduceEq, ↓reduceIte] using hE10
  · have hi1 : i = 1 := by omega
    have hj1 : j = 1 := by omega
    subst hi1; subst hj1; simpa only [↓reduceIte] using hE11

private lemma sqWitness_forwardStrainOp_eq :
    forwardStrainOp (by norm_num) isBoundedLipschitzDomain_unitSquare2 isConnected_unitSquare2
        (isotropicCrystalField 2 1 (1 / 4) one_pos (by norm_num) (by norm_num))
        (sqΓtop ∪ sqΓbot) (fun _ : Fin 1 ↦ (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))))
        (fun _ ↦ unitSquare2.isOpen.measurableSet) sqWitnessTraction =
      fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext g i j
  fin_cases g
  rw [forwardStrainOp_apply, grainAvgOp_apply, grainAvgEntryL_apply, inter_self]
  exact sqWitness_solution_strain_eq _ (by norm_num) (by norm_num) (fun a b ↦
    elasticSolutionOp_weak_full (by norm_num) isBoundedLipschitzDomain_unitSquare2
      isConnected_unitSquare2 _ (sqΓtop ∪ sqΓbot)
      (admissibleTractionSet_subset_equilibrated isBoundedLipschitzDomain_unitSquare2
        sqΓtop sqΓbot sqΓtop_measurable sqΓbot_measurable (EuclideanSpace.single 1 1) (4 / 5)
        sqWitnessTraction_admissible)
      (basisTestH1Vec a b)) i j

/-- **Erratum 4 witness (`hedm_strain_recovery.tex:120`)**: on the open unit square
`Ω = (-1, 1)² ⊆ ℝ²` with a single homogeneous isotropic grain (`Ng = 1`, `Y = 1 > 0`,
`ν = 1/4 > 0`), disjoint top and bottom traction edges `Γt_top = [-1, 1] × {1}` and
`Γt_bot = [-1, 1] × {-1}` (so lateral edges `{-1, 1} × (-1, 1)` are traction-free), axial unit
vector `e = (0, 1)`, observed nonzero hydrostatic strain `E 0 = I`, and compatible axial load
`F = (2 λ + Y / (1 + ν)) / 2 = 4 / 5`, there exist an equilibrated traction `t ∈ 𝒯_F` (with
tangential shear end tractions) and a corresponding weak Neumann elasticity solution
`u = 𝒮(t) ∈ H¹(Ω; ℝ²)` attaining `E 0 = I`. -/
theorem erratum_hydrostatic_compatible_existence_witness :
    let hΩ : IsBoundedLipschitzDomain (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) :=
      isBoundedLipschitzDomain_unitSquare2
    let hconn : IsConnected (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) :=
      isConnected_unitSquare2
    let C := isotropicCrystalField 2 1 (1 / 4) one_pos (by norm_num) (by norm_num)
    let Γt_top : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1 ∧ x 1 = 1}
    let Γt_bot : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1 ∧ x 1 = -1}
    let hTop : MeasurableSet Γt_top :=
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
          continuous_const).inter
        (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
          continuous_const) |>.measurableSet
    let hBot : MeasurableSet Γt_bot :=
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
          continuous_const).inter
        (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
          continuous_const) |>.measurableSet
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let grains : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)))
    let hgrains : ∀ g : Fin 1, MeasurableSet (grains g) := fun _ ↦ unitSquare2.isOpen.measurableSet
    let F : ℝ := (4 : ℝ) / 5
    let E : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    Γt_top ⊆ frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Γt_bot ⊆ frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Disjoint Γt_top Γt_bot ∧
      (continuousAdmissibleTractionsFor (by norm_num) hΩ hconn C Γt_top Γt_bot hTop hBot e
        grains hgrains F E).Nonempty ∧
      (continuousAdmissibleDisplacements (by norm_num) hΩ hconn C Γt_top Γt_bot hTop hBot e
        grains hgrains F E).Nonempty := by
  dsimp only
  let hΩ := isBoundedLipschitzDomain_unitSquare2
  let hconn := isConnected_unitSquare2
  let C := isotropicCrystalField 2 1 (1 / 4) one_pos (by norm_num) (by norm_num)
  let Γt := sqΓtop ∪ sqΓbot
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have ht_adm : sqWitnessTraction ∈ admissibleTractionSet hΩ sqΓtop sqΓbot
      sqΓtop_measurable sqΓbot_measurable e (4 / 5) := sqWitnessTraction_admissible
  have hforw := sqWitness_forwardStrainOp_eq
  have htop_fr : sqΓtop ⊆ frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦ by
    rw [frontier_unitSquare2, mem_ofPred_eq]
    exact ⟨hx.1, by rw [hx.2]; norm_num, Or.inr (by rw [hx.2]; norm_num)⟩
  have hbot_fr : sqΓbot ⊆ frontier (unitSquare2 : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦ by
    rw [frontier_unitSquare2, mem_ofPred_eq]
    exact ⟨hx.1, by rw [hx.2]; norm_num, Or.inr (by rw [hx.2]; norm_num)⟩
  refine ⟨htop_fr, hbot_fr, sqΓtop_bot_disjoint, ⟨sqWitnessTraction, ?_⟩,
    ⟨elasticSolutionOp (by norm_num) hΩ hconn C Γt sqWitnessTraction, ?_⟩⟩
  · exact (mem_continuousAdmissibleTractionsFor_iff (by norm_num) hΩ hconn C sqWitnessTraction).mpr
      ⟨ht_adm, hforw⟩
  · refine (mem_continuousAdmissibleDisplacements_iff (by norm_num) hΩ hconn C _).mpr
      ⟨sqWitnessTraction, ht_adm, rfl, ?_⟩
    rw [← forwardStrainOp_apply]; exact hforw

end HydrostaticWitness

end Papers.arxiv_2505_00834
