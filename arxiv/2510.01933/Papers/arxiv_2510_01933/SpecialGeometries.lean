module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thor Catteau, Benjamin Glancy, Allen
   Holder, Angela Milkowski, Alexa Renner, Connor Tasik, Rebecca Testa, "Central Path Art",
   arXiv:2510.01933 (v1), https://arxiv.org/abs/2510.01933v1, DOI:
   https://doi.org/10.1080/17513472.2026.2713542. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01933.NewtonAndGeometry

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Special Three-Dimensional and Spherical Central Paths (Subsection 3.2 & Section 4.2)

Formalization of Theorem 6 (Subsection 3.2) and the Euclidean unit
ball/disc central path characterization (Section 4.2) of Catteau, Glancy,
Holder, Milkowski, Renner, Tasik, and Testa, *Central Path Art* (`arXiv:2510.01933v1`):

1. **Equivalence of central paths in a cylinder and a rotated box (Theorem 6)**: `box3DG`,
   `cylinder3DG`, `cylinderRotation`, and
   `cylinder_centralPath_eq_rotated_box`.
2. **Explicit central path and closure in the Euclidean unit ball/disc (Section 4.2)**:
   `unitBallG`, `unitBallPoint`, `mem_centralPath_unitBall_iff`, and
   `closure_centralPath_unitBall_eq`.
-/

public section

namespace Papers.arxiv_2510_01933

open Filter Set
open scoped Matrix Topology BigOperators

/-! ### 12. Cylinder and Rotated Box Equivalence (Theorem 6, Subsection 3.2) -/

section CylinderTheorem

/-- Constraint map $G^1(x)$ of the axis-aligned box $[-b_1, b_1] \times [-b_2, b_2] \times
[-b_3, b_3]$ in $\mathbb{R}^3$ (lines 1075–1077). -/
def box3DG (b₁ b₂ b₃ : ℝ) (x : Fin 3 → ℝ) : Fin 6 → ℝ
  | 0 => x 0 - b₁
  | 1 => x 1 - b₂
  | 2 => x 2 - b₃
  | 3 => -x 0 - b₁
  | 4 => -x 1 - b₂
  | 5 => -x 2 - b₃

/-- Constraint map $G^2(x) = (x_1 - b_1, -x_1 - b_1, x_2^2 + x_3^2 - b_2^2)^T$ of the right
circular cylinder in $\mathbb{R}^3$ (lines 1087–1089). -/
def cylinder3DG (b₁ b₂ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => x 0 - b₁
  | 1 => -x 0 - b₁
  | 2 => x 1 ^ 2 + x 2 ^ 2 - b₂ ^ 2

/-- Rotation matrix $R$ in the $(x_2, x_3)$-plane from Theorem 6
(`CentralPathArt_arXiv.tex:1113-1118`), with $r = \sqrt{c_2^2 + c_3^2} > 0$. -/
noncomputable def cylinderRotation (c₂ c₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, 2 => 0
  | 1, 0 => 0
  | 1, 1 => c₂ / Real.sqrt (c₂ ^ 2 + c₃ ^ 2)
  | 1, 2 => c₃ / Real.sqrt (c₂ ^ 2 + c₃ ^ 2)
  | 2, 0 => 0
  | 2, 1 => -c₃ / Real.sqrt (c₂ ^ 2 + c₃ ^ 2)
  | 2, 2 => c₂ / Real.sqrt (c₂ ^ 2 + c₃ ^ 2)

/-- Orthogonality $R R^T = I$ of the $(x_2, x_3)$-plane rotation matrix $R$. -/
theorem cylinderRotation_mul_transpose {c₂ c₃ : ℝ} (hc : c₂ ≠ 0 ∨ c₃ ≠ 0) :
    cylinderRotation c₂ c₃ * (cylinderRotation c₂ c₃)ᵀ = 1 := by
  have hr2 : 0 < c₂ ^ 2 + c₃ ^ 2 := by
    rcases hc with h2 | h3 <;> positivity
  have hsq : Real.sqrt (c₂ ^ 2 + c₃ ^ 2) ^ 2 = c₂ ^ 2 + c₃ ^ 2 := Real.sq_sqrt hr2.le
  have hr_ne : Real.sqrt (c₂ ^ 2 + c₃ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [cylinderRotation, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · field_simp [hr_ne]
    nlinarith
  · field_simp [hr_ne]; ring
  · norm_num
  · field_simp [hr_ne]; ring
  · field_simp [hr_ne]
    nlinarith

/-- Determinant of $R$ equals $1$. -/
theorem cylinderRotation_det {c₂ c₃ : ℝ} (hc : c₂ ≠ 0 ∨ c₃ ≠ 0) :
    (cylinderRotation c₂ c₃).det = 1 := by
  have hr2 : 0 < c₂ ^ 2 + c₃ ^ 2 := by
    rcases hc with h2 | h3 <;> positivity
  have hsq : Real.sqrt (c₂ ^ 2 + c₃ ^ 2) ^ 2 = c₂ ^ 2 + c₃ ^ 2 := Real.sq_sqrt hr2.le
  have hr_ne : Real.sqrt (c₂ ^ 2 + c₃ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
  simp only [cylinderRotation, Matrix.det_fin_three]
  field_simp [hr_ne]
  nlinarith

/-- Inverse of $R$ equals $R^T$. -/
theorem cylinderRotation_inv {c₂ c₃ : ℝ} (hc : c₂ ≠ 0 ∨ c₃ ≠ 0) :
    (cylinderRotation c₂ c₃)⁻¹ = (cylinderRotation c₂ c₃)ᵀ := by
  have hunit : IsUnit (cylinderRotation c₂ c₃).det := by
    rw [cylinderRotation_det hc]; exact isUnit_one
  calc (cylinderRotation c₂ c₃)⁻¹
    _ = (cylinderRotation c₂ c₃)⁻¹ * (cylinderRotation c₂ c₃ * (cylinderRotation c₂ c₃)ᵀ) := by
      rw [cylinderRotation_mul_transpose hc, Matrix.mul_one]
    _ = ((cylinderRotation c₂ c₃)⁻¹ * cylinderRotation c₂ c₃) * (cylinderRotation c₂ c₃)ᵀ := by
      rw [Matrix.mul_assoc]
    _ = (cylinderRotation c₂ c₃)ᵀ := by
      rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

/-- Action of $R$ on $c = (c_1, c_2, c_3)^T$: $R c = (c_1, \sqrt{c_2^2 + c_3^2}, 0)^T$
(line 1177). -/
theorem cylinderRotation_mulVec_c {c₁ c₂ c₃ : ℝ} (hc : c₂ ≠ 0 ∨ c₃ ≠ 0) :
    cylinderRotation c₂ c₃ *ᵥ ![c₁, c₂, c₃] = ![c₁, Real.sqrt (c₂ ^ 2 + c₃ ^ 2), 0] := by
  have hr2 : 0 < c₂ ^ 2 + c₃ ^ 2 := by
    rcases hc with h2 | h3 <;> positivity
  have hsq : Real.sqrt (c₂ ^ 2 + c₃ ^ 2) ^ 2 = c₂ ^ 2 + c₃ ^ 2 := Real.sq_sqrt hr2.le
  have hr_ne : Real.sqrt (c₂ ^ 2 + c₃ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cylinderRotation, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · ring
  · field_simp [hr_ne]
    nlinarith
  · field_simp [hr_ne]; ring

private lemma box1D_kkt_iff {b a μ x s₁ s₂ y₁ y₂ : ℝ} (hb : 0 < b) (ha : a ≠ 0) (hμ : 0 < μ) :
    (x + s₁ = b ∧ -x + s₂ = b ∧ y₁ - y₂ = a ∧ s₁ * y₁ = μ ∧ s₂ * y₂ = μ ∧
      0 < s₁ ∧ 0 < s₂ ∧ 0 < y₁ ∧ 0 < y₂) ↔
      (x = (-μ + Real.sqrt (μ ^ 2 + a ^ 2 * b ^ 2)) / a ∧
        s₁ = b - x ∧ s₂ = b + x ∧ y₁ = μ / s₁ ∧ y₂ = μ / s₂) := by
  have hdisc_pos : 0 < μ ^ 2 + a ^ 2 * b ^ 2 := by positivity
  have hsq_disc : Real.sqrt (μ ^ 2 + a ^ 2 * b ^ 2) ^ 2 = μ ^ 2 + a ^ 2 * b ^ 2 :=
    Real.sq_sqrt hdisc_pos.le
  constructor
  · rintro ⟨hf1, hf2, hd, hc1, hc2, hs1, hs2, _, _⟩
    have hs1_eq : s₁ = b - x := by linarith
    have hs2_eq : s₂ = b + x := by linarith
    have hy1_eq : y₁ = μ / s₁ := eq_div_of_mul_eq hs1.ne' (by linarith)
    have hy2_eq : y₂ = μ / s₂ := eq_div_of_mul_eq hs2.ne' (by linarith)
    have hquad : a * x ^ 2 + 2 * μ * x - b ^ 2 * a = 0 := by
      rw [hy1_eq, hy2_eq] at hd
      field_simp [hs1.ne', hs2.ne'] at hd
      rw [hs1_eq, hs2_eq] at hd
      linarith
    have hx_lt : -b < x ∧ x < b := ⟨by linarith, by linarith⟩
    have hx_eq : x = (-μ + Real.sqrt (μ ^ 2 + a ^ 2 * b ^ 2)) / a := by
      have hfactor : (a * x + μ - Real.sqrt (μ ^ 2 + a ^ 2 * b ^ 2)) *
          (a * x + μ + Real.sqrt (μ ^ 2 + a ^ 2 * b ^ 2)) = 0 := by
        calc (a * x + μ - Real.sqrt (μ ^ 2 + a ^ 2 * b ^ 2)) *
              (a * x + μ + Real.sqrt (μ ^ 2 + a ^ 2 * b ^ 2))
          _ = a * (a * x ^ 2 + 2 * μ * x - b ^ 2 * a) +
                (μ ^ 2 + a ^ 2 * b ^ 2 - Real.sqrt (μ ^ 2 + a ^ 2 * b ^ 2) ^ 2) := by ring
          _ = 0 := by rw [hquad, hsq_disc]; ring
      rcases mul_eq_zero.mp hfactor with hpos_root | hneg_root
      · rw [eq_div_iff ha]; linarith
      · exfalso
        have habs_lt : |a * x| < |a| * b := by
          rw [abs_mul]
          exact mul_lt_mul_of_pos_left (abs_lt.mpr hx_lt) (abs_pos.mpr ha)
        have hsqrt_gt_ab : |a| * b < Real.sqrt (μ ^ 2 + a ^ 2 * b ^ 2) := by
          refine Real.lt_sqrt_of_sq_lt ?_
          rw [mul_pow, sq_abs]
          linarith [sq_pos_of_pos hμ]
        have hneg_val : a * x = -(μ + Real.sqrt (μ ^ 2 + a ^ 2 * b ^ 2)) := by linarith
        have habs_eq : |a * x| = μ + Real.sqrt (μ ^ 2 + a ^ 2 * b ^ 2) := by
          rw [hneg_val, abs_neg, abs_of_pos (by positivity)]
        linarith
    exact ⟨hx_eq, hs1_eq, hs2_eq, hy1_eq, hy2_eq⟩
  · rintro ⟨hx, hs1, hs2, hy1, hy2⟩
    have hax : a * x = -μ + Real.sqrt (μ ^ 2 + a ^ 2 * b ^ 2) := by
      rw [hx, mul_div_cancel₀ _ ha]
    have hx_bounds : -b < x ∧ x < b := by
      have hax_pos : 0 < a * x := by
        have hpos_ab : 0 < a ^ 2 * b ^ 2 := by positivity
        have hgt : μ < Real.sqrt (μ ^ 2 + a ^ 2 * b ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
        linarith
      have hax_lt : a * x < |a| * b := by
        have hsqrt_lt : Real.sqrt (μ ^ 2 + a ^ 2 * b ^ 2) < μ + |a| * b := by
          refine (Real.sqrt_lt' (by positivity)).mpr ?_
          have hpos_term : 0 < 2 * μ * (|a| * b) := by positivity
          calc μ ^ 2 + a ^ 2 * b ^ 2
            _ = μ ^ 2 + (|a| * b) ^ 2 := by rw [mul_pow, sq_abs]
            _ < (μ + |a| * b) ^ 2 := by linarith
        linarith
      have habs_x_lt : |a| * |x| < |a| * b := by
        rw [← abs_mul, abs_of_pos hax_pos]
        exact hax_lt
      exact abs_lt.mp (lt_of_mul_lt_mul_left habs_x_lt (abs_nonneg a))
    have hs1_pos : 0 < s₁ := by linarith
    have hs2_pos : 0 < s₂ := by linarith
    have hy1_pos : 0 < y₁ := by rw [hy1]; exact div_pos hμ hs1_pos
    have hy2_pos : 0 < y₂ := by rw [hy2]; exact div_pos hμ hs2_pos
    refine ⟨by linarith, by linarith, ?_, ?_, ?_, hs1_pos, hs2_pos, hy1_pos, hy2_pos⟩
    · have hquad : a * x ^ 2 + 2 * μ * x - b ^ 2 * a = 0 := by
        have hsq_ax : (a * x + μ) ^ 2 = μ ^ 2 + a ^ 2 * b ^ 2 := by
          calc (a * x + μ) ^ 2
            _ = Real.sqrt (μ ^ 2 + a ^ 2 * b ^ 2) ^ 2 := by rw [hax]; ring
            _ = μ ^ 2 + a ^ 2 * b ^ 2 := hsq_disc
        have hmul_a : a * (a * x ^ 2 + 2 * μ * x - b ^ 2 * a) = 0 := by
          calc a * (a * x ^ 2 + 2 * μ * x - b ^ 2 * a)
            _ = (a * x + μ) ^ 2 - (μ ^ 2 + a ^ 2 * b ^ 2) := by ring
            _ = 0 := by linarith
        exact (mul_eq_zero.mp hmul_a).resolve_left ha
      rw [hy1, hy2, hs1, hs2]
      have hne1 : b - x ≠ 0 := by linarith
      have hne2 : b + x ≠ 0 := by linarith
      rw [div_sub_div _ _ hne1 hne2, div_eq_iff (mul_ne_zero hne1 hne2)]
      linarith
    · rw [hy1]; exact mul_div_cancel₀ μ hs1_pos.ne'
    · rw [hy2]; exact mul_div_cancel₀ μ hs2_pos.ne'

private lemma box1D_kkt_zero_iff {b μ x s₁ s₂ y₁ y₂ : ℝ} (hb : 0 < b) (hμ : 0 < μ) :
    (x + s₁ = b ∧ -x + s₂ = b ∧ y₁ - y₂ = 0 ∧ s₁ * y₁ = μ ∧ s₂ * y₂ = μ ∧
      0 < s₁ ∧ 0 < s₂ ∧ 0 < y₁ ∧ 0 < y₂) ↔
      (x = 0 ∧ s₁ = b ∧ s₂ = b ∧ y₁ = μ / b ∧ y₂ = μ / b) := by
  constructor
  · rintro ⟨hf1, hf2, hd, hc1, hc2, hs1, hs2, hy1, hy2⟩
    have hy_eq : y₁ = y₂ := by linarith
    have hs_eq : s₁ = s₂ := by
      have hmul : (s₁ - s₂) * y₁ = 0 := by rw [sub_mul, hc1, hy_eq, hc2, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hy1.ne')
    have hx_eq : x = 0 := by linarith
    have hs1_b : s₁ = b := by linarith
    have hs2_b : s₂ = b := by linarith
    refine ⟨hx_eq, hs1_b, hs2_b, ?_, ?_⟩
    · rw [hs1_b, mul_comm] at hc1
      exact eq_div_of_mul_eq hb.ne' hc1
    · rw [hs2_b, mul_comm] at hc2
      exact eq_div_of_mul_eq hb.ne' hc2
  · rintro ⟨hx, hs1, hs2, hy1, hy2⟩
    refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs1, hy1]; exact mul_div_cancel₀ μ hb.ne'
    · rw [hs2, hy2]; exact mul_div_cancel₀ μ hb.ne'
    · linarith
    · linarith
    · rw [hy1]; exact div_pos hμ hb
    · rw [hy2]; exact div_pos hμ hb

private noncomputable def box1DPoint (b a μ : ℝ) : ℝ :=
  if a = 0 then 0 else (-μ + Real.sqrt (μ ^ 2 + a ^ 2 * b ^ 2)) / a

private lemma box1D_kkt_any_iff {b a μ x s₁ s₂ y₁ y₂ : ℝ} (hb : 0 < b) (hμ : 0 < μ) :
    (x + s₁ = b ∧ -x + s₂ = b ∧ y₁ - y₂ = a ∧ s₁ * y₁ = μ ∧ s₂ * y₂ = μ ∧
      0 < s₁ ∧ 0 < s₂ ∧ 0 < y₁ ∧ 0 < y₂) ↔
      (x = box1DPoint b a μ ∧ s₁ = b - x ∧ s₂ = b + x ∧ y₁ = μ / s₁ ∧ y₂ = μ / s₂) := by
  by_cases ha : a = 0
  · subst ha
    simp only [box1DPoint, ↓reduceIte, box1D_kkt_zero_iff hb hμ]
    constructor
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      simp
    · rintro ⟨rfl, hs1, hs2, hy1, hy2⟩
      simp_all
  · simp only [box1DPoint, ha, ↓reduceIte]
    exact box1D_kkt_iff hb ha hμ

private lemma jac_box3DG (b₁ b₂ b₃ : ℝ) (x : Fin 3 → ℝ) (i : Fin 6) (j : Fin 3) :
    jac (box3DG b₁ b₂ b₃) x i j =
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => 1
      | 3, 0 | 4, 1 | 5, 2 => -1
      | _, _ => 0 := by
  rw [jac_apply]
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0 - b₁) (ContinuousLinearMap.proj 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.sub_const b₁
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1 - b₂) (ContinuousLinearMap.proj 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.sub_const b₂
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2 - b₃) (ContinuousLinearMap.proj 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.sub_const b₃
  have h3 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ -y 0 - b₁) (-(ContinuousLinearMap.proj 0)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.neg.sub_const b₁
  have h4 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ -y 1 - b₂) (-(ContinuousLinearMap.proj 1)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.neg.sub_const b₂
  have h5 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ -y 2 - b₃) (-(ContinuousLinearMap.proj 2)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.neg.sub_const b₃
  fin_cases i <;> fin_cases j <;>
    simp [box3DG, h0.fderiv, h1.fderiv, h2.fderiv, h3.fderiv, h4.fderiv, h5.fderiv]

private lemma jac_cylinder3DG (b₁ b₂ : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    jac (cylinder3DG b₁ b₂) x i j =
      match i, j with
      | 0, 0 => 1
      | 1, 0 => -1
      | 2, 1 => 2 * x 1
      | 2, 2 => 2 * x 2
      | _, _ => 0 := by
  rw [jac_apply]
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0 - b₁)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).hasFDerivAt.sub_const
      b₁
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ -y 0 - b₁)
      (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3))) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
      (0 : Fin 3)).hasFDerivAt.neg.sub_const b₁
  have hp1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1 ^ 2)
      ((2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)) x := by
    have hp : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)).hasFDerivAt
    have hm := hp.mul hp
    change HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1 * y 1) _ x at hm
    simpa [sq, two_mul, add_smul] using hm
  have hp2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2 ^ 2)
      ((2 * x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)) x := by
    have hp : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)).hasFDerivAt
    have hm := hp.mul hp
    change HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2 * y 2) _ x at hm
    simpa [sq, two_mul, add_smul] using hm
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1 ^ 2 + y 2 ^ 2 - b₂ ^ 2)
      ((2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3) +
        (2 * x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)) x :=
    (hp1.add hp2).sub_const (b₂ ^ 2)
  fin_cases i <;> fin_cases j <;>
    simp [cylinder3DG, h0.fderiv, h1.fderiv, h2.fderiv]

private noncomputable def box3DPoint (b₁ b₂ c₁ r μ : ℝ) : Fin 3 → ℝ
  | 0 => box1DPoint b₁ c₁ μ
  | 1 => (-μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2)) / r
  | 2 => 0

private lemma mem_centralPath_box3DG_iff {b₁ b₂ b₃ c₁ r : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hr : r ≠ 0)
    (x : Fin 3 → ℝ) :
    x ∈ centralPath (box3DG b₁ b₂ b₃) ![c₁, r, 0] ↔
      ∃ μ > 0, x = box3DPoint b₁ b₂ c₁ r μ := by
  simp only [centralPath_def, kktSystem_def, Set.mem_ofPred]
  constructor
  · rintro ⟨μ, hμ, s, y, hdual, hfeas, hcomp, hs, hy⟩
    have hk1 : x 0 + s 0 = b₁ ∧ -x 0 + s 3 = b₁ ∧ y 0 - y 3 = c₁ ∧
        s 0 * y 0 = μ ∧ s 3 * y 3 = μ ∧ 0 < s 0 ∧ 0 < s 3 ∧ 0 < y 0 ∧ 0 < y 3 := by
      refine ⟨?_, ?_, ?_, hcomp 0, hcomp 3, hs 0, hs 3, hy 0, hy 3⟩
      · have := congr_fun hfeas 0
        dsimp only [Pi.add_apply, Pi.zero_apply, box3DG] at this; linarith
      · have := congr_fun hfeas 3
        dsimp only [Pi.add_apply, Pi.zero_apply, box3DG] at this; linarith
      · have h0 := congr_fun hdual 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.transpose_apply,
          jac_box3DG, Matrix.cons_val_zero] at h0
        linarith
    have hk2 : x 1 + s 1 = b₂ ∧ -x 1 + s 4 = b₂ ∧ y 1 - y 4 = r ∧
        s 1 * y 1 = μ ∧ s 4 * y 4 = μ ∧ 0 < s 1 ∧ 0 < s 4 ∧ 0 < y 1 ∧ 0 < y 4 := by
      refine ⟨?_, ?_, ?_, hcomp 1, hcomp 4, hs 1, hs 4, hy 1, hy 4⟩
      · have := congr_fun hfeas 1
        dsimp only [Pi.add_apply, Pi.zero_apply, box3DG] at this; linarith
      · have := congr_fun hfeas 4
        dsimp only [Pi.add_apply, Pi.zero_apply, box3DG] at this; linarith
      · have h1 := congr_fun hdual 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.transpose_apply,
          jac_box3DG, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        linarith
    have hx0 := ((box1D_kkt_any_iff hb₁ hμ).mp hk1).1
    have hx1 := ((box1D_kkt_iff hb₂ hr hμ).mp hk2).1
    have hx2 : x 2 = 0 := by
      have hf2 : x 2 + s 2 = b₃ := by
        have := congr_fun hfeas 2
        dsimp only [Pi.add_apply, Pi.zero_apply, box3DG] at this; linarith
      have hf5 : -x 2 + s 5 = b₃ := by
        have := congr_fun hfeas 5
        dsimp only [Pi.add_apply, Pi.zero_apply, box3DG] at this; linarith
      have hd2 : y 2 - y 5 = 0 := by
        have h2 := congr_fun hdual 2
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.transpose_apply,
          jac_box3DG, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
        linarith
      have hc2 := hcomp 2; have hc5 := hcomp 5
      nlinarith [hs 2, hs 5, hy 2, hy 5]
    refine ⟨μ, hμ, ?_⟩
    ext i; fin_cases i <;> simp [box3DPoint, hx0, hx1, hx2]
  · rintro ⟨μ, hμ, rfl⟩
    rcases (box1D_kkt_any_iff (b := b₁) (a := c₁) (μ := μ)
        (x := box3DPoint b₁ b₂ c₁ r μ 0)
        (s₁ := b₁ - box3DPoint b₁ b₂ c₁ r μ 0) (s₂ := b₁ + box3DPoint b₁ b₂ c₁ r μ 0)
        (y₁ := μ / (b₁ - box3DPoint b₁ b₂ c₁ r μ 0))
        (y₂ := μ / (b₁ + box3DPoint b₁ b₂ c₁ r μ 0)) hb₁ hμ).mpr
        ⟨rfl, rfl, rfl, rfl, rfl⟩ with
      ⟨_, _, hd03, hc0, hc3, hs0_pos, hs3_pos, hy0_pos, hy3_pos⟩
    rcases (box1D_kkt_iff (b := b₂) (a := r) (μ := μ)
        (x := box3DPoint b₁ b₂ c₁ r μ 1)
        (s₁ := b₂ - box3DPoint b₁ b₂ c₁ r μ 1) (s₂ := b₂ + box3DPoint b₁ b₂ c₁ r μ 1)
        (y₁ := μ / (b₂ - box3DPoint b₁ b₂ c₁ r μ 1))
        (y₂ := μ / (b₂ + box3DPoint b₁ b₂ c₁ r μ 1)) hb₂ hr hμ).mpr
        ⟨rfl, rfl, rfl, rfl, rfl⟩ with
      ⟨_, _, hd14, hc1, hc4, hs1_pos, hs4_pos, hy1_pos, hy4_pos⟩
    let s : Fin 6 → ℝ
      | 0 => b₁ - box3DPoint b₁ b₂ c₁ r μ 0
      | 1 => b₂ - box3DPoint b₁ b₂ c₁ r μ 1
      | 2 => b₃
      | 3 => b₁ + box3DPoint b₁ b₂ c₁ r μ 0
      | 4 => b₂ + box3DPoint b₁ b₂ c₁ r μ 1
      | 5 => b₃
    let y : Fin 6 → ℝ
      | 0 => μ / (b₁ - box3DPoint b₁ b₂ c₁ r μ 0)
      | 1 => μ / (b₂ - box3DPoint b₁ b₂ c₁ r μ 1)
      | 2 => μ / b₃
      | 3 => μ / (b₁ + box3DPoint b₁ b₂ c₁ r μ 0)
      | 4 => μ / (b₂ + box3DPoint b₁ b₂ c₁ r μ 1)
      | 5 => μ / b₃
    refine ⟨μ, hμ, s, y, ?_, ?_, ?_, ?_, ?_⟩
    · ext j; fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Matrix.transpose_apply, jac_box3DG, y, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
        linarith
    · ext i; fin_cases i <;>
        simp only [Pi.add_apply, Pi.zero_apply, box3DG, s, box3DPoint] <;> ring
    · intro i; fin_cases i <;> simp only [s, y]
      all_goals first | exact hc0 | exact hc1 | exact hc3 | exact hc4 |
        exact mul_div_cancel₀ μ hb₃.ne'
    · intro i; fin_cases i <;> simp only [s]
      all_goals first | exact hs0_pos | exact hs1_pos | exact hb₃ |
        exact hs3_pos | exact hs4_pos
    · intro i; fin_cases i <;> simp only [y]
      all_goals first | exact hy0_pos | exact hy1_pos | exact div_pos hμ hb₃ |
        exact hy3_pos | exact hy4_pos

private lemma mem_centralPath_cylinder3DG_mp {b₁ b₂ c₁ c₂ c₃ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₂₃ : c₂ ≠ 0 ∨ c₃ ≠ 0)
    (z : Fin 3 → ℝ) (hz : z ∈ centralPath (cylinder3DG b₁ b₂) ![c₁, c₂, c₃]) :
    ∃ μ > 0, z = (cylinderRotation c₂ c₃)⁻¹ *ᵥ
      box3DPoint b₁ b₂ c₁ (Real.sqrt (c₂ ^ 2 + c₃ ^ 2)) μ := by
  let R := cylinderRotation c₂ c₃
  let r := Real.sqrt (c₂ ^ 2 + c₃ ^ 2)
  have hr2 : 0 < c₂ ^ 2 + c₃ ^ 2 := by
    rcases hc₂₃ with h2 | h3 <;> positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2
  have hsq_r : r ^ 2 = c₂ ^ 2 + c₃ ^ 2 := Real.sq_sqrt hr2.le
  have hRinv : R⁻¹ = Rᵀ := cylinderRotation_inv hc₂₃
  simp only [centralPath_def, kktSystem_def, Set.mem_ofPred] at hz
  rcases hz with ⟨μ, hμ, s, y, hdual, hfeas, hcomp, hs, hy⟩
  have hk1 : z 0 + s 0 = b₁ ∧ -z 0 + s 1 = b₁ ∧ y 0 - y 1 = c₁ ∧
      s 0 * y 0 = μ ∧ s 1 * y 1 = μ ∧ 0 < s 0 ∧ 0 < s 1 ∧ 0 < y 0 ∧ 0 < y 1 := by
    refine ⟨?_, ?_, ?_, hcomp 0, hcomp 1, hs 0, hs 1, hy 0, hy 1⟩
    · have := congr_fun hfeas 0
      dsimp only [Pi.add_apply, Pi.zero_apply, cylinder3DG] at this; linarith
    · have := congr_fun hfeas 1
      dsimp only [Pi.add_apply, Pi.zero_apply, cylinder3DG] at this; linarith
    · have h0 := congr_fun hdual 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        jac_cylinder3DG, Matrix.cons_val_zero] at h0
      linarith
  have hz0 := ((box1D_kkt_any_iff hb₁ hμ).mp hk1).1
  have hs2_eq : s 2 = b₂ ^ 2 - (z 1 ^ 2 + z 2 ^ 2) := by
    have := congr_fun hfeas 2
    dsimp only [Pi.add_apply, Pi.zero_apply, cylinder3DG] at this; linarith
  have hd1 : 2 * z 1 * y 2 = c₂ := by
    have h1 := congr_fun hdual 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      jac_cylinder3DG, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith
  have hd2 : 2 * z 2 * y 2 = c₃ := by
    have h2 := congr_fun hdual 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      jac_cylinder3DG, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
    linarith
  let α : ℝ := 2 * y 2
  have hα_pos : 0 < α := by positivity [hy 2]
  have hz1 : z 1 = c₂ / α := eq_div_of_mul_eq hα_pos.ne' (by linarith)
  have hz2 : z 2 = c₃ / α := eq_div_of_mul_eq hα_pos.ne' (by linarith)
  have hc2_comp : (b₂ ^ 2 - (z 1 ^ 2 + z 2 ^ 2)) * (α / 2) = μ := by
    have := hcomp 2; rw [hs2_eq] at this; dsimp [α]; linarith
  have hα_quad : b₂ ^ 2 * α ^ 2 - 2 * μ * α - r ^ 2 = 0 := by
    rw [hz1, hz2] at hc2_comp
    field_simp [hα_pos.ne'] at hc2_comp
    calc b₂ ^ 2 * α ^ 2 - 2 * μ * α - r ^ 2
      _ = (b₂ ^ 2 * α ^ 2 - (c₂ ^ 2 + c₃ ^ 2)) - 2 * μ * α := by rw [← hsq_r]; ring
      _ = 0 := by linarith
  have hdisc_pos : 0 < μ ^ 2 + r ^ 2 * b₂ ^ 2 := by positivity
  have hsq_disc : Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2) ^ 2 = μ ^ 2 + r ^ 2 * b₂ ^ 2 :=
    Real.sq_sqrt hdisc_pos.le
  have hpos_rb : 0 < r ^ 2 * b₂ ^ 2 := by positivity
  have hsqrt_gt : μ < Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hα_val : α = (μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2)) / b₂ ^ 2 := by
    have hfac : (b₂ ^ 2 * α - (μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2))) *
        (b₂ ^ 2 * α - (μ - Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2))) = 0 := by
      calc (b₂ ^ 2 * α - (μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2))) *
            (b₂ ^ 2 * α - (μ - Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2)))
        _ = b₂ ^ 2 * (b₂ ^ 2 * α ^ 2 - 2 * μ * α - r ^ 2) +
              (μ ^ 2 + r ^ 2 * b₂ ^ 2 - Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2) ^ 2) := by ring
        _ = 0 := by rw [hα_quad, hsq_disc]; ring
    rcases mul_eq_zero.mp hfac with hp | hn
    · field_simp [hb₂.ne']; linarith
    · exfalso
      have hpos1 : 0 < b₂ ^ 2 * α := by positivity
      linarith
  have hinv_α : 1 / α = (-μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2)) / r ^ 2 := by
    rw [hα_val, one_div_div]
    have hnum_ne : μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2) ≠ 0 := by positivity
    rw [div_eq_div_iff hnum_ne (pow_ne_zero 2 hr_pos.ne')]
    calc b₂ ^ 2 * r ^ 2
      _ = Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2) ^ 2 - μ ^ 2 := by rw [hsq_disc]; ring
      _ = (-μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2)) *
            (μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2)) := by ring
  refine ⟨μ, hμ, ?_⟩
  change z = R⁻¹ *ᵥ box3DPoint b₁ b₂ c₁ r μ
  rw [hRinv]
  ext i
  fin_cases i
  · simp [R, cylinderRotation, box3DPoint, hz0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp only [Fin.mk_one, R, cylinderRotation, box3DPoint, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.transpose_apply]
    rw [hz1, div_eq_mul_inv, ← one_div, hinv_α]
    field_simp [hr_pos.ne']; ring
  · simp only [Fin.reduceFinMk, R, cylinderRotation, box3DPoint, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.transpose_apply]
    rw [hz2, div_eq_mul_inv, ← one_div, hinv_α]
    field_simp [hr_pos.ne']; ring

private lemma mem_centralPath_cylinder3DG_mpr {b₁ b₂ c₁ c₂ c₃ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₂₃ : c₂ ≠ 0 ∨ c₃ ≠ 0)
    {μ : ℝ} (hμ : 0 < μ) :
    (cylinderRotation c₂ c₃)⁻¹ *ᵥ
      box3DPoint b₁ b₂ c₁ (Real.sqrt (c₂ ^ 2 + c₃ ^ 2)) μ ∈
        centralPath (cylinder3DG b₁ b₂) ![c₁, c₂, c₃] := by
  let R := cylinderRotation c₂ c₃
  let r := Real.sqrt (c₂ ^ 2 + c₃ ^ 2)
  have hr2 : 0 < c₂ ^ 2 + c₃ ^ 2 := by
    rcases hc₂₃ with h2 | h3 <;> positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2
  have hsq_r : r ^ 2 = c₂ ^ 2 + c₃ ^ 2 := Real.sq_sqrt hr2.le
  have hRinv : R⁻¹ = Rᵀ := cylinderRotation_inv hc₂₃
  let z := R⁻¹ *ᵥ box3DPoint b₁ b₂ c₁ r μ
  change z ∈ centralPath (cylinder3DG b₁ b₂) ![c₁, c₂, c₃]
  simp only [centralPath_def, kktSystem_def, Set.mem_ofPred]
  have hdisc_pos : 0 < μ ^ 2 + r ^ 2 * b₂ ^ 2 := by positivity
  have hsq_disc : Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2) ^ 2 = μ ^ 2 + r ^ 2 * b₂ ^ 2 :=
    Real.sq_sqrt hdisc_pos.le
  have hz0 : z 0 = box3DPoint b₁ b₂ c₁ r μ 0 := by
    dsimp [z]; rw [hRinv]
    simp [R, cylinderRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hz1 : z 1 = c₂ * ((-μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2)) / r ^ 2) := by
    dsimp [z]; rw [hRinv]
    simp only [R, cylinderRotation, box3DPoint, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.transpose_apply]
    field_simp [hr_pos.ne']; ring
  have hz2 : z 2 = c₃ * ((-μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2)) / r ^ 2) := by
    dsimp [z]; rw [hRinv]
    simp only [R, cylinderRotation, box3DPoint, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.transpose_apply]
    field_simp [hr_pos.ne']; ring
  rcases (box1D_kkt_any_iff (b := b₁) (a := c₁) (μ := μ)
      (x := box3DPoint b₁ b₂ c₁ r μ 0)
      (s₁ := b₁ - box3DPoint b₁ b₂ c₁ r μ 0) (s₂ := b₁ + box3DPoint b₁ b₂ c₁ r μ 0)
      (y₁ := μ / (b₁ - box3DPoint b₁ b₂ c₁ r μ 0))
      (y₂ := μ / (b₁ + box3DPoint b₁ b₂ c₁ r μ 0)) hb₁ hμ).mpr
      ⟨rfl, rfl, rfl, rfl, rfl⟩ with
    ⟨_, _, hd01, hc0, hc1, hs0_pos, hs1_pos, hy0_pos, hy1_pos⟩
  have hrad : z 1 ^ 2 + z 2 ^ 2 =
      ((-μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2)) / r) ^ 2 := by
    rw [hz1, hz2]
    calc (c₂ * ((-μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2)) / r ^ 2)) ^ 2 +
          (c₃ * ((-μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2)) / r ^ 2)) ^ 2
      _ = (c₂ ^ 2 + c₃ ^ 2) * (-μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2)) ^ 2 / r ^ 4 := by ring
      _ = r ^ 2 * (-μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2)) ^ 2 / r ^ 4 := by rw [← hsq_r]
      _ = ((-μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2)) / r) ^ 2 := by
        field_simp [hr_pos.ne']
  have hs2_val : b₂ ^ 2 - (z 1 ^ 2 + z 2 ^ 2) =
      (2 * μ * (-μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2))) / r ^ 2 := by
    rw [hrad]
    calc b₂ ^ 2 - ((-μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2)) / r) ^ 2
      _ = (r ^ 2 * b₂ ^ 2 + μ ^ 2 - Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2) ^ 2 +
            2 * μ * (-μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2))) / r ^ 2 := by
        field_simp [hr_pos.ne']; ring
      _ = (2 * μ * (-μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2))) / r ^ 2 := by
        rw [hsq_disc]; ring
  have hpos_rb : 0 < r ^ 2 * b₂ ^ 2 := by positivity
  have hnum_pos : 0 < -μ + Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2) := by
    have hgt : μ < Real.sqrt (μ ^ 2 + r ^ 2 * b₂ ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by linarith)
    linarith
  have hs2_pos : 0 < b₂ ^ 2 - (z 1 ^ 2 + z 2 ^ 2) := by
    rw [hs2_val]; positivity
  let s : Fin 3 → ℝ
    | 0 => b₁ - z 0
    | 1 => b₁ + z 0
    | 2 => b₂ ^ 2 - (z 1 ^ 2 + z 2 ^ 2)
  let y : Fin 3 → ℝ
    | 0 => μ / (b₁ - z 0)
    | 1 => μ / (b₁ + z 0)
    | 2 => μ / (b₂ ^ 2 - (z 1 ^ 2 + z 2 ^ 2))
  refine ⟨μ, hμ, s, y, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; fin_cases j
    · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.transpose_apply, jac_cylinder3DG, y, hz0, Matrix.cons_val_zero]
      linarith [hd01]
    · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.transpose_apply, jac_cylinder3DG, y, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hs2_val, hz1]
      field_simp [hr_pos.ne', hnum_pos.ne']
      ring
    · simp only [Fin.reduceFinMk, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.transpose_apply, jac_cylinder3DG, y, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [hs2_val, hz2]
      field_simp [hr_pos.ne', hnum_pos.ne']
      ring
  · ext i; fin_cases i <;>
      simp only [Pi.add_apply, Pi.zero_apply, cylinder3DG, s] <;> ring
  · intro i; fin_cases i <;> simp only [s, y, hz0]
    all_goals first | exact hc0 | exact hc1 | exact mul_div_cancel₀ μ hs2_pos.ne'
  · intro i; fin_cases i <;> simp only [s, hz0]
    all_goals first | exact hs0_pos | exact hs1_pos | exact hs2_pos
  · intro i; fin_cases i <;> simp only [y, hz0]
    all_goals first | exact hy0_pos | exact hy1_pos | exact div_pos hμ hs2_pos

private lemma mem_centralPath_cylinder3DG_iff {b₁ b₂ c₁ c₂ c₃ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₂₃ : c₂ ≠ 0 ∨ c₃ ≠ 0)
    (z : Fin 3 → ℝ) :
    z ∈ centralPath (cylinder3DG b₁ b₂) ![c₁, c₂, c₃] ↔
      ∃ μ > 0, z = (cylinderRotation c₂ c₃)⁻¹ *ᵥ
        box3DPoint b₁ b₂ c₁ (Real.sqrt (c₂ ^ 2 + c₃ ^ 2)) μ :=
  ⟨mem_centralPath_cylinder3DG_mp hb₁ hb₂ hc₂₃ z,
    by rintro ⟨μ, hμ, rfl⟩; exact mem_centralPath_cylinder3DG_mpr hb₁ hb₂ hc₂₃ hμ⟩

/-- **Theorem 6** (lines 1108–1125): For $b_1, b_2, b_3 > 0$,
$c = (c_1, c_2, c_3)^T$ with $(c_2 \neq 0 \lor c_3 \neq 0)$ (strengthening the paper's
$c_1 \neq 0$ hypothesis to all $c_1 \in \mathbb{R}$), and $R$ the $(x_2, x_3)$-plane rotation
aligning $(c_2, c_3)$ with $(\sqrt{c_2^2 + c_3^2}, 0)$, the rotated central path
$R^{-1}(\mathbf{P}(G^1(x), R c))$ of the box coincides identically with the central path
$\mathbf{P}(G^2(x), c)$ of the inscribed right circular cylinder. -/
theorem cylinder_centralPath_eq_rotated_box {b₁ b₂ b₃ c₁ c₂ c₃ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃)
    (hc₂₃ : c₂ ≠ 0 ∨ c₃ ≠ 0) :
    (fun x : Fin 3 → ℝ ↦ (cylinderRotation c₂ c₃)⁻¹ *ᵥ x) ''
        centralPath (box3DG b₁ b₂ b₃) (cylinderRotation c₂ c₃ *ᵥ ![c₁, c₂, c₃]) =
      centralPath (cylinder3DG b₁ b₂) ![c₁, c₂, c₃] := by
  have hr2 : 0 < c₂ ^ 2 + c₃ ^ 2 := by
    rcases hc₂₃ with h2 | h3 <;> positivity
  have hr_pos : 0 < Real.sqrt (c₂ ^ 2 + c₃ ^ 2) := Real.sqrt_pos.mpr hr2
  rw [cylinderRotation_mulVec_c hc₂₃]
  ext z
  simp only [mem_image, mem_centralPath_box3DG_iff hb₁ hb₂ hb₃ hr_pos.ne',
    mem_centralPath_cylinder3DG_iff hb₁ hb₂ hc₂₃]
  constructor
  · rintro ⟨x, ⟨μ, hμ, rfl⟩, rfl⟩
    exact ⟨μ, hμ, rfl⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨box3DPoint b₁ b₂ c₁ (Real.sqrt (c₂ ^ 2 + c₃ ^ 2)) μ, ⟨μ, hμ, rfl⟩, rfl⟩

/-- Analyticity ($C^\omega$, hence $C^\infty$) of the three-dimensional box constraint map
`box3DG b₁ b₂ b₃`. -/
theorem contDiff_box3DG (b₁ b₂ b₃ : ℝ) : ContDiff ℝ ⊤ (box3DG b₁ b₂ b₃) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (contDiff_pi.mp contDiff_id 0).sub contDiff_const
  · exact (contDiff_pi.mp contDiff_id 1).sub contDiff_const
  · exact (contDiff_pi.mp contDiff_id 2).sub contDiff_const
  · exact (contDiff_pi.mp contDiff_id 0).neg.sub contDiff_const
  · exact (contDiff_pi.mp contDiff_id 1).neg.sub contDiff_const
  · exact (contDiff_pi.mp contDiff_id 2).neg.sub contDiff_const

/-- Componentwise convexity of the three-dimensional box constraint map `box3DG b₁ b₂ b₃`. -/
theorem convex_component_box3DG (b₁ b₂ b₃ : ℝ) (i : Fin 6) :
    ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ ↦ box3DG b₁ b₂ b₃ x i) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have hb1 : (a + b) * b₁ = b₁ := by rw [hab, one_mul]
  have hb2 : (a + b) * b₂ = b₂ := by rw [hab, one_mul]
  have hb3 : (a + b) * b₃ = b₃ := by rw [hab, one_mul]
  fin_cases i <;> simp only [box3DG, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> linarith

/-- Compactness of the feasible box $\{x \in \mathbb{R}^3 \mid G^1(x) \le 0\}$. -/
theorem isCompact_feasible_box3DG (b₁ b₂ b₃ : ℝ) :
    IsCompact {x : Fin 3 → ℝ | ∀ i, box3DG b₁ b₂ b₃ x i ≤ 0} := by
  have heq : {x : Fin 3 → ℝ | ∀ i, box3DG b₁ b₂ b₃ x i ≤ 0} =
      Set.univ.pi fun i : Fin 3 ↦ Set.Icc (![-b₁, -b₂, -b₃] i) (![b₁, b₂, b₃] i) := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    constructor
    · intro h i
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · exact ⟨by have := h 3; dsimp [box3DG] at this; linarith,
          by have := h 0; dsimp [box3DG] at this; linarith⟩
      · exact ⟨by have := h 4; dsimp [box3DG] at this; linarith,
          by have := h 1; dsimp [box3DG] at this; linarith⟩
      · exact ⟨by have := h 5; dsimp [box3DG] at this; linarith,
          by have := h 2; dsimp [box3DG] at this; linarith⟩
    · intro h i
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
      fin_cases i <;> dsimp [box3DG] <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Nonemptiness of the strict interior $\{x \in \mathbb{R}^3 \mid G^1(x) < 0\}$ (witnessed by
$0$) whenever $b_1, b_2, b_3 > 0$. -/
theorem nonempty_strictInterior_box3DG {b₁ b₂ b₃ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) :
    Set.Nonempty {x : Fin 3 → ℝ | ∀ i, box3DG b₁ b₂ b₃ x i < 0} := by
  refine ⟨0, fun i ↦ ?_⟩
  fin_cases i <;> simp [box3DG] <;> linarith

/-- Standing-assumption certificate (`SmoothConvexSystem 6 3`) for the three-dimensional box
constraint map `box3DG b₁ b₂ b₃` with $b_1, b_2, b_3 > 0$. -/
@[expose]
noncomputable def box3DSystem (b₁ b₂ b₃ : ℝ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) :
    SmoothConvexSystem 6 3 where
  G := box3DG b₁ b₂ b₃
  contDiff_G := (contDiff_box3DG b₁ b₂ b₃).of_le le_top
  fullColumnRank := by
    intro x u v huv
    ext j
    fin_cases j
    · have h0 := congr_fun huv 0
      simpa only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_three, jac_box3DG,
        one_mul, zero_mul, add_zero] using h0
    · have h1 := congr_fun huv 1
      simpa only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_three, jac_box3DG,
        one_mul, zero_mul, zero_add, add_zero] using h1
    · have h2 := congr_fun huv 2
      simpa only [Fin.reduceFinMk, Matrix.mulVec, dotProduct, Fin.sum_univ_three, jac_box3DG,
        one_mul, zero_mul, zero_add] using h2
  convex_component := convex_component_box3DG b₁ b₂ b₃
  isCompact_feasible := isCompact_feasible_box3DG b₁ b₂ b₃
  nonempty_strictInterior := nonempty_strictInterior_box3DG hb₁ hb₂ hb₃

/-- Constraint map projection for `box3DSystem`. -/
@[simp]
theorem box3DSystem_G (b₁ b₂ b₃ : ℝ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) :
    (box3DSystem b₁ b₂ b₃ hb₁ hb₂ hb₃).G = box3DG b₁ b₂ b₃ :=
  rfl

/-- Application of Theorem 1 (`exists_isMaxOn_barrierObj`) to the three-dimensional box system
`box3DSystem b₁ b₂ b₃`. -/
theorem box3DSystem_exists_isMaxOn_barrierObj (b₁ b₂ b₃ : ℝ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) {c : Fin 3 → ℝ} {μ : ℝ} (hμ : 0 < μ) :
    ∃ x s, (x, s) ∈ barrierFeasibleSet (box3DG b₁ b₂ b₃) ∧ (∀ i, 0 < s i) ∧
      IsMaxOn (barrierObj c μ) (barrierFeasibleSet (box3DG b₁ b₂ b₃)) (x, s) :=
  exists_isMaxOn_barrierObj (box3DSystem b₁ b₂ b₃ hb₁ hb₂ hb₃) hμ

/-- Application of KKT uniqueness (`existsUnique_kktSystem`) to the three-dimensional box system
`box3DSystem b₁ b₂ b₃`. -/
theorem box3DSystem_existsUnique_kktSystem (b₁ b₂ b₃ : ℝ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (c : Fin 3 → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∃! t : (Fin 3 → ℝ) × (Fin 6 → ℝ) × (Fin 6 → ℝ),
      kktSystem (box3DG b₁ b₂ b₃) c μ t.1 t.2.1 t.2.2 :=
  existsUnique_kktSystem (box3DSystem b₁ b₂ b₃ hb₁ hb₂ hb₃) c hμ

/-- Application of Theorem 2 (`contDiffOn_centralPath_paths`) to the three-dimensional box system
`box3DSystem b₁ b₂ b₃`, yielding $C^k$ smoothness of the primal, slack, and dual paths for all
$k \ge 1$. -/
theorem box3DSystem_contDiffOn_centralPath_paths (b₁ b₂ b₃ : ℝ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (c : Fin 3 → ℝ)
    {k : WithTop ℕ∞} (hk1 : 1 ≤ k) :
    ContDiffOn ℝ k
      (fun μ ↦ (primalPath (box3DSystem b₁ b₂ b₃ hb₁ hb₂ hb₃) c μ,
        slackPath (box3DSystem b₁ b₂ b₃ hb₁ hb₂ hb₃) c μ,
        dualPath (box3DSystem b₁ b₂ b₃ hb₁ hb₂ hb₃) c μ))
      (Set.Ioi 0) :=
  contDiffOn_centralPath_paths (box3DSystem b₁ b₂ b₃ hb₁ hb₂ hb₃) c hk1
    ((contDiff_box3DG b₁ b₂ b₃).of_le le_top)

/-- Analyticity ($C^\omega$, hence $C^\infty$) of the right circular cylinder constraint map
`cylinder3DG b₁ b₂`. -/
theorem contDiff_cylinder3DG (b₁ b₂ : ℝ) : ContDiff ℝ ⊤ (cylinder3DG b₁ b₂) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (contDiff_pi.mp contDiff_id 0).sub contDiff_const
  · exact (contDiff_pi.mp contDiff_id 0).neg.sub contDiff_const
  · exact (((contDiff_pi.mp contDiff_id 1).pow 2).add
      ((contDiff_pi.mp contDiff_id 2).pow 2)).sub contDiff_const

/-- Componentwise convexity of the right circular cylinder constraint map `cylinder3DG b₁ b₂`. -/
theorem convex_component_cylinder3DG (b₁ b₂ : ℝ) (i : Fin 3) :
    ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ ↦ cylinder3DG b₁ b₂ x i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  fin_cases i <;> simp only [cylinder3DG, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · have hb1 : (a + b) * b₁ = b₁ := by rw [hab, one_mul]
    linarith
  · have hb1 : (a + b) * b₁ = b₁ := by rw [hab, one_mul]
    linarith
  · have h1 : (a * x 1 + b * y 1) ^ 2 + a * b * (x 1 - y 1) ^ 2 = a * x 1 ^ 2 + b * y 1 ^ 2 := by
      calc (a * x 1 + b * y 1) ^ 2 + a * b * (x 1 - y 1) ^ 2
        _ = a * (a + b) * x 1 ^ 2 + b * (a + b) * y 1 ^ 2 := by ring
        _ = a * x 1 ^ 2 + b * y 1 ^ 2 := by rw [hab, mul_one, mul_one]
    have h2 : (a * x 2 + b * y 2) ^ 2 + a * b * (x 2 - y 2) ^ 2 = a * x 2 ^ 2 + b * y 2 ^ 2 := by
      calc (a * x 2 + b * y 2) ^ 2 + a * b * (x 2 - y 2) ^ 2
        _ = a * (a + b) * x 2 ^ 2 + b * (a + b) * y 2 ^ 2 := by ring
        _ = a * x 2 ^ 2 + b * y 2 ^ 2 := by rw [hab, mul_one, mul_one]
    have hb2 : (a + b) * b₂ ^ 2 = b₂ ^ 2 := by rw [hab, one_mul]
    have hnn1 : 0 ≤ a * b * (x 1 - y 1) ^ 2 := by positivity
    have hnn2 : 0 ≤ a * b * (x 2 - y 2) ^ 2 := by positivity
    linarith

/-- Compactness of the feasible right circular cylinder
$\{x \in \mathbb{R}^3 \mid G^2(x) \le 0\}$. -/
theorem isCompact_feasible_cylinder3DG (b₁ b₂ : ℝ) :
    IsCompact {x : Fin 3 → ℝ | ∀ i, cylinder3DG b₁ b₂ x i ≤ 0} := by
  have hclosed : IsClosed {x : Fin 3 → ℝ | ∀ i, cylinder3DG b₁ b₂ x i ≤ 0} := by
    have heq : {x : Fin 3 → ℝ | ∀ i, cylinder3DG b₁ b₂ x i ≤ 0} =
        ⋂ i : Fin 3, {x : Fin 3 → ℝ | cylinder3DG b₁ b₂ x i ≤ 0} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_le ((contDiff_pi.mp (contDiff_cylinder3DG b₁ b₂)) i).continuous continuous_const
  have hsub : {x : Fin 3 → ℝ | ∀ i, cylinder3DG b₁ b₂ x i ≤ 0} ⊆
      {x : Fin 3 → ℝ | ∀ i, box3DG b₁ |b₂| |b₂| x i ≤ 0} := by
    intro x hx i
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    dsimp [cylinder3DG] at h0 h1 h2
    have hsq1 : x 1 ^ 2 ≤ |b₂| ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg (x 2)]
    have hsq2 : x 2 ^ 2 ≤ |b₂| ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg (x 1)]
    have habs1 : -|b₂| ≤ x 1 ∧ x 1 ≤ |b₂| := abs_le_of_sq_le_sq' hsq1 (abs_nonneg b₂)
    have habs2 : -|b₂| ≤ x 2 ∧ x 2 ≤ |b₂| := abs_le_of_sq_le_sq' hsq2 (abs_nonneg b₂)
    fin_cases i <;> dsimp [box3DG] <;> linarith [habs1.1, habs1.2, habs2.1, habs2.2]
  exact (isCompact_feasible_box3DG b₁ |b₂| |b₂|).of_isClosed_subset hclosed hsub

/-- Nonemptiness of the strict interior $\{x \in \mathbb{R}^3 \mid G^2(x) < 0\}$ (witnessed by
$0$) whenever $b_1, b_2 > 0$. -/
theorem nonempty_strictInterior_cylinder3DG {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    Set.Nonempty {x : Fin 3 → ℝ | ∀ i, cylinder3DG b₁ b₂ x i < 0} := by
  refine ⟨0, fun i ↦ ?_⟩
  fin_cases i <;> simp [cylinder3DG]
  · linarith
  · linarith
  · nlinarith

/-- Failure of global full column rank for `cylinder3DG b₁ b₂`: at $x = 0$, the last two columns
of $\nabla G^2(0)$ vanish, so $\nabla G^2(0)$ has rank $1 < 3$. -/
theorem not_fullColumnRank_cylinder3DG (b₁ b₂ : ℝ) :
    ¬ ∀ x : Fin 3 → ℝ, Function.Injective (jac (cylinder3DG b₁ b₂) x).mulVec := by
  intro h
  have hinj := h 0
  have heq : (jac (cylinder3DG b₁ b₂) 0).mulVec ![0, 1, 0] =
      (jac (cylinder3DG b₁ b₂) 0).mulVec 0 := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, jac_cylinder3DG, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero,
        mul_one, add_zero]
  have h1 := congr_fun (hinj heq) 1
  simp at h1

/-- First-order barrier-KKT equivalence (`isMaxOn_barrierObj_iff_kkt`) applied to the right
circular cylinder constraint map `cylinder3DG b₁ b₂` with $b_1, b_2 > 0$. -/
theorem cylinder3DG_isMaxOn_barrierObj_iff_kkt {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {c : Fin 3 → ℝ} {μ : ℝ} (hμ : 0 < μ) {x_star s_star : Fin 3 → ℝ}
    (hfeas : (x_star, s_star) ∈ barrierFeasibleSet (cylinder3DG b₁ b₂)) :
    IsMaxOn (barrierObj c μ) (barrierFeasibleSet (cylinder3DG b₁ b₂)) (x_star, s_star) ↔
      ∃ y_star, kktSystem (cylinder3DG b₁ b₂) c μ x_star s_star y_star :=
  isMaxOn_barrierObj_iff_kkt ((contDiff_cylinder3DG b₁ b₂).differentiable (by simp))
    (convex_component_cylinder3DG b₁ b₂) (nonempty_strictInterior_cylinder3DG hb₁ hb₂) hμ hfeas

end CylinderTheorem

/-! ### 13. Central Path and Closure in the Euclidean Unit Ball / Disc (Section 4.2) -/

section UnitBallCentralPath

variable {n : ℕ}

/-- Constraint map $G(x) = \|x\|_2^2 - 1$ of the Euclidean unit ball in $\mathbb{R}^n$
(line 1567, specialized for $n = 2$ to the unit disc). -/
def unitBallG (x : Fin n → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (∑ i : Fin n, x i ^ 2) - 1

private lemma jac_unitBallG (x : Fin n → ℝ) (j : Fin n) :
    jac unitBallG x 0 j = 2 * x j := by
  rw [jac_apply]
  have hterm : ∀ i : Fin n, HasFDerivAt (fun y : Fin n → ℝ ↦ y i ^ 2)
      ((2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := fun i ↦ by
    have hp : HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
    have hm : HasFDerivAt (fun y : Fin n → ℝ ↦ y i * y i)
        ((2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
      (hp.mul hp).congr_fderiv (by ext v; simp; ring)
    simpa [sq] using hm
  have hsum : HasFDerivAt (fun y : Fin n → ℝ ↦ (∑ i : Fin n, y i ^ 2) - 1)
      (∑ i : Fin n,
        (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
    convert (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).sub_const 1 using 1
    ext y; simp
  change fderiv ℝ (fun y : Fin n → ℝ ↦ (∑ i : Fin n, y i ^ 2) - 1) x (Pi.single j 1) = 2 * x j
  rw [hsum.fderiv]
  simp [Pi.single_apply]

/-- Explicit $\mu$-parameterized central path point
$$x(\mu) = \frac{\sqrt{\mu^2 + \|c\|^2} - \mu}{\|c\|^2} c$$
in the Euclidean unit ball (line 1571). -/
noncomputable def unitBallPoint (c : Fin n → ℝ) (μ : ℝ) : Fin n → ℝ :=
  ((Real.sqrt (μ ^ 2 + ∑ i : Fin n, c i ^ 2) - μ) / ∑ i : Fin n, c i ^ 2) • c

/-- Explicit characterization of the central path in the Euclidean unit ball for any nonzero
objective vector $c \neq 0$ (lines 1570–1575). -/
theorem mem_centralPath_unitBall_iff {c : Fin n → ℝ} (hc : c ≠ 0) (x : Fin n → ℝ) :
    x ∈ centralPath unitBallG c ↔ ∃ μ > 0, x = unitBallPoint c μ := by
  have hRc_pos : 0 < ∑ i : Fin n, c i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  let Rc := ∑ i : Fin n, c i ^ 2
  simp only [centralPath_def, kktSystem_def, Set.mem_ofPred]
  constructor
  · rintro ⟨μ, hμ, s, y, hdual, hfeas, hcomp, hs, hy⟩
    have hs0_eq : s 0 = 1 - ∑ i : Fin n, x i ^ 2 := by
      have := congr_fun hfeas 0
      dsimp only [Pi.add_apply, Pi.zero_apply, unitBallG] at this; linarith
    have hs0_pos : 0 < s 0 := hs 0
    have hy0_pos : 0 < y 0 := hy 0
    have hd_i : ∀ i : Fin n, 2 * y 0 * x i = c i := fun i ↦ by
      have hi := congr_fun hdual i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply,
        jac_unitBallG] at hi
      linarith
    let t : ℝ := 1 / (2 * y 0)
    have ht_pos : 0 < t := by positivity
    have hx_eq : x = t • c := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, t]
      have := hd_i i
      field_simp [hy0_pos.ne']
      linarith
    have hnorm_x : ∑ i : Fin n, x i ^ 2 = t ^ 2 * Rc := by
      rw [hx_eq]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, Rc]
    have hquad : Rc * t ^ 2 + 2 * μ * t - 1 = 0 := by
      have hc0 := hcomp 0
      rw [hs0_eq, hnorm_x] at hc0
      have hy_t : y 0 = 1 / (2 * t) := by dsimp [t]; field_simp [hy0_pos.ne']
      rw [hy_t] at hc0
      field_simp [ht_pos.ne'] at hc0
      linarith
    have hdisc_pos : 0 < μ ^ 2 + Rc := by positivity
    have hsq_disc : Real.sqrt (μ ^ 2 + Rc) ^ 2 = μ ^ 2 + Rc := Real.sq_sqrt hdisc_pos.le
    have ht_val : t = (Real.sqrt (μ ^ 2 + Rc) - μ) / Rc := by
      have hfac : (Rc * t - (Real.sqrt (μ ^ 2 + Rc) - μ)) *
          (Rc * t + (Real.sqrt (μ ^ 2 + Rc) + μ)) = 0 := by
        calc (Rc * t - (Real.sqrt (μ ^ 2 + Rc) - μ)) *
              (Rc * t + (Real.sqrt (μ ^ 2 + Rc) + μ))
          _ = Rc * (Rc * t ^ 2 + 2 * μ * t - 1) +
                (μ ^ 2 + Rc - Real.sqrt (μ ^ 2 + Rc) ^ 2) := by ring
          _ = 0 := by rw [hquad, hsq_disc]; ring
      rcases mul_eq_zero.mp hfac with hp | hn
      · rw [eq_div_iff hRc_pos.ne']; linarith
      · exfalso
        nlinarith [Real.sqrt_nonneg (μ ^ 2 + Rc)]
    refine ⟨μ, hμ, ?_⟩
    rw [hx_eq, ht_val]
    rfl
  · rintro ⟨μ, hμ, rfl⟩
    let t := (Real.sqrt (μ ^ 2 + Rc) - μ) / Rc
    have hdisc_pos : 0 < μ ^ 2 + Rc := by positivity
    have hsq_disc : Real.sqrt (μ ^ 2 + Rc) ^ 2 = μ ^ 2 + Rc := Real.sq_sqrt hdisc_pos.le
    have hnum_pos : 0 < Real.sqrt (μ ^ 2 + Rc) - μ := by
      have hgt : μ < Real.sqrt (μ ^ 2 + Rc) := Real.lt_sqrt_of_sq_lt (by linarith)
      linarith
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_quad : Rc * t ^ 2 + 2 * μ * t - 1 = 0 := by
      have ht2 : Rc ^ 2 * t ^ 2 = (Real.sqrt (μ ^ 2 + Rc) - μ) ^ 2 := by
        dsimp [t]; rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hRc_pos.ne')]
      have ht1 : Rc ^ 2 * (2 * μ * t) = 2 * μ * Rc * (Real.sqrt (μ ^ 2 + Rc) - μ) := by
        dsimp [t]; field_simp [hRc_pos.ne']
      have hmul : Rc ^ 2 * (Rc * t ^ 2 + 2 * μ * t - 1) = 0 := by
        calc Rc ^ 2 * (Rc * t ^ 2 + 2 * μ * t - 1)
          _ = Rc * (Rc ^ 2 * t ^ 2) + Rc ^ 2 * (2 * μ * t) - Rc ^ 2 := by ring
          _ = Rc * (Real.sqrt (μ ^ 2 + Rc) ^ 2 - (μ ^ 2 + Rc)) := by rw [ht2, ht1]; ring
          _ = 0 := by rw [hsq_disc]; ring
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hRc_pos.ne')
    have hnorm_x : ∑ i : Fin n, unitBallPoint c μ i ^ 2 = t ^ 2 * Rc := by
      simp only [unitBallPoint, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, Rc, t]
    have hs0_val : 1 - ∑ i : Fin n, unitBallPoint c μ i ^ 2 = 2 * μ * t := by
      rw [hnorm_x]; linarith
    have hs0_pos : 0 < 1 - ∑ i : Fin n, unitBallPoint c μ i ^ 2 := by
      rw [hs0_val]; positivity
    let s : Fin 1 → ℝ := fun _ ↦ 1 - ∑ i : Fin n, unitBallPoint c μ i ^ 2
    let y : Fin 1 → ℝ := fun _ ↦ 1 / (2 * t)
    refine ⟨μ, hμ, s, y, ?_, ?_, ?_, ?_, ?_⟩
    · ext i
      simp only [unitBallPoint, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        jac_unitBallG, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, y]
      change 2 * ((Real.sqrt (μ ^ 2 + Rc) - μ) / Rc * c i) * (1 / (2 * t)) = c i
      dsimp [t]
      field_simp [ht_pos.ne', hRc_pos.ne', hnum_pos.ne']
      exact mul_div_cancel_left₀ (c i) hRc_pos.ne'
    · ext i; fin_cases i; simp [unitBallG, s]
    · intro i; fin_cases i
      simp only [s, y]
      rw [hs0_val]
      field_simp [ht_pos.ne']
    · intro i; fin_cases i; exact hs0_pos
    · intro i; fin_cases i; dsimp [y]; positivity

/-- Closure of the central path in the Euclidean unit ball/disc (lines 1570–1575):
$$\overline{\mathbf{P}(G(x), c)} =
  \mathbf{P}(G(x), c) \cup \left\{ 0, \, \frac{c}{\|c\|} \right\}.$$ -/
theorem closure_centralPath_unitBall_eq {c : Fin n → ℝ} (hc : c ≠ 0) :
    closure (centralPath unitBallG c) =
      centralPath unitBallG c ∪ {0, (1 / Real.sqrt (∑ i : Fin n, c i ^ 2)) • c} := by
  let Rc := ∑ i : Fin n, c i ^ 2
  have hRc_pos : 0 < Rc := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  let a := 1 / Real.sqrt Rc
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hcp_Ioo : centralPath unitBallG c = (fun t : ℝ ↦ t • c) '' Set.Ioo 0 a := by
    ext x
    rw [mem_centralPath_unitBall_iff hc]
    simp only [mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      let t := (Real.sqrt (μ ^ 2 + Rc) - μ) / Rc
      have hdisc_pos : 0 < μ ^ 2 + Rc := by positivity
      have hsq_disc : Real.sqrt (μ ^ 2 + Rc) ^ 2 = μ ^ 2 + Rc := Real.sq_sqrt hdisc_pos.le
      have ht_pos : 0 < t := by
        have hgt : μ < Real.sqrt (μ ^ 2 + Rc) := by nlinarith [Real.sqrt_nonneg (μ ^ 2 + Rc)]
        dsimp [t]; positivity
      have ht_lt : t < a := by
        dsimp [t, a]
        rw [div_lt_div_iff₀ hRc_pos (Real.sqrt_pos.mpr hRc_pos)]
        have hsq_r : Real.sqrt Rc ^ 2 = Rc := Real.sq_sqrt hRc_pos.le
        have hlt1 : (Real.sqrt (μ ^ 2 + Rc) - μ) * Real.sqrt Rc < Rc := by
          have hpos_lhs : 0 < (Real.sqrt (μ ^ 2 + Rc) - μ) * Real.sqrt Rc := by
            have hgt : μ < Real.sqrt (μ ^ 2 + Rc) := by nlinarith [Real.sqrt_nonneg (μ ^ 2 + Rc)]
            positivity
          nlinarith [Real.sqrt_nonneg (μ ^ 2 + Rc), Real.sqrt_nonneg Rc]
        linarith
      exact ⟨t, ⟨ht_pos, ht_lt⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, hta⟩, rfl⟩
      have hta' : t * Real.sqrt Rc < 1 := by
        dsimp [a] at hta
        rwa [lt_div_iff₀ (Real.sqrt_pos.mpr hRc_pos)] at hta
      have hsq_r : Real.sqrt Rc ^ 2 = Rc := Real.sq_sqrt hRc_pos.le
      have htr_lt : t ^ 2 * Rc < 1 := by nlinarith [mul_nonneg ht0.le (Real.sqrt_nonneg Rc)]
      let μ := (1 - t ^ 2 * Rc) / (2 * t)
      have hμ_pos : 0 < μ := by dsimp [μ]; positivity
      refine ⟨μ, hμ_pos, ?_⟩
      have hdisc_eq : μ ^ 2 + Rc = ((1 + t ^ 2 * Rc) / (2 * t)) ^ 2 := by
        dsimp [μ]; field_simp [ht0.ne']; ring
      have hsqrt_eq : Real.sqrt (μ ^ 2 + Rc) = (1 + t ^ 2 * Rc) / (2 * t) := by
        rw [hdisc_eq, Real.sqrt_sq (by positivity)]
      have ht_rec : (Real.sqrt (μ ^ 2 + Rc) - μ) / Rc = t := by
        rw [hsqrt_eq]
        dsimp [μ]
        field_simp [ht0.ne', hRc_pos.ne']
        ring
      change t • c = ((Real.sqrt (μ ^ 2 + Rc) - μ) / Rc) • c
      rw [ht_rec]
  have hcl_Ioo : closure ((fun t : ℝ ↦ t • c) '' Set.Ioo 0 a) =
      (fun t : ℝ ↦ t • c) '' Set.Icc 0 a := by
    apply Subset.antisymm
    · refine IsClosed.closure_subset_iff ?_ |>.mpr (image_mono Set.Ioo_subset_Icc_self)
      exact (isCompact_Icc.image (continuous_id.smul continuous_const)).isClosed
    · rw [← closure_Ioo ha_pos.ne]
      exact image_closure_subset_closure_image (continuous_id.smul continuous_const)
  rw [hcp_Ioo, hcl_Ioo]
  ext x
  simp only [mem_image, Set.mem_Icc, Set.mem_Ioo, mem_union, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨t, ⟨ht0, hta⟩, rfl⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · right; left; simp
    · rcases eq_or_lt_of_le hta with rfl | hta'
      · right; right; rfl
      · left; exact ⟨t, ⟨ht0', hta'⟩, rfl⟩
  · rintro (⟨t, ⟨ht0, hta⟩, rfl⟩ | rfl | rfl)
    · exact ⟨t, ⟨ht0.le, hta.le⟩, rfl⟩
    · exact ⟨0, ⟨le_rfl, ha_pos.le⟩, zero_smul ℝ c⟩
    · exact ⟨a, ⟨ha_pos.le, le_rfl⟩, rfl⟩

/-- Analyticity ($C^\omega$, hence $C^\infty$) of the Euclidean unit ball constraint map
`unitBallG`. -/
theorem contDiff_unitBallG (n : ℕ) : ContDiff ℝ ⊤ (unitBallG (n := n)) := by
  rw [contDiff_pi]
  intro _
  exact (ContDiff.sum fun i _ ↦ (contDiff_pi.mp contDiff_id i).pow 2).sub contDiff_const

/-- Componentwise convexity of the Euclidean unit ball constraint map `unitBallG`. -/
theorem convex_component_unitBallG (n : ℕ) (i : Fin 1) :
    ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ unitBallG x i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [unitBallG, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin n,
      (a * x j + b * y j) ^ 2 + a * b * (x j - y j) ^ 2 = a * x j ^ 2 + b * y j ^ 2 := fun j ↦ by
    calc (a * x j + b * y j) ^ 2 + a * b * (x j - y j) ^ 2
      _ = a * (a + b) * x j ^ 2 + b * (a + b) * y j ^ 2 := by ring
      _ = a * x j ^ 2 + b * y j ^ 2 := by rw [hab, mul_one, mul_one]
  have hsum_le : ∑ j : Fin n, (a * x j + b * y j) ^ 2 ≤
      ∑ j : Fin n, (a * x j ^ 2 + b * y j ^ 2) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hnn : 0 ≤ a * b * (x j - y j) ^ 2 := by positivity
    linarith [hterm j]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  have h1 : a * ((∑ j : Fin n, x j ^ 2) - 1) + b * ((∑ j : Fin n, y j ^ 2) - 1) =
      a * (∑ j : Fin n, x j ^ 2) + b * (∑ j : Fin n, y j ^ 2) - 1 := by
    linear_combination -hab
  linarith

/-- Compactness of the feasible Euclidean unit ball $\{x \in \mathbb{R}^n \mid \|x\|_2^2 \le 1\}$,
realized as a closed subset of the $\ell^\infty$ closed unit ball. -/
theorem isCompact_feasible_unitBallG (n : ℕ) :
    IsCompact {x : Fin n → ℝ | ∀ i, unitBallG x i ≤ 0} := by
  have hclosed : IsClosed {x : Fin n → ℝ | ∀ i, unitBallG x i ≤ 0} := by
    have heq : {x : Fin n → ℝ | ∀ i, unitBallG x i ≤ 0} =
        ⋂ i : Fin 1, {x : Fin n → ℝ | unitBallG x i ≤ 0} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_le ((contDiff_pi.mp (contDiff_unitBallG n)) i).continuous continuous_const
  have hsub : {x : Fin n → ℝ | ∀ i, unitBallG x i ≤ 0} ⊆
      Metric.closedBall (0 : Fin n → ℝ) 1 := by
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one,
      Real.norm_eq_abs]
    intro j
    have h0 := hx 0
    dsimp [unitBallG] at h0
    have hle_sum : x j ^ 2 ≤ ∑ i : Fin n, x i ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ j)
    have hsq1 : x j ^ 2 ≤ 1 ^ 2 := by linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq1 zero_le_one)
  exact (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset hclosed hsub

/-- Nonemptiness of the strict interior $\{x \in \mathbb{R}^n \mid \|x\|_2^2 < 1\}$ (witnessed
by $0$). -/
theorem nonempty_strictInterior_unitBallG (n : ℕ) :
    Set.Nonempty {x : Fin n → ℝ | ∀ i, unitBallG x i < 0} := by
  refine ⟨0, fun _ ↦ ?_⟩
  simp [unitBallG]

/-- Failure of global full column rank for `unitBallG` in every positive dimension $n + 1$
(including $n + 1 = 1$): at $x = 0$, $\nabla G(0) = 0$. -/
theorem not_fullColumnRank_unitBallG (n : ℕ) :
    ¬ ∀ x : Fin (n + 1) → ℝ, Function.Injective (jac (unitBallG (n := n + 1)) x).mulVec := by
  intro h
  have hinj := h 0
  have heq : (jac (unitBallG (n := n + 1)) 0).mulVec (Pi.single 0 1) =
      (jac (unitBallG (n := n + 1)) 0).mulVec 0 := by
    ext i
    fin_cases i
    simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, jac_unitBallG, Pi.zero_apply, mul_zero,
      zero_mul, Finset.sum_const_zero]
  have h01 := congr_fun (hinj heq) 0
  simp at h01

/-- Uninhabitedness of `SmoothConvexSystem 1 1`: any $C^1$ scalar constraint $g : \mathbb{R} \to
\mathbb{R}$ with nonempty compact sublevel set $\{x \mid g(x) \le 0\}$ attains a global minimum
where $g'(x_0) = 0$, violating global full column rank of $\nabla G(x_0)$. -/
theorem isEmpty_smoothConvexSystem_one_one : IsEmpty (SmoothConvexSystem 1 1) := by
  refine ⟨fun S ↦ ?_⟩
  let g : (Fin 1 → ℝ) → ℝ := fun x ↦ S.G x 0
  have hg_cont : Continuous g := ((contDiff_pi.mp S.contDiff_G) 0).continuous
  have hg_diff : Differentiable ℝ g := ((contDiff_pi.mp S.contDiff_G) 0).differentiable (by decide)
  obtain ⟨x_int, hx_int⟩ := S.nonempty_strictInterior
  have hne : {x : Fin 1 → ℝ | ∀ i, S.G x i ≤ 0}.Nonempty := ⟨x_int, fun i ↦ (hx_int i).le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := S.isCompact_feasible.exists_isMinOn hne hg_cont.continuousOn
  have hglob : IsMinOn g Set.univ x₀ := by
    intro x _
    by_cases hx : x ∈ {y : Fin 1 → ℝ | ∀ i, S.G y i ≤ 0}
    · exact hx₀_min hx
    · simp only [Set.mem_ofPred, not_forall, not_le] at hx
      obtain ⟨i, hi⟩ := hx
      fin_cases i
      simp only [Fin.zero_eta] at hi
      have h0 : g x₀ ≤ 0 := hx₀_mem 0
      change g x₀ ≤ g x
      linarith
  have hloc : IsLocalMin g x₀ := Filter.Eventually.of_forall fun x ↦ hglob (Set.mem_univ x)
  have hfd : fderiv ℝ g x₀ = 0 := hloc.fderiv_eq_zero
  have hjac0 : jac S.G x₀ 0 0 = 0 := by
    rw [jac_apply]
    change fderiv ℝ g x₀ (Pi.single 0 1) = 0
    rw [hfd]
    rfl
  have heq : (jac S.G x₀).mulVec (fun _ ↦ 1) = (jac S.G x₀).mulVec 0 := by
    ext i
    fin_cases i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.zero_eta, hjac0, zero_mul,
      Pi.zero_apply]
  have h01 := congr_fun (S.fullColumnRank x₀ heq) 0
  simp at h01

/-- First-order barrier-KKT equivalence (`isMaxOn_barrierObj_iff_kkt`) applied to the Euclidean
unit ball constraint map `unitBallG`. -/
theorem unitBallG_isMaxOn_barrierObj_iff_kkt (n : ℕ) {c : Fin n → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {x_star : Fin n → ℝ} {s_star : Fin 1 → ℝ}
    (hfeas : (x_star, s_star) ∈ barrierFeasibleSet unitBallG) :
    IsMaxOn (barrierObj c μ) (barrierFeasibleSet unitBallG) (x_star, s_star) ↔
      ∃ y_star, kktSystem unitBallG c μ x_star s_star y_star :=
  isMaxOn_barrierObj_iff_kkt ((contDiff_unitBallG n).differentiable (by simp))
    (convex_component_unitBallG n) (nonempty_strictInterior_unitBallG n) hμ hfeas

end UnitBallCentralPath

end Papers.arxiv_2510_01933
