module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuojin Cheng, Alireza Doostan, Stephen
   Becker, "Stochastic Subspace Descent Accelerated via Bi-fidelity Line Search",
   arXiv:2505.00162 (v2), https://arxiv.org/abs/2505.00162. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.SteepestDescent.Quadratic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Data.Nat.ModEq
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.IntermediateValue

/-!
# Subspace Projection Operators and Measurable SSD Line-Search Step Sizes

This module formalizes scaled semi-orthogonal subspace projection matrices, Euclidean subspace
projection operators, exact and Armijo backtracking line-search step-size selectors with Borel
measurability guarantees, and the concrete cyclic coordinate-block projection ensemble on
`EuclideanSpace ℝ (Fin D)` from Section 3 and Appendix B of Nuojin Cheng, Alireza Doostan, and
Stephen Becker, *Stochastic Subspace Descent Accelerated via Bi-fidelity Line Search*
(`arXiv:2505.00162v2`), under standard Lean axioms.

## Main declarations

* **Scaled semi-orthogonal subspace projection matrices and operators**:
  `IsScaledOrthogonalProjMatrix`, `ssdProjMatrix`, `isSymm_ssdProjMatrix`,
  `ssdProjMatrix_mul_self`, `sq_apply_le_div_of_isScaledOrthogonalProjMatrix`,
  `abs_ssdProjMatrix_apply_le`, `ssdProjOp`, `continuous_ssdProjOp`, `measurable_ssdProjOp_apply`,
  `inner_ssdProjOp_symm`, `ssdProjOp_comp_self`, `inner_ssdProjOp_self_eq`, `norm_ssdProjOp_sq_eq`,
  `inner_ssdProjOp_eq_mul_norm_sq`, `inner_ssdProjOp_nonneg`, `inner_ssdProjOp_le_norm_sq`,
  `inner_ssdProjOp_le_mul_norm_sq`.
* **Smooth quadratic step bound and canonical measurable exact line search**:
  `ssd_smooth_quad_step_le`, `IsSSDExactLineSearchStep`, `ssd_exact_line_search_step_le`,
  `ssdExactStep`, `isSSDExactLineSearchStep_ssdExactStep`, `ssd_exactStep_sub_le`,
  `measurable_ssdExactStep`.
* **Armijo backtracking line search and Borel measurability**:
  `SSDArmijo`, `ssdArmijo_of_le`, `exists_ssd_backtracking_exp`, `ssdBacktrackingExp`,
  `ssdBacktrackingStep`, `ssdArmijo_ssdBacktrackingStep`, `min_alphaMax_le_ssdBacktrackingStep`,
  `ssd_backtrackingStep_sub_le`, `measurable_ssdBacktrackingExp`,
  `measurable_ssdBacktrackingStep`.
* **Concrete cyclic coordinate-block subspace projection ensemble**:
  `cyclicCoordProjMatrix`, `measurable_cyclicCoordProjMatrix`,
  `isScaledOrthogonalProjMatrix_cyclicCoordProjMatrix`,
  `avg_ssdProjMatrix_cyclicCoordProjMatrix`, `avg_inner_ssdProjOp_cyclicCoordProjMatrix`.

## Source correspondence

* `\label{asp:ssd}`, `\label{eqn:quad-form}`: `IsScaledOrthogonalProjMatrix`, `ssdProjMatrix`,
  `ssdProjMatrix_mul_self`, `sq_apply_le_div_of_isScaledOrthogonalProjMatrix`,
  `abs_ssdProjMatrix_apply_le`, `ssdProjOp`, `norm_ssdProjOp_sq_eq`,
  `inner_ssdProjOp_le_mul_norm_sq`, `ssd_smooth_quad_step_le`, `cyclicCoordProjMatrix`,
  `isScaledOrthogonalProjMatrix_cyclicCoordProjMatrix`,
  `avg_ssdProjMatrix_cyclicCoordProjMatrix`.
* `\label{eq:exact-line-sear}`: `IsSSDExactLineSearchStep`, `ssd_exact_line_search_step_le`,
  `ssdExactStep`, `isSSDExactLineSearchStep_ssdExactStep`, `ssd_exactStep_sub_le`,
  `measurable_ssdExactStep`.
* `\label{eq:backtracking}`, `\label{eq:bt2}`: `SSDArmijo`, `ssdArmijo_of_le`,
  `exists_ssd_backtracking_exp`, `ssdBacktrackingExp`, `ssdBacktrackingStep`,
  `ssdArmijo_ssdBacktrackingStep`, `min_alphaMax_le_ssdBacktrackingStep`,
  `ssd_backtrackingStep_sub_le`, `measurable_ssdBacktrackingExp`,
  `measurable_ssdBacktrackingStep`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2505_00162

/-! ### 1. Scaled semi-orthogonal subspace projection matrices and operators -/

/-- A matrix `P : Matrix (Fin D) (Fin ℓ) ℝ` is a scaled semi-orthogonal subspace projection matrix
if $P^\top P = (D / \ell) I_\ell$. -/
def IsScaledOrthogonalProjMatrix (D ℓ : ℕ) (P : Matrix (Fin D) (Fin ℓ) ℝ) : Prop :=
  P.transpose * P = ((D : ℝ) / (ℓ : ℝ)) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)

/-- Defining equation for `IsScaledOrthogonalProjMatrix`. -/
theorem isScaledOrthogonalProjMatrix_def (D ℓ : ℕ) (P : Matrix (Fin D) (Fin ℓ) ℝ) :
    IsScaledOrthogonalProjMatrix D ℓ P =
      (P.transpose * P = ((D : ℝ) / (ℓ : ℝ)) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) := rfl

@[simp, grind =]
theorem isScaledOrthogonalProjMatrix_iff {D ℓ : ℕ} {P : Matrix (Fin D) (Fin ℓ) ℝ} :
    IsScaledOrthogonalProjMatrix D ℓ P ↔
      P.transpose * P = ((D : ℝ) / (ℓ : ℝ)) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) := Iff.rfl

/-- Symmetric $D \times D$ subspace projection matrix $P P^\top$ associated with
`P : Matrix (Fin D) (Fin ℓ) ℝ`. -/
def ssdProjMatrix {D ℓ : ℕ} (P : Matrix (Fin D) (Fin ℓ) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  P * P.transpose

/-- Defining formula for `ssdProjMatrix`. -/
theorem ssdProjMatrix_def {D ℓ : ℕ} (P : Matrix (Fin D) (Fin ℓ) ℝ) :
    ssdProjMatrix P = P * P.transpose := rfl

/-- The subspace projection matrix $P P^\top$ is symmetric. -/
theorem isSymm_ssdProjMatrix {D ℓ : ℕ} (P : Matrix (Fin D) (Fin ℓ) ℝ) :
    (ssdProjMatrix P).IsSymm := by
  rw [Matrix.IsSymm, ssdProjMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Scaled idempotency $(P P^\top)(P P^\top) = (D / \ell) (P P^\top)$ whenever
$P^\top P = (D / \ell) I_\ell$. -/
theorem ssdProjMatrix_mul_self {D ℓ : ℕ} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hP : IsScaledOrthogonalProjMatrix D ℓ P) :
    ssdProjMatrix P * ssdProjMatrix P = ((D : ℝ) / (ℓ : ℝ)) • ssdProjMatrix P := by
  calc
    ssdProjMatrix P * ssdProjMatrix P = P * (P.transpose * P) * P.transpose := by
      simp only [ssdProjMatrix_def, Matrix.mul_assoc]
    _ = P * (((D : ℝ) / (ℓ : ℝ)) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) * P.transpose := by
      rw [isScaledOrthogonalProjMatrix_iff.1 hP]
    _ = ((D : ℝ) / (ℓ : ℝ)) • ssdProjMatrix P := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ssdProjMatrix_def]

/-- Entrywise squared bound $(P_{ij})^2 \le D / \ell$ for any `P` satisfying
`IsScaledOrthogonalProjMatrix D ℓ P` with `0 < ℓ`. -/
theorem sq_apply_le_div_of_isScaledOrthogonalProjMatrix {D ℓ : ℕ}
    {P : Matrix (Fin D) (Fin ℓ) ℝ} (hP : IsScaledOrthogonalProjMatrix D ℓ P) (hℓ : 0 < ℓ)
    (i : Fin D) (j : Fin ℓ) :
    (P i j) ^ 2 ≤ (D : ℝ) / (ℓ : ℝ) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 hℓ
  have hdiag : (P.transpose * P) j j = (D : ℝ) / (ℓ : ℝ) := by
    rw [isScaledOrthogonalProjMatrix_iff.1 hP]
    simp
  rw [Matrix.mul_apply] at hdiag
  simp_rw [Matrix.transpose_apply] at hdiag
  have hle : P i j * P i j ≤ ∑ k : Fin D, P k j * P k j :=
    Finset.single_le_sum (f := fun k : Fin D ↦ P k j * P k j)
      (fun k _ ↦ mul_self_nonneg (P k j)) (Finset.mem_univ i)
  rw [le_div_iff₀ hℓ_pos]
  have hmul : (∑ k : Fin D, P k j * P k j) * (ℓ : ℝ) = (D : ℝ) :=
    (div_eq_iff hℓ_pos.ne').1 hdiag.symm |>.symm
  nlinarith [sq (P i j)]

/-- Entrywise uniform bound $|(P P^\top)_{i_1 i_2}| \le D$ for any `P` satisfying
`IsScaledOrthogonalProjMatrix D ℓ P`. -/
theorem abs_ssdProjMatrix_apply_le {D ℓ : ℕ} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hP : IsScaledOrthogonalProjMatrix D ℓ P) (i₁ i₂ : Fin D) :
    |ssdProjMatrix P i₁ i₂| ≤ (D : ℝ) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have hzero : ssdProjMatrix P i₁ i₂ = 0 := by
      simp [ssdProjMatrix_def, Matrix.mul_apply]
    rw [hzero, abs_zero]
    exact Nat.cast_nonneg D
  · have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
    have hterm : ∀ j : Fin ℓ, |P i₁ j * P i₂ j| ≤ (D : ℝ) / (ℓ : ℝ) := by
      intro j
      have h1 := sq_apply_le_div_of_isScaledOrthogonalProjMatrix hP hℓ i₁ j
      have h2 := sq_apply_le_div_of_isScaledOrthogonalProjMatrix hP hℓ i₂ j
      have hsq : 0 ≤ (|P i₁ j| - |P i₂ j|) ^ 2 := sq_nonneg _
      have hexp :
          (|P i₁ j| - |P i₂ j|) ^ 2 =
            (P i₁ j) ^ 2 - 2 * |P i₁ j * P i₂ j| + (P i₂ j) ^ 2 := by
        rw [sub_sq, sq_abs, sq_abs, abs_mul]
        ring
      linarith
    calc
      |ssdProjMatrix P i₁ i₂|
        = |∑ j : Fin ℓ, P i₁ j * P i₂ j| := by
          simp [ssdProjMatrix_def, Matrix.mul_apply]
      _ ≤ ∑ j : Fin ℓ, |P i₁ j * P i₂ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin ℓ, ((D : ℝ) / (ℓ : ℝ)) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (D : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Linear operator $v \mapsto P P^\top v$ on `EuclideanSpace ℝ (Fin D)`. -/
def ssdProjOp {D ℓ : ℕ} (P : Matrix (Fin D) (Fin ℓ) ℝ) :
    EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
  Optimization.euclideanLin (ssdProjMatrix P)

/-- Defining formula for `ssdProjOp`. -/
theorem ssdProjOp_def {D ℓ : ℕ} (P : Matrix (Fin D) (Fin ℓ) ℝ) :
    ssdProjOp P = Optimization.euclideanLin (ssdProjMatrix P) := rfl

/-- Joint continuity of `(P, v) ↦ ssdProjOp P v` on
`Matrix (Fin D) (Fin ℓ) ℝ × EuclideanSpace ℝ (Fin D)`. -/
theorem continuous_ssdProjOp {D ℓ : ℕ} :
    Continuous (fun p : Matrix (Fin D) (Fin ℓ) ℝ × EuclideanSpace ℝ (Fin D) ↦
      ssdProjOp p.1 p.2) := by
  have heq :
      (fun p : Matrix (Fin D) (Fin ℓ) ℝ × EuclideanSpace ℝ (Fin D) ↦ ssdProjOp p.1 p.2) =
        fun p ↦ WithLp.toLp 2 fun i : Fin D ↦
          ∑ k : Fin D, (∑ j : Fin ℓ, p.1 i j * p.1 k j) * (WithLp.ofLp p.2) k := by
    ext p i
    simp [ssdProjOp_def, ssdProjMatrix_def, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [heq]
  have hofLp : Continuous (fun p : Matrix (Fin D) (Fin ℓ) ℝ × EuclideanSpace ℝ (Fin D) ↦
      WithLp.ofLp p.2) := (PiLp.continuous_ofLp 2 _).comp continuous_snd
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fun_prop

/-- Joint Borel measurability of `a ↦ ssdProjOp (Q a) (V a)` for measurable `Q` and `V`. -/
theorem measurable_ssdProjOp_apply {D ℓ : ℕ} {α : Type*} [MeasurableSpace α]
    {Q : α → Matrix (Fin D) (Fin ℓ) ℝ} {V : α → EuclideanSpace ℝ (Fin D)}
    (hQ : Measurable Q) (hV : Measurable V) :
    Measurable (fun a ↦ ssdProjOp (Q a) (V a)) := by
  have heq : (fun a ↦ ssdProjOp (Q a) (V a)) =
      fun a ↦ WithLp.toLp 2 fun i : Fin D ↦
        ∑ r : Fin D, (∑ m : Fin ℓ, Q a i m * Q a r m) * (WithLp.ofLp (V a)) r := by
    ext a i
    simp [ssdProjOp_def, ssdProjMatrix_def, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦ ?_)
  refine Finset.measurable_sum Finset.univ fun r _ ↦ Measurable.mul ?_ ?_
  · exact Finset.measurable_sum Finset.univ fun m _ ↦ hQ.eval_matrix.mul hQ.eval_matrix
  · exact ((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hV

/-- Self-adjointness of `ssdProjOp P` with respect to the Euclidean inner product. -/
theorem inner_ssdProjOp_symm {D ℓ : ℕ} (P : Matrix (Fin D) (Fin ℓ) ℝ)
    (u v : EuclideanSpace ℝ (Fin D)) : ⟪u, ssdProjOp P v⟫ = ⟪ssdProjOp P u, v⟫ :=
  Optimization.inner_euclideanLin_symm (isSymm_ssdProjMatrix P) u v

/-- Scaled idempotency of `ssdProjOp P`:
$\mathrm{ssdProjOp}(P)(\mathrm{ssdProjOp}(P)(v)) = (D / \ell)\,\mathrm{ssdProjOp}(P)(v)$. -/
theorem ssdProjOp_comp_self {D ℓ : ℕ} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hP : IsScaledOrthogonalProjMatrix D ℓ P) (v : EuclideanSpace ℝ (Fin D)) :
    ssdProjOp P (ssdProjOp P v) = ((D : ℝ) / (ℓ : ℝ)) • ssdProjOp P v := by
  rw [ssdProjOp_def, ← Optimization.euclideanLin_mul_apply, ssdProjMatrix_mul_self hP,
    Optimization.euclideanLin_smul, LinearMap.smul_apply]

/-- Self-inner product identity $\langle P P^\top v, P P^\top v \rangle = \|P P^\top v\|^2$. -/
theorem inner_ssdProjOp_self_eq {D ℓ : ℕ} (P : Matrix (Fin D) (Fin ℓ) ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : ⟪ssdProjOp P v, ssdProjOp P v⟫ = ‖ssdProjOp P v‖ ^ 2 :=
  real_inner_self_eq_norm_sq (ssdProjOp P v)

/-- Squared norm identity $\|P P^\top v\|^2 = (D / \ell)\langle v, P P^\top v\rangle$ under
`IsScaledOrthogonalProjMatrix D ℓ P`. -/
theorem norm_ssdProjOp_sq_eq {D ℓ : ℕ} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hP : IsScaledOrthogonalProjMatrix D ℓ P) (v : EuclideanSpace ℝ (Fin D)) :
    ‖ssdProjOp P v‖ ^ 2 = ((D : ℝ) / (ℓ : ℝ)) * ⟪v, ssdProjOp P v⟫ := by
  calc
    ‖ssdProjOp P v‖ ^ 2 = ⟪ssdProjOp P v, ssdProjOp P v⟫ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪v, ssdProjOp P (ssdProjOp P v)⟫ := (inner_ssdProjOp_symm P v (ssdProjOp P v)).symm
    _ = ⟪v, ((D : ℝ) / (ℓ : ℝ)) • ssdProjOp P v⟫ := by rw [ssdProjOp_comp_self hP v]
    _ = ((D : ℝ) / (ℓ : ℝ)) * ⟪v, ssdProjOp P v⟫ :=
      real_inner_smul_right v (ssdProjOp P v) ((D : ℝ) / (ℓ : ℝ))

/-- Reciprocal quadratic form identity
$\langle v, P P^\top v\rangle = (\ell / D)\|P P^\top v\|^2$ for `0 < D` and `0 < ℓ`. -/
theorem inner_ssdProjOp_eq_mul_norm_sq {D ℓ : ℕ} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hP : IsScaledOrthogonalProjMatrix D ℓ P) (hD : 0 < D) (hℓ : 0 < ℓ)
    (v : EuclideanSpace ℝ (Fin D)) :
    ⟪v, ssdProjOp P v⟫ = ((ℓ : ℝ) / (D : ℝ)) * ‖ssdProjOp P v‖ ^ 2 := by
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  have hℓ' : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  rw [norm_ssdProjOp_sq_eq hP v]; field_simp

/-- Nonnegativity of the projected quadratic form $\langle v, P P^\top v\rangle \ge 0$ for
`0 < D` and `0 < ℓ`. -/
theorem inner_ssdProjOp_nonneg {D ℓ : ℕ} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hP : IsScaledOrthogonalProjMatrix D ℓ P) (hD : 0 < D) (hℓ : 0 < ℓ)
    (v : EuclideanSpace ℝ (Fin D)) : 0 ≤ ⟪v, ssdProjOp P v⟫ := by
  rw [inner_ssdProjOp_eq_mul_norm_sq hP hD hℓ v]; positivity

/-- Upper bound $\langle v, P P^\top v\rangle \le \|P P^\top v\|^2$ whenever `1 ≤ ℓ` and
`ℓ ≤ D`. -/
theorem inner_ssdProjOp_le_norm_sq {D ℓ : ℕ} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hP : IsScaledOrthogonalProjMatrix D ℓ P) (hℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D)
    (v : EuclideanSpace ℝ (Fin D)) : ⟪v, ssdProjOp P v⟫ ≤ ‖ssdProjOp P v‖ ^ 2 := by
  have hℓ_pos : 0 < ℓ := Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ
  have hD_pos : 0 < D := Nat.lt_of_lt_of_le hℓ_pos hℓD
  have h_ratio : (ℓ : ℝ) / (D : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.2 hD_pos)).2 (Nat.cast_le.2 hℓD)
  rw [inner_ssdProjOp_eq_mul_norm_sq hP hD_pos hℓ_pos v]
  nlinarith [sq_nonneg ‖ssdProjOp P v‖]

/-- Rayleigh upper bound $\langle v, P P^\top v\rangle \le (D / \ell) \|v\|^2$ for `0 < D` and
`0 < ℓ`. -/
theorem inner_ssdProjOp_le_mul_norm_sq {D ℓ : ℕ} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hP : IsScaledOrthogonalProjMatrix D ℓ P) (hD : 0 < D) (hℓ : 0 < ℓ)
    (v : EuclideanSpace ℝ (Fin D)) :
    ⟪v, ssdProjOp P v⟫ ≤ ((D : ℝ) / (ℓ : ℝ)) * ‖v‖ ^ 2 := by
  have hnonneg : 0 ≤ ⟪v, ssdProjOp P v⟫ := inner_ssdProjOp_nonneg hP hD hℓ v
  rcases hnonneg.eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  · have hcs : ⟪v, ssdProjOp P v⟫ ≤ ‖v‖ * ‖ssdProjOp P v‖ := real_inner_le_norm v (ssdProjOp P v)
    have hsq := pow_le_pow_left₀ hnonneg hcs 2
    rw [mul_pow, norm_ssdProjOp_sq_eq hP v] at hsq
    have hmul :
        ⟪v, ssdProjOp P v⟫ * ⟪v, ssdProjOp P v⟫ ≤
          (((D : ℝ) / (ℓ : ℝ)) * ‖v‖ ^ 2) * ⟪v, ssdProjOp P v⟫ := by
      calc
        ⟪v, ssdProjOp P v⟫ * ⟪v, ssdProjOp P v⟫ = ⟪v, ssdProjOp P v⟫ ^ 2 := (sq _).symm
        _ ≤ ‖v‖ ^ 2 * (((D : ℝ) / (ℓ : ℝ)) * ⟪v, ssdProjOp P v⟫) := hsq
        _ = (((D : ℝ) / (ℓ : ℝ)) * ‖v‖ ^ 2) * ⟪v, ssdProjOp P v⟫ := by ring
    exact le_of_mul_le_mul_right hmul hpos

/-! ### 2. One-step smooth descent and canonical measurable exact line search -/

/-- One-step smooth quadratic upper bound along a projected gradient direction
$x - \alpha P P^\top g(x)$ under `TauCeti.HasLipschitzGrad L f g`,
`IsScaledOrthogonalProjMatrix D ℓ P`, and `0 < ℓ`:
$f(x - \alpha P P^\top g(x)) - f(x) \le (-\alpha + D \alpha^2 L / (2\ell))
\langle g(x), P P^\top g(x)\rangle$. -/
theorem ssd_smooth_quad_step_le {D ℓ : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hP : IsScaledOrthogonalProjMatrix D ℓ P)
    (hℓ : 0 < ℓ) (x : EuclideanSpace ℝ (Fin D)) (α : ℝ) :
    f (x - α • ssdProjOp P (g x)) - f x ≤
      (-α + (D : ℝ) * α ^ 2 * L / (2 * (ℓ : ℝ))) * ⟪g x, ssdProjOp P (g x)⟫ := by
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - α • ssdProjOp P (g x))
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, norm_ssdProjOp_sq_eq hP (g x)] at hdesc
  have hring :
      -(α * ⟪g x, ssdProjOp P (g x)⟫) +
          L / 2 * (α ^ 2 * ((D : ℝ) / (ℓ : ℝ) * ⟪g x, ssdProjOp P (g x)⟫)) =
        (-α + (D : ℝ) * α ^ 2 * L / (2 * (ℓ : ℝ))) * ⟪g x, ssdProjOp P (g x)⟫ := by
    field_simp
  linarith

/-- Predicate stating that `α` is an exact line-search step size along the projected gradient ray
$t \mapsto f(x - t P P^\top g(x))$. -/
def IsSSDExactLineSearchStep {D ℓ : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin ℓ) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (α : ℝ) : Prop :=
  ∀ α' : ℝ, f (x - α • ssdProjOp P (g x)) ≤ f (x - α' • ssdProjOp P (g x))

/-- Defining condition for `IsSSDExactLineSearchStep`. -/
theorem isSSDExactLineSearchStep_def {D ℓ : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin ℓ) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (α : ℝ) :
    IsSSDExactLineSearchStep f g P x α =
      (∀ α' : ℝ, f (x - α • ssdProjOp P (g x)) ≤ f (x - α' • ssdProjOp P (g x))) := rfl

@[simp, grind =]
theorem isSSDExactLineSearchStep_iff {D ℓ : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    {x : EuclideanSpace ℝ (Fin D)} {α : ℝ} :
    IsSSDExactLineSearchStep f g P x α ↔
      ∀ α' : ℝ, f (x - α • ssdProjOp P (g x)) ≤ f (x - α' • ssdProjOp P (g x)) := Iff.rfl

/-- Exact line-search one-step descent inequality for SSD:
$f(x - \alpha P P^\top g(x)) - f(x) \le -(\ell / (2 D L))\langle g(x), P P^\top g(x)\rangle$. -/
theorem ssd_exact_line_search_step_le {D ℓ : ℕ} {L α : ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hP : IsScaledOrthogonalProjMatrix D ℓ P)
    (hL : 0 < L) (hD : 0 < D) (hℓ : 0 < ℓ) {x : EuclideanSpace ℝ (Fin D)}
    (hexact : IsSSDExactLineSearchStep f g P x α) :
    f (x - α • ssdProjOp P (g x)) - f x ≤
      -((ℓ : ℝ) / (2 * (D : ℝ) * L)) * ⟪g x, ssdProjOp P (g x)⟫ := by
  let αOpt : ℝ := (ℓ : ℝ) / ((D : ℝ) * L)
  have hmin : f (x - α • ssdProjOp P (g x)) ≤ f (x - αOpt • ssdProjOp P (g x)) := hexact αOpt
  have hquad := ssd_smooth_quad_step_le hsmooth hP hℓ x αOpt
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  have hℓ' : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  have hL' : L ≠ 0 := hL.ne'
  have hcoeff : -αOpt + (D : ℝ) * αOpt ^ 2 * L / (2 * (ℓ : ℝ)) =
      -((ℓ : ℝ) / (2 * (D : ℝ) * L)) := by dsimp [αOpt]; field_simp; ring
  rw [hcoeff] at hquad
  linarith

/-- Canonical exact line-search step size along the projected gradient direction
$d = P P^\top g(x)$: returns `0` when $d = 0$, or a global ray minimizer when one exists, and `0`
otherwise. -/
def ssdExactStep {D ℓ : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin ℓ) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ := by
  classical
  exact if ssdProjOp P (g x) = 0 then 0
    else if h : ∃ t : ℝ, IsSSDExactLineSearchStep f g P x t then h.choose else 0

/-- Defining formula for `ssdExactStep`. -/
theorem ssdExactStep_def {D ℓ : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin ℓ) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    ssdExactStep f g P x = by
      classical
      exact if ssdProjOp P (g x) = 0 then 0
        else if h : ∃ t : ℝ, IsSSDExactLineSearchStep f g P x t then h.choose else 0 := rfl

private lemma ray_grad_sub_le_of_strongConvexOn {D : ℕ} {γ : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hstrong : StrongConvexOn univ γ f)
    (hd_grad : ∀ y : EuclideanSpace ℝ (Fin D), HasFDerivAt f (innerSL ℝ (g y)) y)
    (x d : EuclideanSpace ℝ (Fin D)) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    ⟪g (x - t₂ • d), d⟫ - ⟪g (x - t₁ • d), d⟫ ≤ -γ * (t₂ - t₁) * ‖d‖ ^ 2 := by
  have h1 := hstrong.add_inner_add_half_le_of_hasFDerivAt (hd_grad (x - t₁ • d)) (x - t₂ • d)
  have h2 := hstrong.add_inner_add_half_le_of_hasFDerivAt (hd_grad (x - t₂ • d)) (x - t₁ • d)
  have hdiff1 : (x - t₂ • d) - (x - t₁ • d) = (t₁ - t₂) • d := by
    rw [sub_sub_sub_cancel_left, ← sub_smul]
  have hdiff2 : (x - t₁ • d) - (x - t₂ • d) = (t₂ - t₁) • d := by
    rw [sub_sub_sub_cancel_left, ← sub_smul]
  rw [hdiff1, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
  rw [hdiff2, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h2
  have hsum :
      (t₂ - t₁) * (⟪g (x - t₂ • d), d⟫ - ⟪g (x - t₁ • d), d⟫) ≤
        (t₂ - t₁) * (-γ * (t₂ - t₁) * ‖d‖ ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left hsum (sub_pos.2 ht)

private lemma exists_ray_stationary_of_strongConvexOn {D : ℕ} {γ L : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hstrong : StrongConvexOn univ γ f) (hγ : 0 < γ)
    (x d : EuclideanSpace ℝ (Fin D)) (hd : d ≠ 0) :
    ∃ tStar : ℝ, ⟪g (x - tStar • d), d⟫ = 0 := by
  let h : ℝ → ℝ := fun t ↦ ⟪g (x - t • d), d⟫
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hd)
  have hγd_pos : 0 < γ * ‖d‖ ^ 2 := mul_pos hγ hd_pos
  let B : ℝ := |h 0| / (γ * ‖d‖ ^ 2) + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hlow_lt : -B < 0 := neg_lt_zero.2 hB_pos
  have h_at_neg : 0 ≤ h (-B) := by
    have hstep := ray_grad_sub_le_of_strongConvexOn hstrong hsmooth.hasFDerivAt x d hlow_lt
    change h 0 - h (-B) ≤ -γ * (0 - -B) * ‖d‖ ^ 2 at hstep
    have hmul : γ * B * ‖d‖ ^ 2 = |h 0| + γ * ‖d‖ ^ 2 := by
      dsimp [B]; field_simp
    have habs : -|h 0| ≤ h 0 := neg_abs_le (h 0)
    linarith
  have h_at_pos : h B ≤ 0 := by
    have hstep := ray_grad_sub_le_of_strongConvexOn hstrong hsmooth.hasFDerivAt x d hB_pos
    change h B - h 0 ≤ -γ * (B - 0) * ‖d‖ ^ 2 at hstep
    have hmul : γ * B * ‖d‖ ^ 2 = |h 0| + γ * ‖d‖ ^ 2 := by
      dsimp [B]; field_simp
    have habs : h 0 ≤ |h 0| := le_abs_self (h 0)
    linarith
  have hcont : Continuous h := by
    refine Continuous.inner ?_ continuous_const
    exact hsmooth.continuous_grad.comp (continuous_const.sub (continuous_id.smul continuous_const))
  have hmem : (0 : ℝ) ∈ Icc (h B) (h (-B)) := ⟨h_at_pos, h_at_neg⟩
  obtain ⟨tStar, _, htStar⟩ :=
    intermediate_value_Icc' (by linarith : -B ≤ B) hcont.continuousOn hmem
  exact ⟨tStar, htStar⟩

private lemma ray_min_iff_stationary_of_strongConvexOn {D ℓ : ℕ} {γ L : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hstrong : StrongConvexOn univ γ f) (hγ : 0 < γ)
    (P : Matrix (Fin D) (Fin ℓ) ℝ) (x : EuclideanSpace ℝ (Fin D))
    (hd : ssdProjOp P (g x) ≠ 0) (t : ℝ) :
    IsSSDExactLineSearchStep f g P x t ↔
      ⟪g (x - t • ssdProjOp P (g x)), ssdProjOp P (g x)⟫ = 0 := by
  set d := ssdProjOp P (g x)
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hd)
  have hstrict_of_stat : ∀ {s : ℝ}, ⟪g (x - s • d), d⟫ = 0 →
      (∀ t' : ℝ, f (x - s • d) ≤ f (x - t' • d)) ∧
      (∀ t' : ℝ, t' ≠ s → f (x - s • d) < f (x - t' • d)) := by
    intro s hs
    have hquad : ∀ t' : ℝ,
        f (x - s • d) + γ / 2 * ((t' - s) ^ 2 * ‖d‖ ^ 2) ≤ f (x - t' • d) := by
      intro t'
      have hp := hstrong.add_inner_add_half_le_of_hasFDerivAt
        (hsmooth.hasFDerivAt (x - s • d)) (x - t' • d)
      have hdiff : (x - t' • d) - (x - s • d) = (s - t') • d := by
        rw [sub_sub_sub_cancel_left, ← sub_smul]
      rw [hdiff, real_inner_smul_right, hs, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        show (s - t') ^ 2 = (t' - s) ^ 2 by ring] at hp
      exact hp
    refine ⟨fun t' ↦ ?_, fun t' ht' ↦ ?_⟩
    · have h1 := hquad t'
      have h2 : 0 ≤ γ / 2 * ((t' - s) ^ 2 * ‖d‖ ^ 2) := by positivity
      linarith
    · have h1 := hquad t'
      have hts : 0 < (t' - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 ht')
      have h2 : 0 < γ / 2 * ((t' - s) ^ 2 * ‖d‖ ^ 2) := by positivity
      linarith
  refine ⟨fun hmin ↦ ?_, fun hstat ↦ (hstrict_of_stat hstat).1⟩
  obtain ⟨tStar, htStar⟩ := exists_ray_stationary_of_strongConvexOn hsmooth hstrong hγ x d hd
  have hle : f (x - t • d) ≤ f (x - tStar • d) := hmin tStar
  by_cases heq : t = tStar
  · rwa [heq]
  · exfalso
    exact (not_lt_of_ge hle) ((hstrict_of_stat htStar).2 t heq)

/-- Under `TauCeti.HasLipschitzGrad L f g` and `StrongConvexOn univ γ f` (`0 < γ`), the canonical
selector `ssdExactStep f g P x` satisfies `IsSSDExactLineSearchStep f g P x`. -/
theorem isSSDExactLineSearchStep_ssdExactStep {D ℓ : ℕ} {γ L : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hstrong : StrongConvexOn univ γ f) (hγ : 0 < γ)
    (P : Matrix (Fin D) (Fin ℓ) ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    IsSSDExactLineSearchStep f g P x (ssdExactStep f g P x) := by
  classical
  rw [ssdExactStep_def]
  by_cases hd : ssdProjOp P (g x) = 0
  · rw [ite_eq_left hd, isSSDExactLineSearchStep_iff]
    intro α'
    simp [hd]
  · rw [ite_eq_right hd]
    obtain ⟨tStar, htStar⟩ := exists_ray_stationary_of_strongConvexOn
      hsmooth hstrong hγ x (ssdProjOp P (g x)) hd
    have hex : ∃ t : ℝ, IsSSDExactLineSearchStep f g P x t :=
      ⟨tStar, (ray_min_iff_stationary_of_strongConvexOn hsmooth hstrong hγ P x hd tStar).2 htStar⟩
    rw [dite_eq_left hex]
    exact hex.choose_spec

/-- Exact line-search one-step descent inequality specialized to `ssdExactStep`. -/
theorem ssd_exactStep_sub_le {D ℓ : ℕ} {γ L : ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hstrong : StrongConvexOn univ γ f) (hγ : 0 < γ)
    (hP : IsScaledOrthogonalProjMatrix D ℓ P) (hL : 0 < L) (hD : 0 < D) (hℓ : 0 < ℓ)
    (x : EuclideanSpace ℝ (Fin D)) :
    f (x - ssdExactStep f g P x • ssdProjOp P (g x)) - f x ≤
      -((ℓ : ℝ) / (2 * (D : ℝ) * L)) * ⟪g x, ssdProjOp P (g x)⟫ :=
  ssd_exact_line_search_step_le hsmooth hP hL hD hℓ
    (isSSDExactLineSearchStep_ssdExactStep hsmooth hstrong hγ P x)

/-- Joint Borel measurability of `(x, P) ↦ ssdExactStep f g P x` on
`EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ` when `f` is `L`-smooth and `γ`-strongly
convex (`0 < γ`). -/
theorem measurable_ssdExactStep {D ℓ : ℕ} {γ L : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hstrong : StrongConvexOn univ γ f) (hγ : 0 < γ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ ↦
      ssdExactStep f g p.2 p.1) := by
  let dir : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ → EuclideanSpace ℝ (Fin D) :=
    fun p ↦ ssdProjOp p.2 (g p.1)
  have hcont_dir : Continuous dir :=
    continuous_ssdProjOp.comp (continuous_snd.prodMk (hsmooth.continuous_grad.comp continuous_fst))
  let Z : Set (EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ) := {p | dir p = 0}
  have hZ_meas : MeasurableSet Z := (isClosed_singleton.preimage hcont_dir).measurableSet
  refine measurable_of_Iic fun a ↦ ?_
  let S : Set (EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ) :=
    {p | ⟪g (p.1 - a • dir p), dir p⟫ ≤ 0}
  have hS_meas : MeasurableSet S := by
    have hcont_ray :
        Continuous (fun p : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ ↦
          ⟪g (p.1 - a • dir p), dir p⟫) :=
      Continuous.inner
        (hsmooth.continuous_grad.comp (continuous_fst.sub (hcont_dir.const_smul a)))
        hcont_dir
    exact (isClosed_Iic.preimage hcont_ray).measurableSet
  have hpre :
      (fun p : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ ↦
          ssdExactStep f g p.2 p.1) ⁻¹' Iic a =
        (if 0 ≤ a then Z else ∅) ∪ (Zᶜ ∩ S) := by
    ext p
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases hpZ : p ∈ Z
    · have hd0 : ssdProjOp p.2 (g p.1) = 0 := hpZ
      have hstep0 : ssdExactStep f g p.2 p.1 = 0 := by
        classical
        rw [ssdExactStep_def, ite_eq_left hd0]
      rw [hstep0]
      by_cases ha : 0 ≤ a <;> simp [hpZ, ha]
    · have hd : ssdProjOp p.2 (g p.1) ≠ 0 := hpZ
      have hexact := isSSDExactLineSearchStep_ssdExactStep hsmooth hstrong hγ p.2 p.1
      have hstat : ⟪g (p.1 - ssdExactStep f g p.2 p.1 • dir p), dir p⟫ = 0 :=
        (ray_min_iff_stationary_of_strongConvexOn hsmooth hstrong hγ p.2 p.1 hd _).1 hexact
      have hanti : StrictAnti (fun t : ℝ ↦ ⟪g (p.1 - t • dir p), dir p⟫) := by
        intro t₁ t₂ ht
        have hle := ray_grad_sub_le_of_strongConvexOn
          hstrong hsmooth.hasFDerivAt p.1 (dir p) ht
        have hd_pos : 0 < ‖dir p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hd)
        have hneg : -γ * (t₂ - t₁) * ‖dir p‖ ^ 2 < 0 := by
          have : 0 < γ * (t₂ - t₁) * ‖dir p‖ ^ 2 :=
            mul_pos (mul_pos hγ (sub_pos.2 ht)) hd_pos
          linarith
        linarith
      have hiff : ssdExactStep f g p.2 p.1 ≤ a ↔ p ∈ S := by
        change ssdExactStep f g p.2 p.1 ≤ a ↔ ⟪g (p.1 - a • dir p), dir p⟫ ≤ 0
        rw [← hstat]
        exact hanti.le_iff_ge.symm
      by_cases ha : 0 ≤ a <;> simp [hpZ, ha, hiff]
  rw [hpre]
  refine MeasurableSet.union ?_ (hZ_meas.compl.inter hS_meas)
  split_ifs
  · exact hZ_meas
  · exact MeasurableSet.empty

/-! ### 3. Armijo backtracking line search and Borel measurability -/

/-- Armijo sufficient decrease condition for SSD along the projected gradient direction:
$f(x - \alpha P P^\top g(x)) \le f(x) - \beta \alpha \|P P^\top g(x)\|^2$. -/
def SSDArmijo {D ℓ : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin ℓ) ℝ)
    (β : ℝ) (x : EuclideanSpace ℝ (Fin D)) (α : ℝ) : Prop :=
  f (x - α • ssdProjOp P (g x)) ≤ f x - β * α * ‖ssdProjOp P (g x)‖ ^ 2

/-- Defining condition for `SSDArmijo`. -/
theorem ssdArmijo_def {D ℓ : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin ℓ) ℝ)
    (β : ℝ) (x : EuclideanSpace ℝ (Fin D)) (α : ℝ) :
    SSDArmijo f g P β x α =
      (f (x - α • ssdProjOp P (g x)) ≤ f x - β * α * ‖ssdProjOp P (g x)‖ ^ 2) := rfl

@[simp, grind =]
theorem ssdArmijo_iff {D ℓ : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    {β : ℝ} {x : EuclideanSpace ℝ (Fin D)} {α : ℝ} :
    SSDArmijo f g P β x α ↔
      f (x - α • ssdProjOp P (g x)) ≤ f x - β * α * ‖ssdProjOp P (g x)‖ ^ 2 := Iff.rfl

/-- Every step size $\alpha \in [0, \ell / (D L)]$ satisfies the SSD Armijo condition whenever
$\beta \le \ell / (2 D)$. -/
theorem ssdArmijo_of_le {D ℓ : ℕ} {L β α : ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hP : IsScaledOrthogonalProjMatrix D ℓ P)
    (hL : 0 < L) (hD : 0 < D) (hℓ : 0 < ℓ) (hβ : β ≤ (ℓ : ℝ) / (2 * (D : ℝ)))
    (x : EuclideanSpace ℝ (Fin D)) (hα : α ∈ Icc 0 ((ℓ : ℝ) / ((D : ℝ) * L))) :
    SSDArmijo f g P β x α := by
  rw [ssdArmijo_iff]
  have hquad := ssd_smooth_quad_step_le hsmooth hP hℓ x α
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 hℓ
  have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
  have hα_ub : (D : ℝ) * L * α ≤ (ℓ : ℝ) := by
    have h1 := (le_div_iff₀ (mul_pos hD_pos hL)).1 hα.2; linarith
  have hmul : (D : ℝ) * α ^ 2 * L ≤ (ℓ : ℝ) * α := by
    calc
      (D : ℝ) * α ^ 2 * L = ((D : ℝ) * L * α) * α := by ring
      _ ≤ (ℓ : ℝ) * α := mul_le_mul_of_nonneg_right hα_ub hα.1
  have hdiv : (D : ℝ) * α ^ 2 * L / (2 * (ℓ : ℝ)) ≤ α / 2 := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (ℓ : ℝ)) two_pos]; linarith
  have h_half : -α + (D : ℝ) * α ^ 2 * L / (2 * (ℓ : ℝ)) ≤ -(α / 2) := by linarith
  have hstep1 :
      f (x - α • ssdProjOp P (g x)) - f x ≤ -(α / 2) * ⟪g x, ssdProjOp P (g x)⟫ :=
    hquad.trans (mul_le_mul_of_nonneg_right h_half (inner_ssdProjOp_nonneg hP hD hℓ (g x)))
  rw [inner_ssdProjOp_eq_mul_norm_sq hP hD hℓ (g x)] at hstep1
  have hstep2 :
      -(α / 2) * (((ℓ : ℝ) / (D : ℝ)) * ‖ssdProjOp P (g x)‖ ^ 2) =
        -(((ℓ : ℝ) / (2 * (D : ℝ))) * α * ‖ssdProjOp P (g x)‖ ^ 2) := by field_simp
  have hβ_le :
      β * α * ‖ssdProjOp P (g x)‖ ^ 2 ≤
        ((ℓ : ℝ) / (2 * (D : ℝ))) * α * ‖ssdProjOp P (g x)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ hα.1) (sq_nonneg _)
  linarith

/-- Existence of a finite backtracking exponent $m \in \mathbb{N}$ such that
$\alpha = c^m \alpha_{\max}$ satisfies `SSDArmijo`. -/
theorem exists_ssd_backtracking_exp {D ℓ : ℕ} {L β c αMax : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hP : IsScaledOrthogonalProjMatrix D ℓ P)
    (hL : 0 < L) (hD : 0 < D) (hℓ : 0 < ℓ) (hαMax : 0 < αMax) (hc0 : 0 < c) (hc1 : c < 1)
    (hβ : β ≤ (ℓ : ℝ) / (2 * (D : ℝ))) (x : EuclideanSpace ℝ (Fin D)) :
    ∃ m : ℕ, SSDArmijo f g P β x (c ^ m * αMax) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 hℓ
  have hlim : Tendsto (fun m : ℕ ↦ c ^ m * αMax) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).mul_const αMax
  have hev : ∀ᶠ m : ℕ in atTop, c ^ m * αMax < (ℓ : ℝ) / ((D : ℝ) * L) :=
    (tendsto_order.1 hlim).2 _ (by positivity)
  obtain ⟨m, hm⟩ := hev.exists
  exact ⟨m, ssdArmijo_of_le hsmooth hP hL hD hℓ hβ x ⟨by positivity, hm.le⟩⟩

/-- Minimal backtracking exponent $m \in \mathbb{N}$ achieving `SSDArmijo` at $c^m \alpha_{\max}$
(corresponding to $\max_{m \in \mathbb{N}} c^m \alpha_{\max}$ for $c \in (0, 1)$), or `0` if none
exists. -/
def ssdBacktrackingExp {D ℓ : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin ℓ) ℝ)
    (β c αMax : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, SSDArmijo f g P β x (c ^ m * αMax) then Nat.find h else 0

/-- Defining formula for `ssdBacktrackingExp`. -/
theorem ssdBacktrackingExp_def {D ℓ : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin ℓ) ℝ)
    (β c αMax : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    ssdBacktrackingExp f g P β c αMax x = by
      classical
      exact if h : ∃ m : ℕ, SSDArmijo f g P β x (c ^ m * αMax) then Nat.find h else 0 := rfl

/-- Backtracking step size $\alpha = c^m \alpha_{\max}$ selected by `ssdBacktrackingExp`. -/
def ssdBacktrackingStep {D ℓ : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin ℓ) ℝ)
    (β c αMax : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  c ^ ssdBacktrackingExp f g P β c αMax x * αMax

/-- Defining formula for `ssdBacktrackingStep`. -/
theorem ssdBacktrackingStep_def {D ℓ : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin ℓ) ℝ)
    (β c αMax : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    ssdBacktrackingStep f g P β c αMax x = c ^ ssdBacktrackingExp f g P β c αMax x * αMax := rfl

/-- The step size `ssdBacktrackingStep` satisfies `SSDArmijo`. -/
theorem ssdArmijo_ssdBacktrackingStep {D ℓ : ℕ} {L β c αMax : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hP : IsScaledOrthogonalProjMatrix D ℓ P)
    (hL : 0 < L) (hD : 0 < D) (hℓ : 0 < ℓ) (hαMax : 0 < αMax) (hc0 : 0 < c) (hc1 : c < 1)
    (hβ : β ≤ (ℓ : ℝ) / (2 * (D : ℝ))) (x : EuclideanSpace ℝ (Fin D)) :
    SSDArmijo f g P β x (ssdBacktrackingStep f g P β c αMax x) := by
  classical
  have hex := exists_ssd_backtracking_exp hsmooth hP hL hD hℓ hαMax hc0 hc1 hβ x
  have hm : ssdBacktrackingExp f g P β c αMax x = Nat.find hex := by
    rw [ssdBacktrackingExp_def, dite_eq_left hex]
  rw [ssdBacktrackingStep_def, hm]
  exact Nat.find_spec hex

/-- Lower bound $\min\{\alpha_{\max}, \ell c / (D L)\} \le \alpha$ for the backtracking step size
`ssdBacktrackingStep`. -/
theorem min_alphaMax_le_ssdBacktrackingStep {D ℓ : ℕ} {L β c αMax : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hP : IsScaledOrthogonalProjMatrix D ℓ P)
    (hL : 0 < L) (hD : 0 < D) (hℓ : 0 < ℓ) (hαMax : 0 < αMax) (hc0 : 0 < c) (hc1 : c < 1)
    (hβ : β ≤ (ℓ : ℝ) / (2 * (D : ℝ))) (x : EuclideanSpace ℝ (Fin D)) :
    min αMax ((ℓ : ℝ) * c / ((D : ℝ) * L)) ≤ ssdBacktrackingStep f g P β c αMax x := by
  classical
  have hex := exists_ssd_backtracking_exp hsmooth hP hL hD hℓ hαMax hc0 hc1 hβ x
  have hm : ssdBacktrackingExp f g P β c αMax x = Nat.find hex := by
    rw [ssdBacktrackingExp_def, dite_eq_left hex]
  rw [ssdBacktrackingStep_def, hm]
  generalize hfind : Nat.find hex = m
  cases m with
  | zero => simp
  | succ n =>
    have hlt : n < Nat.find hex := by omega
    have hnot : ¬ SSDArmijo f g P β x (c ^ n * αMax) := Nat.find_min hex hlt
    have hgt : (ℓ : ℝ) / ((D : ℝ) * L) < c ^ n * αMax := by
      by_contra hle; push Not at hle
      exact hnot (ssdArmijo_of_le hsmooth hP hL hD hℓ hβ x ⟨by positivity, hle⟩)
    have hmul : (ℓ : ℝ) * c / ((D : ℝ) * L) < c ^ (n + 1) * αMax := by
      calc
        (ℓ : ℝ) * c / ((D : ℝ) * L) = c * ((ℓ : ℝ) / ((D : ℝ) * L)) := by ring
        _ < c * (c ^ n * αMax) := mul_lt_mul_of_pos_left hgt hc0
        _ = c ^ (n + 1) * αMax := by rw [pow_succ']; ring
    exact (min_le_right _ _).trans hmul.le

private lemma ssd_backtracking_step_le {D ℓ : ℕ} {L β c αMax α : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hP : IsScaledOrthogonalProjMatrix D ℓ P) (hℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D)
    (hL : 0 < L) (hαMax : 0 < αMax) (hc0 : 0 < c) (hβ0 : 0 ≤ β)
    {x : EuclideanSpace ℝ (Fin D)} (harmijo : SSDArmijo f g P β x α)
    (hα_lb : min αMax ((ℓ : ℝ) * c / ((D : ℝ) * L)) ≤ α) :
    f (x - α • ssdProjOp P (g x)) - f x ≤
      -min (β * αMax) ((ℓ : ℝ) * c * β / ((D : ℝ) * L)) * ⟪g x, ssdProjOp P (g x)⟫ := by
  have hℓ_pos : 0 < ℓ := Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ
  have hD_pos : 0 < D := Nat.lt_of_lt_of_le hℓ_pos hℓD
  have hmin_eq :
      min (β * αMax) ((ℓ : ℝ) * c * β / ((D : ℝ) * L)) =
        β * min αMax ((ℓ : ℝ) * c / ((D : ℝ) * L)) := by
    rw [mul_min_of_nonneg _ _ hβ0]; congr 1; ring
  have hmin_nonneg : 0 ≤ min (β * αMax) ((ℓ : ℝ) * c * β / ((D : ℝ) * L)) := by
    rw [hmin_eq]
    have hD_cast : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD_pos
    have hℓ_cast : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 hℓ_pos
    positivity
  have hβα_lb : min (β * αMax) ((ℓ : ℝ) * c * β / ((D : ℝ) * L)) ≤ β * α := by
    rw [hmin_eq]; exact mul_le_mul_of_nonneg_left hα_lb hβ0
  have h_inn_nonneg : 0 ≤ ⟪g x, ssdProjOp P (g x)⟫ :=
    inner_ssdProjOp_nonneg hP hD_pos hℓ_pos (g x)
  have h_inn_le : ⟪g x, ssdProjOp P (g x)⟫ ≤ ‖ssdProjOp P (g x)‖ ^ 2 :=
    inner_ssdProjOp_le_norm_sq hP hℓ hℓD (g x)
  have hprod :
      min (β * αMax) ((ℓ : ℝ) * c * β / ((D : ℝ) * L)) * ⟪g x, ssdProjOp P (g x)⟫ ≤
        β * α * ‖ssdProjOp P (g x)‖ ^ 2 :=
    mul_le_mul hβα_lb h_inn_le h_inn_nonneg (hmin_nonneg.trans hβα_lb)
  have harm := ssdArmijo_iff.1 harmijo
  linarith

/-- One-step decrease inequality specialized to the canonical backtracking step size
`ssdBacktrackingStep`. -/
theorem ssd_backtrackingStep_sub_le {D ℓ : ℕ} {L β c αMax : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {P : Matrix (Fin D) (Fin ℓ) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hP : IsScaledOrthogonalProjMatrix D ℓ P)
    (hℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D) (hL : 0 < L) (hαMax : 0 < αMax) (hc0 : 0 < c) (hc1 : c < 1)
    (hβ0 : 0 ≤ β) (hβ : β ≤ (ℓ : ℝ) / (2 * (D : ℝ))) (x : EuclideanSpace ℝ (Fin D)) :
    f (x - ssdBacktrackingStep f g P β c αMax x • ssdProjOp P (g x)) - f x ≤
      -min (β * αMax) ((ℓ : ℝ) * c * β / ((D : ℝ) * L)) * ⟪g x, ssdProjOp P (g x)⟫ := by
  have hℓ_pos : 0 < ℓ := Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ
  have hD_pos : 0 < D := Nat.lt_of_lt_of_le hℓ_pos hℓD
  exact ssd_backtracking_step_le hP hℓ hℓD hL hαMax hc0 hβ0
    (ssdArmijo_ssdBacktrackingStep hsmooth hP hL hD_pos hℓ_pos hαMax hc0 hc1 hβ x)
    (min_alphaMax_le_ssdBacktrackingStep hsmooth hP hL hD_pos hℓ_pos hαMax hc0 hc1 hβ x)

/-- Joint Borel measurability of `(x, P) ↦ ssdBacktrackingExp f g P β c αMax x` when `f` and `g`
are continuous. -/
theorem measurable_ssdBacktrackingExp {D ℓ : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hf : Continuous f)
    (hg : Continuous g) (β c αMax : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ ↦
      ssdBacktrackingExp f g p.2 β c αMax p.1) := by
  let dir : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ → EuclideanSpace ℝ (Fin D) :=
    fun p ↦ ssdProjOp p.2 (g p.1)
  have hcont_dir : Continuous dir :=
    continuous_ssdProjOp.comp (continuous_snd.prodMk (hg.comp continuous_fst))
  let A : ℕ → Set (EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ) :=
    fun n ↦ {p | SSDArmijo f g p.2 β p.1 (c ^ n * αMax)}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := by
    intro n
    have hcont_lhs :
        Continuous (fun p : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ ↦
          f (p.1 - (c ^ n * αMax) • dir p)) :=
      hf.comp (continuous_fst.sub (hcont_dir.const_smul (c ^ n * αMax)))
    have hcont_rhs :
        Continuous (fun p : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ ↦
          f p.1 - β * (c ^ n * αMax) * ‖dir p‖ ^ 2) :=
      (hf.comp continuous_fst).sub ((hcont_dir.norm.pow 2).const_mul (β * (c ^ n * αMax)))
    exact (isClosed_le hcont_lhs hcont_rhs).measurableSet
  refine measurable_to_countable' fun m ↦ ?_
  cases m with
  | zero =>
    have hpre0 :
        (fun p : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ ↦
            ssdBacktrackingExp f g p.2 β c αMax p.1) ⁻¹' {0} =
          A 0 ∪ (⋃ n : ℕ, A n)ᶜ := by
      ext p
      classical
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion,
        ssdBacktrackingExp_def]
      by_cases hex : ∃ n : ℕ, SSDArmijo f g p.2 β p.1 (c ^ n * αMax)
      · rw [dite_eq_left hex, Nat.find_eq_zero]
        exact ⟨fun h0 ↦ Or.inl h0, fun h ↦ h.elim id fun hno ↦ (hno hex).elim⟩
      · rw [dite_eq_right hex]
        exact ⟨fun _ ↦ Or.inr hex, fun _ ↦ rfl⟩
    rw [hpre0]
    exact (hA_meas 0).union (MeasurableSet.iUnion hA_meas).compl
  | succ k =>
    have hpres :
        (fun p : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ ↦
            ssdBacktrackingExp f g p.2 β c αMax p.1) ⁻¹' {k + 1} =
          A (k + 1) ∩ ⋂ j : Fin (k + 1), (A j.1)ᶜ := by
      ext p
      classical
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff,
        ssdBacktrackingExp_def]
      by_cases hex : ∃ n : ℕ, SSDArmijo f g p.2 β p.1 (c ^ n * αMax)
      · rw [dite_eq_left hex, Nat.find_eq_iff]
        refine ⟨fun ⟨hk, hlt⟩ ↦ ⟨hk, fun j ↦ hlt j.1 j.isLt⟩,
          fun ⟨hk, hlt⟩ ↦ ⟨hk, fun j hj ↦ hlt ⟨j, hj⟩⟩⟩
      · rw [dite_eq_right hex]
        refine ⟨fun h0 ↦ (Nat.succ_ne_zero k h0.symm).elim, fun ⟨hk, _⟩ ↦ (hex ⟨k + 1, hk⟩).elim⟩
    rw [hpres]
    exact (hA_meas (k + 1)).inter (MeasurableSet.iInter fun j ↦ (hA_meas j.1).compl)

/-- Joint Borel measurability of `(x, P) ↦ ssdBacktrackingStep f g P β c αMax x` when `f` and `g`
are continuous. -/
theorem measurable_ssdBacktrackingStep {D ℓ : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hf : Continuous f)
    (hg : Continuous g) (β c αMax : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin ℓ) ℝ ↦
      ssdBacktrackingStep f g p.2 β c αMax p.1) :=
  (measurable_of_countable fun m : ℕ ↦ c ^ m * αMax).comp
    (measurable_ssdBacktrackingExp hf hg β c αMax)

/-! ### 4. Concrete cyclic coordinate-block subspace projection ensemble -/

/-- Explicit cyclic coordinate-block subspace projection matrix ensemble
$P(\omega) \in \mathbb{R}^{D \times \ell}$ for $\omega \in \mathrm{Fin}\,D$, with entries
$\sqrt{D/\ell}$ when $i = (j + \omega) \bmod D$ and $0$ otherwise. -/
def cyclicCoordProjMatrix (D ℓ : ℕ) (ω : Fin D) : Matrix (Fin D) (Fin ℓ) ℝ :=
  fun i j ↦ if i.val = (j.val + ω.val) % D then Real.sqrt ((D : ℝ) / (ℓ : ℝ)) else 0

/-- Defining entry formula for `cyclicCoordProjMatrix`. -/
theorem cyclicCoordProjMatrix_apply (D ℓ : ℕ) (ω : Fin D) (i : Fin D) (j : Fin ℓ) :
    cyclicCoordProjMatrix D ℓ ω i j =
      if i.val = (j.val + ω.val) % D then Real.sqrt ((D : ℝ) / (ℓ : ℝ)) else 0 := rfl

/-- Measurability of `cyclicCoordProjMatrix D ℓ` on `Fin D`. -/
theorem measurable_cyclicCoordProjMatrix (D ℓ : ℕ) :
    Measurable (cyclicCoordProjMatrix D ℓ) :=
  measurable_of_countable _

private lemma cyclicCoord_inj_of_le {D ℓ : ℕ} (hℓD : ℓ ≤ D) (ω : Fin D)
    {j₁ j₂ : Fin ℓ} (h : (j₁.val + ω.val) % D = (j₂.val + ω.val) % D) : j₁ = j₂ := by
  have hmod : Nat.ModEq D (j₁.val + ω.val) (j₂.val + ω.val) := h
  have hcancel : Nat.ModEq D j₁.val j₂.val := Nat.ModEq.add_right_cancel' ω.val hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_lt_of_le j₁.isLt hℓD),
    Nat.mod_eq_of_lt (lt_of_lt_of_le j₂.isLt hℓD)] at hcancel
  exact Fin.ext hcancel

/-- Every realization `cyclicCoordProjMatrix D ℓ ω` satisfies
`IsScaledOrthogonalProjMatrix D ℓ` ($P(\omega)^\top P(\omega) = (D/\ell) I_\ell$) when
`1 ≤ ℓ` and `ℓ ≤ D`. -/
theorem isScaledOrthogonalProjMatrix_cyclicCoordProjMatrix {D ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D) (ω : Fin D) :
    IsScaledOrthogonalProjMatrix D ℓ (cyclicCoordProjMatrix D ℓ ω) := by
  have hℓ_pos : 0 < ℓ := Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ
  have hD_pos : 0 < D := Nat.lt_of_lt_of_le hℓ_pos hℓD
  have hratio_nonneg : 0 ≤ (D : ℝ) / (ℓ : ℝ) := by positivity
  rw [isScaledOrthogonalProjMatrix_iff]
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cyclicCoordProjMatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hj : j₁ = j₂
  · subst hj
    let i₀ : Fin D := ⟨(j₁.val + ω.val) % D, Nat.mod_lt _ hD_pos⟩
    rw [ite_eq_left_iff.2 (fun hnot ↦ (hnot rfl).elim), mul_one, Finset.sum_eq_single i₀]
    · have hi₀ : i₀.val = (j₁.val + ω.val) % D := rfl
      rw [ite_eq_left_iff.2 (fun hnot ↦ (hnot hi₀).elim)]
      exact Real.mul_self_sqrt hratio_nonneg
    · intro i _ hi
      have hne : i.val ≠ (j₁.val + ω.val) % D := fun hval ↦ hi (Fin.ext hval)
      rw [ite_eq_right_iff.2 (fun hpos ↦ (hne hpos).elim), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  · rw [ite_eq_right_iff.2 (fun hpos ↦ (hj hpos).elim), mul_zero, Finset.sum_eq_zero]
    intro i _
    by_cases hi1 : i.val = (j₁.val + ω.val) % D
    · have hi2 : i.val ≠ (j₂.val + ω.val) % D :=
        fun h2 ↦ hj (cyclicCoord_inj_of_le hℓD ω (hi1.symm.trans h2))
      rw [ite_eq_right_iff.2 (fun hpos ↦ (hi2 hpos).elim), mul_zero]
    · rw [ite_eq_right_iff.2 (fun hpos ↦ (hi1 hpos).elim), zero_mul]

/-- The uniform expectation over $\omega \in \mathrm{Fin}\,D$ of
$P(\omega) P(\omega)^\top$ equals the identity matrix $I_D$ when `1 ≤ ℓ` and `ℓ ≤ D`. -/
theorem avg_ssdProjMatrix_cyclicCoordProjMatrix {D ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D) :
    (D : ℝ)⁻¹ • ∑ ω : Fin D, ssdProjMatrix (cyclicCoordProjMatrix D ℓ ω) =
      (1 : Matrix (Fin D) (Fin D) ℝ) := by
  have hℓ_pos : 0 < ℓ := Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ
  have hD_pos : 0 < D := Nat.lt_of_lt_of_le hℓ_pos hℓD
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD_pos.ne'
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ_pos.ne'
  have hratio_nonneg : 0 ≤ (D : ℝ) / (ℓ : ℝ) := by positivity
  ext i₁ i₂
  simp only [Matrix.smul_apply, Matrix.sum_apply, ssdProjMatrix_def, Matrix.mul_apply,
    Matrix.transpose_apply, cyclicCoordProjMatrix_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hi : i₁ = i₂
  · subst hi
    rw [ite_eq_left_iff.2 (fun hnot ↦ (hnot rfl).elim), Finset.sum_comm]
    have hinner : ∀ j : Fin ℓ,
        (∑ x : Fin D,
          (if i₁.val = (j.val + x.val) % D then Real.sqrt ((D : ℝ) / (ℓ : ℝ)) else 0) *
            (if i₁.val = (j.val + x.val) % D then Real.sqrt ((D : ℝ) / (ℓ : ℝ)) else 0)) =
          (D : ℝ) / (ℓ : ℝ) := by
      intro j
      have hjD : j.val < D := lt_of_lt_of_le j.isLt hℓD
      let ω₀ : Fin D := ⟨(i₁.val + D - j.val) % D, Nat.mod_lt _ hD_pos⟩
      have hω₀_eq : i₁.val = (j.val + ω₀.val) % D := by
        dsimp [ω₀]
        rw [Nat.add_mod_mod, show j.val + (i₁.val + D - j.val) = i₁.val + D by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i₁.isLt]
      rw [Finset.sum_eq_single ω₀]
      · rw [ite_eq_left_iff.2 (fun hnot ↦ (hnot hω₀_eq).elim)]
        exact Real.mul_self_sqrt hratio_nonneg
      · intro ω _ hω
        have hne : i₁.val ≠ (j.val + ω.val) % D := by
          intro hval
          have hmod : Nat.ModEq D (j.val + ω.val) (j.val + ω₀.val) := hval.symm.trans hω₀_eq
          have hcancel : Nat.ModEq D ω.val ω₀.val := Nat.ModEq.add_left_cancel' j.val hmod
          rw [Nat.ModEq, Nat.mod_eq_of_lt ω.isLt, Nat.mod_eq_of_lt ω₀.isLt] at hcancel
          exact hω (Fin.ext hcancel)
        rw [ite_eq_right_iff.2 (fun hpos ↦ (hne hpos).elim), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ ω₀) hnot
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rw [ite_eq_right_iff.2 (fun hpos ↦ (hi hpos).elim), Finset.sum_eq_zero, mul_zero]
    intro ω _
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h1 : i₁.val = (j.val + ω.val) % D
    · have h2 : i₂.val ≠ (j.val + ω.val) % D := fun h2 ↦ hi (Fin.ext (h1.trans h2.symm))
      rw [ite_eq_right_iff.2 (fun hpos ↦ (h2 hpos).elim), mul_zero]
    · rw [ite_eq_right_iff.2 (fun hpos ↦ (h1 hpos).elim), zero_mul]

/-- For every vector `v : EuclideanSpace ℝ (Fin D)`, the uniform average over `ω : Fin D` of
$\langle v, P(\omega) P(\omega)^\top v\rangle$ equals $\|v\|^2$. -/
theorem avg_inner_ssdProjOp_cyclicCoordProjMatrix {D ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓD : ℓ ≤ D) (v : EuclideanSpace ℝ (Fin D)) :
    (D : ℝ)⁻¹ * ∑ ω : Fin D, ⟪v, ssdProjOp (cyclicCoordProjMatrix D ℓ ω) v⟫ = ‖v‖ ^ 2 := by
  have hmat := avg_ssdProjMatrix_cyclicCoordProjMatrix hℓ hℓD
  have hsum_lin : ∀ (s : Finset (Fin D)),
      Optimization.euclideanLin
          (∑ ω ∈ s, ssdProjMatrix (cyclicCoordProjMatrix D ℓ ω)) v =
        ∑ ω ∈ s, ssdProjOp (cyclicCoordProjMatrix D ℓ ω) v := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [Optimization.euclideanLin_zero]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Optimization.euclideanLin_add,
        LinearMap.add_apply, ih, ssdProjOp_def]
  have hlin :
      Optimization.euclideanLin
          ((D : ℝ)⁻¹ • ∑ ω : Fin D, ssdProjMatrix (cyclicCoordProjMatrix D ℓ ω)) v =
        (D : ℝ)⁻¹ • ∑ ω : Fin D, ssdProjOp (cyclicCoordProjMatrix D ℓ ω) v := by
    rw [Optimization.euclideanLin_smul, LinearMap.smul_apply, hsum_lin]
  calc
    (D : ℝ)⁻¹ * ∑ ω : Fin D, ⟪v, ssdProjOp (cyclicCoordProjMatrix D ℓ ω) v⟫
      = ⟪v, (D : ℝ)⁻¹ • ∑ ω : Fin D, ssdProjOp (cyclicCoordProjMatrix D ℓ ω) v⟫ := by
        rw [real_inner_smul_right, inner_sum]
    _ = ⟪v, Optimization.euclideanLin
          ((D : ℝ)⁻¹ • ∑ ω : Fin D, ssdProjMatrix (cyclicCoordProjMatrix D ℓ ω)) v⟫ := by
        rw [hlin]
    _ = ⟪v, v⟫ := by rw [hmat, Optimization.euclideanLin_one, LinearMap.id_apply]
    _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v

end Papers.arxiv_2505_00162

end
