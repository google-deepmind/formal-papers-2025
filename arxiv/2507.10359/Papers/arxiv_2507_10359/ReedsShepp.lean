module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Laville, Théo Bertrand, "Dynamic
   off-the-grid untangling of curves by Riemannian metric", arXiv:2507.10359,
   https://arxiv.org/abs/2507.10359. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import PaperLib.Geometry.Riemannian.SasakiMetric
public import Papers.arxiv_2507_10359.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FirstVariation
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.Riemannian.Coercive
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Relaxed Reeds–Shepp Metric, Levi-Civita Connection, and Sasaki Framework (`arXiv:2507.10359`)

This module formalizes Section 3, Appendix C, and Appendix D of Bertrand and Laville, *Dynamic
off-the-grid untangling of curves by Riemannian metric* (`arXiv:2507.10359`), using only standard
Lean axioms.

## Main results

* **Metric tensor and inverse** (`reedsSheppMatrix_isSymm`, `reedsSheppQuad_bounds`,
  `reedsSheppQuad_pos`, `reedsSheppMatrix_mul_inv`, `reedsSheppInvMatrix_mul`,
  `reedsSheppMatrix_periodic`): symmetry, uniform equivalence with the Euclidean norm, positive
  definiteness, explicit contravariant inverse, and `2π`-periodicity in `θ`.
* **Rotation-sign note and repair** (`reedsSheppQuad_eq_rotMatrix_transpose`,
  `erratum_reedsShepp_rotation_sign`): proves the repaired conjugation identity
  `g = R_θ diag(1, ε⁻², ξ²) R_θᵀ` and gives an explicit counterexample showing that omitting the
  transpose yields `8 ≠ 2` at `ε = 1 / 2`, `ξ = 1`, `θ = π / 4`, `v = (1, 1, 0)`.
* **Analytic Riemannian structures on `RotoTrans 2 = ℝ² × S¹` and `ℝ³`**
  (`reedsSheppRotoTransMetric`, `reedsSheppRiemannianMetric`, `rotoTransCover`,
  `isLocalRiemannianIsometry_rotoTransCover`): constructs the relaxed Reeds–Shepp metric directly as
  an analytic `Bundle.ContMDiffRiemannianMetric` on the quotient manifold `RotoTrans 2 = ℝ² × S¹`,
  and proves that the universal covering map `(x, y, θ) ↦ ((x, y), (cos θ, sin θ))` is a local
  Riemannian isometry from `(ℝ³, reedsSheppRiemannianMetric)` to
  `(RotoTrans 2, reedsSheppRotoTransMetric)`.
* **Levi-Civita Christoffel symbols and geodesic equation** (`reedsSheppChristoffel`, all 7
  nonzero formulas and vanishing of the remaining entries,
  `reedsSheppRiemannianMetric_christoffelMap_eq` equating the Koszul-derived
  `TauCeti.Manifold.christoffelMap` of `leviCivitaConnection` to `reedsSheppChristoffel`, and
  `geodesic_eulerLagrange_iff`).
* **Riemannian optimization and Sasaki metric** (`reedsSheppRiemannianGrad`,
  `reedsSheppBilin_riemannianGrad`, `riemannianGradDescentStep`, genuine `TangentBundle`
  `sasakiInner`, `reedsSheppSasakiMetric`, and `reedsSheppRotoTransSasakiMetric` via
  `RiemannianGeometry.sasakiRiemannianMetric`, and `sasakiPenalizedEnergy` with vanishing penalty
  along piecewise-geodesic trajectories).
-/

public section

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2507_10359

/-! ### Relaxed Reeds–Shepp metric tensor, inverse, and norm equivalence -/

/-- The relaxed Reeds–Shepp metric tensor matrix `g_{ij}(θ)` is symmetric. -/
theorem reedsSheppMatrix_isSymm (ε ξ θ : ℝ) :
    (reedsSheppMatrix ε ξ θ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reedsSheppMatrix_def, Matrix.transpose_apply]

/-- The relaxed Reeds–Shepp bilinear form `g_p(v, w)` is symmetric in `v` and `w`. -/
theorem reedsSheppBilin_symm (ε ξ θ : ℝ) (v w : EuclideanSpace ℝ (Fin 3)) :
    reedsSheppBilin ε ξ θ v w = reedsSheppBilin ε ξ θ w v := by
  simp only [reedsSheppBilin_def, reedsSheppMatrix_def, Fin.sum_univ_three, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one]
  ring

/-- The relaxed Reeds–Shepp quadratic form is everywhere nonnegative. -/
theorem reedsSheppQuad_nonneg (ε ξ θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ reedsSheppQuad ε ξ θ v := by
  rw [reedsSheppQuad_eq_reedsSheppFormula, reedsSheppFormula_def]
  positivity

/-- The lower equivalence constant `min(1, min(ε⁻², ξ²))` is strictly positive for `ε, ξ > 0`. -/
theorem reedsSheppQuad_lower_const_pos {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) :
    0 < min 1 (min (ε⁻¹ ^ 2) (ξ ^ 2)) :=
  lt_min zero_lt_one (lt_min (by positivity) (by positivity))

/-- Uniform equivalence between the relaxed Reeds–Shepp quadratic form and the Euclidean squared
norm on `ℝ³`, independent of the angle `θ`. -/
theorem reedsSheppQuad_bounds (ε ξ θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    min 1 (min (ε⁻¹ ^ 2) (ξ ^ 2)) * ‖v‖ ^ 2 ≤ reedsSheppQuad ε ξ θ v ∧
      reedsSheppQuad ε ξ θ v ≤ max 1 (max (ε⁻¹ ^ 2) (ξ ^ 2)) * ‖v‖ ^ 2 := by
  rw [reedsSheppQuad_eq_reedsSheppFormula, reedsSheppFormula_def]
  set a := (v 0 * Real.cos θ + v 1 * Real.sin θ) ^ 2
  set b := (v 0 * Real.sin θ - v 1 * Real.cos θ) ^ 2; set c := v 2 ^ 2
  have ha : 0 ≤ a := sq_nonneg _; have hb : 0 ≤ b := sq_nonneg _; have hc : 0 ≤ c := sq_nonneg _
  have hnorm : ‖v‖ ^ 2 = a + b + c := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, a, b, c]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  rw [hnorm]
  set m := min 1 (min (ε⁻¹ ^ 2) (ξ ^ 2)); set M := max 1 (max (ε⁻¹ ^ 2) (ξ ^ 2))
  exact ⟨by nlinarith [min_le_left 1 (min (ε⁻¹ ^ 2) (ξ ^ 2)),
      le_trans (min_le_right 1 (min (ε⁻¹ ^ 2) (ξ ^ 2))) (min_le_left (ε⁻¹ ^ 2) (ξ ^ 2)),
      le_trans (min_le_right 1 (min (ε⁻¹ ^ 2) (ξ ^ 2))) (min_le_right (ε⁻¹ ^ 2) (ξ ^ 2))],
    by nlinarith [le_max_left 1 (max (ε⁻¹ ^ 2) (ξ ^ 2)),
      le_trans (le_max_left (ε⁻¹ ^ 2) (ξ ^ 2)) (le_max_right 1 (max (ε⁻¹ ^ 2) (ξ ^ 2))),
      le_trans (le_max_right (ε⁻¹ ^ 2) (ξ ^ 2)) (le_max_right 1 (max (ε⁻¹ ^ 2) (ξ ^ 2)))]⟩

/-- For `ε, ξ > 0`, the relaxed Reeds–Shepp quadratic form is strictly positive on nonzero tangent
vectors. -/
theorem reedsSheppQuad_pos {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) (θ : ℝ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    0 < reedsSheppQuad ε ξ θ v := by
  have hlow := (reedsSheppQuad_bounds ε ξ θ v).1
  have hm : 0 < min 1 (min (ε⁻¹ ^ 2) (ξ ^ 2)) := reedsSheppQuad_lower_const_pos hε hξ
  have hvn : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  exact lt_of_lt_of_le (mul_pos hm hvn) hlow

/-- `reedsSheppInvMatrix ε ξ θ` is a right inverse of `reedsSheppMatrix ε ξ θ`. -/
theorem reedsSheppMatrix_mul_inv {ε ξ : ℝ} (hε : ε ≠ 0) (hξ : ξ ≠ 0) (θ : ℝ) :
    reedsSheppMatrix ε ξ θ * reedsSheppInvMatrix ε ξ θ = 1 := by
  ext i j
  have hsq : (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 = 1 := by
    rw [Real.cos_sq_add_sin_sq]; ring
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, reedsSheppMatrix_def, reedsSheppInvMatrix_def]
  · field_simp; linear_combination ε ^ 2 * hsq
  · field_simp; ring
  · field_simp; ring
  · field_simp; linear_combination ε ^ 2 * hsq
  · field_simp

/-- `reedsSheppInvMatrix ε ξ θ` is a left inverse of `reedsSheppMatrix ε ξ θ`. -/
theorem reedsSheppInvMatrix_mul {ε ξ : ℝ} (hε : ε ≠ 0) (hξ : ξ ≠ 0) (θ : ℝ) :
    reedsSheppInvMatrix ε ξ θ * reedsSheppMatrix ε ξ θ = 1 := by
  have h := congrArg Matrix.transpose (reedsSheppMatrix_mul_inv hε hξ θ)
  rw [Matrix.transpose_mul, Matrix.transpose_one, (reedsSheppMatrix_isSymm ε ξ θ).eq] at h
  have hinvSymm : (reedsSheppInvMatrix ε ξ θ).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [reedsSheppInvMatrix_def, Matrix.transpose_apply]
  rwa [hinvSymm.eq] at h

/-- The relaxed Reeds–Shepp metric tensor is `2π`-periodic in `θ`, hence descends to `ℝ² × S¹`. -/
theorem reedsSheppMatrix_periodic (ε ξ θ : ℝ) :
    reedsSheppMatrix ε ξ (θ + 2 * Real.pi) = reedsSheppMatrix ε ξ θ := by
  simp only [reedsSheppMatrix_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-! ### Formalization Note 1: rotation-matrix sign in the diagonalized Reeds–Shepp formula -/

/-- The `3 × 3` block-diagonal rotation matrix `diag(R_θ, 1)` acting by rotation by `θ` in the
`(x, y)` plane and fixing `θ`. -/
def rotMatrix3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

theorem rotMatrix3_def (θ : ℝ) :
    rotMatrix3 θ = !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] := by
  unfold rotMatrix3; rfl

/-- The diagonal metric tensor `diag(1, ε⁻², ξ²)` in the moving frame `(e_θ, e_θ^⊥, ∂_θ)`. -/
def reedsSheppDiag (ε ξ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, ε⁻¹ ^ 2, ξ ^ 2]

theorem reedsSheppDiag_def (ε ξ : ℝ) :
    reedsSheppDiag ε ξ = Matrix.diagonal ![1, ε⁻¹ ^ 2, ξ ^ 2] := by unfold reedsSheppDiag; rfl

/-- Repaired matrix conjugation identity: `g(θ) = R_θ diag(1, ε⁻², ξ²) R_θᵀ`, corresponding to
evaluating the diagonal quadratic form on `R_θᵀ v` rather than `R_θ v`. -/
theorem reedsSheppMatrix_eq_rotMatrix_mul_diag_mul_transpose (ε ξ θ : ℝ) :
    reedsSheppMatrix ε ξ θ = rotMatrix3 θ * reedsSheppDiag ε ξ * (rotMatrix3 θ)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      reedsSheppMatrix_def, rotMatrix3_def, reedsSheppDiag_def] <;> ring

/-- Repaired quadratic-form identity using the transposed rotation `R_θᵀ`:
`g_p(v, v) = ⟨R_θᵀ v, diag(1, ε⁻², ξ²) R_θᵀ v⟩`. -/
theorem reedsSheppQuad_eq_rotMatrix_transpose (ε ξ θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    reedsSheppQuad ε ξ θ v =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (rotMatrix3 θ * reedsSheppDiag ε ξ * (rotMatrix3 θ)ᵀ) i j * v i * v j := by
  rw [reedsSheppQuad_def, reedsSheppBilin_def,
    reedsSheppMatrix_eq_rotMatrix_mul_diag_mul_transpose]

/-- Rotation-sign counterexample: at `ε = 1 / 2`, `ξ = 1`, `θ = π / 4`, and `v = (1, 1, 0)`,
the un-transposed expression `⟨R_θ v, diag(1, ε⁻², ξ²) R_θ v⟩` evaluates to `8`, whereas the
defining relaxed Reeds–Shepp formula evaluates to `2`, so the two disagree. -/
theorem erratum_reedsShepp_rotation_sign :
    let v : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 1, 0]
    let R := rotMatrix3 (Real.pi / 4)
    let D := reedsSheppDiag (1 / 2) 1
    (∑ i : Fin 3, (R.mulVec v) i * (D.mulVec (R.mulVec v)) i) = 8 ∧
      reedsSheppFormula (1 / 2) 1 (Real.pi / 4) v = 2 ∧
      (∑ i : Fin 3, (R.mulVec v) i * (D.mulVec (R.mulVec v)) i) ≠
        reedsSheppFormula (1 / 2) 1 (Real.pi / 4) v := by
  intro v R D
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv0 : v 0 = 1 := rfl; have hv1 : v 1 = 1 := rfl; have hv2 : v 2 = 0 := rfl
  have h1 : (∑ i : Fin 3, (R.mulVec v) i * (D.mulVec (R.mulVec v)) i) = 8 := by
    simp only [R, D, rotMatrix3_def, reedsSheppDiag_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.isValue, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, ↓reduceIte,
      Fin.reduceEq, hv0, hv1, hv2, Real.cos_pi_div_four, Real.sin_pi_div_four]
    nlinarith [hsq]
  have h2 : reedsSheppFormula (1 / 2) 1 (Real.pi / 4) v = 2 := by
    simp only [reedsSheppFormula_def, hv0, hv1, hv2, Real.cos_pi_div_four, Real.sin_pi_div_four]
    nlinarith [hsq]
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-! ### Analytic `ContMDiffRiemannianMetric` on `EuclideanSpace ℝ (Fin 3)` -/

/-- The constant coordinate bilinear form `(v, w) ↦ v i * w j` on `ℝ³`. -/
private def bilCoord (i j : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) j)

/-- The relaxed Reeds–Shepp bilinear form as a continuous bilinear map on `ℝ³`. -/
private def reedsSheppForm (ε ξ θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (Real.cos θ ^ 2 + ε⁻¹ ^ 2 * Real.sin θ ^ 2) • bilCoord 0 0 +
    ((1 - ε⁻¹ ^ 2) * Real.cos θ * Real.sin θ) • (bilCoord 0 1 + bilCoord 1 0) +
    (Real.sin θ ^ 2 + ε⁻¹ ^ 2 * Real.cos θ ^ 2) • bilCoord 1 1 +
    (ξ ^ 2) • bilCoord 2 2

private theorem reedsSheppForm_apply (ε ξ θ : ℝ) (v w : EuclideanSpace ℝ (Fin 3)) :
    reedsSheppForm ε ξ θ v w = reedsSheppBilin ε ξ θ v w := by
  simp [reedsSheppForm, bilCoord, reedsSheppBilin_def, reedsSheppMatrix_def, Fin.sum_univ_three]
  ring

private theorem contDiff_reedsSheppForm (ε ξ : ℝ) :
    ContDiff ℝ ω fun p : EuclideanSpace ℝ (Fin 3) ↦ reedsSheppForm ε ξ (p 2) := by
  have hcos : ContDiff ℝ ω Real.cos := Real.contDiff_cos
  have hsin : ContDiff ℝ ω Real.sin := Real.contDiff_sin
  have h00 : ContDiff ℝ ω fun θ : ℝ ↦ Real.cos θ ^ 2 + ε⁻¹ ^ 2 * Real.sin θ ^ 2 :=
    (hcos.pow 2).add (contDiff_const.mul (hsin.pow 2))
  have h01 : ContDiff ℝ ω fun θ : ℝ ↦ (1 - ε⁻¹ ^ 2) * Real.cos θ * Real.sin θ :=
    (contDiff_const.mul hcos).mul hsin
  have h11 : ContDiff ℝ ω fun θ : ℝ ↦ Real.sin θ ^ 2 + ε⁻¹ ^ 2 * Real.cos θ ^ 2 :=
    (hsin.pow 2).add (contDiff_const.mul (hcos.pow 2))
  exact ((((h00.smul contDiff_const).add (h01.smul contDiff_const)).add
    (h11.smul contDiff_const)).add contDiff_const).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

private theorem isCoercive_reedsSheppForm {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) (θ : ℝ) :
    IsCoercive (reedsSheppForm ε ξ θ) := by
  refine ⟨min 1 (min (ε⁻¹ ^ 2) (ξ ^ 2)), reedsSheppQuad_lower_const_pos hε hξ, fun v ↦ ?_⟩
  rw [reedsSheppForm_apply, ← reedsSheppQuad_def, mul_assoc, ← sq]
  exact (reedsSheppQuad_bounds ε ξ θ v).1

/-- The relaxed Reeds–Shepp metric packaged as a genuine real-analytic
`Bundle.ContMDiffRiemannianMetric` on `EuclideanSpace ℝ (Fin 3)`. -/
def reedsSheppRiemannianMetric {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ω
      (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
  TauCeti.coerciveRiemannianMetric
    (fun p : EuclideanSpace ℝ (Fin 3) ↦ reedsSheppForm ε ξ (p 2))
    (contDiff_reedsSheppForm ε ξ)
    (fun p v w ↦ by rw [reedsSheppForm_apply, reedsSheppForm_apply, reedsSheppBilin_symm])
    (fun p ↦ isCoercive_reedsSheppForm hε hξ (p 2))

/-- The inner product of `reedsSheppRiemannianMetric` at `p = (x, y, θ)` coincides with
`reedsSheppBilin ε ξ (p 2)`. -/
@[simp]
theorem reedsSheppRiemannianMetric_inner {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (p : EuclideanSpace ℝ (Fin 3))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    (reedsSheppRiemannianMetric hε hξ).inner p v w = reedsSheppBilin ε ξ (p 2) v w := by
  rw [reedsSheppRiemannianMetric, TauCeti.coerciveRiemannianMetric_inner, reedsSheppForm_apply]
  rfl

/-! ### Analytic `ContMDiffRiemannianMetric` on `RotoTrans 2 = ℝ² × S¹` and covering map -/

section RotoTransMetric

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Counterclockwise/orthogonal `90°` map `(u₀, u₁) ↦ (u₁, -u₀)` on `ℝ²`, so that
`⟨e_θ, v⟩ = v₀ cos θ + v₁ sin θ` and `⟨rot90E2 e_θ, v⟩ = v₀ sin θ - v₁ cos θ`. -/
def rot90E2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![v 1, -(v 0)]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [PiLp.add_apply]; ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [PiLp.smul_apply] }

@[simp]
theorem rot90E2_apply (v : EuclideanSpace ℝ (Fin 2)) :
    rot90E2 v = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![v 1, -(v 0)] := by
  unfold rot90E2; rfl

private lemma inner_sq_add_inner_rot90E2_sq {e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (e : EuclideanSpace ℝ (Fin 2)) u ^ 2 +
        inner ℝ (rot90E2 (e : EuclideanSpace ℝ (Fin 2))) u ^ 2 = ‖u‖ ^ 2 := by
  have he1 : ‖(e : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp e.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at he1
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.norm_sq_eq]
  have heq : ∀ (w : Fin 2 → ℝ) (i : Fin 2), ((EuclideanSpace.equiv (Fin 2) ℝ).symm w) i = w i :=
    fun _ _ ↦ rfl
  simp only [dotProduct, star_trivial, Fin.sum_univ_two, Fin.isValue, rot90E2_apply, heq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs] at he1 ⊢
  nlinarith [he1]

private noncomputable def reedsSheppRotoTransBilin (ε ξ : ℝ) (p : RotoTrans 2) :
    TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)) p →L[ℝ]
      TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)) p →L[ℝ] ℝ :=
  let I_RT := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)
  let I2 := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
  let L₁ : TangentSpace I_RT p →L[ℝ] ℝ :=
    (innerSL ℝ (p.2 : EuclideanSpace ℝ (Fin 2))).comp (mfderiv I_RT I2 Prod.fst p)
  let L₂ : TangentSpace I_RT p →L[ℝ] ℝ :=
    (innerSL ℝ (rot90E2 (p.2 : EuclideanSpace ℝ (Fin 2)))).comp (mfderiv I_RT I2 Prod.fst p)
  let L₃ : TangentSpace I_RT p →L[ℝ] TangentSpace (𝓡 1) p.2 := mfderiv I_RT (𝓡 1) Prod.snd p
  let B0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let gS := (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 2)) (n := 1)).inner p.2
  (ContinuousLinearMap.precomp ℝ L₁).comp (B0.comp L₁) +
    (ContinuousLinearMap.precomp ℝ L₂).comp (((ε⁻¹ ^ 2) • B0).comp L₂) +
    (ξ ^ 2) • ((ContinuousLinearMap.precomp ℝ L₃).comp (gS.comp L₃))

private theorem reedsSheppRotoTransBilin_apply (ε ξ : ℝ) (p : RotoTrans 2)
    (v w : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)) p) :
    reedsSheppRotoTransBilin ε ξ p v w =
      inner ℝ (p.2 : EuclideanSpace ℝ (Fin 2))
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1
            (TauCeti.Manifold.tangentSpaceProdEquiv p v).1) *
        inner ℝ (p.2 : EuclideanSpace ℝ (Fin 2))
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1
            (TauCeti.Manifold.tangentSpaceProdEquiv p w).1) +
      ε⁻¹ ^ 2 *
        (inner ℝ (rot90E2 (p.2 : EuclideanSpace ℝ (Fin 2)))
            (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1
              (TauCeti.Manifold.tangentSpaceProdEquiv p v).1) *
          inner ℝ (rot90E2 (p.2 : EuclideanSpace ℝ (Fin 2)))
            (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1
              (TauCeti.Manifold.tangentSpaceProdEquiv p w).1)) +
      ξ ^ 2 * (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 2)) (n := 1)).inner p.2
        (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
        (TauCeti.Manifold.tangentSpaceProdEquiv p w).2 := by
  simp only [reedsSheppRotoTransBilin, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.mul_apply']
  have hL : ∀ (a : EuclideanSpace ℝ (Fin 2))
      (u : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)) p),
      ((innerSL ℝ a).comp (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Prod.fst p)) u =
        inner ℝ a (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1
          (TauCeti.Manifold.tangentSpaceProdEquiv p u).1) := fun a u ↦ by
    change (innerSL ℝ a) ((mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Prod.fst p) u) = _
    rw [mfderiv_fst]
    change inner ℝ a (ContinuousLinearMap.fst ℝ _ _ u) = _
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]; rfl
  have hS : ∀ u : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)) p,
      mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)) (𝓡 1) Prod.snd p u =
        (TauCeti.Manifold.tangentSpaceProdEquiv p u).2 := fun u ↦ by
    rw [mfderiv_snd]
    change ContinuousLinearMap.snd ℝ _ _ u = _
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]; rfl
  rw [hL, hL, hL, hL, hS, hS]

private theorem contMDiffAt_reedsSheppRotoTransBilin (ε ξ : ℝ) (p₀ : RotoTrans 2) :
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1))
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)).prod
        𝓘(ℝ, (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ)) ω
      (fun p : RotoTrans 2 ↦ TotalSpace.mk'
        ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ)
        (E := fun q : RotoTrans 2 ↦
          TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)) q →L[ℝ]
            TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)) q →L[ℝ] ℝ)
        p (reedsSheppRotoTransBilin ε ξ p)) p₀ := by
  let I_RT := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)
  let I2 := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
  let B0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let f₁ : RotoTrans 2 → RotoTrans 2 → ℝ :=
    fun p q ↦ inner ℝ (p.2 : EuclideanSpace ℝ (Fin 2)) (q.1 - p.1)
  let f₂ : RotoTrans 2 → RotoTrans 2 → ℝ :=
    fun p q ↦ inner ℝ (rot90E2 (p.2 : EuclideanSpace ℝ (Fin 2))) (q.1 - p.1)
  have hcoe : ContMDiff (I_RT.prod I_RT) I2 ω
      (fun pq : RotoTrans 2 × RotoTrans 2 ↦ (pq.1.2 : EuclideanSpace ℝ (Fin 2))) :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 2)) (n := 1) (m := ω)).comp
      (contMDiff_snd.comp contMDiff_fst)
  have hdiff : ContMDiff (I_RT.prod I_RT) I2 ω
      (fun pq : RotoTrans 2 × RotoTrans 2 ↦ pq.2.1 - pq.1.1) :=
    (contMDiff_fst.comp contMDiff_snd).sub (contMDiff_fst.comp contMDiff_fst)
  have hf_sum : ∀ {g : RotoTrans 2 × RotoTrans 2 → EuclideanSpace ℝ (Fin 2)},
      ContMDiff (I_RT.prod I_RT) I2 ω g →
      ContMDiff (I_RT.prod I_RT) 𝓘(ℝ) ω (fun pq ↦ inner ℝ (g pq) (pq.2.1 - pq.1.1)) := by
    intro g hg
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    exact ContMDiff.sum fun i _ ↦ by
      convert (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp hdiff).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp hg)) using 1
      ext pq; simp [Pi.mul_apply]
  have hf₁_cd : ContMDiff (I_RT.prod I_RT) 𝓘(ℝ) ω (Function.uncurry f₁) := hf_sum hcoe
  have hf₂_cd : ContMDiff (I_RT.prod I_RT) 𝓘(ℝ) ω (Function.uncurry f₂) :=
    hf_sum (rot90E2.contDiff.contMDiff.comp hcoe)
  have hmf : ∀ (a : EuclideanSpace ℝ (Fin 2)) (p : RotoTrans 2),
      mfderiv I_RT 𝓘(ℝ) (fun q : RotoTrans 2 ↦ inner ℝ a (q.1 - p.1)) p =
        (innerSL ℝ a).comp (mfderiv I_RT I2 Prod.fst p) := fun a p ↦ by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ a (x - p.1)) =
        fun x ↦ (innerSL ℝ a) x - inner ℝ a p.1 := by ext x; simp [inner_sub_right]
    have hlin : HasMFDerivAt I2 𝓘(ℝ) (fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ a (x - p.1))
        p.1 (innerSL ℝ a) := by
      rw [heq]; exact ((innerSL ℝ a).hasFDerivAt.sub_const (inner ℝ a p.1)).hasMFDerivAt
    exact (hlin.comp p mdifferentiableAt_fst.hasMFDerivAt).mfderiv
  have hcong : ∀ (g₁ g₂ : RotoTrans 2 → ℝ) (_ : g₁ = g₂)
      (φ₁ : ∀ x, TangentSpace I_RT x →L[ℝ] TangentSpace 𝓘(ℝ) (g₁ x))
      (φ₂ : ∀ x, TangentSpace I_RT x →L[ℝ] TangentSpace 𝓘(ℝ) (g₂ x)),
      (∀ x, HEq (φ₁ x) (φ₂ x)) →
      inTangentCoordinates I_RT 𝓘(ℝ) id g₁ φ₁ p₀ =
        inTangentCoordinates I_RT 𝓘(ℝ) id g₂ φ₂ p₀ := by
    rintro g _ rfl φ₁ φ₂ hφ; congr 1; funext x; exact eq_of_heq (hφ x)
  have hdiag₁ : (fun x : RotoTrans 2 ↦ f₁ x (id x)) = fun _ ↦ (0 : ℝ) := by ext p; simp [f₁]
  have hdiag₂ : (fun x : RotoTrans 2 ↦ f₂ x (id x)) = fun _ ↦ (0 : ℝ) := by ext p; simp [f₂]
  have hL₁ : ContMDiffAt I_RT 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ) ω
      (inTangentCoordinates I_RT 𝓘(ℝ) id (fun _ ↦ (0 : ℝ))
        (fun p ↦ (innerSL ℝ (p.2 : EuclideanSpace ℝ (Fin 2))).comp (mfderiv I_RT I2 Prod.fst p))
        p₀) p₀ := by
    have hraw := (hf₁_cd (p₀, p₀)).mfderiv f₁ id (contMDiffAt_id (n := ω)) (by simp)
    have hfg : inTangentCoordinates I_RT 𝓘(ℝ) id (fun x ↦ f₁ x (id x))
          (fun x ↦ mfderiv I_RT 𝓘(ℝ) (f₁ x) (id x)) p₀ =
        inTangentCoordinates I_RT 𝓘(ℝ) id (fun _ ↦ (0 : ℝ))
          (fun p ↦ (innerSL ℝ (p.2 : EuclideanSpace ℝ (Fin 2))).comp (mfderiv I_RT I2 Prod.fst p))
          p₀ :=
      hcong _ _ hdiag₁ _ _ fun x ↦ heq_of_eq (hmf (x.2 : EuclideanSpace ℝ (Fin 2)) x)
    exact hfg ▸ hraw
  have hL₂ : ContMDiffAt I_RT 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ) ω
      (inTangentCoordinates I_RT 𝓘(ℝ) id (fun _ ↦ (0 : ℝ))
        (fun p ↦ (innerSL ℝ (rot90E2 (p.2 : EuclideanSpace ℝ (Fin 2)))).comp
          (mfderiv I_RT I2 Prod.fst p)) p₀) p₀ := by
    have hraw := (hf₂_cd (p₀, p₀)).mfderiv f₂ id (contMDiffAt_id (n := ω)) (by simp)
    have hfg : inTangentCoordinates I_RT 𝓘(ℝ) id (fun x ↦ f₂ x (id x))
          (fun x ↦ mfderiv I_RT 𝓘(ℝ) (f₂ x) (id x)) p₀ =
        inTangentCoordinates I_RT 𝓘(ℝ) id (fun _ ↦ (0 : ℝ))
          (fun p ↦ (innerSL ℝ (rot90E2 (p.2 : EuclideanSpace ℝ (Fin 2)))).comp
            (mfderiv I_RT I2 Prod.fst p)) p₀ :=
      hcong _ _ hdiag₂ _ _ fun x ↦ heq_of_eq (hmf (rot90E2 (x.2 : EuclideanSpace ℝ (Fin 2))) x)
    exact hfg ▸ hraw
  have hsec₁ := Bundle.contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates
    (f := fun _ : RotoTrans 2 ↦ (0 : ℝ))
    (b := fun _ ↦ (B0 : TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] ℝ))
    contMDiffAt_const hL₁
  have hsec₂ := Bundle.contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates
    (f := fun _ : RotoTrans 2 ↦ (0 : ℝ))
    (b := fun _ ↦ ((ε⁻¹ ^ 2) • B0 :
      TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] ℝ))
    contMDiffAt_const hL₂
  have hsec₃_base := Bundle.contMDiffAt_bilinearForm_pullback
    ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 2)) (n := 1)).contMDiff p₀.2)
    (contMDiff_snd (I := I2) (J := 𝓡 1) p₀)
  have hsec₃ := (contMDiffAt_const (c := ξ ^ 2)).smul_totalSpace hsec₃_base
  convert (hsec₁.add_section hsec₂).add_section hsec₃
  simp only [reedsSheppRotoTransBilin, Pi.add_apply]; ext v w; rfl

/-- The relaxed Reeds–Shepp metric constructed directly as an analytic
`Bundle.ContMDiffRiemannianMetric` on the quotient manifold `RotoTrans 2 = ℝ² × S¹`. -/
def reedsSheppRotoTransMetric {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) :
    Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)) ω
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      (fun p : RotoTrans 2 ↦
        TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)) p) where
  inner := reedsSheppRotoTransBilin ε ξ
  symm p v w := by
    rw [reedsSheppRotoTransBilin_apply, reedsSheppRotoTransBilin_apply,
      TauCeti.sphereRoundMetric.symm]
    ring
  pos p v hv := by
    set e := TauCeti.Manifold.tangentSpaceProdEquiv p v
    let u₁ : EuclideanSpace ℝ (Fin 2) :=
      tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1 e.1
    have hev : e ≠ 0 :=
      (TauCeti.Manifold.tangentSpaceProdEquiv p).toLinearEquiv.map_ne_zero_iff.mpr hv
    rw [reedsSheppRotoTransBilin_apply]
    have h1 : 0 ≤ inner ℝ (p.2 : EuclideanSpace ℝ (Fin 2)) u₁ *
        inner ℝ (p.2 : EuclideanSpace ℝ (Fin 2)) u₁ := mul_self_nonneg _
    have h2 : 0 ≤ ε⁻¹ ^ 2 * (inner ℝ (rot90E2 (p.2 : EuclideanSpace ℝ (Fin 2))) u₁ *
        inner ℝ (rot90E2 (p.2 : EuclideanSpace ℝ (Fin 2))) u₁) :=
      mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
    have h3nn : 0 ≤ (TauCeti.sphereRoundMetric
        (E := EuclideanSpace ℝ (Fin 2)) (n := 1)).inner p.2 e.2 e.2 := by
      by_cases he2 : e.2 = 0
      · simp [he2]
      · exact (TauCeti.sphereRoundMetric.pos p.2 e.2 he2).le
    have h3 : 0 ≤ ξ ^ 2 * (TauCeti.sphereRoundMetric
        (E := EuclideanSpace ℝ (Fin 2)) (n := 1)).inner p.2 e.2 e.2 :=
      mul_nonneg (sq_nonneg _) h3nn
    rcases eq_or_ne u₁ 0 with hu1 | hu1
    · have he1 : e.1 = 0 := (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1).injective
        (by simpa [u₁] using hu1)
      have he2 : e.2 ≠ 0 := fun h ↦ hev (Prod.ext he1 h)
      have hpos3 := mul_pos (pow_pos hξ 2) (TauCeti.sphereRoundMetric.pos p.2 e.2 he2)
      linarith
    · have hm : 0 < min 1 (ε⁻¹ ^ 2) := lt_min zero_lt_one (by positivity)
      have hsq : min 1 (ε⁻¹ ^ 2) * ‖u₁‖ ^ 2 ≤
          inner ℝ (p.2 : EuclideanSpace ℝ (Fin 2)) u₁ *
            inner ℝ (p.2 : EuclideanSpace ℝ (Fin 2)) u₁ +
          ε⁻¹ ^ 2 * (inner ℝ (rot90E2 (p.2 : EuclideanSpace ℝ (Fin 2))) u₁ *
            inner ℝ (rot90E2 (p.2 : EuclideanSpace ℝ (Fin 2))) u₁) := by
        rw [← inner_sq_add_inner_rot90E2_sq (e := p.2) u₁, ← sq, ← sq]
        nlinarith [min_le_left 1 (ε⁻¹ ^ 2), min_le_right 1 (ε⁻¹ ^ 2),
          sq_nonneg (inner ℝ (p.2 : EuclideanSpace ℝ (Fin 2)) u₁),
          sq_nonneg (inner ℝ (rot90E2 (p.2 : EuclideanSpace ℝ (Fin 2))) u₁)]
      have hpos12 : 0 < min 1 (ε⁻¹ ^ 2) * ‖u₁‖ ^ 2 :=
        mul_pos hm (pow_pos (norm_pos_iff.mpr hu1) 2)
      linarith
  isVonNBounded p := by
    let E2 := EuclideanSpace ℝ (Fin 2)
    let cast₁ := tangentSpaceCastModel 𝓘(ℝ, E2) p.1
    let cast₂ := tangentSpaceCastModel (𝓡 1) p.2
    let e := TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, E2)) (J := 𝓡 1) p
    let c₁ : ℝ := min 1 (ε⁻¹ ^ 2)
    have hc₁ : 0 < c₁ := lt_min zero_lt_one (by positivity)
    have hB1 : Bornology.IsBounded {u : E2 |
        inner ℝ (p.2 : E2) u ^ 2 + ε⁻¹ ^ 2 * inner ℝ (rot90E2 (p.2 : E2)) u ^ 2 < 1} := by
      refine (Metric.isBounded_ball (x := (0 : E2)) (r := √(1 / c₁))).subset fun u hu ↦ ?_
      rw [Set.mem_ofPred_eq] at hu
      have hle : c₁ * ‖u‖ ^ 2 ≤
          inner ℝ (p.2 : E2) u ^ 2 + ε⁻¹ ^ 2 * inner ℝ (rot90E2 (p.2 : E2)) u ^ 2 := by
        rw [← inner_sq_add_inner_rot90E2_sq (e := p.2) u]
        nlinarith [min_le_left 1 (ε⁻¹ ^ 2), min_le_right 1 (ε⁻¹ ^ 2),
          sq_nonneg (inner ℝ (p.2 : E2) u), sq_nonneg (inner ℝ (rot90E2 (p.2 : E2)) u)]
      rw [Metric.mem_ball, dist_zero_right]
      exact (Real.lt_sqrt (norm_nonneg u)).mpr ((lt_div_iff₀' hc₁).mpr (hle.trans_lt hu))
    have hB2_base : Bornology.IsBounded
        {w : TangentSpace (𝓡 1) p.2 |
          (TauCeti.sphereRoundMetric (E := E2) (n := 1)).inner p.2 w w < 1} :=
      (NormedSpace.isVonNBounded_iff ℝ).mp
        ((TauCeti.sphereRoundMetric (E := E2) (n := 1)).isVonNBounded p.2)
    let f₂ : TangentSpace (𝓡 1) p.2 →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      |ξ|⁻¹ • cast₂.toContinuousLinearMap
    have hB2 : Bornology.IsBounded {w : EuclideanSpace ℝ (Fin 1) |
        ξ ^ 2 * (TauCeti.sphereRoundMetric (E := E2) (n := 1)).inner p.2
          (cast₂.symm w) (cast₂.symm w) < 1} := by
      refine (f₂.lipschitzWith.isBounded_image hB2_base).subset fun w hw ↦ ?_
      rw [Set.mem_ofPred_eq] at hw
      refine ⟨|ξ| • cast₂.symm w, ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
        simpa only [← mul_assoc, ← sq, sq_abs] using hw
      · simp [f₂, smul_smul, mul_inv_cancel₀ (abs_ne_zero.mpr hξ.ne')]
    let castRT : TangentSpace (𝓘(ℝ, E2).prod (𝓡 1)) p ≃L[ℝ] E2 × EuclideanSpace ℝ (Fin 1) :=
      e.trans (cast₁.prodCongr cast₂)
    have hvn_e : Bornology.IsVonNBounded ℝ
        {q : E2 × EuclideanSpace ℝ (Fin 1) |
          (inner ℝ (p.2 : E2) q.1 ^ 2 + ε⁻¹ ^ 2 * inner ℝ (rot90E2 (p.2 : E2)) q.1 ^ 2 < 1) ∧
          (ξ ^ 2 * (TauCeti.sphereRoundMetric (E := E2) (n := 1)).inner p.2
            (cast₂.symm q.2) (cast₂.symm q.2) < 1)} :=
      (NormedSpace.isVonNBounded_iff ℝ).mpr (hB1.prod hB2)
    refine (hvn_e.image castRT.symm.toContinuousLinearMap).subset fun v hv ↦ ?_
    rw [Set.mem_ofPred_eq, reedsSheppRotoTransBilin_apply] at hv
    have h1_nn : 0 ≤ inner ℝ (p.2 : E2) (cast₁ (e v).1) ^ 2 := sq_nonneg _
    have h2_nn : 0 ≤ ε⁻¹ ^ 2 * inner ℝ (rot90E2 (p.2 : E2)) (cast₁ (e v).1) ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h3_nn : 0 ≤ ξ ^ 2 *
        (TauCeti.sphereRoundMetric (E := E2) (n := 1)).inner p.2 (e v).2 (e v).2 := by
      by_cases he2 : (e v).2 = 0
      · simp [he2]
      · exact mul_nonneg (sq_nonneg _) (TauCeti.sphereRoundMetric.pos p.2 (e v).2 he2).le
    refine ⟨castRT v, ⟨?_, ?_⟩, castRT.symm_apply_apply v⟩
    · have hcast1 : (castRT v).1 = cast₁ (e v).1 := rfl
      rw [hcast1, sq, sq]; linarith
    · change ξ ^ 2 * (TauCeti.sphereRoundMetric (E := E2) (n := 1)).inner p.2
        (cast₂.symm (cast₂ (e v).2)) (cast₂.symm (cast₂ (e v).2)) < 1
      rw [cast₂.symm_apply_apply]; linarith
  contMDiff p₀ := contMDiffAt_reedsSheppRotoTransBilin ε ξ p₀

/-- Inner product formula for `reedsSheppRotoTransMetric` on `RotoTrans 2 = ℝ² × S¹`. -/
@[simp]
theorem reedsSheppRotoTransMetric_inner {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) (p : RotoTrans 2)
    (v w : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)) p) :
    (reedsSheppRotoTransMetric hε hξ).inner p v w =
      inner ℝ (p.2 : EuclideanSpace ℝ (Fin 2))
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1
            (TauCeti.Manifold.tangentSpaceProdEquiv p v).1) *
        inner ℝ (p.2 : EuclideanSpace ℝ (Fin 2))
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1
            (TauCeti.Manifold.tangentSpaceProdEquiv p w).1) +
      ε⁻¹ ^ 2 *
        (inner ℝ (rot90E2 (p.2 : EuclideanSpace ℝ (Fin 2)))
            (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1
              (TauCeti.Manifold.tangentSpaceProdEquiv p v).1) *
          inner ℝ (rot90E2 (p.2 : EuclideanSpace ℝ (Fin 2)))
            (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1
              (TauCeti.Manifold.tangentSpaceProdEquiv p w).1)) +
      ξ ^ 2 * (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 2)) (n := 1)).inner p.2
        (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
        (TauCeti.Manifold.tangentSpaceProdEquiv p w).2 :=
  reedsSheppRotoTransBilin_apply ε ξ p v w

private noncomputable def unitVec0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0],
    mem_sphere_zero_iff_norm.mpr (by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp)⟩

private noncomputable def unitVec1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1],
    mem_sphere_zero_iff_norm.mpr (by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp)⟩

private lemma inner_unitVec0_unitVec1 :
    inner ℝ (unitVec0 : EuclideanSpace ℝ (Fin 2)) (unitVec1 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [unitVec0, unitVec1, dotProduct, Fin.sum_univ_two]

/-- The universal covering map `ℝ³ → RotoTrans 2` given by
`(x, y, θ) ↦ ((x, y), (cos θ, sin θ))`. -/
def rotoTransCover (p : EuclideanSpace ℝ (Fin 3)) : RotoTrans 2 :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0, p 1],
    TauCeti.sphereGreatCircle unitVec0 unitVec1 inner_unitVec0_unitVec1 (p 2))

theorem rotoTransCover_fst (p : EuclideanSpace ℝ (Fin 3)) :
    (rotoTransCover p).1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0, p 1] := by
  unfold rotoTransCover; rfl

@[simp] theorem coe_rotoTransCover_snd (p : EuclideanSpace ℝ (Fin 3)) :
    ((rotoTransCover p).2 : EuclideanSpace ℝ (Fin 2)) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (p 2), Real.sin (p 2)] := by
  ext i; fin_cases i <;> simp [rotoTransCover, TauCeti.coe_sphereGreatCircle,
    unitVec0, unitVec1, PiLp.add_apply, PiLp.smul_apply]

theorem rotoTransCover_periodic (p : EuclideanSpace ℝ (Fin 3)) :
    rotoTransCover (p + (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 2 * Real.pi]) =
      rotoTransCover p := by
  ext i <;> [fin_cases i <;> simp [rotoTransCover, PiLp.add_apply];
    simp [PiLp.add_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]]

private def proj01E3 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0, p 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [PiLp.add_apply]
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [PiLp.smul_apply] }

/-- The covering map `rotoTransCover : ℝ³ → RotoTrans 2` is a smooth local Riemannian isometry from
`(ℝ³, reedsSheppRiemannianMetric hε hξ)` to `(RotoTrans 2, reedsSheppRotoTransMetric hε hξ)`. -/
theorem isLocalRiemannianIsometry_rotoTransCover {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) :
    let _ : RiemannianBundle (fun x : EuclideanSpace ℝ (Fin 3) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
      ⟨(reedsSheppRiemannianMetric hε hξ).toRiemannianMetric⟩
    let _ : RiemannianBundle (fun p : RotoTrans 2 ↦
        TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)) p) :=
      ⟨(reedsSheppRotoTransMetric hε hξ).toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1))
      rotoTransCover := by
  let _ : RiemannianBundle (fun x : EuclideanSpace ℝ (Fin 3) ↦
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
    ⟨(reedsSheppRiemannianMetric hε hξ).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun p : RotoTrans 2 ↦
      TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)) p) :=
    ⟨(reedsSheppRotoTransMetric hε hξ).toRiemannianMetric⟩
  let I3 := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
  let I2 := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
  let I_RT := I2.prod (𝓡 1)
  have hcover_cd : ContMDiff I3 I_RT ω rotoTransCover :=
    proj01E3.contDiff.contMDiff.prodMk
      ((TauCeti.contMDiff_sphereGreatCircle unitVec0 unitVec1 inner_unitVec0_unitVec1).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff)
  have hfst : ∀ p (v : TangentSpace I3 p),
      tangentSpaceCastModel I2 (rotoTransCover p).1
        (TauCeti.Manifold.tangentSpaceProdEquiv (rotoTransCover p)
          (mfderiv I3 I_RT rotoTransCover p v)).1 =
        proj01E3 (tangentSpaceCastModel I3 p v) := by
    intro p v
    have hcomp := mfderiv_comp p mdifferentiableAt_fst (hcover_cd.mdifferentiableAt (by simp))
    have h1 := DFunLike.congr_fun hcomp v
    rw [mfderiv_fst] at h1
    change mfderiv I3 I2 proj01E3 p v = _ at h1
    rw [proj01E3.mfderiv_eq] at h1
    have hfst_eq : (TauCeti.Manifold.tangentSpaceProdEquiv (rotoTransCover p)
        (mfderiv I3 I_RT rotoTransCover p v)).1 =
        ContinuousLinearMap.fst ℝ (TangentSpace I2 (rotoTransCover p).1)
          (TangentSpace (𝓡 1) (rotoTransCover p).2) (mfderiv I3 I_RT rotoTransCover p v) :=
      (congrArg Prod.fst (TauCeti.Manifold.tangentSpaceProdEquiv_apply (rotoTransCover p)
        (mfderiv I3 I_RT rotoTransCover p v))).trans rfl
    have hcast2 : ∀ x, tangentSpaceCastModel I2 (rotoTransCover p).1 x = x := fun _ ↦ rfl
    have hcast3 : tangentSpaceCastModel I3 p v = v := rfl
    rw [hfst_eq, hcast2, hcast3]
    exact h1.symm
  have hsnd : ∀ p (v : TangentSpace I3 p),
      (TauCeti.Manifold.tangentSpaceProdEquiv (rotoTransCover p)
        (mfderiv I3 I_RT rotoTransCover p v)).2 =
        (tangentSpaceCastModel I3 p v) 2 • TauCeti.Manifold.curveVelocity (𝓡 1)
          (TauCeti.sphereGreatCircle unitVec0 unitVec1 inner_unitVec0_unitVec1) (p 2) := by
    intro p v
    let γ := TauCeti.sphereGreatCircle unitVec0 unitVec1 inner_unitVec0_unitVec1
    have hcomp := mfderiv_comp p mdifferentiableAt_snd (hcover_cd.mdifferentiableAt (by simp))
    have h1 := DFunLike.congr_fun hcomp v
    rw [ContinuousLinearMap.comp_apply, mfderiv_snd] at h1
    have hcomp2 := mfderiv_comp p
      ((TauCeti.contMDiff_sphereGreatCircle (n := 1) unitVec0 unitVec1
        inner_unitVec0_unitVec1).mdifferentiableAt (by simp))
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff (n := ∞)).mdifferentiableAt
        (by simp))
    have h2 := DFunLike.congr_fun hcomp2 v
    change mfderiv I3 (𝓡 1) (Prod.snd ∘ rotoTransCover) p v = _ at h2
    rw [ContinuousLinearMap.comp_apply,
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).mfderiv_eq] at h2
    have hsnd_eq : (TauCeti.Manifold.tangentSpaceProdEquiv (rotoTransCover p)
        (mfderiv I3 I_RT rotoTransCover p v)).2 =
        ContinuousLinearMap.snd ℝ (TangentSpace I2 (rotoTransCover p).1)
          (TangentSpace (𝓡 1) (rotoTransCover p).2) (mfderiv I3 I_RT rotoTransCover p v) :=
      (congrArg Prod.snd (TauCeti.Manifold.tangentSpaceProdEquiv_apply (rotoTransCover p)
        (mfderiv I3 I_RT rotoTransCover p v))).trans rfl
    rw [hsnd_eq]
    refine h1.symm.trans (h2.trans ?_)
    have h1x : ((tangentSpaceCastModel I3 p v) 2 : TangentSpace 𝓘(ℝ, ℝ) (p 2)) =
        ((tangentSpaceCastModel I3 p v) 2 : ℝ) • (1 : TangentSpace 𝓘(ℝ, ℝ) (p 2)) := by
      change (tangentSpaceCastModel I3 p v) 2 = (tangentSpaceCastModel I3 p v) 2 * 1; ring
    have hcongr : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ (p 2)
          ((tangentSpaceCastModel I3 p v) 2 : TangentSpace 𝓘(ℝ, ℝ) (p 2)) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ (p 2)
          (((tangentSpaceCastModel I3 p v) 2 : ℝ) • (1 : TangentSpace 𝓘(ℝ, ℝ) (p 2))) :=
      congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ (p 2)) h1x
    have hsm : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ (p 2)
          (((tangentSpaceCastModel I3 p v) 2 : ℝ) • (1 : TangentSpace 𝓘(ℝ, ℝ) (p 2))) =
        (tangentSpaceCastModel I3 p v) 2 • TauCeti.Manifold.curveVelocity (𝓡 1) γ (p 2) := by
      rw [map_smul, TauCeti.Manifold.curveVelocity_apply]; rfl
    exact Eq.trans (by rfl) (hcongr.trans hsm)
  have hinner : ∀ p (v w : TangentSpace I3 p),
      inner ℝ (mfderiv I3 I_RT rotoTransCover p v) (mfderiv I3 I_RT rotoTransCover p w) =
        inner ℝ v w := by
    intro p v w
    change (reedsSheppRotoTransMetric hε hξ).inner (rotoTransCover p)
        (mfderiv I3 I_RT rotoTransCover p v) (mfderiv I3 I_RT rotoTransCover p w) =
      (reedsSheppRiemannianMetric hε hξ).inner p v w
    let xS := TauCeti.sphereGreatCircle unitVec0 unitVec1 inner_unitVec0_unitVec1 (p 2)
    let u0 : TangentSpace (𝓡 1) xS := TauCeti.Manifold.curveVelocity (𝓡 1)
      (TauCeti.sphereGreatCircle unitVec0 unitVec1 inner_unitVec0_unitVec1) (p 2)
    have hround : (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 2)) (n := 1)).inner
        xS u0 u0 = 1 := by
      let _ : RiemannianBundle (TangentSpace (𝓡 1) :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Type _) :=
        ⟨(TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 2)) (n := 1)).toRiemannianMetric⟩
      change inner ℝ u0 u0 = 1
      rw [real_inner_self_eq_norm_sq, TauCeti.norm_curveVelocity_sphereGreatCircle, one_pow]
    have hs3 : (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 2)) (n := 1)).inner
        (rotoTransCover p).2
        (TauCeti.Manifold.tangentSpaceProdEquiv (rotoTransCover p)
          (mfderiv I3 I_RT rotoTransCover p v)).2
        (TauCeti.Manifold.tangentSpaceProdEquiv (rotoTransCover p)
          (mfderiv I3 I_RT rotoTransCover p w)).2 =
        (tangentSpaceCastModel I3 p v) 2 * (tangentSpaceCastModel I3 p w) 2 := by
      rw [hsnd, hsnd]
      change (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 2)) (n := 1)).inner xS
        ((tangentSpaceCastModel I3 p v) 2 • u0) ((tangentSpaceCastModel I3 p w) 2 • u0) = _
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hround, mul_one, mul_comm]
    rw [reedsSheppRotoTransMetric_inner, reedsSheppRiemannianMetric_inner, hfst, hfst, hs3,
      coe_rotoTransCover_snd]
    set v0 : EuclideanSpace ℝ (Fin 3) := tangentSpaceCastModel I3 p v
    set w0 : EuclideanSpace ℝ (Fin 3) := tangentSpaceCastModel I3 p w
    change _ = reedsSheppBilin ε ξ (p 2) v0 w0
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      reedsSheppBilin_def, reedsSheppMatrix_def]
    have heq2 : ∀ (q : Fin 2 → ℝ) (i : Fin 2), ((EuclideanSpace.equiv (Fin 2) ℝ).symm q) i = q i :=
      fun _ _ ↦ rfl
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue,
      proj01E3, rot90E2_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, heq2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    ring
  refine ⟨hcover_cd.of_le le_top, fun p ↦ ?_, hinner⟩
  have hinj : Function.Injective (mfderiv I3 I_RT rotoTransCover p) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have h0 : inner ℝ (mfderiv I3 I_RT rotoTransCover p v)
        (mfderiv I3 I_RT rotoTransCover p v) = 0 := by
      rw [hv, inner_zero_left]
    rw [hinner p v v] at h0
    change (reedsSheppRiemannianMetric hε hξ).inner p v v = 0 at h0
    rw [reedsSheppRiemannianMetric_inner] at h0
    change reedsSheppBilin ε ξ (p 2)
      (tangentSpaceCastModel I3 p v) (tangentSpaceCastModel I3 p v) = 0 at h0
    rw [← reedsSheppQuad_def] at h0
    have hne' : tangentSpaceCastModel I3 p v ≠ 0 := by
      intro hzero; apply hne
      exact (tangentSpaceCastModel I3 p).injective (by simpa using hzero)
    exact (reedsSheppQuad_pos hε hξ (p 2) hne').ne' h0
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  exact TauCeti.isInvertible_mfderiv_of_injective hfin hinj

end RotoTransMetric

/-! ### Levi-Civita Christoffel symbols (Appendix C) and geodesic equation -/

/-- Coordinate partial derivative `∂_{x^m} g_{ab}` of the relaxed Reeds–Shepp metric tensor
(which depends only on `x^2 = θ`). -/
def reedsSheppPartialG (ε ξ θ : ℝ) (m a b : Fin 3) : ℝ :=
  if m = 2 then deriv (fun s ↦ reedsSheppMatrix ε ξ s a b) θ else 0

theorem reedsSheppPartialG_def (ε ξ θ : ℝ) (m a b : Fin 3) :
    reedsSheppPartialG ε ξ θ m a b =
      if m = 2 then deriv (fun s ↦ reedsSheppMatrix ε ξ s a b) θ else 0 := by
  unfold reedsSheppPartialG; rfl

/-- The coordinate Levi-Civita Christoffel symbol
`Γ^k_{ij} = (1 / 2) ∑_l g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`
of the relaxed Reeds–Shepp metric tensor. -/
def reedsSheppChristoffel (ε ξ θ : ℝ) (k i j : Fin 3) : ℝ :=
  (1 / 2) * ∑ l : Fin 3, reedsSheppInvMatrix ε ξ θ k l *
    (reedsSheppPartialG ε ξ θ i j l + reedsSheppPartialG ε ξ θ j i l -
      reedsSheppPartialG ε ξ θ l i j)

theorem reedsSheppChristoffel_def (ε ξ θ : ℝ) (k i j : Fin 3) :
    reedsSheppChristoffel ε ξ θ k i j =
      (1 / 2) * ∑ l : Fin 3, reedsSheppInvMatrix ε ξ θ k l *
        (reedsSheppPartialG ε ξ θ i j l + reedsSheppPartialG ε ξ θ j i l -
          reedsSheppPartialG ε ξ θ l i j) := by
  unfold reedsSheppChristoffel; rfl

/-- The Levi-Civita Christoffel symbols are torsion-free (`Γ^k_{ij} = Γ^k_{ji}`). -/
theorem reedsSheppChristoffel_symm (ε ξ θ : ℝ) (k i j : Fin 3) :
    reedsSheppChristoffel ε ξ θ k i j = reedsSheppChristoffel ε ξ θ k j i := by
  simp only [reedsSheppChristoffel_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsym : reedsSheppPartialG ε ξ θ l i j = reedsSheppPartialG ε ξ θ l j i := by
    simp only [reedsSheppPartialG_def]
    split_ifs
    · exact congrArg (fun f ↦ deriv f θ) (funext fun s ↦ (reedsSheppMatrix_isSymm ε ξ s).apply j i)
    · rfl
  rw [hsym]; ring

private theorem deriv_g00 (ε ξ θ : ℝ) :
    deriv (fun s ↦ reedsSheppMatrix ε ξ s 0 0) θ =
      2 * (ε⁻¹ ^ 2 - 1) * Real.cos θ * Real.sin θ := by
  have hfn : (fun s ↦ reedsSheppMatrix ε ξ s 0 0) =
      fun s ↦ Real.cos s ^ 2 + ε⁻¹ ^ 2 * Real.sin s ^ 2 := by
    ext s; simp [reedsSheppMatrix_def]
  rw [hfn, (((Real.hasDerivAt_cos θ).fun_pow 2).fun_add
    (((Real.hasDerivAt_sin θ).fun_pow 2).const_mul (ε⁻¹ ^ 2))).deriv]
  simp; ring

private theorem deriv_g01 (ε ξ θ : ℝ) :
    deriv (fun s ↦ reedsSheppMatrix ε ξ s 0 1) θ =
      (1 - ε⁻¹ ^ 2) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
  have hfn : (fun s ↦ reedsSheppMatrix ε ξ s 0 1) =
      fun s ↦ (1 - ε⁻¹ ^ 2) * (Real.cos s * Real.sin s) := by
    ext s; simp [reedsSheppMatrix_def]; ring
  rw [hfn,
    (((Real.hasDerivAt_cos θ).fun_mul (Real.hasDerivAt_sin θ)).const_mul (1 - ε⁻¹ ^ 2)).deriv]
  ring

private theorem deriv_g10 (ε ξ θ : ℝ) :
    deriv (fun s ↦ reedsSheppMatrix ε ξ s 1 0) θ =
      (1 - ε⁻¹ ^ 2) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
  rw [show (fun s ↦ reedsSheppMatrix ε ξ s 1 0) = fun s ↦ reedsSheppMatrix ε ξ s 0 1 from
    funext fun s ↦ (reedsSheppMatrix_isSymm ε ξ s).apply 0 1, deriv_g01]

private theorem deriv_g11 (ε ξ θ : ℝ) :
    deriv (fun s ↦ reedsSheppMatrix ε ξ s 1 1) θ =
      2 * (1 - ε⁻¹ ^ 2) * Real.cos θ * Real.sin θ := by
  have hfn : (fun s ↦ reedsSheppMatrix ε ξ s 1 1) =
      fun s ↦ Real.sin s ^ 2 + ε⁻¹ ^ 2 * Real.cos s ^ 2 := by
    ext s; simp [reedsSheppMatrix_def]
  rw [hfn, (((Real.hasDerivAt_sin θ).fun_pow 2).fun_add
    (((Real.hasDerivAt_cos θ).fun_pow 2).const_mul (ε⁻¹ ^ 2))).deriv]
  simp; ring

private theorem deriv_g_zero_of_two (ε ξ θ : ℝ) (a b : Fin 3) (h : a = 2 ∨ b = 2) :
    deriv (fun s ↦ reedsSheppMatrix ε ξ s a b) θ = 0 := by
  rcases h with rfl | rfl
  · fin_cases b <;> simp [reedsSheppMatrix_def]
  · fin_cases a <;> simp [reedsSheppMatrix_def]

private theorem reedsSheppChristoffel_planar_θ (ε ξ θ : ℝ) {k i : Fin 3}
    (hk : k ≠ 2) (hi : i ≠ 2) :
    reedsSheppChristoffel ε ξ θ k i 2 =
      (1 / 2) * (reedsSheppInvMatrix ε ξ θ k 0 * deriv (fun s ↦ reedsSheppMatrix ε ξ s i 0) θ +
        reedsSheppInvMatrix ε ξ θ k 1 * deriv (fun s ↦ reedsSheppMatrix ε ξ s i 1) θ) := by
  have hinv2 : reedsSheppInvMatrix ε ξ θ k 2 = 0 := by
    fin_cases k <;> simp [reedsSheppInvMatrix_def] at hk ⊢
  simp only [reedsSheppChristoffel_def, reedsSheppPartialG_def, Fin.sum_univ_three, Fin.isValue,
    hi, hinv2, ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, Fin.reduceEq]

private theorem reedsSheppChristoffel_θ_planar (ε ξ θ : ℝ) {i j : Fin 3}
    (hi : i ≠ 2) (hj : j ≠ 2) :
    reedsSheppChristoffel ε ξ θ 2 i j =
      -(1 / 2) * ξ⁻¹ ^ 2 * deriv (fun s ↦ reedsSheppMatrix ε ξ s i j) θ := by
  simp only [reedsSheppChristoffel_def, reedsSheppPartialG_def, Fin.sum_univ_three,
    reedsSheppInvMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    hi, hj, ↓reduceIte]
  ring

/-- Christoffel symbol `Γ^x_{x,θ}` of the relaxed Reeds–Shepp Levi-Civita connection. -/
theorem reedsSheppChristoffel_x_x_θ {ε : ℝ} (hε : ε ≠ 0) (ξ θ : ℝ) :
    reedsSheppChristoffel ε ξ θ 0 0 2 =
      -(1 / (2 * ε ^ 2)) * (ε ^ 4 - 1) * Real.cos θ * Real.sin θ := by
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  rw [reedsSheppChristoffel_planar_θ ε ξ θ (by decide) (by decide), deriv_g00, deriv_g01]
  simp only [reedsSheppInvMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; rw [hs]; ring

/-- Christoffel symbol `Γ^x_{y,θ}` of the relaxed Reeds–Shepp Levi-Civita connection. -/
theorem reedsSheppChristoffel_x_y_θ {ε : ℝ} (hε : ε ≠ 0) (ξ θ : ℝ) :
    reedsSheppChristoffel ε ξ θ 0 1 2 =
      -(1 / (2 * ε ^ 2)) * (ε ^ 4 - (ε ^ 4 - 1) * Real.cos θ ^ 2 - ε ^ 2) := by
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  rw [reedsSheppChristoffel_planar_θ ε ξ θ (by decide) (by decide), deriv_g10, deriv_g11]
  simp only [reedsSheppInvMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; rw [hs]; ring

/-- Christoffel symbol `Γ^y_{x,θ}` of the relaxed Reeds–Shepp Levi-Civita connection. -/
theorem reedsSheppChristoffel_y_x_θ {ε : ℝ} (hε : ε ≠ 0) (ξ θ : ℝ) :
    reedsSheppChristoffel ε ξ θ 1 0 2 =
      (1 / (2 * ε ^ 2)) * ((ε ^ 4 - 1) * Real.cos θ ^ 2 - ε ^ 2 + 1) := by
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  rw [reedsSheppChristoffel_planar_θ ε ξ θ (by decide) (by decide), deriv_g00, deriv_g01]
  simp only [reedsSheppInvMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; rw [hs]; ring

/-- Christoffel symbol `Γ^y_{y,θ}` of the relaxed Reeds–Shepp Levi-Civita connection. -/
theorem reedsSheppChristoffel_y_y_θ {ε : ℝ} (hε : ε ≠ 0) (ξ θ : ℝ) :
    reedsSheppChristoffel ε ξ θ 1 1 2 =
      ((ε ^ 4 - 1) / (2 * ε ^ 2)) * Real.cos θ * Real.sin θ := by
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  rw [reedsSheppChristoffel_planar_θ ε ξ θ (by decide) (by decide), deriv_g10, deriv_g11]
  simp only [reedsSheppInvMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; rw [hs]; ring

/-- Christoffel symbol `Γ^θ_{x,x}` of the relaxed Reeds–Shepp Levi-Civita connection. -/
theorem reedsSheppChristoffel_θ_x_x {ε ξ : ℝ} (hε : ε ≠ 0) (hξ : ξ ≠ 0) (θ : ℝ) :
    reedsSheppChristoffel ε ξ θ 2 0 0 =
      ((ε ^ 2 - 1) / (ε ^ 2 * ξ ^ 2)) * Real.cos θ * Real.sin θ := by
  rw [reedsSheppChristoffel_θ_planar ε ξ θ (by decide) (by decide), deriv_g00]; field_simp; ring

/-- Christoffel symbol `Γ^θ_{x,y}` of the relaxed Reeds–Shepp Levi-Civita connection. -/
theorem reedsSheppChristoffel_θ_x_y {ε ξ : ℝ} (hε : ε ≠ 0) (hξ : ξ ≠ 0) (θ : ℝ) :
    reedsSheppChristoffel ε ξ θ 2 0 1 =
      -(1 / (2 * ε ^ 2 * ξ ^ 2)) * (2 * (ε ^ 2 - 1) * Real.cos θ ^ 2 - ε ^ 2 + 1) := by
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  rw [reedsSheppChristoffel_θ_planar ε ξ θ (by decide) (by decide), deriv_g01]
  field_simp; rw [hs]; ring

/-- Christoffel symbol `Γ^θ_{y,y}` of the relaxed Reeds–Shepp Levi-Civita connection. -/
theorem reedsSheppChristoffel_θ_y_y {ε ξ : ℝ} (hε : ε ≠ 0) (hξ : ξ ≠ 0) (θ : ℝ) :
    reedsSheppChristoffel ε ξ θ 2 1 1 =
      -((ε ^ 2 - 1) / (ε ^ 2 * ξ ^ 2)) * Real.cos θ * Real.sin θ := by
  rw [reedsSheppChristoffel_θ_planar ε ξ θ (by decide) (by decide), deriv_g11]; field_simp

/-- Vanishing of the remaining 11 independent Christoffel symbols (all 27 symbols are determined
together with `reedsSheppChristoffel_symm` and the 7 nonzero formulas above). -/
theorem reedsSheppChristoffel_vanishing (ε ξ θ : ℝ) :
    reedsSheppChristoffel ε ξ θ 0 0 0 = 0 ∧ reedsSheppChristoffel ε ξ θ 0 0 1 = 0 ∧
    reedsSheppChristoffel ε ξ θ 0 1 1 = 0 ∧ reedsSheppChristoffel ε ξ θ 0 2 2 = 0 ∧
    reedsSheppChristoffel ε ξ θ 1 0 0 = 0 ∧ reedsSheppChristoffel ε ξ θ 1 0 1 = 0 ∧
    reedsSheppChristoffel ε ξ θ 1 1 1 = 0 ∧ reedsSheppChristoffel ε ξ θ 1 2 2 = 0 ∧
    reedsSheppChristoffel ε ξ θ 2 0 2 = 0 ∧ reedsSheppChristoffel ε ξ θ 2 1 2 = 0 ∧
    reedsSheppChristoffel ε ξ θ 2 2 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [reedsSheppChristoffel_def, reedsSheppPartialG_def, Fin.sum_univ_three,
      reedsSheppInvMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      ↓reduceIte, Fin.reduceEq,
      deriv_g_zero_of_two ε ξ θ 0 2 (Or.inr rfl),
      deriv_g_zero_of_two ε ξ θ 1 2 (Or.inr rfl),
      deriv_g_zero_of_two ε ξ θ 2 0 (Or.inl rfl),
      deriv_g_zero_of_two ε ξ θ 2 1 (Or.inl rfl),
      deriv_g_zero_of_two ε ξ θ 2 2 (Or.inl rfl)] <;>
    ring

/-- The coordinate Christoffel bilinear map `(v, u) ↦ (∑ i j, Γ^k_{ij}(θ) v^i u^j)_k`
associated with `reedsSheppChristoffel`. -/
def reedsSheppGamma (ε ξ θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm fun k ↦
            ∑ i : Fin 3, ∑ j : Fin 3, reedsSheppChristoffel ε ξ θ k i j * v i * u j
          map_add' := fun u₁ u₂ ↦ by
            ext k; simp [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r u ↦ by
            ext k; simp [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm] }
      map_add' := fun v₁ v₂ ↦ by
        ext u k; simp [PiLp.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        ext u k; simp [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm] }

@[simp]
theorem reedsSheppGamma_apply (ε ξ θ : ℝ) (v u : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    reedsSheppGamma ε ξ θ v u k =
      ∑ i : Fin 3, ∑ j : Fin 3, reedsSheppChristoffel ε ξ θ k i j * v i * u j := by
  unfold reedsSheppGamma; rfl

@[instance_reducible]
private def rsBundle {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) :
    RiemannianBundle (fun x : EuclideanSpace ℝ (Fin 3) ↦
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
  ⟨(reedsSheppRiemannianMetric hε hξ).toRiemannianMetric⟩

private theorem rsContMDiff {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) :
    let _ := rsBundle hε hξ
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ω (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
  let _ := rsBundle hε hξ
  Bundle.instIsContMDiffRiemannianBundle (reedsSheppRiemannianMetric hε hξ)

private theorem rsContMDiff1 {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) :
    let _ := rsBundle hε hξ
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
  let _ := rsBundle hε hξ
  let _ := rsContMDiff hε hξ
  IsContMDiffRiemannianBundle.of_le (le_top : (1 : ℕ∞ω) ≤ ω)

private def constField3 (v p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p).symm v

private theorem mdifferentiableAt_constField3 (v p : EuclideanSpace ℝ (Fin 3)) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (fun q ↦ (⟨q, constField3 v q⟩ :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))) p :=
  ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ ↦ v)).2
    contDiff_const p).mdifferentiableAt (by simp)

private theorem differentiableAt_reedsSheppMatrix_entry (ε ξ : ℝ) (a b : Fin 3) (θ : ℝ) :
    DifferentiableAt ℝ (fun s ↦ reedsSheppMatrix ε ξ s a b) θ := by
  fin_cases a <;> fin_cases b <;> simp [reedsSheppMatrix_def]

private theorem mvfderiv_inner_constField3 {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (u v w p : EuclideanSpace ℝ (Fin 3)) :
    let _ := rsBundle hε hξ
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun q ↦ inner ℝ (constField3 u q) (constField3 v q)) p (constField3 w p) =
      ∑ m : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        reedsSheppPartialG ε ξ (p 2) m a b * w m * u a * v b := by
  let _ := rsBundle hε hξ
  have heq : (fun q : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ (constField3 u q) (constField3 v q)) =
      fun q ↦ ∑ a : Fin 3, ∑ b : Fin 3, reedsSheppMatrix ε ξ (q 2) a b * u a * v b := by
    funext q
    change (reedsSheppRiemannianMetric hε hξ).inner q (constField3 u q) (constField3 v q) = _
    have hcast : ∀ x : EuclideanSpace ℝ (Fin 3),
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q).symm x :
          EuclideanSpace ℝ (Fin 3)) = x := fun _ ↦ rfl
    rw [reedsSheppRiemannianMetric_inner]
    change reedsSheppBilin ε ξ (q 2)
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q).symm u)
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q).symm v) = _
    rw [hcast, hcast, reedsSheppBilin_def]
  simp_rw [heq]
  have hf : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 3) ↦
        ∑ a : Fin 3, ∑ b : Fin 3, reedsSheppMatrix ε ξ (q 2) a b * u a * v b)
      (∑ a : Fin 3, ∑ b : Fin 3,
        ((deriv (fun s ↦ reedsSheppMatrix ε ξ s a b) (p 2) * u a * v b) •
          EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) p := by
    refine HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦ ?_
    have hcomp : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ reedsSheppMatrix ε ξ (q 2) a b)
        (deriv (fun s ↦ reedsSheppMatrix ε ξ s a b) (p 2) •
          EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
      change HasFDerivAt ((fun s ↦ reedsSheppMatrix ε ξ s a b) ∘
          EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) _ p
      exact (differentiableAt_reedsSheppMatrix_entry ε ξ a b (p 2)).hasDerivAt.comp_hasFDerivAt p
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    simpa only [smul_smul, mul_comm, mul_left_comm, mul_assoc] using
      (hcomp.mul_const (u a)).mul_const (v b)
  have hw_eq : ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p :
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (constField3 w p)) = w := rfl
  have hproj2 : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) w = w 2 := rfl
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, hf.fderiv, hw_eq]
  simp only [add_apply, smul_apply, smul_eq_mul, hproj2, reedsSheppPartialG_def,
    Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add]
  ring

private theorem two_reedsSheppBilin_reedsSheppGamma {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (θ : ℝ) (v u w : EuclideanSpace ℝ (Fin 3)) :
    2 * reedsSheppBilin ε ξ θ (reedsSheppGamma ε ξ θ v u) w =
      ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        (reedsSheppPartialG ε ξ θ i j l + reedsSheppPartialG ε ξ θ j i l -
          reedsSheppPartialG ε ξ θ l i j) * v i * u j * w l := by
  have hmul : ∀ l m : Fin 3,
      ∑ k : Fin 3, reedsSheppMatrix ε ξ θ l k * reedsSheppInvMatrix ε ξ θ k m =
        if l = m then 1 else 0 := fun l m ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun (reedsSheppMatrix_mul_inv hε.ne' hξ.ne' θ) l) m
  let A (i j m : Fin 3) : ℝ :=
    reedsSheppPartialG ε ξ θ i j m + reedsSheppPartialG ε ξ θ j i m -
      reedsSheppPartialG ε ξ θ m i j
  rw [reedsSheppBilin_def, Finset.sum_comm, Finset.mul_sum]
  calc
    ∑ l : Fin 3, 2 * ∑ k : Fin 3,
          reedsSheppMatrix ε ξ θ k l * reedsSheppGamma ε ξ θ v u k * w l
      = ∑ l : Fin 3, w l * ∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3,
          (∑ k : Fin 3, reedsSheppMatrix ε ξ θ l k * reedsSheppInvMatrix ε ξ θ k m) *
            A i j m * v i * u j := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [reedsSheppGamma_apply, reedsSheppChristoffel_def, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [(reedsSheppMatrix_isSymm ε ξ θ).apply l k]; ring
    _ = ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, A i j l * v i * u j * w l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [hmul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
          ring

private theorem leviCivitaConnection_constField3 {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (p v u : EuclideanSpace ℝ (Fin 3)) :
    let _ := rsBundle hε hξ; let _ := rsContMDiff hε hξ
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) (constField3 v) p (constField3 u p) =
      constField3 (reedsSheppGamma ε ξ (p 2) v u) p := by
  let _ := rsBundle hε hξ; let _ := rsContMDiff hε hξ; let _ := rsContMDiff1 hε hξ
  let I3 := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
  apply ext_inner_right ℝ; intro w
  obtain ⟨w, rfl⟩ := (tangentSpaceCastModel I3 p).symm.surjective w
  have h := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
    (I := I3) (M := EuclideanSpace ℝ (Fin 3))
    (mdifferentiableAt_constField3 u p) (mdifferentiableAt_constField3 v p)
    (mdifferentiableAt_constField3 w p)
  rw [TauCeti.Manifold.koszul_apply] at h
  have hbr : ∀ a b : EuclideanSpace ℝ (Fin 3),
      VectorField.mlieBracket I3 (constField3 a) (constField3 b) p = 0 :=
    fun a b ↦ VectorField.mlieBracket_const_model_space a b p
  simp only [hbr, inner_zero_left, add_zero, sub_zero] at h
  rw [mvfderiv_inner_constField3 hε hξ v w u p, mvfderiv_inner_constField3 hε hξ w u v p,
    mvfderiv_inner_constField3 hε hξ u v w p] at h
  have hsym : ∀ a b : Fin 3,
      deriv (fun s ↦ reedsSheppMatrix ε ξ s a b) (p 2) =
        deriv (fun s ↦ reedsSheppMatrix ε ξ s b a) (p 2) := fun a b ↦
    congrArg (fun f ↦ deriv f (p 2)) (funext fun s ↦ (reedsSheppMatrix_isSymm ε ξ s).apply b a)
  have hrhs :
      2 * inner ℝ (constField3 (reedsSheppGamma ε ξ (p 2) v u) p) (constField3 w p) =
        2 * inner ℝ (CovariantDerivative.leviCivitaConnection I3 (EuclideanSpace ℝ (Fin 3))
          (constField3 v) p (constField3 u p)) (constField3 w p) := by
    rw [h]
    change 2 * (reedsSheppRiemannianMetric hε hξ).inner p
      (constField3 (reedsSheppGamma ε ξ (p 2) v u) p) (constField3 w p) = _
    have hcast : ∀ x : EuclideanSpace ℝ (Fin 3),
        ((tangentSpaceCastModel I3 p).symm x : EuclideanSpace ℝ (Fin 3)) = x := fun _ ↦ rfl
    rw [reedsSheppRiemannianMetric_inner]
    change 2 * reedsSheppBilin ε ξ (p 2)
      ((tangentSpaceCastModel I3 p).symm (reedsSheppGamma ε ξ (p 2) v u))
      ((tangentSpaceCastModel I3 p).symm w) = _
    rw [hcast, hcast, two_reedsSheppBilin_reedsSheppGamma hε hξ]
    simp only [Fin.sum_univ_three, reedsSheppPartialG_def, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_mul, add_zero, zero_add]
    rw [hsym 0 1, hsym 0 2, hsym 1 2]; ring
  change inner ℝ (CovariantDerivative.leviCivitaConnection I3 (EuclideanSpace ℝ (Fin 3))
    (constField3 v) p (constField3 u p)) (constField3 w p) =
    inner ℝ (constField3 (reedsSheppGamma ε ξ (p 2) v u) p) (constField3 w p)
  linarith

private theorem localFrame_eq_constField3 {ι : Type*}
    (b : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin 3))) (p : EuclideanSpace ℝ (Fin 3)) (i : ι) :
    (trivializationAt (EuclideanSpace ℝ (Fin 3))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p).localFrame b i = constField3 (b i) := by
  funext q
  have hq : q ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p).baseSet := by
    simp [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]
  rw [← TauCeti.Manifold.symmL_basis_eq_localFrame b hq i]
  change (trivializationAt (EuclideanSpace ℝ (Fin 3))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p).symmL ℝ q (b i) = constField3 (b i) q
  rw [TangentBundle.symmL_model_space]; unfold constField3; rfl

/-- Coordinate-level identification of the Koszul/Levi-Civita Christoffel map
`TauCeti.Manifold.christoffelMap` of `reedsSheppRiemannianMetric` with `reedsSheppGamma`
for any finite basis `b` of `ℝ³`. -/
theorem reedsSheppRiemannianMetric_christoffelMap_eq {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin 3)))
    (p v u : EuclideanSpace ℝ (Fin 3)) :
    let _ : RiemannianBundle (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) → Type _) :=
      ⟨(reedsSheppRiemannianMetric hε hξ).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ω
        (EuclideanSpace ℝ (Fin 3)) _ :=
      Bundle.instIsContMDiffRiemannianBundle (reedsSheppRiemannianMetric hε hξ)
    TauCeti.Manifold.christoffelMap b
      ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3))).isCovariantDerivativeOn
        (s := (trivializationAt (EuclideanSpace ℝ (Fin 3))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p).baseSet)) p v u =
      reedsSheppGamma ε ξ (p 2) v u := by
  classical
  let _ := rsBundle hε hξ; let _ := rsContMDiff hε hξ; let _ := rsContMDiff1 hε hξ
  let e := trivializationAt (EuclideanSpace ℝ (Fin 3))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p
  let hc := (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))).isCovariantDerivativeOn (s := e.baseSet)
  have hx : p ∈ e.baseSet :=
    mem_baseSet_trivializationAt _ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p
  have heq : TauCeti.Manifold.christoffelMap b hc p = reedsSheppGamma ε ξ (p 2) := by
    refine ContinuousLinearMap.coe_injective (b.ext fun j ↦ ContinuousLinearMap.coe_injective
      (b.ext fun i ↦ ?_))
    simp only [ContinuousLinearMap.coe_coe]
    have hs := TauCeti.Manifold.covariantDerivative_localFrame_eq_sum_christoffelSymbol b
      (cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))) (x := p) (e := e) i j
    have hread := congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) hs
    simp only [e, localFrame_eq_constField3, constField3, map_sum, map_smul,
      ContinuousLinearEquiv.apply_symm_apply] at hread
    rw [TauCeti.Manifold.christoffelMap_apply_basis b hc hx i j, ← hread]
    exact congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p)
      (leviCivitaConnection_constField3 hε hξ p (b j) (b i))
  exact DFunLike.congr_fun (DFunLike.congr_fun heq v) u

/-- The coordinate scalar entries of `TauCeti.Manifold.christoffelMap` for
`reedsSheppRiemannianMetric` in the standard orthonormal basis match `reedsSheppChristoffel`. -/
theorem reedsSheppRiemannianMetric_christoffelMap_basis {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (p : EuclideanSpace ℝ (Fin 3)) (k i j : Fin 3) :
    let _ : RiemannianBundle (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) → Type _) :=
      ⟨(reedsSheppRiemannianMetric hε hξ).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ω
        (EuclideanSpace ℝ (Fin 3)) _ :=
      Bundle.instIsContMDiffRiemannianBundle (reedsSheppRiemannianMetric hε hξ)
    let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    TauCeti.Manifold.christoffelMap e
      ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3))).isCovariantDerivativeOn
        (s := (trivializationAt (EuclideanSpace ℝ (Fin 3))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p).baseSet)) p (e j) (e i) k =
      reedsSheppChristoffel ε ξ (p 2) k i j := by
  let _ := rsBundle hε hξ; let _ := rsContMDiff hε hξ; dsimp only
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k)
    (reedsSheppRiemannianMetric_christoffelMap_eq hε hξ e p (e j) (e i))
  have he_apply : ∀ a b : Fin 3, e a b = if b = a then 1 else 0 := fun a b ↦ by
    simp [e, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  rw [h, reedsSheppGamma_apply]
  simp only [he_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact reedsSheppChristoffel_symm ε ξ (p 2) k j i

/-- **Geodesic Euler–Lagrange equation**: on any boundaryless `C^n` (`2 ≤ n`) Riemannian manifold,
a `C^n` curve `γ` is a critical point of the kinetic energy functional on `[a, b]` if and only if
it is `C²` on `(a, b)` and satisfies the coordinate geodesic ODE `u'' + Γ(u', u') = 0` in the
chart at each point. -/
theorem geodesic_eulerLagrange_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ∞} [IsManifold I 2 M] [IsManifold I n M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {a b : ℝ} (hn : 2 ≤ n)
    (hγ : ∀ t ∈ Set.uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) :
    TauCeti.Manifold.IsEnergyCritical I n γ a b ↔
      ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (Set.uIoo a b) ∧
        ∀ r ∈ Set.uIoo a b,
          derivWithin (derivWithin (extChartAt I (γ r) ∘ γ) (Set.uIoo a b)) (Set.uIoo a b) r +
            TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
              ((CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOn
                (s := (trivializationAt E (TangentSpace I) (γ r)).baseSet)) (γ r)
              (derivWithin (extChartAt I (γ r) ∘ γ) (Set.uIoo a b) r)
              (derivWithin (extChartAt I (γ r) ∘ γ) (Set.uIoo a b) r) = 0 := by
  have hu : UniqueDiffOn ℝ (Set.uIoo a b) := isOpen_Ioo.uniqueDiffOn
  exact (TauCeti.Manifold.isEnergyCritical_iff_isGeodesicCurveOn hn hγ).trans
    (TauCeti.Manifold.isGeodesicCurveOn_iff_chart hu)

/-! ### Appendix D: Riemannian gradient, gradient descent, Sasaki metric, and penalized energy -/

/-- The Riemannian gradient `grad f = g⁻¹ grad_ℝ f` in relaxed Reeds–Shepp coordinates. -/
def reedsSheppRiemannianGrad (ε ξ θ : ℝ) (gradEucl : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ((reedsSheppInvMatrix ε ξ θ).mulVec gradEucl)

theorem reedsSheppRiemannianGrad_def (ε ξ θ : ℝ) (gradEucl : EuclideanSpace ℝ (Fin 3)) :
    reedsSheppRiemannianGrad ε ξ θ gradEucl =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ((reedsSheppInvMatrix ε ξ θ).mulVec gradEucl) := by
  unfold reedsSheppRiemannianGrad; rfl

/-- Metric compatibility of the Riemannian gradient: `g_p(g⁻¹ v, w) = ⟨v, w⟩_ℝ³`. -/
theorem reedsSheppBilin_riemannianGrad {ε ξ : ℝ} (hε : ε ≠ 0) (hξ : ξ ≠ 0) (θ : ℝ)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    reedsSheppBilin ε ξ θ (reedsSheppRiemannianGrad ε ξ θ v) w = inner ℝ v w := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hsq : (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 = 1 := by rw [hcs]; ring
  have hgrad : ∀ i : Fin 3,
      reedsSheppRiemannianGrad ε ξ θ v i = (reedsSheppInvMatrix ε ξ θ *ᵥ v) i := fun _ ↦ rfl
  rw [reedsSheppBilin_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [hgrad, Fin.sum_univ_three, reedsSheppMatrix_def, reedsSheppInvMatrix_def,
    Matrix.mulVec, dotProduct, star_trivial, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  field_simp
  linear_combination (v 0 * w 0 + v 1 * w 1) * ε ^ 2 * ξ ^ 2 * hsq

section RiemannianGD

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- One iteration of Riemannian gradient descent: `x ↦ Exp_x(-η ∇_M f(x))`. -/
def riemannianGradDescentStep (f : M → ℝ) (η : ℝ) (x : M) : M :=
  TauCeti.Manifold.riemannianExp I M x (-η • TauCeti.Manifold.mgradient I f x)

theorem riemannianGradDescentStep_def (f : M → ℝ) (η : ℝ) (x : M) :
    riemannianGradDescentStep I M f η x =
      TauCeti.Manifold.riemannianExp I M x (-η • TauCeti.Manifold.mgradient I f x) := by
  unfold riemannianGradDescentStep; rfl

/-- A zero step size leaves the iterate fixed. -/
theorem riemannianGradDescentStep_zero_step [I.Boundaryless] [T2Space M]
    (f : M → ℝ) (x : M) :
    riemannianGradDescentStep I M f 0 x = x := by
  rw [riemannianGradDescentStep_def, neg_zero, zero_smul, TauCeti.Manifold.riemannianExp_zero]

end RiemannianGD

section Sasaki

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- Horizontal lift `hl_z : T_{π(z)} M →L[ℝ] T_z(TM)` of the Levi-Civita connection onto `TM`. -/
def horizontalLift [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (z : TangentBundle I M) (X : TangentSpace I z.proj) : TangentSpace I.tangent z :=
  RiemannianGeometry.horizontalLift (CovariantDerivative.leviCivitaConnection I M) z X

theorem horizontalLift_def [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (z : TangentBundle I M) (X : TangentSpace I z.proj) :
    horizontalLift I z X =
      RiemannianGeometry.horizontalLift (CovariantDerivative.leviCivitaConnection I M) z X := by
  unfold horizontalLift; rfl

omit [FiniteDimensional ℝ E] in
/-- Vertical lift `vl_z : T_{π(z)} M →L[ℝ] T_z(TM)` into the vertical tangent space of `TM`. -/
def verticalLift (z : TangentBundle I M) (X : TangentSpace I z.proj) : TangentSpace I.tangent z :=
  RiemannianGeometry.verticalLift z X

omit [FiniteDimensional ℝ E] in
theorem verticalLift_def (z : TangentBundle I M) (X : TangentSpace I z.proj) :
    verticalLift I z X = RiemannianGeometry.verticalLift z X := by unfold verticalLift; rfl

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- The genuine **Sasaki inner product** on `T_z(TM)` via `horizontalProj` and the Levi-Civita
`connectionConnector` (`RiemannianGeometry.sasakiInner`). -/
def sasakiInner (z : TangentBundle I M) (Z₁ Z₂ : TangentSpace I.tangent z) : ℝ :=
  RiemannianGeometry.sasakiInner (I := I) z Z₁ Z₂

theorem sasakiInner_def (z : TangentBundle I M) (Z₁ Z₂ : TangentSpace I.tangent z) :
    sasakiInner I z Z₁ Z₂ = RiemannianGeometry.sasakiInner (I := I) z Z₁ Z₂ := by
  unfold sasakiInner; rfl

/-- Horizontal preservation of the base metric: `g^S(X^h, Y^h) = g_p(X, Y)`. -/
@[simp] theorem sasakiInner_horizontal [I.Boundaryless] (z : TangentBundle I M)
    (X Y : TangentSpace I z.proj) :
    sasakiInner I z (horizontalLift I z X) (horizontalLift I z Y) = inner ℝ X Y :=
  RiemannianGeometry.sasakiInner_horizontalLift z X Y

/-- Vertical preservation of the base metric: `g^S(X^v, Y^v) = g_p(X, Y)`. -/
@[simp] theorem sasakiInner_vertical [I.Boundaryless] (z : TangentBundle I M)
    (X Y : TangentSpace I z.proj) :
    sasakiInner I z (verticalLift I z X) (verticalLift I z Y) = inner ℝ X Y :=
  RiemannianGeometry.sasakiInner_verticalLift z X Y

/-- Orthogonality of horizontal and vertical lifts under `g^S`: `g^S(X^h, Y^v) = 0`. -/
@[simp] theorem sasakiInner_horizontal_vertical [I.Boundaryless] (z : TangentBundle I M)
    (X Y : TangentSpace I z.proj) :
    sasakiInner I z (horizontalLift I z X) (verticalLift I z Y) = 0 :=
  RiemannianGeometry.sasakiInner_horizontalLift_verticalLift z X Y

/-- Symmetry of the Sasaki inner product on `TM`. -/
theorem sasakiInner_symm (z : TangentBundle I M) (Z₁ Z₂ : TangentSpace I.tangent z) :
    sasakiInner I z Z₁ Z₂ = sasakiInner I z Z₂ Z₁ := RiemannianGeometry.sasakiInner_symm z Z₁ Z₂

/-- Nonnegativity of the Sasaki quadratic form on `TM`. -/
theorem sasakiInner_self_nonneg (z : TangentBundle I M) (Z : TangentSpace I.tangent z) :
    0 ≤ sasakiInner I z Z Z := RiemannianGeometry.sasakiInner_self_nonneg z Z

/-- Positive definiteness of the Sasaki quadratic form on nonzero vectors in `T_z(TM)`. -/
theorem sasakiInner_self_pos [I.Boundaryless] (z : TangentBundle I M)
    {Z : TangentSpace I.tangent z} (hZ : Z ≠ 0) : 0 < sasakiInner I z Z Z :=
  lt_of_le_of_ne (sasakiInner_self_nonneg I z Z)
    (Ne.symm (mt (RiemannianGeometry.sasakiInner_self_eq_zero_iff (I := I) z Z).mp hZ))

/-- The bundled analytic Sasaki Riemannian metric on `T(ℝ³)` for
`reedsSheppRiemannianMetric`. -/
def reedsSheppSasakiMetric {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) :
    let _ : RiemannianBundle (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) → Type _) :=
      ⟨(reedsSheppRiemannianMetric hε hξ).toRiemannianMetric⟩
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent ∞
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) → Type _) :=
  let _ := rsBundle hε hξ; let _ := rsContMDiff hε hξ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (∞ + 1)
      (EuclideanSpace ℝ (Fin 3)) (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) → Type _) :=
    IsContMDiffRiemannianBundle.of_le (le_top : (∞ + 1 : ℕ∞ω) ≤ ω)
  RiemannianGeometry.sasakiRiemannianMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (M := EuclideanSpace ℝ (Fin 3)) ∞

/-- The bundled smooth Sasaki Riemannian metric on `T(RotoTrans 2)` induced by
`reedsSheppRotoTransMetric`. -/
def reedsSheppRotoTransSasakiMetric {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let I_RT := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)
    let _ : RiemannianBundle (TangentSpace I_RT : RotoTrans 2 → Type _) :=
      ⟨(reedsSheppRotoTransMetric hε hξ).toRiemannianMetric⟩
    Bundle.ContMDiffRiemannianMetric I_RT.tangent ∞
      ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ×
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
      (TangentSpace I_RT.tangent : TangentBundle I_RT (RotoTrans 2) → Type _) :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let I_RT := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1)
  let _ : RiemannianBundle (TangentSpace I_RT : RotoTrans 2 → Type _) :=
    ⟨(reedsSheppRotoTransMetric hε hξ).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I_RT ω
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      (TangentSpace I_RT : RotoTrans 2 → Type _) :=
    Bundle.instIsContMDiffRiemannianBundle (reedsSheppRotoTransMetric hε hξ)
  let _ : IsContMDiffRiemannianBundle I_RT (∞ + 1)
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      (TangentSpace I_RT : RotoTrans 2 → Type _) :=
    IsContMDiffRiemannianBundle.of_le (B := RotoTrans 2) (le_top : (∞ + 1 : ℕ∞ω) ≤ ω)
  RiemannianGeometry.sasakiRiemannianMetric (I := I_RT) (M := RotoTrans 2) ∞

end Sasaki

section PenalizedEnergy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Penalized piecewise-geodesic energy on the tangent bundle of any metric manifold:
`F((x_k, v_k)) = -coupling + β ∑_k (t_{k+1} - t_k) ‖v_k‖² + λ ∑_k d(Exp_{x_k}(v_k), x_{k+1})²`. -/
def sasakiPenalizedEnergy {n : ℕ} (coupling β lam : ℝ) (t : Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → M) (v : ∀ k : Fin n, TangentSpace I (x k.castSucc)) : ℝ :=
  -coupling + β * ∑ k : Fin n, (t k.succ - t k.castSucc) * ‖v k‖ ^ 2 +
    lam * ∑ k : Fin n,
      dist (TauCeti.Manifold.riemannianExp I M (x k.castSucc) (v k)) (x k.succ) ^ 2

theorem sasakiPenalizedEnergy_def {n : ℕ} (coupling β lam : ℝ) (t : Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → M) (v : ∀ k : Fin n, TangentSpace I (x k.castSucc)) :
    sasakiPenalizedEnergy I coupling β lam t x v =
      -coupling + β * ∑ k : Fin n, (t k.succ - t k.castSucc) * ‖v k‖ ^ 2 +
        lam * ∑ k : Fin n,
          dist (TauCeti.Manifold.riemannianExp I M (x k.castSucc) (v k)) (x k.succ) ^ 2 := by
  unfold sasakiPenalizedEnergy; rfl

/-- Along any exact piecewise-geodesic trajectory (`Exp_{x_k}(v_k) = x_{k+1}` for all `k`),
the exponential-map penalty term in `sasakiPenalizedEnergy` vanishes identically. -/
theorem sasakiPenalizedEnergy_of_exp_eq {n : ℕ} (coupling β lam : ℝ) (t : Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → M) (v : ∀ k : Fin n, TangentSpace I (x k.castSucc))
    (hgeod : ∀ k : Fin n, TauCeti.Manifold.riemannianExp I M (x k.castSucc) (v k) = x k.succ) :
    sasakiPenalizedEnergy I coupling β lam t x v =
      -coupling + β * ∑ k : Fin n, (t k.succ - t k.castSucc) * ‖v k‖ ^ 2 := by
  have hpen : ∑ k : Fin n, dist (TauCeti.Manifold.riemannianExp I M (x k.castSucc) (v k))
      (x k.succ) ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hgeod k, dist_self, zero_pow two_ne_zero]
  rw [sasakiPenalizedEnergy_def, hpen, mul_zero, add_zero]

end PenalizedEnergy

end Papers.arxiv_2507_10359
