module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonathan Efroni, Ben Kretzu, Daniel Jiang,
   Jalaj Bhandari, Zheqing, Zhu, Karen Ullrich, "Aligned Multi Objective Optimization",
   arXiv:2502.14096 (v2), https://arxiv.org/abs/2502.14096v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14096.Camoo
public import Papers.arxiv_2502_14096.Pamoo

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Multi-Objective Non-Quadratic Benchmark Witness (`arXiv:2502.14096v2`)

Concrete two-objective, two-dimensional, genuinely non-quadratic (`D³ f_i ≠ 0`), globally
`2`-smooth, `1`-self-concordant benchmark family on `ℝ²` satisfying `0 < μ_G = 1 < 3 / 2 = μ_L =
μ_L^ε`, together with explicit nontrivial (`x_0 = (1, 1) ≠ 0`) `CAMOO` and `PAMOO` trajectories
jointly inhabiting every hypothesis of the exact and approximate convergence theorems.

## Main declarations

* `nonQuadPair`: two-objective non-quadratic family on `ℝ²` with
  `f_0(x) = atanIntegral1D (x 0) + (x 0)² / 2 + (x 1)² / 2` and
  `f_1(x) = (x 0)² / 2 + atanIntegral1D (x 1) + (x 1)² / 2`.
* `nonQuadPair_hasLipschitzGrad`, `nonQuadPair_isSelfConcordant`,
  `nonQuadPair_thirdDeriv_ne_zero`, `isCommonMinimizer_nonQuadPair`.
* `globalAdaptiveStrongConvex_nonQuadPair`, `localStrongConvex_nonQuadPair`,
  `epsLocalStrongConvex_nonQuadPair`.
* `nonQuadPair_camoo_joint_witness`, `nonQuadPair_pamoo_joint_witness`: joint non-vacuity
  instantiations of `exact_amoo_convergence`, `epsilon_camoo_convergence`,
  `exact_pamoo_convergence`, `epsilon_pamoo_convergence`, and
  `epsilon_pamoo_convergence_of_half_le`.

## Source correspondence

Complements `Papers/arxiv_2502_14096/Camoo.lean` and `Papers/arxiv_2502_14096/Pamoo.lean`
(`arXiv:2502.14096v2`) by establishing joint satisfiability of the hypotheses of
`\label{thm:exact_amoo_convergence}`, and `\label{thm:epsilon_pamoo_convergence}` on a
non-quadratic multi-objective instance with strictly separated `μ_G < μ_L`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter InnerProductSpace ProbabilityTheory Set
open scoped Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2502_14096

/-! ### Private 2D coordinate calculus and diagonal eigenvalue helpers -/

section Helpers

private lemma inner_toEuclideanLin_eq_dot2 (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, A.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma isHermitian_diag2 (d : Fin 2 → ℝ) : (Matrix.diagonal d).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; simp

private lemma minEigenvalue_diag2 (a b : ℝ) :
    minEigenvalue (Matrix.diagonal ![a, b]) = min a b := by
  have hH := isHermitian_diag2 ![a, b]
  refine le_antisymm ?_ (le_minEigenvalue_of_forall hH fun v ↦ ?_)
  · have hle : ∀ j : Fin 2, minEigenvalue (Matrix.diagonal ![a, b]) ≤ (![a, b] j) := fun j ↦ by
      have h := minEigenvalue_mul_norm_sq_le hH (EuclideanSpace.single j (1 : ℝ))
      rw [show ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 by simp,
        one_pow, mul_one, inner_toEuclideanLin_eq_dot2] at h
      simpa [dotProduct, Matrix.mulVec] using h
    exact le_min (hle 0) (hle 1)
  · rw [inner_toEuclideanLin_eq_dot2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [min_le_left a b, min_le_right a b, sq_nonneg (v 0), sq_nonneg (v 1)]

private noncomputable def coord2 (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single j (1 : ℝ))

private lemma coord2_apply (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : coord2 j x = x j := by
  simp [coord2, EuclideanSpace.inner_single_left]

private lemma hasFDerivAt_coord2 (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) (coord2 j) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) = ⇑(coord2 j) from
    funext fun y ↦ (coord2_apply j y).symm]
  exact (coord2 j).hasFDerivAt

private lemma hasDerivAt_phi1 (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Optimization.atanIntegral1D s + s ^ 2 / 2) (Real.arctan t + t) t :=
  (Optimization.hasDerivAt_atanIntegral1D t).add
    (((hasDerivAt_pow 2 t).div_const (2 : ℝ)).congr_deriv (by ring))

private lemma hasDerivAt_phi2 (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.arctan s + s) (1 / (1 + t ^ 2) + 1) t :=
  (Real.hasDerivAt_arctan t).add (hasDerivAt_id t)

private lemma hasDerivAt_phi3 (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 / (1 + s ^ 2) + 1) (-2 * t / (1 + t ^ 2) ^ 2) t :=
  ((hasDerivAt_const t (1 : ℝ)).fun_div
    (by simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_pow 2 t))
    (by positivity)).add_const 1 |>.congr_deriv (by ring)

private lemma hasDerivAt_halfSq (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
  ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).congr_deriv (by ring)

private lemma hasFDerivAt_coordComp {φ φ' : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y j)) (φ' (x j) • coord2 j) x :=
  (hφ (x j)).comp_hasFDerivAt x (hasFDerivAt_coord2 j x)

private lemma hasFDerivAt_fderiv_coordComp {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y j)))
      ((φ'' (x j) • coord2 j).smulRight (coord2 j)) x := by
  rw [show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y j)) =
      fun y ↦ φ' (y j) • coord2 j from funext fun y ↦ (hasFDerivAt_coordComp hφ j y).fderiv]
  exact (hasFDerivAt_coordComp hφ' j x).smul_const (coord2 j)

private lemma iteratedFDeriv_three_coordComp {φ φ' φ'' φ''' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hφ'' : ∀ t, HasDerivAt φ'' (φ''' t) t) (j : Fin 2) (x u : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 3 (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y j)) x ![u, u, u] =
      φ''' (x j) * (u j) ^ 3 := by
  let B₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ :=
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ)).compContinuousLinearMap fun _ ↦ coord2 j
  have hB₂ : ∀ v, B₂ v = v 0 j * v 1 j := fun v ↦ by simp [B₂, Fin.prod_univ_two, coord2_apply]
  have hfd2 : HasFDerivAt (iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y j)))
      ((φ''' (x j) • coord2 j).smulRight B₂) x := by
    rw [show iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y j)) =
        fun y ↦ φ'' (y j) • B₂ from funext fun y ↦ by
      ext v; rw [iteratedFDeriv_two_apply, (hasFDerivAt_fderiv_coordComp hφ hφ' j y).fderiv]
      simp [hB₂, coord2_apply, mul_assoc]]
    exact (hasFDerivAt_coordComp hφ'' j x).smul_const B₂
  rw [iteratedFDeriv_succ_apply_left, hfd2.fderiv,
    show Fin.tail ![u, u, u] = ![u, u] by ext i; fin_cases i <;> rfl]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, coord2_apply, smul_eq_mul, hB₂,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma abs_arctan_sub_le (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.arctan)
    (f' := fun t ↦ 1 / (1 + t ^ 2)) (fun t _ ↦ (Real.hasDerivAt_arctan t).hasDerivWithinAt)
    (fun t _ ↦ by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (1 + t ^ 2)), div_le_one (by positivity)]
      linarith [sq_nonneg t]) convex_univ (mem_univ b) (mem_univ a)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h

end Helpers

/-! ### 1. Non-quadratic two-objective family on `ℝ²` -/

/-- Two-objective smooth non-quadratic benchmark family on `ℝ²`:
`f_0(x) = atanIntegral1D (x 0) + (x 0)² / 2 + (x 1)² / 2` and
`f_1(x) = (x 0)² / 2 + atanIntegral1D (x 1) + (x 1)² / 2`. -/
noncomputable def nonQuadPair : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | ⟨0, _⟩ => fun x ↦ Optimization.atanIntegral1D (x 0) + (x 0) ^ 2 / 2 + (x 1) ^ 2 / 2
  | ⟨1, _⟩ => fun x ↦ (x 0) ^ 2 / 2 + Optimization.atanIntegral1D (x 1) + (x 1) ^ 2 / 2

@[simp, grind =] theorem nonQuadPair_zero (x : EuclideanSpace ℝ (Fin 2)) :
    nonQuadPair 0 x = Optimization.atanIntegral1D (x 0) + (x 0) ^ 2 / 2 + (x 1) ^ 2 / 2 := rfl

@[simp, grind =] theorem nonQuadPair_one (x : EuclideanSpace ℝ (Fin 2)) :
    nonQuadPair 1 x = (x 0) ^ 2 / 2 + Optimization.atanIntegral1D (x 1) + (x 1) ^ 2 / 2 := rfl

private lemma nonQuadPair_contDiff (i : Fin 2) : ContDiff ℝ 3 (nonQuadPair i) := by
  have hcd_phi : ContDiff ℝ 3 (fun t : ℝ ↦ Optimization.atanIntegral1D t + t ^ 2 / 2) :=
    (contDiffOn_univ.mp Optimization.isSelfConcordant1DOn_atanIntegral1D.2.1).add
      ((contDiff_id.pow 2).div_const 2)
  have hcd_sq : ContDiff ℝ 3 (fun t : ℝ ↦ t ^ 2 / 2) := (contDiff_id.pow 2).div_const 2
  match i with
  | ⟨0, _⟩ =>
    rw [show nonQuadPair ⟨0, by norm_num⟩ = (fun x ↦
        (fun t ↦ Optimization.atanIntegral1D t + t ^ 2 / 2) (coord2 0 x) +
          (fun t ↦ t ^ 2 / 2) (coord2 1 x)) from
      funext fun x ↦ by simp [nonQuadPair_zero, coord2_apply]]
    exact (hcd_phi.comp (coord2 0).contDiff).add (hcd_sq.comp (coord2 1).contDiff)
  | ⟨1, _⟩ =>
    rw [show nonQuadPair ⟨1, by norm_num⟩ = (fun x ↦ (fun t ↦ t ^ 2 / 2) (coord2 0 x) +
        (fun t ↦ Optimization.atanIntegral1D t + t ^ 2 / 2) (coord2 1 x)) from
      funext fun x ↦ by simp [nonQuadPair_one, coord2_apply]; ring]
    exact (hcd_sq.comp (coord2 0).contDiff).add (hcd_phi.comp (coord2 1).contDiff)

private lemma nonQuadPair_hasFDerivAt (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (nonQuadPair i)
      (if i = 0 then (Real.arctan (x 0) + x 0) • coord2 0 + (x 1) • coord2 1
       else (x 0) • coord2 0 + (Real.arctan (x 1) + x 1) • coord2 1) x := by
  match i with
  | ⟨0, _⟩ =>
    simp only [show (⟨0, by norm_num⟩ : Fin 2) = 0 from rfl, ↓reduceIte]
    rw [show nonQuadPair 0 = (fun y ↦ Optimization.atanIntegral1D (y 0) + (y 0) ^ 2 / 2) +
        (fun y ↦ (y 1) ^ 2 / 2) from rfl]
    exact (hasFDerivAt_coordComp hasDerivAt_phi1 0 x).add
      (hasFDerivAt_coordComp hasDerivAt_halfSq 1 x)
  | ⟨1, _⟩ =>
    simp only [show (⟨1, by norm_num⟩ : Fin 2) = 1 from rfl, one_ne_zero, ↓reduceIte]
    rw [show nonQuadPair 1 = (fun y ↦ (y 0) ^ 2 / 2) +
        (fun y ↦ Optimization.atanIntegral1D (y 1) + (y 1) ^ 2 / 2) from
      funext fun y ↦ by simp [nonQuadPair_one]; ring]
    exact (hasFDerivAt_coordComp hasDerivAt_halfSq 0 x).add
      (hasFDerivAt_coordComp hasDerivAt_phi1 1 x)

/-- Exact gradients of the two objectives in `nonQuadPair`. -/
theorem nonQuadPair_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (nonQuadPair 0) x = WithLp.toLp 2 ![Real.arctan (x 0) + x 0, x 1] ∧
      gradient (nonQuadPair 1) x = WithLp.toLp 2 ![x 0, Real.arctan (x 1) + x 1] := by
  refine ⟨?_, ?_⟩
  · have hfd := (nonQuadPair_hasFDerivAt 0 x).congr_fderiv (by
      ext v; simp [coord2_apply, toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]; ring :
      (if (0 : Fin 2) = 0 then (Real.arctan (x 0) + x 0) • coord2 0 + (x 1) • coord2 1
        else (x 0) • coord2 0 + (Real.arctan (x 1) + x 1) • coord2 1) =
        toDual ℝ _ (WithLp.toLp 2 ![Real.arctan (x 0) + x 0, x 1]))
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hfd.hasGradientAt.gradient
  · have hfd := (nonQuadPair_hasFDerivAt 1 x).congr_fderiv (by
      ext v; simp [coord2_apply, toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]; ring :
      (if (1 : Fin 2) = 0 then (Real.arctan (x 0) + x 0) • coord2 0 + (x 1) • coord2 1
        else (x 0) • coord2 0 + (Real.arctan (x 1) + x 1) • coord2 1) =
        toDual ℝ _ (WithLp.toLp 2 ![x 0, Real.arctan (x 1) + x 1]))
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hfd.hasGradientAt.gradient

/-- Exact diagonal Hessians of the two objectives in `nonQuadPair`. -/
theorem nonQuadPair_hessianMat (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMat (nonQuadPair 0) x = Matrix.diagonal ![1 / (1 + (x 0) ^ 2) + 1, 1] ∧
      Optimization.hessianMat (nonQuadPair 1) x =
        Matrix.diagonal ![1, 1 / (1 + (x 1) ^ 2) + 1] := by
  have hfderiv0 : fderiv ℝ (nonQuadPair 0) = fun y ↦
      (Real.arctan (y 0) + y 0) • coord2 0 + (y 1) • coord2 1 := funext fun y ↦ by
    simpa using (nonQuadPair_hasFDerivAt 0 y).fderiv
  have hfderiv1 : fderiv ℝ (nonQuadPair 1) = fun y ↦
      (y 0) • coord2 0 + (Real.arctan (y 1) + y 1) • coord2 1 := funext fun y ↦ by
    simpa using (nonQuadPair_hasFDerivAt 1 y).fderiv
  have h2_0 : HasFDerivAt (fderiv ℝ (nonQuadPair 0))
      (((1 / (1 + (x 0) ^ 2) + 1) • coord2 0).smulRight (coord2 0) +
        ((1 : ℝ) • coord2 1).smulRight (coord2 1)) x := by
    rw [hfderiv0]
    exact ((hasFDerivAt_coordComp hasDerivAt_phi2 0 x).smul_const (coord2 0)).add
      ((hasFDerivAt_coordComp (fun t ↦ hasDerivAt_id t) 1 x).smul_const (coord2 1))
  have h2_1 : HasFDerivAt (fderiv ℝ (nonQuadPair 1))
      (((1 : ℝ) • coord2 0).smulRight (coord2 0) +
        ((1 / (1 + (x 1) ^ 2) + 1) • coord2 1).smulRight (coord2 1)) x := by
    rw [hfderiv1]
    exact ((hasFDerivAt_coordComp (fun t ↦ hasDerivAt_id t) 0 x).smul_const (coord2 0)).add
      ((hasFDerivAt_coordComp hasDerivAt_phi2 1 x).smul_const (coord2 1))
  refine ⟨?_, ?_⟩
  · ext a b; rw [Optimization.hessianMat_apply, h2_0.fderiv]
    fin_cases a <;> fin_cases b <;> simp [coord2_apply]
  · ext a b; rw [Optimization.hessianMat_apply, h2_1.fderiv]
    fin_cases a <;> fin_cases b <;> simp [coord2_apply]

/-- Both objectives in `nonQuadPair` have `2`-Lipschitz gradients on `ℝ²`. -/
theorem nonQuadPair_hasLipschitzGrad :
    ∀ i : Fin 2, TauCeti.HasLipschitzGrad 2 (nonQuadPair i) (gradient (nonQuadPair i)) := by
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · refine (nonQuadPair_hasFDerivAt 0 x).congr_fderiv ?_
      ext v; rw [(nonQuadPair_gradient x).1]
      simp [coord2_apply, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]; ring
    · rw [(nonQuadPair_gradient x).1, (nonQuadPair_gradient y).1]
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h0 : |Real.arctan (x 0) + x 0 - (Real.arctan (y 0) + y 0)| ≤ 2 * |x 0 - y 0| := by
        rw [show Real.arctan (x 0) + x 0 - (Real.arctan (y 0) + y 0) =
          (Real.arctan (x 0) - Real.arctan (y 0)) + (x 0 - y 0) by ring]
        linarith [abs_add_le (Real.arctan (x 0) - Real.arctan (y 0)) (x 0 - y 0),
          abs_arctan_sub_le (x 0) (y 0)]
      have h0sq : (Real.arctan (x 0) + x 0 - (Real.arctan (y 0) + y 0)) ^ 2 ≤
          2 ^ 2 * (x 0 - y 0) ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h0 2
      nlinarith [sq_nonneg (x 1 - y 1)]
  · rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · refine (nonQuadPair_hasFDerivAt 1 x).congr_fderiv ?_
      ext v; rw [(nonQuadPair_gradient x).2]
      simp [coord2_apply, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]; ring
    · rw [(nonQuadPair_gradient x).2, (nonQuadPair_gradient y).2]
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h1 : |Real.arctan (x 1) + x 1 - (Real.arctan (y 1) + y 1)| ≤ 2 * |x 1 - y 1| := by
        rw [show Real.arctan (x 1) + x 1 - (Real.arctan (y 1) + y 1) =
          (Real.arctan (x 1) - Real.arctan (y 1)) + (x 1 - y 1) by ring]
        linarith [abs_add_le (Real.arctan (x 1) - Real.arctan (y 1)) (x 1 - y 1),
          abs_arctan_sub_le (x 1) (y 1)]
      have h1sq : (Real.arctan (x 1) + x 1 - (Real.arctan (y 1) + y 1)) ^ 2 ≤
          2 ^ 2 * (x 1 - y 1) ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith [sq_nonneg (x 0 - y 0)]

/-- Both objectives in `nonQuadPair` are `1`-self-concordant on `ℝ²`. -/
theorem nonQuadPair_isSelfConcordant :
    ∀ i : Fin 2, Optimization.IsSelfConcordant (nonQuadPair i) 1 := by
  have h1d_bound : ∀ t a : ℝ,
      |-2 * t / (1 + t ^ 2) ^ 2 * a ^ 3| ≤ 2 * ((1 / (1 + t ^ 2) + 1) * a ^ 2) ^ ((3 : ℝ) / 2) :=
    fun t a ↦ by
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), abs_mul, abs_pow,
        show (a ^ 2) ^ ((3 : ℝ) / 2) = |a| ^ 3 by
          rw [← sq_abs a, ← Real.rpow_natCast |a| 2, ← Real.rpow_mul (abs_nonneg _)]; norm_num]
      have hcoeff : |-2 * t / (1 + t ^ 2) ^ 2| ≤ 2 * (1 / (1 + t ^ 2) + 1) ^ ((3 : ℝ) / 2) :=
        le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
          rw [sq_abs, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
            show (3 : ℝ) / 2 * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
          have h1 : (-2 * t / (1 + t ^ 2) ^ 2) ^ 2 ≤ 4 * (1 / (1 + t ^ 2)) ^ 3 := by
            rw [div_pow, one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg t]
          linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (1 + t ^ 2))
            (by linarith : 1 / (1 + t ^ 2) ≤ 1 / (1 + t ^ 2) + 1) 3]
      linarith [mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (abs_nonneg a) 3)]
  have hcd_phi : ∀ j : Fin 2, ContDiff ℝ 3
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Optimization.atanIntegral1D (y j) + (y j) ^ 2 / 2) :=
    fun j ↦ by
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦
            Optimization.atanIntegral1D (y j) + (y j) ^ 2 / 2) =
          (fun t : ℝ ↦ Optimization.atanIntegral1D t + t ^ 2 / 2) ∘ coord2 j from
        funext fun y ↦ by simp [coord2_apply]]
      exact ((contDiffOn_univ.mp Optimization.isSelfConcordant1DOn_atanIntegral1D.2.1).add
        ((contDiff_id.pow 2).div_const 2)).comp (coord2 j).contDiff
  have hcd_sq : ∀ j : Fin 2, ContDiff ℝ 3 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y j) ^ 2 / 2) :=
    fun j ↦ by
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y j) ^ 2 / 2) =
          (fun t : ℝ ↦ t ^ 2 / 2) ∘ coord2 j from funext fun y ↦ by simp [coord2_apply]]
      exact ((contDiff_id.pow 2).div_const 2).comp (coord2 j).contDiff
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have hconv : ConvexOn ℝ Set.univ (nonQuadPair 0) := by
      have hcd2 : ContDiff ℝ 2 (nonQuadPair 0) := (nonQuadPair_contDiff 0).of_le (by norm_num)
      refine (Optimization.strictConvexOn_univ_of_posDef_hessianMat hcd2 fun x ↦
        Matrix.PosDef.of_dotProduct_mulVec_pos (Optimization.isHermitian_hessianMat hcd2.contDiffAt)
          fun u hu ↦ ?_).convexOn
      rw [star_trivial, (nonQuadPair_hessianMat x).1]
      simp only [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul]
      have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
        by_contra h; push Not at h; exact hu (by ext j; fin_cases j <;> simp [h])
      rcases hne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u 1),
          show (0 : ℝ) < 1 / (1 + (x 0) ^ 2) by positivity]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u 0),
          show (0 : ℝ) < 1 / (1 + (x 0) ^ 2) by positivity]
    rw [Optimization.isSelfConcordant_iff]
    refine ⟨zero_le_one, nonQuadPair_contDiff 0, hconv, fun x u ↦ ?_⟩
    have h3 : iteratedFDeriv ℝ 3 (nonQuadPair 0) x ![u, u, u] =
        -2 * x 0 / (1 + (x 0) ^ 2) ^ 2 * (u 0) ^ 3 := by
      rw [show nonQuadPair 0 = (fun y ↦ Optimization.atanIntegral1D (y 0) + (y 0) ^ 2 / 2) +
          (fun y ↦ (y 1) ^ 2 / 2) from rfl,
        iteratedFDeriv_add_apply (hcd_phi 0).contDiffAt (hcd_sq 1).contDiffAt]
      simp only [add_apply]
      rw [iteratedFDeriv_three_coordComp hasDerivAt_phi1 hasDerivAt_phi2 hasDerivAt_phi3 0 x u,
        iteratedFDeriv_three_coordComp hasDerivAt_halfSq (fun t ↦ hasDerivAt_id t)
          (fun t ↦ hasDerivAt_const t (1 : ℝ)) 1 x u]
      ring
    rw [h3, (nonQuadPair_hessianMat x).1]
    simp only [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, mul_one]
    have hle : (1 / (1 + (x 0) ^ 2) + 1) * (u 0) ^ 2 ≤
        u 0 * ((1 / (1 + (x 0) ^ 2) + 1) * u 0) + u 1 * u 1 := by
      nlinarith [sq_nonneg (u 1)]
    exact (h1d_bound (x 0) (u 0)).trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hle (by norm_num)) zero_le_two
  · have hconv : ConvexOn ℝ Set.univ (nonQuadPair 1) := by
      have hcd2 : ContDiff ℝ 2 (nonQuadPair 1) := (nonQuadPair_contDiff 1).of_le (by norm_num)
      refine (Optimization.strictConvexOn_univ_of_posDef_hessianMat hcd2 fun x ↦
        Matrix.PosDef.of_dotProduct_mulVec_pos (Optimization.isHermitian_hessianMat hcd2.contDiffAt)
          fun u hu ↦ ?_).convexOn
      rw [star_trivial, (nonQuadPair_hessianMat x).2]
      simp only [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul]
      have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
        by_contra h; push Not at h; exact hu (by ext j; fin_cases j <;> simp [h])
      rcases hne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u 1),
          show (0 : ℝ) < 1 / (1 + (x 1) ^ 2) by positivity]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u 0),
          show (0 : ℝ) < 1 / (1 + (x 1) ^ 2) by positivity]
    rw [Optimization.isSelfConcordant_iff]
    refine ⟨zero_le_one, nonQuadPair_contDiff 1, hconv, fun x u ↦ ?_⟩
    have h3 : iteratedFDeriv ℝ 3 (nonQuadPair 1) x ![u, u, u] =
        -2 * x 1 / (1 + (x 1) ^ 2) ^ 2 * (u 1) ^ 3 := by
      rw [show nonQuadPair 1 = (fun y ↦ (y 0) ^ 2 / 2) +
          (fun y ↦ Optimization.atanIntegral1D (y 1) + (y 1) ^ 2 / 2) from
          funext fun y ↦ by simp [nonQuadPair_one]; ring,
        iteratedFDeriv_add_apply (hcd_sq 0).contDiffAt (hcd_phi 1).contDiffAt]
      simp only [add_apply]
      rw [iteratedFDeriv_three_coordComp hasDerivAt_halfSq (fun t ↦ hasDerivAt_id t)
          (fun t ↦ hasDerivAt_const t (1 : ℝ)) 0 x u,
        iteratedFDeriv_three_coordComp hasDerivAt_phi1 hasDerivAt_phi2 hasDerivAt_phi3 1 x u]
      ring
    rw [h3, (nonQuadPair_hessianMat x).2]
    simp only [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, mul_one]
    have hle : (1 / (1 + (x 1) ^ 2) + 1) * (u 1) ^ 2 ≤
        u 0 * u 0 + u 1 * ((1 / (1 + (x 1) ^ 2) + 1) * u 1) := by
      nlinarith [sq_nonneg (u 0)]
    exact (h1d_bound (x 1) (u 1)).trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hle (by norm_num)) zero_le_two

/-- Both objectives in `nonQuadPair` have nonvanishing third Fréchet derivatives. -/
theorem nonQuadPair_thirdDeriv_ne_zero :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    iteratedFDeriv ℝ 3 (nonQuadPair 0) e₀ ![e₀, e₀, e₀] ≠ 0 ∧
      iteratedFDeriv ℝ 3 (nonQuadPair 1) e₁ ![e₁, e₁, e₁] ≠ 0 := by
  intro e₀ e₁
  have hcd_phi : ∀ j : Fin 2, ContDiff ℝ 3
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Optimization.atanIntegral1D (y j) + (y j) ^ 2 / 2) :=
    fun j ↦ by
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦
            Optimization.atanIntegral1D (y j) + (y j) ^ 2 / 2) =
          (fun t : ℝ ↦ Optimization.atanIntegral1D t + t ^ 2 / 2) ∘ coord2 j from
        funext fun y ↦ by simp [coord2_apply]]
      exact ((contDiffOn_univ.mp Optimization.isSelfConcordant1DOn_atanIntegral1D.2.1).add
        ((contDiff_id.pow 2).div_const 2)).comp (coord2 j).contDiff
  have hcd_sq : ∀ j : Fin 2, ContDiff ℝ 3 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y j) ^ 2 / 2) :=
    fun j ↦ by
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y j) ^ 2 / 2) =
          (fun t : ℝ ↦ t ^ 2 / 2) ∘ coord2 j from funext fun y ↦ by simp [coord2_apply]]
      exact ((contDiff_id.pow 2).div_const 2).comp (coord2 j).contDiff
  refine ⟨?_, ?_⟩
  · rw [show nonQuadPair 0 = (fun y ↦ Optimization.atanIntegral1D (y 0) + (y 0) ^ 2 / 2) +
        (fun y ↦ (y 1) ^ 2 / 2) from rfl,
      iteratedFDeriv_add_apply (hcd_phi 0).contDiffAt (hcd_sq 1).contDiffAt]
    simp only [add_apply]
    rw [iteratedFDeriv_three_coordComp hasDerivAt_phi1 hasDerivAt_phi2 hasDerivAt_phi3 0 e₀ e₀,
      iteratedFDeriv_three_coordComp hasDerivAt_halfSq (fun t ↦ hasDerivAt_id t)
        (fun t ↦ hasDerivAt_const t (1 : ℝ)) 1 e₀ e₀]
    simp [e₀]
  · rw [show nonQuadPair 1 = (fun y ↦ (y 0) ^ 2 / 2) +
        (fun y ↦ Optimization.atanIntegral1D (y 1) + (y 1) ^ 2 / 2) from
        funext fun y ↦ by simp [nonQuadPair_one]; ring,
      iteratedFDeriv_add_apply (hcd_sq 0).contDiffAt (hcd_phi 1).contDiffAt]
    simp only [add_apply]
    rw [iteratedFDeriv_three_coordComp hasDerivAt_halfSq (fun t ↦ hasDerivAt_id t)
        (fun t ↦ hasDerivAt_const t (1 : ℝ)) 0 e₁ e₁,
      iteratedFDeriv_three_coordComp hasDerivAt_phi1 hasDerivAt_phi2 hasDerivAt_phi3 1 e₁ e₁]
    simp [e₁]

/-- The origin `0 ∈ ℝ²` is a common minimizer of `nonQuadPair`. -/
theorem isCommonMinimizer_nonQuadPair : IsCommonMinimizer nonQuadPair 0 := by
  rw [isCommonMinimizer_iff]; intro i x _
  have hg0 : gradient (nonQuadPair i) 0 = 0 := by
    match i with
    | ⟨0, _⟩ =>
      rw [show (⟨0, by norm_num⟩ : Fin 2) = 0 from rfl, (nonQuadPair_gradient 0).1]
      ext j; fin_cases j <;> simp [Real.arctan_zero]
    | ⟨1, _⟩ =>
      rw [show (⟨1, by norm_num⟩ : Fin 2) = 1 from rfl, (nonQuadPair_gradient 0).2]
      ext j; fin_cases j <;> simp [Real.arctan_zero]
  simpa [hg0] using (nonQuadPair_isSelfConcordant i).convexOn.add_inner_le_of_hasFDerivAt
    ((nonQuadPair_hasLipschitzGrad i).hasFDerivAt 0) x

private lemma nonQuadPair_weightedHessian_minEigenvalue (x : EuclideanSpace ℝ (Fin 2))
    {w : Fin 2 → ℝ} (hw : ProbabilityTheory.IsProbDist w) :
    minEigenvalue (∑ i : Fin 2, w i • Optimization.hessianMat (nonQuadPair i) x) =
      min (1 + w 0 / (1 + (x 0) ^ 2)) (1 + w 1 / (1 + (x 1) ^ 2)) := by
  have hsum : (∑ i : Fin 2, w i • Optimization.hessianMat (nonQuadPair i) x) =
      Matrix.diagonal ![1 + w 0 / (1 + (x 0) ^ 2), 1 + w 1 / (1 + (x 1) ^ 2)] := by
    have hw1 : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw.2
    rw [Fin.sum_univ_two, (nonQuadPair_hessianMat x).1, (nonQuadPair_hessianMat x).2]
    ext a b; fin_cases a <;> fin_cases b <;> simp only [Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, mul_zero,
      add_zero, mul_one]
    · rw [div_eq_mul_inv]; linear_combination hw1
    · rw [div_eq_mul_inv]; linear_combination hw1
  rw [hsum, minEigenvalue_diag2]

/-- Global adaptive strong convexity of `nonQuadPair` equals `1`. -/
theorem globalAdaptiveStrongConvex_nonQuadPair :
    globalAdaptiveStrongConvex nonQuadPair = 1 := by
  have hge1 : ∀ x : EuclideanSpace ℝ (Fin 2), 1 ≤ pointMaxMinEigenvalue nonQuadPair x := fun x ↦ by
    obtain ⟨wOpt, hwOpt, hwOpt_max⟩ := exists_isMaxOn_isProbDist_minEigenvalue
      (fun i ↦ (nonQuadPair_contDiff i).of_le (by norm_num)) x
    rw [pointMaxMinEigenvalue_eq_minEigenvalue hwOpt hwOpt_max,
      nonQuadPair_weightedHessian_minEigenvalue x hwOpt]
    have h0 : 0 ≤ wOpt 0 / (1 + (x 0) ^ 2) := div_nonneg (hwOpt.1 0) (by positivity)
    have h1 : 0 ≤ wOpt 1 / (1 + (x 1) ^ 2) := div_nonneg (hwOpt.1 1) (by positivity)
    exact le_min (by linarith) (by linarith)
  have hle1 : globalAdaptiveStrongConvex nonQuadPair ≤ 1 := by
    have h_bdd : BddBelow (Set.range (pointMaxMinEigenvalue nonQuadPair)) :=
      ⟨1, by rintro _ ⟨x, rfl⟩; exact hge1 x⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set t : ℝ := Real.sqrt (1 / ε)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t]
    obtain ⟨wOpt, hwOpt, hwOpt_max⟩ := exists_isMaxOn_isProbDist_minEigenvalue
      (fun i ↦ (nonQuadPair_contDiff i).of_le (by norm_num)) x
    have hpt : pointMaxMinEigenvalue nonQuadPair x ≤ 1 + ε := by
      rw [pointMaxMinEigenvalue_eq_minEigenvalue hwOpt hwOpt_max,
        nonQuadPair_weightedHessian_minEigenvalue x hwOpt]
      have h1t : 1 / ε ≤ 1 + (x 0) ^ 2 := by
        simp only [x, Matrix.cons_val_zero, t, Real.sq_sqrt (by positivity : 0 ≤ 1 / ε)]; linarith
      have hw0_le : wOpt 0 ≤ 1 := by
        have hw1 : wOpt 0 + wOpt 1 = 1 := by simpa [Fin.sum_univ_two] using hwOpt.2
        linarith [hwOpt.1 1]
      have hdiv : wOpt 0 / (1 + (x 0) ^ 2) ≤ ε := by
        calc wOpt 0 / (1 + (x 0) ^ 2) ≤ 1 / (1 / ε) :=
              div_le_div₀ zero_le_one hw0_le (by positivity) h1t
          _ = ε := one_div_one_div ε
      exact (min_le_left _ _).trans (by linarith)
    exact (csInf_le h_bdd ⟨x, rfl⟩).trans hpt
  exact le_antisymm hle1 (le_csInf ⟨_, 0, rfl⟩ (by rintro _ ⟨x, rfl⟩; exact hge1 x))

/-- Local strong convexity of `nonQuadPair` at `0` equals `3 / 2`, strictly exceeding `μ_G = 1`. -/
theorem localStrongConvex_nonQuadPair : localStrongConvex nonQuadPair 0 = 3 / 2 := by
  rw [localStrongConvex_eq_pointMaxMinEigenvalue]
  have hu : ProbabilityTheory.IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
    ⟨fun _ ↦ by norm_num, by simp⟩
  have hmax : IsMaxOn
      (fun u ↦ minEigenvalue (∑ i : Fin 2, u i • Optimization.hessianMat (nonQuadPair i) 0))
      { u | ProbabilityTheory.IsProbDist u } (fun _ ↦ 1 / 2) := fun u hu' ↦ by
    change minEigenvalue (∑ i : Fin 2, u i • Optimization.hessianMat (nonQuadPair i) 0) ≤
      minEigenvalue (∑ i : Fin 2, (1 / 2 : ℝ) • Optimization.hessianMat (nonQuadPair i) 0)
    rw [nonQuadPair_weightedHessian_minEigenvalue 0 hu',
      nonQuadPair_weightedHessian_minEigenvalue 0 hu]
    have hu1 : u 0 + u 1 = 1 := by simpa [Fin.sum_univ_two] using hu'.2
    simp only [PiLp.zero_apply, zero_pow two_ne_zero, add_zero, div_one]
    have hmin_le : min (1 + u 0) (1 + u 1) ≤ 3 / 2 := by
      linarith [min_le_left (1 + u 0) (1 + u 1), min_le_right (1 + u 0) (1 + u 1)]
    linarith [min_self (1 + (1 / 2 : ℝ))]
  rw [pointMaxMinEigenvalue_eq_minEigenvalue hu hmax,
    nonQuadPair_weightedHessian_minEigenvalue 0 hu]
  norm_num

/-- For every `ε > 0`, `0 ∈ epsApproxSolutionSet nonQuadPair ε` attains the global curvature
maximum `epsLocalStrongConvex nonQuadPair ε = 3 / 2`. -/
theorem epsLocalStrongConvex_nonQuadPair {ε : ℝ} (hε : 0 < ε) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ epsApproxSolutionSet nonQuadPair ε ∧
      epsLocalStrongConvex nonQuadPair ε = 3 / 2 := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ epsApproxSolutionSet nonQuadPair ε :=
    mem_epsApproxSolutionSet.mpr fun i ↦
      ⟨0, isCommonMinimizer_nonQuadPair i, by simpa using hε.le⟩
  have hle : ∀ x : EuclideanSpace ℝ (Fin 2), pointMaxMinEigenvalue nonQuadPair x ≤ 3 / 2 := by
    intro x
    obtain ⟨wOpt, hwOpt, hwOpt_max⟩ := exists_isMaxOn_isProbDist_minEigenvalue
      (fun i ↦ (nonQuadPair_contDiff i).of_le (by norm_num)) x
    rw [pointMaxMinEigenvalue_eq_minEigenvalue hwOpt hwOpt_max,
      nonQuadPair_weightedHessian_minEigenvalue x hwOpt]
    have hw1 : wOpt 0 + wOpt 1 = 1 := by simpa [Fin.sum_univ_two] using hwOpt.2
    have h0 : wOpt 0 / (1 + (x 0) ^ 2) ≤ wOpt 0 :=
      div_le_self (hwOpt.1 0) (by linarith [sq_nonneg (x 0)])
    have h1 : wOpt 1 / (1 + (x 1) ^ 2) ≤ wOpt 1 :=
      div_le_self (hwOpt.1 1) (by linarith [sq_nonneg (x 1)])
    linarith [min_le_left (1 + wOpt 0 / (1 + (x 0) ^ 2)) (1 + wOpt 1 / (1 + (x 1) ^ 2)),
      min_le_right (1 + wOpt 0 / (1 + (x 0) ^ 2)) (1 + wOpt 1 / (1 + (x 1) ^ 2))]
  refine ⟨h0_mem, le_antisymm (csSup_le ⟨_, 0, h0_mem, rfl⟩ (by rintro _ ⟨x, _, rfl⟩; exact hle x))
    ?_⟩
  rw [← localStrongConvex_nonQuadPair, localStrongConvex_eq_pointMaxMinEigenvalue]
  exact le_csSup ⟨3 / 2, by rintro _ ⟨x, _, rfl⟩; exact hle x⟩ ⟨0, h0_mem, rfl⟩

/-! ### 2. Joint non-vacuity instantiations of `CAMOO` and `PAMOO` convergence theorems -/

private lemma diagonal_camoo_weight (t : ℝ) :
    IsCamooWeight nonQuadPair (globalAdaptiveStrongConvex nonQuadPair / (8 * (2 : ℕ) * 2))
      (WithLp.toLp 2 ![t, t]) (fun _ ↦ 1 / 2) := by
  rw [globalAdaptiveStrongConvex_nonQuadPair, isCamooWeight_iff]
  have hwmin_nn : (0 : ℝ) ≤ 1 / (8 * (2 : ℕ) * 2) := by positivity
  refine ⟨⟨fun _ ↦ by norm_num, by simp⟩, fun u hu ↦ ?_⟩
  have hu_prob := InMinWeightSimplex.isProbDist hwmin_nn hu
  have hw_prob : ProbabilityTheory.IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
    ⟨fun _ ↦ by norm_num, by simp⟩
  change minEigenvalue (∑ i : Fin 2, u i • Optimization.hessianMat (nonQuadPair i) _) ≤
    minEigenvalue (∑ i : Fin 2, (1 / 2 : ℝ) • Optimization.hessianMat (nonQuadPair i) _)
  rw [nonQuadPair_weightedHessian_minEigenvalue _ hu_prob,
    nonQuadPair_weightedHessian_minEigenvalue _ hw_prob]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, min_self]
  have hu1 : u 0 + u 1 = 1 := by simpa [Fin.sum_univ_two] using hu_prob.2
  have hden : 0 < 1 + t ^ 2 := by positivity
  have havg : (1 + u 0 / (1 + t ^ 2)) + (1 + u 1 / (1 + t ^ 2)) =
      2 * (1 + (1 / 2 : ℝ) / (1 + t ^ 2)) := by
    field_simp [hden.ne']; linarith
  linarith [min_le_left (1 + u 0 / (1 + t ^ 2)) (1 + u 1 / (1 + t ^ 2)),
    min_le_right (1 + u 0 / (1 + t ^ 2)) (1 + u 1 / (1 + t ^ 2))]

private lemma diagonal_pamoo_weight (t : ℝ) :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t]
    let s : ℝ := if t = 0 then 0 else
      (Optimization.atanIntegral1D t + t ^ 2) / (Real.arctan t + 2 * t) ^ 2
    IsPamooWeight nonQuadPair 0 x (fun _ ↦ s) := by
  intro x s
  have hdiff : ∀ i : Fin 2, Differentiable ℝ (nonQuadPair i) :=
    fun i z ↦ ((nonQuadPair_hasLipschitzGrad i).hasFDerivAt z).differentiableAt
  have hval : ∀ i : Fin 2, nonQuadPair i x - nonQuadPair i 0 =
      Optimization.atanIntegral1D t + t ^ 2 :=
    Fin.forall_fin_two.mpr ⟨by simp [x]; ring, by simp [x]; ring⟩
  have hval_nn : 0 ≤ Optimization.atanIntegral1D t + t ^ 2 := by
    have hmin0 : nonQuadPair 0 0 ≤ nonQuadPair 0 x := isCommonMinimizer_nonQuadPair 0 (mem_univ x)
    linarith [hval 0]
  have hs_nn : 0 ≤ s := by dsimp [s]; split_ifs <;> positivity
  rw [isPamooWeight_iff]
  refine ⟨fun _ ↦ hs_nn, fun u _ ↦ ?_⟩
  change pamooObj nonQuadPair 0 x u ≤ pamooObj nonQuadPair 0 x (fun _ ↦ s)
  have hquad : ∀ v : Fin 2 → ℝ, pamooObj nonQuadPair 0 x v =
      2 * (v 0 + v 1) * (Optimization.atanIntegral1D t + t ^ 2) -
        ((1 / 2) * (Real.arctan t + 2 * t) ^ 2 * (v 0 + v 1) ^ 2 +
          (1 / 2) * (Real.arctan t) ^ 2 * (v 0 - v 1) ^ 2) := fun v ↦ by
    rw [pamooObj_apply, weightedObjective_apply, weightedObjective_apply, gradient_weightedObjective
      hdiff, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, (nonQuadPair_gradient x).1,
      (nonQuadPair_gradient x).2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hlin : (v 0 * nonQuadPair 0 x + v 1 * nonQuadPair 1 x) -
        (v 0 * nonQuadPair 0 0 + v 1 * nonQuadPair 1 0) =
        (v 0 + v 1) * (Optimization.atanIntegral1D t + t ^ 2) := by
      calc (v 0 * nonQuadPair 0 x + v 1 * nonQuadPair 1 x) -
            (v 0 * nonQuadPair 0 0 + v 1 * nonQuadPair 1 0)
          = v 0 * (nonQuadPair 0 x - nonQuadPair 0 0) +
              v 1 * (nonQuadPair 1 x - nonQuadPair 1 0) := by ring
        _ = (v 0 + v 1) * (Optimization.atanIntegral1D t + t ^ 2) := by
            rw [hval 0, hval 1]; ring
    rw [hlin]
    simp only [x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hquad u, hquad (fun _ ↦ s)]
  by_cases ht : t = 0
  · subst ht; simp [s, Real.arctan_zero]
  · have hden_ne : Real.arctan t + 2 * t ≠ 0 := by
      rcases lt_or_gt_of_ne ht with hneg | hpos
      · have : Real.arctan t < 0 := by simpa using Real.arctan_strictMono hneg
        linarith
      · have : 0 < Real.arctan t := by simpa using Real.arctan_strictMono hpos
        linarith
    have hs_eq : s = (Optimization.atanIntegral1D t + t ^ 2) / (Real.arctan t + 2 * t) ^ 2 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h ht
    have hcomp : 2 * (s + s) * (Optimization.atanIntegral1D t + t ^ 2) -
        ((1 / 2) * (Real.arctan t + 2 * t) ^ 2 * (s + s) ^ 2 +
          (1 / 2) * (Real.arctan t) ^ 2 * (s - s) ^ 2) -
        (2 * (u 0 + u 1) * (Optimization.atanIntegral1D t + t ^ 2) -
          ((1 / 2) * (Real.arctan t + 2 * t) ^ 2 * (u 0 + u 1) ^ 2 +
            (1 / 2) * (Real.arctan t) ^ 2 * (u 0 - u 1) ^ 2)) =
        (1 / 2) * ((Real.arctan t + 2 * t) * (u 0 + u 1) -
          2 * (Optimization.atanIntegral1D t + t ^ 2) / (Real.arctan t + 2 * t)) ^ 2 +
        (1 / 2) * (Real.arctan t) ^ 2 * (u 0 - u 1) ^ 2 := by
      rw [hs_eq]; field_simp [hden_ne]; ring
    linarith [show 0 ≤ (1 / 2 : ℝ) * ((Real.arctan t + 2 * t) * (u 0 + u 1) -
          2 * (Optimization.atanIntegral1D t + t ^ 2) / (Real.arctan t + 2 * t)) ^ 2 +
        (1 / 2) * (Real.arctan t) ^ 2 * (u 0 - u 1) ^ 2 by positivity]

/-- Joint non-vacuity witness for `CAMOO`: starting from `x_0 = (1, 1) ≠ 0` on the non-quadratic
two-objective family `nonQuadPair` (`m = 2`, `n = 2`, `β = 2`, `Mf = 1`, `μ_G = 1`,
`ε = 1 / 4 ^ 9`), an explicit `CAMOO` trajectory satisfies every hypothesis of
`exact_amoo_convergence` and `epsilon_camoo_convergence`. -/
theorem nonQuadPair_camoo_joint_witness :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (w : ℕ → Fin 2 → ℝ),
      x 0 ≠ 0 ∧
      (∀ k, IsCamooWeight nonQuadPair
        (globalAdaptiveStrongConvex nonQuadPair / (8 * (2 : ℕ) * 2)) (x k) (w k)) ∧
      (∀ k, x (k + 1) = weightedGDStep nonQuadPair (1 / (2 * 2)) (w k) (x k)) ∧
      (∀ k, let k₀ := Int.toNat ⌈16 * (2 : ℝ) *
          (‖x 0 - 0‖ * (3 * Real.sqrt (2 : ℕ) * 2 * 1) - Real.sqrt 1) /
          (3 * (1 : ℝ) ^ ((3 : ℝ) / 2))⌉
        if k₀ ≤ k then
          ‖x k - 0‖ ≤ ‖x k₀ - 0‖ * (1 - 3 * 1 / (8 * 2)) ^ (((k - k₀ : ℕ) : ℝ) / 2)
        else
          ‖x k - 0‖ ≤ ‖x 0 - 0‖ - k * ((1 : ℝ) ^ ((3 : ℝ) / 2) / (16 * 2 ^ 2 * Real.sqrt 2 * 1))) ∧
      (∀ k, let ε : ℝ := 1 / 4 ^ 9
        let k₀ := Int.toNat ⌈64 * (2 : ℝ) *
          (3 * Real.sqrt (2 : ℕ) * 2 * 1 * ‖x 0 - 0‖ / Real.sqrt 1 - 1) / (3 * 1)⌉
        if k₀ ≤ k then
          ‖x k - 0‖ ≤ ‖x k₀ - 0‖ * (1 - 3 * 1 / (8 * 2)) ^ (((k - k₀ : ℕ) : ℝ) / 2) +
            Real.sqrt (8 / (3 * 1) * ε)
        else
          ‖x k - 0‖ ≤ ‖x 0 - 0‖ - k * ((1 : ℝ) ^ ((3 : ℝ) / 2) / (4 ^ 3 * 2 ^ 2 * Real.sqrt 2 * 1)))
    := by
  let t : ℕ → ℝ := Nat.rec 1 fun _ s ↦ s - (1 / 8 : ℝ) * (Real.arctan s + 2 * s)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![t k, t k]
  let w : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hdiff : ∀ i : Fin 2, Differentiable ℝ (nonQuadPair i) :=
    fun i z ↦ ((nonQuadPair_hasLipschitzGrad i).hasFDerivAt z).differentiableAt
  have hx0 : x 0 ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [x, t] at this
  have hw : ∀ k, IsCamooWeight nonQuadPair
      (globalAdaptiveStrongConvex nonQuadPair / (8 * (2 : ℕ) * 2)) (x k) (w k) :=
    fun k ↦ diagonal_camoo_weight (t k)
  have hx : ∀ k, x (k + 1) = weightedGDStep nonQuadPair (1 / (2 * 2)) (w k) (x k) := fun k ↦ by
    rw [weightedGDStep_apply, gradient_weightedObjective hdiff, Fin.sum_univ_two,
      (nonQuadPair_gradient (x k)).1, (nonQuadPair_gradient (x k)).2]
    ext j; fin_cases j <;> simp [x, t, w] <;> ring
  have hμG : 0 < globalAdaptiveStrongConvex nonQuadPair := by
    rw [globalAdaptiveStrongConvex_nonQuadPair]; exact zero_lt_one
  have hexact : ∀ k, _ := fun k ↦ by
    simpa only [globalAdaptiveStrongConvex_nonQuadPair] using
      exact_amoo_convergence (β := 2) (Mf := 1) two_pos zero_lt_one nonQuadPair_hasLipschitzGrad
        nonQuadPair_isSelfConcordant isCommonMinimizer_nonQuadPair hμG hw hx k
  have hε_pos : (0 : ℝ) < 1 / 4 ^ 9 := by norm_num
  have hε_le : (1 / 4 ^ 9 : ℝ) ≤
      globalAdaptiveStrongConvex nonQuadPair ^ 3 / (4 ^ 6 * (2 : ℕ) * 2 ^ 3 * 1 ^ 2) := by
    rw [globalAdaptiveStrongConvex_nonQuadPair]; norm_num
  have heps : ∀ k, _ := fun k ↦ by
    simpa only [globalAdaptiveStrongConvex_nonQuadPair] using
      epsilon_camoo_convergence (β := 2) (Mf := 1) (ε := 1 / 4 ^ 9) two_pos zero_lt_one
        nonQuadPair_hasLipschitzGrad nonQuadPair_isSelfConcordant hμG hε_pos hε_le
        (epsLocalStrongConvex_nonQuadPair hε_pos).1 hw hx k
  exact ⟨x, w, hx0, hw, hx, hexact, heps⟩

/-- Joint non-vacuity witness for `PAMOO`: starting from `x_0 = (1, 1) ≠ 0` on the non-quadratic
two-objective family `nonQuadPair` (`m = 2`, `n = 2`, `β = 2`, `Mf = 1`, `μ_L = μ_L^ε = 3 / 2`,
`ε = 1 / 4 ^ 10`), an explicit `PAMOO` trajectory satisfies every hypothesis of
`exact_pamoo_convergence`, `epsilon_pamoo_convergence`, and
`epsilon_pamoo_convergence_of_half_le`. -/
theorem nonQuadPair_pamoo_joint_witness :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (w : ℕ → Fin 2 → ℝ),
      x 0 ≠ 0 ∧
      (∀ k, IsPamooWeight nonQuadPair 0 (x k) (w k)) ∧
      (∀ k, x (k + 1) = weightedGDStep nonQuadPair 1 (w k) (x k)) ∧
      (∀ k, let μL : ℝ := 3 / 2
        let k₀ := Int.toNat ⌈64 * (2 : ℝ) *
          (‖x 0 - 0‖ * (3 * Real.sqrt (2 : ℕ) * 2 * 1) - Real.sqrt μL) /
          (3 * μL ^ ((3 : ℝ) / 2))⌉
        if k₀ ≤ k then
          ‖x k - 0‖ ≤ ‖x k₀ - 0‖ * (1 - 3 * μL / (32 * 2)) ^ (((k - k₀ : ℕ) : ℝ) / 2)
        else
          ‖x k - 0‖ ≤ ‖x 0 - 0‖ - k * (μL ^ ((3 : ℝ) / 2) / (64 * 2 ^ 2 * Real.sqrt 2 * 1))) ∧
      (∀ k, let ε : ℝ := 1 / 4 ^ 10
        let μL : ℝ := 3 / 2
        let k₀ := Int.toNat ⌈4 ^ 4 * (2 : ℝ) *
          (‖x 0 - 0‖ * (3 * Real.sqrt (2 : ℕ) * 2 * 1 / Real.sqrt μL) - 1) / (3 * μL)⌉
        if k₀ ≤ k then
          ‖x k - 0‖ ≤ ‖x k₀ - 0‖ * (1 - 3 * μL / (32 * 2)) ^ (((k - k₀ : ℕ) : ℝ) / 2) +
            Real.sqrt (16 * ε / (3 * μL) +
              16 * Real.sqrt (2 * ε / 2) / (9 * Real.sqrt (μL * 2) * 1))
        else
          ‖x k - 0‖ ≤ ‖x 0 - 0‖ - k * (μL ^ ((3 : ℝ) / 2) / (256 * 2 ^ 2 * Real.sqrt 2 * 1))) ∧
      (∀ k, let ε : ℝ := 1 / 4 ^ 10
        let μL : ℝ := 3 / 2
        let k₀ := Int.toNat ⌈4 ^ 4 * (2 : ℝ) *
          (‖x 0 - 0‖ * (3 * Real.sqrt (2 : ℕ) * 2 * 1 / Real.sqrt μL) - 1) / (3 * μL)⌉
        if k₀ ≤ k then
          ‖x k - 0‖ ≤ ‖x k₀ - 0‖ * (1 - 3 * μL / (32 * 2)) ^ (((k - k₀ : ℕ) : ℝ) / 2) +
            Real.sqrt (16 * ε / (3 * μL) +
              32 * Real.sqrt (2 * 2 * ε) / (9 * Real.sqrt (μL * 2) * 1))
        else
          ‖x k - 0‖ ≤ ‖x 0 - 0‖ - k * (μL ^ ((3 : ℝ) / 2) / (256 * 2 ^ 2 * Real.sqrt 2 * 1))) := by
  let stepScalar : ℝ → ℝ := fun r ↦
    if r = 0 then 0 else (Optimization.atanIntegral1D r + r ^ 2) / (Real.arctan r + 2 * r) ^ 2
  let t : ℕ → ℝ := Nat.rec 1 fun _ r ↦ r - stepScalar r * (Real.arctan r + 2 * r)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![t k, t k]
  let w : ℕ → Fin 2 → ℝ := fun k _ ↦ stepScalar (t k)
  have hdiff : ∀ i : Fin 2, Differentiable ℝ (nonQuadPair i) :=
    fun i z ↦ ((nonQuadPair_hasLipschitzGrad i).hasFDerivAt z).differentiableAt
  have hx0 : x 0 ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [x, t] at this
  have hw : ∀ k, IsPamooWeight nonQuadPair 0 (x k) (w k) := fun k ↦ diagonal_pamoo_weight (t k)
  have hx : ∀ k, x (k + 1) = weightedGDStep nonQuadPair 1 (w k) (x k) := fun k ↦ by
    rw [weightedGDStep_apply, one_smul, gradient_weightedObjective hdiff, Fin.sum_univ_two,
      (nonQuadPair_gradient (x k)).1, (nonQuadPair_gradient (x k)).2]
    ext j; fin_cases j <;> simp [x, t, w] <;> ring
  have hμL : 0 < localStrongConvex nonQuadPair 0 := by
    rw [localStrongConvex_nonQuadPair]; norm_num
  have hexact : ∀ k, _ := fun k ↦ by
    simpa only [localStrongConvex_nonQuadPair] using
      exact_pamoo_convergence (β := 2) (Mf := 1) two_pos zero_lt_one nonQuadPair_hasLipschitzGrad
        nonQuadPair_isSelfConcordant isCommonMinimizer_nonQuadPair hμL hw hx k
  have hε_pos : (0 : ℝ) < 1 / 4 ^ 10 := by norm_num
  have hε_curv := epsLocalStrongConvex_nonQuadPair hε_pos
  have hμL_eps : 0 < epsLocalStrongConvex nonQuadPair (1 / 4 ^ 10) := by
    rw [hε_curv.2]; norm_num
  have hpt_max : pointMaxMinEigenvalue nonQuadPair 0 =
      epsLocalStrongConvex nonQuadPair (1 / 4 ^ 10) := by
    rw [← localStrongConvex_eq_pointMaxMinEigenvalue, localStrongConvex_nonQuadPair, hε_curv.2]
  have hε_le : (1 / 4 ^ 10 : ℝ) ≤ min ((2 : ℝ) / 8) (1 / (2 * 2)) *
      epsLocalStrongConvex nonQuadPair (1 / 4 ^ 10) ^ 3 / (4 ^ 4 * 2 ^ 4 * (2 : ℕ) * 1 ^ 2) := by
    rw [hε_curv.2]; norm_num
  have heps : ∀ k, _ := fun k ↦ by
    simpa only [hε_curv.2] using
      epsilon_pamoo_convergence (β := 2) (Mf := 1) (ε := 1 / 4 ^ 10) two_pos zero_lt_one
        nonQuadPair_hasLipschitzGrad nonQuadPair_isSelfConcordant hε_pos hε_curv.1 hpt_max hμL_eps
        hε_le hw hx k
  have heps_half : ∀ k, _ := fun k ↦ by
    simpa only [hε_curv.2] using
      epsilon_pamoo_convergence_of_half_le (β := 2) (Mf := 1) (ε := 1 / 4 ^ 10) two_pos
        (by norm_num) zero_lt_one nonQuadPair_hasLipschitzGrad nonQuadPair_isSelfConcordant hε_pos
        hε_curv.1 hpt_max hμL_eps hε_le hw hx k
  exact ⟨x, w, hx0, hw, hx, hexact, heps, heps_half⟩

end Papers.arxiv_2502_14096
