module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arieh Iserles,
   "On semi-separability and differentiation matrices", arXiv:2512.07365,
   https://arxiv.org/abs/2512.07365 (2025-12-08). Original paper copyright (c) 2025
   Arieh Iserles, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import Papers.arxiv_2512_07365.WFunctions

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

/-!
# Jacobi W-Functions, Hilbert Basis, and Differentiation Matrices

Formalizes the Jacobi W-functions and pre-W-functions on `(-1, 1)`, their `L²(-1, 1)` Hilbert-basis
completeness via the weighted-to-unweighted `L²` isometry, the orthonormalization constants `κ_n`,
and the skew-symmetric differentiation matrix `𝒟` and pre-differentiation matrix `𝒟̃` from
Sections 1.1, 1.2, and 2 of Arieh Iserles, *On semi-separability and differentiation matrices*
(`arXiv:2512.07365v1`).

## Main declarations

* `Papers.arxiv_2512_07365.jacobiWFunction`, `Papers.arxiv_2512_07365.jacobiWFunction_def`,
  `Papers.arxiv_2512_07365.jacobiPreWFunction`,
  `Papers.arxiv_2512_07365.jacobiPreWFunction_def`,
  `Papers.arxiv_2512_07365.jacobiWFunction_eq_rpow`,
  `Papers.arxiv_2512_07365.jacobiPreWFunction_eq_rpow`,
  `Papers.arxiv_2512_07365.jacobiWFunction_eq_rpow_of_mem_Ioo`,
  `Papers.arxiv_2512_07365.jacobiPreWFunction_eq_rpow_of_mem_Ioo`,
  `Papers.arxiv_2512_07365.jacobiWFunction_eval_neg_one`,
  `Papers.arxiv_2512_07365.jacobiWFunction_eval_one`,
  `Papers.arxiv_2512_07365.jacobiPreWFunction_eval_neg_one`,
  `Papers.arxiv_2512_07365.jacobiPreWFunction_eval_one`,
  `Papers.arxiv_2512_07365.jacobiWFunction_eq_mul_jacobiPreWFunction`,
  `Papers.arxiv_2512_07365.diffMatrixOn_jacobiWFunction_eq_mul`,
  `Papers.arxiv_2512_07365.integral_jacobiWFunction_mul_jacobiWFunction`,
  `Papers.arxiv_2512_07365.deriv_jacobiWeight`,
  `Papers.arxiv_2512_07365.intervalIntegrable_deriv_jacobiWeight`,
  `Papers.arxiv_2512_07365.diffMatrixOn_jacobiPreWFunction_symm`,
  `Papers.arxiv_2512_07365.diffMatrixOn_jacobiPreWFunction_eq`,
  `Papers.arxiv_2512_07365.diffMatrixOn_jacobiWFunction_symm`,
  `Papers.arxiv_2512_07365.diffMatrixOn_jacobiWFunction_eq`: Jacobi W-functions and
  pre-W-functions on `(-1, 1)`, fractional-power forms, zero Dirichlet boundary values, and
  half-weight-derivative integral representations for `0 < α` and `0 < β`.
* `Papers.arxiv_2512_07365.jacobiWeightL2Isometry`,
  `Papers.arxiv_2512_07365.coeFn_jacobiWeightL2Isometry`,
  `Papers.arxiv_2512_07365.coeFn_jacobiWeightL2Isometry_symm`,
  `Papers.arxiv_2512_07365.jacobiWHilbertBasis`,
  `Papers.arxiv_2512_07365.coeFn_jacobiWHilbertBasis`,
  `Papers.arxiv_2512_07365.canonicalSpectralMap_jacobiWHilbertBasis_apply`: the unweighted
  `L²(-1, 1)` Hilbert basis of Jacobi W-functions and its spectral-coefficient integral formula for
  all `-1 < α` and `-1 < β`.
* `Papers.arxiv_2512_07365.jacobiKappa`, `Papers.arxiv_2512_07365.jacobiKappa_def`,
  `Papers.arxiv_2512_07365.jacobiKappa_pos`, `Papers.arxiv_2512_07365.jacobiKappa_ne_zero`,
  `Papers.arxiv_2512_07365.jacobiKappa_eq_gamma`,
  `Papers.arxiv_2512_07365.jacobiKappa_eq_gamma_of_pos`,
  `Papers.arxiv_2512_07365.integral_jacobiWeight_mul_jacobiPoly_eq_inv_jacobiKappa_sq`,
  `Papers.arxiv_2512_07365.orthonormalJacobiPoly_eq_jacobiKappa_mul`,
  `Papers.arxiv_2512_07365.jacobiWFunction_eq_jacobiKappa_mul`,
  `Papers.arxiv_2512_07365.jacobiPreDiffMatrix`,
  `Papers.arxiv_2512_07365.jacobiPreDiffMatrix_def`,
  `Papers.arxiv_2512_07365.jacobiPreDiffMatrix_apply`,
  `Papers.arxiv_2512_07365.jacobiPreDiffMatrix_symm`,
  `Papers.arxiv_2512_07365.jacobiPreDiffMatrix_diag`,
  `Papers.arxiv_2512_07365.jacobiPreDiffMatrix_transpose`,
  `Papers.arxiv_2512_07365.jacobiDiffMatrix`, `Papers.arxiv_2512_07365.jacobiDiffMatrix_def`,
  `Papers.arxiv_2512_07365.jacobiDiffMatrix_apply`,
  `Papers.arxiv_2512_07365.jacobiDiffMatrix_symm`,
  `Papers.arxiv_2512_07365.jacobiDiffMatrix_diag`,
  `Papers.arxiv_2512_07365.jacobiDiffMatrix_transpose`,
  `Papers.arxiv_2512_07365.jacobiDiffMatrix_eq_jacobiKappa_mul`: orthonormalization constants
  `κ_n`, Gamma closed form (with the `n!` factor), and the Jacobi pre-differentiation and
  differentiation matrices `𝒟̃` and `𝒟`.
* `Papers.arxiv_2512_07365.memLp_deriv_jacobiWFunction`,
  `Papers.arxiv_2512_07365.jacobiWFunctionDerivLp`,
  `Papers.arxiv_2512_07365.coeFn_jacobiWFunctionDerivLp`,
  `Papers.arxiv_2512_07365.canonicalSpectralMap_jacobiWFunctionDerivLp_apply`,
  `Papers.arxiv_2512_07365.hasSum_jacobiDiffMatrix_smul_jacobiWHilbertBasis`,
  `Papers.arxiv_2512_07365.summable_jacobiDiffMatrix_mul_row`,
  `Papers.arxiv_2512_07365.tsum_jacobiDiffMatrix_mul_eq_neg_inner`,
  `Papers.arxiv_2512_07365.tsum_jacobiDiffMatrix_sq_eq_norm_sq`: `L²(-1, 1)` membership and
  representative of `deriv (jacobiWFunction α β m)`, Hilbert-basis derivative expansion, and
  Parseval inner-product and squared-norm identities for `1 < α` and `1 < β`.

## Source correspondence

* `SemiSeparability_paper.tex` (`arXiv:2512.07365v1`, Section 2,
  lines 146–189 and 203–208):
  - Lines 146–156: `jacobiKappa` through
    `jacobiWFunction_eq_jacobiKappa_mul`.
  - Lines 168–189 and lines 203–208:
    `jacobiWFunction` through `jacobiDiffMatrix_eq_jacobiKappa_mul`.

## Formalization Notes

* `Eq. (2.2)` (line 154) omits `n!` in the numerator inside the square root; repaired in
  `jacobiKappa_eq_gamma` and `jacobiKappa_eq_gamma_of_pos`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_07365

open MeasureTheory Polynomial Set
open scoped Matrix Nat

section JacobiWFunction

private lemma sqrt_rpow_eq_rpow_div_two_of_nonneg {u γ : ℝ} (hu : 0 ≤ u) (hγ : 0 ≤ γ) :
    Real.sqrt (u ^ γ) = u ^ (γ / 2) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · simp
    · rw [Real.zero_rpow hγ_pos.ne', Real.zero_rpow (half_pos hγ_pos).ne', Real.sqrt_zero]
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu_pos.le]
    congr 1; ring

private lemma sqrt_jacobiWeight_eq_rpow_of_mem_Icc {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Real.sqrt (jacobiWeight α β x) = (1 - x) ^ (α / 2) * (1 + x) ^ (β / 2) := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hx1 : 0 ≤ 1 + x := by linarith [hx.1]
  rw [jacobiWeight_def, Real.sqrt_mul (Real.rpow_nonneg h1x α),
    sqrt_rpow_eq_rpow_div_two_of_nonneg h1x hα,
    sqrt_rpow_eq_rpow_div_two_of_nonneg hx1 hβ]

private lemma sqrt_jacobiWeight_eq_rpow_of_mem_Ioo (α β : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Real.sqrt (jacobiWeight α β x) = (1 - x) ^ (α / 2) * (1 + x) ^ (β / 2) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  rw [jacobiWeight_def, Real.sqrt_mul (Real.rpow_pos_of_pos h1x α).le,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h1x.le, ← Real.rpow_mul hx1.le]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- The `n`-th Jacobi W-function
`φ_n^{(α, β)}(x) = √(w_{α, β}(x)) * p_n^{(α, β)}(x)` built from the Jacobi weight and orthonormal
Jacobi polynomials. -/
@[nolint defsWithUnderscore]
def jacobiWFunction (α β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  wFunction (jacobiWeight α β) (orthonormalJacobiPoly α β) n x

/-- Definitional expansion of `jacobiWFunction` in terms of `wFunction`. -/
theorem jacobiWFunction_def (α β : ℝ) (n : ℕ) (x : ℝ) :
    jacobiWFunction α β n x = wFunction (jacobiWeight α β) (orthonormalJacobiPoly α β) n x :=
  (rfl)

/-- The `n`-th Jacobi pre-W-function
`φ̃_n^{(α, β)}(x) = √(w_{α, β}(x)) * P_n^{(α, β)}(x)` built from the Jacobi weight and classical
Jacobi polynomials. -/
@[nolint defsWithUnderscore]
def jacobiPreWFunction (α β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  wFunction (jacobiWeight α β) (jacobiPoly ℝ α β) n x

/-- Definitional expansion of `jacobiPreWFunction` in terms of `wFunction`. -/
theorem jacobiPreWFunction_def (α β : ℝ) (n : ℕ) (x : ℝ) :
    jacobiPreWFunction α β n x = wFunction (jacobiWeight α β) (jacobiPoly ℝ α β) n x :=
  (rfl)

/-- Fractional-power form `φ_n(x) = (1 - x)^(α / 2) * (1 + x)^(β / 2) * p_n^{(α, β)}(x)` of
`jacobiWFunction` on `[-1, 1]` for `0 ≤ α` and `0 ≤ β`. -/
theorem jacobiWFunction_eq_rpow {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    jacobiWFunction α β n x =
      (1 - x) ^ (α / 2) * (1 + x) ^ (β / 2) * (orthonormalJacobiPoly α β n).eval x := by
  rw [jacobiWFunction_def, wFunction_apply, sqrt_jacobiWeight_eq_rpow_of_mem_Icc hα hβ hx]

/-- Fractional-power form `φ̃_n(x) = (1 - x)^(α / 2) * (1 + x)^(β / 2) * P_n^{(α, β)}(x)` of
`jacobiPreWFunction` on `[-1, 1]` for `0 ≤ α` and `0 ≤ β`. -/
theorem jacobiPreWFunction_eq_rpow {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    jacobiPreWFunction α β n x =
      (1 - x) ^ (α / 2) * (1 + x) ^ (β / 2) * (jacobiPoly ℝ α β n).eval x := by
  rw [jacobiPreWFunction_def, wFunction_apply, sqrt_jacobiWeight_eq_rpow_of_mem_Icc hα hβ hx]

/-- Fractional-power form of `jacobiWFunction` on the open interval `(-1, 1)`, valid for all real
parameters `α, β : ℝ`. -/
theorem jacobiWFunction_eq_rpow_of_mem_Ioo (α β : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    jacobiWFunction α β n x =
      (1 - x) ^ (α / 2) * (1 + x) ^ (β / 2) * (orthonormalJacobiPoly α β n).eval x := by
  rw [jacobiWFunction_def, wFunction_apply, sqrt_jacobiWeight_eq_rpow_of_mem_Ioo α β hx]

/-- Fractional-power form of `jacobiPreWFunction` on the open interval `(-1, 1)`, valid for all
real parameters `α, β : ℝ`. -/
theorem jacobiPreWFunction_eq_rpow_of_mem_Ioo (α β : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    jacobiPreWFunction α β n x =
      (1 - x) ^ (α / 2) * (1 + x) ^ (β / 2) * (jacobiPoly ℝ α β n).eval x := by
  rw [jacobiPreWFunction_def, wFunction_apply, sqrt_jacobiWeight_eq_rpow_of_mem_Ioo α β hx]

private lemma jacobiWeight_eval_neg_one (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    jacobiWeight α β (-1) = 0 := by
  rw [jacobiWeight_def, add_neg_cancel, Real.zero_rpow hβ.ne', mul_zero]

private lemma jacobiWeight_eval_one {α : ℝ} (hα : 0 < α) (β : ℝ) :
    jacobiWeight α β 1 = 0 := by
  rw [jacobiWeight_def, sub_self, Real.zero_rpow hα.ne', zero_mul]

/-- Left-endpoint zero Dirichlet boundary value `jacobiWFunction α β n (-1) = 0` for `0 < β`. -/
theorem jacobiWFunction_eval_neg_one {α β : ℝ} (hβ : 0 < β) (n : ℕ) :
    jacobiWFunction α β n (-1) = 0 :=
  wFunction_eq_zero_of_eq_zero _ n (jacobiWeight_eval_neg_one α hβ)

/-- Right-endpoint zero Dirichlet boundary value `jacobiWFunction α β n 1 = 0` for `0 < α`. -/
theorem jacobiWFunction_eval_one {α β : ℝ} (hα : 0 < α) (n : ℕ) :
    jacobiWFunction α β n 1 = 0 :=
  wFunction_eq_zero_of_eq_zero _ n (jacobiWeight_eval_one hα β)

/-- Left-endpoint zero Dirichlet boundary value `jacobiPreWFunction α β n (-1) = 0` for
`0 < β`. -/
theorem jacobiPreWFunction_eval_neg_one {α β : ℝ} (hβ : 0 < β) (n : ℕ) :
    jacobiPreWFunction α β n (-1) = 0 :=
  wFunction_eq_zero_of_eq_zero _ n (jacobiWeight_eval_neg_one α hβ)

/-- Right-endpoint zero Dirichlet boundary value `jacobiPreWFunction α β n 1 = 0` for `0 < α`. -/
theorem jacobiPreWFunction_eval_one {α β : ℝ} (hα : 0 < α) (n : ℕ) :
    jacobiPreWFunction α β n 1 = 0 :=
  wFunction_eq_zero_of_eq_zero _ n (jacobiWeight_eval_one hα β)

/-- Pointwise normalization identity `φ_n = κ_n * φ̃_n` relating `jacobiWFunction` to
`jacobiPreWFunction`, where `κ_n = (√(jacobiNormSq α β n))⁻¹`. -/
theorem jacobiWFunction_eq_mul_jacobiPreWFunction (α β : ℝ) (n : ℕ) (x : ℝ) :
    jacobiWFunction α β n x =
      (Real.sqrt (jacobiNormSq α β n))⁻¹ * jacobiPreWFunction α β n x := by
  rw [jacobiWFunction_def, jacobiPreWFunction_def, wFunction_apply, wFunction_apply,
    orthonormalJacobiPoly_def, eval_mul, eval_C]
  ring

/-- Matrix rescaling identity `𝒟_{m, n} = κ_m * κ_n * 𝒟̃_{m, n}` relating the differentiation
matrix of `jacobiWFunction` to the pre-differentiation matrix of `jacobiPreWFunction`. -/
theorem diffMatrixOn_jacobiWFunction_eq_mul (α β : ℝ) (m n : ℕ) :
    diffMatrixOn (-1) 1 (jacobiWFunction α β) m n =
      (Real.sqrt (jacobiNormSq α β m))⁻¹ * (Real.sqrt (jacobiNormSq α β n))⁻¹ *
        diffMatrixOn (-1) 1 (jacobiPreWFunction α β) m n := by
  simp only [diffMatrixOn_apply]
  have hφm : jacobiWFunction α β m =
      fun x ↦ (Real.sqrt (jacobiNormSq α β m))⁻¹ * jacobiPreWFunction α β m x := by
    ext x; exact jacobiWFunction_eq_mul_jacobiPreWFunction α β m x
  rw [hφm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [deriv_const_mul_field, jacobiWFunction_eq_mul_jacobiPreWFunction α β n x]
  ring

/-- Unweighted `L²(-1, 1)` orthonormality of `jacobiWFunction α β` for `-1 < α` and `-1 < β`. -/
theorem integral_jacobiWFunction_mul_jacobiWFunction {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (m n : ℕ) :
    (∫ x in (-1 : ℝ)..1, jacobiWFunction α β m x * jacobiWFunction α β n x) =
      if m = n then 1 else 0 := by
  simp only [jacobiWFunction_def]
  exact integral_wFunction_mul_wFunction_of_orthonormal (by norm_num : (-1 : ℝ) ≤ 1)
    (fun x hx ↦ (jacobiWeight_pos α β hx).le)
    (integral_orthonormalJacobiPoly_mul_intervalIntegral hα hβ) m n

private lemma continuousOn_Icc_jacobiWeight {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ContinuousOn (jacobiWeight α β) (Icc (-1 : ℝ) 1) := by
  have hfun : jacobiWeight α β = fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β := by
    ext x; exact jacobiWeight_def α β x
  rw [hfun]
  exact ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hα).mul
    ((continuousOn_const.add continuousOn_id).rpow_const fun _ _ ↦ Or.inr hβ)

private lemma hasDerivAt_jacobiWeight (α β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (jacobiWeight α β)
      (-α * jacobiWeight (α - 1) β x + β * jacobiWeight α (β - 1) x) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ α) (-α * (1 - x) ^ (α - 1)) x := by
    have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := α)
      (Or.inl h1x.ne')
    exact h.congr_deriv (by dsimp only [Pi.sub_apply, id_eq]; ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ β) (β * (1 + x) ^ (β - 1)) x := by
    have h := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).rpow_const (p := β)
      (Or.inl hx1.ne')
    exact h.congr_deriv (by dsimp only [Pi.add_apply, id_eq]; ring)
  have hfun : jacobiWeight α β = fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ β := by
    ext t; exact jacobiWeight_def α β t
  rw [hfun]
  refine (hd1.mul hd2).congr_deriv ?_
  rw [jacobiWeight_def, jacobiWeight_def]
  ring

/-- Derivative identity `w'_{α, β}(x) = -α w_{α - 1, β}(x) + β w_{α, β - 1}(x)` for the Jacobi
weight on `(-1, 1)`. -/
theorem deriv_jacobiWeight (α β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    deriv (jacobiWeight α β) x =
      -α * jacobiWeight (α - 1) β x + β * jacobiWeight α (β - 1) x :=
  (hasDerivAt_jacobiWeight α β hx).deriv

/-- Interval integrability of `deriv (jacobiWeight α β)` on `[-1, 1]` for all `0 < α` and
`0 < β`. -/
theorem intervalIntegrable_deriv_jacobiWeight {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntervalIntegrable (deriv (jacobiWeight α β)) volume (-1) 1 := by
  have h1 : IntervalIntegrable (jacobiWeight (α - 1) β) volume (-1) 1 := by
    have h := intervalIntegrable_jacobiWeight_mul (by linarith : -1 < α - 1)
      (by linarith : -1 < β) (f := fun _ ↦ (1 : ℝ)) continuousOn_const
    exact h.congr fun x _ ↦ by rw [jacobiWeight_def, mul_one]
  have h2 : IntervalIntegrable (jacobiWeight α (β - 1)) volume (-1) 1 := by
    have h := intervalIntegrable_jacobiWeight_mul (by linarith : -1 < α)
      (by linarith : -1 < β - 1) (f := fun _ ↦ (1 : ℝ)) continuousOn_const
    exact h.congr fun x _ ↦ by rw [jacobiWeight_def, mul_one]
  refine ((h1.const_mul (-α)).add (h2.const_mul β)).congr_ae ?_
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (deriv_jacobiWeight α β hx).symm

/-- Entrywise skew-symmetry `𝒟̃_{m, n} + 𝒟̃_{n, m} = 0` of the Jacobi pre-differentiation matrix
for all `0 < α` and `0 < β`. -/
theorem diffMatrixOn_jacobiPreWFunction_symm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m n : ℕ) :
    diffMatrixOn (-1) 1 (jacobiPreWFunction α β) m n +
      diffMatrixOn (-1) 1 (jacobiPreWFunction α β) n m = 0 :=
  diffMatrixOn_wFunction_symm (by norm_num : (-1 : ℝ) < 1)
    (continuousOn_Icc_jacobiWeight hα.le hβ.le) (fun _ hx ↦ jacobiWeight_pos α β hx)
    (jacobiWeight_eval_neg_one α hβ) (jacobiWeight_eval_one hα β)
    (fun _ hx ↦ (hasDerivAt_jacobiWeight α β hx).differentiableAt)
    (intervalIntegrable_deriv_jacobiWeight hα hβ) (jacobiPoly ℝ α β) m n

/-- Half-weight-derivative integral formula for the Jacobi pre-differentiation matrix
`diffMatrixOn (-1) 1 (jacobiPreWFunction α β)` for all `0 < α` and `0 < β`. -/
theorem diffMatrixOn_jacobiPreWFunction_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m n : ℕ) :
    diffMatrixOn (-1) 1 (jacobiPreWFunction α β) m n =
      if m < n then
        (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1,
          deriv (jacobiWeight α β) x * (jacobiPoly ℝ α β m).eval x *
            (jacobiPoly ℝ α β n).eval x
      else if m = n then 0
      else
        -(1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1,
          deriv (jacobiWeight α β) x * (jacobiPoly ℝ α β m).eval x *
            (jacobiPoly ℝ α β n).eval x := by
  refine diffMatrixOn_wFunction_eq (by norm_num : (-1 : ℝ) < 1)
    (continuousOn_Icc_jacobiWeight hα.le hβ.le) (fun _ hx ↦ jacobiWeight_pos α β hx)
    (jacobiWeight_eval_neg_one α hβ) (jacobiWeight_eval_one hα β)
    (fun _ hx ↦ (hasDerivAt_jacobiWeight α β hx).differentiableAt)
    (intervalIntegrable_deriv_jacobiWeight hα hβ)
    (degree_jacobiPoly_le ℝ α β) (fun k Q hQ ↦ ?_) m n
  have h := integral_jacobiWeight_mul_poly_eq_zero (by linarith : -1 < α) (by linarith : -1 < β)
    k hQ
  rw [← h]
  exact intervalIntegral.integral_congr fun x _ ↦ by rw [jacobiWeight_def]

/-- Entrywise skew-symmetry `𝒟_{m, n} + 𝒟_{n, m} = 0` of the Jacobi W-function differentiation
matrix for all `0 < α` and `0 < β`. -/
theorem diffMatrixOn_jacobiWFunction_symm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m n : ℕ) :
    diffMatrixOn (-1) 1 (jacobiWFunction α β) m n +
      diffMatrixOn (-1) 1 (jacobiWFunction α β) n m = 0 :=
  diffMatrixOn_wFunction_symm (by norm_num : (-1 : ℝ) < 1)
    (continuousOn_Icc_jacobiWeight hα.le hβ.le) (fun _ hx ↦ jacobiWeight_pos α β hx)
    (jacobiWeight_eval_neg_one α hβ) (jacobiWeight_eval_one hα β)
    (fun _ hx ↦ (hasDerivAt_jacobiWeight α β hx).differentiableAt)
    (intervalIntegrable_deriv_jacobiWeight hα hβ) (orthonormalJacobiPoly α β) m n

/-- Half-weight-derivative integral formula for the Jacobi W-function differentiation matrix
`diffMatrixOn (-1) 1 (jacobiWFunction α β)` for all `0 < α` and `0 < β`. -/
theorem diffMatrixOn_jacobiWFunction_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m n : ℕ) :
    diffMatrixOn (-1) 1 (jacobiWFunction α β) m n =
      if m < n then
        (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1,
          deriv (jacobiWeight α β) x * (orthonormalJacobiPoly α β m).eval x *
            (orthonormalJacobiPoly α β n).eval x
      else if m = n then 0
      else
        -(1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1,
          deriv (jacobiWeight α β) x * (orthonormalJacobiPoly α β m).eval x *
            (orthonormalJacobiPoly α β n).eval x := by
  refine diffMatrixOn_wFunction_eq (by norm_num : (-1 : ℝ) < 1)
    (continuousOn_Icc_jacobiWeight hα.le hβ.le) (fun _ hx ↦ jacobiWeight_pos α β hx)
    (jacobiWeight_eval_neg_one α hβ) (jacobiWeight_eval_one hα β)
    (fun _ hx ↦ (hasDerivAt_jacobiWeight α β hx).differentiableAt)
    (intervalIntegrable_deriv_jacobiWeight hα hβ)
    (fun k ↦ (degree_orthonormalJacobiPoly (by linarith) (by linarith) k).le)
    (fun k Q hQ ↦ ?_) m n
  have h := integral_jacobiMeasure_eval_mul_orthonormalJacobiPoly_eq_zero
    (by linarith : -1 < α) (by linarith : -1 < β) k hQ
  rw [integral_jacobiMeasure_eq_intervalIntegral] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

end JacobiWFunction

section JacobiWHilbertBasis

private lemma measurable_jacobiWeight (α β : ℝ) : Measurable (jacobiWeight α β) := by
  have hfun : jacobiWeight α β = fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β := by
    ext x; exact jacobiWeight_def α β x
  rw [hfun]
  exact ((continuous_const.sub continuous_id).measurable.pow_const α).mul
    ((continuous_const.add continuous_id).measurable.pow_const β)

private lemma ae_jacobiWeight_pos (α β : ℝ) :
    ∀ᵐ x ∂(volume.restrict (Ioo (-1 : ℝ) 1)), 0 < jacobiWeight α β x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact jacobiWeight_pos α β hx

private lemma jacobiMeasure_eq_withDensity_Ioo (α β : ℝ) :
    jacobiMeasure α β =
      (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal (jacobiWeight α β x) := by
  rw [jacobiMeasure_def, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private noncomputable def jacobiWeightL2IsometryAux (α β : ℝ) {ν : Measure ℝ}
    (hν : ν = (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
      fun x ↦ ENNReal.ofReal (jacobiWeight α β x)) :
    Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  hν ▸ TauCeti.weightL2Isometry ℝ (volume.restrict (Ioo (-1 : ℝ) 1)) (jacobiWeight α β)
    (ae_jacobiWeight_pos α β) (measurable_jacobiWeight α β).aemeasurable

private theorem coeFn_jacobiWeightL2IsometryAux (α β : ℝ) {ν : Measure ℝ}
    (hν : ν = (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
      fun x ↦ ENNReal.ofReal (jacobiWeight α β x)) (f : Lp ℝ 2 ν) :
    ⇑(jacobiWeightL2IsometryAux α β hν f) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun x ↦ Real.sqrt (jacobiWeight α β x) * f x := by
  subst hν
  rw [jacobiWeightL2IsometryAux]
  filter_upwards [TauCeti.coeFn_weightL2Isometry ℝ (volume.restrict (Ioo (-1 : ℝ) 1))
    (jacobiWeight α β) (ae_jacobiWeight_pos α β)
    (measurable_jacobiWeight α β).aemeasurable f] with x hx
  simpa only [smul_eq_mul] using hx

private theorem coeFn_jacobiWeightL2IsometryAux_symm (α β : ℝ) {ν : Measure ℝ}
    (hν : ν = (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
      fun x ↦ ENNReal.ofReal (jacobiWeight α β x))
    (g : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    ⇑((jacobiWeightL2IsometryAux α β hν).symm g) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun x ↦ (Real.sqrt (jacobiWeight α β x))⁻¹ * g x := by
  subst hν
  rw [jacobiWeightL2IsometryAux]
  filter_upwards [TauCeti.coeFn_weightL2Isometry_symm ℝ (volume.restrict (Ioo (-1 : ℝ) 1))
    (jacobiWeight α β) (ae_jacobiWeight_pos α β)
    (measurable_jacobiWeight α β).aemeasurable g] with x hx
  simpa only [smul_eq_mul] using hx

/-- Linear isometric equivalence `L²(jacobiMeasure α β) ≃ₗᵢ[ℝ] L²(-1, 1)` given forward by
multiplication by `√(w_{α, β})` and backward by multiplication by `(√(w_{α, β}))⁻¹`. -/
@[nolint defsWithUnderscore]
def jacobiWeightL2Isometry (α β : ℝ) :
    Lp ℝ 2 (jacobiMeasure α β) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  jacobiWeightL2IsometryAux α β (jacobiMeasure_eq_withDensity_Ioo α β)

/-- Almost-everywhere pointwise characterization of the forward map `jacobiWeightL2Isometry α β` on
`(-1, 1)`. -/
theorem coeFn_jacobiWeightL2Isometry (α β : ℝ) (f : Lp ℝ 2 (jacobiMeasure α β)) :
    ⇑(jacobiWeightL2Isometry α β f) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun x ↦ Real.sqrt (jacobiWeight α β x) * f x :=
  coeFn_jacobiWeightL2IsometryAux α β (jacobiMeasure_eq_withDensity_Ioo α β) f

/-- Almost-everywhere pointwise characterization of the inverse map
`(jacobiWeightL2Isometry α β).symm` with respect to `jacobiMeasure α β`. -/
theorem coeFn_jacobiWeightL2Isometry_symm (α β : ℝ)
    (g : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    ⇑((jacobiWeightL2Isometry α β).symm g) =ᵐ[jacobiMeasure α β]
      fun x ↦ (Real.sqrt (jacobiWeight α β x))⁻¹ * g x :=
  (ae_jacobiMeasure_iff_ae_Ioo α β).mpr
    (coeFn_jacobiWeightL2IsometryAux_symm α β (jacobiMeasure_eq_withDensity_Ioo α β) g)

/-- The Jacobi W-functions `φ_n^{(α, β)}` form a complete orthonormal Hilbert basis of the
unweighted Hilbert space `L²(-1, 1)` for all `-1 < α` and `-1 < β`. -/
@[nolint defsWithUnderscore]
def jacobiWHilbertBasis {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :=
  (jacobiHilbertBasis ℝ hα hβ).mapₗᵢ (jacobiWeightL2Isometry α β)

/-- Element-level characterization of `jacobiWHilbertBasis`: the `n`-th basis vector agrees
Lebesgue-almost everywhere on `(-1, 1)` with `jacobiWFunction α β n`. -/
theorem coeFn_jacobiWHilbertBasis {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ⇑(jacobiWHilbertBasis hα hβ n) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      jacobiWFunction α β n := by
  rw [jacobiWHilbertBasis, HilbertBasis.mapₗᵢ_apply]
  have hbn : ⇑(jacobiHilbertBasis ℝ hα hβ n) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun x ↦ (orthonormalJacobiPoly α β n).eval x := by
    filter_upwards [(ae_jacobiMeasure_iff_ae_Ioo α β).mp (coeFn_jacobiHilbertBasis ℝ hα hβ n)]
      with x hx
    simpa using hx
  filter_upwards [coeFn_jacobiWeightL2Isometry α β (jacobiHilbertBasis ℝ hα hβ n), hbn]
    with x hx hbx
  rw [hx, hbx, jacobiWFunction_def, wFunction_apply]

/-- The `n`-th spectral coefficient of any `g ∈ L²(-1, 1)` under `canonicalSpectralMap` for
`jacobiWHilbertBasis hα hβ` equals the interval integral `∫ x in (-1)..1, φ_n^{(α, β)}(x) * g x`. -/
theorem canonicalSpectralMap_jacobiWHilbertBasis_apply {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (g : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) (n : ℕ) :
    canonicalSpectralMap (jacobiWHilbertBasis hα hβ) g n =
      ∫ x in (-1 : ℝ)..1, jacobiWFunction α β n x * g x := by
  rw [canonicalSpectralMap_apply, MeasureTheory.L2.inner_def,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_jacobiWHilbertBasis hα hβ n] with x hx
  rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

end JacobiWHilbertBasis

section JacobiDiffMatrixDefs

/-- Orthonormalization constant `κ_n = (√(jacobiNormSq α β n))⁻¹` scaling the `n`-th classical
Jacobi polynomial `P_n^{(α, β)}` to unit norm in `L²((-1, 1), w_{α, β})`. -/
@[nolint defsWithUnderscore]
def jacobiKappa (α β : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (jacobiNormSq α β n))⁻¹

/-- Definitional expansion of `jacobiKappa` in terms of `jacobiNormSq`. -/
theorem jacobiKappa_def (α β : ℝ) (n : ℕ) :
    jacobiKappa α β n = (Real.sqrt (jacobiNormSq α β n))⁻¹ :=
  (rfl)

/-- Strict positivity `0 < jacobiKappa α β n` for `-1 < α`, `-1 < β`, and all `n : ℕ`. -/
theorem jacobiKappa_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < jacobiKappa α β n := by
  rw [jacobiKappa_def]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (jacobiNormSq_pos hα hβ n))

/-- Nonvanishing `jacobiKappa α β n ≠ 0` for `-1 < α`, `-1 < β`, and all `n : ℕ`. -/
theorem jacobiKappa_ne_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    jacobiKappa α β n ≠ 0 :=
  (jacobiKappa_pos hα hβ n).ne'

/-- Closed-form Gamma representation of `jacobiKappa α β n` for `-1 < α`, `-1 < β`, and
`n ≠ 0 ∨ α + β + 1 ≠ 0` (including the `n!` factor from the classical Jacobi norm). -/
theorem jacobiKappa_eq_gamma {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (hn : n ≠ 0 ∨ α + β + 1 ≠ 0) :
    jacobiKappa α β n =
      Real.sqrt (((n ! : ℝ) * (2 * (n : ℝ) + α + β + 1) *
        Real.Gamma ((n : ℝ) + α + β + 1)) /
        (2 ^ (α + β + 1) * Real.Gamma ((n : ℝ) + α + 1) *
          Real.Gamma ((n : ℝ) + β + 1))) := by
  rw [jacobiKappa_def, ← Real.sqrt_inv, jacobiNormSq_eq hα hβ n hn]
  congr 1
  simp only [mul_inv_rev, inv_div]
  ring

/-- Unconditional Gamma representation of `jacobiKappa α β n` for `0 < α`, `0 < β`, and all
`n : ℕ`. -/
theorem jacobiKappa_eq_gamma_of_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    jacobiKappa α β n =
      Real.sqrt (((n ! : ℝ) * (2 * (n : ℝ) + α + β + 1) *
        Real.Gamma ((n : ℝ) + α + β + 1)) /
        (2 ^ (α + β + 1) * Real.Gamma ((n : ℝ) + α + 1) *
          Real.Gamma ((n : ℝ) + β + 1))) :=
  jacobiKappa_eq_gamma (by linarith) (by linarith) n (Or.inr (by linarith))

/-- Weighted orthogonality and squared-norm relation for classical Jacobi polynomials on `[-1, 1]`
in terms of `(jacobiKappa α β n)⁻¹ ^ 2` for `-1 < α` and `-1 < β`. -/
theorem integral_jacobiWeight_mul_jacobiPoly_eq_inv_jacobiKappa_sq {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * (jacobiPoly ℝ α β m).eval x *
        (jacobiPoly ℝ α β n).eval x =
      if m = n then (jacobiKappa α β n)⁻¹ ^ 2 else 0 := by
  split_ifs with hmn
  · subst hmn
    rw [jacobiKappa_def, inv_inv, Real.sq_sqrt (jacobiNormSq_pos hα hβ m).le, jacobiNormSq_def]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [sq]; ring
  · have hcongr : (fun x ↦ jacobiWeight α β x * (jacobiPoly ℝ α β m).eval x *
        (jacobiPoly ℝ α β n).eval x) =
        fun x ↦ (1 - x) ^ α * (1 + x) ^ β * (jacobiPoly ℝ α β m).eval x *
          (jacobiPoly ℝ α β n).eval x := by
      ext x; rw [jacobiWeight_def]
    rw [hcongr]
    exact integral_jacobiPoly_mul_eq_zero hα hβ hmn

/-- Rescaling relation `p_n^{(α, β)} = κ_n * P_n^{(α, β)}` between orthonormal and classical Jacobi
polynomials. -/
theorem orthonormalJacobiPoly_eq_jacobiKappa_mul (α β : ℝ) (n : ℕ) :
    orthonormalJacobiPoly α β n = C (jacobiKappa α β n) * jacobiPoly ℝ α β n := by
  rw [orthonormalJacobiPoly_def, jacobiKappa_def]

/-- Pointwise rescaling relation `φ_n = κ_n * φ̃_n` between Jacobi W-functions and Jacobi
pre-W-functions. -/
theorem jacobiWFunction_eq_jacobiKappa_mul (α β : ℝ) (n : ℕ) (x : ℝ) :
    jacobiWFunction α β n x = jacobiKappa α β n * jacobiPreWFunction α β n x := by
  rw [jacobiWFunction_eq_mul_jacobiPreWFunction, jacobiKappa_def]

/-- The infinite-dimensional Jacobi pre-differentiation matrix
`𝒟̃_{m, n} = ∫ x in (-1)..1, φ̃_m'(x) * φ̃_n(x)` of `jacobiPreWFunction α β` on `(-1, 1)`. -/
@[nolint defsWithUnderscore]
def jacobiPreDiffMatrix (α β : ℝ) : Matrix ℕ ℕ ℝ :=
  diffMatrixOn (-1) 1 (jacobiPreWFunction α β)

/-- Definitional identification of `jacobiPreDiffMatrix` with
`diffMatrixOn (-1) 1 (jacobiPreWFunction α β)`. -/
theorem jacobiPreDiffMatrix_def (α β : ℝ) :
    jacobiPreDiffMatrix α β = diffMatrixOn (-1) 1 (jacobiPreWFunction α β) :=
  (rfl)

/-- Entrywise integral evaluation of `jacobiPreDiffMatrix α β`. -/
@[simp, grind =]
theorem jacobiPreDiffMatrix_apply (α β : ℝ) (m n : ℕ) :
    jacobiPreDiffMatrix α β m n =
      ∫ x in (-1 : ℝ)..1, deriv (jacobiPreWFunction α β m) x * jacobiPreWFunction α β n x := by
  rw [jacobiPreDiffMatrix_def, diffMatrixOn_apply]

/-- Entrywise skew-symmetry `𝒟̃_{m, n} + 𝒟̃_{n, m} = 0` of `jacobiPreDiffMatrix α β` for `0 < α`
and `0 < β`. -/
theorem jacobiPreDiffMatrix_symm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m n : ℕ) :
    jacobiPreDiffMatrix α β m n + jacobiPreDiffMatrix α β n m = 0 := by
  rw [jacobiPreDiffMatrix_def]
  exact diffMatrixOn_jacobiPreWFunction_symm hα hβ m n

/-- Vanishing main diagonal `𝒟̃_{m, m} = 0` of `jacobiPreDiffMatrix α β` for `0 < α` and `0 < β`. -/
theorem jacobiPreDiffMatrix_diag {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) :
    jacobiPreDiffMatrix α β m m = 0 := by
  have h := jacobiPreDiffMatrix_symm hα hβ m m
  linarith

/-- Matrix skew-symmetry `(jacobiPreDiffMatrix α β)ᵀ = -jacobiPreDiffMatrix α β` for `0 < α` and
`0 < β`. -/
theorem jacobiPreDiffMatrix_transpose {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (jacobiPreDiffMatrix α β)ᵀ = -jacobiPreDiffMatrix α β := by
  ext m n
  have h := jacobiPreDiffMatrix_symm hα hβ n m
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  linarith

/-- The infinite-dimensional Jacobi differentiation matrix
`𝒟_{m, n} = ∫ x in (-1)..1, φ_m'(x) * φ_n(x)` of `jacobiWFunction α β` on `(-1, 1)`. -/
@[nolint defsWithUnderscore]
def jacobiDiffMatrix (α β : ℝ) : Matrix ℕ ℕ ℝ :=
  diffMatrixOn (-1) 1 (jacobiWFunction α β)

/-- Definitional identification of `jacobiDiffMatrix` with
`diffMatrixOn (-1) 1 (jacobiWFunction α β)`. -/
theorem jacobiDiffMatrix_def (α β : ℝ) :
    jacobiDiffMatrix α β = diffMatrixOn (-1) 1 (jacobiWFunction α β) :=
  (rfl)

/-- Entrywise integral evaluation of `jacobiDiffMatrix α β`. -/
@[simp, grind =]
theorem jacobiDiffMatrix_apply (α β : ℝ) (m n : ℕ) :
    jacobiDiffMatrix α β m n =
      ∫ x in (-1 : ℝ)..1, deriv (jacobiWFunction α β m) x * jacobiWFunction α β n x := by
  rw [jacobiDiffMatrix_def, diffMatrixOn_apply]

/-- Entrywise skew-symmetry `𝒟_{m, n} + 𝒟_{n, m} = 0` of `jacobiDiffMatrix α β` for `0 < α` and
`0 < β`. -/
theorem jacobiDiffMatrix_symm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m n : ℕ) :
    jacobiDiffMatrix α β m n + jacobiDiffMatrix α β n m = 0 := by
  rw [jacobiDiffMatrix_def]
  exact diffMatrixOn_jacobiWFunction_symm hα hβ m n

/-- Vanishing main diagonal `𝒟_{m, m} = 0` of `jacobiDiffMatrix α β` for `0 < α` and `0 < β`. -/
theorem jacobiDiffMatrix_diag {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) :
    jacobiDiffMatrix α β m m = 0 := by
  have h := jacobiDiffMatrix_symm hα hβ m m
  linarith

/-- Matrix skew-symmetry `(jacobiDiffMatrix α β)ᵀ = -jacobiDiffMatrix α β` for `0 < α` and
`0 < β`. -/
theorem jacobiDiffMatrix_transpose {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (jacobiDiffMatrix α β)ᵀ = -jacobiDiffMatrix α β := by
  ext m n
  have h := jacobiDiffMatrix_symm hα hβ n m
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  linarith

/-- Diagonal congruence scaling `𝒟_{m, n} = κ_m * κ_n * 𝒟̃_{m, n}` relating `jacobiDiffMatrix` to
`jacobiPreDiffMatrix`. -/
theorem jacobiDiffMatrix_eq_jacobiKappa_mul (α β : ℝ) (m n : ℕ) :
    jacobiDiffMatrix α β m n =
      jacobiKappa α β m * jacobiKappa α β n * jacobiPreDiffMatrix α β m n := by
  rw [jacobiDiffMatrix_def, jacobiPreDiffMatrix_def, jacobiKappa_def, jacobiKappa_def,
    diffMatrixOn_jacobiWFunction_eq_mul]

end JacobiDiffMatrixDefs

section JacobiWDerivativeLp

private lemma memLp_rpow_mul_poly {γ δ : ℝ} (hγ : -1 / 2 < γ) (hδ : -1 / 2 < δ) (Q : ℝ[X]) :
    MemLp (fun x : ℝ ↦ (1 - x) ^ γ * (1 + x) ^ δ * Q.eval x) 2
      (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ γ * (1 + x) ^ δ * Q.eval x)
      (Ioo (-1 : ℝ) 1) := by
    refine (((continuousOn_const.sub continuousOn_id).rpow_const fun x (hx : x ∈ Ioo (-1 : ℝ) 1) ↦
        Or.inl (sub_pos.mpr hx.2).ne').mul
      ((continuousOn_const.add continuousOn_id).rpow_const fun x (hx : x ∈ Ioo (-1 : ℝ) 1) ↦
        Or.inl (by linarith [hx.1] : 0 < 1 + x).ne')).mul Q.continuous.continuousOn
  refine (memLp_two_iff_integrable_sq (hcont.aestronglyMeasurable measurableSet_Ioo)).mpr ?_
  change IntegrableOn (fun x : ℝ ↦ ((1 - x) ^ γ * (1 + x) ^ δ * Q.eval x) ^ 2)
    (Ioo (-1 : ℝ) 1) volume
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ (1 - x) ^ (2 * γ) * (1 + x) ^ (2 * δ) * Q.eval x ^ 2) volume (-1) 1 :=
    intervalIntegrable_jacobiWeight_mul (by linarith : -1 < 2 * γ) (by linarith : -1 < 2 * δ)
      (f := fun x ↦ Q.eval x ^ 2) (Q.continuous.pow 2).continuousOn
  refine hint.congr_ae ?_
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h1x : 0 ≤ 1 - x := (sub_pos.mpr hx.2).le
  have hx1 : 0 ≤ 1 + x := (by linarith [hx.1] : (0 : ℝ) < 1 + x).le
  have hpow1 : ((1 - x) ^ γ) ^ (2 : ℕ) = (1 - x) ^ (2 * γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1x]
    congr 1; ring
  have hpow2 : ((1 + x) ^ δ) ^ (2 : ℕ) = (1 + x) ^ (2 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx1]
    congr 1; ring
  calc (1 - x) ^ (2 * γ) * (1 + x) ^ (2 * δ) * Q.eval x ^ 2
      = ((1 - x) ^ γ) ^ (2 : ℕ) * ((1 + x) ^ δ) ^ (2 : ℕ) * Q.eval x ^ (2 : ℕ) := by
          rw [hpow1, hpow2]
    _ = ((1 - x) ^ γ * (1 + x) ^ δ * Q.eval x) ^ 2 := by ring

private lemma deriv_jacobiWFunction_eq_of_mem_Ioo (α β : ℝ) (m : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    deriv (jacobiWFunction α β m) x =
      -(α / 2) * ((1 - x) ^ (α / 2 - 1) * (1 + x) ^ (β / 2) *
          (orthonormalJacobiPoly α β m).eval x) +
        (β / 2) * ((1 - x) ^ (α / 2) * (1 + x) ^ (β / 2 - 1) *
          (orthonormalJacobiPoly α β m).eval x) +
        (1 - x) ^ (α / 2) * (1 + x) ^ (β / 2) *
          (orthonormalJacobiPoly α β m).derivative.eval x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (α / 2))
      (-(α / 2) * (1 - x) ^ (α / 2 - 1)) x := by
    have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := α / 2)
      (Or.inl h1x.ne')
    exact h.congr_deriv (by dsimp only [Pi.sub_apply, id_eq]; ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (β / 2))
      ((β / 2) * (1 + x) ^ (β / 2 - 1)) x := by
    have h := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).rpow_const (p := β / 2)
      (Or.inl hx1.ne')
    exact h.congr_deriv (by dsimp only [Pi.add_apply, id_eq]; ring)
  have hd_prod : HasDerivAt
      (fun t : ℝ ↦ (1 - t) ^ (α / 2) * (1 + t) ^ (β / 2) *
        (orthonormalJacobiPoly α β m).eval t)
      ((-(α / 2) * (1 - x) ^ (α / 2 - 1) * (1 + x) ^ (β / 2) +
          (1 - x) ^ (α / 2) * ((β / 2) * (1 + x) ^ (β / 2 - 1))) *
          (orthonormalJacobiPoly α β m).eval x +
        (1 - x) ^ (α / 2) * (1 + x) ^ (β / 2) *
          (orthonormalJacobiPoly α β m).derivative.eval x) x :=
    (hd1.mul hd2).mul ((orthonormalJacobiPoly α β m).hasDerivAt x)
  have heq : jacobiWFunction α β m =ᶠ[nhds x]
      fun t : ℝ ↦ (1 - t) ^ (α / 2) * (1 + t) ^ (β / 2) *
        (orthonormalJacobiPoly α β m).eval t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact jacobiWFunction_eq_rpow_of_mem_Ioo α β m ht
  rw [heq.deriv_eq, hd_prod.deriv]
  ring

/-- Square-integrability `MemLp (deriv (jacobiWFunction α β m)) 2` on `(-1, 1)` for `1 < α` and
`1 < β`. -/
theorem memLp_deriv_jacobiWFunction {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) (m : ℕ) :
    MemLp (deriv (jacobiWFunction α β m)) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have h1 : MemLp
      (fun x : ℝ ↦ (1 - x) ^ (α / 2 - 1) * (1 + x) ^ (β / 2) *
        (orthonormalJacobiPoly α β m).eval x) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_rpow_mul_poly (by linarith) (by linarith) (orthonormalJacobiPoly α β m)
  have h2 : MemLp
      (fun x : ℝ ↦ (1 - x) ^ (α / 2) * (1 + x) ^ (β / 2 - 1) *
        (orthonormalJacobiPoly α β m).eval x) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_rpow_mul_poly (by linarith) (by linarith) (orthonormalJacobiPoly α β m)
  have h3 : MemLp
      (fun x : ℝ ↦ (1 - x) ^ (α / 2) * (1 + x) ^ (β / 2) *
        (orthonormalJacobiPoly α β m).derivative.eval x) 2
      (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_rpow_mul_poly (by linarith) (by linarith) (orthonormalJacobiPoly α β m).derivative
  have hsum : MemLp
      (fun x : ℝ ↦
        -(α / 2) * ((1 - x) ^ (α / 2 - 1) * (1 + x) ^ (β / 2) *
            (orthonormalJacobiPoly α β m).eval x) +
          (β / 2) * ((1 - x) ^ (α / 2) * (1 + x) ^ (β / 2 - 1) *
            (orthonormalJacobiPoly α β m).eval x) +
          (1 - x) ^ (α / 2) * (1 + x) ^ (β / 2) *
            (orthonormalJacobiPoly α β m).derivative.eval x)
      2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    ((h1.const_mul (-(α / 2))).add (h2.const_mul (β / 2))).add h3
  refine hsum.ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (deriv_jacobiWFunction_eq_of_mem_Ioo α β m hx).symm

/-- The derivative `φ_m'` of the `m`-th Jacobi W-function viewed as an element of `L²(-1, 1)` for
`1 < α` and `1 < β`. -/
@[nolint defsWithUnderscore]
def jacobiWFunctionDerivLp {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) (m : ℕ) :
    Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  (memLp_deriv_jacobiWFunction hα hβ m).toLp _

/-- Almost-everywhere pointwise characterization of `jacobiWFunctionDerivLp hα hβ m` on
`(-1, 1)`. -/
theorem coeFn_jacobiWFunctionDerivLp {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) (m : ℕ) :
    ⇑(jacobiWFunctionDerivLp hα hβ m) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      deriv (jacobiWFunction α β m) :=
  (memLp_deriv_jacobiWFunction hα hβ m).coeFn_toLp

/-- The `n`-th canonical spectral coefficient of `φ_m'` in `jacobiWHilbertBasis` equals the
Jacobi differentiation-matrix entry `𝒟_{m, n}` for `1 < α` and `1 < β`. -/
theorem canonicalSpectralMap_jacobiWFunctionDerivLp_apply {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (m n : ℕ) :
    canonicalSpectralMap (jacobiWHilbertBasis (by linarith : -1 < α) (by linarith : -1 < β))
      (jacobiWFunctionDerivLp hα hβ m) n = jacobiDiffMatrix α β m n := by
  rw [jacobiDiffMatrix_def]
  exact canonicalSpectralMap_apply_eq_diffMatrixOn (by norm_num : (-1 : ℝ) ≤ 1)
    (jacobiWHilbertBasis (by linarith : -1 < α) (by linarith : -1 < β))
    (coeFn_jacobiWHilbertBasis (by linarith : -1 < α) (by linarith : -1 < β))
    (coeFn_jacobiWFunctionDerivLp hα hβ m) n

/-- Unconditional `L²(-1, 1)` Hilbert-series expansion `φ_m' = ∑' n, 𝒟_{m, n} • φ_n` of the
derivative of the `m`-th Jacobi W-function for `1 < α` and `1 < β`. -/
theorem hasSum_jacobiDiffMatrix_smul_jacobiWHilbertBasis {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        jacobiDiffMatrix α β m n •
          jacobiWHilbertBasis (by linarith : -1 < α) (by linarith : -1 < β) n)
      (jacobiWFunctionDerivLp hα hβ m) := by
  simpa only [jacobiDiffMatrix_def] using
    hasSum_diffMatrixOn_smul (by norm_num : (-1 : ℝ) ≤ 1)
      (jacobiWHilbertBasis (by linarith : -1 < α) (by linarith : -1 < β))
      (coeFn_jacobiWHilbertBasis (by linarith : -1 < α) (by linarith : -1 < β))
      (coeFn_jacobiWFunctionDerivLp hα hβ m)

/-- Square-summability of row products `k ↦ 𝒟_{m, k} * 𝒟_{n, k}` of `jacobiDiffMatrix α β` for
`1 < α` and `1 < β`. -/
theorem summable_jacobiDiffMatrix_mul_row {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) (m n : ℕ) :
    Summable fun k : ℕ ↦ jacobiDiffMatrix α β m k * jacobiDiffMatrix α β n k := by
  simpa only [jacobiDiffMatrix_def] using
    summable_diffMatrixOn_mul (by norm_num : (-1 : ℝ) ≤ 1)
      (jacobiWHilbertBasis (by linarith : -1 < α) (by linarith : -1 < β))
      (coeFn_jacobiWHilbertBasis (by linarith : -1 < α) (by linarith : -1 < β))
      (coeFn_jacobiWFunctionDerivLp hα hβ m) (coeFn_jacobiWFunctionDerivLp hα hβ n)

/-- Parseval inner-product identity
`∑' k, 𝒟_{m, k} * 𝒟_{k, n} = -⟪φ_m', φ_n'⟫_{L²(-1, 1)}` for `1 < α` and `1 < β`, combining
Plancherel's identity with skew-symmetry `𝒟_{k, n} = -𝒟_{n, k}`. -/
theorem tsum_jacobiDiffMatrix_mul_eq_neg_inner {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) (m n : ℕ) :
    (∑' k : ℕ, jacobiDiffMatrix α β m k * jacobiDiffMatrix α β k n) =
      -inner ℝ (jacobiWFunctionDerivLp hα hβ m) (jacobiWFunctionDerivLp hα hβ n) := by
  have hparseval :
      (∑' k : ℕ, jacobiDiffMatrix α β m k * jacobiDiffMatrix α β n k) =
        inner ℝ (jacobiWFunctionDerivLp hα hβ m) (jacobiWFunctionDerivLp hα hβ n) := by
    simpa only [jacobiDiffMatrix_def] using
      tsum_diffMatrixOn_mul_eq_inner (by norm_num : (-1 : ℝ) ≤ 1)
        (jacobiWHilbertBasis (by linarith : -1 < α) (by linarith : -1 < β))
        (coeFn_jacobiWHilbertBasis (by linarith : -1 < α) (by linarith : -1 < β))
        (coeFn_jacobiWFunctionDerivLp hα hβ m) (coeFn_jacobiWFunctionDerivLp hα hβ n)
  have hskew :
      (∑' k : ℕ, jacobiDiffMatrix α β m k * jacobiDiffMatrix α β k n) =
        -(∑' k : ℕ, jacobiDiffMatrix α β m k * jacobiDiffMatrix α β n k) := by
    rw [← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    have h := jacobiDiffMatrix_symm (by linarith : 0 < α) (by linarith : 0 < β) k n
    have hkn : jacobiDiffMatrix α β k n = -jacobiDiffMatrix α β n k := by linarith
    rw [hkn]
    ring
  linarith

/-- Parseval squared-norm identity `∑' k, (𝒟_{m, k}) ^ 2 = ‖φ_m'‖_{L²(-1, 1)} ^ 2` for `1 < α`
and `1 < β`. -/
theorem tsum_jacobiDiffMatrix_sq_eq_norm_sq {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) (m : ℕ) :
    (∑' k : ℕ, jacobiDiffMatrix α β m k ^ 2) = ‖jacobiWFunctionDerivLp hα hβ m‖ ^ 2 := by
  simpa only [jacobiDiffMatrix_def] using
    tsum_diffMatrixOn_sq_eq_norm_sq (by norm_num : (-1 : ℝ) ≤ 1)
      (jacobiWHilbertBasis (by linarith : -1 < α) (by linarith : -1 < β))
      (coeFn_jacobiWHilbertBasis (by linarith : -1 < α) (by linarith : -1 < β))
      (coeFn_jacobiWFunctionDerivLp hα hβ m)

end JacobiWDerivativeLp

end Papers.arxiv_2512_07365
