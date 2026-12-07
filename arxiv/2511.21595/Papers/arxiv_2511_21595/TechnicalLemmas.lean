module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bernardi, Antonio Canale, Marco
   Stefanucci, "Degrees of Freedom in Penalized Regression: Model Selection with Adaptive
   Penalties", arXiv:2511.21595 (v3), https://arxiv.org/abs/2511.21595. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Technical Results for Penalized Regression Degrees of Freedom

This module formalizes the matrix-calculus, spectral-perturbation, discriminant, and trace
identities from Appendix C (`secs/7_appendix_C.tex`) of Mauro Bernardi, Antonio Canale, and Marco
Stefanucci, *"Degrees of Freedom in Penalized Regression: Model Selection with Adaptive
Penalties"*, `arXiv:2511.21595v3`, together with inverse Gram diagonal monotonicity and
push-through trace reduction lemmas under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.21595».hasFDerivAt_mulVec_diagonal_weights` and
  `Papers.«arxiv-2511.21595».jacobian_mulVec_diagonal_weights`: Fréchet derivative and
  denominator-layout Jacobian of `y ↦ A *ᵥ (diagonal (f ∘ (Pᵀ *ᵥ ·)) *ᵥ b)`.
* `Papers.«arxiv-2511.21595».hasDerivAt_inv_abs` and
  `Papers.«arxiv-2511.21595».hasDerivAt_exp_neg_mul_abs`: scalar weight derivatives for
  `|x|⁻¹` and `exp (-ϱ * |x|)` away from zero.
* `Papers.«arxiv-2511.21595».hasFDerivAt_inv_norm_smul_gram_mulVec` and
  `Papers.«arxiv-2511.21595».hasFDerivAt_unitVec`: Fréchet derivative of
  `z ↦ ‖A *ᵥ z‖₂⁻¹ • (Aᵀ * A *ᵥ z)` and unit-vector normalization projection properties.
* `Papers.«arxiv-2511.21595».rankTwoPerturbMatrix`,
  `Papers.«arxiv-2511.21595».rankTwoDiscriminant`, and
  `Papers.«arxiv-2511.21595».eigenvalues_rankTwoPerturbMatrix`: complete characteristic
  polynomial and eigenvalue spectrum of `a • I + b • u uᵀ + c • (u vᵀ + v uᵀ)`.
* `Papers.«arxiv-2511.21595».groupPathDiscriminant` and
  `Papers.«arxiv-2511.21595».groupPathDiscriminant_pos_iff`: nonnegativity and strict positivity
  characterization of the group-penalty discriminant.
* `Papers.«arxiv-2511.21595».trace_mul_eq_sum_eigenbasis` and
  `Papers.«arxiv-2511.21595».trace_mul_pos_iff_eigenvalues`: spectral trace decomposition and
  sign-split positivity criterion for `trace (A * B)`.
* `Papers.«arxiv-2511.21595».inv_gramMatrix_submatrix_diag_le` and
  `Papers.«arxiv-2511.21595».trace_one_add_smul_inv_mul_eq`: inverse Gram diagonal monotonicity
  under column restriction and push-through trace reduction.

## Source correspondence

* `\label{lemma:adalasso_weights_derivative}` (`secs/7_appendix_C.tex:11-56`):
  `hasFDerivAt_mulVec_diagonal_weights`, `jacobian_mulVec_diagonal_weights`,
  `hasDerivAt_inv_abs`, `hasDerivAt_exp_neg_mul_abs`.
* `\label{lemma:product_Ax_norm_fd}` (`secs/7_appendix_C.tex:62-82`):
  `hasFDerivAt_inv_norm_smul_gram_mulVec`, `jacobian_inv_norm_smul_gram_mulVec`,
  `hasFDerivAt_unitVec`.
* `\label{lemma:Pi_eigenvalues_all}` (`secs/7_appendix_C.tex:87-168`):
  `rankTwoPerturbMatrix`, `rankTwoDiscriminant`, `charpoly_rankTwoPerturbMatrix`,
  `eigenvalues_rankTwoPerturbMatrix`.
* `\label{lemma:Delta_sign}` (`secs/7_appendix_C.tex:211-240`):
  `groupPathDiscriminant`, `groupPathDiscriminant_nonneg`, `groupPathDiscriminant_pos_iff`,
  `groupPathDiscriminant_pos_iff_ne_neg_inv_smul`.
* `\label{lemma:traceAB_sufficient_condition}` (`secs/7_appendix_C.tex:244-277`):
  `trace_mul_eq_sum_eigenbasis`, `trace_mul_pos_iff_of_eigenbasis`,
  `trace_mul_eq_sum_eigenvalues_quadForm`, `trace_mul_pos_iff_eigenvalues`.

## Formalization notes

* In `\label{lemma:adalasso_weights_derivative}` (`secs/7_appendix_C.tex:20,55`), for the
  exponential weight `f_ϱ(x) = exp(-ϱ |x|)`, the proof correctly notes `f_ϱ'(x) = -ϱ f_ϱ(x) sgn(x)`
  but writes the denominator without absolute value as `-ϱ sgn(p_gᵀ y) / exp(ϱ p_gᵀ y)` instead of
  `-ϱ sgn(p_gᵀ y) / exp(ϱ |p_gᵀ y|)`. Whenever `ϱ ≠ 0` and `p_gᵀ y < 0`, the two denominators
  differ by `exp(2 ϱ |p_gᵀ y|)`; `lemma1_exp_weight_deriv_counterexample` exhibits a full-rank
  design instance (`n = 2, p = 1, ϱ = 1`) witnessing the discrepancy, and
  `hasDerivAt_exp_neg_mul_abs` proves the sharp derivative with `exp(ϱ |x|)` (see also
  `Papers/arxiv-2511.21595/README.md` (`## Formalization Notes`)).
-/

public section

namespace Papers.arxiv_2511_21595

open Matrix Polynomial ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

/-! ### Diagonal Weight Derivatives and Jacobian Identity -/

private lemma hasDerivAt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt abs (Real.sign x) x := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · rw [Real.sign_of_neg hx_neg]
    refine ((hasDerivAt_id x).neg).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx_neg] with t ht using abs_of_neg ht
  · rw [Real.sign_of_pos hx_pos]
    refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx_pos] with t ht using abs_of_pos ht

/-- At any nonzero real `x`, the reciprocal absolute value `t ↦ |t|⁻¹` has derivative
`-Real.sign x / x ^ 2`. -/
theorem hasDerivAt_inv_abs {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ |t|⁻¹) (-Real.sign x / x ^ 2) x := by
  have h := (hasDerivAt_abs_of_ne_zero hx).inv (abs_ne_zero.mpr hx)
  convert h using 1
  rw [sq_abs]

/-- At any nonzero real `x`, `deriv (fun t ↦ |t|⁻¹) x = -Real.sign x / x ^ 2`. -/
theorem deriv_inv_abs {x : ℝ} (hx : x ≠ 0) :
    deriv (fun t : ℝ ↦ |t|⁻¹) x = -Real.sign x / x ^ 2 :=
  (hasDerivAt_inv_abs hx).deriv

/-- At any nonzero real `x`, the exponential magnitude weight `t ↦ Real.exp (-ϱ * |t|)` has
derivative `-ϱ * Real.sign x / Real.exp (ϱ * |x|)`. -/
theorem hasDerivAt_exp_neg_mul_abs (ϱ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-ϱ * |t|)) (-ϱ * Real.sign x / Real.exp (ϱ * |x|)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -ϱ * |t|) (-ϱ * Real.sign x) x := by
    simpa using (hasDerivAt_abs_of_ne_zero hx).const_mul (-ϱ)
  convert h1.exp using 1
  rw [div_eq_mul_inv, ← Real.exp_neg]
  ring_nf

/-- At any nonzero real `x`,
`deriv (fun t ↦ Real.exp (-ϱ * |t|)) x = -ϱ * Real.sign x / Real.exp (ϱ * |x|)`. -/
theorem deriv_exp_neg_mul_abs (ϱ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (fun t : ℝ ↦ Real.exp (-ϱ * |t|)) x = -ϱ * Real.sign x / Real.exp (ϱ * |x|) :=
  (hasDerivAt_exp_neg_mul_abs ϱ hx).deriv

/-- Genuine full-rank counterexample (`n = 2`, `p = 1`, `ϱ = 1`) showing that when `(Pᵀ *ᵥ y) 0`
is negative, the derivative of `t ↦ Real.exp (-ϱ * |t|)` at `(Pᵀ *ᵥ y) 0` equals `Real.exp (-1)`,
whereas the unguarded denominator formula
`-ϱ * Real.sign ((Pᵀ *ᵥ y) 0) / Real.exp (ϱ * (Pᵀ *ᵥ y) 0)` evaluates to `Real.exp 1`. -/
theorem lemma1_exp_weight_deriv_counterexample :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let y : Fin 2 → ℝ := ![-1, 0]
    let ϱ : ℝ := 1
    let P : Matrix (Fin 2) (Fin 1) ℝ := X * (gramMatrix X)⁻¹
    Function.Injective X.mulVec ∧
      0 < ϱ ∧
      (∀ t : ℝ, 0 < Real.exp (-ϱ * |t|)) ∧
      (Pᵀ *ᵥ y) 0 = -1 ∧
      deriv (fun t : ℝ ↦ Real.exp (-ϱ * |t|)) ((Pᵀ *ᵥ y) 0) = Real.exp (-1) ∧
      -ϱ * Real.sign ((Pᵀ *ᵥ y) 0) / Real.exp (ϱ * (Pᵀ *ᵥ y) 0) = Real.exp 1 ∧
      deriv (fun t : ℝ ↦ Real.exp (-ϱ * |t|)) ((Pᵀ *ᵥ y) 0) ≠
        -ϱ * Real.sign ((Pᵀ *ᵥ y) 0) / Real.exp (ϱ * (Pᵀ *ᵥ y) 0) := by
  intro X y ϱ P
  have hX_inj : Function.Injective X.mulVec := by
    intro u v huv
    ext j; fin_cases j
    simpa [X, mulVec, dotProduct] using congr_fun huv 0
  have hG : gramMatrix X = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [gramMatrix_apply, X, Fin.sum_univ_two]
  have hPy : (Pᵀ *ᵥ y) 0 = -1 := by
    simp [P, hG, X, y, mulVec, dotProduct, Fin.sum_univ_two]
  have hderiv : deriv (fun t : ℝ ↦ Real.exp (-ϱ * |t|)) ((Pᵀ *ᵥ y) 0) = Real.exp (-1) := by
    rw [hPy, deriv_exp_neg_mul_abs ϱ (by norm_num : (-1 : ℝ) ≠ 0),
      Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]
    simp [ϱ, div_eq_mul_inv, ← Real.exp_neg]
  have hunguarded :
      -ϱ * Real.sign ((Pᵀ *ᵥ y) 0) / Real.exp (ϱ * (Pᵀ *ᵥ y) 0) = Real.exp 1 := by
    rw [hPy, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]
    simp [ϱ, div_eq_mul_inv, ← Real.exp_neg]
  refine ⟨hX_inj, by norm_num, fun t ↦ Real.exp_pos _, hPy, hderiv, hunguarded, ?_⟩
  rw [hderiv, hunguarded]
  exact fun h_eq ↦ by have := Real.exp_injective h_eq; norm_num at this

/-- Fréchet derivative of `z ↦ A *ᵥ (Matrix.diagonal (fun g ↦ f ((Pᵀ *ᵥ z) g)) *ᵥ b)` at `y`
for arbitrary matrices `A P : Matrix (Fin n) (Fin p) ℝ`, vector `b : Fin p → ℝ`, and elementwise
weight function `f : ℝ → ℝ` differentiable at each `(Pᵀ *ᵥ y) g`. -/
theorem hasFDerivAt_mulVec_diagonal_transpose_mulVec {n p : ℕ}
    (A P : Matrix (Fin n) (Fin p) ℝ) (b : Fin p → ℝ) {f : ℝ → ℝ} {y : Fin n → ℝ}
    (hf : ∀ g : Fin p, DifferentiableAt ℝ f ((Pᵀ *ᵥ y) g)) :
    HasFDerivAt
      (fun z : Fin n → ℝ ↦ A *ᵥ (Matrix.diagonal (fun g ↦ f ((Pᵀ *ᵥ z) g)) *ᵥ b))
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        (∑ g : Fin p,
          (b g * deriv f ((Pᵀ *ᵥ y) g)) • Matrix.vecMulVec (fun k ↦ A k g) (fun i ↦ P i g))))
      y := by
  have hfun :
      (fun z : Fin n → ℝ ↦ A *ᵥ (Matrix.diagonal (fun g ↦ f ((Pᵀ *ᵥ z) g)) *ᵥ b)) =
        fun z ↦ ∑ g : Fin p, (b g * f ((Pᵀ *ᵥ z) g)) • fun k : Fin n ↦ A k g := by
    ext z k
    simp only [mulVec, dotProduct, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun g _ ↦ by ring
  rw [hfun]
  let Lproj (g : Fin p) : (Fin n → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) g).comp
      (LinearMap.toContinuousLinearMap (Matrix.toLin' Pᵀ))
  have hsum :
      HasFDerivAt
        (fun z : Fin n → ℝ ↦ ∑ g : Fin p, (b g * f ((Pᵀ *ᵥ z) g)) • fun k : Fin n ↦ A k g)
        (∑ g : Fin p,
          ((b g * deriv f ((Pᵀ *ᵥ y) g)) • Lproj g).smulRight (fun k : Fin n ↦ A k g))
        y := by
    have hsum' := HasFDerivAt.sum (u := Finset.univ) fun g _ ↦ by
      have hlin : HasFDerivAt (fun z : Fin n → ℝ ↦ (Pᵀ *ᵥ z) g) (Lproj g) y :=
        (Lproj g).hasFDerivAt
      have hscalar :
          HasFDerivAt (fun z : Fin n → ℝ ↦ b g * f ((Pᵀ *ᵥ z) g))
            ((b g * deriv f ((Pᵀ *ᵥ y) g)) • Lproj g) y := by
        simpa [smul_smul, mul_assoc] using
          ((hf g).hasDerivAt.comp_hasFDerivAt y hlin).const_mul (b g)
      exact hscalar.smul_const (fun k : Fin n ↦ A k g)
    simpa only [Finset.sum_fn] using hsum'
  refine hsum.congr_fderiv ?_
  ext h k
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, Lproj,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, smul_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [mulVec, dotProduct, vecMulVec_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Denominator-layout Jacobian matrix of
`z ↦ A *ᵥ (Matrix.diagonal (fun g ↦ f ((Pᵀ *ᵥ z) g)) *ᵥ b)` at `y` for general `A` and `P`. -/
theorem jacobian_mulVec_diagonal_transpose_mulVec {n p : ℕ}
    (A P : Matrix (Fin n) (Fin p) ℝ) (b : Fin p → ℝ) {f : ℝ → ℝ} {y : Fin n → ℝ}
    (hf : ∀ g : Fin p, DifferentiableAt ℝ f ((Pᵀ *ᵥ y) g)) :
    Matrix.of (fun i k : Fin n ↦
      fderiv ℝ (fun z ↦ A *ᵥ (Matrix.diagonal (fun g ↦ f ((Pᵀ *ᵥ z) g)) *ᵥ b))
        y (Pi.single i 1) k) =
      ∑ g : Fin p,
        (b g * deriv f ((Pᵀ *ᵥ y) g)) • Matrix.vecMulVec (fun i ↦ P i g) (fun k ↦ A k g) := by
  have hfd := (hasFDerivAt_mulVec_diagonal_transpose_mulVec A P b hf).fderiv
  ext i k
  rw [Matrix.of_apply, hfd]
  simp [Matrix.toLin'_apply, mulVec, dotProduct, vecMulVec_apply, Matrix.sum_apply,
    mul_assoc, mul_left_comm, mul_comm]

/-- Trace (divergence) of the Jacobian of
`z ↦ A *ᵥ (Matrix.diagonal (fun g ↦ f ((Pᵀ *ᵥ z) g)) *ᵥ b)` at `y` for general `A` and `P`. -/
theorem trace_jacobian_mulVec_diagonal_transpose_mulVec {n p : ℕ}
    (A P : Matrix (Fin n) (Fin p) ℝ) (b : Fin p → ℝ) {f : ℝ → ℝ} {y : Fin n → ℝ}
    (hf : ∀ g : Fin p, DifferentiableAt ℝ f ((Pᵀ *ᵥ y) g)) :
    (Matrix.of (fun i k : Fin n ↦
      fderiv ℝ (fun z ↦ A *ᵥ (Matrix.diagonal (fun g ↦ f ((Pᵀ *ᵥ z) g)) *ᵥ b))
        y (Pi.single i 1) k)).trace =
      ∑ g : Fin p, b g * deriv f ((Pᵀ *ᵥ y) g) * ((fun i ↦ P i g) ⬝ᵥ (fun k ↦ A k g)) := by
  rw [jacobian_mulVec_diagonal_transpose_mulVec A P b hf]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ ↦ (Finset.mul_sum _ _ _).symm

/-- Fréchet derivative of `z ↦ A *ᵥ (Matrix.diagonal (fun g ↦ f ((Pᵀ *ᵥ z) g)) *ᵥ b)` at `y`,
where `P = X * (gramMatrix X)⁻¹`. -/
theorem hasFDerivAt_mulVec_diagonal_weights {n p : ℕ}
    (A X : Matrix (Fin n) (Fin p) ℝ) (b : Fin p → ℝ) {f : ℝ → ℝ} {y : Fin n → ℝ}
    (hf : ∀ g : Fin p, DifferentiableAt ℝ f (((X * (gramMatrix X)⁻¹)ᵀ *ᵥ y) g)) :
    let P := X * (gramMatrix X)⁻¹
    HasFDerivAt
      (fun z : Fin n → ℝ ↦ A *ᵥ (Matrix.diagonal (fun g ↦ f ((Pᵀ *ᵥ z) g)) *ᵥ b))
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        (∑ g : Fin p,
          (b g * deriv f ((Pᵀ *ᵥ y) g)) • Matrix.vecMulVec (fun k ↦ A k g) (fun i ↦ P i g))))
      y :=
  hasFDerivAt_mulVec_diagonal_transpose_mulVec A (X * (gramMatrix X)⁻¹) b hf

/-- Denominator-layout Jacobian matrix identity for
`z ↦ A *ᵥ (Matrix.diagonal (fun g ↦ f ((Pᵀ *ᵥ z) g)) *ᵥ b)` at `y` with
`P = X * (gramMatrix X)⁻¹`. -/
theorem jacobian_mulVec_diagonal_weights {n p : ℕ}
    (A X : Matrix (Fin n) (Fin p) ℝ) (b : Fin p → ℝ) {f : ℝ → ℝ} {y : Fin n → ℝ}
    (hf : ∀ g : Fin p, DifferentiableAt ℝ f (((X * (gramMatrix X)⁻¹)ᵀ *ᵥ y) g)) :
    let P := X * (gramMatrix X)⁻¹
    Matrix.of (fun i k : Fin n ↦
      fderiv ℝ (fun z ↦ A *ᵥ (Matrix.diagonal (fun g ↦ f ((Pᵀ *ᵥ z) g)) *ᵥ b))
        y (Pi.single i 1) k) =
      ∑ g : Fin p,
        (b g * deriv f ((Pᵀ *ᵥ y) g)) • Matrix.vecMulVec (fun i ↦ P i g) (fun k ↦ A k g) :=
  jacobian_mulVec_diagonal_transpose_mulVec A (X * (gramMatrix X)⁻¹) b hf

/-- Trace of the Jacobian of `z ↦ A *ᵥ (Matrix.diagonal (fun g ↦ f ((Pᵀ *ᵥ z) g)) *ᵥ b)` at `y`
with `P = X * (gramMatrix X)⁻¹`. -/
theorem trace_jacobian_mulVec_diagonal_weights {n p : ℕ}
    (A X : Matrix (Fin n) (Fin p) ℝ) (b : Fin p → ℝ) {f : ℝ → ℝ} {y : Fin n → ℝ}
    (hf : ∀ g : Fin p, DifferentiableAt ℝ f (((X * (gramMatrix X)⁻¹)ᵀ *ᵥ y) g)) :
    let P := X * (gramMatrix X)⁻¹
    (Matrix.of (fun i k : Fin n ↦
      fderiv ℝ (fun z ↦ A *ᵥ (Matrix.diagonal (fun g ↦ f ((Pᵀ *ᵥ z) g)) *ᵥ b))
        y (Pi.single i 1) k)).trace =
      ∑ g : Fin p, b g * deriv f ((Pᵀ *ᵥ y) g) * ((fun i ↦ P i g) ⬝ᵥ (fun k ↦ A k g)) :=
  trace_jacobian_mulVec_diagonal_transpose_mulVec A (X * (gramMatrix X)⁻¹) b hf

/-! ### Normalized Gram Vector Derivative and Unit-Vector Projection -/

private lemma norm_toLp_sq_eq_dotProduct {m : ℕ} (u : Fin m → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp [dotProduct, sq]

private lemma inner_toLp_eq_dotProduct {m : ℕ} (u v : Fin m → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = u ⬝ᵥ v := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Fréchet derivative of `z ↦ (1 / ‖WithLp.toLp 2 (A *ᵥ z)‖) • ((Aᵀ * A) *ᵥ z)` at any `x` with
`‖WithLp.toLp 2 (A *ᵥ x)‖ ≠ 0`. -/
theorem hasFDerivAt_inv_norm_smul_gram_mulVec {n p : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ) {x : Fin p → ℝ}
    (hx : ‖WithLp.toLp 2 (A *ᵥ x)‖ ≠ 0) :
    let r := ‖WithLp.toLp 2 (A *ᵥ x)‖
    HasFDerivAt
      (fun z : Fin p → ℝ ↦ (1 / ‖WithLp.toLp 2 (A *ᵥ z)‖) • ((Aᵀ * A) *ᵥ z))
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        ((1 / r) • (Aᵀ * A) -
          (1 / r ^ 3) • Matrix.vecMulVec ((Aᵀ * A) *ᵥ x) ((Aᵀ * A) *ᵥ x))))
      x := by
  intro r
  have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
  let LA : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
      (LinearMap.toContinuousLinearMap (Matrix.toLin' A))
  have hnorm_sq :
      HasFDerivAt (fun z : Fin p → ℝ ↦ ‖WithLp.toLp 2 (A *ᵥ z)‖ ^ 2)
        (2 • (innerSL ℝ (WithLp.toLp 2 (A *ᵥ x))).comp LA) x :=
    LA.hasFDerivAt.norm_sq
  have hsqrt :
      HasFDerivAt (fun z : Fin p → ℝ ↦ Real.sqrt (‖WithLp.toLp 2 (A *ᵥ z)‖ ^ 2))
        ((1 / (2 * Real.sqrt (r ^ 2))) • (2 • (innerSL ℝ (WithLp.toLp 2 (A *ᵥ x))).comp LA)) x :=
    (Real.hasDerivAt_sqrt (sq_pos_of_pos hr_pos).ne').comp_hasFDerivAt x hnorm_sq
  have hnorm :
      HasFDerivAt (fun z : Fin p → ℝ ↦ ‖WithLp.toLp 2 (A *ᵥ z)‖)
        ((1 / r) • ((innerSL ℝ (WithLp.toLp 2 (A *ᵥ x))).comp LA)) x := by
    have hcongr :
        (fun z : Fin p → ℝ ↦ Real.sqrt (‖WithLp.toLp 2 (A *ᵥ z)‖ ^ 2)) =
          fun z ↦ ‖WithLp.toLp 2 (A *ᵥ z)‖ := by
      ext z; exact Real.sqrt_sq (norm_nonneg _)
    rw [hcongr, Real.sqrt_sq hr_pos.le] at hsqrt
    refine hsqrt.congr_fderiv ?_
    ext h
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    field_simp [hr_pos.ne']
  let LG : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (Aᵀ * A))
  have hprod := ((hasDerivAt_inv hr_pos.ne').comp_hasFDerivAt x hnorm).smul LG.hasFDerivAt
  have hfun_eq :
      (((fun y : ℝ ↦ y⁻¹) ∘ fun z : Fin p → ℝ ↦ ‖WithLp.toLp 2 (A *ᵥ z)‖) • ⇑LG) =
        fun z : Fin p → ℝ ↦ (1 / ‖WithLp.toLp 2 (A *ᵥ z)‖) • ((Aᵀ * A) *ᵥ z) := by
    ext z k; simp [LG, one_div]
  rw [hfun_eq] at hprod
  refine hprod.congr_fderiv ?_
  ext h k
  have hinner :
      ⟪WithLp.toLp 2 (A *ᵥ x), LA h⟫ = ((Aᵀ * A) *ᵥ x) ⬝ᵥ h := by
    change ⟪WithLp.toLp 2 (A *ᵥ x), WithLp.toLp 2 (A *ᵥ h)⟫ = ((Aᵀ * A) *ᵥ x) ⬝ᵥ h
    rw [inner_toLp_eq_dotProduct, dotProduct_mulVec, ← mulVec_transpose,
      Matrix.mulVec_mulVec]
  have hvec :
      (Matrix.vecMulVec ((Aᵀ * A) *ᵥ x) ((Aᵀ * A) *ᵥ x) *ᵥ h) k =
        (((Aᵀ * A) *ᵥ x) ⬝ᵥ h) * (((Aᵀ * A) *ᵥ x) k) := by
    simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  have hrhs :
      (((1 / r) • (Aᵀ * A) -
          (1 / r ^ 3) • Matrix.vecMulVec ((Aᵀ * A) *ᵥ x) ((Aᵀ * A) *ᵥ x)) *ᵥ h) k =
        (1 / r) * (((Aᵀ * A) *ᵥ h) k) -
          (1 / r ^ 3) * ((((Aᵀ * A) *ᵥ x) ⬝ᵥ h) * (((Aᵀ * A) *ᵥ x) k)) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, Pi.smul_apply, hvec, smul_eq_mul, smul_eq_mul]
  change (r⁻¹) * ((LG h) k) +
      ((-(r ^ 2)⁻¹) * ((1 / r) * ⟪WithLp.toLp 2 (A *ᵥ x), LA h⟫)) * ((LG x) k) =
    (((1 / r) • (Aᵀ * A) -
      (1 / r ^ 3) • Matrix.vecMulVec ((Aᵀ * A) *ᵥ x) ((Aᵀ * A) *ᵥ x)) *ᵥ h) k
  rw [hinner, hrhs]
  change r⁻¹ * (((Aᵀ * A) *ᵥ h) k) +
      ((-(r ^ 2)⁻¹) * ((1 / r) * (((Aᵀ * A) *ᵥ x) ⬝ᵥ h))) * (((Aᵀ * A) *ᵥ x) k) = _
  field_simp [hr_pos.ne']
  ring

/-- Fréchet derivative of `z ↦ (1 / ‖WithLp.toLp 2 (A *ᵥ z)‖) • ((Aᵀ * A) *ᵥ z)` at any `x` with
`A *ᵥ x ≠ 0`. -/
theorem hasFDerivAt_inv_norm_smul_gram_mulVec_of_ne_zero {n p : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ) {x : Fin p → ℝ} (hx : A *ᵥ x ≠ 0) :
    let r := ‖WithLp.toLp 2 (A *ᵥ x)‖
    HasFDerivAt
      (fun z : Fin p → ℝ ↦ (1 / ‖WithLp.toLp 2 (A *ᵥ z)‖) • ((Aᵀ * A) *ᵥ z))
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        ((1 / r) • (Aᵀ * A) -
          (1 / r ^ 3) • Matrix.vecMulVec ((Aᵀ * A) *ᵥ x) ((Aᵀ * A) *ᵥ x))))
      x := by
  apply hasFDerivAt_inv_norm_smul_gram_mulVec
  rw [norm_ne_zero_iff]
  exact fun h0 ↦ hx (by simpa using congr_arg WithLp.ofLp h0)

/-- Denominator-layout Jacobian matrix of `z ↦ (1 / ‖WithLp.toLp 2 (A *ᵥ z)‖) • ((Aᵀ * A) *ᵥ z)`
at any `x` with `‖WithLp.toLp 2 (A *ᵥ x)‖ ≠ 0`. -/
theorem jacobian_inv_norm_smul_gram_mulVec {n p : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ) {x : Fin p → ℝ}
    (hx : ‖WithLp.toLp 2 (A *ᵥ x)‖ ≠ 0) :
    let r := ‖WithLp.toLp 2 (A *ᵥ x)‖
    Matrix.of (fun i k : Fin p ↦
      fderiv ℝ (fun z : Fin p → ℝ ↦ (1 / ‖WithLp.toLp 2 (A *ᵥ z)‖) • ((Aᵀ * A) *ᵥ z))
        x (Pi.single i 1) k) =
      (1 / r) • (Aᵀ * A) -
        (1 / r ^ 3) • Matrix.vecMulVec ((Aᵀ * A) *ᵥ x) ((Aᵀ * A) *ᵥ x) := by
  intro r
  have hfd := (hasFDerivAt_inv_norm_smul_gram_mulVec A hx).fderiv
  have hsymm : ∀ i k : Fin p, (Aᵀ * A) k i = (Aᵀ * A) i k := fun i k ↦
    congr_fun (congr_fun (by rw [Matrix.transpose_mul, Matrix.transpose_transpose] :
      (Aᵀ * A)ᵀ = Aᵀ * A) i) k
  ext i k
  rw [Matrix.of_apply, hfd]
  change (((1 / r) • (Aᵀ * A) -
      (1 / r ^ 3) • Matrix.vecMulVec ((Aᵀ * A) *ᵥ x) ((Aᵀ * A) *ᵥ x)) *ᵥ Pi.single i 1) k = _
  rw [mulVec_single_one, Matrix.col_apply]
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, hsymm i k, smul_eq_mul]
  ring

/-- Fréchet derivative of unit-vector normalization `z ↦ (1 / ‖WithLp.toLp 2 z‖) • z` at any
nonzero vector `x : Fin m → ℝ`. -/
theorem hasFDerivAt_unitVec {m : ℕ} {x : Fin m → ℝ} (hx : x ≠ 0) :
    let r := ‖WithLp.toLp 2 x‖
    HasFDerivAt
      (fun z : Fin m → ℝ ↦ (1 / ‖WithLp.toLp 2 z‖) • z)
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        ((1 / r) • (1 : Matrix (Fin m) (Fin m) ℝ) - (1 / r ^ 3) • Matrix.vecMulVec x x)))
      x := by
  have h := hasFDerivAt_inv_norm_smul_gram_mulVec_of_ne_zero (1 : Matrix (Fin m) (Fin m) ℝ)
    (x := x) (by simpa using hx)
  simpa [Matrix.transpose_one, Matrix.one_mul, Matrix.one_mulVec] using h

private lemma smul_unitVecProj_mulVec_apply {m : ℕ} (w : ℝ) (x z : Fin m → ℝ) (i : Fin m) :
    let r := ‖WithLp.toLp 2 x‖
    ((w • ((1 / r) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      (1 / r ^ 3) • Matrix.vecMulVec x x)) *ᵥ z) i =
      w * ((1 / r) * z i - (1 / r ^ 3) * (x ⬝ᵥ z) * x i) := by
  intro r
  have hvec : (Matrix.vecMulVec x x *ᵥ z) i = (x ⬝ᵥ z) * x i := by
    simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hvec]
  simp only [smul_eq_mul]
  ring

/-- The scaled orthogonal projection `w • ((1 / r) • 1 - (1 / r ^ 3) • vecMulVec x x)` is
symmetric for all `w : ℝ` and `x : Fin m → ℝ`. -/
theorem isSymm_smul_unitVecProj {m : ℕ} (w : ℝ) (x : Fin m → ℝ) :
    let r := ‖WithLp.toLp 2 x‖
    (w • ((1 / r) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      (1 / r ^ 3) • Matrix.vecMulVec x x)).IsSymm := by
  intro r; ext i j
  simp [Matrix.transpose_apply, Matrix.one_apply, vecMulVec_apply, eq_comm, mul_comm]

/-- The scaled orthogonal projection `w • ((1 / r) • 1 - (1 / r ^ 3) • vecMulVec x x)` is
Hermitian for all `w : ℝ` and `x : Fin m → ℝ`. -/
theorem isHermitian_smul_unitVecProj {m : ℕ} (w : ℝ) (x : Fin m → ℝ) :
    let r := ‖WithLp.toLp 2 x‖
    (w • ((1 / r) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      (1 / r ^ 3) • Matrix.vecMulVec x x)).IsHermitian :=
  isSymm_smul_unitVecProj w x

/-- For `0 ≤ w` and `x ≠ 0`, the scaled unit-vector Jacobian
`w • ((1 / r) • 1 - (1 / r ^ 3) • vecMulVec x x)` is symmetric positive semidefinite. -/
theorem posSemidef_smul_unitVecProj {m : ℕ} {w : ℝ} (hw : 0 ≤ w) {x : Fin m → ℝ} (hx : x ≠ 0) :
    let r := ‖WithLp.toLp 2 x‖
    (w • ((1 / r) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      (1 / r ^ 3) • Matrix.vecMulVec x x)).PosSemidef := by
  intro r
  have hr_pos : 0 < r := norm_pos_iff.mpr fun h0 ↦ hx (by simpa using congr_arg WithLp.ofLp h0)
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_smul_unitVecProj w x) fun z ↦ ?_
  simp only [star_trivial]
  have hquad :
      z ⬝ᵥ ((w • ((1 / r) • (1 : Matrix (Fin m) (Fin m) ℝ) -
          (1 / r ^ 3) • Matrix.vecMulVec x x)) *ᵥ z) =
        (w / r ^ 3) * (r ^ 2 * (z ⬝ᵥ z) - (x ⬝ᵥ z) ^ 2) := by
    have hsum :
        z ⬝ᵥ ((w • ((1 / r) • (1 : Matrix (Fin m) (Fin m) ℝ) -
            (1 / r ^ 3) • Matrix.vecMulVec x x)) *ᵥ z) =
          ∑ i : Fin m,
            (w * (1 / r) * (z i * z i) - w * (1 / r ^ 3) * (x ⬝ᵥ z) * (z i * x i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_unitVecProj_mulVec_apply]
      ring
    rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change w * (1 / r) * (z ⬝ᵥ z) - w * (1 / r ^ 3) * (x ⬝ᵥ z) * (z ⬝ᵥ x) = _
    rw [dotProduct_comm z x]
    field_simp [hr_pos.ne']
  rw [hquad]
  refine mul_nonneg (div_nonneg hw (by positivity)) (sub_nonneg.mpr ?_)
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 z)
  have hsq : |⟪WithLp.toLp 2 x, WithLp.toLp 2 z⟫| ^ 2 ≤
      (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 z‖) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hcs)
  simpa [sq_abs, inner_toLp_eq_dotProduct, mul_pow, norm_toLp_sq_eq_dotProduct z] using hsq

/-- For any `w : ℝ` and `x ≠ 0`, `x` lies in the kernel of
`w • ((1 / r) • 1 - (1 / r ^ 3) • vecMulVec x x)`. -/
theorem smul_unitVecProj_mulVec_self {m : ℕ} (w : ℝ) {x : Fin m → ℝ} (hx : x ≠ 0) :
    let r := ‖WithLp.toLp 2 x‖
    (w • ((1 / r) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      (1 / r ^ 3) • Matrix.vecMulVec x x)) *ᵥ x = 0 := by
  intro r
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ hx (by simpa using congr_arg WithLp.ofLp h0)
  ext i
  rw [smul_unitVecProj_mulVec_apply, Pi.zero_apply, ← norm_toLp_sq_eq_dotProduct]
  change w * ((1 / r) * x i - (1 / r ^ 3) * r ^ 2 * x i) = 0
  field_simp [hr_ne]
  ring

/-- When `0 < w` and `x ≠ 0`, the kernel of
`w • ((1 / r) • 1 - (1 / r ^ 3) • vecMulVec x x)` equals the span `ℝ ∙ x`. -/
theorem smul_unitVecProj_mulVec_eq_zero_iff {m : ℕ} {w : ℝ} (hw : 0 < w)
    {x : Fin m → ℝ} (hx : x ≠ 0) (z : Fin m → ℝ) :
    let r := ‖WithLp.toLp 2 x‖
    (w • ((1 / r) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      (1 / r ^ 3) • Matrix.vecMulVec x x)) *ᵥ z = 0 ↔ z ∈ Submodule.span ℝ {x} := by
  intro r
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ hx (by simpa using congr_arg WithLp.ofLp h0)
  constructor
  · intro hz
    rw [Submodule.mem_span_singleton]
    refine ⟨(x ⬝ᵥ z) / r ^ 2, ?_⟩
    ext i
    have hi := congr_fun hz i
    rw [smul_unitVecProj_mulVec_apply, Pi.zero_apply] at hi
    have hi' : (1 / r) * z i - (1 / r ^ 3) * (x ⬝ᵥ z) * x i = 0 :=
      (mul_eq_zero.mp hi).resolve_left hw.ne'
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hr_ne] at hi' ⊢
    linarith
  · intro hz
    rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, smul_unitVecProj_mulVec_self w hx, smul_zero]

private lemma roots_X_sub_C_pow (a : ℝ) (k : ℕ) :
    ((X - C a : ℝ[X]) ^ k).roots = Multiset.replicate k a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Polynomial.roots_mul (mul_ne_zero
      (pow_ne_zero k (Polynomial.X_sub_C_ne_zero a)) (Polynomial.X_sub_C_ne_zero a)),
      ih, Polynomial.roots_X_sub_C, Multiset.replicate_succ, add_comm]
    rfl

/-- For any `w : ℝ` and nonzero `x : Fin m → ℝ`, the eigenvalue multiset of
`w • ((1 / r) • 1 - (1 / r ^ 3) • vecMulVec x x)` consists of `0` together with `m - 1` copies
of `w / r`. -/
theorem eigenvalues_smul_unitVecProj {m : ℕ} (w : ℝ) {x : Fin m → ℝ} (hx : x ≠ 0)
    (hH : (w • ((1 / ‖WithLp.toLp 2 x‖) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      (1 / ‖WithLp.toLp 2 x‖ ^ 3) • Matrix.vecMulVec x x)).IsHermitian) :
    Multiset.map hH.eigenvalues Finset.univ.val =
      {0} + Multiset.replicate (m - 1) (w / ‖WithLp.toLp 2 x‖) := by
  have hm : 1 ≤ m := by
    rcases m with _ | m
    · exact (hx (Subsingleton.elim x 0)).elim
    · exact Nat.succ_le_succ (Nat.zero_le m)
  let r := ‖WithLp.toLp 2 x‖
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ hx (by simpa using congr_arg WithLp.ofLp h0)
  have hxx : x ⬝ᵥ x = r ^ 2 := (norm_toLp_sq_eq_dotProduct x).symm
  let M := w • ((1 / r) • (1 : Matrix (Fin m) (Fin m) ℝ) - (1 / r ^ 3) • Matrix.vecMulVec x x)
  have hroots : Multiset.map hH.eigenvalues Finset.univ.val = M.charpoly.roots := by
    have h := hH.roots_charpoly_eq_eigenvalues.symm
    simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using h
  rw [hroots]
  by_cases hw0 : w = 0
  · subst hw0
    have hM0 : M = 0 := by simp [M]
    rw [hM0, Matrix.charpoly_zero, Fintype.card_fin]
    have hpow : (X : ℝ[X]) ^ m = (X - C 0) * (X - C 0) ^ (m - 1) := by
      simp [← pow_succ', Nat.sub_add_cancel hm]
    rw [hpow, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 0)
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 0))),
      Polynomial.roots_X_sub_C, roots_X_sub_C_pow, zero_div]
  · let s := -(w / r ^ 3)
    have hM_eq : M = Matrix.vecMulVec (s • x) x - Matrix.scalar (Fin m) (-(w / r)) := by
      ext i j
      simp only [M, s, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        vecMulVec_apply, Pi.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> ring
    have hcp : M.charpoly = (X - C 0) * (X - C (w / r)) ^ (m - 1) := by
      rw [hM_eq, Matrix.charpoly_sub_scalar, Matrix.charpoly_vecMulVec, Fintype.card_fin,
        smul_dotProduct, smul_eq_mul, hxx]
      have hsr : s * r ^ 2 = -(w / r) := by dsimp [s]; field_simp [hr_ne]
      rw [hsr]
      have hm_eq : X ^ m - (-(w / r) : ℝ) • X ^ (m - 1) =
          (X ^ (m - 1) : ℝ[X]) * (X + C (w / r)) := by
        have h1 : (X : ℝ[X]) ^ m = X ^ (m - 1) * X := by
          rw [← pow_succ, Nat.sub_add_cancel hm]
        rw [h1, Algebra.smul_def, ← Polynomial.C_eq_algebraMap, map_neg]
        ring
      rw [hm_eq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp, map_neg, map_zero, sub_zero]
      ring
    rw [hcp, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 0)
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (w / r)))),
      Polynomial.roots_X_sub_C, roots_X_sub_C_pow]

/-! ### Rank-Two Symmetric Perturbation Spectrum -/

/-- Symmetric rank-two perturbation of a scaled identity matrix,
`a • I + b • u uᵀ + c • (u vᵀ + v uᵀ)`. -/
def rankTwoPerturbMatrix {m : ℕ} (a b c : ℝ) (u v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  a • (1 : Matrix (Fin m) (Fin m) ℝ) + b • Matrix.vecMulVec u u +
    c • (Matrix.vecMulVec u v + Matrix.vecMulVec v u)

theorem rankTwoPerturbMatrix_def {m : ℕ} (a b c : ℝ) (u v : Fin m → ℝ) :
    rankTwoPerturbMatrix a b c u v =
      a • (1 : Matrix (Fin m) (Fin m) ℝ) + b • Matrix.vecMulVec u u +
        c • (Matrix.vecMulVec u v + Matrix.vecMulVec v u) := by
  rfl

@[simp, grind =]
theorem rankTwoPerturbMatrix_apply {m : ℕ} (a b c : ℝ) (u v : Fin m → ℝ) (i j : Fin m) :
    rankTwoPerturbMatrix a b c u v i j =
      a * (if i = j then 1 else 0) + b * (u i * u j) + c * (u i * v j + v i * u j) := by
  simp [rankTwoPerturbMatrix_def, Matrix.one_apply, vecMulVec_apply]
  ring

/-- Discriminant `4 c² ‖u‖₂² ‖v‖₂² + b² ‖u‖₂⁴ + 4 b c ‖u‖₂² (v ⬝ᵥ u)` of the restriction of
`rankTwoPerturbMatrix a b c u v` to `span {u, v}`. -/
noncomputable def rankTwoDiscriminant {m : ℕ} (b c : ℝ) (u v : Fin m → ℝ) : ℝ :=
  4 * c ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 +
    b ^ 2 * ‖WithLp.toLp 2 u‖ ^ 4 +
    4 * b * c * ‖WithLp.toLp 2 u‖ ^ 2 * (v ⬝ᵥ u)

theorem rankTwoDiscriminant_def {m : ℕ} (b c : ℝ) (u v : Fin m → ℝ) :
    rankTwoDiscriminant b c u v =
      4 * c ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 +
        b ^ 2 * ‖WithLp.toLp 2 u‖ ^ 4 +
        4 * b * c * ‖WithLp.toLp 2 u‖ ^ 2 * (v ⬝ᵥ u) := by
  rfl

@[simp, grind =]
theorem rankTwoDiscriminant_apply {m : ℕ} (b c : ℝ) (u v : Fin m → ℝ) :
    rankTwoDiscriminant b c u v =
      4 * c ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 +
        b ^ 2 * ‖WithLp.toLp 2 u‖ ^ 4 +
        4 * b * c * ‖WithLp.toLp 2 u‖ ^ 2 * (v ⬝ᵥ u) := by
  rfl

/-- `rankTwoPerturbMatrix a b c u v` is symmetric for all parameters `a, b, c` and vectors
`u, v`. -/
theorem rankTwoPerturbMatrix_isSymm {m : ℕ} (a b c : ℝ) (u v : Fin m → ℝ) :
    (rankTwoPerturbMatrix a b c u v).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, eq_comm, mul_comm, add_comm]

/-- `rankTwoPerturbMatrix a b c u v` is Hermitian for all parameters `a, b, c` and vectors
`u, v`. -/
theorem rankTwoPerturbMatrix_isHermitian {m : ℕ} (a b c : ℝ) (u v : Fin m → ℝ) :
    (rankTwoPerturbMatrix a b c u v).IsHermitian :=
  rankTwoPerturbMatrix_isSymm a b c u v

/-- The discriminant `rankTwoDiscriminant b c u v` is nonnegative for all `b, c : ℝ` and
`u, v : Fin m → ℝ`. -/
theorem rankTwoDiscriminant_nonneg {m : ℕ} (b c : ℝ) (u v : Fin m → ℝ) :
    0 ≤ rankTwoDiscriminant b c u v := by
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 v) (WithLp.toLp 2 u)
  have hsq : (v ⬝ᵥ u) ^ 2 ≤ ‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
    have h1 : |⟪WithLp.toLp 2 v, WithLp.toLp 2 u⟫| ^ 2 ≤
        (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact hcs)
    rw [sq_abs, inner_toLp_eq_dotProduct, mul_pow, mul_comm (‖WithLp.toLp 2 v‖ ^ 2)] at h1
    exact h1
  have hid :
      rankTwoDiscriminant b c u v =
        (b * ‖WithLp.toLp 2 u‖ ^ 2 + 2 * c * (v ⬝ᵥ u)) ^ 2 +
          4 * c ^ 2 * (‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 - (v ⬝ᵥ u) ^ 2) := by
    rw [rankTwoDiscriminant_apply]; ring
  rw [hid]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr hsq))

private lemma exists_unit_ortho_fin {m : ℕ} (hm : 2 ≤ m)
    (e₁ : EuclideanSpace ℝ (Fin m)) (he₁ : ‖e₁‖ = 1) :
    ∃ e₂ : EuclideanSpace ℝ (Fin m), ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let δ₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₀ 1
  let δ₁ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₁ 1
  let z₀ : EuclideanSpace ℝ (Fin m) := δ₀ - ⟪e₁, δ₀⟫ • e₁
  let z₁ : EuclideanSpace ℝ (Fin m) := δ₁ - ⟪e₁, δ₁⟫ • e₁
  have hz₀_orth : ⟪e₁, z₀⟫ = 0 := by simp [z₀, inner_sub_right, inner_smul_right, he₁]
  have hz₁_orth : ⟪e₁, z₁⟫ = 0 := by simp [z₁, inner_sub_right, inner_smul_right, he₁]
  by_cases hz₀ : z₀ ≠ 0
  · refine ⟨‖z₀‖⁻¹ • z₀, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₀)]
    · rw [inner_smul_right, hz₀_orth, mul_zero]
  · push Not at hz₀
    have hz₁ : z₁ ≠ 0 := by
      intro hz₁_zero
      have hδ₀ : δ₀ = ⟪e₁, δ₀⟫ • e₁ := sub_eq_zero.mp hz₀
      have hδ₁ : δ₁ = ⟪e₁, δ₁⟫ • e₁ := sub_eq_zero.mp hz₁_zero
      have h0 : (0 : ℝ) = ⟪δ₀, δ₁⟫ := by
        simp [δ₀, δ₁, EuclideanSpace.inner_single_left, hi₀₁]
      have hnorm0 : (1 : ℝ) = |⟪e₁, δ₀⟫| := by
        simpa [δ₀, norm_smul, he₁] using congr_arg norm hδ₀
      have hc0_ne : ⟪e₁, δ₀⟫ ≠ 0 := fun h ↦ by simp [h] at hnorm0
      rw [hδ₀, hδ₁, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he₁] at h0
      have hc1_zero : ⟪e₁, δ₁⟫ = 0 :=
        (mul_eq_zero.mp (by simpa using h0.symm : ⟪e₁, δ₀⟫ * ⟪e₁, δ₁⟫ = 0)).resolve_left hc0_ne
      rw [hc1_zero, zero_smul] at hδ₁
      have hnorm1 : ‖δ₁‖ = 0 := by simp [hδ₁]
      simp [δ₁] at hnorm1
    refine ⟨‖z₁‖⁻¹ • z₁, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₁)]
    · rw [inner_smul_right, hz₁_orth, mul_zero]

/-- Characteristic polynomial of `rankTwoPerturbMatrix a b c u v` for any `2 ≤ m`, `a b c : ℝ`,
and `u v : Fin m → ℝ`. -/
theorem charpoly_rankTwoPerturbMatrix {m : ℕ} (hm : 2 ≤ m) (a b c : ℝ) (u v : Fin m → ℝ) :
    let lam₁ := (1 / 2) * (2 * a + b * ‖WithLp.toLp 2 u‖ ^ 2 + 2 * c * (v ⬝ᵥ u)) +
      (1 / 2) * Real.sqrt (rankTwoDiscriminant b c u v)
    let lam₃ := (1 / 2) * (2 * a + b * ‖WithLp.toLp 2 u‖ ^ 2 + 2 * c * (v ⬝ᵥ u)) -
      (1 / 2) * Real.sqrt (rankTwoDiscriminant b c u v)
    (rankTwoPerturbMatrix a b c u v).charpoly =
      (X - C lam₁) * (X - C lam₃) * (X - C a) ^ (m - 2) := by
  intro lam₁ lam₃
  classical
  let uE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 u
  let vE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  let r : ℝ := ‖uE‖
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have he₁_ex : ∃ e₁ : EuclideanSpace ℝ (Fin m), ‖e₁‖ = 1 ∧ uE = r • e₁ := by
    by_cases hu : uE = 0
    · exact ⟨EuclideanSpace.single i₀ 1, by simp, by simp [hu, r]⟩
    · refine ⟨r⁻¹ • uE, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
  rcases he₁_ex with ⟨e₁, he₁_norm, huE⟩
  let α : ℝ := ⟪e₁, vE⟫
  let w : EuclideanSpace ℝ (Fin m) := vE - α • e₁
  let β : ℝ := ‖w‖
  have hw_orth : ⟪e₁, w⟫ = 0 := by
    simp [w, α, inner_sub_right, inner_smul_right, he₁_norm]
  have he₂_ex : ∃ e₂ : EuclideanSpace ℝ (Fin m), ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ w = β • e₂ := by
    by_cases hw : w = 0
    · rcases exists_unit_ortho_fin hm e₁ he₁_norm with ⟨e₂, he₂_norm, he₁₂⟩
      exact ⟨e₂, he₂_norm, he₁₂, by simp [hw, β]⟩
    · refine ⟨β⁻¹ • w, ?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      · rw [inner_smul_right, hw_orth, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
  rcases he₂_ex with ⟨e₂, he₂_norm, he₁₂, hw_eq⟩
  have hvE : vE = α • e₁ + β • e₂ := by rw [← hw_eq]; simp [w]
  let s : Set (Fin m) := {i₀, i₁}
  let v₀ : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦ if i = i₀ then e₁ else e₂
  have hv₀_orth : Orthonormal ℝ (s.domRestrict v₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq, v₀]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [he₁_norm]
    · simp [hi₀₁, hi₀₁.symm, he₁₂]
    · simp [hi₀₁.symm, real_inner_comm, he₁₂]
    · simp [hi₀₁.symm, he₂_norm]
  rcases hv₀_orth.exists_orthonormalBasis_extension_of_card_eq (by simp) with ⟨B, hB⟩
  have hB₀ : B i₀ = e₁ := by simpa [v₀] using hB i₀ (by simp [s])
  have hB₁ : B i₁ = e₂ := by simpa [v₀, hi₀₁.symm] using hB i₁ (by simp [s])
  let Q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k j ↦ (B j).ofLp k
  have hB_inner : ∀ i j : Fin m, ((B i).ofLp ⬝ᵥ (B j).ofLp) = if i = j then 1 else 0 := by
    intro i j
    rw [← inner_toLp_eq_dotProduct]
    exact orthonormal_iff_ite.mp B.orthonormal i j
  have hQtQ : Qᵀ * Q = 1 := by
    ext i j; simpa [Q, Matrix.mul_apply, Matrix.one_apply, dotProduct] using hB_inner i j
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have hQ_det : Q.det ≠ 0 := fun h0 ↦ by
    have := congr_arg Matrix.det hQtQ
    rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  let P_mat := rankTwoPerturbMatrix a b c u v
  have hP_sim : P_mat.charpoly = (Qᵀ * P_mat * Q).charpoly := by
    apply Matrix.charpoly_eq_of_mul_eq_mul hQ_det
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQt, Matrix.one_mul]
  let PS : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![a + b * r ^ 2 + 2 * c * r * α, c * r * β], ![c * r * β, a]]
  let eFin : Fin 2 ⊕ Fin (m - 2) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (by omega : 2 + (m - 2) = m))
  have heFin_inl0 : eFin (Sum.inl 0) = i₀ := by ext; simp [eFin, i₀]
  have heFin_inl1 : eFin (Sum.inl 1) = i₁ := by ext; simp [eFin, i₁]
  have heFin_inr_ne0 : ∀ k : Fin (m - 2), eFin (Sum.inr k) ≠ i₀ := fun k hk ↦ by
    have := congr_arg Fin.val hk; simp [eFin, i₀] at this
  have heFin_inr_ne1 : ∀ k : Fin (m - 2), eFin (Sum.inr k) ≠ i₁ := fun k hk ↦ by
    have := congr_arg Fin.val hk; simp [eFin, i₁] at this; omega
  have hu_dot : ∀ j : Fin m, u ⬝ᵥ (B j).ofLp = r * (if j = i₀ then 1 else 0) := by
    intro j
    rw [← inner_toLp_eq_dotProduct]
    change ⟪uE, B j⟫ = _
    rw [huE, ← hB₀, inner_smul_left, orthonormal_iff_ite.mp B.orthonormal i₀ j]
    simp [eq_comm]
  have hv_dot : ∀ j : Fin m,
      v ⬝ᵥ (B j).ofLp = α * (if j = i₀ then 1 else 0) + β * (if j = i₁ then 1 else 0) := by
    intro j
    rw [← inner_toLp_eq_dotProduct]
    change ⟪vE, B j⟫ = _
    rw [hvE, ← hB₀, ← hB₁, inner_add_left, inner_smul_left, inner_smul_left,
      orthonormal_iff_ite.mp B.orthonormal i₀ j, orthonormal_iff_ite.mp B.orthonormal i₁ j]
    simp [eq_comm]
  have hP_mulVec : ∀ z : Fin m → ℝ,
      P_mat *ᵥ z = a • z + (b * (u ⬝ᵥ z) + c * (v ⬝ᵥ z)) • u + (c * (u ⬝ᵥ z)) • v := by
    intro z; ext k
    simp only [P_mat, mulVec, dotProduct, rankTwoPerturbMatrix_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hsum :
        (∑ l : Fin m,
          (a * (if k = l then 1 else 0) + b * (u k * u l) + c * (u k * v l + v k * u l)) * z l) =
          (∑ l : Fin m, if k = l then a * z l else 0) +
            (b * u k) * (∑ l : Fin m, u l * z l) +
            (c * u k) * (∑ l : Fin m, v l * z l) +
            (c * v k) * (∑ l : Fin m, u l * z l) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs <;> ring
    rw [hsum, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hentry : ∀ i j : Fin m,
      (Qᵀ * P_mat * Q) i j =
        a * (if i = j then 1 else 0) +
          b * ((u ⬝ᵥ (B i).ofLp) * (u ⬝ᵥ (B j).ofLp)) +
          c * ((u ⬝ᵥ (B i).ofLp) * (v ⬝ᵥ (B j).ofLp) +
            (v ⬝ᵥ (B i).ofLp) * (u ⬝ᵥ (B j).ofLp)) := by
    intro i j
    have hquad : (Qᵀ * P_mat * Q) i j = (B i).ofLp ⬝ᵥ (P_mat *ᵥ (B j).ofLp) := by
      rw [Matrix.mul_assoc]
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct, mulVec]
    rw [hquad, hP_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, hB_inner i j, dotProduct_comm (B i).ofLp u, dotProduct_comm (B i).ofLp v,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hblocks :
      Matrix.reindex eFin.symm eFin.symm (Qᵀ * P_mat * Q) =
        Matrix.fromBlocks PS 0 0 (a • (1 : Matrix (Fin (m - 2)) (Fin (m - 2)) ℝ)) := by
    ext x y
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, hentry,
      hu_dot, hv_dot, eFin.injective.eq_iff]
    rcases x with ix | kx <;> rcases y with iy | ky
    · fin_cases ix <;> fin_cases iy <;>
        simp [heFin_inl0, heFin_inl1, hi₀₁, hi₀₁.symm, PS] <;> ring
    · fin_cases ix <;>
        simp [heFin_inl0, heFin_inl1, heFin_inr_ne0 ky, heFin_inr_ne1 ky]
    · fin_cases iy <;>
        simp [heFin_inl0, heFin_inl1, heFin_inr_ne0 kx, heFin_inr_ne1 kx]
    · simp [heFin_inr_ne0 kx, heFin_inr_ne1 kx, heFin_inr_ne0 ky, heFin_inr_ne1 ky,
        Matrix.one_apply]
  have hcp_blocks :
      (Qᵀ * P_mat * Q).charpoly =
        PS.charpoly * (a • (1 : Matrix (Fin (m - 2)) (Fin (m - 2)) ℝ)).charpoly := by
    rw [← Matrix.charpoly_reindex eFin.symm (Qᵀ * P_mat * Q), hblocks,
      Matrix.charpoly_fromBlocks_zero₁₂]
  have hcp_id :
      (a • (1 : Matrix (Fin (m - 2)) (Fin (m - 2)) ℝ)).charpoly = (X - C a) ^ (m - 2) := by
    have hdiag : (a • (1 : Matrix (Fin (m - 2)) (Fin (m - 2)) ℝ)) =
        Matrix.diagonal (fun _ ↦ a) := by ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [hdiag, Matrix.charpoly_diagonal]; simp
  have hrα : r * α = v ⬝ᵥ u := by
    rw [← inner_toLp_eq_dotProduct, real_inner_comm]
    change r * ⟪e₁, vE⟫ = ⟪uE, vE⟫
    rw [huE, inner_smul_left]; simp
  have hαβ : α ^ 2 + β ^ 2 = ‖vE‖ ^ 2 := by
    have hnorm : ‖vE‖ ^ 2 = ‖α • e₁ + w‖ ^ 2 := by simp [w]
    rw [hnorm, @norm_add_sq_real (EuclideanSpace ℝ (Fin m)) _ _ (α • e₁) w,
      inner_smul_left, hw_orth, norm_smul, he₁_norm]
    simp [sq_abs, β]
  have hsqrt_sq : (Real.sqrt (rankTwoDiscriminant b c u v)) ^ 2 =
      (b * r ^ 2 + 2 * c * r * α) ^ 2 + 4 * c ^ 2 * r ^ 2 * β ^ 2 := by
    rw [Real.sq_sqrt (rankTwoDiscriminant_nonneg b c u v), rankTwoDiscriminant_apply,
      ← hrα, ← hαβ]
    change 4 * c ^ 2 * r ^ 2 * (α ^ 2 + β ^ 2) + b ^ 2 * r ^ 4 + 4 * b * c * r ^ 2 * (r * α) = _
    ring
  have hcp_PS : PS.charpoly = (X - C lam₁) * (X - C lam₃) := by
    have hdet : PS.charpoly =
        (X - C (a + b * r ^ 2 + 2 * c * r * α)) * (X - C a) - C (c * r * β) * C (c * r * β) := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp [PS, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
    have hsum : lam₁ + lam₃ = 2 * a + b * r ^ 2 + 2 * c * r * α := by
      simp only [lam₁, lam₃, ← hrα]; ring
    have hprod : lam₁ * lam₃ = a * (a + b * r ^ 2 + 2 * c * r * α) - (c * r * β) ^ 2 := by
      have hmul : lam₁ * lam₃ =
          (1 / 4) * ((2 * a + b * r ^ 2 + 2 * c * r * α) ^ 2 -
            (Real.sqrt (rankTwoDiscriminant b c u v)) ^ 2) := by
        simp only [lam₁, lam₃, ← hrα]; ring
      rw [hmul, hsqrt_sq]; ring
    have hpoly : (X - C lam₁) * (X - C lam₃) = X ^ 2 - C (lam₁ + lam₃) * X + C (lam₁ * lam₃) := by
      simp only [map_add, map_mul]; ring
    rw [hdet, hpoly, hsum, hprod]
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat]
    ring
  rw [hP_sim, hcp_blocks, hcp_PS, hcp_id]

/-- Complete eigenvalue multiset of `rankTwoPerturbMatrix a b c u v` for any `2 ≤ m`,
`a b c : ℝ`, and `u v : Fin m → ℝ`. -/
theorem eigenvalues_rankTwoPerturbMatrix {m : ℕ} (hm : 2 ≤ m) (a b c : ℝ) (u v : Fin m → ℝ)
    (hP : (rankTwoPerturbMatrix a b c u v).IsHermitian) :
    let lam₁ := (1 / 2) * (2 * a + b * ‖WithLp.toLp 2 u‖ ^ 2 + 2 * c * (v ⬝ᵥ u)) +
      (1 / 2) * Real.sqrt (rankTwoDiscriminant b c u v)
    let lam₃ := (1 / 2) * (2 * a + b * ‖WithLp.toLp 2 u‖ ^ 2 + 2 * c * (v ⬝ᵥ u)) -
      (1 / 2) * Real.sqrt (rankTwoDiscriminant b c u v)
    Multiset.map hP.eigenvalues Finset.univ.val = {lam₁, lam₃} + Multiset.replicate (m - 2) a := by
  intro lam₁ lam₃
  have hroots : Multiset.map hP.eigenvalues Finset.univ.val =
      (rankTwoPerturbMatrix a b c u v).charpoly.roots := by
    simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using
      hP.roots_charpoly_eq_eigenvalues.symm
  rw [hroots, charpoly_rankTwoPerturbMatrix hm a b c u v]
  have hne1 : (X - C lam₁ : ℝ[X]) * (X - C lam₃) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero lam₁) (Polynomial.X_sub_C_ne_zero lam₃)
  have hne2 : ((X - C a : ℝ[X]) ^ (m - 2)) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a)
  rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2),
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero lam₁)
      (Polynomial.X_sub_C_ne_zero lam₃)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, roots_X_sub_C_pow]
  rfl

/-! ### Group-Penalty Path Discriminant Sign Analysis -/

/-- Group-penalty discriminant `(w² / ‖u‖₂⁶) (-3 γ² (u ⬝ᵥ v)² + 2 γ ‖u‖₂² (u ⬝ᵥ v) +
4 γ² ‖u‖₂² ‖v‖₂² + ‖u‖₂⁴)`. -/
noncomputable def groupPathDiscriminant {m : ℕ} (γ w : ℝ) (u v : Fin m → ℝ) : ℝ :=
  (w ^ 2 / ‖WithLp.toLp 2 u‖ ^ 6) *
    (-3 * γ ^ 2 * (u ⬝ᵥ v) ^ 2 +
      2 * γ * ‖WithLp.toLp 2 u‖ ^ 2 * (u ⬝ᵥ v) +
      4 * γ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 +
      ‖WithLp.toLp 2 u‖ ^ 4)

theorem groupPathDiscriminant_def {m : ℕ} (γ w : ℝ) (u v : Fin m → ℝ) :
    groupPathDiscriminant γ w u v =
      (w ^ 2 / ‖WithLp.toLp 2 u‖ ^ 6) *
        (-3 * γ ^ 2 * (u ⬝ᵥ v) ^ 2 +
          2 * γ * ‖WithLp.toLp 2 u‖ ^ 2 * (u ⬝ᵥ v) +
          4 * γ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 +
          ‖WithLp.toLp 2 u‖ ^ 4) := by
  rfl

@[simp, grind =]
theorem groupPathDiscriminant_apply {m : ℕ} (γ w : ℝ) (u v : Fin m → ℝ) :
    groupPathDiscriminant γ w u v =
      (w ^ 2 / ‖WithLp.toLp 2 u‖ ^ 6) *
        (-3 * γ ^ 2 * (u ⬝ᵥ v) ^ 2 +
          2 * γ * ‖WithLp.toLp 2 u‖ ^ 2 * (u ⬝ᵥ v) +
          4 * γ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 +
          ‖WithLp.toLp 2 u‖ ^ 4) := by
  rfl

private lemma groupPathQuadratic_decomp {m : ℕ} (γ : ℝ) (u v : Fin m → ℝ) :
    -3 * γ ^ 2 * (u ⬝ᵥ v) ^ 2 + 2 * γ * ‖WithLp.toLp 2 u‖ ^ 2 * (u ⬝ᵥ v) +
        4 * γ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 +
        ‖WithLp.toLp 2 u‖ ^ 4 =
      3 * γ ^ 2 * (‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 - (u ⬝ᵥ v) ^ 2) +
        2 * γ * ‖WithLp.toLp 2 u‖ ^ 2 * (u ⬝ᵥ v + ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) +
        ‖WithLp.toLp 2 u‖ ^ 2 * (γ * ‖WithLp.toLp 2 v‖ - ‖WithLp.toLp 2 u‖) ^ 2 := by
  ring

/-- For `0 ≤ γ`, `groupPathDiscriminant γ w u v` is nonnegative for all `w : ℝ` and
`u, v : Fin m → ℝ`. -/
theorem groupPathDiscriminant_nonneg {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (w : ℝ) (u v : Fin m → ℝ) :
    0 ≤ groupPathDiscriminant γ w u v := by
  rw [groupPathDiscriminant_apply, groupPathQuadratic_decomp]
  let r := ‖WithLp.toLp 2 u‖
  let s := ‖WithLp.toLp 2 v‖
  have hcs : |u ⬝ᵥ v| ≤ r * s := by
    simpa [inner_toLp_eq_dotProduct, r, s] using
      abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  have h1 : 0 ≤ r ^ 2 * s ^ 2 - (u ⬝ᵥ v) ^ 2 := by
    rw [sub_nonneg]
    have hsq : |u ⬝ᵥ v| ^ 2 ≤ (r * s) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact hcs)
    simpa [sq_abs, mul_pow] using hsq
  have h2 : 0 ≤ u ⬝ᵥ v + r * s := by
    have := neg_le_of_abs_le hcs; linarith
  refine mul_nonneg (div_nonneg (sq_nonneg w) (pow_nonneg (norm_nonneg _) 6)) ?_
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) h1) (mul_nonneg (by positivity) h2))
    (mul_nonneg (sq_nonneg r) (sq_nonneg _))

/-- For `0 < γ`, `0 < w`, and `u ≠ 0`, `groupPathDiscriminant γ w u v` is strictly positive unless
`v ≠ 0`, `u ⬝ᵥ v = -‖u‖₂ ‖v‖₂`, and `γ ‖v‖₂ = ‖u‖₂`. -/
theorem groupPathDiscriminant_pos_iff {m : ℕ} {γ w : ℝ} {u v : Fin m → ℝ}
    (hγ : 0 < γ) (hw : 0 < w) (hu : u ≠ 0) :
    0 < groupPathDiscriminant γ w u v ↔
      ¬ (v ≠ 0 ∧ u ⬝ᵥ v = -‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ ∧
        γ * ‖WithLp.toLp 2 v‖ = ‖WithLp.toLp 2 u‖) := by
  let r := ‖WithLp.toLp 2 u‖
  let s := ‖WithLp.toLp 2 v‖
  have hr_pos : 0 < r := norm_pos_iff.mpr fun h0 ↦ hu (by simpa using congr_arg WithLp.ofLp h0)
  have hcs : |u ⬝ᵥ v| ≤ r * s := by
    simpa [inner_toLp_eq_dotProduct, r, s] using
      abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  have h1 : 0 ≤ r ^ 2 * s ^ 2 - (u ⬝ᵥ v) ^ 2 := by
    rw [sub_nonneg]
    have hsq : |u ⬝ᵥ v| ^ 2 ≤ (r * s) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact hcs)
    simpa [sq_abs, mul_pow] using hsq
  have h2 : 0 ≤ u ⬝ᵥ v + r * s := by
    have := neg_le_of_abs_le hcs; linarith
  have hnonneg := groupPathDiscriminant_nonneg hγ.le w u v
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ hdeg ↦ hne ?_, fun hndeg ↦ ⟨hnonneg, fun hzero ↦ hndeg ?_⟩⟩
  · rcases hdeg with ⟨_, hdot, hγs⟩
    rw [groupPathDiscriminant_apply, groupPathQuadratic_decomp, hdot, hγs]
    ring
  · have hzero' := hzero.symm
    rw [groupPathDiscriminant_apply, groupPathQuadratic_decomp] at hzero'
    have hpref : 0 < w ^ 2 / r ^ 6 := by positivity
    have hsum_zero :
        3 * γ ^ 2 * (r ^ 2 * s ^ 2 - (u ⬝ᵥ v) ^ 2) +
          2 * γ * r ^ 2 * (u ⬝ᵥ v + r * s) +
          r ^ 2 * (γ * s - r) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero').resolve_left hpref.ne'
    have ht1 : 0 ≤ 3 * γ ^ 2 * (r ^ 2 * s ^ 2 - (u ⬝ᵥ v) ^ 2) := mul_nonneg (by positivity) h1
    have ht2 : 0 ≤ 2 * γ * r ^ 2 * (u ⬝ᵥ v + r * s) := mul_nonneg (by positivity) h2
    have ht3 : 0 ≤ r ^ 2 * (γ * s - r) ^ 2 := mul_nonneg (sq_nonneg r) (sq_nonneg _)
    have hγs_zero : r ^ 2 * (γ * s - r) ^ 2 = 0 := by linarith
    have hγs : γ * s = r :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hγs_zero).resolve_left (pow_ne_zero 2 hr_pos.ne')))
    have hdot_zero : 2 * γ * r ^ 2 * (u ⬝ᵥ v + r * s) = 0 := by linarith
    have hdot : u ⬝ᵥ v = -r * s := by
      have h2γr : 2 * γ * r ^ 2 ≠ 0 := by positivity
      have := (mul_eq_zero.mp hdot_zero).resolve_left h2γr
      linarith
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      have hs0 : s = 0 := by simp [s, hv0]
      rw [hs0, mul_zero] at hγs
      exact hr_pos.ne' hγs.symm
    exact ⟨hv_ne, hdot, hγs⟩

/-- Equivalent vector characterization of strict positivity of `groupPathDiscriminant γ w u v`:
for `0 < γ`, `0 < w`, and `u ≠ 0`, `0 < groupPathDiscriminant γ w u v ↔ v ≠ -(1 / γ) • u`. -/
theorem groupPathDiscriminant_pos_iff_ne_neg_inv_smul {m : ℕ} {γ w : ℝ} {u v : Fin m → ℝ}
    (hγ : 0 < γ) (hw : 0 < w) (hu : u ≠ 0) :
    0 < groupPathDiscriminant γ w u v ↔ v ≠ -(1 / γ) • u := by
  rw [groupPathDiscriminant_pos_iff hγ hw hu]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨_, hdot, hγs⟩
    have hs : ‖WithLp.toLp 2 v‖ = (1 / γ) * ‖WithLp.toLp 2 u‖ := by
      field_simp [hγ.ne']
      linarith
    have hnorm_sum : ‖WithLp.toLp 2 v + (1 / γ) • WithLp.toLp 2 u‖ ^ 2 = 0 := by
      rw [@norm_add_sq_real (EuclideanSpace ℝ (Fin m)) _ _ (WithLp.toLp 2 v)
        ((1 / γ) • WithLp.toLp 2 u), inner_smul_right, real_inner_comm,
        inner_toLp_eq_dotProduct, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / γ),
        hdot, hs]
      ring
    have hsum_zero : WithLp.toLp 2 v + (1 / γ) • WithLp.toLp 2 u = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sum)
    ext i
    have hi := congr_fun (congr_arg WithLp.ofLp hsum_zero) i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  · rintro rfl
    have hinv_pos : 0 < 1 / γ := one_div_pos.mpr hγ
    have hs : ‖WithLp.toLp 2 (-(1 / γ) • u)‖ = (1 / γ) * ‖WithLp.toLp 2 u‖ := by
      change ‖-(1 / γ) • WithLp.toLp 2 u‖ = (1 / γ) * ‖WithLp.toLp 2 u‖
      rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hinv_pos.le]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have hc_ne : -(1 / γ) ≠ 0 := neg_ne_zero.mpr hinv_pos.ne'
      exact hu ((smul_eq_zero.mp h0).resolve_left hc_ne)
    · have hdot_u : u ⬝ᵥ (-(1 / γ) • u) = -(1 / γ) * (u ⬝ᵥ u) := by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs, hdot_u, ← norm_toLp_sq_eq_dotProduct]
      ring
    · rw [hs]
      field_simp [hγ.ne']

/-! ### Spectral Trace Decomposition and Positivity Criterion -/

/-- For any orthonormal eigenbasis `v` of `A` with eigenvalues `lam`,
`(A * B).trace = ∑ i, lam i * (v i ⬝ᵥ (B *ᵥ v i))`. -/
theorem trace_mul_eq_sum_eigenbasis {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    {v : Fin m → Fin m → ℝ} {lam : Fin m → ℝ}
    (hv : Orthonormal ℝ (fun i : Fin m ↦ WithLp.toLp 2 (v i)))
    (heig : ∀ i : Fin m, A *ᵥ v i = lam i • v i) :
    (A * B).trace = ∑ i : Fin m, lam i * (v i ⬝ᵥ (B *ᵥ v i)) := by
  let V : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k i ↦ v i k
  have hVtV : Vᵀ * V = 1 := by
    ext i j
    have h := orthonormal_iff_ite.mp hv i j
    rw [inner_toLp_eq_dotProduct] at h
    simpa [V, Matrix.mul_apply, Matrix.one_apply, dotProduct] using h
  have hVVt : V * Vᵀ = 1 := mul_eq_one_comm.mp hVtV
  have hAV : A * V = V * Matrix.diagonal lam := by
    ext k i
    simpa [V, Matrix.mul_apply, mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using
      congr_fun (heig i) k
  have hA_decomp : A = V * Matrix.diagonal lam * Vᵀ := by
    calc
      A = A * (V * Vᵀ) := by rw [hVVt, Matrix.mul_one]
      _ = (A * V) * Vᵀ := by rw [Matrix.mul_assoc]
      _ = V * Matrix.diagonal lam * Vᵀ := by rw [hAV]
  have hVBV : ∀ i : Fin m, (Vᵀ * (B * V)) i i = v i ⬝ᵥ (B *ᵥ v i) := by
    intro i
    simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct, mulVec]
  calc
    (A * B).trace = (V * (Matrix.diagonal lam * (Vᵀ * B))).trace := by
      rw [hA_decomp]; simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal lam * (Vᵀ * (B * V))).trace := by
      rw [Matrix.trace_mul_comm V, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = ∑ i : Fin m, lam i * (v i ⬝ᵥ (B *ᵥ v i)) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.diagonal_mul, hVBV]

/-- For any orthonormal eigenbasis `v` of `A` with eigenvalues `lam`, `0 < (A * B).trace` holds
if and only if the weighted sum over positive eigenvalues strictly exceeds the magnitude-weighted
sum over negative eigenvalues. -/
theorem trace_mul_pos_iff_of_eigenbasis {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    {v : Fin m → Fin m → ℝ} {lam : Fin m → ℝ}
    (hv : Orthonormal ℝ (fun i : Fin m ↦ WithLp.toLp 2 (v i)))
    (heig : ∀ i : Fin m, A *ᵥ v i = lam i • v i) :
    0 < (A * B).trace ↔
      (∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 0), |lam i| * (v i ⬝ᵥ (B *ᵥ v i))) <
        ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < lam i), lam i * (v i ⬝ᵥ (B *ᵥ v i)) := by
  rw [trace_mul_eq_sum_eigenbasis A B hv heig]
  have hsplit :
      (∑ i : Fin m, lam i * (v i ⬝ᵥ (B *ᵥ v i))) =
        (∑ i ∈ Finset.univ.filter (fun i ↦ 0 < lam i), lam i * (v i ⬝ᵥ (B *ᵥ v i))) -
          (∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 0), |lam i| * (v i ⬝ᵥ (B *ᵥ v i))) := by
    rw [eq_sub_iff_add_eq]
    have hneg :
        (∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 0), |lam i| * (v i ⬝ᵥ (B *ᵥ v i))) =
          -∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 0), lam i * (v i ⬝ᵥ (B *ᵥ v i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [abs_of_neg (Finset.mem_filter.mp hi).2]; ring
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin m ↦ 0 < lam i))
        (Finset.univ.filter (fun i : Fin m ↦ lam i < 0)) :=
      Finset.disjoint_filter.mpr fun _ _ hpos hlt ↦ lt_asymm hpos hlt
    have hunion :
        (∑ i : Fin m, lam i * (v i ⬝ᵥ (B *ᵥ v i))) =
          (∑ i ∈ Finset.univ.filter (fun i ↦ 0 < lam i), lam i * (v i ⬝ᵥ (B *ᵥ v i))) +
            (∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 0), lam i * (v i ⬝ᵥ (B *ᵥ v i))) := by
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_lt] at hi
      simp [le_antisymm hi.1 hi.2]
    rw [hunion, hneg]
    ring
  rw [hsplit, sub_pos]

/-- Spectral trace formula `(A * B).trace = ∑ i, hA.eigenvalues i * (v_i ⬝ᵥ (B *ᵥ v_i))` for any
real symmetric (`IsHermitian`) matrix `A`. -/
theorem trace_mul_eq_sum_eigenvalues_quadForm {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (B : Matrix (Fin m) (Fin m) ℝ) :
    (A * B).trace =
      ∑ i : Fin m, hA.eigenvalues i * ((hA.eigenvectorBasis i).ofLp ⬝ᵥ
        (B *ᵥ (hA.eigenvectorBasis i).ofLp)) :=
  trace_mul_eq_sum_eigenbasis A B (by simp) fun i ↦ hA.mulVec_eigenvectorBasis i

/-- Sign-split eigenvalue criterion for `0 < (A * B).trace` using `hA.eigenvectorBasis` and
`hA.eigenvalues`. -/
theorem trace_mul_pos_iff_eigenvalues {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (B : Matrix (Fin m) (Fin m) ℝ) :
    0 < (A * B).trace ↔
      (∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i < 0),
          |hA.eigenvalues i| *
            ((hA.eigenvectorBasis i).ofLp ⬝ᵥ (B *ᵥ (hA.eigenvectorBasis i).ofLp))) <
        ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < hA.eigenvalues i),
          hA.eigenvalues i *
            ((hA.eigenvectorBasis i).ofLp ⬝ᵥ (B *ᵥ (hA.eigenvectorBasis i).ofLp)) :=
  trace_mul_pos_iff_of_eigenbasis A B (by simp) fun i ↦ hA.mulVec_eigenvectorBasis i

/-! ### Inverse Gram Diagonal Monotonicity and Push-Through Trace Reduction -/

/-- Every diagonal entry of the inverse Gram matrix `(gramMatrix X)⁻¹` is strictly positive
whenever `X` has injective `mulVec` (full column rank). -/
theorem inv_gramMatrix_diag_pos {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (j : κ) :
    0 < (gramMatrix X)⁻¹ j j :=
  ((posDef_gramMatrix_iff_injective X).mpr hX).inv.diag_pos

/-- Diagonal entries of the inverse Gram matrix are monotone with respect to column subset
inclusion `e : κ₁ ↪ κ₂` on any full-column-rank design matrix `X`. -/
theorem inv_gramMatrix_submatrix_diag_le {ι κ₁ κ₂ : Type*}
    [Fintype ι] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {X : Matrix ι κ₂ ℝ} (hX : Function.Injective X.mulVec) (e : κ₁ ↪ κ₂) (j : κ₁) :
    (gramMatrix (X.submatrix id e))⁻¹ j j ≤ (gramMatrix X)⁻¹ (e j) (e j) := by
  let G := gramMatrix X
  let Gsub := gramMatrix (X.submatrix id e)
  have hG : G.PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  have hGsub_eq : Gsub = G.submatrix e e := by ext a b; simp [Gsub, G, gramMatrix_apply]
  have hGsub : Gsub.PosDef := hGsub_eq ▸ hG.submatrix e.injective
  have hG_mul : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_isUnit_det _ |>.mp hG.isUnit)
  have hGsub_mul : Gsub * Gsub⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Gsub (isUnit_iff_isUnit_det _ |>.mp hGsub.isUnit)
  let E : Matrix κ₂ κ₁ ℝ := Matrix.of fun k a ↦ if k = e a then 1 else 0
  have hEGE : Eᵀ * G * E = Gsub := by
    ext a b
    rw [hGsub_eq]
    simp [E, Matrix.mul_apply, ite_mul, mul_ite]
  let v : κ₁ → ℝ := Gsub⁻¹ *ᵥ Pi.single j 1
  let u : κ₂ → ℝ := E *ᵥ v
  let w : κ₂ → ℝ := G⁻¹ *ᵥ Pi.single (e j) 1
  have hv_j : v j = Gsub⁻¹ j j := by simp [v]
  have hu_ej : u (e j) = Gsub⁻¹ j j := by
    have : u (e j) = v j := by simp [u, E, mulVec, dotProduct, e.injective.eq_iff]
    rw [this, hv_j]
  have hw_ej : w (e j) = G⁻¹ (e j) (e j) := by simp [w]
  have hGw : G *ᵥ w = Pi.single (e j) 1 := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, hG_mul, Matrix.one_mulVec]
  have hGsub_v : Gsub *ᵥ v = Pi.single j 1 := by
    dsimp [v]; rw [Matrix.mulVec_mulVec, hGsub_mul, Matrix.one_mulVec]
  have huGu : u ⬝ᵥ (G *ᵥ u) = Gsub⁻¹ j j := by
    calc
      (E *ᵥ v) ⬝ᵥ (G *ᵥ (E *ᵥ v)) = v ⬝ᵥ ((Eᵀ * G * E) *ᵥ v) := by
        conv_lhs => arg 1; rw [← vecMul_transpose E v]
        rw [← dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = v ⬝ᵥ (Gsub *ᵥ v) := by rw [hEGE]
      _ = v j := by rw [hGsub_v, dotProduct_single_one]
      _ = Gsub⁻¹ j j := hv_j
  have huGw : u ⬝ᵥ (G *ᵥ w) = Gsub⁻¹ j j := by rw [hGw, dotProduct_single_one, hu_ej]
  have hwGu : w ⬝ᵥ (G *ᵥ u) = Gsub⁻¹ j j := by
    have hsymm : Gᵀ = G := gramMatrix_transpose X
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm, huGw]
  have hwGw : w ⬝ᵥ (G *ᵥ w) = G⁻¹ (e j) (e j) := by rw [hGw, dotProduct_single_one, hw_ej]
  have hpsd : 0 ≤ (u - w) ⬝ᵥ (G *ᵥ (u - w)) := by
    simpa using hG.posSemidef.dotProduct_mulVec_nonneg (u - w)
  have hexpand : (u - w) ⬝ᵥ (G *ᵥ (u - w)) = G⁻¹ (e j) (e j) - Gsub⁻¹ j j := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      huGu, huGw, hwGu, hwGw]
    ring
  linarith

/-- For any `X_S`, positive semidefinite `P_S`, and `0 ≤ γ`, the `ι × ι` matrix
`1 + γ • (M_S * P_S * M_Sᵀ)` (with `M_S = X_S * (gramMatrix X_S)⁻¹`) is positive definite. -/
theorem posDef_one_add_smul_proj_perturbation {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X_S : Matrix ι κ ℝ) {P_S : Matrix κ κ ℝ} (hP : P_S.PosSemidef) {γ : ℝ} (hγ : 0 ≤ γ) :
    let G_S := gramMatrix X_S
    let M_S := X_S * G_S⁻¹
    (1 + γ • (M_S * P_S * M_Sᵀ)).PosDef := by
  intro G_S M_S
  have hB : (M_S * P_S * M_Sᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same M_S
  exact Matrix.PosDef.one.add_posSemidef (hB.smul hγ)

/-- When `X_S` has injective `mulVec`, `P_S` is positive semidefinite, and `0 ≤ γ`, the perturbed
Gram matrix `gramMatrix X_S + γ • P_S` is positive definite. -/
theorem posDef_gramMatrix_add_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X_S : Matrix ι κ ℝ} (hX : Function.Injective X_S.mulVec)
    {P_S : Matrix κ κ ℝ} (hP : P_S.PosSemidef) {γ : ℝ} (hγ : 0 ≤ γ) :
    (gramMatrix X_S + γ • P_S).PosDef :=
  ((posDef_gramMatrix_iff_injective X_S).mpr hX).add_posSemidef (hP.smul hγ)

/-- Push-through identity `(1 + γ • (M_S * P_S * M_Sᵀ))⁻¹ * M_S = X_S * (G_S + γ • P_S)⁻¹` for
any full-column-rank `X_S`, positive semidefinite `P_S`, and `0 ≤ γ`. -/
theorem one_add_smul_inv_mul_eq {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X_S : Matrix ι κ ℝ} (hX : Function.Injective X_S.mulVec)
    {P_S : Matrix κ κ ℝ} (hP : P_S.PosSemidef) {γ : ℝ} (hγ : 0 ≤ γ) :
    let G_S := gramMatrix X_S
    let M_S := X_S * G_S⁻¹
    let B := M_S * P_S * M_Sᵀ
    (1 + γ • B)⁻¹ * M_S = X_S * (G_S + γ • P_S)⁻¹ := by
  intro G_S M_S B
  have hG : G_S.PosDef := (posDef_gramMatrix_iff_injective X_S).mpr hX
  have hG_det : IsUnit G_S.det := isUnit_iff_isUnit_det _ |>.mp hG.isUnit
  have hLHS_det : IsUnit (1 + γ • B).det :=
    isUnit_iff_isUnit_det _ |>.mp (posDef_one_add_smul_proj_perturbation X_S hP hγ).isUnit
  have hRHS_det : IsUnit (G_S + γ • P_S).det :=
    isUnit_iff_isUnit_det _ |>.mp (posDef_gramMatrix_add_smul hX hP hγ).isUnit
  have hG_inv_symm : (G_S⁻¹)ᵀ = G_S⁻¹ := by
    have hH : G_S⁻¹.IsHermitian := hG.inv.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
  have hMtX : M_Sᵀ * X_S = 1 := by
    calc
      M_Sᵀ * X_S = (G_S⁻¹)ᵀ * X_Sᵀ * X_S := by simp [M_S, Matrix.transpose_mul]
      _ = G_S⁻¹ * G_S := by rw [hG_inv_symm, Matrix.mul_assoc, ← gramMatrix_def]
      _ = 1 := Matrix.nonsing_inv_mul G_S hG_det
  have hrel : (1 + γ • B) * X_S = M_S * (G_S + γ • P_S) := by
    calc
      (1 + γ • B) * X_S = X_S + γ • (M_S * P_S * (M_Sᵀ * X_S)) := by
        simp [B, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = X_S * (G_S⁻¹ * G_S) + γ • (M_S * P_S) := by
        rw [hMtX, Matrix.mul_one, Matrix.nonsing_inv_mul G_S hG_det, Matrix.mul_one]
      _ = M_S * (G_S + γ • P_S) := by
        simp [M_S, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
  calc
    (1 + γ • B)⁻¹ * M_S =
        (1 + γ • B)⁻¹ * (M_S * (G_S + γ • P_S)) * (G_S + γ • P_S)⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv (G_S + γ • P_S) hRHS_det, Matrix.mul_one]
    _ = ((1 + γ • B)⁻¹ * (1 + γ • B)) * X_S * (G_S + γ • P_S)⁻¹ := by
      rw [← hrel]
      simp only [Matrix.mul_assoc]
    _ = X_S * (G_S + γ • P_S)⁻¹ := by
      rw [Matrix.nonsing_inv_mul (1 + γ • B) hLHS_det, Matrix.one_mul]

/-- Trace reduction
`((1 + γ • B)⁻¹ * (M_S * Φ_S * R_right)).trace = ((G_S + γ • P_S)⁻¹ * Φ_S).trace`
for any matrix `Φ_S` and any left inverse `R_right` satisfying `R_right * X_S = 1`. -/
theorem trace_one_add_smul_inv_mul_eq {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X_S : Matrix ι κ ℝ} (hX : Function.Injective X_S.mulVec)
    {P_S : Matrix κ κ ℝ} (hP : P_S.PosSemidef) {γ : ℝ} (hγ : 0 ≤ γ)
    (Φ_S : Matrix κ κ ℝ) {R_right : Matrix κ ι ℝ} (hR : R_right * X_S = 1) :
    let G_S := gramMatrix X_S
    let M_S := X_S * G_S⁻¹
    let B := M_S * P_S * M_Sᵀ
    ((1 + γ • B)⁻¹ * (M_S * Φ_S * R_right)).trace = ((G_S + γ • P_S)⁻¹ * Φ_S).trace := by
  intro G_S M_S B
  calc
    ((1 + γ • B)⁻¹ * (M_S * Φ_S * R_right)).trace =
        ((((1 + γ • B)⁻¹ * M_S) * Φ_S) * R_right).trace := by
      simp only [Matrix.mul_assoc]
    _ = (((X_S * (G_S + γ • P_S)⁻¹) * Φ_S) * R_right).trace := by
      rw [one_add_smul_inv_mul_eq hX hP hγ]
    _ = (R_right * ((X_S * (G_S + γ • P_S)⁻¹) * Φ_S)).trace :=
      Matrix.trace_mul_comm _ R_right
    _ = ((R_right * X_S) * ((G_S + γ • P_S)⁻¹ * Φ_S)).trace := by
      simp only [Matrix.mul_assoc]
    _ = ((G_S + γ • P_S)⁻¹ * Φ_S).trace := by
      rw [hR, Matrix.one_mul]

end Papers.arxiv_2511_21595
