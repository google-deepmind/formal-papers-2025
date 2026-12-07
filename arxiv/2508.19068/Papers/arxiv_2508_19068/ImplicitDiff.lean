module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serban Cristian Tudosie, Alexander Denker,
   Zeljko Kereta, Simon Arridge, "Learning Binary Sampling Patterns for Single-Pixel Imaging
   using Bilevel Optimisation", arXiv:2508.19068 (v2), https://arxiv.org/abs/2508.19068v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_2508_19068.BilevelFormulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Implicit Differentiation, Neumann Series, and Jacobian-Free Backpropagation

This module formalizes the Fréchet calculus, fixed-point implicit differentiation, Neumann series
expansion, and Jacobian-Free Backpropagation (JFB) error analysis of Section II (Eqs. 8–10 and
Algorithm 1) of Tudosie, Denker, Kereta, and Arridge, *"Learning Binary Sampling Patterns for
Single-Pixel Imaging using Bilevel Optimisation"* (`arXiv:2508.19068v2`):

1. **Bilevel Chain Rule and Adjoint Representation** (Section II, Eq. 8): Fréchet chain rule for
   single-sample bilevel composition `θ ↦ L (xHat θ)`, Hilbert-space gradient rule
   `HasGradientAt (fun t ↦ L (xHat t)) (D.adjoint g) θ`, and its finite-dimensional matrix
   transpose representation `(D.adjoint g).ofLp = Mᵀ *ᵥ g.ofLp`.
2. **Fréchet Gradients and First-Order Optimality for the Lower-Level Problem** (Algorithm 1):
   genuine Euclidean gradients (`HasGradientAt`) for `sqLoss`, `(1 / 2) ‖A x - y‖₂²`, and
   `lowerLevelObjective`; first-order stationarity `lowerLevelGrad = 0` and fixed-point invariance
   `gradientStepOp = xHat` for every differentiable lower-level minimizer; and the exact coordinate
   derivative of `gradientStepOp` with respect to `α`.
3. **Implicit Differentiation of Fixed-Point Equations** (Section II, Eq. 9): genuine derivation
   of `D = J_x ∘ D + J_θ` and `(id - J_x) ∘ D = J_θ` in Banach spaces from local fixed-point
   invariance `∀ᶠ θ' in 𝓝 θ, xHat θ' = T (xHat θ', θ')`, inversion via arbitrary left inverse `R`
   or Banach contraction `‖J_x‖ < 1` (`Units.oneSub`), plus the corresponding matrix formulation.
4. **Neumann Series and Jacobian-Free Backpropagation (JFB)** (Section II, Eq. 10): partial
   Neumann sums `neumannPartialSumCLM`, geometric series convergence `HasSum (fun k ↦ J_x ^ k)`
   to `(1 - J_x)⁻¹`, order-`K` and zero-order (`K = 0`) operator-norm truncation bounds, and the
   exact JFB Jacobian error bound `‖D - J_θ‖ ≤ (‖J_x‖ / (1 - ‖J_x‖)) * ‖J_θ‖`.
5. **Concrete `2 × 2` Hadamard–Tikhonov End-to-End Witness**: explicit closed-form unique
   lower-level minimizer `xHat(α) = (2 / (2 + α)) • x`, contraction verification
   `‖J_x‖ = |1 - (2 + α) / L| < 1` for `L > (2 + α) / 2`, and recovery of the exact derivative
   `d(xHat)/dα = -(2 / (2 + α)²) • x` via `fderiv_fixedPoint_eq_oneSub_inv_comp`.

## Main declarations

* `Papers.arxiv_2508_19068.hasFDerivAt_bilevel_single`,
  `Papers.arxiv_2508_19068.hasGradientAt_bilevel_single`,
  `Papers.arxiv_2508_19068.adjoint_apply_eq_transpose_mulVec`
* `Papers.arxiv_2508_19068.hasGradientAt_sqLoss`,
  `Papers.arxiv_2508_19068.hasGradientAt_half_sqLoss_mulVec`,
  `Papers.arxiv_2508_19068.hasGradientAt_lowerLevelObjective`,
  `Papers.arxiv_2508_19068.lowerLevelGrad_eq_zero_of_isLowerLevelMinimizer`,
  `Papers.arxiv_2508_19068.gradientStepOp_eq_self_of_isLowerLevelMinimizer`,
  `Papers.arxiv_2508_19068.hasDerivAt_gradientStepOp_alpha`
* `Papers.arxiv_2508_19068.hasFDerivAt_fixedPoint_equation`,
  `Papers.arxiv_2508_19068.fderiv_fixedPoint_eq_inv_comp`,
  `Papers.arxiv_2508_19068.fderiv_fixedPoint_eq_oneSub_inv_comp`,
  `Papers.arxiv_2508_19068.matrix_fixedPoint_eq_inv_mul`,
  `Papers.arxiv_2508_19068.toMatrix_fderiv_fixedPoint_eq`
* `Papers.arxiv_2508_19068.neumannPartialSumCLM`,
  `Papers.arxiv_2508_19068.hasSum_neumann_inv_one_sub`,
  `Papers.arxiv_2508_19068.tsum_neumann_inv_one_sub`,
  `Papers.arxiv_2508_19068.norm_oneSub_inv_sub_neumannPartialSumCLM_le`,
  `Papers.arxiv_2508_19068.norm_oneSub_inv_sub_one_le`,
  `Papers.arxiv_2508_19068.jfb_fixedPoint_jacobian_error_bound`
* `Papers.arxiv_2508_19068.tikhonovReg`,
  `Papers.arxiv_2508_19068.hadamard2TikhonovSol`,
  `Papers.arxiv_2508_19068.hadamard2GradStepMap`,
  `Papers.arxiv_2508_19068.hadamard2Tikhonov_end_to_end`

## Source correspondence

* Section II, lines 224–301 (Eqs. 8, 9, 10 and Algorithm 1)

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_19068

open scoped BigOperators Matrix RealInnerProductSpace Topology

/-! ### 1. Bilevel Chain Rule and Adjoint Representation -/

/-- Fréchet chain rule for single-sample bilevel composition `θ ↦ L (xHat θ)`. -/
theorem hasFDerivAt_bilevel_single {Θ E : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {xHat : Θ → E} {L : E → ℝ} {θ : Θ} {D : Θ →L[ℝ] E} {g : E →L[ℝ] ℝ}
    (hx : HasFDerivAt xHat D θ) (hL : HasFDerivAt L g (xHat θ)) :
    HasFDerivAt (fun t ↦ L (xHat t)) (g.comp D) θ :=
  hL.comp θ hx

/-- Hilbert-space bilevel gradient rule: composing a differentiable reconstruction map `xHat`
having Fréchet derivative `D` with a loss `L` having gradient `g` yields gradient `D.adjoint g`. -/
theorem hasGradientAt_bilevel_single {Θ E : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {xHat : Θ → E} {L : E → ℝ} {θ : Θ} {D : Θ →L[ℝ] E} {g : E}
    (hx : HasFDerivAt xHat D θ) (hL : HasGradientAt L g (xHat θ)) :
    HasGradientAt (fun t ↦ L (xHat t)) (D.adjoint g) θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hL ⊢
  have hcomp := hL.comp θ hx
  have heq : (InnerProductSpace.toDual ℝ E g).comp D =
      InnerProductSpace.toDual ℝ Θ (D.adjoint g) := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rwa [heq] at hcomp

/-- In standard Euclidean coordinates, applying the Hilbert-space adjoint `D.adjoint` to `g`
equals multiplying `g.ofLp` by the transpose of the matrix representation `M` of `D`. -/
theorem adjoint_apply_eq_transpose_mulVec {p n : Type*}
    [Fintype p] [DecidableEq p] [Fintype n]
    (D : EuclideanSpace ℝ p →L[ℝ] EuclideanSpace ℝ n) (g : EuclideanSpace ℝ n) :
    (D.adjoint g).ofLp =
      (LinearMap.toMatrix (EuclideanSpace.basisFun p ℝ).toBasis
        (EuclideanSpace.basisFun n ℝ).toBasis D.toLinearMap).transpose.mulVec g.ofLp := by
  ext j
  have hinner : (D.adjoint g).ofLp j = ⟪D.adjoint g, EuclideanSpace.basisFun p ℝ j⟫ := by
    simpa using (EuclideanSpace.inner_basisFun_real p (D.adjoint g) j).symm
  rw [hinner, ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
    LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

/-! ### 2. Fréchet Gradients and First-Order Optimality for the Lower-Level Problem -/

private theorem hasGradientAt_const_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {g x : E} (hf : HasGradientAt f g x) (c : ℝ) :
    HasGradientAt (fun u ↦ c * f u) (c • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  simpa only [map_smul] using hf.const_mul c

private theorem hasGradientAt_add_fun {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f₁ f₂ : E → ℝ} {g₁ g₂ x : E}
    (hf₁ : HasGradientAt f₁ g₁ x) (hf₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun u ↦ f₁ u + f₂ u) (g₁ + g₂) x := by
  have hd₁ : DifferentiableAt ℝ f₁ x := hf₁.differentiableAt
  have hd₂ : DifferentiableAt ℝ f₂ x := hf₂.differentiableAt
  have h := (hd₁.add hd₂).hasGradientAt
  rw [TauCeti.gradient_add hd₁ hd₂, hf₁.gradient, hf₂.gradient] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Exact Euclidean gradient of `u ↦ sqLoss x u.ofLp` at `xHat`, equal to `2 (xHat - x)`. -/
theorem hasGradientAt_sqLoss {n : Type*} [Fintype n]
    (x : n → ℝ) (xHat : EuclideanSpace ℝ n) :
    HasGradientAt (fun u : EuclideanSpace ℝ n ↦ sqLoss x u.ofLp)
      (WithLp.toLp 2 (gradSqLoss x xHat.ofLp)) xHat := by
  have hfun : (fun u : EuclideanSpace ℝ n ↦ sqLoss x u.ofLp) =
      fun u : EuclideanSpace ℝ n ↦ ‖u - WithLp.toLp 2 x‖ ^ 2 := by
    funext u
    rw [sqLoss_comm, sqLoss_eq_norm_toLp_sq]
  have hvec : (2 : ℝ) • (xHat - WithLp.toLp 2 x) =
      WithLp.toLp 2 (gradSqLoss x xHat.ofLp) := by
    ext j
    simp [gradSqLoss_def]
  rw [hfun, ← hvec]
  exact TauCeti.hasGradientAt_norm_sq_sub (WithLp.toLp 2 x) xHat

/-- Exact Euclidean gradient of the data-fidelity term `u ↦ (1 / 2) ‖A u - y‖₂²` at `xHat`,
equal to `Aᵀ (A xHat - y)`. -/
theorem hasGradientAt_half_sqLoss_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (y : m → ℝ) (xHat : EuclideanSpace ℝ n) :
    HasGradientAt (fun u : EuclideanSpace ℝ n ↦ (1 / 2 : ℝ) * sqLoss (A.mulVec u.ofLp) y)
      (WithLp.toLp 2 (A.transpose.mulVec (A.mulVec xHat.ofLp - y))) xHat := by
  classical
  let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hT_apply : ∀ u : EuclideanSpace ℝ n, T u = WithLp.toLp 2 (A.mulVec u.ofLp) := fun u ↦ by
    change Matrix.toLpLin 2 2 A u = WithLp.toLp 2 (A.mulVec u.ofLp)
    exact Matrix.toLpLin_apply 2 2 A u
  have hT_ofLp : ∀ u : EuclideanSpace ℝ n, (T u).ofLp = A.mulVec u.ofLp := fun u ↦ by
    rw [hT_apply]
  have hsq := hasGradientAt_sqLoss y (T xHat)
  have hcomp := hasGradientAt_bilevel_single T.hasFDerivAt hsq
  have hscaled := hasGradientAt_const_mul hcomp (1 / 2 : ℝ)
  have hfun : (fun u : EuclideanSpace ℝ n ↦ (1 / 2 : ℝ) * sqLoss y (T u).ofLp) =
      fun u : EuclideanSpace ℝ n ↦ (1 / 2 : ℝ) * sqLoss (A.mulVec u.ofLp) y := by
    funext u
    rw [hT_ofLp, sqLoss_comm]
  have hadj : ∀ v : EuclideanSpace ℝ m, T.adjoint v = WithLp.toLp 2 (Aᵀ.mulVec v.ofLp) := by
    intro v
    have h := LinearMap.congr_fun (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A) v
    have h' : T.adjoint v = Matrix.toEuclideanLin Aᴴ v := h.symm
    rw [h', Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.toLpLin_apply 2 2 Aᵀ v
  have hvec : (1 / 2 : ℝ) • T.adjoint (WithLp.toLp 2 (gradSqLoss y (T xHat).ofLp)) =
      WithLp.toLp 2 (A.transpose.mulVec (A.mulVec xHat.ofLp - y)) := by
    rw [hadj]
    ext j
    have hgr : gradSqLoss y (T xHat).ofLp = (2 : ℝ) • (A.mulVec xHat.ofLp - y) := by
      ext i
      simp [gradSqLoss_def, hT_ofLp]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hgr, Matrix.mulVec_smul]
    ring
  rw [hfun, hvec] at hscaled
  exact hscaled

/-- Exact Euclidean gradient of `lowerLevelObjective A α y J` at `xHat` given a gradient `gradJ`
of the regularizer `J` at `xHat`. -/
theorem hasGradientAt_lowerLevelObjective {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (α : ℝ) (y : m → ℝ)
    (J : (n → ℝ) → ℝ) (gradJ : (n → ℝ) → (n → ℝ)) (xHat : EuclideanSpace ℝ n)
    (hJ : HasGradientAt (fun u : EuclideanSpace ℝ n ↦ J u.ofLp)
      (WithLp.toLp 2 (gradJ xHat.ofLp)) xHat) :
    HasGradientAt (fun u : EuclideanSpace ℝ n ↦ lowerLevelObjective A α y J u.ofLp)
      (WithLp.toLp 2 (lowerLevelGrad A α y gradJ xHat.ofLp)) xHat := by
  have hsum := hasGradientAt_add_fun (hasGradientAt_half_sqLoss_mulVec A y xHat)
    (hasGradientAt_const_mul hJ α)
  have hfun : (fun u : EuclideanSpace ℝ n ↦
      (1 / 2 : ℝ) * sqLoss (A.mulVec u.ofLp) y + α * J u.ofLp) =
      fun u : EuclideanSpace ℝ n ↦ lowerLevelObjective A α y J u.ofLp := by
    funext u
    rw [lowerLevelObjective_def]
  have hvec : WithLp.toLp 2 (A.transpose.mulVec (A.mulVec xHat.ofLp - y)) +
      α • WithLp.toLp 2 (gradJ xHat.ofLp) =
      WithLp.toLp 2 (lowerLevelGrad A α y gradJ xHat.ofLp) := by
    ext j
    simp [lowerLevelGrad_def]
  rw [hfun, hvec] at hsum
  exact hsum

/-- First-order necessary optimality condition: any global minimizer of `lowerLevelObjective` at
which `J` has Euclidean gradient `gradJ xHat` is a stationary point with `lowerLevelGrad = 0`. -/
theorem lowerLevelGrad_eq_zero_of_isLowerLevelMinimizer {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {α : ℝ} {y : m → ℝ}
    {J : (n → ℝ) → ℝ} {gradJ : (n → ℝ) → (n → ℝ)} {xHat : n → ℝ}
    (hmin : IsLowerLevelMinimizer A α y J xHat)
    (hJ : HasGradientAt (fun u : EuclideanSpace ℝ n ↦ J u.ofLp)
      (WithLp.toLp 2 (gradJ xHat)) (WithLp.toLp 2 xHat)) :
    lowerLevelGrad A α y gradJ xHat = 0 := by
  have hfderiv : HasFDerivAt (fun u : EuclideanSpace ℝ n ↦ lowerLevelObjective A α y J u.ofLp)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)
        (WithLp.toLp 2 (lowerLevelGrad A α y gradJ xHat))) (WithLp.toLp 2 xHat) :=
    hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_lowerLevelObjective A α y J gradJ (WithLp.toLp 2 xHat) hJ)
  have hloc : IsLocalMin (fun u : EuclideanSpace ℝ n ↦ lowerLevelObjective A α y J u.ofLp)
      (WithLp.toLp 2 xHat) :=
    Filter.Eventually.of_forall fun u ↦ isLowerLevelMinimizer_iff.mp hmin u.ofLp
  have hzero : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)
      (WithLp.toLp 2 (lowerLevelGrad A α y gradJ xHat)) = 0 := by
    rw [← hfderiv.fderiv, hloc.fderiv_eq_zero]
  have hv : WithLp.toLp 2 (lowerLevelGrad A α y gradJ xHat) = 0 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)).map_eq_zero_iff.mp hzero
  ext j
  exact congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp j) hv

/-- Every differentiable lower-level minimizer is a fixed point of the one-step gradient descent
operator `gradientStepOp L` for any step parameter `L`. -/
theorem gradientStepOp_eq_self_of_isLowerLevelMinimizer {m n : Type*} [Fintype m] [Fintype n]
    (L : ℝ) {A : Matrix m n ℝ} {α : ℝ} {y : m → ℝ}
    {J : (n → ℝ) → ℝ} {gradJ : (n → ℝ) → (n → ℝ)} {xHat : n → ℝ}
    (hmin : IsLowerLevelMinimizer A α y J xHat)
    (hJ : HasGradientAt (fun u : EuclideanSpace ℝ n ↦ J u.ofLp)
      (WithLp.toLp 2 (gradJ xHat)) (WithLp.toLp 2 xHat)) :
    gradientStepOp L A α y gradJ xHat = xHat := by
  rw [gradientStepOp_def, lowerLevelGrad_eq_zero_of_isLowerLevelMinimizer hmin hJ, smul_zero,
    sub_zero]

/-- Explicit coordinate derivative of the gradient-step operator with respect to the
regularization weight `α`, equal to `-(1 / L) * gradJ xHat j`. -/
theorem hasDerivAt_gradientStepOp_alpha {m n : Type*} [Fintype m] [Fintype n]
    (L : ℝ) (A : Matrix m n ℝ) (α₀ : ℝ) (y : m → ℝ)
    (gradJ : (n → ℝ) → (n → ℝ)) (xHat : n → ℝ) (j : n) :
    HasDerivAt (fun α : ℝ ↦ gradientStepOp L A α y gradJ xHat j)
      (-(1 / L) * gradJ xHat j) α₀ := by
  have hfun : (fun α : ℝ ↦ gradientStepOp L A α y gradJ xHat j) =
      fun α : ℝ ↦ xHat j - (1 / L) * (A.transpose.mulVec (A.mulVec xHat - y) j +
        α * gradJ xHat j) := by
    funext α
    simp [gradientStepOp_def, lowerLevelGrad_def]
    ring
  rw [hfun]
  have h4 := (((hasDerivAt_id' α₀).mul_const (gradJ xHat j)).const_add
    (A.transpose.mulVec (A.mulVec xHat - y) j)).const_mul (1 / L) |>.const_sub (xHat j)
  have hd : -((1 / L) * (1 * gradJ xHat j)) = -(1 / L) * gradJ xHat j := by ring
  rwa [hd] at h4

/-! ### 3. Implicit Differentiation of Fixed-Point Equations -/

/-- Differentiating a local fixed-point relation `xHat θ' = T (xHat θ', θ')` in Banach spaces
yields `D = J_x ∘ D + J_θ` and `(id - J_x) ∘ D = J_θ`, where `J_x = J ∘ inl` and `J_θ = J ∘ inr`. -/
theorem hasFDerivAt_fixedPoint_equation {Θ E : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {xHat : Θ → E} {T : E × Θ → E} {θ : Θ}
    {D : Θ →L[ℝ] E} {J : E × Θ →L[ℝ] E}
    (hfp : ∀ᶠ θ' in 𝓝 θ, xHat θ' = T (xHat θ', θ'))
    (hx : HasFDerivAt xHat D θ)
    (hT : HasFDerivAt T J (xHat θ, θ)) :
    D = (J.comp (ContinuousLinearMap.inl ℝ E Θ)).comp D +
          J.comp (ContinuousLinearMap.inr ℝ E Θ) ∧
      (ContinuousLinearMap.id ℝ E - J.comp (ContinuousLinearMap.inl ℝ E Θ)).comp D =
        J.comp (ContinuousLinearMap.inr ℝ E Θ) := by
  have hpair : HasFDerivAt (fun θ' ↦ (xHat θ', θ')) (D.prod (ContinuousLinearMap.id ℝ Θ)) θ :=
    hx.prodMk (hasFDerivAt_id θ)
  have hcomp : HasFDerivAt (fun θ' ↦ T (xHat θ', θ'))
      (J.comp (D.prod (ContinuousLinearMap.id ℝ Θ))) θ :=
    HasFDerivAt.comp (f := fun θ' ↦ (xHat θ', θ')) θ hT hpair
  have hx' : HasFDerivAt (fun θ' ↦ T (xHat θ', θ')) D θ :=
    hx.congr_of_eventuallyEq (hfp.mono fun _ h ↦ h.symm)
  have hD : D = J.comp (D.prod (ContinuousLinearMap.id ℝ Θ)) := hx'.unique hcomp
  have hsplit : D = (J.comp (ContinuousLinearMap.inl ℝ E Θ)).comp D +
      J.comp (ContinuousLinearMap.inr ℝ E Θ) := by
    ext v
    have hpair_eq : (D v, v) = (D v, (0 : Θ)) + ((0 : E), v) := by
      ext <;> simp
    calc
      D v = J (D v, v) := by simpa using DFunLike.congr_fun hD v
      _ = J ((D v, (0 : Θ)) + ((0 : E), v)) := by rw [hpair_eq]
      _ = J (D v, (0 : Θ)) + J ((0 : E), v) := map_add J _ _
      _ = ((J.comp (ContinuousLinearMap.inl ℝ E Θ)).comp D +
            J.comp (ContinuousLinearMap.inr ℝ E Θ)) v := by simp
  refine ⟨hsplit, ?_⟩
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, sub_eq_iff_eq_add, add_comm]
  exact hsplit

/-- Implicit Jacobian formula via an arbitrary continuous left inverse `R` of `id - J_x`. -/
theorem fderiv_fixedPoint_eq_inv_comp {Θ E : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {xHat : Θ → E} {T : E × Θ → E} {θ : Θ}
    {D : Θ →L[ℝ] E} {J : E × Θ →L[ℝ] E} {R : E →L[ℝ] E}
    (hfp : ∀ᶠ θ' in 𝓝 θ, xHat θ' = T (xHat θ', θ'))
    (hx : HasFDerivAt xHat D θ)
    (hT : HasFDerivAt T J (xHat θ, θ))
    (hR : R.comp (ContinuousLinearMap.id ℝ E - J.comp (ContinuousLinearMap.inl ℝ E Θ)) =
      ContinuousLinearMap.id ℝ E) :
    D = R.comp (J.comp (ContinuousLinearMap.inr ℝ E Θ)) := by
  have heq := (hasFDerivAt_fixedPoint_equation hfp hx hT).2
  calc
    D = (ContinuousLinearMap.id ℝ E).comp D := (ContinuousLinearMap.id_comp D).symm
    _ = (R.comp (ContinuousLinearMap.id ℝ E -
          J.comp (ContinuousLinearMap.inl ℝ E Θ))).comp D := by rw [hR]
    _ = R.comp ((ContinuousLinearMap.id ℝ E -
          J.comp (ContinuousLinearMap.inl ℝ E Θ)).comp D) :=
      ContinuousLinearMap.comp_assoc _ _ _
    _ = R.comp (J.comp (ContinuousLinearMap.inr ℝ E Θ)) := by rw [heq]

/-- Implicit Jacobian formula under a Banach contraction `‖J_x‖ < 1`, inverting `1 - J_x` via
`Units.oneSub`. -/
theorem fderiv_fixedPoint_eq_oneSub_inv_comp {Θ E : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {xHat : Θ → E} {T : E × Θ → E} {θ : Θ}
    {D : Θ →L[ℝ] E} {J : E × Θ →L[ℝ] E}
    (hfp : ∀ᶠ θ' in 𝓝 θ, xHat θ' = T (xHat θ', θ'))
    (hx : HasFDerivAt xHat D θ)
    (hT : HasFDerivAt T J (xHat θ, θ))
    (hJx : ‖J.comp (ContinuousLinearMap.inl ℝ E Θ)‖ < 1) :
    D = (↑(Units.oneSub (J.comp (ContinuousLinearMap.inl ℝ E Θ)) hJx)⁻¹ : E →L[ℝ] E).comp
      (J.comp (ContinuousLinearMap.inr ℝ E Θ)) := by
  refine fderiv_fixedPoint_eq_inv_comp hfp hx hT ?_
  have hinv := (Units.oneSub (J.comp (ContinuousLinearMap.inl ℝ E Θ)) hJx).inv_val
  simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using hinv

/-- Finite-dimensional matrix form of the implicit fixed-point equation: if `D = J_x * D + J_θ`
and `R * (1 - J_x) = 1`, then `D = R * J_θ`. -/
theorem matrix_fixedPoint_eq_inv_mul {n p : Type*} [Fintype n] [DecidableEq n]
    {D J_θ : Matrix n p ℝ} {J_x R : Matrix n n ℝ}
    (hD : D = J_x * D + J_θ) (hR : R * (1 - J_x) = 1) :
    D = R * J_θ := by
  have hsub : (1 - J_x) * D = J_θ := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add, add_comm]
    exact hD
  calc
    D = 1 * D := (Matrix.one_mul D).symm
    _ = (R * (1 - J_x)) * D := by rw [hR]
    _ = R * ((1 - J_x) * D) := Matrix.mul_assoc R (1 - J_x) D
    _ = R * J_θ := by rw [hsub]

/-- Matrix representation of the implicit fixed-point equation in standard Euclidean bases. -/
theorem toMatrix_fderiv_fixedPoint_eq {p n : Type*}
    [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
    {xHat : EuclideanSpace ℝ p → EuclideanSpace ℝ n}
    {T : EuclideanSpace ℝ n × EuclideanSpace ℝ p → EuclideanSpace ℝ n}
    {θ : EuclideanSpace ℝ p}
    {D : EuclideanSpace ℝ p →L[ℝ] EuclideanSpace ℝ n}
    {J : EuclideanSpace ℝ n × EuclideanSpace ℝ p →L[ℝ] EuclideanSpace ℝ n}
    (hfp : ∀ᶠ θ' in 𝓝 θ, xHat θ' = T (xHat θ', θ'))
    (hx : HasFDerivAt xHat D θ)
    (hT : HasFDerivAt T J (xHat θ, θ)) :
    (1 - LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
        (EuclideanSpace.basisFun n ℝ).toBasis
        (J.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ n)
          (EuclideanSpace ℝ p))).toLinearMap) *
      LinearMap.toMatrix (EuclideanSpace.basisFun p ℝ).toBasis
        (EuclideanSpace.basisFun n ℝ).toBasis D.toLinearMap =
      LinearMap.toMatrix (EuclideanSpace.basisFun p ℝ).toBasis
        (EuclideanSpace.basisFun n ℝ).toBasis
        (J.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ n)
          (EuclideanSpace ℝ p))).toLinearMap := by
  have heq := (hasFDerivAt_fixedPoint_equation hfp hx hT).2
  set bp := (EuclideanSpace.basisFun p ℝ).toBasis
  set bn := (EuclideanSpace.basisFun n ℝ).toBasis
  have hlin : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) -
      J.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ p))).toLinearMap.comp
      D.toLinearMap =
      (J.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ n)
        (EuclideanSpace ℝ p))).toLinearMap :=
    LinearMap.ext fun v ↦ DFunLike.congr_fun heq v
  have hmat := congrArg (LinearMap.toMatrix bp bn) hlin
  rw [LinearMap.toMatrix_comp bp bn bn] at hmat
  simpa [map_sub, LinearMap.toMatrix_id] using hmat

/-! ### 4. Neumann Series and Jacobian-Free Backpropagation (JFB) -/

/-- Order-`K` Neumann partial sum `∑_{k=0}^K J_x^k` in the Banach algebra `E →L[ℝ] E`. -/
def neumannPartialSumCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J_x : E →L[ℝ] E) (K : ℕ) : E →L[ℝ] E :=
  ∑ k ∈ Finset.range (K + 1), J_x ^ k

theorem neumannPartialSumCLM_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J_x : E →L[ℝ] E) (K : ℕ) :
    neumannPartialSumCLM J_x K = ∑ k ∈ Finset.range (K + 1), J_x ^ k := by
  rfl

@[simp]
theorem neumannPartialSumCLM_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J_x : E →L[ℝ] E) :
    neumannPartialSumCLM J_x 0 = 1 := by
  simp [neumannPartialSumCLM_def]

/-- Telescoping identity `(1 - J_x) * (∑_{k=0}^K J_x^k) = 1 - J_x^{K+1}`. -/
theorem one_sub_mul_neumannPartialSumCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J_x : E →L[ℝ] E) (K : ℕ) :
    (1 - J_x) * neumannPartialSumCLM J_x K = 1 - J_x ^ (K + 1) := by
  rw [neumannPartialSumCLM_def]
  exact mul_neg_geom_sum J_x (K + 1)

/-- Convergence of the Neumann series `∑_{k=0}^∞ J_x^k` to `(1 - J_x)⁻¹` when `‖J_x‖ < 1`. -/
theorem hasSum_neumann_inv_one_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (J_x : E →L[ℝ] E) (h : ‖J_x‖ < 1) :
    HasSum (fun k : ℕ ↦ J_x ^ k) (↑(Units.oneSub J_x h)⁻¹ : E →L[ℝ] E) :=
  (summable_geometric_of_norm_lt_one h).hasSum

/-- Equality of the Neumann series `∑' k, J_x^k` with the inverse `(1 - J_x)⁻¹` when `‖J_x‖ < 1`. -/
theorem tsum_neumann_inv_one_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (J_x : E →L[ℝ] E) (h : ‖J_x‖ < 1) :
    ∑' k : ℕ, J_x ^ k = (↑(Units.oneSub J_x h)⁻¹ : E →L[ℝ] E) :=
  (hasSum_neumann_inv_one_sub J_x h).tsum_eq

/-- Operator-norm error bound for truncating the Neumann series of `(1 - J_x)⁻¹` at order `K`:
`‖(1 - J_x)⁻¹ - ∑_{k=0}^K J_x^k‖ ≤ ‖J_x‖^{K+1} / (1 - ‖J_x‖)`. -/
theorem norm_oneSub_inv_sub_neumannPartialSumCLM_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (J_x : E →L[ℝ] E) (h : ‖J_x‖ < 1) (K : ℕ) :
    ‖(↑(Units.oneSub J_x h)⁻¹ : E →L[ℝ] E) - neumannPartialSumCLM J_x K‖ ≤
      ‖J_x‖ ^ (K + 1) / (1 - ‖J_x‖) := by
  have htail : HasSum (fun k : ℕ ↦ J_x ^ (k + (K + 1)))
      ((↑(Units.oneSub J_x h)⁻¹ : E →L[ℝ] E) - neumannPartialSumCLM J_x K) := by
    rw [neumannPartialSumCLM_def]
    exact (hasSum_nat_add_iff' (K + 1)).mpr (hasSum_neumann_inv_one_sub J_x h)
  have hgeom : HasSum (fun k : ℕ ↦ ‖J_x‖ ^ (k + (K + 1))) (‖J_x‖ ^ (K + 1) / (1 - ‖J_x‖)) := by
    have h1 := (hasSum_geometric_of_lt_one (norm_nonneg J_x) h).mul_left (‖J_x‖ ^ (K + 1))
    have hfun : (fun k : ℕ ↦ ‖J_x‖ ^ (K + 1) * ‖J_x‖ ^ k) =
        fun k : ℕ ↦ ‖J_x‖ ^ (k + (K + 1)) := by
      funext k
      rw [← pow_add, add_comm]
    rw [hfun, ← div_eq_mul_inv] at h1
    exact h1
  have hle : ∀ k : ℕ, ‖J_x ^ (k + (K + 1))‖ ≤ ‖J_x‖ ^ (k + (K + 1)) := fun k ↦
    norm_pow_le' J_x (Nat.add_pos_right k (Nat.succ_pos K))
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖J_x ^ (k + (K + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hgeom.summable
  calc
    ‖(↑(Units.oneSub J_x h)⁻¹ : E →L[ℝ] E) - neumannPartialSumCLM J_x K‖
        = ‖∑' k : ℕ, J_x ^ (k + (K + 1))‖ := by rw [htail.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖J_x ^ (k + (K + 1))‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, ‖J_x‖ ^ (k + (K + 1)) := hnorm_sum.tsum_le_tsum hle hgeom.summable
    _ = ‖J_x‖ ^ (K + 1) / (1 - ‖J_x‖) := hgeom.tsum_eq

/-- Zero-order Neumann (JFB) approximation bound: `‖(1 - J_x)⁻¹ - 1‖ ≤ ‖J_x‖ / (1 - ‖J_x‖)`. -/
theorem norm_oneSub_inv_sub_one_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (J_x : E →L[ℝ] E) (h : ‖J_x‖ < 1) :
    ‖(↑(Units.oneSub J_x h)⁻¹ : E →L[ℝ] E) - 1‖ ≤ ‖J_x‖ / (1 - ‖J_x‖) := by
  simpa using norm_oneSub_inv_sub_neumannPartialSumCLM_le J_x h 0

/-- Jacobian-Free Backpropagation (JFB) error bound: replacing `(1 - J_x)⁻¹ ∘ J_θ` by `J_θ`
incurs operator-norm error at most `(‖J_x‖ / (1 - ‖J_x‖)) * ‖J_θ‖`. -/
theorem jfb_fixedPoint_jacobian_error_bound {Θ E : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {xHat : Θ → E} {T : E × Θ → E} {θ : Θ}
    {D : Θ →L[ℝ] E} {J : E × Θ →L[ℝ] E}
    (hfp : ∀ᶠ θ' in 𝓝 θ, xHat θ' = T (xHat θ', θ'))
    (hx : HasFDerivAt xHat D θ)
    (hT : HasFDerivAt T J (xHat θ, θ))
    (hJx : ‖J.comp (ContinuousLinearMap.inl ℝ E Θ)‖ < 1) :
    ‖D - J.comp (ContinuousLinearMap.inr ℝ E Θ)‖ ≤
      (‖J.comp (ContinuousLinearMap.inl ℝ E Θ)‖ /
        (1 - ‖J.comp (ContinuousLinearMap.inl ℝ E Θ)‖)) *
        ‖J.comp (ContinuousLinearMap.inr ℝ E Θ)‖ := by
  set J_x := J.comp (ContinuousLinearMap.inl ℝ E Θ)
  set J_θ := J.comp (ContinuousLinearMap.inr ℝ E Θ)
  have hD : D = (↑(Units.oneSub J_x hJx)⁻¹ : E →L[ℝ] E).comp J_θ :=
    fderiv_fixedPoint_eq_oneSub_inv_comp hfp hx hT hJx
  have hdiff : D - J_θ = ((↑(Units.oneSub J_x hJx)⁻¹ : E →L[ℝ] E) - 1).comp J_θ := by
    rw [hD, ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp]
  rw [hdiff]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_oneSub_inv_sub_one_le J_x hJx) (norm_nonneg J_θ))

/-! ### 5. Concrete `2 × 2` Hadamard–Tikhonov End-to-End Witness -/

/-- Quadratic Tikhonov regularizer `J(u) = (1 / 2) ∑_j u_j²` on `Fin 2 → ℝ`. -/
def tikhonovReg (u : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin 2, u j ^ 2

theorem tikhonovReg_def (u : Fin 2 → ℝ) :
    tikhonovReg u = (1 / 2 : ℝ) * ∑ j : Fin 2, u j ^ 2 := by
  rfl

/-- Closed-form Tikhonov reconstruction `xHat(α) = (2 / (2 + α)) • x` for the `2 × 2` Hadamard
forward operator `hadamard2`. -/
def hadamard2TikhonovSol (x : Fin 2 → ℝ) (α : ℝ) : Fin 2 → ℝ :=
  (2 / (2 + α)) • x

theorem hadamard2TikhonovSol_def (x : Fin 2 → ℝ) (α : ℝ) :
    hadamard2TikhonovSol x α = (2 / (2 + α)) • x := by
  rfl

/-- Smooth gradient-descent fixed-point map `T(u, α) = gradientStepOp L hadamard2 α (H x) id u`
on `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
def hadamard2GradStepMap (L : ℝ) (x : Fin 2 → ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (gradientStepOp L hadamard2 p.2 (forwardOp hadamard2 x) id p.1.ofLp)

theorem hadamard2GradStepMap_def (L : ℝ) (x : Fin 2 → ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    hadamard2GradStepMap L x p =
      WithLp.toLp 2 (gradientStepOp L hadamard2 p.2 (forwardOp hadamard2 x) id p.1.ofLp) := by
  rfl

private theorem hadamard2_transpose_mul_self :
    hadamard2ᵀ * hadamard2 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hH := isHadamard_hadamard2.conjTranspose_mul
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hH
  simpa using hH

private theorem hadamard2_sqLoss_mulVec (x u : Fin 2 → ℝ) :
    sqLoss (hadamard2.mulVec u) (forwardOp hadamard2 x) = 2 * ∑ j : Fin 2, (u j - x j) ^ 2 := by
  rw [sqLoss_def, forwardOp_def, hadamard2_def]
  simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.of_apply]
  norm_num
  ring

/-- The Euclidean gradient of `tikhonovReg` at `u` is `u`. -/
theorem hasGradientAt_tikhonovReg (u : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ tikhonovReg v.ofLp) u u := by
  have hsq := hasGradientAt_const_mul (hasGradientAt_sqLoss (0 : Fin 2 → ℝ) u) (1 / 2 : ℝ)
  have hfun : (fun v : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * sqLoss (0 : Fin 2 → ℝ) v.ofLp) =
      fun v : EuclideanSpace ℝ (Fin 2) ↦ tikhonovReg v.ofLp := by
    funext v
    rw [tikhonovReg_def, sqLoss_def]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hvec : (1 / 2 : ℝ) • WithLp.toLp 2 (gradSqLoss (0 : Fin 2 → ℝ) u.ofLp) = u := by
    ext j
    simp [gradSqLoss_def]
  rw [hfun, hvec] at hsq
  exact hsq

/-- For `α > 0`, `hadamard2TikhonovSol x α = (2 / (2 + α)) • x` is the unique global minimizer of
the `hadamard2` Tikhonov lower-level objective, has vanishing gradient, and is a fixed point of
`gradientStepOp L`. -/
theorem hadamard2TikhonovSol_isLowerLevelMinimizer (L : ℝ) (x : Fin 2 → ℝ) {α : ℝ} (hα : 0 < α) :
    IsLowerLevelMinimizer hadamard2 α (forwardOp hadamard2 x) tikhonovReg
        (hadamard2TikhonovSol x α) ∧
      (∀ u : Fin 2 → ℝ,
        IsLowerLevelMinimizer hadamard2 α (forwardOp hadamard2 x) tikhonovReg u →
          u = hadamard2TikhonovSol x α) ∧
      lowerLevelGrad hadamard2 α (forwardOp hadamard2 x) id (hadamard2TikhonovSol x α) = 0 ∧
      gradientStepOp L hadamard2 α (forwardOp hadamard2 x) id (hadamard2TikhonovSol x α) =
        hadamard2TikhonovSol x α := by
  have hpos : 0 < 2 + α := by linarith
  have hne : (2 + α : ℝ) ≠ 0 := hpos.ne'
  have hexp : ∀ u : Fin 2 → ℝ,
      lowerLevelObjective hadamard2 α (forwardOp hadamard2 x) tikhonovReg u =
        ((2 + α) / 2) * ∑ j : Fin 2, (u j - hadamard2TikhonovSol x α j) ^ 2 +
          (α / (2 + α)) * ∑ j : Fin 2, x j ^ 2 := by
    intro u
    rw [lowerLevelObjective_def, hadamard2_sqLoss_mulVec, tikhonovReg_def,
      hadamard2TikhonovSol_def]
    simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    field_simp [hne]
    ring
  have hmin : IsLowerLevelMinimizer hadamard2 α (forwardOp hadamard2 x) tikhonovReg
      (hadamard2TikhonovSol x α) := by
    rw [isLowerLevelMinimizer_iff]
    intro u
    rw [hexp u, hexp (hadamard2TikhonovSol x α)]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, zero_add]
    have hnn : 0 ≤ ((2 + α) / 2) * ∑ j : Fin 2, (u j - hadamard2TikhonovSol x α j) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have huniq : ∀ u : Fin 2 → ℝ,
      IsLowerLevelMinimizer hadamard2 α (forwardOp hadamard2 x) tikhonovReg u →
        u = hadamard2TikhonovSol x α := by
    intro u hu
    have hle := isLowerLevelMinimizer_iff.mp hu (hadamard2TikhonovSol x α)
    rw [hexp u, hexp (hadamard2TikhonovSol x α)] at hle
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, zero_add] at hle
    have hsum_le : ∑ j : Fin 2, (u j - hadamard2TikhonovSol x α j) ^ 2 ≤ 0 := by
      have hfac : 0 < (2 + α) / 2 := by positivity
      nlinarith
    have hsum_eq : ∑ j : Fin 2, (u j - hadamard2TikhonovSol x α j) ^ 2 = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_eq
    ext j
    have hj := sq_eq_zero_iff.mp (hall j (Finset.mem_univ j))
    linarith
  exact ⟨hmin, huniq,
    lowerLevelGrad_eq_zero_of_isLowerLevelMinimizer hmin (hasGradientAt_tikhonovReg _),
    gradientStepOp_eq_self_of_isLowerLevelMinimizer L hmin (hasGradientAt_tikhonovReg _)⟩

private theorem hadamard2GradStepMap_eq (L : ℝ) (x : Fin 2 → ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    hadamard2GradStepMap L x p =
      (1 - (2 + p.2) / L) • p.1 + (2 / L) • WithLp.toLp 2 x := by
  rw [hadamard2GradStepMap_def, gradientStepOp_def, lowerLevelGrad_def, forwardOp_def,
    ← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hadamard2_transpose_mul_self, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  ext j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, id_eq, smul_eq_mul,
    WithLp.ofLp_add, WithLp.ofLp_smul]
  ring

/-- End-to-end verification of fixed-point implicit differentiation on the `2 × 2` Hadamard
Tikhonov problem: for `α > 0` and `L > (2 + α) / 2`, the gradient-step operator has contractive
state Jacobian `J_x = (1 - (2 + α) / L) • id` with `‖J_x‖ = |1 - (2 + α) / L| < 1`, and
`fderiv_fixedPoint_eq_oneSub_inv_comp` recovers the exact derivative
`d(xHat)/dα = -(2 / (2 + α)²) • x`. -/
theorem hadamard2Tikhonov_end_to_end (x : Fin 2 → ℝ) {α L : ℝ}
    (hα : 0 < α) (hL : (2 + α) / 2 < L) :
    let xHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 (hadamard2TikhonovSol x t)
    let J_x : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (1 - (2 + α) / L) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let J_α : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(1 / L) • xHat α)
    let J : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      J_x.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) +
        J_α.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
    (∀ t : ℝ, 0 < t → xHat t = hadamard2GradStepMap L x (xHat t, t)) ∧
      HasFDerivAt (hadamard2GradStepMap L x) J (xHat α, α) ∧
      ‖J.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)‖ = |1 - (2 + α) / L| ∧
      ‖J.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)‖ < 1 ∧
      ∃ hJx : ‖J.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)‖ < 1,
        (↑(Units.oneSub (J.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) hJx)⁻¹ :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
          (J.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) 1 =
          -(2 / (2 + α) ^ 2) • WithLp.toLp 2 x := by
  intro xHat J_x J_α J
  have hpos : 0 < 2 + α := by linarith
  have hLpos : 0 < L := by linarith
  have hfp_all : ∀ t : ℝ, 0 < t → xHat t = hadamard2GradStepMap L x (xHat t, t) := fun t ht ↦ by
    rw [hadamard2GradStepMap_def]
    exact congrArg (WithLp.toLp 2)
      (hadamard2TikhonovSol_isLowerLevelMinimizer L x ht).2.2.2.symm
  have hT_fderiv : HasFDerivAt (hadamard2GradStepMap L x) J (xHat α, α) := by
    have hfun : hadamard2GradStepMap L x = fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (1 - (2 + p.2) / L) • p.1 + (2 / L) • WithLp.toLp 2 x :=
      funext (hadamard2GradStepMap_eq L x)
    rw [hfun]
    have hcoeff : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ 1 - (2 + p.2) / L)
        (-(1 / L) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) (xHat α, α) := by
      have h1 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (xHat α, α))).const_add (2 : ℝ)).mul_const L⁻¹
      have h2 := h1.const_sub (1 : ℝ)
      have hcf : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ 1 - (2 + p.2) * L⁻¹) =
          fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ 1 - (2 + p.2) / L := by
        funext p; rw [div_eq_mul_inv]
      have hcd : -(L⁻¹ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) =
          -(1 / L) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ :=
        ContinuousLinearMap.ext fun p ↦ by simp [div_eq_mul_inv]
      rw [hcf, hcd] at h2
      exact h2
    have hadd := (hcoeff.smul (hasFDerivAt_fst (𝕜 := ℝ) (p := (xHat α, α)))).add_const
      ((2 / L) • WithLp.toLp 2 x)
    have hJeq : (1 - (2 + α) / L) • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ +
        (-(1 / L) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).smulRight (xHat α) =
        J := by
      refine ContinuousLinearMap.ext fun p ↦ ?_
      ext j
      simp [J, J_x, J_α, smul_smul, mul_comm]
    rwa [hJeq] at hadd
  have hJ_inl : J.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) = J_x := by
    ext v; simp [J, J_x, J_α]
  have hnorm_eq : ‖J.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)‖ =
      |1 - (2 + α) / L| := by
    rw [hJ_inl]
    simp [J_x, norm_smul, Real.norm_eq_abs]
  have hnorm_lt : ‖J.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)‖ < 1 := by
    rw [hnorm_eq, abs_lt]
    have hdiv_pos : 0 < (2 + α) / L := div_pos hpos hLpos
    have hdiv_lt : (2 + α) / L < 2 := by rw [div_lt_iff₀ hLpos]; linarith
    exact ⟨by linarith, by linarith⟩
  have hD_fderiv : HasFDerivAt xHat
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (-(2 / (2 + α) ^ 2) • WithLp.toLp 2 x)) α := by
    have hscal : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) / (2 + t)) (-(2 / (2 + α) ^ 2)) α := by
      have hmul := (((hasDerivAt_id' α).const_add (2 : ℝ)).inv hpos.ne').const_mul (2 : ℝ)
      have hsf : (fun y : ℝ ↦ (2 : ℝ) * (fun t : ℝ ↦ 2 + t)⁻¹ y) =
          fun t : ℝ ↦ (2 : ℝ) / (2 + t) := by
        funext t; simp [div_eq_mul_inv]
      have hsd : (2 : ℝ) * (-1 / (2 + α) ^ 2) = -(2 / (2 + α) ^ 2) := by ring
      rw [hsf, hsd] at hmul
      exact hmul
    have hvec : HasDerivAt xHat (-(2 / (2 + α) ^ 2) • WithLp.toLp 2 x) α := by
      have hfun : xHat = fun t : ℝ ↦ (2 / (2 + t)) • WithLp.toLp 2 x := by
        funext t; ext j; simp [xHat, hadamard2TikhonovSol_def]
      rw [hfun]
      exact hscal.smul_const (WithLp.toLp 2 x)
    exact hvec.hasFDerivAt
  have hfp_ev : ∀ᶠ t in 𝓝 α, xHat t = hadamard2GradStepMap L x (xHat t, t) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hα) fun t ht ↦ hfp_all t ht
  have hrec := fderiv_fixedPoint_eq_oneSub_inv_comp hfp_ev hD_fderiv hT_fderiv hnorm_lt
  refine ⟨hfp_all, hT_fderiv, hnorm_eq, hnorm_lt, hnorm_lt, ?_⟩
  simpa using DFunLike.congr_fun hrec.symm (1 : ℝ)

end Papers.arxiv_2508_19068
end
