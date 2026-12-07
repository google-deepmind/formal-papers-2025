module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Schaller, Stephen Boyd, "A Note
   on Optimal Product Pricing", arXiv:2511.06156 (v4), https://arxiv.org/abs/2511.06156.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GeometricProgramming.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Basic

/-!
# Utility-Based Demand Model and Local Elasticity Matrix

Formalization of Section 2.2 (*Utility-based demand*, Equation (2)) of Maximilian Schaller
and Stephen Boyd, *A Note on Optimal Product Pricing* (`arXiv:2511.06156v4`).

## Main declarations

- `Papers.arxiv_2511_06156.IsUtilityDemandMaximizer`,
  `Papers.arxiv_2511_06156.eq_of_isUtilityDemandMaximizer_of_strictConcaveOn`,
  `Papers.arxiv_2511_06156.utilityGrad`, `Papers.arxiv_2511_06156.utilityHessian`,
  `Papers.arxiv_2511_06156.jacobianMatrix`: utility-maximization demand characterization on
  the canonical positive orthant `Optimization.positiveOrthant`
  (`PaperLib.Optimization.GeometricProgramming.Basic`), uniqueness under strict concavity,
  utility gradient, utility Hessian, and demand Jacobian matrix.
- `Papers.arxiv_2511_06156.utilityGrad_eq_of_isUtilityDemandMaximizer`: first-order optimality
  condition `∇U(d) = p` for an interior maximizer of `U(d̃) - pᵀ d̃`.
- `Papers.arxiv_2511_06156.isSymm_utilityHessian_of_contDiffAt`,
  `Papers.arxiv_2511_06156.neg_utilityHessian_posSemidef_of_concaveOn`: symmetry and negative
  semidefiniteness of `∇²U(d)` for twice continuously differentiable concave utility functions.
- `Papers.arxiv_2511_06156.utilityHessian_mul_jacobian_eq_one`,
  `Papers.arxiv_2511_06156.jacobian_eq_inv_utilityHessian`,
  `Papers.arxiv_2511_06156.neg_utilityHessian_posDef_of_utility`: implicit differentiation of
  `∇U(𝒟(p)) = p` yielding `D𝒟(pNom) = (∇²U(dNom))⁻¹` and negative definiteness of `∇²U(dNom)`.
- `Papers.arxiv_2511_06156.utilElasticityMatrix`,
  `Papers.arxiv_2511_06156.utilLogDemandMap`,
  `Papers.arxiv_2511_06156.jacobian_utilLogDemandMap_zero_eq`,
  `Papers.arxiv_2511_06156.jacobian_utilLogDemandMap_zero`: log-coordinate elasticity map and
  chain-rule derivation `D(δ)(0) = E^util = diag(dNom)⁻¹ * (∇²U(dNom))⁻¹ * diag(pNom)`.
- `Papers.arxiv_2511_06156.diagonal_mul_utilElasticityMatrix`,
  `Papers.arxiv_2511_06156.negDef_diagonal_mul_utilElasticityMatrix`,
  `Papers.arxiv_2511_06156.utilElasticityMatrix_diag_neg`,
  `Papers.arxiv_2511_06156.negDef_diagonal_mul_utilElasticityMatrix_of_utility`,
  `Papers.arxiv_2511_06156.isSymm_diagonal_mul_utilElasticityMatrix_of_utility`,
  `Papers.arxiv_2511_06156.negDef_diagonal_mul_utilElasticityMatrix_of_concave`,
  `Papers.arxiv_2511_06156.isSymm_diagonal_mul_utilElasticityMatrix_of_concave`,
  `Papers.arxiv_2511_06156.negDef_diagonal_mul_jacobian_utilLogDemandMap_zero`,
  `Papers.arxiv_2511_06156.isSymm_diagonal_mul_jacobian_utilLogDemandMap_zero`:
  revenue-scaled symmetry, negative definiteness, and strictly negative self-elasticities.
- `Papers.arxiv_2511_06156.exists_nontrivial_utilityDemand_instance`: concrete 2-product witness
  satisfying all hypotheses simultaneously.
- `Papers.arxiv_2511_06156.counterexample_util_hessian_at_pNom`: source discrepancy
  counterexample to the literal evaluation point `∇²U(pNom)` in `pricing.tex` lines 354 and 361
  (repaired to `∇²U(dNom)`).

## Source correspondence

- `pricing.tex`, Section 2.2 (Equation (2), lines 330–378).
- Proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2511_06156

open Matrix Finset

section UtilElasticityMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- First-order elasticity matrix `E^util = diag(dNom)⁻¹ * H⁻¹ * diag(pNom)` arising from
linearizing utility-based demand `argmax (U(d) - pᵀ d)` with Hessian `H = ∇²U(dNom)`. -/
noncomputable def utilElasticityMatrix (pNom dNom : n → ℝ) (H : Matrix n n ℝ) : Matrix n n ℝ :=
  (Matrix.diagonal dNom)⁻¹ * H⁻¹ * Matrix.diagonal pNom

/-- Definitional expansion of `utilElasticityMatrix`. -/
theorem utilElasticityMatrix_def (pNom dNom : n → ℝ) (H : Matrix n n ℝ) :
    utilElasticityMatrix pNom dNom H =
      (Matrix.diagonal dNom)⁻¹ * H⁻¹ * Matrix.diagonal pNom :=
  rfl

/-- Scaling the rows of `utilElasticityMatrix pNom dNom H` by nominal revenues
`rNom_i = pNom_i * dNom_i` yields the symmetric congruence `diag(pNom) * H⁻¹ * diag(pNom)`. -/
theorem diagonal_mul_utilElasticityMatrix {pNom dNom : n → ℝ} (hdNom : ∀ i, dNom i ≠ 0)
    (H : Matrix n n ℝ) :
    Matrix.diagonal (fun i ↦ pNom i * dNom i) * utilElasticityMatrix pNom dNom H =
      Matrix.diagonal pNom * H⁻¹ * Matrix.diagonal pNom := by
  have hdiag : Matrix.diagonal (fun i ↦ pNom i * dNom i) =
      Matrix.diagonal pNom * Matrix.diagonal dNom := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hmul_inv : Matrix.diagonal dNom * (Matrix.diagonal dNom)⁻¹ = 1 := by
    rw [Matrix.inv_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [Matrix.diagonal_eq_one]
    exact Ring.mul_inverse_cancel dNom (Pi.isUnit_iff.mpr fun j ↦ (hdNom j).isUnit)
  calc
    Matrix.diagonal (fun i ↦ pNom i * dNom i) * utilElasticityMatrix pNom dNom H =
        (Matrix.diagonal pNom * (Matrix.diagonal dNom * (Matrix.diagonal dNom)⁻¹)) *
          H⁻¹ * Matrix.diagonal pNom := by
      simp only [utilElasticityMatrix, hdiag, Matrix.mul_assoc]
    _ = Matrix.diagonal pNom * H⁻¹ * Matrix.diagonal pNom := by
      rw [hmul_inv, Matrix.mul_one]

/-- When `-H` is symmetric positive definite and `pNom, dNom` have nonzero entries,
`-(diag(rNom) * E^util)` is symmetric positive definite. -/
theorem negDef_diagonal_mul_utilElasticityMatrix {pNom dNom : n → ℝ}
    (hpNom : ∀ i, pNom i ≠ 0) (hdNom : ∀ i, dNom i ≠ 0)
    {H : Matrix n n ℝ} (hH : (-H).PosDef) :
    (-(Matrix.diagonal (fun i ↦ pNom i * dNom i) * utilElasticityMatrix pNom dNom H)).PosDef := by
  rw [diagonal_mul_utilElasticityMatrix hdNom H]
  have hHinv : (-H)⁻¹.PosDef := hH.inv
  have hHerm : (Matrix.diagonal pNom).IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun i ↦ star_trivial (pNom i)
  have hInj : Function.Injective (fun v : n → ℝ ↦ v ᵥ* Matrix.diagonal pNom) := by
    intro x y hxy
    ext i
    have hi : x i * pNom i = y i * pNom i := by
      simpa [Matrix.vecMul_diagonal] using congr_fun hxy i
    exact mul_right_cancel₀ (hpNom i) hi
  have hCong : (Matrix.diagonal pNom * (-H)⁻¹ * (Matrix.diagonal pNom)ᴴ).PosDef :=
    hHinv.mul_mul_conjTranspose_same hInj
  have hUnitH : IsUnit H.det :=
    (Matrix.isUnit_iff_isUnit_det H).mp (by simpa using hH.isUnit.neg)
  have hInvNeg : (-H)⁻¹ = -H⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [neg_mul_neg, Matrix.mul_nonsing_inv H hUnitH]
  have hEq : Matrix.diagonal pNom * (-H)⁻¹ * (Matrix.diagonal pNom)ᴴ =
      -(Matrix.diagonal pNom * H⁻¹ * Matrix.diagonal pNom) := by
    rw [hHerm.eq, hInvNeg, Matrix.mul_neg, Matrix.neg_mul]
  rwa [hEq] at hCong

/-- Every self-elasticity `(E^util)_{ii}` of a utility-based demand model with positive nominal
prices and demands and negative definite utility Hessian is strictly negative. -/
theorem utilElasticityMatrix_diag_neg {pNom dNom : n → ℝ}
    (hpNom : ∀ i, 0 < pNom i) (hdNom : ∀ i, 0 < dNom i)
    {H : Matrix n n ℝ} (hH : (-H).PosDef) (i : n) :
    utilElasticityMatrix pNom dNom H i i < 0 := by
  have hPos : (-(Matrix.diagonal (fun j ↦ pNom j * dNom j) *
      utilElasticityMatrix pNom dNom H)).PosDef :=
    negDef_diagonal_mul_utilElasticityMatrix (fun j ↦ (hpNom j).ne') (fun j ↦ (hdNom j).ne') hH
  have hDiag : 0 < (-(Matrix.diagonal (fun j ↦ pNom j * dNom j) *
      utilElasticityMatrix pNom dNom H)) i i :=
    hPos.diag_pos
  simp only [Matrix.neg_apply, Matrix.diagonal_mul, neg_pos] at hDiag
  have hr : 0 < pNom i * dNom i := mul_pos (hpNom i) (hdNom i)
  by_contra hge
  push Not at hge
  have : 0 ≤ pNom i * dNom i * utilElasticityMatrix pNom dNom H i i := mul_nonneg hr.le hge
  linarith

end UtilElasticityMatrix

section UtilityCalculus

/-- The strictly positive orthant `Optimization.positiveOrthant n` in finite-dimensional Euclidean
space is open. -/
theorem isOpen_positiveOrthant {n : Type*} [Finite n] :
    IsOpen (Optimization.positiveOrthant n) := by
  have hEq : Optimization.positiveOrthant n = ⋂ i : n, (fun d : n → ℝ ↦ d i) ⁻¹' Set.Ioi 0 := by
    ext d
    simp [Optimization.mem_positiveOrthant_iff]
  rw [hEq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

/-- The strictly positive orthant `Optimization.positiveOrthant n` is convex over `ℝ`. -/
theorem convex_positiveOrthant {n : Type*} : Convex ℝ (Optimization.positiveOrthant n) := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)

/-- `d` is an interior utility-maximizing demand at price vector `p` for utility function `U`,
i.e. `d > 0` and `d` maximizes `d̃ ↦ U(d̃) - pᵀ d̃` over `Optimization.positiveOrthant n`. -/
def IsUtilityDemandMaximizer {n : Type*} [Fintype n] (U : (n → ℝ) → ℝ) (p d : n → ℝ) : Prop :=
  d ∈ Optimization.positiveOrthant n ∧
    IsMaxOn (fun dTilde ↦ U dTilde - dotProduct p dTilde) (Optimization.positiveOrthant n) d

/-- Unfolding characterization for `IsUtilityDemandMaximizer`. -/
@[simp]
theorem isUtilityDemandMaximizer_iff {n : Type*} [Fintype n] {U : (n → ℝ) → ℝ} {p d : n → ℝ} :
    IsUtilityDemandMaximizer U p d ↔
      d ∈ Optimization.positiveOrthant n ∧
        IsMaxOn (fun dTilde ↦ U dTilde - dotProduct p dTilde)
          (Optimization.positiveOrthant n) d :=
  Iff.rfl

/-- Uniqueness of the utility-maximizing demand (`pricing.tex`, lines 335–338): when `U` is
strictly concave on `Optimization.positiveOrthant n`, at most one demand vector `d` maximizes
`U(d̃) - pᵀ d̃` over `Optimization.positiveOrthant n`. -/
theorem eq_of_isUtilityDemandMaximizer_of_strictConcaveOn {n : Type*} [Fintype n]
    {U : (n → ℝ) → ℝ} {p d₁ d₂ : n → ℝ}
    (hU : StrictConcaveOn ℝ (Optimization.positiveOrthant n) U)
    (h₁ : IsUtilityDemandMaximizer U p d₁)
    (h₂ : IsUtilityDemandMaximizer U p d₂) :
    d₁ = d₂ := by
  by_contra hNe
  set m : n → ℝ := (1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂
  have hmMem : m ∈ Optimization.positiveOrthant n :=
    hU.1 h₁.1 h₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hStrict : (1 / 2 : ℝ) • U d₁ + (1 / 2 : ℝ) • U d₂ < U m :=
    hU.2 h₁.1 h₂.1 hNe (by norm_num) (by norm_num) (by norm_num)
  have hDot :
      dotProduct p m = (1 / 2 : ℝ) * dotProduct p d₁ + (1 / 2 : ℝ) * dotProduct p d₂ := by
    simp only [m, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hMax1 : U m - dotProduct p m ≤ U d₁ - dotProduct p d₁ := h₁.2 hmMem
  have hMax2 : U m - dotProduct p m ≤ U d₂ - dotProduct p d₂ := h₂.2 hmMem
  simp only [smul_eq_mul] at hStrict
  linarith

/-- Coordinate gradient `∇U(d)` of a utility function `U : (n → ℝ) → ℝ` at `d`. -/
noncomputable def utilityGrad {n : Type*} [DecidableEq n] (U : (n → ℝ) → ℝ) (d : n → ℝ) : n → ℝ :=
  fun i ↦ fderiv ℝ U d (Pi.single i 1)

/-- Coordinate evaluation of `utilityGrad`. -/
@[simp]
theorem utilityGrad_apply {n : Type*} [DecidableEq n] (U : (n → ℝ) → ℝ) (d : n → ℝ) (i : n) :
    utilityGrad U d i = fderiv ℝ U d (Pi.single i 1) :=
  rfl

/-- Hessian matrix `∇²U(d)` of a utility function `U : (n → ℝ) → ℝ` at `d`. -/
noncomputable def utilityHessian {n : Type*} [DecidableEq n] (U : (n → ℝ) → ℝ) (d : n → ℝ) :
    Matrix n n ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ utilityGrad U x i) d (Pi.single j 1)

/-- Entry evaluation of `utilityHessian`. -/
@[simp]
theorem utilityHessian_apply {n : Type*} [DecidableEq n] (U : (n → ℝ) → ℝ) (d : n → ℝ) (i j : n) :
    utilityHessian U d i j = fderiv ℝ (fun x ↦ utilityGrad U x i) d (Pi.single j 1) :=
  rfl

/-- Jacobian matrix `D𝒟(p)` of a demand map `𝒟 : (n → ℝ) → (n → ℝ)` at `p`. -/
noncomputable def jacobianMatrix {n : Type*} [DecidableEq n]
    (D : (n → ℝ) → (n → ℝ)) (p : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ D p (Pi.single j 1) i

/-- Entry evaluation of `jacobianMatrix`. -/
@[simp]
theorem jacobianMatrix_apply {n : Type*} [DecidableEq n]
    (D : (n → ℝ) → (n → ℝ)) (p : n → ℝ) (i j : n) :
    jacobianMatrix D p i j = fderiv ℝ D p (Pi.single j 1) i :=
  rfl

private lemma fderiv_clm_apply_const_vec {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : E → E →L[ℝ] F} {x : E}
    (hc : DifferentiableAt ℝ c x) (v w : E) :
    fderiv ℝ (fun y ↦ c y v) x w = fderiv ℝ c x w v := by
  have h := fderiv_clm_apply hc (differentiableAt_const v)
  have hEval := congrArg (fun L ↦ L w) h
  simpa [fderiv_const] using hEval

private lemma differentiableAt_fderiv_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : E → ℝ} {d : E} (hU : ContDiffAt ℝ 2 U d) :
    DifferentiableAt ℝ (fderiv ℝ U) d :=
  (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

private lemma pi_eq_sum_single {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) :
    v = ∑ i : n, v i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma linear_dotProduct_clm {n : Type*} [Fintype n] (p : n → ℝ) :
    ∃ L : (n → ℝ) →L[ℝ] ℝ, ∀ x : n → ℝ, L x = dotProduct p x := by
  refine ⟨∑ i : n, p i • ContinuousLinearMap.proj (R := ℝ) i, fun x ↦ ?_⟩
  simp [dotProduct]

/-- First-order optimality condition: at any interior maximizer `d > 0` of `U(d̃) - pᵀ d̃`,
the gradient of `U` equals `p`. -/
theorem utilityGrad_eq_of_isUtilityDemandMaximizer {n : Type*} [Fintype n] [DecidableEq n]
    {U : (n → ℝ) → ℝ} {p d : n → ℝ}
    (hMax : IsUtilityDemandMaximizer U p d) (hU : DifferentiableAt ℝ U d) :
    utilityGrad U d = p := by
  obtain ⟨L, hL⟩ := linear_dotProduct_clm p
  have hSub : HasFDerivAt (fun x ↦ U x - dotProduct p x) (fderiv ℝ U d - L) d := by
    have hL' : HasFDerivAt (fun x ↦ dotProduct p x) L d := by
      simpa [funext hL] using L.hasFDerivAt (x := d)
    exact hU.hasFDerivAt.sub hL'
  have hLoc : IsLocalMax (fun x ↦ U x - dotProduct p x) d :=
    hMax.2.isLocalMax (isOpen_positiveOrthant.mem_nhds hMax.1)
  have hZero : fderiv ℝ U d - L = 0 := by
    rw [← hSub.fderiv, hLoc.fderiv_eq_zero]
  have hEq : fderiv ℝ U d = L := sub_eq_zero.mp hZero
  ext i
  rw [utilityGrad_apply, hEq, hL]
  simp [dotProduct, Pi.single_apply]

/-- Symmetry of the utility Hessian `∇²U(d)` at any point where `U` is `C²`. -/
theorem isSymm_utilityHessian_of_contDiffAt {n : Type*} [Fintype n] [DecidableEq n]
    {U : (n → ℝ) → ℝ} {d : n → ℝ} (hU : ContDiffAt ℝ 2 U d) :
    (utilityHessian U d).IsSymm := by
  have hDf : DifferentiableAt ℝ (fderiv ℝ U) d := differentiableAt_fderiv_of_contDiffAt_two hU
  have hSymm : IsSymmSndFDerivAt ℝ U d := hU.isSymmSndFDerivAt (by simp)
  ext i j
  simp only [Matrix.transpose_apply, utilityHessian_apply, utilityGrad_apply]
  rw [fderiv_clm_apply_const_vec hDf (Pi.single j 1) (Pi.single i 1),
    fderiv_clm_apply_const_vec hDf (Pi.single i 1) (Pi.single j 1)]
  exact hSymm.eq (Pi.single i 1) (Pi.single j 1)

private lemma quadForm_utilityHessian_eq_sndFDeriv {n : Type*} [Fintype n] [DecidableEq n]
    {U : (n → ℝ) → ℝ} {d : n → ℝ} (hU : ContDiffAt ℝ 2 U d) (v : n → ℝ) :
    dotProduct v (utilityHessian U d *ᵥ v) = fderiv ℝ (fderiv ℝ U) d v v := by
  have hDf : DifferentiableAt ℝ (fderiv ℝ U) d := differentiableAt_fderiv_of_contDiffAt_two hU
  have hSymm : IsSymmSndFDerivAt ℝ U d := hU.isSymmSndFDerivAt (by simp)
  have hv : v = ∑ i : n, v i • Pi.single i (1 : ℝ) := pi_eq_sum_single v
  have hExpand :
      fderiv ℝ (fderiv ℝ U) d v v =
        ∑ i : n, ∑ j : n,
          v i * v j * fderiv ℝ (fderiv ℝ U) d (Pi.single i 1) (Pi.single j 1) := by
    calc
      fderiv ℝ (fderiv ℝ U) d v v =
          fderiv ℝ (fderiv ℝ U) d (∑ i : n, v i • Pi.single i (1 : ℝ)) v := by
        nth_rw 1 [hv]
      _ = ∑ i : n, v i * fderiv ℝ (fderiv ℝ U) d (Pi.single i 1) v := by
        rw [map_sum, sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_apply, smul_eq_mul]
      _ = ∑ i : n, ∑ j : n,
            v i * v j * fderiv ℝ (fderiv ℝ U) d (Pi.single i 1) (Pi.single j 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        nth_rw 2 [hv]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        ring
  rw [hExpand]
  simp only [dotProduct, mulVec, utilityHessian_apply, utilityGrad_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_clm_apply_const_vec hDf (Pi.single i 1) (Pi.single j 1),
    hSymm.eq (Pi.single j 1) (Pi.single i 1)]
  ring

private lemma deriv_nonpos_of_antitoneOn_Ioo {f : ℝ → ℝ} {a b c d : ℝ}
    (hAnt : AntitoneOn f (Set.Ioo a b)) (hc : c ∈ Set.Ioo a b) (hd : HasDerivAt f d c) :
    d ≤ 0 := by
  have hWithin : HasDerivWithinAt f d (Set.Ioi c) c := hd.hasDerivWithinAt
  have hNotMem : c ∉ Set.Ioi c := Set.notMem_Ioi.mpr le_rfl
  have hSlope : Filter.Tendsto (slope f c) (nhdsWithin c (Set.Ioi c)) (nhds d) :=
    (hasDerivWithinAt_iff_tendsto_slope' hNotMem).mp hWithin
  have hEv : ∀ᶠ t in nhdsWithin c (Set.Ioi c), slope f c t ≤ 0 := by
    have hIoo : Set.Ioo a b ∈ nhds c := isOpen_Ioo.mem_nhds hc
    filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with t htIoo htGt
    simp only [Set.mem_Ioi] at htGt
    have hPos : 0 < t - c := sub_pos.mpr htGt
    have hLe : f t ≤ f c := hAnt hc htIoo htGt.le
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hLe) hPos.le
  exact le_of_tendsto hSlope hEv

/-- Negative semidefiniteness of `∇²U(d)` for a concave `C²` utility function on the positive
orthant. -/
theorem neg_utilityHessian_posSemidef_of_concaveOn {n : Type*} [Fintype n] [DecidableEq n]
    {U : (n → ℝ) → ℝ} {d : n → ℝ}
    (hConc : ConcaveOn ℝ (Optimization.positiveOrthant n) U)
      (hd : d ∈ Optimization.positiveOrthant n)
    (hU : ContDiffAt ℝ 2 U d) :
    (-utilityHessian U d).PosSemidef := by
  have hSymm : (utilityHessian U d).IsSymm := isSymm_utilityHessian_of_contDiffAt hU
  have hHerm : (-utilityHessian U d).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, star_trivial]
    exact congrArg Neg.neg (hSymm.apply i j)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v ↦ ?_⟩
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg]
  rw [quadForm_utilityHessian_eq_sndFDeriv hU v]
  have hDf : DifferentiableAt ℝ (fderiv ℝ U) d := differentiableAt_fderiv_of_contDiffAt_two hU
  have hEvDiff : ∀ᶠ x in nhds d, DifferentiableAt ℝ U x := by
    filter_upwards [hU.eventually (by simp)] with x hx
    exact hx.differentiableAt (by norm_num)
  have hContLine : Continuous (fun t : ℝ ↦ d + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hEvLine : ∀ᶠ t in nhds (0 : ℝ),
      d + t • v ∈ Optimization.positiveOrthant n ∧ DifferentiableAt ℝ U (d + t • v) := by
    have h0 : d + (0 : ℝ) • v = d := by simp
    have hNhds : Filter.Tendsto (fun t : ℝ ↦ d + t • v) (nhds (0 : ℝ)) (nhds d) := by
      have hContAt : ContinuousAt (fun t : ℝ ↦ d + t • v) (0 : ℝ) := hContLine.continuousAt
      simpa [ContinuousAt, h0] using hContAt
    have hOpen : Optimization.positiveOrthant n ∈ nhds d := isOpen_positiveOrthant.mem_nhds hd
    exact hNhds.eventually (Filter.inter_mem hOpen hEvDiff)
  obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff.mp hEvLine
  set g : ℝ → ℝ := fun t ↦ U (d + t • v)
  have hInIoo : ∀ t ∈ Set.Ioo (-ε) ε,
      d + t • v ∈ Optimization.positiveOrthant n ∧ DifferentiableAt ℝ U (d + t • v) := by
    intro t ht
    apply hBall
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ht
  have hConcG : ConcaveOn ℝ (Set.Ioo (-ε) ε) g := by
    refine ⟨convex_Ioo (-ε) ε, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hPt : d + (a • t₁ + b • t₂) • v = a • (d + t₁ • v) + b • (d + t₂ • v) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        d i + (a * t₁ + b * t₂) * v i = (a + b) * d i + (a * t₁ + b * t₂) * v i := by
          rw [hab, one_mul]
        _ = a * (d i + t₁ * v i) + b * (d i + t₂ * v i) := by ring
    change a * U (d + t₁ • v) + b * U (d + t₂ • v) ≤ U (d + (a • t₁ + b • t₂) • v)
    rw [hPt]
    exact hConc.2 (hInIoo t₁ ht₁).1 (hInIoo t₂ ht₂).1 ha hb hab
  have hDerivG : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt g (fderiv ℝ U (d + t • v) v) t := by
    intro t ht
    have hLine : HasDerivAt (fun s : ℝ ↦ d + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add d
    exact (hInIoo t ht).2.hasFDerivAt.comp_hasDerivAt t hLine
  have hAnt : AntitoneOn (deriv g) (Set.Ioo (-ε) ε) :=
    hConcG.antitoneOn_deriv fun t ht ↦ (hDerivG t ht).differentiableAt
  have hLine0 : HasDerivAt (fun s : ℝ ↦ d + s • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add d
  have hFDerivV : HasFDerivAt (fun x ↦ fderiv ℝ U x v)
      (fderiv ℝ (fun x ↦ fderiv ℝ U x v) d) (d + (0 : ℝ) • v) := by
    simpa using (hDf.clm_apply (differentiableAt_const v)).hasFDerivAt
  have hSecond0 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ U (d + t • v) v)
      (fderiv ℝ (fderiv ℝ U) d v v) (0 : ℝ) := by
    have hComp : HasDerivAt ((fun x ↦ fderiv ℝ U x v) ∘ fun s : ℝ ↦ d + s • v)
        (fderiv ℝ (fun x ↦ fderiv ℝ U x v) d v) (0 : ℝ) :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hFDerivV hLine0
    rw [fderiv_clm_apply_const_vec hDf v v] at hComp
    exact hComp
  have hEqEv : deriv g =ᶠ[nhds (0 : ℝ)] fun t : ℝ ↦ fderiv ℝ U (d + t • v) v := by
    have hMem0 : Set.Ioo (-ε) ε ∈ nhds (0 : ℝ) :=
      isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩
    filter_upwards [hMem0] with t ht
    exact (hDerivG t ht).deriv
  have hDerivDeriv0 : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ U) d v v) (0 : ℝ) :=
    hSecond0.congr_of_eventuallyEq hEqEv
  exact deriv_nonpos_of_antitoneOn_Ioo hAnt ⟨neg_lt_zero.mpr hε, hε⟩ hDerivDeriv0

/-- Implicit differentiation of `∇U(𝒟(p)) = p` yields `∇²U(𝒟(pNom)) * D𝒟(pNom) = I`. -/
theorem utilityHessian_mul_jacobian_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {U : (n → ℝ) → ℝ} {D : (n → ℝ) → (n → ℝ)} {pNom : n → ℝ}
    (hMax : ∀ᶠ p in nhds pNom, IsUtilityDemandMaximizer U p (D p))
    (hU : ContDiffAt ℝ 2 U (D pNom))
    (hD : DifferentiableAt ℝ D pNom) :
    utilityHessian U (D pNom) * jacobianMatrix D pNom = 1 := by
  have hDf : DifferentiableAt ℝ (fderiv ℝ U) (D pNom) :=
    differentiableAt_fderiv_of_contDiffAt_two hU
  have hEvDiff : ∀ᶠ x in nhds (D pNom), DifferentiableAt ℝ U x := by
    filter_upwards [hU.eventually (by simp)] with x hx
    exact hx.differentiableAt (by norm_num)
  have hEvGrad : ∀ᶠ p in nhds pNom, utilityGrad U (D p) = p := by
    filter_upwards [hMax, hD.continuousAt.eventually hEvDiff] with p hpMax hpDiff
    exact utilityGrad_eq_of_isUtilityDemandMaximizer hpMax hpDiff
  have hGradCoordDiff : ∀ i : n, DifferentiableAt ℝ (fun x ↦ utilityGrad U x i) (D pNom) := by
    intro i
    exact hDf.clm_apply (differentiableAt_const (Pi.single i 1))
  have hGradDiff : DifferentiableAt ℝ (utilityGrad U) (D pNom) :=
    differentiableAt_pi.mpr hGradCoordDiff
  have hCompId : fderiv ℝ (utilityGrad U ∘ D) pNom = ContinuousLinearMap.id ℝ (n → ℝ) := by
    have hEq : (utilityGrad U ∘ D) =ᶠ[nhds pNom] id := hEvGrad
    rw [hEq.fderiv_eq, fderiv_id]
  have hChain : (fderiv ℝ (utilityGrad U) (D pNom)).comp (fderiv ℝ D pNom) =
      ContinuousLinearMap.id ℝ (n → ℝ) := by
    rw [← fderiv_comp pNom hGradDiff hD, hCompId]
  have hCoordApply : ∀ (w : n → ℝ) (i : n),
      fderiv ℝ (utilityGrad U) (D pNom) w i =
        fderiv ℝ (fun x ↦ utilityGrad U x i) (D pNom) w := by
    intro w i
    have hPi : HasFDerivAt (utilityGrad U)
        (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun x ↦ utilityGrad U x k) (D pNom)) (D pNom) :=
      hasFDerivAt_pi.mpr fun k ↦ (hGradCoordDiff k).hasFDerivAt
    rw [hPi.fderiv]
    rfl
  ext i j
  have hEval := congrArg (fun L ↦ L (Pi.single j (1 : ℝ)) i) hChain
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hEval
  rw [hCoordApply] at hEval
  have hExpand : fderiv ℝ D pNom (Pi.single j 1) =
      ∑ k : n, (fderiv ℝ D pNom (Pi.single j 1) k) • Pi.single k (1 : ℝ) :=
    pi_eq_sum_single (fderiv ℝ D pNom (Pi.single j 1))
  rw [hExpand, map_sum] at hEval
  simp only [map_smul, smul_eq_mul] at hEval
  rw [Matrix.mul_apply]
  have hOne : (1 : Matrix n n ℝ) i j = (Pi.single j (1 : ℝ) : n → ℝ) i := by
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [hOne, ← hEval]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [utilityHessian_apply, jacobianMatrix_apply]
  ring

/-- Repaired first-order derivative formula for utility-based demand (`pricing.tex`, line 354):
`D𝒟(pNom) = (∇²U(dNom))⁻¹` with `dNom = 𝒟(pNom)`. -/
theorem jacobian_eq_inv_utilityHessian {n : Type*} [Fintype n] [DecidableEq n]
    {U : (n → ℝ) → ℝ} {D : (n → ℝ) → (n → ℝ)} {pNom : n → ℝ}
    (hMax : ∀ᶠ p in nhds pNom, IsUtilityDemandMaximizer U p (D p))
    (hU : ContDiffAt ℝ 2 U (D pNom))
    (hD : DifferentiableAt ℝ D pNom) :
    jacobianMatrix D pNom = (utilityHessian U (D pNom))⁻¹ :=
  (Matrix.inv_eq_right_inv (utilityHessian_mul_jacobian_eq_one hMax hU hD)).symm

/-- For a concave `C²` utility function whose demand map is differentiable at `pNom`,
`-∇²U(𝒟(pNom))` is symmetric positive definite. -/
theorem neg_utilityHessian_posDef_of_utility {n : Type*} [Fintype n] [DecidableEq n]
    {U : (n → ℝ) → ℝ} {D : (n → ℝ) → (n → ℝ)} {pNom : n → ℝ}
    (hConc : ConcaveOn ℝ (Optimization.positiveOrthant n) U)
    (hMax : ∀ᶠ p in nhds pNom, IsUtilityDemandMaximizer U p (D p))
    (hU : ContDiffAt ℝ 2 U (D pNom))
    (hD : DifferentiableAt ℝ D pNom) :
    (-utilityHessian U (D pNom)).PosDef := by
  have hPsd : (-utilityHessian U (D pNom)).PosSemidef :=
    neg_utilityHessian_posSemidef_of_concaveOn hConc hMax.self_of_nhds.1 hU
  have hMul : utilityHessian U (D pNom) * jacobianMatrix D pNom = 1 :=
    utilityHessian_mul_jacobian_eq_one hMax hU hD
  have hDetNe : (utilityHessian U (D pNom)).det ≠ 0 := by
    intro h0
    have hDet := congrArg Matrix.det hMul
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hDet
    exact zero_ne_one hDet
  have hNegDetNe : (-utilityHessian U (D pNom)).det ≠ 0 := by
    rw [Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hDetNe
  exact hPsd.posDef_iff_det_ne_zero.mpr hNegDetNe

/-- End-to-end consequence of utility-based demand (`pricing.tex`, lines 357–374):
for a concave `C²` utility function with differentiable demand map `𝒟` at positive nominal prices
`pNom`, the revenue-scaled local elasticity matrix `diag(rNom) * E^util` is negative definite and
every self-elasticity `E^util_{ii}` is strictly negative. -/
theorem negDef_diagonal_mul_utilElasticityMatrix_of_utility {n : Type*} [Fintype n] [DecidableEq n]
    {U : (n → ℝ) → ℝ} {D : (n → ℝ) → (n → ℝ)} {pNom : n → ℝ}
    (hpNom : ∀ i, 0 < pNom i)
    (hConc : ConcaveOn ℝ (Optimization.positiveOrthant n) U)
    (hMax : ∀ᶠ p in nhds pNom, IsUtilityDemandMaximizer U p (D p))
    (hU : ContDiffAt ℝ 2 U (D pNom))
    (hD : DifferentiableAt ℝ D pNom) :
    (-(Matrix.diagonal (fun i ↦ pNom i * D pNom i) *
        ((Matrix.diagonal (D pNom))⁻¹ * jacobianMatrix D pNom *
          Matrix.diagonal pNom))).PosDef ∧
      ∀ i, ((Matrix.diagonal (D pNom))⁻¹ * jacobianMatrix D pNom *
        Matrix.diagonal pNom) i i < 0 := by
  have hdNom : ∀ i, 0 < D pNom i := hMax.self_of_nhds.1
  have hJ : jacobianMatrix D pNom = (utilityHessian U (D pNom))⁻¹ :=
    jacobian_eq_inv_utilityHessian hMax hU hD
  have hH : (-utilityHessian U (D pNom)).PosDef :=
    neg_utilityHessian_posDef_of_utility hConc hMax hU hD
  rw [hJ]
  exact ⟨negDef_diagonal_mul_utilElasticityMatrix (fun i ↦ (hpNom i).ne')
      (fun i ↦ (hdNom i).ne') hH,
    fun i ↦ utilElasticityMatrix_diag_neg hpNom hdNom hH i⟩

/-- Symmetry of the revenue-scaled local elasticity matrix `diag(rNom) * E^util` arising from a
concave `C²` utility-based demand model (`pricing.tex`, lines 371–373). -/
theorem isSymm_diagonal_mul_utilElasticityMatrix_of_utility {n : Type*} [Fintype n] [DecidableEq n]
    {U : (n → ℝ) → ℝ} {D : (n → ℝ) → (n → ℝ)} {pNom : n → ℝ}
    (hpNom : ∀ i, 0 < pNom i)
    (hConc : ConcaveOn ℝ (Optimization.positiveOrthant n) U)
    (hMax : ∀ᶠ p in nhds pNom, IsUtilityDemandMaximizer U p (D p))
    (hU : ContDiffAt ℝ 2 U (D pNom))
    (hD : DifferentiableAt ℝ D pNom) :
    (Matrix.diagonal (fun i ↦ pNom i * D pNom i) *
      ((Matrix.diagonal (D pNom))⁻¹ * jacobianMatrix D pNom *
        Matrix.diagonal pNom)).IsSymm := by
  have hPosDef := (negDef_diagonal_mul_utilElasticityMatrix_of_utility hpNom hConc hMax hU hD).1
  simpa [Matrix.IsSymm] using hPosDef.isHermitian.neg

/-- Log-demand map `π ↦ δ` induced by a demand function `𝒟` around nominal prices `pNom`, where
`p_j = pNom_j * exp(π_j)` and `δ_i = log(𝒟(p)_i / 𝒟(pNom)_i)` (`pricing.tex`, lines 357–366). -/
noncomputable def utilLogDemandMap {n : Type*} (D : (n → ℝ) → (n → ℝ))
    (pNom π : n → ℝ) : n → ℝ :=
  fun i ↦ Real.log (D (fun j ↦ pNom j * Real.exp (π j)) i / D pNom i)

/-- Coordinate evaluation of `utilLogDemandMap`. -/
@[simp]
theorem utilLogDemandMap_apply {n : Type*} (D : (n → ℝ) → (n → ℝ))
    (pNom π : n → ℝ) (i : n) :
    utilLogDemandMap D pNom π i =
      Real.log (D (fun j ↦ pNom j * Real.exp (π j)) i / D pNom i) :=
  rfl

/-- At zero log-price perturbation `π = 0`, the log-demand perturbation vanishes when nominal
demands are nonzero. -/
@[simp]
theorem utilLogDemandMap_zero {n : Type*} {D : (n → ℝ) → (n → ℝ)} {pNom : n → ℝ}
    (hdNom : ∀ i, D pNom i ≠ 0) :
    utilLogDemandMap D pNom 0 = 0 := by
  ext i
  simp [utilLogDemandMap_apply, div_self (hdNom i)]

/-- Chain-rule Jacobian of the log-demand map `utilLogDemandMap D pNom` at `π = 0`:
`D(δ)(0) = diag(𝒟(pNom))⁻¹ * D𝒟(pNom) * diag(pNom)`. -/
theorem jacobian_utilLogDemandMap_zero_eq {n : Type*} [Fintype n] [DecidableEq n]
    {D : (n → ℝ) → (n → ℝ)} {pNom : n → ℝ}
    (hdNom : ∀ i, D pNom i ≠ 0) (hD : DifferentiableAt ℝ D pNom) :
    jacobianMatrix (utilLogDemandMap D pNom) 0 =
      (Matrix.diagonal (D pNom))⁻¹ * jacobianMatrix D pNom * Matrix.diagonal pNom := by
  let φ : (n → ℝ) → (n → ℝ) := fun π j ↦ pNom j * Real.exp (π j)
  let Lφ : (n → ℝ) →L[ℝ] (n → ℝ) :=
    ContinuousLinearMap.pi fun j ↦
      pNom j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j
  have hφ0 : φ 0 = pNom := by
    ext j
    simp [φ]
  have hφ : HasFDerivAt φ Lφ 0 := by
    refine hasFDerivAt_pi.mpr fun j ↦ ?_
    have hProj : HasFDerivAt (fun π : n → ℝ ↦ π j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).hasFDerivAt
    have hExp : HasFDerivAt (fun π : n → ℝ ↦ Real.exp (π j))
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j) 0 := by
      simpa using hProj.exp
    exact hExp.const_mul (pNom j)
  have hDφ : HasFDerivAt (D ∘ φ) ((fderiv ℝ D pNom).comp Lφ) 0 := by
    have hD' : HasFDerivAt D (fderiv ℝ D pNom) (φ 0) := by
      simpa [hφ0] using hD.hasFDerivAt
    exact hD'.comp 0 hφ
  have hLog : HasFDerivAt (utilLogDemandMap D pNom)
      (ContinuousLinearMap.pi fun i ↦
        (D pNom i)⁻¹ •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).comp
            ((fderiv ℝ D pNom).comp Lφ))) 0 := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have hCoord : HasFDerivAt (fun π ↦ D (φ π) i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).comp
          ((fderiv ℝ D pNom).comp Lφ)) 0 :=
      (hasFDerivAt_pi'.mp hDφ) i
    have hDiv : HasFDerivAt (fun π ↦ D (φ π) i / D pNom i)
        ((D pNom i)⁻¹ •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).comp
            ((fderiv ℝ D pNom).comp Lφ))) 0 := by
      simpa only [div_eq_inv_mul] using hCoord.const_mul (D pNom i)⁻¹
    have hVal : D (φ 0) i / D pNom i = 1 := by
      rw [hφ0, div_self (hdNom i)]
    have hComp : HasFDerivAt (fun π ↦ Real.log (D (φ π) i / D pNom i))
        ((D (φ 0) i / D pNom i)⁻¹ •
          ((D pNom i)⁻¹ •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).comp
              ((fderiv ℝ D pNom).comp Lφ)))) 0 :=
      hDiv.log (by rw [hVal]; exact one_ne_zero)
    rw [hVal, inv_one, one_smul] at hComp
    exact hComp
  have hLφSingle : ∀ j : n, Lφ (Pi.single j (1 : ℝ)) = pNom j • Pi.single j (1 : ℝ) := by
    intro j
    ext k
    simp only [Lφ, ContinuousLinearMap.pi_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hkj : k = j
    · subst hkj
      simp
    · simp [hkj]
  ext i j
  rw [jacobianMatrix_apply, hLog.fderiv]
  simp only [ContinuousLinearMap.pi_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [hLφSingle j, map_smul, Pi.smul_apply, smul_eq_mul]
  have hInv : Ring.inverse (D pNom) i = (D pNom i)⁻¹ := by
    have hUnit : IsUnit (D pNom) := Pi.isUnit_iff.mpr fun k ↦ (hdNom k).isUnit
    have hi := congr_fun (Ring.mul_inverse_cancel (D pNom) hUnit) i
    simp only [Pi.mul_apply, Pi.one_apply] at hi
    exact eq_inv_of_mul_eq_one_right hi
  rw [Matrix.inv_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, jacobianMatrix_apply, hInv]
  ring

/-- Rigorous first-order log-coordinate elasticity derivation (`pricing.tex`, lines 357–366):
for a utility-maximizing demand map `𝒟` of a `C²` utility `U` at nominal prices `pNom`,
the Jacobian of the log-demand map at `π = 0` equals
`utilElasticityMatrix pNom (𝒟 pNom) (utilityHessian U (𝒟 pNom))`. -/
theorem jacobian_utilLogDemandMap_zero {n : Type*} [Fintype n] [DecidableEq n]
    {U : (n → ℝ) → ℝ} {D : (n → ℝ) → (n → ℝ)} {pNom : n → ℝ}
    (hMax : ∀ᶠ p in nhds pNom, IsUtilityDemandMaximizer U p (D p))
    (hU : ContDiffAt ℝ 2 U (D pNom))
    (hD : DifferentiableAt ℝ D pNom) :
    jacobianMatrix (utilLogDemandMap D pNom) 0 =
      utilElasticityMatrix pNom (D pNom) (utilityHessian U (D pNom)) := by
  have hdNom : ∀ i, D pNom i ≠ 0 := fun i ↦ (hMax.self_of_nhds.1 i).ne'
  rw [jacobian_utilLogDemandMap_zero_eq hdNom hD, jacobian_eq_inv_utilityHessian hMax hU hD]
  rfl

/-- Revenue-scaled `utilElasticityMatrix` at `∇²U(𝒟(pNom))` is negative definite and has strictly
negative diagonal entries (`pricing.tex`, lines 367–374). -/
theorem negDef_diagonal_mul_utilElasticityMatrix_of_concave {n : Type*} [Fintype n] [DecidableEq n]
    {U : (n → ℝ) → ℝ} {D : (n → ℝ) → (n → ℝ)} {pNom : n → ℝ}
    (hpNom : ∀ i, 0 < pNom i)
    (hConc : ConcaveOn ℝ (Optimization.positiveOrthant n) U)
    (hMax : ∀ᶠ p in nhds pNom, IsUtilityDemandMaximizer U p (D p))
    (hU : ContDiffAt ℝ 2 U (D pNom))
    (hD : DifferentiableAt ℝ D pNom) :
    (-(Matrix.diagonal (fun i ↦ pNom i * D pNom i) *
        utilElasticityMatrix pNom (D pNom) (utilityHessian U (D pNom)))).PosDef ∧
      ∀ i, utilElasticityMatrix pNom (D pNom) (utilityHessian U (D pNom)) i i < 0 := by
  have hdNom : ∀ i, 0 < D pNom i := hMax.self_of_nhds.1
  have hH : (-utilityHessian U (D pNom)).PosDef :=
    neg_utilityHessian_posDef_of_utility hConc hMax hU hD
  exact ⟨negDef_diagonal_mul_utilElasticityMatrix (fun i ↦ (hpNom i).ne')
      (fun i ↦ (hdNom i).ne') hH,
    fun i ↦ utilElasticityMatrix_diag_neg hpNom hdNom hH i⟩

/-- Revenue-scaled `utilElasticityMatrix` at `∇²U(𝒟(pNom))` is symmetric
(`pricing.tex`, lines 371–373). -/
theorem isSymm_diagonal_mul_utilElasticityMatrix_of_concave {n : Type*} [Fintype n] [DecidableEq n]
    {U : (n → ℝ) → ℝ} {D : (n → ℝ) → (n → ℝ)} {pNom : n → ℝ}
    (hpNom : ∀ i, 0 < pNom i)
    (hConc : ConcaveOn ℝ (Optimization.positiveOrthant n) U)
    (hMax : ∀ᶠ p in nhds pNom, IsUtilityDemandMaximizer U p (D p))
    (hU : ContDiffAt ℝ 2 U (D pNom))
    (hD : DifferentiableAt ℝ D pNom) :
    (Matrix.diagonal (fun i ↦ pNom i * D pNom i) *
      utilElasticityMatrix pNom (D pNom) (utilityHessian U (D pNom))).IsSymm := by
  have hPosDef := (negDef_diagonal_mul_utilElasticityMatrix_of_concave hpNom hConc hMax hU hD).1
  simpa [Matrix.IsSymm] using hPosDef.isHermitian.neg

/-- Revenue-scaled Jacobian `jacobianMatrix (utilLogDemandMap D pNom) 0` of the log-demand map
is negative definite and has strictly negative self-elasticities (`pricing.tex`, lines 357–374). -/
theorem negDef_diagonal_mul_jacobian_utilLogDemandMap_zero {n : Type*} [Fintype n] [DecidableEq n]
    {U : (n → ℝ) → ℝ} {D : (n → ℝ) → (n → ℝ)} {pNom : n → ℝ}
    (hpNom : ∀ i, 0 < pNom i)
    (hConc : ConcaveOn ℝ (Optimization.positiveOrthant n) U)
    (hMax : ∀ᶠ p in nhds pNom, IsUtilityDemandMaximizer U p (D p))
    (hU : ContDiffAt ℝ 2 U (D pNom))
    (hD : DifferentiableAt ℝ D pNom) :
    (-(Matrix.diagonal (fun i ↦ pNom i * D pNom i) *
        jacobianMatrix (utilLogDemandMap D pNom) 0)).PosDef ∧
      ∀ i, jacobianMatrix (utilLogDemandMap D pNom) 0 i i < 0 := by
  rw [jacobian_utilLogDemandMap_zero hMax hU hD]
  exact negDef_diagonal_mul_utilElasticityMatrix_of_concave hpNom hConc hMax hU hD

/-- Revenue-scaled Jacobian `jacobianMatrix (utilLogDemandMap D pNom) 0` of the log-demand map
is symmetric (`pricing.tex`, lines 371–373). -/
theorem isSymm_diagonal_mul_jacobian_utilLogDemandMap_zero {n : Type*} [Fintype n] [DecidableEq n]
    {U : (n → ℝ) → ℝ} {D : (n → ℝ) → (n → ℝ)} {pNom : n → ℝ}
    (hpNom : ∀ i, 0 < pNom i)
    (hConc : ConcaveOn ℝ (Optimization.positiveOrthant n) U)
    (hMax : ∀ᶠ p in nhds pNom, IsUtilityDemandMaximizer U p (D p))
    (hU : ContDiffAt ℝ 2 U (D pNom))
    (hD : DifferentiableAt ℝ D pNom) :
    (Matrix.diagonal (fun i ↦ pNom i * D pNom i) *
      jacobianMatrix (utilLogDemandMap D pNom) 0).IsSymm := by
  rw [jacobian_utilLogDemandMap_zero hMax hU hD]
  exact isSymm_diagonal_mul_utilElasticityMatrix_of_concave hpNom hConc hMax hU hD

end UtilityCalculus

section WitnessesAndDiscrepancy

private lemma log_sub_mul_le_log_inv_sub_one {p d : ℝ} (hp : 0 < p) (hd : 0 < d) :
    Real.log d - p * d ≤ Real.log (1 / p) - p * (1 / p) := by
  have hLog : Real.log (p * d) ≤ p * d - 1 := Real.log_le_sub_one_of_pos (mul_pos hp hd)
  rw [Real.log_mul hp.ne' hd.ne'] at hLog
  rw [one_div, Real.log_inv, mul_inv_cancel₀ hp.ne']
  linarith

/-- Non-degenerate 2-product witness showing all hypotheses of
`negDef_diagonal_mul_utilElasticityMatrix_of_utility` hold simultaneously for
`U(d) = log(d₀) + log(d₁)`, `𝒟(p) = (p₀⁻¹, p₁⁻¹)`, and `pNom = (2, 4)`. -/
theorem exists_nontrivial_utilityDemand_instance :
    ∃ (U : (Fin 2 → ℝ) → ℝ) (D : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (pNom : Fin 2 → ℝ),
      (∀ i, 0 < pNom i) ∧
        pNom 0 ≠ pNom 1 ∧
        ConcaveOn ℝ (Optimization.positiveOrthant (Fin 2)) U ∧
        (∀ᶠ p in nhds pNom, IsUtilityDemandMaximizer U p (D p)) ∧
        ContDiffAt ℝ 2 U (D pNom) ∧
        DifferentiableAt ℝ D pNom := by
  let U : (Fin 2 → ℝ) → ℝ := fun d ↦ Real.log (d 0) + Real.log (d 1)
  let D : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p i ↦ (p i)⁻¹
  let pNom : Fin 2 → ℝ := ![2, 4]
  refine ⟨U, D, pNom, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [pNom]
  · norm_num [pNom]
  · have hCoord : ∀ k : Fin 2,
    ConcaveOn ℝ (Optimization.positiveOrthant (Fin 2)) (fun d ↦ Real.log (d k)) := by
      intro k
      refine ⟨convex_positiveOrthant, fun x hx y hy a b ha hb hab ↦ ?_⟩
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        strictConcaveOn_log_Ioi.concaveOn.2 (hx k) (hy k) ha hb hab
    exact (hCoord 0).add (hCoord 1)
  · have hpPos : pNom ∈ Optimization.positiveOrthant (Fin 2) := by
      intro i
      fin_cases i <;> norm_num [pNom]
    filter_upwards [isOpen_positiveOrthant.mem_nhds hpPos] with p hp
    refine ⟨fun i ↦ inv_pos.mpr (hp i), fun d hd ↦ ?_⟩
    change Real.log (d 0) + Real.log (d 1) - dotProduct p d ≤
      Real.log (p 0)⁻¹ + Real.log (p 1)⁻¹ - dotProduct p (fun i ↦ (p i)⁻¹)
    simp only [Fin.sum_univ_two, dotProduct]
    have h0 := log_sub_mul_le_log_inv_sub_one (hp 0) (hd 0)
    have h1 := log_sub_mul_le_log_inv_sub_one (hp 1) (hd 1)
    simp only [one_div] at h0 h1
    linarith
  · have hProj : ∀ k : Fin 2, ContDiffAt ℝ 2 (fun d : Fin 2 → ℝ ↦ d k) (D pNom) := fun k ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).contDiff.contDiffAt
    have hNe0 : D pNom 0 ≠ 0 := by norm_num [D, pNom]
    have hNe1 : D pNom 1 ≠ 0 := by norm_num [D, pNom]
    exact ((hProj 0).log hNe0).add ((hProj 1).log hNe1)
  · refine differentiableAt_pi.mpr fun k ↦ ?_
    have hCoord : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ p k) pNom :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).differentiableAt
    have hNe : pNom k ≠ 0 := by
      fin_cases k <;> norm_num [pNom]
    exact hCoord.inv hNe

/-- Source discrepancy counterexample for `pricing.tex` lines 354 and 361: for the
strictly concave increasing utility `U(d) = log d` with `pNom = 2` and `dNom = 𝒟(2) = 1 / 2`, the
derivative is `D𝒟(2) = -1 / 4 = (U''(1 / 2))⁻¹`, whereas `(U''(2))⁻¹ = -4 ≠ -1 / 4`. -/
theorem counterexample_util_hessian_at_pNom :
    StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log ∧
      StrictMonoOn Real.log (Set.Ioi (0 : ℝ)) ∧
      (∀ p : ℝ, 0 < p → IsMaxOn (fun d ↦ Real.log d - p * d) (Set.Ioi (0 : ℝ)) (1 / p)) ∧
      deriv (fun p : ℝ ↦ 1 / p) 2 = -1 / 4 ∧
      (deriv (deriv Real.log) (1 / 2))⁻¹ = -1 / 4 ∧
      (deriv (deriv Real.log) 2)⁻¹ = -4 ∧
      deriv (fun p : ℝ ↦ 1 / p) 2 ≠ (deriv (deriv Real.log) 2)⁻¹ := by
  have hDerivInv : ∀ x : ℝ, x ≠ 0 → deriv (fun t : ℝ ↦ t⁻¹) x = -(x ^ 2)⁻¹ := by
    intro x hx
    exact (hasDerivAt_inv hx).deriv
  have hDeriv1 : deriv (fun p : ℝ ↦ 1 / p) 2 = -1 / 4 := by
    have hEq : (fun p : ℝ ↦ 1 / p) = fun p : ℝ ↦ p⁻¹ := funext fun p ↦ one_div p
    rw [hEq, hDerivInv 2 (by norm_num)]
    norm_num
  have hDerivLog : deriv Real.log = fun x : ℝ ↦ x⁻¹ := by
    ext x
    exact Real.deriv_log x
  have hSecondHalf : (deriv (deriv Real.log) (1 / 2))⁻¹ = -1 / 4 := by
    rw [hDerivLog, hDerivInv (1 / 2) (by norm_num)]
    norm_num
  have hSecondTwo : (deriv (deriv Real.log) 2)⁻¹ = -4 := by
    rw [hDerivLog, hDerivInv 2 (by norm_num)]
    norm_num
  refine ⟨strictConcaveOn_log_Ioi, Real.strictMonoOn_log, ?_, hDeriv1, hSecondHalf,
    hSecondTwo, ?_⟩
  · intro p hp d hd
    exact log_sub_mul_le_log_inv_sub_one hp hd
  · rw [hDeriv1, hSecondTwo]
    norm_num

end WitnessesAndDiscrepancy

end Papers.arxiv_2511_06156
