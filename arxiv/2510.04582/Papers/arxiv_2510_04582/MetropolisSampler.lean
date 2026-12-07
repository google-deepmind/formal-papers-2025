module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Chok, Domenic Petzinna, "Constrained
   Dikin-Langevin diffusion for polyhedra", arXiv:2510.04582 (v3),
   https://arxiv.org/abs/2510.04582v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_04582.PolyhedronBarrier

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Metropolis-Adjusted Dikin–Langevin Sampler and Interacting Nonconvex Optimizer

This module formalizes the discrete-time sampling and nonconvex optimization algorithms from
Sections 2.1, 3.2, and 3.3 of *Constrained Dikin–Langevin diffusion for polyhedra*
(`arXiv:2510.04582v3`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_04582.metropolisAcceptance`,
  `Papers.arxiv_2510_04582.mul_metropolisAcceptance_eq_min`, and
  `Papers.arxiv_2510_04582.metropolis_detailed_balance`: generic Metropolis–Hastings acceptance
  probability and detailed balance.
* `Papers.arxiv_2510_04582.Polyhedron.regBarrierPrecision`,
  `Papers.arxiv_2510_04582.Polyhedron.regDikinCovariance`,
  `Papers.arxiv_2510_04582.Polyhedron.regDikinSqrt`, and
  `Papers.arxiv_2510_04582.Polyhedron.regDikinDivergence`: regularized Dikin precision
  `C_ε(x)⁻¹`, covariance `C_ε(x)`, matrix square root `C_ε(x)^{1/2}`, and matrix divergence
  `∇ · C_ε(x)`.
* `Papers.arxiv_2510_04582.Polyhedron.posDef_regDikinCovariance`,
  `Papers.arxiv_2510_04582.Polyhedron.quadForm_regDikinCovariance_le`,
  `Papers.arxiv_2510_04582.Polyhedron.quadForm_regDikinCovariance_le_slack_sq`, and
  `Papers.arxiv_2510_04582.Polyhedron.sum_fderiv_regDikinCovariance_eq_regDikinDivergence`:
  positive definiteness, spectral and face bounds, and exact matrix divergence derivative theorem
  for `C_ε(x)`.
* `Papers.arxiv_2510_04582.Polyhedron.mdlDrift`,
  `Papers.arxiv_2510_04582.Polyhedron.mdlMean`,
  `Papers.arxiv_2510_04582.Polyhedron.mdlProposalStep`,
  `Papers.arxiv_2510_04582.Polyhedron.mdlMean_const_potential`, and
  `Papers.arxiv_2510_04582.exists_mdlMean_const_ne_self`: MDL proposal kinematics and proof that
  MDL does not reduce to the Dikin random walk when `f` is constant.
* `Papers.arxiv_2510_04582.Polyhedron.mdlProposalDensity`,
  `Papers.arxiv_2510_04582.Polyhedron.mdlProposalDensity_pos`,
  `Papers.arxiv_2510_04582.Polyhedron.mdlAcceptance`,
  `Papers.arxiv_2510_04582.Polyhedron.mdlAcceptance_eq_boltzmann_ratio`,
  `Papers.arxiv_2510_04582.Polyhedron.mdlAcceptance_detailed_balance`,
  `Papers.arxiv_2510_04582.Polyhedron.mdl_stationary_invariance`,
  `Papers.arxiv_2510_04582.Polyhedron.mdl_irreducible`, and
  `Papers.arxiv_2510_04582.Polyhedron.mdl_out_of_domain_rejection_pos`: Gaussian proposal density,
  MDL acceptance ratio, detailed balance, stationary invariance, `ρ`-irreducibility, and positive
  out-of-domain rejection probability.
* `Papers.arxiv_2510_04582.uniformStepSize_mean` and
  `Papers.arxiv_2510_04582.Polyhedron.randomizedMdl_detailed_balance`: randomized step size mean
  `h_max / 2` and mixture kernel detailed balance.
* `Papers.arxiv_2510_04582.Polyhedron.det_pos_of_lowerTriangular_pos_diag`,
  `Papers.arxiv_2510_04582.Polyhedron.isUnit_of_lowerTriangular_pos_diag`,
  `Papers.arxiv_2510_04582.Polyhedron.cholesky_inv_transpose_mul_inv`,
  `Papers.arxiv_2510_04582.Polyhedron.cholesky_transpose_mulVec_inv_mulVec`,
  `Papers.arxiv_2510_04582.vecMulVec_cholesky_solve`,
  `Papers.arxiv_2510_04582.Polyhedron.log_det_regDikinCovariance_of_cholesky`, and
  `Papers.arxiv_2510_04582.Polyhedron.log_det_regDikinCovariance_of_isLowerTriangular`: Cholesky
  factorization and log-determinant implementation identities.
* `Papers.arxiv_2510_04582.Polyhedron.annealedProposal`,
  `Papers.arxiv_2510_04582.Polyhedron.annealedStep`,
  `Papers.arxiv_2510_04582.Polyhedron.annealedStep_mem_carrier`,
  `Papers.arxiv_2510_04582.Polyhedron.annealedProposal_zero_temp`, and
  `Papers.arxiv_2510_04582.Polyhedron.tendsto_annealedProposal_zero_temp`: annealed
  Dikin–Langevin proposal, feasibility rejection, and zero-temperature deterministic descent limit.
* `Papers.arxiv_2510_04582.ensembleWeight`,
  `Papers.arxiv_2510_04582.sum_exp_neg_obj_pos`,
  `Papers.arxiv_2510_04582.ensembleWeight_pos`,
  `Papers.arxiv_2510_04582.sum_ensembleWeight_eq_one`,
  `Papers.arxiv_2510_04582.ensembleWeight_le_ensembleWeight_iff`,
  `Papers.arxiv_2510_04582.isMaxOn_ensembleWeight_iff_isMinOn_obj`, and
  `Papers.arxiv_2510_04582.elitistResample`: Boltzmann ensemble weights and elitist resampling
  with minimum-objective preservation.

## Source correspondence

* Section 2.1 (lines 112–120): `metropolisAcceptance`, `metropolisAcceptance_nonneg`,
  `metropolisAcceptance_le_one`, `mul_metropolisAcceptance_eq_min`, `metropolis_detailed_balance`.
* Section 3.2, Equation (7), Remark 2, and Algorithm 1
  `\label{alg:metropolis_hasting_dikin_langevin}` (lines 212–325):
  `Polyhedron.regBarrierPrecision`, `Polyhedron.regDikinCovariance`, `Polyhedron.regDikinSqrt`,
  `Polyhedron.regDikinDivergence`, `Polyhedron.sum_fderiv_regDikinCovariance_eq_regDikinDivergence`,
  `Polyhedron.mdlDrift`, `Polyhedron.mdlMean`, `Polyhedron.mdlProposalStep`,
  `Polyhedron.mdlMean_const_potential`, `exists_mdlMean_const_ne_self`,
  `Polyhedron.mdlProposalDensity`, `Polyhedron.mdlProposalDensity_pos`, `Polyhedron.mdlAcceptance`,
  `Polyhedron.mdlAcceptance_eq_boltzmann_ratio`, `Polyhedron.mdlAcceptance_detailed_balance`,
  `Polyhedron.mdl_stationary_invariance`, `Polyhedron.mdl_irreducible`,
  `Polyhedron.mdl_out_of_domain_rejection_pos`, `uniformStepSize_mean`,
  `Polyhedron.randomizedMdl_detailed_balance`.
* Section 3.2, Remark 3 and Algorithm 1 lines 303, 312 (lines 328–350):
  `Polyhedron.det_pos_of_lowerTriangular_pos_diag`,
  `Polyhedron.isUnit_of_lowerTriangular_pos_diag`,
  `Polyhedron.cholesky_inv_transpose_mul_inv`,
  `Polyhedron.cholesky_transpose_mulVec_inv_mulVec`,
  `vecMulVec_cholesky_solve`,
  `Polyhedron.log_det_regDikinCovariance_of_cholesky`,
  `Polyhedron.log_det_regDikinCovariance_of_isLowerTriangular`.
* Section 3.3, Equation (8), and Algorithm 2 `\label{alg:interacting_dikin_langevin}`
  (lines 353–405): `Polyhedron.annealedProposal`, `Polyhedron.annealedStep`,
  `Polyhedron.annealedStep_mem_carrier`, `Polyhedron.annealedProposal_zero_temp`,
  `Polyhedron.tendsto_annealedProposal_zero_temp`, `ensembleWeight`, `sum_exp_neg_obj_pos`,
  `ensembleWeight_pos`, `sum_ensembleWeight_eq_one`, `ensembleWeight_le_ensembleWeight_iff`,
  `isMaxOn_ensembleWeight_iff_isMinOn_obj`, `elitistResample`,
  `Polyhedron.elitistResample_mem_carrier`, `obj_elitistResample_zero_le`,
  `ciInf_obj_elitistResample_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Matrix
open scoped RealInnerProductSpace MatrixOrder Gradient

namespace Papers.arxiv_2510_04582

variable {d K : ℕ}

/-! ### Section 1: Generic Metropolis–Hastings Acceptance Ratio and Detailed Balance -/

/-- Generic Metropolis–Hastings acceptance probability
`A(x, y) = min(1, (ρ(y) Q(x | y)) / (ρ(x) Q(y | x)))` totalized to `1` when `ρ(x) Q(y | x) = 0`. -/
noncomputable def metropolisAcceptance (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ρ x * Q x y = 0 then 1 else min 1 ((ρ y * Q y x) / (ρ x * Q x y))

/-- Definitional unfolding of `metropolisAcceptance`. -/
theorem metropolisAcceptance_def (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    metropolisAcceptance ρ Q x y =
      if ρ x * Q x y = 0 then 1 else min 1 ((ρ y * Q y x) / (ρ x * Q x y)) := rfl

/-- Pointwise evaluation of `metropolisAcceptance`. -/
@[simp, grind =]
theorem metropolisAcceptance_apply (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    metropolisAcceptance ρ Q x y =
      if ρ x * Q x y = 0 then 1 else min 1 ((ρ y * Q y x) / (ρ x * Q x y)) := rfl

/-- The Metropolis–Hastings acceptance probability is nonnegative for nonnegative `ρ` and `Q`. -/
theorem metropolisAcceptance_nonneg {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)}
    (hρx : 0 ≤ ρ x) (hρy : 0 ≤ ρ y) (hQxy : 0 ≤ Q x y) (hQyx : 0 ≤ Q y x) :
    0 ≤ metropolisAcceptance ρ Q x y := by
  rw [metropolisAcceptance_apply]; split_ifs
  exacts [zero_le_one, le_min zero_le_one (div_nonneg (mul_nonneg hρy hQyx) (mul_nonneg hρx hQxy))]

/-- The Metropolis–Hastings acceptance probability never exceeds `1`. -/
theorem metropolisAcceptance_le_one (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    metropolisAcceptance ρ Q x y ≤ 1 := by
  rw [metropolisAcceptance_apply]; split_ifs; exacts [le_rfl, min_le_left 1 _]

/-- Symmetric minimum representation `ρ(x) Q(y | x) A(x, y) = min(ρ(x) Q(y | x), ρ(y) Q(x | y))`. -/
theorem mul_metropolisAcceptance_eq_min {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)}
    (hρx : 0 ≤ ρ x) (hρy : 0 ≤ ρ y) (hQxy : 0 ≤ Q x y) (hQyx : 0 ≤ Q y x) :
    ρ x * Q x y * metropolisAcceptance ρ Q x y = min (ρ x * Q x y) (ρ y * Q y x) := by
  rw [metropolisAcceptance_apply]; split_ifs with h0
  · rw [h0, mul_one, min_eq_left (mul_nonneg hρy hQyx)]
  · rw [mul_min_of_nonneg _ _ (mul_nonneg hρx hQxy), mul_one, mul_div_cancel₀ _ h0]

/-- Detailed balance `ρ(x) Q(y | x) A(x, y) = ρ(y) Q(x | y) A(y, x)` for Metropolis–Hastings. -/
theorem metropolis_detailed_balance {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)}
    (hρx : 0 ≤ ρ x) (hρy : 0 ≤ ρ y) (hQxy : 0 ≤ Q x y) (hQyx : 0 ≤ Q y x) :
    ρ x * Q x y * metropolisAcceptance ρ Q x y =
      ρ y * Q y x * metropolisAcceptance ρ Q y x := by
  rw [mul_metropolisAcceptance_eq_min hρx hρy hQxy hQyx,
    mul_metropolisAcceptance_eq_min hρy hρx hQyx hQxy, min_comm]

/-! ### Section 2: Regularized Dikin Metric `C_ε(x)` and Matrix Divergence `∇ · C_ε(x)` -/

namespace Polyhedron

/-- The regularized barrier precision matrix `C_ε(x)⁻¹ = ∇²J(x) + ε I_d`. -/
noncomputable def regBarrierPrecision (P : Polyhedron d K) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  P.barrierHessian x + ε • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional unfolding of `Polyhedron.regBarrierPrecision`. -/
theorem regBarrierPrecision_def (P : Polyhedron d K) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.regBarrierPrecision ε x = P.barrierHessian x + ε • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

/-- Entrywise evaluation of `Polyhedron.regBarrierPrecision`. -/
@[simp, grind =]
theorem regBarrierPrecision_apply (P : Polyhedron d K) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (p q : Fin d) :
    P.regBarrierPrecision ε x p q =
      P.barrierHessian x p q + ε * (1 : Matrix (Fin d) (Fin d) ℝ) p q := rfl

/-- The regularized barrier precision matrix `C_ε(x)⁻¹` is symmetric. -/
theorem isSymm_regBarrierPrecision (P : Polyhedron d K) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (P.regBarrierPrecision ε x).IsSymm :=
  (P.isSymm_barrierHessian x).add (isSymm_one.smul ε)

/-- The regularized barrier precision matrix `C_ε(x)⁻¹` is Hermitian. -/
theorem isHermitian_regBarrierPrecision (P : Polyhedron d K) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (P.regBarrierPrecision ε x).IsHermitian :=
  isHermitian_iff_isSymm.mpr (P.isSymm_regBarrierPrecision ε x)

/-- Coordinate quadratic form identity `vᵀ C_ε(x)⁻¹ v = vᵀ H(x) v + ε (v · v)`. -/
theorem quadForm_regBarrierPrecision_vec (P : Polyhedron d K) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) :
    dotProduct v (P.regBarrierPrecision ε x *ᵥ v) =
      dotProduct v (P.barrierHessian x *ᵥ v) + ε * dotProduct v v := by
  rw [regBarrierPrecision_def, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- Euclidean quadratic form identity `vᵀ C_ε(x)⁻¹ v = vᵀ H(x) v + ε ‖v‖²`. -/
theorem quadForm_regBarrierPrecision (P : Polyhedron d K) (ε : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    dotProduct v.ofLp (P.regBarrierPrecision ε x *ᵥ v.ofLp) =
      dotProduct v.ofLp (P.barrierHessian x *ᵥ v.ofLp) + ε * ‖v‖ ^ 2 := by
  rw [P.quadForm_regBarrierPrecision_vec ε x v.ofLp, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, pow_two]

/-- For `0 ≤ ε`, `C_ε(x)⁻¹` is positive semidefinite at every `x ∈ ℝ^d`. -/
theorem posSemidef_regBarrierPrecision (P : Polyhedron d K) {ε : ℝ} (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    (P.regBarrierPrecision ε x).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (P.isHermitian_regBarrierPrecision ε x) fun v ↦ ?_
  rw [star_trivial, P.quadForm_regBarrierPrecision_vec ε x v]
  have hH : 0 ≤ dotProduct v (P.barrierHessian x *ᵥ v) := by
    simpa using (P.posSemidef_barrierHessian x).dotProduct_mulVec_nonneg v
  exact add_nonneg hH (mul_nonneg hε (dotProduct_self_star_nonneg v))

/-- For `0 < ε`, `C_ε(x)⁻¹ = ∇²J(x) + ε I_d` is positive definite at every `x ∈ ℝ^d`. -/
theorem posDef_regBarrierPrecision (P : Polyhedron d K) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    (P.regBarrierPrecision ε x).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (P.isHermitian_regBarrierPrecision ε x) fun v hv ↦ ?_
  rw [star_trivial, P.quadForm_regBarrierPrecision_vec ε x v]
  have hH : 0 ≤ dotProduct v (P.barrierHessian x *ᵥ v) := by
    simpa using (P.posSemidef_barrierHessian x).dotProduct_mulVec_nonneg v
  have hv_pos : 0 < dotProduct v v := by simpa using dotProduct_self_star_pos_iff.mpr hv
  exact add_pos_of_nonneg_of_pos hH (mul_pos hε hv_pos)

/-- For `0 < ε`, `C_ε(x)⁻¹` is invertible (`IsUnit`) at every `x ∈ ℝ^d`. -/
theorem isUnit_regBarrierPrecision (P : Polyhedron d K) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) : IsUnit (P.regBarrierPrecision ε x) :=
  (P.posDef_regBarrierPrecision hε x).isUnit

/-- For `0 < ε`, `det(C_ε(x)⁻¹) > 0` at every `x ∈ ℝ^d`. -/
theorem det_regBarrierPrecision_pos (P : Polyhedron d K) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < (P.regBarrierPrecision ε x).det :=
  (P.posDef_regBarrierPrecision hε x).det_pos

/-- The regularized Dikin covariance matrix `C_ε(x) = (∇²J(x) + ε I_d)⁻¹`. -/
noncomputable def regDikinCovariance (P : Polyhedron d K) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (P.regBarrierPrecision ε x)⁻¹

/-- Definitional unfolding of `Polyhedron.regDikinCovariance`. -/
theorem regDikinCovariance_def (P : Polyhedron d K) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.regDikinCovariance ε x = (P.regBarrierPrecision ε x)⁻¹ := rfl

/-- Entrywise evaluation of `Polyhedron.regDikinCovariance`. -/
@[simp, grind =]
theorem regDikinCovariance_apply (P : Polyhedron d K) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (p q : Fin d) :
    P.regDikinCovariance ε x p q = (P.regBarrierPrecision ε x)⁻¹ p q := rfl

/-- For `0 ≤ ε`, `C_ε(x)` is positive semidefinite at every `x ∈ ℝ^d`. -/
theorem posSemidef_regDikinCovariance (P : Polyhedron d K) {ε : ℝ} (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin d)) : (P.regDikinCovariance ε x).PosSemidef :=
  (P.posSemidef_regBarrierPrecision hε x).inv

/-- For `0 < ε`, `C_ε(x)` is strictly positive definite at every `x ∈ ℝ^d`. -/
theorem posDef_regDikinCovariance (P : Polyhedron d K) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) : (P.regDikinCovariance ε x).PosDef :=
  (P.posDef_regBarrierPrecision hε x).inv

/-- The regularized Dikin covariance `C_ε(x)` is symmetric. -/
theorem isSymm_regDikinCovariance (P : Polyhedron d K) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (P.regDikinCovariance ε x).IsSymm := by
  rw [regDikinCovariance_def, IsSymm, transpose_nonsing_inv,
    (P.isSymm_regBarrierPrecision ε x).eq]

/-- The regularized Dikin covariance `C_ε(x)` is Hermitian. -/
theorem isHermitian_regDikinCovariance (P : Polyhedron d K) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (P.regDikinCovariance ε x).IsHermitian :=
  isHermitian_iff_isSymm.mpr (P.isSymm_regDikinCovariance ε x)

/-- For `0 < ε`, `det C_ε(x) > 0` at every `x ∈ ℝ^d`. -/
theorem det_regDikinCovariance_pos (P : Polyhedron d K) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < (P.regDikinCovariance ε x).det :=
  (P.posDef_regDikinCovariance hε x).det_pos

/-- Right inverse identity `C_ε(x)⁻¹ C_ε(x) = I_d` for `0 < ε`. -/
theorem regBarrierPrecision_mul_regDikinCovariance (P : Polyhedron d K) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    P.regBarrierPrecision ε x * P.regDikinCovariance ε x = 1 :=
  mul_nonsing_inv (P.regBarrierPrecision ε x)
    ((isUnit_iff_isUnit_det _).mp (P.isUnit_regBarrierPrecision hε x))

/-- Left inverse identity `C_ε(x) C_ε(x)⁻¹ = I_d` for `0 < ε`. -/
theorem regDikinCovariance_mul_regBarrierPrecision (P : Polyhedron d K) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    P.regDikinCovariance ε x * P.regBarrierPrecision ε x = 1 :=
  nonsing_inv_mul (P.regBarrierPrecision ε x)
    ((isUnit_iff_isUnit_det _).mp (P.isUnit_regBarrierPrecision hε x))

/-- Spectral quadratic-form upper bound `vᵀ C_ε(x) v ≤ ε⁻¹ ‖v‖²` for `0 < ε`. -/
theorem quadForm_regDikinCovariance_le (P : Polyhedron d K) {ε : ℝ} (hε : 0 < ε)
    (x v : EuclideanSpace ℝ (Fin d)) :
    dotProduct v.ofLp (P.regDikinCovariance ε x *ᵥ v.ofLp) ≤ ε⁻¹ * ‖v‖ ^ 2 := by
  let w : Fin d → ℝ := P.regDikinCovariance ε x *ᵥ v.ofLp
  let W : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
  have hBw : P.regBarrierPrecision ε x *ᵥ w = v.ofLp := by
    dsimp [w]; rw [mulVec_mulVec, P.regBarrierPrecision_mul_regDikinCovariance hε x, one_mulVec]
  have hquad : dotProduct w (P.regBarrierPrecision ε x *ᵥ w) = dotProduct v.ofLp w := by
    rw [hBw, dotProduct_comm]
  have hH_nonneg : 0 ≤ dotProduct w (P.barrierHessian x *ᵥ w) := by
    simpa using (P.posSemidef_barrierHessian x).dotProduct_mulVec_nonneg w
  have hW_norm : dotProduct w w = ‖W‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, W, pow_two]
  have hle_quad : ε * ‖W‖ ^ 2 ≤ dotProduct v.ofLp w := by
    have h1 := P.quadForm_regBarrierPrecision_vec ε x w
    rw [hquad, hW_norm] at h1; linarith
  have hinner : dotProduct v.ofLp w = ⟪v, W⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hcs : dotProduct v.ofLp w ≤ ‖v‖ * ‖W‖ := by rw [hinner]; exact real_inner_le_norm v W
  have hvw_nonneg : 0 ≤ dotProduct v.ofLp w :=
    le_trans (mul_nonneg hε.le (sq_nonneg _)) hle_quad
  have hsq : ε * (dotProduct v.ofLp w) ^ 2 ≤ (‖v‖ ^ 2) * (dotProduct v.ofLp w) := by
    calc
      ε * (dotProduct v.ofLp w) ^ 2 ≤ ε * (‖v‖ * ‖W‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hvw_nonneg hcs 2) hε.le
      _ = ‖v‖ ^ 2 * (ε * ‖W‖ ^ 2) := by ring
      _ ≤ ‖v‖ ^ 2 * dotProduct v.ofLp w := mul_le_mul_of_nonneg_left hle_quad (sq_nonneg _)
  have hmul : ε * dotProduct v.ofLp w ≤ ‖v‖ ^ 2 := by
    rcases eq_or_lt_of_le hvw_nonneg with h0 | hpos
    · rw [← h0, mul_zero]; exact sq_nonneg _
    · nlinarith
  exact (le_inv_mul_iff₀ hε).mpr hmul

/-- Loewner order upper bound `C_ε(x) ≼ ε⁻¹ I_d` for `0 < ε`. -/
theorem posSemidef_inv_smul_one_sub_regDikinCovariance (P : Polyhedron d K) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    (ε⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - P.regDikinCovariance ε x).PosSemidef := by
  have h1 : (ε⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
    rw [isHermitian_iff_isSymm]; ext p q; simp [Matrix.one_apply, eq_comm]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (h1.sub (P.isHermitian_regDikinCovariance ε x)) fun v ↦ ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hnorm : dotProduct v v = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, w, pow_two]
  rw [hnorm]; exact P.quadForm_regDikinCovariance_le hε x w

/-- Face quadratic form bound `a_iᵀ C_ε(x) a_i ≤ s_i(x)²` for `0 < ε`, `x ∈ U°`, and `i : Fin K`. -/
theorem quadForm_regDikinCovariance_le_slack_sq (P : Polyhedron d K) {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) (i : Fin K) :
    dotProduct (P.a i).ofLp (P.regDikinCovariance ε x *ᵥ (P.a i).ofLp) ≤ (P.slack i x) ^ 2 := by
  let w : Fin d → ℝ := P.regDikinCovariance ε x *ᵥ (P.a i).ofLp
  have hBw : P.regBarrierPrecision ε x *ᵥ w = (P.a i).ofLp := by
    dsimp [w]; rw [mulVec_mulVec, P.regBarrierPrecision_mul_regDikinCovariance hε x, one_mulVec]
  have hquad : dotProduct w (P.regBarrierPrecision ε x *ᵥ w) = dotProduct (P.a i).ofLp w := by
    rw [hBw, dotProduct_comm]
  have hle_H : (dotProduct (P.a i).ofLp w) ^ 2 / (P.slack i x) ^ 2 ≤
      dotProduct w (P.barrierHessian x *ᵥ w) := by
    rw [P.quadForm_barrierHessian_vec x w]
    exact Finset.single_le_sum
      (f := fun j : Fin K ↦ (dotProduct (P.a j).ofLp w) ^ 2 / (P.slack j x) ^ 2)
      (fun j _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
  have hH_le_B : dotProduct w (P.barrierHessian x *ᵥ w) ≤
      dotProduct w (P.regBarrierPrecision ε x *ᵥ w) := by
    rw [P.quadForm_regBarrierPrecision_vec ε x w]
    have hww : 0 ≤ dotProduct w w := by simpa using dotProduct_self_star_nonneg w
    linarith [mul_nonneg hε.le hww]
  have hle : (dotProduct (P.a i).ofLp w) ^ 2 / (P.slack i x) ^ 2 ≤ dotProduct (P.a i).ofLp w :=
    (hle_H.trans hH_le_B).trans_eq hquad
  have hmul : (dotProduct (P.a i).ofLp w) ^ 2 ≤ dotProduct (P.a i).ofLp w * (P.slack i x) ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos (hx i))).mp hle
  have hq_nonneg : 0 ≤ dotProduct (P.a i).ofLp w := by
    simpa [w] using (P.posSemidef_regDikinCovariance hε.le x).dotProduct_mulVec_nonneg (P.a i).ofLp
  nlinarith

/-- Symmetric matrix square root `C_ε(x)^{1/2}` defined via the continuous functional calculus. -/
noncomputable def regDikinSqrt (P : Polyhedron d K) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  CFC.sqrt (P.regDikinCovariance ε x)

/-- Definitional unfolding of `Polyhedron.regDikinSqrt`. -/
theorem regDikinSqrt_def (P : Polyhedron d K) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.regDikinSqrt ε x = CFC.sqrt (P.regDikinCovariance ε x) := rfl

/-- The matrix square root `C_ε(x)^{1/2}` is positive semidefinite. -/
theorem posSemidef_regDikinSqrt (P : Polyhedron d K) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (P.regDikinSqrt ε x).PosSemidef :=
  (CFC.sqrt_nonneg (P.regDikinCovariance ε x)).posSemidef

/-- The matrix square root `C_ε(x)^{1/2}` is symmetric. -/
theorem isSymm_regDikinSqrt (P : Polyhedron d K) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (P.regDikinSqrt ε x).IsSymm :=
  isHermitian_iff_isSymm.mp (P.posSemidef_regDikinSqrt ε x).isHermitian

/-- For `0 ≤ ε`, `C_ε(x)^{1/2} C_ε(x)^{1/2} = C_ε(x)`. -/
@[simp]
theorem regDikinSqrt_mul_self (P : Polyhedron d K) {ε : ℝ} (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    P.regDikinSqrt ε x * P.regDikinSqrt ε x = P.regDikinCovariance ε x :=
  CFC.sqrt_mul_sqrt_self (P.regDikinCovariance ε x)
    (ha := (P.posSemidef_regDikinCovariance hε x).nonneg)

/-- The closed-form regularized Dikin matrix divergence vector
`∇ · C_ε(x) = -2 C_ε(x) ∑_{i=1}^K ((a_iᵀ C_ε(x) a_i) / s_i(x)³) a_i`. -/
noncomputable def regDikinDivergence (P : Polyhedron d K) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((-2 : ℝ) • (P.regDikinCovariance ε x *ᵥ
    ∑ i : Fin K,
      ((dotProduct (P.a i).ofLp (P.regDikinCovariance ε x *ᵥ (P.a i).ofLp)) /
        (P.slack i x) ^ 3) • (P.a i).ofLp))

/-- Definitional unfolding of `Polyhedron.regDikinDivergence`. -/
theorem regDikinDivergence_def (P : Polyhedron d K) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.regDikinDivergence ε x =
      WithLp.toLp 2 ((-2 : ℝ) • (P.regDikinCovariance ε x *ᵥ
        ∑ i : Fin K,
          ((dotProduct (P.a i).ofLp (P.regDikinCovariance ε x *ᵥ (P.a i).ofLp)) /
            (P.slack i x) ^ 3) • (P.a i).ofLp)) := rfl

/-- Coordinate evaluation of `Polyhedron.regDikinDivergence`. -/
@[simp, grind =]
theorem regDikinDivergence_apply (P : Polyhedron d K) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (p : Fin d) :
    P.regDikinDivergence ε x p =
      -2 * (P.regDikinCovariance ε x *ᵥ
        ∑ i : Fin K,
          ((dotProduct (P.a i).ofLp (P.regDikinCovariance ε x *ᵥ (P.a i).ofLp)) /
            (P.slack i x) ^ 3) • (P.a i).ofLp) p := rfl

/-- Fréchet derivative of each entry `(p, q)` of `C_ε(x)⁻¹` on `U°`. -/
theorem hasFDerivAt_regBarrierPrecision_entry (P : Polyhedron d K) (ε : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) (p q : Fin d) :
    HasFDerivAt (fun y ↦ P.regBarrierPrecision ε y p q)
      (∑ i : Fin K, ((2 * P.a i p * P.a i q) / (P.slack i x) ^ 3) • innerSL ℝ (P.a i)) x := by
  simpa [regBarrierPrecision_apply] using
    (P.hasFDerivAt_barrierHessian_entry hx p q).add_const
      (ε * (1 : Matrix (Fin d) (Fin d) ℝ) p q)

/-- Each entry `(p, q)` of `C_ε(x)⁻¹` is differentiable at every `x ∈ U°`. -/
theorem differentiableAt_regBarrierPrecision_entry (P : Polyhedron d K) (ε : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) (p q : Fin d) :
    DifferentiableAt ℝ (fun y ↦ P.regBarrierPrecision ε y p q) x :=
  (P.hasFDerivAt_regBarrierPrecision_entry ε hx p q).differentiableAt

/-- Coordinate partial derivative of `(C_ε(x)⁻¹)_{p,q}` along `EuclideanSpace.single j 1`. -/
theorem fderiv_regBarrierPrecision_entry_single (P : Polyhedron d K) (ε : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) (p q j : Fin d) :
    fderiv ℝ (fun y ↦ P.regBarrierPrecision ε y p q) x (EuclideanSpace.single j 1) =
      2 * ∑ i : Fin K, (P.a i p * P.a i q * P.a i j) / (P.slack i x) ^ 3 := by
  rw [(P.hasFDerivAt_regBarrierPrecision_entry ε hx p q).fderiv,
    ← (P.hasFDerivAt_barrierHessian_entry hx p q).fderiv,
    P.fderiv_barrierHessian_entry_single hx p q j]

/-- Any matrix-valued map with differentiable entries has a differentiable determinant. -/
private theorem differentiableAt_matrix_det_aux
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hM : ∀ p q : Fin d, DifferentiableAt ℝ (fun y ↦ M y p q) x) :
    DifferentiableAt ℝ (fun y ↦ (M y).det) x := by
  have hdet : (fun y ↦ (M y).det) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ p : Fin d, M y (σ p) p := by
    ext y; exact det_apply (M y)
  rw [hdet]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    ((HasFDerivAt.finsetProd fun p _ ↦ (hM (σ p) p).hasFDerivAt).differentiableAt).const_smul
      (Equiv.Perm.sign σ)

/-- For `0 < ε`, each entry `(i, j)` of `C_ε(x)` is differentiable at every `x ∈ U°`. -/
theorem differentiableAt_regDikinCovariance_entry (P : Polyhedron d K) {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) (i j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ P.regDikinCovariance ε y i j) x := by
  have hinv : (fun y ↦ P.regDikinCovariance ε y i j) =
      fun y ↦ ((P.regBarrierPrecision ε y).det)⁻¹ *
        (P.regBarrierPrecision ε y).adjugate i j := by ext y; simp [Matrix.inv_def]
  rw [hinv]
  have hdet : DifferentiableAt ℝ (fun y ↦ (P.regBarrierPrecision ε y).det) x :=
    differentiableAt_matrix_det_aux fun p q ↦
      P.differentiableAt_regBarrierPrecision_entry ε hx p q
  have hadj : DifferentiableAt ℝ (fun y ↦ (P.regBarrierPrecision ε y).adjugate i j) x := by
    have hadj_eq : (fun y ↦ (P.regBarrierPrecision ε y).adjugate i j) =
        fun y ↦ ((P.regBarrierPrecision ε y).updateRow j (Pi.single i 1)).det := by
      ext y; exact adjugate_apply (P.regBarrierPrecision ε y) i j
    rw [hadj_eq]
    refine differentiableAt_matrix_det_aux fun p q ↦ ?_
    by_cases hp : p = j
    · subst hp
      have hrow : (fun y ↦ (P.regBarrierPrecision ε y).updateRow p (Pi.single i 1) p q) =
          fun _ ↦ (Pi.single i (1 : ℝ) : Fin d → ℝ) q := by ext y; simp
      rw [hrow]; exact differentiableAt_const _
    · have hrow : (fun y ↦ (P.regBarrierPrecision ε y).updateRow j (Pi.single i 1) p q) =
          fun y ↦ P.regBarrierPrecision ε y p q := by ext y; exact congrFun (updateRow_ne hp) q
      rw [hrow]; exact P.differentiableAt_regBarrierPrecision_entry ε hx p q
  exact (hdet.inv (P.det_regBarrierPrecision_pos hε x).ne').mul hadj

/-- Fréchet derivative formula for each entry `(i, j)` of `C_ε(x)` on `U°` for `0 < ε`. -/
theorem fderiv_regDikinCovariance_entry_apply (P : Polyhedron d K) {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) (i j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ P.regDikinCovariance ε y i j) x v =
      -∑ k : Fin d, ∑ l : Fin d,
        P.regDikinCovariance ε x i k *
          fderiv ℝ (fun y ↦ P.regBarrierPrecision ε y k l) x v *
          P.regDikinCovariance ε x l j := by
  have hprod_zero : ∀ l : Fin d,
      ∑ k : Fin d,
        (fderiv ℝ (fun y ↦ P.regDikinCovariance ε y i k) x v * P.regBarrierPrecision ε x k l +
          P.regDikinCovariance ε x i k *
            fderiv ℝ (fun y ↦ P.regBarrierPrecision ε y k l) x v) = 0 := fun l ↦ by
    have hfd_sum : HasFDerivAt
        (fun y ↦ ∑ k : Fin d, P.regDikinCovariance ε y i k * P.regBarrierPrecision ε y k l)
        (∑ k : Fin d,
          (P.regDikinCovariance ε x i k • fderiv ℝ (fun y ↦ P.regBarrierPrecision ε y k l) x +
            P.regBarrierPrecision ε x k l •
              fderiv ℝ (fun y ↦ P.regDikinCovariance ε y i k) x)) x :=
      HasFDerivAt.fun_sum fun k _ ↦
        (P.differentiableAt_regDikinCovariance_entry hε hx i k).hasFDerivAt.fun_mul
          (P.differentiableAt_regBarrierPrecision_entry ε hx k l).hasFDerivAt
    have hconst_fn :
        (fun y ↦ ∑ k : Fin d, P.regDikinCovariance ε y i k * P.regBarrierPrecision ε y k l) =
          fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i l := by
      ext y
      simpa [Matrix.mul_apply] using
        congrFun (congrFun (P.regDikinCovariance_mul_regBarrierPrecision hε y) i) l
    have hfd_const : HasFDerivAt
        (fun y ↦ ∑ k : Fin d, P.regDikinCovariance ε y i k * P.regBarrierPrecision ε y k l)
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
      hconst_fn ▸ hasFDerivAt_const (𝕜 := ℝ) ((1 : Matrix (Fin d) (Fin d) ℝ) i l) x
    have heq := DFunLike.congr_fun (hfd_sum.unique hfd_const) v
    simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, zero_apply] at heq
    rw [← heq]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_l :
      ∑ l : Fin d,
        (∑ k : Fin d,
          (fderiv ℝ (fun y ↦ P.regDikinCovariance ε y i k) x v * P.regBarrierPrecision ε x k l +
            P.regDikinCovariance ε x i k *
              fderiv ℝ (fun y ↦ P.regBarrierPrecision ε y k l) x v)) *
        P.regDikinCovariance ε x l j = 0 := by
    simp only [hprod_zero, zero_mul, Finset.sum_const_zero]
  simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib] at hsum_l
  have hfirst :
      (∑ l : Fin d,
        (∑ k : Fin d,
          fderiv ℝ (fun y ↦ P.regDikinCovariance ε y i k) x v * P.regBarrierPrecision ε x k l) *
        P.regDikinCovariance ε x l j) =
      fderiv ℝ (fun y ↦ P.regDikinCovariance ε y i j) x v := by
    simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    have hBC : ∀ k : Fin d,
        ∑ l : Fin d, P.regBarrierPrecision ε x k l * P.regDikinCovariance ε x l j =
          (1 : Matrix (Fin d) (Fin d) ℝ) k j := fun k ↦ by
      simpa [Matrix.mul_apply] using
        congrFun (congrFun (P.regBarrierPrecision_mul_regDikinCovariance hε x) k) j
    simp_rw [← Finset.mul_sum, hBC, Matrix.one_apply]; simp
  rw [hfirst] at hsum_l
  have hsecond :
      (∑ l : Fin d,
        (∑ k : Fin d,
          P.regDikinCovariance ε x i k * fderiv ℝ (fun y ↦ P.regBarrierPrecision ε y k l) x v) *
        P.regDikinCovariance ε x l j) =
      ∑ k : Fin d, ∑ l : Fin d,
        P.regDikinCovariance ε x i k *
          fderiv ℝ (fun y ↦ P.regBarrierPrecision ε y k l) x v *
          P.regDikinCovariance ε x l j := by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [hsecond] at hsum_l; linarith

/-- Exact matrix divergence derivative theorem `∑_j ∂_j (C_ε)_{i,j}(x) = (∇ · C_ε(x))_i` on `U°`. -/
theorem sum_fderiv_regDikinCovariance_eq_regDikinDivergence (P : Polyhedron d K)
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) (i : Fin d) :
    ∑ j : Fin d,
        fderiv ℝ (fun y ↦ P.regDikinCovariance ε y i j) x (EuclideanSpace.single j 1) =
      P.regDikinDivergence ε x i := by
  have h1 : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ P.regDikinCovariance ε y i j) x (EuclideanSpace.single j 1) =
      ∑ k : Fin d, -2 * P.regDikinCovariance ε x i k *
        ∑ m : Fin K,
          ((∑ l : Fin d, (P.a m).ofLp l * (P.regDikinCovariance ε x l j * (P.a m).ofLp j)) /
            (P.slack m x) ^ 3) * (P.a m).ofLp k := fun j ↦ by
    rw [P.fderiv_regDikinCovariance_entry_apply hε hx i j (EuclideanSpace.single j 1),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [P.fderiv_regBarrierPrecision_entry_single ε hx k _ j]
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [h1]; rw [Finset.sum_comm, regDikinDivergence_apply]
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Section 3: Metropolis-Adjusted Dikin–Langevin (MDL) Sampler -/

/-- The MDL drift vector `m(x) = -C_ε(x) ∇f(x) + ∇ · C_ε(x)`. -/
noncomputable def mdlDrift (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -WithLp.toLp 2 (P.regDikinCovariance ε x *ᵥ (gradient f x).ofLp) + P.regDikinDivergence ε x

/-- Definitional unfolding of `Polyhedron.mdlDrift`. -/
theorem mdlDrift_def (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.mdlDrift f ε x =
      -WithLp.toLp 2 (P.regDikinCovariance ε x *ᵥ (gradient f x).ofLp) +
        P.regDikinDivergence ε x := rfl

/-- Coordinate evaluation of `Polyhedron.mdlDrift`. -/
@[simp, grind =]
theorem mdlDrift_apply (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    P.mdlDrift f ε x i =
      -(P.regDikinCovariance ε x *ᵥ (gradient f x).ofLp) i + P.regDikinDivergence ε x i := rfl

/-- The MDL Gaussian proposal mean `μ_h(x) = x + h m(x) = x - h (C_ε(x) ∇f(x) - ∇ · C_ε(x))`. -/
noncomputable def mdlMean (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + h • P.mdlDrift f ε x

/-- Definitional unfolding of `Polyhedron.mdlMean`. -/
theorem mdlMean_def (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.mdlMean f ε h x = x + h • P.mdlDrift f ε x := rfl

/-- Coordinate evaluation of `Polyhedron.mdlMean`. -/
@[simp, grind =]
theorem mdlMean_apply (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    P.mdlMean f ε h x i = x i + h * P.mdlDrift f ε x i := rfl

/-- Subtraction form of the MDL proposal mean `μ_h(x) = x - h • (C_ε(x) ∇f(x) - ∇ · C_ε(x))`. -/
theorem mdlMean_eq_sub (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.mdlMean f ε h x =
      x - h • (WithLp.toLp 2 (P.regDikinCovariance ε x *ᵥ (gradient f x).ofLp) -
        P.regDikinDivergence ε x) := by
  ext i; simp only [mdlMean_apply, mdlDrift_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The MDL Euler–Maruyama proposal step `Y_k = μ_h(x) + √(2h) C_ε(x)^{1/2} ξ_k`. -/
noncomputable def mdlProposalStep (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  P.mdlMean f ε h x + Real.sqrt (2 * h) • WithLp.toLp 2 (P.regDikinSqrt ε x *ᵥ ξ.ofLp)

/-- Definitional unfolding of `Polyhedron.mdlProposalStep`. -/
theorem mdlProposalStep_def (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    P.mdlProposalStep f ε h x ξ =
      P.mdlMean f ε h x + Real.sqrt (2 * h) • WithLp.toLp 2 (P.regDikinSqrt ε x *ᵥ ξ.ofLp) := rfl

/-- Coordinate evaluation of `Polyhedron.mdlProposalStep`. -/
@[simp, grind =]
theorem mdlProposalStep_apply (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    P.mdlProposalStep f ε h x ξ i =
      P.mdlMean f ε h x i + Real.sqrt (2 * h) * (P.regDikinSqrt ε x *ᵥ ξ.ofLp) i := rfl

/-- For a constant potential `f = fun _ ↦ c`, the MDL drift equals `∇ · C_ε(x)`. -/
theorem mdlDrift_const_potential (P : Polyhedron d K) (c ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.mdlDrift (fun _ ↦ c) ε x = P.regDikinDivergence ε x := by
  ext i; simp [mdlDrift_apply]

/-- For a constant potential `f = fun _ ↦ c`, `μ_h(x) = x + h • ∇ · C_ε(x)`. -/
theorem mdlMean_const_potential (P : Polyhedron d K) (c ε h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.mdlMean (fun _ ↦ c) ε h x = x + h • P.regDikinDivergence ε x := by
  rw [mdlMean_def, P.mdlDrift_const_potential c ε x]

/-- For a constant potential `f = fun _ ↦ c`, `μ_h(x) = x ↔ h = 0 ∨ ∇ · C_ε(x) = 0`. -/
theorem mdlMean_const_eq_self_iff (P : Polyhedron d K) (c ε h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    P.mdlMean (fun _ ↦ c) ε h x = x ↔ h = 0 ∨ P.regDikinDivergence ε x = 0 := by
  rw [P.mdlMean_const_potential c ε h x, add_eq_left, smul_eq_zero]

end Polyhedron

/-- Concrete witness that the MDL proposal mean for a constant objective does not reduce to the
Dikin random walk mean `x`: on the 1D box `[-1, 1]` at `x = 1 / 2` with `ε = 1` and `h = 1`,
`∇ · C_ε(x) ≠ 0` and `μ_h(x) ≠ x`. -/
theorem exists_mdlMean_const_ne_self (c : ℝ) :
    let P : Polyhedron 1 2 := boxPolyhedron (fun _ : Fin 1 ↦ (1 : ℝ))
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    x ∈ P.strictInterior ∧
      P.regDikinDivergence 1 x ≠ 0 ∧
      P.mdlMean (fun _ ↦ c) 1 1 x ≠ x := by
  intro P x
  have hx_int : x ∈ P.strictInterior := by
    rw [mem_boxPolyhedron_strictInterior_iff]; intro i; rw [Fin.eq_zero i]; simp [x]; norm_num
  have hs0 : P.slack (0 : Fin 2) x = 1 / 2 := by
    change (boxPolyhedron (fun _ : Fin 1 ↦ (1 : ℝ))).slack (0 : Fin 2) x = 1 / 2
    simp only [boxPolyhedron_slack_apply, Fin.eq_zero (boxCoord (0 : Fin 2)), x]
    simp; norm_num
  have hs1 : P.slack (1 : Fin 2) x = 3 / 2 := by
    change (boxPolyhedron (fun _ : Fin 1 ↦ (1 : ℝ))).slack (1 : Fin 2) x = 3 / 2
    simp only [boxPolyhedron_slack_apply, Fin.eq_zero (boxCoord (1 : Fin 2)), x]
    simp; norm_num
  have ha0 : (P.a (0 : Fin 2)).ofLp (0 : Fin 1) = 1 := by
    change ((boxPolyhedron (fun _ : Fin 1 ↦ (1 : ℝ))).a (0 : Fin 2)).ofLp 0 = 1
    rw [boxPolyhedron_def]
    simp [Fin.eq_zero (boxCoord (0 : Fin 2))]
  have ha1 : (P.a (1 : Fin 2)).ofLp (0 : Fin 1) = -1 := by
    change ((boxPolyhedron (fun _ : Fin 1 ↦ (1 : ℝ))).a (1 : Fin 2)).ofLp 0 = -1
    rw [boxPolyhedron_def]
    simp [Fin.eq_zero (boxCoord (1 : Fin 2))]
  have hH00 : P.barrierHessian x 0 0 = 40 / 9 := by
    rw [Polyhedron.barrierHessian_apply, Fin.sum_univ_two, hs0, hs1, ha0, ha1]; norm_num
  have hB00 : P.regBarrierPrecision 1 x 0 0 = 49 / 9 := by
    rw [Polyhedron.regBarrierPrecision_apply, hH00, Matrix.one_apply_eq]; norm_num
  have hC00 : P.regDikinCovariance 1 x 0 0 = 9 / 49 := by
    have hmul :=
      congrFun (congrFun (P.regBarrierPrecision_mul_regDikinCovariance zero_lt_one x) 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, hB00, Matrix.one_apply_eq] at hmul; linarith
  have hdiv0 : P.regDikinDivergence 1 x 0 ≠ 0 := by
    rw [Polyhedron.regDikinDivergence_apply]
    simp only [mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hs0, hs1, hC00, ha0, ha1]
    norm_num
  have hdiv_ne : P.regDikinDivergence 1 x ≠ 0 := fun h0 ↦ hdiv0 (by simp [h0])
  refine ⟨hx_int, hdiv_ne, ?_⟩
  rw [Ne, P.mdlMean_const_eq_self_iff c 1 1 x]
  rintro (h1 | h2); exacts [one_ne_zero h1, hdiv_ne h2]

namespace Polyhedron

/-- The MDL Gaussian proposal density `q_h(y | x)` of `N(μ_h(x), 2 h C_ε(x))`. -/
noncomputable def mdlProposalDensity (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 * Real.pi * h) ^ (-(d : ℝ) / 2) *
    ((P.regDikinCovariance ε x).det) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(1 / (4 * h)) *
      dotProduct (y - P.mdlMean f ε h x).ofLp
        (P.regBarrierPrecision ε x *ᵥ (y - P.mdlMean f ε h x).ofLp))

/-- Definitional unfolding of `Polyhedron.mdlProposalDensity`. -/
theorem mdlProposalDensity_def (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    P.mdlProposalDensity f ε h x y =
      (4 * Real.pi * h) ^ (-(d : ℝ) / 2) *
        ((P.regDikinCovariance ε x).det) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / (4 * h)) *
          dotProduct (y - P.mdlMean f ε h x).ofLp
            (P.regBarrierPrecision ε x *ᵥ (y - P.mdlMean f ε h x).ofLp)) := rfl

/-- Pointwise evaluation of `Polyhedron.mdlProposalDensity`. -/
@[simp, grind =]
theorem mdlProposalDensity_apply (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    P.mdlProposalDensity f ε h x y =
      (4 * Real.pi * h) ^ (-(d : ℝ) / 2) *
        ((P.regDikinCovariance ε x).det) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / (4 * h)) *
          dotProduct (y - P.mdlMean f ε h x).ofLp
            (P.regBarrierPrecision ε x *ᵥ (y - P.mdlMean f ε h x).ofLp)) := rfl

/-- For `0 < ε` and `0 < h`, `q_h(y | x) > 0` for all `x, y ∈ ℝ^d`. -/
theorem mdlProposalDensity_pos (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < P.mdlProposalDensity f ε h x y := by
  rw [mdlProposalDensity_apply]
  have h1 : 0 < (4 * Real.pi * h) ^ (-(d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hh) _
  have h2 : 0 < ((P.regDikinCovariance ε x).det) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (P.det_regDikinCovariance_pos hε x) _
  exact mul_pos (mul_pos h1 h2) (Real.exp_pos _)

/-- For `0 < ε` and `0 < h`, `0 ≤ q_h(y | x)`. -/
theorem mdlProposalDensity_nonneg (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ P.mdlProposalDensity f ε h x y :=
  (P.mdlProposalDensity_pos f hε hh x y).le

/-- For fixed `x`, the proposal density `y ↦ q_h(y | x)` is continuous on `ℝ^d`. -/
@[fun_prop]
theorem continuous_mdlProposalDensity_right (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y ↦ P.mdlProposalDensity f ε h x y) := by
  have hfn : (fun y ↦ P.mdlProposalDensity f ε h x y) =
      fun y ↦ (4 * Real.pi * h) ^ (-(d : ℝ) / 2) *
        ((P.regDikinCovariance ε x).det) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / (4 * h)) *
          ∑ p : Fin d, (y p - P.mdlMean f ε h x p) *
            ∑ q : Fin d, P.regBarrierPrecision ε x p q * (y q - P.mdlMean f ε h x q)) := by
    ext y; simp [mdlProposalDensity_apply, dotProduct, mulVec]
  rw [hfn]; fun_prop

/-- Helper: Gaussian upper bound on `q_h(y | x)` via `exp(-(ε / (4h)) ‖y - μ_h(x)‖²)`. -/
private theorem mdlProposalDensity_le_gaussian (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) :
    P.mdlProposalDensity f ε h x y ≤
      (4 * Real.pi * h) ^ (-(d : ℝ) / 2) *
        ((P.regDikinCovariance ε x).det) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(ε / (4 * h)) * ‖y - P.mdlMean f ε h x‖ ^ 2) := by
  rw [mdlProposalDensity_apply]
  have h1 : 0 < (4 * Real.pi * h) ^ (-(d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hh) _
  have h2 : 0 < ((P.regDikinCovariance ε x).det) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (P.det_regDikinCovariance_pos hε x) _
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_pos h1 h2).le
  rw [P.quadForm_regBarrierPrecision ε x (y - P.mdlMean f ε h x)]
  have hH : 0 ≤ dotProduct (y - P.mdlMean f ε h x).ofLp
      (P.barrierHessian x *ᵥ (y - P.mdlMean f ε h x).ofLp) := by
    simpa using (P.posSemidef_barrierHessian x).dotProduct_mulVec_nonneg
      (y - P.mdlMean f ε h x).ofLp
  have hmul : 0 ≤ (1 / (4 * h)) * dotProduct (y - P.mdlMean f ε h x).ofLp
      (P.barrierHessian x *ᵥ (y - P.mdlMean f ε h x).ofLp) :=
    mul_nonneg (div_pos one_pos (by linarith)).le hH
  have halg : -(1 / (4 * h)) * (dotProduct (y - P.mdlMean f ε h x).ofLp
      (P.barrierHessian x *ᵥ (y - P.mdlMean f ε h x).ofLp) +
      ε * ‖y - P.mdlMean f ε h x‖ ^ 2) =
    -(ε / (4 * h)) * ‖y - P.mdlMean f ε h x‖ ^ 2 -
      (1 / (4 * h)) * dotProduct (y - P.mdlMean f ε h x).ofLp
        (P.barrierHessian x *ᵥ (y - P.mdlMean f ε h x).ofLp) := by ring
  rw [halg]; exact sub_le_self _ hmul

/-- For `0 < ε` and `0 < h`, `y ↦ q_h(y | x)` is integrable over `ℝ^d`. -/
theorem integrable_mdlProposalDensity_right (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ P.mdlProposalDensity f ε h x y) := by
  let b : ℝ := ε / (4 * h)
  have hb : 0 < b := div_pos hε (by linarith)
  let μ := P.mdlMean f ε h x
  have hgauss_pi : Integrable (fun v : Fin d → ℝ ↦
      Real.exp (-b * ∑ i : Fin d, (v i - μ i) ^ 2)) := by
    have hprod : (fun v : Fin d → ℝ ↦ Real.exp (-b * ∑ i : Fin d, (v i - μ i) ^ 2)) =
        fun v : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-b * (v i - μ i) ^ 2) := by
      ext v; rw [Finset.mul_sum, ← Real.exp_sum]
    rw [hprod]
    exact Integrable.fintype_prod (f := fun i (t : ℝ) ↦ Real.exp (-b * (t - μ i) ^ 2))
      fun i ↦ (integrable_exp_neg_mul_sq hb).comp_sub_right (μ i)
  have hgauss : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-b * ‖y - μ‖ ^ 2)) := by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    refine hgauss_pi.congr (Eventually.of_forall fun v ↦ ?_)
    dsimp [Function.comp_def]; rw [EuclideanSpace.real_norm_sq_eq]; simp [PiLp.sub_apply]
  let C : ℝ := (4 * Real.pi * h) ^ (-(d : ℝ) / 2) *
    ((P.regDikinCovariance ε x).det) ^ (-(1 / 2 : ℝ))
  refine (hgauss.const_mul C).mono'
    (P.continuous_mdlProposalDensity_right f ε h x).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (P.mdlProposalDensity_nonneg f hε hh x y)]
  simpa [C, b, μ, neg_div] using P.mdlProposalDensity_le_gaussian f hε hh x y

/-- The MDL acceptance probability
`α_h(x, y) = 1_U(y) min(1, (exp(-f(y)) q_h(x | y)) / (exp(-f(x)) q_h(y | x)))`. -/
noncomputable def mdlAcceptance (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if y ∈ P.carrier then
    min 1 ((Real.exp (-f y) * P.mdlProposalDensity f ε h y x) /
      (Real.exp (-f x) * P.mdlProposalDensity f ε h x y))
  else 0

/-- Definitional unfolding of `Polyhedron.mdlAcceptance`. -/
theorem mdlAcceptance_def (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    P.mdlAcceptance f ε h x y =
      let _ := Classical.propDecidable (y ∈ P.carrier)
      if y ∈ P.carrier then
        min 1 ((Real.exp (-f y) * P.mdlProposalDensity f ε h y x) /
          (Real.exp (-f x) * P.mdlProposalDensity f ε h x y))
      else 0 := rfl

/-- Evaluation of `Polyhedron.mdlAcceptance` when `y ∈ P.carrier`. -/
theorem mdlAcceptance_of_mem_carrier (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ P.carrier) :
    P.mdlAcceptance f ε h x y =
      min 1 ((Real.exp (-f y) * P.mdlProposalDensity f ε h y x) /
        (Real.exp (-f x) * P.mdlProposalDensity f ε h x y)) := by
  rw [mdlAcceptance_def]; split_ifs; rfl

/-- Evaluation of `Polyhedron.mdlAcceptance` when `y ∉ P.carrier` (immediate rejection). -/
theorem mdlAcceptance_of_notMem_carrier (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ P.carrier) :
    P.mdlAcceptance f ε h x y = 0 := by
  rw [mdlAcceptance_def]; split_ifs; rfl

/-- For `0 < ε`, `0 < h`, and `y ∈ P.carrier`, `0 < α_h(x, y)`. -/
theorem mdlAcceptance_pos_of_mem_carrier (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ P.carrier) :
    0 < P.mdlAcceptance f ε h x y := by
  rw [P.mdlAcceptance_of_mem_carrier f ε h x hy]
  exact lt_min zero_lt_one
    (div_pos (mul_pos (Real.exp_pos _) (P.mdlProposalDensity_pos f hε hh y x))
      (mul_pos (Real.exp_pos _) (P.mdlProposalDensity_pos f hε hh x y)))

/-- For `0 < ε` and `0 < h`, `0 ≤ α_h(x, y)` everywhere. -/
theorem mdlAcceptance_nonneg (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ P.mdlAcceptance f ε h x y := by
  by_cases hy : y ∈ P.carrier
  · exact (P.mdlAcceptance_pos_of_mem_carrier f hε hh x hy).le
  · rw [P.mdlAcceptance_of_notMem_carrier f ε h x hy]

/-- The MDL acceptance probability `α_h(x, y)` never exceeds `1`. -/
theorem mdlAcceptance_le_one (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    P.mdlAcceptance f ε h x y ≤ 1 := by
  by_cases hy : y ∈ P.carrier
  · rw [P.mdlAcceptance_of_mem_carrier f ε h x hy]; exact min_le_left 1 _
  · rw [P.mdlAcceptance_of_notMem_carrier f ε h x hy]; exact zero_le_one

/-- For `x, y ∈ U` and `0 < Z_1`, `α_h(x, y)` equals the normalized Boltzmann ratio
`min(1, (ρ_1(y) q_h(x | y)) / (ρ_1(x) q_h(y | x)))` (cancellation of `Z_1`). -/
theorem mdlAcceptance_eq_boltzmann_ratio (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.carrier) (hy : y ∈ P.carrier)
    (hZ : 0 < P.boltzmannPartition f 1) :
    P.mdlAcceptance f ε h x y =
      min 1 ((P.boltzmannDensity f 1 y * P.mdlProposalDensity f ε h y x) /
        (P.boltzmannDensity f 1 x * P.mdlProposalDensity f ε h x y)) := by
  rw [P.mdlAcceptance_of_mem_carrier f ε h x hy]
  simp only [boltzmannDensity_apply, indicator_of_mem hx, indicator_of_mem hy, neg_one_mul,
    mul_assoc]
  rw [mul_div_mul_left _ _ (inv_ne_zero hZ.ne')]

/-- Detailed balance `ρ_1(x) q_h(y | x) α_h(x, y) = ρ_1(y) q_h(x | y) α_h(y, x)` for all
`x, y ∈ ℝ^d`. -/
theorem mdlAcceptance_detailed_balance (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (x y : EuclideanSpace ℝ (Fin d)) :
    P.boltzmannDensity f 1 x * P.mdlProposalDensity f ε h x y * P.mdlAcceptance f ε h x y =
      P.boltzmannDensity f 1 y * P.mdlProposalDensity f ε h y x * P.mdlAcceptance f ε h y x := by
  by_cases hx : x ∈ P.carrier
  · by_cases hy : y ∈ P.carrier
    · simp only [boltzmannDensity_apply, indicator_of_mem hx, indicator_of_mem hy, neg_one_mul,
        P.mdlAcceptance_of_mem_carrier f ε h x hy, P.mdlAcceptance_of_mem_carrier f ε h y hx]
      have hpos_x : 0 < Real.exp (-f x) * P.mdlProposalDensity f ε h x y :=
        mul_pos (Real.exp_pos _) (P.mdlProposalDensity_pos f hε hh x y)
      have hpos_y : 0 < Real.exp (-f y) * P.mdlProposalDensity f ε h y x :=
        mul_pos (Real.exp_pos _) (P.mdlProposalDensity_pos f hε hh y x)
      have hmin_x : Real.exp (-f x) * P.mdlProposalDensity f ε h x y *
          min 1 ((Real.exp (-f y) * P.mdlProposalDensity f ε h y x) /
            (Real.exp (-f x) * P.mdlProposalDensity f ε h x y)) =
          min (Real.exp (-f x) * P.mdlProposalDensity f ε h x y)
            (Real.exp (-f y) * P.mdlProposalDensity f ε h y x) := by
        rw [mul_min_of_nonneg _ _ hpos_x.le, mul_one, mul_div_cancel₀ _ hpos_x.ne']
      have hmin_y : Real.exp (-f y) * P.mdlProposalDensity f ε h y x *
          min 1 ((Real.exp (-f x) * P.mdlProposalDensity f ε h x y) /
            (Real.exp (-f y) * P.mdlProposalDensity f ε h y x)) =
          min (Real.exp (-f y) * P.mdlProposalDensity f ε h y x)
            (Real.exp (-f x) * P.mdlProposalDensity f ε h x y) := by
        rw [mul_min_of_nonneg _ _ hpos_y.le, mul_one, mul_div_cancel₀ _ hpos_y.ne']
      calc
        (P.boltzmannPartition f 1)⁻¹ * Real.exp (-f x) * P.mdlProposalDensity f ε h x y *
            min 1 ((Real.exp (-f y) * P.mdlProposalDensity f ε h y x) /
              (Real.exp (-f x) * P.mdlProposalDensity f ε h x y))
          = (P.boltzmannPartition f 1)⁻¹ *
            min (Real.exp (-f x) * P.mdlProposalDensity f ε h x y)
              (Real.exp (-f y) * P.mdlProposalDensity f ε h y x) := by rw [← hmin_x]; ring
        _ = (P.boltzmannPartition f 1)⁻¹ *
            min (Real.exp (-f y) * P.mdlProposalDensity f ε h y x)
              (Real.exp (-f x) * P.mdlProposalDensity f ε h x y) := by rw [min_comm]
        _ = (P.boltzmannPartition f 1)⁻¹ * Real.exp (-f y) * P.mdlProposalDensity f ε h y x *
            min 1 ((Real.exp (-f x) * P.mdlProposalDensity f ε h x y) /
              (Real.exp (-f y) * P.mdlProposalDensity f ε h y x)) := by rw [← hmin_y]; ring
    · simp [boltzmannDensity_apply, indicator_of_notMem hy,
        P.mdlAcceptance_of_notMem_carrier f ε h x hy]
  · simp [boltzmannDensity_apply, indicator_of_notMem hx,
      P.mdlAcceptance_of_notMem_carrier f ε h y hx]

/-- Stationary invariance of `ρ_1 = P.boltzmannDensity f 1` under the MDL transition kernel:
`∫ x, ∫ y, ρ_1(x) q_h(y | x) α_h(x, y) (φ(y) - φ(x)) = 0`. -/
theorem mdl_stationary_invariance (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hInt : Integrable (Function.uncurry fun x y ↦
      P.boltzmannDensity f 1 x * P.mdlProposalDensity f ε h x y *
        P.mdlAcceptance f ε h x y * (φ y - φ x))) :
    ∫ x, ∫ y, P.boltzmannDensity f 1 x * P.mdlProposalDensity f ε h x y *
      P.mdlAcceptance f ε h x y * (φ y - φ x) = 0 := by
  let Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x y ↦
    P.boltzmannDensity f 1 x * P.mdlProposalDensity f ε h x y *
      P.mdlAcceptance f ε h x y * (φ y - φ x)
  have hskew : ∀ x y, Ψ x y = -Ψ y x := fun x y ↦ by
    change P.boltzmannDensity f 1 x * P.mdlProposalDensity f ε h x y *
        P.mdlAcceptance f ε h x y * (φ y - φ x) =
      -(P.boltzmannDensity f 1 y * P.mdlProposalDensity f ε h y x *
        P.mdlAcceptance f ε h y x * (φ x - φ y))
    rw [P.mdlAcceptance_detailed_balance f hε hh x y]; ring
  have hswap : (∫ x, ∫ y, Ψ x y) = ∫ y, ∫ x, Ψ x y := integral_integral_swap hInt
  have hneg : (∫ y, ∫ x, Ψ x y) = -(∫ y, ∫ x, Ψ y x) := by
    calc (∫ y, ∫ x, Ψ x y)
      _ = ∫ y, ∫ x, (-Ψ y x) :=
        integral_congr_ae (Eventually.of_forall fun y ↦
          integral_congr_ae (Eventually.of_forall fun x ↦ hskew x y))
      _ = -(∫ y, ∫ x, Ψ y x) := by simp_rw [integral_neg]
  linarith

/-- Helper: `y ↦ P.mdlProposalDensity f ε h y x` is measurable for every `f`, `ε`, `h`, and `x`. -/
private theorem measurable_mdlProposalDensity_left (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun y ↦ P.mdlProposalDensity f ε h y x) := by
  have hB : ∀ p q : Fin d, Measurable (fun y ↦ P.regBarrierPrecision ε y p q) := fun p q ↦
    (Finset.measurable_sum _ fun i _ ↦
      measurable_const.div ((P.continuous_slack i).measurable.pow_const 2)).add measurable_const
  have hdet_m : ∀ {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ},
      (∀ p q : Fin d, Measurable (fun y ↦ M y p q)) → Measurable (fun y ↦ (M y).det) :=
    fun {M} hM ↦ by
      have hdet : (fun y ↦ (M y).det) =
          fun y ↦ ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ p : Fin d, M y (σ p) p := by
        ext y; exact det_apply (M y)
      rw [hdet]
      exact Finset.measurable_sum _ fun σ _ ↦
        (Finset.measurable_prod _ fun p _ ↦ hM (σ p) p).const_smul (Equiv.Perm.sign σ)
  have hC : ∀ p q : Fin d, Measurable (fun y ↦ P.regDikinCovariance ε y p q) := fun p q ↦ by
    have hinv : (fun y ↦ P.regDikinCovariance ε y p q) =
        fun y ↦ ((P.regBarrierPrecision ε y).det)⁻¹ *
          (P.regBarrierPrecision ε y).adjugate p q := by ext y; simp [Matrix.inv_def]
    rw [hinv]
    have hadj : Measurable (fun y ↦ (P.regBarrierPrecision ε y).adjugate p q) := by
      have hadj_eq : (fun y ↦ (P.regBarrierPrecision ε y).adjugate p q) =
          fun y ↦ ((P.regBarrierPrecision ε y).updateRow q (Pi.single p 1)).det := by
        ext y; exact adjugate_apply (P.regBarrierPrecision ε y) p q
      rw [hadj_eq]; refine hdet_m fun i j ↦ ?_
      by_cases hi : i = q
      · subst hi
        have hrow : (fun y ↦ (P.regBarrierPrecision ε y).updateRow i (Pi.single p 1) i j) =
            fun _ ↦ (Pi.single p (1 : ℝ) : Fin d → ℝ) j := by ext y; simp
        rw [hrow]; exact measurable_const
      · have hrow : (fun y ↦ (P.regBarrierPrecision ε y).updateRow q (Pi.single p 1) i j) =
            fun y ↦ P.regBarrierPrecision ε y i j := by ext y; exact congrFun (updateRow_ne hi) j
        rw [hrow]; exact hB i j
    exact (hdet_m hB).inv.mul hadj
  have hgrad : Measurable (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable.comp
      (measurable_fderiv ℝ f)
  have hdiv : ∀ p : Fin d, Measurable (fun y ↦ P.regDikinDivergence ε y p) := fun p ↦ by
    have hfn : (fun y ↦ P.regDikinDivergence ε y p) =
        fun y ↦ -2 * ∑ q : Fin d, P.regDikinCovariance ε y p q *
          ∑ i : Fin K, ((∑ r : Fin d, (P.a i).ofLp r *
            ∑ s : Fin d, P.regDikinCovariance ε y r s * (P.a i).ofLp s) /
            (P.slack i y) ^ 3) * (P.a i).ofLp q := by
      ext y; simp [regDikinDivergence_apply, mulVec, dotProduct]
    rw [hfn]
    exact measurable_const.mul (Finset.measurable_sum _ fun q _ ↦ (hC p q).mul
      (Finset.measurable_sum _ fun i _ ↦
        ((Finset.measurable_sum _ fun r _ ↦ measurable_const.mul
          (Finset.measurable_sum _ fun s _ ↦ (hC r s).mul measurable_const)).div
          ((P.continuous_slack i).measurable.pow_const 3)).mul measurable_const))
  have hmean : ∀ p : Fin d, Measurable (fun y ↦ P.mdlMean f ε h y p) := fun p ↦ by
    have hfn : (fun y ↦ P.mdlMean f ε h y p) =
        fun y ↦ y p + h * (-(∑ q : Fin d, P.regDikinCovariance ε y p q * (gradient f y) q) +
          P.regDikinDivergence ε y p) := by
      ext y; simp [mdlMean_apply, mdlDrift_apply, mulVec, dotProduct]
    rw [hfn]
    exact ((PiLp.continuous_apply 2 _ p).measurable).add (measurable_const.mul
      ((Finset.measurable_sum _ fun q _ ↦ (hC p q).mul
        (((PiLp.continuous_apply 2 _ q).measurable).comp hgrad)).neg.add (hdiv p)))
  have hfn_q : (fun y ↦ P.mdlProposalDensity f ε h y x) =
      fun y ↦ (4 * Real.pi * h) ^ (-(d : ℝ) / 2) *
        ((P.regDikinCovariance ε y).det) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / (4 * h)) * ∑ p : Fin d, (x p - P.mdlMean f ε h y p) *
          ∑ q : Fin d, P.regBarrierPrecision ε y p q * (x q - P.mdlMean f ε h y q)) := by
    ext y; simp [mdlProposalDensity_apply, dotProduct, mulVec]
  rw [hfn_q]
  exact (measurable_const.mul ((hdet_m hC).pow_const (-(1 / 2 : ℝ)))).mul
    (Measurable.exp (measurable_const.mul (Finset.measurable_sum _ fun p _ ↦
      (measurable_const.sub (hmean p)).mul (Finset.measurable_sum _ fun q _ ↦
        (hB p q).mul (measurable_const.sub (hmean q))))))

/-- `ρ_1`-irreducibility of the MDL transition kernel on `U`: for `0 < ε`, `0 < h`, `x ∈ U`, and
any measurable `A ⊆ U` with `0 < ∫ y in A, ρ_1(y)`, `0 < ∫ y in A, q_h(y | x) α_h(x, y)`. -/
theorem mdl_irreducible (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.carrier)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ P.carrier)
    (hA_pos : 0 < ∫ y in A, P.boltzmannDensity f 1 y) :
    0 < ∫ y in A, P.mdlProposalDensity f ε h x y * P.mdlAcceptance f ε h x y := by
  have hInt_ρ : IntegrableOn (P.boltzmannDensity f 1) A := by
    by_contra hni; exact hA_pos.ne' (integral_undef hni)
  have hZ_ne : P.boltzmannPartition f 1 ≠ 0 := fun hZ0 ↦
    hA_pos.ne' (by simp [boltzmannDensity_apply, hZ0])
  have hae_meas : AEStronglyMeasurable
      (fun y ↦ P.mdlProposalDensity f ε h x y * P.mdlAcceptance f ε h x y)
      (volume.restrict A) := by
    have hexp_y : AEStronglyMeasurable (fun y ↦ Real.exp (-f y)) (volume.restrict A) := by
      refine (hInt_ρ.aestronglyMeasurable.const_mul (P.boltzmannPartition f 1)).congr ?_
      filter_upwards [ae_restrict_mem hA_meas] with y hy
      rw [boltzmannDensity_apply, indicator_of_mem (hA_sub hy), neg_one_mul,
        mul_inv_cancel_left₀ hZ_ne]
    have hq_xy : AEStronglyMeasurable (fun y ↦ P.mdlProposalDensity f ε h x y)
        (volume.restrict A) :=
      (P.continuous_mdlProposalDensity_right f ε h x).aestronglyMeasurable
    have hfactor : AEStronglyMeasurable
        (fun y ↦ P.mdlProposalDensity f ε h y x /
          (Real.exp (-f x) * P.mdlProposalDensity f ε h x y)) (volume.restrict A) :=
      ((P.measurable_mdlProposalDensity_left f ε h x).div
        (measurable_const.mul
          (P.continuous_mdlProposalDensity_right f ε h x).measurable)).aestronglyMeasurable
    have hα : AEStronglyMeasurable
        (fun y ↦ min (1 : ℝ) (Real.exp (-f y) *
          (P.mdlProposalDensity f ε h y x /
            (Real.exp (-f x) * P.mdlProposalDensity f ε h x y)))) (volume.restrict A) :=
      aestronglyMeasurable_const.inf (hexp_y.mul hfactor)
    refine (hq_xy.mul hα).congr ?_
    filter_upwards [ae_restrict_mem hA_meas] with y hy
    change P.mdlProposalDensity f ε h x y * _ = _
    rw [P.mdlAcceptance_of_mem_carrier f ε h x (hA_sub hy), mul_div_assoc]
  have hInt_kernel : IntegrableOn
      (fun y ↦ P.mdlProposalDensity f ε h x y * P.mdlAcceptance f ε h x y) A := by
    refine (P.integrable_mdlProposalDensity_right f hε hh x).integrableOn.mono' hae_meas
      (Eventually.of_forall fun y ↦ ?_)
    have hq_nonneg := P.mdlProposalDensity_nonneg f hε hh x y
    have hα_nonneg := P.mdlAcceptance_nonneg f hε hh x y
    rw [Real.norm_of_nonneg (mul_nonneg hq_nonneg hα_nonneg)]
    exact mul_le_of_le_one_right hq_nonneg (P.mdlAcceptance_le_one f ε h x y)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun y ↦
      mul_nonneg (P.mdlProposalDensity_nonneg f hε hh x y)
        (P.mdlAcceptance_nonneg f hε hh x y)) hInt_kernel]
  have hsupp :
      Function.support (fun y ↦ P.mdlProposalDensity f ε h x y * P.mdlAcceptance f ε h x y) ∩ A =
        A := by
    ext y; simp only [mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
    intro hy
    have hdb := P.mdlAcceptance_detailed_balance f hε hh x y
    have hrhs_ne : P.boltzmannDensity f 1 y * P.mdlProposalDensity f ε h y x *
        P.mdlAcceptance f ε h y x ≠ 0 := by
      have hρy_pos : 0 < P.boltzmannDensity f 1 y := by
        rw [boltzmannDensity_apply, indicator_of_mem (hA_sub hy)]
        exact mul_pos (inv_pos.mpr ((P.boltzmannPartition_nonneg f 1).lt_of_ne' hZ_ne))
          (Real.exp_pos _)
      exact (mul_pos (mul_pos hρy_pos (P.mdlProposalDensity_pos f hε hh y x))
        (P.mdlAcceptance_pos_of_mem_carrier f hε hh y hx)).ne'
    intro hzero; exact hrhs_ne (by rw [← hdb, mul_assoc, hzero, mul_zero])
  rw [hsupp]
  exact pos_iff_ne_zero.mpr fun hzero ↦ hA_pos.ne' (setIntegral_measure_zero _ hzero)

/-- Positive out-of-domain rejection probability: when `P.carrier ≠ Set.univ`,
`0 < ∫ y in P.carrierᶜ, q_h(y | x)` at every state `x ∈ ℝ^d`. -/
theorem mdl_out_of_domain_rejection_pos (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hU : P.carrier ≠ Set.univ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < ∫ y in P.carrierᶜ, P.mdlProposalDensity f ε h x y := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun y ↦ P.mdlProposalDensity_nonneg f hε hh x y)
    (P.integrable_mdlProposalDensity_right f hε hh x).integrableOn]
  have hsupp : Function.support (fun y ↦ P.mdlProposalDensity f ε h x y) = Set.univ := by
    ext y; simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
    exact (P.mdlProposalDensity_pos f hε hh x y).ne'
  rw [hsupp, univ_inter]
  exact P.isClosed_carrier.isOpen_compl.measure_pos volume (nonempty_compl.mpr hU)

end Polyhedron

/-- The uniform randomized step size `h_k ~ Unif(0, h_max)` has expectation `E[h_k] = h_max / 2`. -/
theorem uniformStepSize_mean {h_max : ℝ} (hh : 0 < h_max) :
    h_max⁻¹ * ∫ h in (0 : ℝ)..h_max, h = h_max / 2 := by
  rw [_root_.integral_id]; field_simp [hh.ne']; ring

namespace Polyhedron

/-- The randomized step-size MDL transition kernel
`h_max⁻¹ ∫_{0}^{h_max} q_h(y | x) α_h(x, y) dh` satisfies detailed balance with respect to
`ρ_1 = P.boltzmannDensity f 1`. -/
theorem randomizedMdl_detailed_balance (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {ε h_max : ℝ} (hε : 0 < ε) (hh : 0 < h_max) (x y : EuclideanSpace ℝ (Fin d)) :
    P.boltzmannDensity f 1 x *
        (h_max⁻¹ * ∫ h in (0 : ℝ)..h_max,
          P.mdlProposalDensity f ε h x y * P.mdlAcceptance f ε h x y) =
      P.boltzmannDensity f 1 y *
        (h_max⁻¹ * ∫ h in (0 : ℝ)..h_max,
          P.mdlProposalDensity f ε h y x * P.mdlAcceptance f ε h y x) := by
  have hint :
      (∫ h in (0 : ℝ)..h_max,
        P.boltzmannDensity f 1 x *
          (P.mdlProposalDensity f ε h x y * P.mdlAcceptance f ε h x y)) =
      ∫ h in (0 : ℝ)..h_max,
        P.boltzmannDensity f 1 y *
          (P.mdlProposalDensity f ε h y x * P.mdlAcceptance f ε h y x) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun h hmem ↦ ?_)
    rw [Set.uIoc_of_le hh.le, Set.mem_Ioc] at hmem
    simp only [← mul_assoc]
    exact P.mdlAcceptance_detailed_balance f hε hmem.1 x y
  rw [← mul_assoc (P.boltzmannDensity f 1 x), mul_comm (P.boltzmannDensity f 1 x) h_max⁻¹,
    mul_assoc h_max⁻¹, ← intervalIntegral.integral_const_mul, hint,
    intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm h_max⁻¹, mul_assoc]

/-! ### Section 4: Cholesky Implementation Identities (Remark 3 & Algorithm 1) -/

/-- If `L` is triangular (`L.BlockTriangular id`) with positive diagonal entries, `det L > 0`. -/
theorem det_pos_of_lowerTriangular_pos_diag {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.BlockTriangular id) (hdiag : ∀ i : Fin d, 0 < L i i) : 0 < L.det := by
  rw [det_of_isUpperTriangular hL]; exact Finset.prod_pos fun i _ ↦ hdiag i

/-- If `L` is triangular (`L.BlockTriangular id`) with positive diagonal entries, `IsUnit L`. -/
theorem isUnit_of_lowerTriangular_pos_diag {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.BlockTriangular id) (hdiag : ∀ i : Fin d, 0 < L i i) : IsUnit L :=
  (isUnit_iff_isUnit_det L).mpr (det_pos_of_lowerTriangular_pos_diag hL hdiag).ne'.isUnit

/-- From `C_ε(x)⁻¹ = L Lᵀ`, the regularized Dikin covariance factors as `C_ε(x) = (Lᵀ)⁻¹ L⁻¹`. -/
theorem cholesky_inv_transpose_mul_inv (P : Polyhedron d K) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {L : Matrix (Fin d) (Fin d) ℝ}
    (hchol : P.regBarrierPrecision ε x = L * Lᵀ) :
    (Lᵀ)⁻¹ * L⁻¹ = P.regDikinCovariance ε x := by
  rw [regDikinCovariance_def, hchol, Matrix.mul_inv_rev]

/-- When `IsUnit L`, `η = (Lᵀ)⁻¹ *ᵥ ξ` satisfies `Lᵀ *ᵥ η = ξ`. -/
theorem cholesky_transpose_mulVec_inv_mulVec {L : Matrix (Fin d) (Fin d) ℝ} (hL : IsUnit L)
    (ξ : Fin d → ℝ) : Lᵀ *ᵥ ((Lᵀ)⁻¹ *ᵥ ξ) = ξ := by
  have hLt : IsUnit Lᵀ.det := by rw [det_transpose]; exact (isUnit_iff_isUnit_det L).mp hL
  rw [mulVec_mulVec, mul_nonsing_inv Lᵀ hLt, one_mulVec]

end Polyhedron

/-- Outer-product identity for the Cholesky triangular solve `η = (Lᵀ)⁻¹ *ᵥ ξ`:
`η ηᵀ = (Lᵀ)⁻¹ (ξ ξᵀ) L⁻¹`. -/
theorem vecMulVec_cholesky_solve (L : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) :
    let η := (Lᵀ)⁻¹ *ᵥ ξ
    Matrix.vecMulVec η η = (Lᵀ)⁻¹ * Matrix.vecMulVec ξ ξ * L⁻¹ := by
  ext i j
  have htr : (L⁻¹)ᵀ = (Lᵀ)⁻¹ := transpose_nonsing_inv L
  have htr_apply : ∀ k, L⁻¹ k j = (Lᵀ)⁻¹ j k := fun k ↦ by rw [← htr, transpose_apply]
  simp only [vecMulVec_apply, mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum, htr_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

namespace Polyhedron

/-- Exact log-determinant formula `log det C_ε(x) = -2 ∑_{i=1}^d log L_{i,i}` from the Cholesky
factorization `C_ε(x)⁻¹ = L Lᵀ` for `L.BlockTriangular id` with `L_{i,i} > 0`. -/
theorem log_det_regDikinCovariance_of_cholesky (P : Polyhedron d K) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.BlockTriangular id) (hdiag : ∀ i : Fin d, 0 < L i i)
    (hchol : P.regBarrierPrecision ε x = L * Lᵀ) :
    Real.log (P.regDikinCovariance ε x).det = -2 * ∑ i : Fin d, Real.log (L i i) := by
  have hdet_L : L.det = ∏ i : Fin d, L i i := det_of_isUpperTriangular hL
  have hdet_B : (P.regBarrierPrecision ε x).det = L.det ^ 2 := by
    rw [hchol, det_mul, det_transpose, sq]
  have hdet_C : (P.regDikinCovariance ε x).det = (L.det ^ 2)⁻¹ := by
    rw [regDikinCovariance_def, det_nonsing_inv, Ring.inverse_eq_inv', hdet_B]
  rw [hdet_C, Real.log_inv, Real.log_pow, hdet_L, Real.log_prod fun i _ ↦ (hdiag i).ne']; ring

/-- Exact log-determinant formula `log det C_ε(x) = -2 ∑_{i=1}^d log L_{i,i}` from a
lower-triangular Cholesky factor `L` (`L.IsLowerTriangular`) with `L_{i,i} > 0`. -/
theorem log_det_regDikinCovariance_of_isLowerTriangular (P : Polyhedron d K) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsLowerTriangular) (hdiag : ∀ i : Fin d, 0 < L i i)
    (hchol : P.regBarrierPrecision ε x = L * Lᵀ) :
    Real.log (P.regDikinCovariance ε x).det = -2 * ∑ i : Fin d, Real.log (L i i) := by
  have hdet_L : L.det = ∏ i : Fin d, L i i := det_of_isLowerTriangular L hL
  have hdet_B : (P.regBarrierPrecision ε x).det = L.det ^ 2 := by
    rw [hchol, det_mul, det_transpose, sq]
  have hdet_C : (P.regDikinCovariance ε x).det = (L.det ^ 2)⁻¹ := by
    rw [regDikinCovariance_def, det_nonsing_inv, Ring.inverse_eq_inv', hdet_B]
  rw [hdet_C, Real.log_inv, Real.log_pow, hdet_L, Real.log_prod fun i _ ↦ (hdiag i).ne']; ring

/-! ### Section 5: Stochastic Nonconvex Optimizer (Section 3.3 & Algorithm 2) -/

/-- The annealed Euler–Maruyama Dikin–Langevin proposal step at inverse temperature `β_k`
(`invBeta = 1 / β_k`):
`X̃ = x - h (C(x) ∇f(x) - (1 / β_k) ∇ · C(x)) + √(2 h / β_k) C(x)^{1/2} ξ`. -/
noncomputable def annealedProposal (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h invBeta : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - h • (WithLp.toLp 2 (P.dikinCovariance x *ᵥ (gradient f x).ofLp) -
      invBeta • P.dikinDivergence x) +
    Real.sqrt (2 * h * invBeta) • WithLp.toLp 2 (P.dikinSqrt x *ᵥ ξ.ofLp)

/-- Definitional unfolding of `Polyhedron.annealedProposal`. -/
theorem annealedProposal_def (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h invBeta : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    P.annealedProposal f h invBeta x ξ =
      x - h • (WithLp.toLp 2 (P.dikinCovariance x *ᵥ (gradient f x).ofLp) -
          invBeta • P.dikinDivergence x) +
        Real.sqrt (2 * h * invBeta) • WithLp.toLp 2 (P.dikinSqrt x *ᵥ ξ.ofLp) := rfl

/-- Coordinate evaluation of `Polyhedron.annealedProposal`. -/
@[simp, grind =]
theorem annealedProposal_apply (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h invBeta : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    P.annealedProposal f h invBeta x ξ i =
      x i - h * ((P.dikinCovariance x *ᵥ (gradient f x).ofLp) i -
          invBeta * P.dikinDivergence x i) +
        Real.sqrt (2 * h * invBeta) * (P.dikinSqrt x *ᵥ ξ.ofLp) i := rfl

/-- Feasibility-rejected annealed Dikin–Langevin update step: accepts `annealedProposal` if it lies
in `U`, and retains `x` otherwise. -/
noncomputable def annealedStep (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h invBeta : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if P.annealedProposal f h invBeta x ξ ∈ P.carrier then
    P.annealedProposal f h invBeta x ξ
  else x

/-- Definitional unfolding of `Polyhedron.annealedStep`. -/
theorem annealedStep_def (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h invBeta : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    P.annealedStep f h invBeta x ξ =
      let _ := Classical.propDecidable (P.annealedProposal f h invBeta x ξ ∈ P.carrier)
      if P.annealedProposal f h invBeta x ξ ∈ P.carrier then
        P.annealedProposal f h invBeta x ξ
      else x := rfl

/-- Evaluation of `Polyhedron.annealedStep` when the proposal lies in `U`. -/
theorem annealedStep_of_mem_carrier (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h invBeta : ℝ) (x ξ : EuclideanSpace ℝ (Fin d))
    (hmem : P.annealedProposal f h invBeta x ξ ∈ P.carrier) :
    P.annealedStep f h invBeta x ξ = P.annealedProposal f h invBeta x ξ := by
  rw [annealedStep_def]; split_ifs; rfl

/-- Evaluation of `Polyhedron.annealedStep` when the proposal lies outside `U`. -/
theorem annealedStep_of_notMem_carrier (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h invBeta : ℝ) (x ξ : EuclideanSpace ℝ (Fin d))
    (hmem : P.annealedProposal f h invBeta x ξ ∉ P.carrier) :
    P.annealedStep f h invBeta x ξ = x := by
  rw [annealedStep_def]; split_ifs; rfl

/-- Feasibility preservation of `Polyhedron.annealedStep`: if `x ∈ U`, the updated state is in
`U`. -/
theorem annealedStep_mem_carrier (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h invBeta : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.carrier)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    P.annealedStep f h invBeta x ξ ∈ P.carrier := by
  rw [annealedStep_def]; split_ifs with hmem; exacts [hmem, hx]

/-- At zero temperature (`invBeta = 0`), `annealedProposal` reduces to deterministic
barrier-preconditioned gradient descent `x - h C(x) ∇f(x)`. -/
theorem annealedProposal_zero_temp (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    P.annealedProposal f h 0 x ξ =
      x - h • WithLp.toLp 2 (P.dikinCovariance x *ᵥ (gradient f x).ofLp) := by
  simp [annealedProposal_def]

/-- As `invBeta → 0` through `[0, ∞)`, `annealedProposal` converges to `x - h C(x) ∇f(x)`. -/
theorem tendsto_annealedProposal_zero_temp (P : Polyhedron d K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun invBeta ↦ P.annealedProposal f h invBeta x ξ)
      (𝓝[Set.Ici 0] 0)
      (𝓝 (x - h • WithLp.toLp 2 (P.dikinCovariance x *ᵥ (gradient f x).ofLp))) := by
  rw [← P.annealedProposal_zero_temp f h x ξ]
  have hcont : Continuous (fun invBeta : ℝ ↦ P.annealedProposal f h invBeta x ξ) := by
    rw [funext fun invBeta ↦ P.annealedProposal_def f h invBeta x ξ]; fun_prop
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end Polyhedron

/-- Normalized Boltzmann ensemble resampling weight
`w^{(n)} = exp(-f(X^{(n)})) / ∑_{m=1}^N exp(-f(X^{(m)}))`. -/
noncomputable def ensembleWeight {N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N) : ℝ :=
  Real.exp (-f (X n)) / ∑ m : Fin N, Real.exp (-f (X m))

/-- Definitional unfolding of `ensembleWeight`. -/
theorem ensembleWeight_def {N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N) :
    ensembleWeight f X n = Real.exp (-f (X n)) / ∑ m : Fin N, Real.exp (-f (X m)) := rfl

/-- Evaluation of `ensembleWeight`. -/
@[simp, grind =]
theorem ensembleWeight_apply {N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N) :
    ensembleWeight f X n = Real.exp (-f (X n)) / ∑ m : Fin N, Real.exp (-f (X m)) := rfl

/-- For `[NeZero N]`, the unnormalized ensemble partition sum `∑_{m=1}^N exp(-f(X^{(m)}))` is
strictly positive. -/
theorem sum_exp_neg_obj_pos {N : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : 0 < ∑ m : Fin N, Real.exp (-f (X m)) :=
  Finset.sum_pos (fun m _ ↦ Real.exp_pos (-f (X m))) Finset.univ_nonempty

/-- Each ensemble resampling weight `w^{(n)}` is strictly positive (`[NeZero N]`). -/
theorem ensembleWeight_pos {N : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N) : 0 < ensembleWeight f X n :=
  div_pos (Real.exp_pos _) (sum_exp_neg_obj_pos f X)

/-- Each ensemble resampling weight `w^{(n)}` is nonnegative. -/
theorem ensembleWeight_nonneg {N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N) : 0 ≤ ensembleWeight f X n :=
  div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)

/-- The normalized Boltzmann ensemble weights sum to `1` (`[NeZero N]`). -/
theorem sum_ensembleWeight_eq_one {N : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : ∑ n : Fin N, ensembleWeight f X n = 1 := by
  simp only [ensembleWeight_apply, ← Finset.sum_div]
  exact div_self (sum_exp_neg_obj_pos f X).ne'

/-- Order-reversing characterization `w^{(m)} ≤ w^{(n)} ↔ f(X^{(n)}) ≤ f(X^{(m)})`. -/
theorem ensembleWeight_le_ensembleWeight_iff {N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (m n : Fin N) :
    ensembleWeight f X m ≤ ensembleWeight f X n ↔ f (X n) ≤ f (X m) := by
  have : NeZero N := ⟨m.pos.ne'⟩
  rw [ensembleWeight_apply, ensembleWeight_apply,
    div_le_div_iff_of_pos_right (sum_exp_neg_obj_pos f X), Real.exp_le_exp, neg_le_neg_iff]

/-- Maximizing `w^{(n)}` on `Set.univ` is equivalent to minimizing `f(X^{(n)})` on `Set.univ`. -/
theorem isMaxOn_ensembleWeight_iff_isMinOn_obj {N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (nStar : Fin N) :
    IsMaxOn (ensembleWeight f X) Set.univ nStar ↔
      IsMinOn (fun n ↦ f (X n)) Set.univ nStar := by
  simp only [IsMaxOn, IsMinOn, IsMaxFilter, IsMinFilter, Filter.eventually_principal,
    Set.mem_univ, forall_true_left, ensembleWeight_le_ensembleWeight_iff]

/-- Elitist ensemble resampling operator: deterministically retains `X^{(n⋆)}` at index `0` and
populates the remaining `N` slots via `I : Fin N → Fin (N + 1)`. -/
def elitistResample {N : ℕ} (X : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (nStar : Fin (N + 1)) (I : Fin N → Fin (N + 1)) :
    Fin (N + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.cons (X nStar) (fun j ↦ X (I j))

/-- Definitional unfolding of `elitistResample`. -/
theorem elitistResample_def {N : ℕ} (X : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (nStar : Fin (N + 1)) (I : Fin N → Fin (N + 1)) :
    elitistResample X nStar I = Fin.cons (X nStar) (fun j ↦ X (I j)) := rfl

/-- The `0`-th particle of `elitistResample` is the retained elite particle `X^{(n⋆)}`. -/
@[simp, grind =]
theorem elitistResample_zero {N : ℕ} (X : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (nStar : Fin (N + 1)) (I : Fin N → Fin (N + 1)) :
    elitistResample X nStar I 0 = X nStar := rfl

/-- The `(j + 1)`-st particle of `elitistResample` is the resampled particle `X^{(I_j)}`. -/
@[simp, grind =]
theorem elitistResample_succ {N : ℕ} (X : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (nStar : Fin (N + 1)) (I : Fin N → Fin (N + 1)) (j : Fin N) :
    elitistResample X nStar I j.succ = X (I j) := rfl

/-- Elitist resampling preserves polyhedral feasibility `X^{(n)} ∈ U`. -/
theorem Polyhedron.elitistResample_mem_carrier (P : Polyhedron d K) {N : ℕ}
    {X : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} (hX : ∀ n : Fin (N + 1), X n ∈ P.carrier)
    (nStar : Fin (N + 1)) (I : Fin N → Fin (N + 1)) (n : Fin (N + 1)) :
    elitistResample X nStar I n ∈ P.carrier := by
  refine Fin.cases ?_ ?_ n
  · simpa using hX nStar
  · intro j; simpa using hX (I j)

/-- When `n⋆` maximizes the Boltzmann ensemble weight, `f(Y^{(0)}) ≤ f(X^{(n)})` for all `n`. -/
theorem obj_elitistResample_zero_le {N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) {nStar : Fin (N + 1)}
    (hmax : IsMaxOn (ensembleWeight f X) Set.univ nStar)
    (I : Fin N → Fin (N + 1)) (n : Fin (N + 1)) :
    f (elitistResample X nStar I 0) ≤ f (X n) := by
  rw [elitistResample_zero]
  exact (isMaxOn_ensembleWeight_iff_isMinOn_obj f X nStar).mp hmax (Set.mem_univ n)

/-- Elitist resampling preserves the minimum objective value across the ensemble:
`⨅ n, f (elitistResample X nStar I n) = ⨅ n, f (X n)`. -/
theorem ciInf_obj_elitistResample_eq {N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) {nStar : Fin (N + 1)}
    (hmax : IsMaxOn (ensembleWeight f X) Set.univ nStar)
    (I : Fin N → Fin (N + 1)) :
    (⨅ n : Fin (N + 1), f (elitistResample X nStar I n)) = ⨅ n : Fin (N + 1), f (X n) := by
  apply le_antisymm
  · refine le_ciInf fun n ↦ ?_
    exact (ciInf_le (Finite.bddBelow_range _) (0 : Fin (N + 1))).trans
      (obj_elitistResample_zero_le f X hmax I n)
  · refine le_ciInf fun k ↦ ?_
    refine Fin.cases ?_ ?_ k
    · simpa using ciInf_le (Finite.bddBelow_range fun n ↦ f (X n)) nStar
    · intro j; simpa using ciInf_le (Finite.bddBelow_range fun n ↦ f (X n)) (I j)

end Papers.arxiv_2510_04582
