module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Kumar, "Lyapunov-like Stability
   Inequality with an Asymmetric Matrix and Application to Suboptimal LQ Control Design",
   arXiv:2502.11556, https://arxiv.org/abs/2502.11556. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2502_11556.AsymmetricLyapunov
public import Papers.arxiv_2502_11556.Preliminaries

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Riccati.ContinuousExistence
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Suboptimal Linear Quadratic Control Design via Asymmetric Lyapunov-Like Inequalities

This module formalizes the suboptimal infinite-horizon linear-quadratic regulation (LQR) cost
characterization and linear matrix inequality (LMI) synthesis theory from Section 3.2 and Section 4
of Avinash Kumar, *"Lyapunov-like Stability Inequality with an Asymmetric Matrix and application to
Suboptimal Linear Quadratic Control"* (`arXiv:2502.11556v7`), under standard Lean axioms:

1. **Closed-loop LQR cost Lyapunov equation (repaired Lemma 2)**:
   - `Papers.arxiv_2502_11556.closedLoopLyapunov_eq_costLyapunov`: algebraic equivalence
     between the closed-loop Lyapunov operator
     `(A - B * R⁻¹ * Bᵀ * P)ᵀ * Z + Z * (A - B * R⁻¹ * Bᵀ * P) + (Q + Pᵀ * B * R⁻¹ * Bᵀ * P)`
     and the expanded cost Lyapunov residual
     `Aᵀ * Z + Z * A + Q - Pᵀ * B * R⁻¹ * Bᵀ * Z - Z * B * R⁻¹ * Bᵀ * P + Pᵀ * B * R⁻¹ * Bᵀ * P`.
   - `Papers.arxiv_2502_11556.existsUnique_costLyapunov_and_lqrCost_eq`,
     `Papers.arxiv_2502_11556.costLyapunovMatrix`,
     `Papers.arxiv_2502_11556.costLyapunovMatrix_def`,
     `Papers.arxiv_2502_11556.costLyapunovMatrix_eq`,
     `Papers.arxiv_2502_11556.posSemidef_costLyapunovMatrix`,
     `Papers.arxiv_2502_11556.integrableOn_lqrStageCost_closedLoop`, and
     `Papers.arxiv_2502_11556.lqrCost_closedLoop_eq`: under `Q.PosSemidef`, `R.PosDef`, and
     Hurwitz stability of `A - B * R⁻¹ * Bᵀ * P`, there exists a unique solution `Z` to the cost
     Lyapunov equation, `Z` is positive semidefinite, and the infinite-horizon closed-loop LQR
     cost from `x(t₀) = x₀` equals `x₀ ⬝ᵥ (Z *ᵥ x₀)`.
   - `Papers.arxiv_2502_11556.posDef_costLyapunov_of_isObservable` and
     `Papers.arxiv_2502_11556.posDef_costLyapunov_of_posDef`: sufficient observability and
     strict-positivity conditions ensuring `Z.PosDef`, paired with the explicit `2 × 2` controllable
     counterexample `Papers.arxiv_2502_11556.lem_cost_lti_not_posDef_counterexample` showing that
     `Z.PosDef` can fail when `Q = 0`.
2. **Quantification of suboptimality via LMI and asymmetric LSI (Theorem 3 and Remark 5)**:
   - `Papers.arxiv_2502_11556.suboptimalLMIBlock`,
     `Papers.arxiv_2502_11556.suboptimalCostBound`,
     `Papers.arxiv_2502_11556.suboptimalLMIBlock_schur_posDef`, and
     `Papers.arxiv_2502_11556.quantification_of_suboptimality_hurwitz`.
   - `Papers.arxiv_2502_11556.trace_costLyapunov_lt_of_lmi`: strict trace upper bound
     `Z.trace < (Y * X⁻¹ - P_under + P_hat).trace`.
   - `Papers.arxiv_2502_11556.quantification_of_suboptimality_le`: non-strict cost bound
     `lqrCost ≤ suboptimalCostBound (Y * X⁻¹) P_under P_hat x₀` valid for all `x₀ : ι → ℝ`
     (including `x₀ = 0`).
   - `Papers.arxiv_2502_11556.quantification_of_suboptimality`: strict `γ`-suboptimality for
     every nonzero initial condition `x₀ ≠ 0`.
   - `Papers.arxiv_2502_11556.suboptimalLQR_ball_bound`: uniform ball suboptimality bound
     `α * (Y * X⁻¹ - P_under + P_hat).trace` for all `x₀` with `x₀ ⬝ᵥ x₀ < α` (`α > 0`).
3. **Real-spectrum / symmetry LMI analysis**:
   - `Papers.arxiv_2502_11556.realSpectrumLMIBlock`,
     `Papers.arxiv_2502_11556.not_posDef_neg_realSpectrumLMIBlock`,
     `Papers.arxiv_2502_11556.posSemidef_neg_realSpectrumLMIBlock_iff`,
     `Papers.arxiv_2502_11556.closedLoop_mul_sub_mul_transpose_closedLoop`,
     `Papers.arxiv_2502_11556.isSymm_closedLoop_mul_iff_commutator_eq_zero`,
     `Papers.arxiv_2502_11556.isSymm_closedLoop_mul_iff_nonpos_realSpectrumLMIBlock`,
     `Papers.arxiv_2502_11556.isSymm_closedLoop_iff_commutator_eq_zero_of_smul_one`,
     `Papers.arxiv_2502_11556.isSymm_closedLoop_iff_nonpos_realSpectrumLMIBlock_of_smul_one`,
     `Papers.arxiv_2502_11556.forall_eigenvalue_im_eq_zero_of_commutator_eq_zero`, and
     `Papers.arxiv_2502_11556.not_isSymm_closedLoop_of_commutator_eq_zero_counterexample`.

## Main declarations

* `Papers.arxiv_2502_11556.closedLoopLyapunov_eq_costLyapunov`,
  `Papers.arxiv_2502_11556.existsUnique_costLyapunov_and_lqrCost_eq`,
  `Papers.arxiv_2502_11556.costLyapunovMatrix`,
  `Papers.arxiv_2502_11556.costLyapunovMatrix_def`,
  `Papers.arxiv_2502_11556.costLyapunovMatrix_eq`,
  `Papers.arxiv_2502_11556.posSemidef_costLyapunovMatrix`,
  `Papers.arxiv_2502_11556.integrableOn_lqrStageCost_closedLoop`,
  `Papers.arxiv_2502_11556.lqrCost_closedLoop_eq`,
  `Papers.arxiv_2502_11556.posDef_costLyapunov_of_isObservable`,
  `Papers.arxiv_2502_11556.posDef_costLyapunov_of_posDef`,
  `Papers.arxiv_2502_11556.lem_cost_lti_not_posDef_counterexample`.
* `Papers.arxiv_2502_11556.suboptimalLMIBlock`,
  `Papers.arxiv_2502_11556.suboptimalLMIBlock_def`,
  `Papers.arxiv_2502_11556.suboptimalCostBound`,
  `Papers.arxiv_2502_11556.suboptimalCostBound_def`,
  `Papers.arxiv_2502_11556.suboptimalCostBound_apply`,
  `Papers.arxiv_2502_11556.suboptimalLMIBlock_schur_posDef`,
  `Papers.arxiv_2502_11556.quantification_of_suboptimality_hurwitz`,
  `Papers.arxiv_2502_11556.trace_costLyapunov_lt_of_lmi`,
  `Papers.arxiv_2502_11556.quantification_of_suboptimality_le`,
  `Papers.arxiv_2502_11556.quantification_of_suboptimality`,
  `Papers.arxiv_2502_11556.suboptimalLQR_ball_bound`.
* `Papers.arxiv_2502_11556.realSpectrumLMIBlock`,
  `Papers.arxiv_2502_11556.realSpectrumLMIBlock_def`,
  `Papers.arxiv_2502_11556.isSymm_realSpectrumLMIBlock`,
  `Papers.arxiv_2502_11556.not_posDef_neg_realSpectrumLMIBlock`,
  `Papers.arxiv_2502_11556.posSemidef_neg_realSpectrumLMIBlock_iff`,
  `Papers.arxiv_2502_11556.closedLoop_mul_sub_mul_transpose_closedLoop`,
  `Papers.arxiv_2502_11556.isSymm_closedLoop_mul_iff_commutator_eq_zero`,
  `Papers.arxiv_2502_11556.isSymm_closedLoop_mul_iff_nonpos_realSpectrumLMIBlock`,
  `Papers.arxiv_2502_11556.isSymm_closedLoop_iff_commutator_eq_zero_of_smul_one`,
  `Papers.arxiv_2502_11556.isSymm_closedLoop_iff_nonpos_realSpectrumLMIBlock_of_smul_one`,
  `Papers.arxiv_2502_11556.forall_eigenvalue_im_eq_zero_of_commutator_eq_zero`,
  `Papers.arxiv_2502_11556.not_isSymm_closedLoop_of_commutator_eq_zero_counterexample`.

## Source correspondence

- Source file: `v5.tex` (`arXiv:2502.11556v7`).
- Section 3.2, Lemma 2 (Eq. (12)): `closedLoopLyapunov_eq_costLyapunov`,
  `existsUnique_costLyapunov_and_lqrCost_eq`, `costLyapunovMatrix`, `costLyapunovMatrix_def`,
  `costLyapunovMatrix_eq`, `posSemidef_costLyapunovMatrix`, `integrableOn_lqrStageCost_closedLoop`,
  `lqrCost_closedLoop_eq`, `posDef_costLyapunov_of_isObservable`, `posDef_costLyapunov_of_posDef`,
  `lem_cost_lti_not_posDef_counterexample`.
- Section 3.2, Theorem 3 and Remark 5: `suboptimalLMIBlock`,
  `suboptimalCostBound`, `suboptimalLMIBlock_schur_posDef`,
  `quantification_of_suboptimality_hurwitz`, `trace_costLyapunov_lt_of_lmi`,
  `quantification_of_suboptimality_le`, `quantification_of_suboptimality`,
  `suboptimalLQR_ball_bound`.
- Section 4, Eq. (16): `realSpectrumLMIBlock`, `isSymm_realSpectrumLMIBlock`,
  `not_posDef_neg_realSpectrumLMIBlock`, `posSemidef_neg_realSpectrumLMIBlock_iff`,
  `closedLoop_mul_sub_mul_transpose_closedLoop`, `isSymm_closedLoop_mul_iff_commutator_eq_zero`,
  `isSymm_closedLoop_mul_iff_nonpos_realSpectrumLMIBlock`,
  `isSymm_closedLoop_iff_commutator_eq_zero_of_smul_one`,
  `isSymm_closedLoop_iff_nonpos_realSpectrumLMIBlock_of_smul_one`,
  `forall_eigenvalue_im_eq_zero_of_commutator_eq_zero`,
  `not_isSymm_closedLoop_of_commutator_eq_zero_counterexample`.

## Formalization notes

See `README.md#formalization-notes` for details on the amended statements and counterexamples for
Lemma 2 (`lem_cost_lti_not_posDef_counterexample`), Theorem 3 (`x₀ ≠ 0` boundary condition and
`suboptimalLQR_ball_bound`), and Section 4, Eq. (16) (`not_posDef_neg_realSpectrumLMIBlock`,
`posSemidef_neg_realSpectrumLMIBlock_iff`, and
`not_isSymm_closedLoop_of_commutator_eq_zero_counterexample`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2502_11556

/-! ### 1. Private Matrix Positivity and Trajectory Calculus Helpers -/

section PrivateHelpers

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma mulVec_dotProduct_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix κ ι ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [← Matrix.transpose_transpose M, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
    Matrix.transpose_transpose]

private lemma posSemidef_transpose_mul_mul {ι κ : Type*} [Finite ι] [Fintype κ]
    (M : Matrix κ ι ℝ) {S : Matrix κ κ ℝ} (hS : S.PosSemidef) :
    (Mᵀ * S * M).PosSemidef := by
  let _ := Fintype.ofFinite ι
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_closedLoop_stateCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (P : Matrix ι ι ℝ)
    (B : Matrix ι κ ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef) :
    (Q + Pᵀ * B * R⁻¹ * Bᵀ * P).PosSemidef := by
  have hquad : Pᵀ * B * R⁻¹ * Bᵀ * P = (Bᵀ * P)ᵀ * R⁻¹ * (Bᵀ * P) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [hquad]
  exact hQ.add (posSemidef_transpose_mul_mul (Bᵀ * P) hR.inv.posSemidef)

private lemma lqrStageCost_closedLoop_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) {R : Matrix κ κ ℝ}
    (hR : R.PosDef) (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    lqrStageCost Q R x (closedLoopFeedback B R P x) =
      x ⬝ᵥ ((Q + Pᵀ * B * R⁻¹ * Bᵀ * P) *ᵥ x) := by
  rw [lqrStageCost_def, closedLoopFeedback_def]
  have hRinv_symm : (R⁻¹)ᵀ = R⁻¹ := hR.inv.isHermitian.isSymm.eq
  have hRinvR : R⁻¹ * R = 1 :=
    Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)
  have hu : (-(R⁻¹ * Bᵀ * P) *ᵥ x) ⬝ᵥ (R *ᵥ (-(R⁻¹ * Bᵀ * P) *ᵥ x)) =
      x ⬝ᵥ ((Pᵀ * B * R⁻¹ * Bᵀ * P) *ᵥ x) := by
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      mulVec_dotProduct_eq]
    simp only [Matrix.mulVec_mulVec]
    have hmat : (R⁻¹ * Bᵀ * P)ᵀ * (R * (R⁻¹ * Bᵀ * P)) = Pᵀ * B * R⁻¹ * Bᵀ * P := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hRinv_symm]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc R⁻¹ R, hRinvR, Matrix.one_mul]
    rw [hmat]
  rw [hu, Matrix.add_mulVec, dotProduct_add]

private lemma hasDerivAt_quadForm_autonomous {ι : Type*} [Fintype ι]
    {M Z : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {t : ℝ}
    (hx : HasDerivAt x (M *ᵥ x t) t) :
    HasDerivAt (fun s ↦ x s ⬝ᵥ (Z *ᵥ x s)) (x t ⬝ᵥ ((Mᵀ * Z + Z * M) *ᵥ x t)) t := by
  have hx_i : ∀ i, HasDerivAt (fun s ↦ x s i) ((M *ᵥ x t) i) t := hasDerivAt_pi.1 hx
  have hZx_i : ∀ i, HasDerivAt (fun s ↦ (Z *ᵥ x s) i) ((Z *ᵥ (M *ᵥ x t)) i) t := fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      HasDerivAt.fun_sum fun j _ ↦ (hx_i j).const_mul (Z i j)
  have hdot :
      HasDerivAt (fun s ↦ x s ⬝ᵥ (Z *ᵥ x s))
        ((M *ᵥ x t) ⬝ᵥ (Z *ᵥ x t) + x t ⬝ᵥ (Z *ᵥ (M *ᵥ x t))) t := by
    convert HasDerivAt.fun_sum fun i _ ↦ (hx_i i).mul (hZx_i i) using 1
    · rfl
    · simp only [dotProduct, Finset.sum_add_distrib]
  refine hdot.congr_deriv ?_
  have h1 : (M *ᵥ x t) ⬝ᵥ (Z *ᵥ x t) = x t ⬝ᵥ ((Mᵀ * Z) *ᵥ x t) := by
    rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
  have h2 : x t ⬝ᵥ (Z *ᵥ (M *ᵥ x t)) = x t ⬝ᵥ ((Z * M) *ᵥ x t) := by
    rw [Matrix.mulVec_mulVec]
  rw [h1, h2, Matrix.add_mulVec, dotProduct_add]

private lemma re_star_dotProduct_map_mulVec {ι : Type*} [Fintype ι]
    (S : Matrix ι ι ℝ) (v : ι → ℂ) :
    (star v ⬝ᵥ ((S.map (algebraMap ℝ ℂ)) *ᵥ v)).re =
      (fun i ↦ (v i).re) ⬝ᵥ (S *ᵥ fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ (S *ᵥ fun i ↦ (v i).im) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.coe_algebraMap,
    Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma posDef_re_map_pos {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {v : ι → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ ((S.map (algebraMap ℝ ℂ)) *ᵥ v)).re := by
  rw [re_star_dotProduct_map_mulVec]
  set x : ι → ℝ := fun i ↦ (v i).re
  set y : ι → ℝ := fun i ↦ (v i).im
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    exact Complex.ext (by simpa [x] using congrFun h.1 i) (by simpa [y] using congrFun h.2 i)
  have hx_nn : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg x
  have hy_nn : 0 ≤ y ⬝ᵥ (S *ᵥ y) := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg y
  rcases hxy with hx | hy
  · exact add_pos_of_pos_of_nonneg (by simpa using hS.dotProduct_mulVec_pos hx) hy_nn
  · exact add_pos_of_nonneg_of_pos hx_nn (by simpa using hS.dotProduct_mulVec_pos hy)

private lemma im_star_dotProduct_map_mulVec_of_isSymm {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) (v : ι → ℂ) :
    (star v ⬝ᵥ ((S.map (algebraMap ℝ ℂ)) *ᵥ v)).im = 0 := by
  have hconj : starRingEnd ℂ (star v ⬝ᵥ ((S.map (algebraMap ℝ ℂ)) *ᵥ v)) =
      star v ⬝ᵥ ((S.map (algebraMap ℝ ℂ)) *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.coe_algebraMap,
      map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal,
      Complex.conj_conj, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hS.apply j i]
    ring
  exact Complex.conj_eq_iff_im.mp hconj

end PrivateHelpers

/-! ### 2. Closed-Loop LQR Cost Lyapunov Equation and Counterexample -/

section CostLyapunov

/-- Algebraic identity equating the closed-loop Lyapunov operator
`(A - B * R⁻¹ * Bᵀ * P)ᵀ * Z + Z * (A - B * R⁻¹ * Bᵀ * P) + (Q + Pᵀ * B * R⁻¹ * Bᵀ * P)` to
the expanded cost Lyapunov residual
`Aᵀ * Z + Z * A + Q - Pᵀ * B * R⁻¹ * Bᵀ * Z - Z * B * R⁻¹ * Bᵀ * P + Pᵀ * B * R⁻¹ * Bᵀ * P`
whenever `R` is symmetric. -/
theorem closedLoopLyapunov_eq_costLyapunov {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ)
    {R : Matrix κ κ ℝ} (hR : R.IsSymm) (P Z : Matrix ι ι ℝ) :
    (A - B * R⁻¹ * Bᵀ * P)ᵀ * Z + Z * (A - B * R⁻¹ * Bᵀ * P) +
        (Q + Pᵀ * B * R⁻¹ * Bᵀ * P) =
      Aᵀ * Z + Z * A + Q - Pᵀ * B * R⁻¹ * Bᵀ * Z - Z * B * R⁻¹ * Bᵀ * P +
        Pᵀ * B * R⁻¹ * Bᵀ * P := by
  have hRinv : (R⁻¹)ᵀ = R⁻¹ := hR.inv.eq
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hRinv, Matrix.sub_mul, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  abel

/-- The closed-loop LQR cost Lyapunov matrix
`infiniteControllabilityGramian (A - B * R⁻¹ * Bᵀ * P)ᵀ (CFC.sqrt (Q + Pᵀ * B * R⁻¹ * Bᵀ * P))`.
Under `Q.PosSemidef`, `R.PosDef`, and Hurwitz stability of `A - B * R⁻¹ * Bᵀ * P`, this is the
unique solution `Z` to the closed-loop cost Lyapunov equation and yields
`lqrCost Q R x u t₀ = x₀ ⬝ᵥ (Z *ᵥ x₀)`. -/
noncomputable def costLyapunovMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.infiniteControllabilityGramian (A - B * R⁻¹ * Bᵀ * P)ᵀ
    (CFC.sqrt (Q + Pᵀ * B * R⁻¹ * Bᵀ * P))

/-- Definitional expansion of `costLyapunovMatrix`. -/
theorem costLyapunovMatrix_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) :
    costLyapunovMatrix A B Q R P =
      Matrix.infiniteControllabilityGramian (A - B * R⁻¹ * Bᵀ * P)ᵀ
        (CFC.sqrt (Q + Pᵀ * B * R⁻¹ * Bᵀ * P)) := rfl

/-- `costLyapunovMatrix A B Q R P` is always positive semidefinite. -/
theorem posSemidef_costLyapunovMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) :
    (costLyapunovMatrix A B Q R P).PosSemidef :=
  Matrix.posSemidef_infiniteControllabilityGramian _ _

/-- Under `Q.PosSemidef`, `R.PosDef`, and Hurwitz stability of `A - B * R⁻¹ * Bᵀ * P`,
`costLyapunovMatrix A B Q R P` solves the closed-loop cost Lyapunov equation. -/
theorem costLyapunovMatrix_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hHurw : (A - B * R⁻¹ * Bᵀ * P).IsHurwitzStable) :
    Aᵀ * costLyapunovMatrix A B Q R P + costLyapunovMatrix A B Q R P * A + Q -
      Pᵀ * B * R⁻¹ * Bᵀ * costLyapunovMatrix A B Q R P -
      costLyapunovMatrix A B Q R P * B * R⁻¹ * Bᵀ * P +
      Pᵀ * B * R⁻¹ * Bᵀ * P = 0 := by
  set Acl : Matrix ι ι ℝ := A - B * R⁻¹ * Bᵀ * P
  set Qcl : Matrix ι ι ℝ := Q + Pᵀ * B * R⁻¹ * Bᵀ * P
  have hQcl_psd : Qcl.PosSemidef := posSemidef_closedLoop_stateCost P B hQ hR
  have hSS : CFC.sqrt Qcl * (CFC.sqrt Qcl)ᵀ = Qcl := hQcl_psd.sqrt_mul_transpose_sqrt
  have hlyap := hHurw.transpose.mul_infiniteControllabilityGramian_add_mul_transpose (CFC.sqrt Qcl)
  rw [Matrix.transpose_transpose, hSS, ← costLyapunovMatrix_def] at hlyap
  rw [← closedLoopLyapunov_eq_costLyapunov A B Q hR.isHermitian.isSymm P
    (costLyapunovMatrix A B Q R P)]
  change Aclᵀ * costLyapunovMatrix A B Q R P + costLyapunovMatrix A B Q R P * Acl + Qcl = 0
  rw [hlyap, neg_add_cancel]

private lemma integrableOn_and_lqrCost_eq_of_lyapunov {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {P Z : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hHurw : (A - B * R⁻¹ * Bᵀ * P).IsHurwitzStable)
    (hZ : Aᵀ * Z + Z * A + Q - Pᵀ * B * R⁻¹ * Bᵀ * Z - Z * B * R⁻¹ * Bᵀ * P +
      Pᵀ * B * R⁻¹ * Bᵀ * P = 0) :
    Z.PosSemidef ∧
      ∀ (t₀ : ℝ) (x₀ : ι → ℝ),
        IntegrableOn
          (fun t ↦ lqrStageCost Q R (closedLoopTrajectory A B R P t₀ x₀ t)
            (closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)))
          (Set.Ici t₀) ∧
        lqrCost Q R (closedLoopTrajectory A B R P t₀ x₀)
          (fun t ↦ closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)) t₀ =
          x₀ ⬝ᵥ (Z *ᵥ x₀) := by
  set Acl : Matrix ι ι ℝ := A - B * R⁻¹ * Bᵀ * P
  set Qcl : Matrix ι ι ℝ := Q + Pᵀ * B * R⁻¹ * Bᵀ * P
  have hQcl_psd : Qcl.PosSemidef := posSemidef_closedLoop_stateCost P B hQ hR
  have hSS : CFC.sqrt Qcl * (CFC.sqrt Qcl)ᵀ = Qcl := hQcl_psd.sqrt_mul_transpose_sqrt
  have hAclZ : Aclᵀ * Z + Z * Aclᵀᵀ = -(CFC.sqrt Qcl * (CFC.sqrt Qcl)ᵀ) := by
    rw [Matrix.transpose_transpose, hSS]
    have hcl := closedLoopLyapunov_eq_costLyapunov A B Q hR.isHermitian.isSymm P Z
    rw [hZ] at hcl
    exact add_eq_zero_iff_eq_neg.mp hcl
  have hZ_eq : Z = costLyapunovMatrix A B Q R P :=
    hHurw.transpose.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hAclZ
  have hZ_psd : Z.PosSemidef := hZ_eq ▸ posSemidef_costLyapunovMatrix A B Q R P
  refine ⟨hZ_psd, fun t₀ x₀ ↦ ?_⟩
  let x : ℝ → ι → ℝ := closedLoopTrajectory A B R P t₀ x₀
  let u : ℝ → κ → ℝ := fun t ↦ closedLoopFeedback B R P (x t)
  let L : ℝ → ℝ := fun t ↦ lqrStageCost Q R (x t) (u t)
  let g : ℝ → ℝ := fun t ↦ x t ⬝ᵥ (Z *ᵥ x t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-(L t)) t := fun t ↦ by
    have hd := hasDerivAt_quadForm_autonomous (Z := Z)
      (hasDerivAt_closedLoopTrajectory A B R P t₀ x₀ t)
    refine hd.congr_deriv ?_
    have hAclZ' : Aclᵀ * Z + Z * Acl = -Qcl := by
      simpa only [Matrix.transpose_transpose, hSS] using hAclZ
    have hL_eq : L t = x t ⬝ᵥ (Qcl *ᵥ x t) := lqrStageCost_closedLoop_eq B Q hR P (x t)
    change x t ⬝ᵥ ((Aclᵀ * Z + Z * Acl) *ᵥ x t) = -(L t)
    rw [hAclZ', Matrix.neg_mulVec, dotProduct_neg, hL_eq]
  have hnegL_nonpos : ∀ t : ℝ, -(L t) ≤ 0 := fun t ↦
    neg_nonpos.mpr (lqrStageCost_nonneg hQ hR.posSemidef (x t) (u t))
  have hx_lim : Filter.Tendsto x Filter.atTop (nhds 0) :=
    tendsto_closedLoopTrajectory_atTop_zero hHurw t₀ x₀
  have hg_cont : Continuous fun v : ι → ℝ ↦ v ⬝ᵥ (Z *ᵥ v) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hg_lim : Filter.Tendsto g Filter.atTop (nhds 0) := by
    simpa only [g, Function.comp_def, Matrix.mulVec_zero, dotProduct_zero] using
      (hg_cont.tendsto 0).comp hx_lim
  have hnegL_int : IntegrableOn (fun t ↦ -(L t)) (Set.Ioi t₀) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonpos' (fun t _ ↦ hg_deriv t)
      (fun t _ ↦ hnegL_nonpos t) hg_lim
  have hL_int_Ioi : IntegrableOn L (Set.Ioi t₀) := by
    simpa using hnegL_int.neg
  have hint_neg : ∫ t in Set.Ioi t₀, -(L t) = 0 - g t₀ :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonpos' (fun t _ ↦ hg_deriv t)
      (fun t _ ↦ hnegL_nonpos t) hg_lim
  have hg0 : g t₀ = x₀ ⬝ᵥ (Z *ᵥ x₀) := by simp [g, x]
  refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hL_int_Ioi, ?_⟩
  rw [lqrCost_def, MeasureTheory.integral_Ici_eq_integral_Ioi]
  rw [MeasureTheory.integral_neg, hg0, zero_sub] at hint_neg
  exact neg_inj.mp hint_neg

/-- **Existence, uniqueness, and quadratic cost representation for closed-loop LQR**: if
`Q.PosSemidef`, `R.PosDef`, and `A - B * R⁻¹ * Bᵀ * P` is Hurwitz stable, then the closed-loop cost
Lyapunov equation has a unique solution `Z`, `Z` is positive semidefinite, and the infinite-horizon
LQR cost from `x(t₀) = x₀` equals `x₀ ⬝ᵥ (Z *ᵥ x₀)`. -/
theorem existsUnique_costLyapunov_and_lqrCost_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hHurw : (A - B * R⁻¹ * Bᵀ * P).IsHurwitzStable) :
    (∃! Z : Matrix ι ι ℝ,
      Aᵀ * Z + Z * A + Q - Pᵀ * B * R⁻¹ * Bᵀ * Z - Z * B * R⁻¹ * Bᵀ * P +
        Pᵀ * B * R⁻¹ * Bᵀ * P = 0) ∧
    ∀ Z : Matrix ι ι ℝ,
      Aᵀ * Z + Z * A + Q - Pᵀ * B * R⁻¹ * Bᵀ * Z - Z * B * R⁻¹ * Bᵀ * P +
        Pᵀ * B * R⁻¹ * Bᵀ * P = 0 →
      Z.PosSemidef ∧
        ∀ (t₀ : ℝ) (x₀ : ι → ℝ),
          IntegrableOn
            (fun t ↦ lqrStageCost Q R (closedLoopTrajectory A B R P t₀ x₀ t)
              (closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)))
            (Set.Ici t₀) ∧
          lqrCost Q R (closedLoopTrajectory A B R P t₀ x₀)
            (fun t ↦ closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)) t₀ =
            x₀ ⬝ᵥ (Z *ᵥ x₀) := by
  refine ⟨⟨costLyapunovMatrix A B Q R P, costLyapunovMatrix_eq hQ hR hHurw, fun Z hZ ↦ ?_⟩,
    fun Z hZ ↦ integrableOn_and_lqrCost_eq_of_lyapunov hQ hR hHurw hZ⟩
  set Acl : Matrix ι ι ℝ := A - B * R⁻¹ * Bᵀ * P
  set Qcl : Matrix ι ι ℝ := Q + Pᵀ * B * R⁻¹ * Bᵀ * P
  have hQcl_psd : Qcl.PosSemidef := posSemidef_closedLoop_stateCost P B hQ hR
  have hSS : CFC.sqrt Qcl * (CFC.sqrt Qcl)ᵀ = Qcl := hQcl_psd.sqrt_mul_transpose_sqrt
  have hAclZ : Aclᵀ * Z + Z * Aclᵀᵀ = -(CFC.sqrt Qcl * (CFC.sqrt Qcl)ᵀ) := by
    rw [Matrix.transpose_transpose, hSS]
    have hcl := closedLoopLyapunov_eq_costLyapunov A B Q hR.isHermitian.isSymm P Z
    rw [hZ] at hcl
    exact add_eq_zero_iff_eq_neg.mp hcl
  exact hHurw.transpose.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hAclZ

/-- Under `Q.PosSemidef`, `R.PosDef`, and Hurwitz stability of `A - B * R⁻¹ * Bᵀ * P`, the
closed-loop stage cost is integrable on `[t₀, ∞)`. -/
theorem integrableOn_lqrStageCost_closedLoop {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hHurw : (A - B * R⁻¹ * Bᵀ * P).IsHurwitzStable) (t₀ : ℝ) (x₀ : ι → ℝ) :
    IntegrableOn
      (fun t ↦ lqrStageCost Q R (closedLoopTrajectory A B R P t₀ x₀ t)
        (closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)))
      (Set.Ici t₀) :=
  ((integrableOn_and_lqrCost_eq_of_lyapunov hQ hR hHurw
    (costLyapunovMatrix_eq hQ hR hHurw)).2 t₀ x₀).1

/-- Under `Q.PosSemidef`, `R.PosDef`, and Hurwitz stability of `A - B * R⁻¹ * Bᵀ * P`, the
infinite-horizon closed-loop LQR cost from `x(t₀) = x₀` equals
`x₀ ⬝ᵥ (costLyapunovMatrix A B Q R P *ᵥ x₀)`. -/
theorem lqrCost_closedLoop_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hHurw : (A - B * R⁻¹ * Bᵀ * P).IsHurwitzStable) (t₀ : ℝ) (x₀ : ι → ℝ) :
    lqrCost Q R (closedLoopTrajectory A B R P t₀ x₀)
      (fun t ↦ closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)) t₀ =
      x₀ ⬝ᵥ (costLyapunovMatrix A B Q R P *ᵥ x₀) :=
  ((integrableOn_and_lqrCost_eq_of_lyapunov hQ hR hHurw
    (costLyapunovMatrix_eq hQ hR hHurw)).2 t₀ x₀).2

/-- If `(A - B * R⁻¹ * Bᵀ * P, Q + Pᵀ * B * R⁻¹ * Bᵀ * P)` is observable in addition to
`Q.PosSemidef`, `R.PosDef`, and Hurwitz stability of `A - B * R⁻¹ * Bᵀ * P`, then
`costLyapunovMatrix A B Q R P` is strictly positive definite. -/
theorem posDef_costLyapunov_of_isObservable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hHurw : (A - B * R⁻¹ * Bᵀ * P).IsHurwitzStable)
    (hobs : Matrix.IsObservable (A - B * R⁻¹ * Bᵀ * P) (Q + Pᵀ * B * R⁻¹ * Bᵀ * P)) :
    (costLyapunovMatrix A B Q R P).PosDef := by
  set Acl : Matrix ι ι ℝ := A - B * R⁻¹ * Bᵀ * P
  set Qcl : Matrix ι ι ℝ := Q + Pᵀ * B * R⁻¹ * Bᵀ * P
  have hQcl_psd : Qcl.PosSemidef := posSemidef_closedLoop_stateCost P B hQ hR
  set S : Matrix ι ι ℝ := CFC.sqrt Qcl
  have hS_symm : S.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Qcl)).isHermitian.isSymm
  have hSTS : Sᵀ * S = Qcl := by
    rw [hS_symm.eq]
    exact CFC.sqrt_mul_sqrt_self Qcl hQcl_psd.nonneg
  have hobsS : Matrix.IsObservable Acl S := by
    rw [Matrix.isObservable_iff_forall_eq_zero] at hobs ⊢
    intro x hx
    refine hobs x fun k ↦ ?_
    rw [← hSTS, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hx k, Matrix.mulVec_zero]
  have hlyap : (-(Aclᵀ * costLyapunovMatrix A B Q R P +
      costLyapunovMatrix A B Q R P * Acl) - Sᵀ * S).PosSemidef := by
    have hZ := costLyapunovMatrix_eq hQ hR hHurw
    rw [← closedLoopLyapunov_eq_costLyapunov A B Q hR.isHermitian.isSymm P
      (costLyapunovMatrix A B Q R P)] at hZ
    change (-(Aclᵀ * costLyapunovMatrix A B Q R P +
      costLyapunovMatrix A B Q R P * Acl) - Sᵀ * S).PosSemidef
    have hzero : -(Aclᵀ * costLyapunovMatrix A B Q R P +
        costLyapunovMatrix A B Q R P * Acl) - Sᵀ * S = 0 := by
      rw [hSTS]
      have h1 : Aclᵀ * costLyapunovMatrix A B Q R P +
          costLyapunovMatrix A B Q R P * Acl + Qcl = 0 := hZ
      exact sub_eq_zero.mpr (neg_eq_iff_add_eq_zero.mpr h1)
    rw [hzero]
    exact Matrix.PosSemidef.zero
  exact Matrix.posDef_of_isHurwitzStable_of_posSemidef_lyapunov_of_isObservable
    hHurw (posSemidef_costLyapunovMatrix A B Q R P) hlyap hobsS

/-- If `Q.PosDef`, `R.PosDef`, and `A - B * R⁻¹ * Bᵀ * P` is Hurwitz stable, then
`costLyapunovMatrix A B Q R P` is strictly positive definite. -/
theorem posDef_costLyapunov_of_posDef {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    (hHurw : (A - B * R⁻¹ * Bᵀ * P).IsHurwitzStable) :
    (costLyapunovMatrix A B Q R P).PosDef := by
  have hQcl_pos : (Q + Pᵀ * B * R⁻¹ * Bᵀ * P).PosDef := by
    have hquad : Pᵀ * B * R⁻¹ * Bᵀ * P = (Bᵀ * P)ᵀ * R⁻¹ * (Bᵀ * P) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [hquad]
    exact hQ.add_posSemidef (posSemidef_transpose_mul_mul (Bᵀ * P) hR.inv.posSemidef)
  have hobs : Matrix.IsObservable (A - B * R⁻¹ * Bᵀ * P) (Q + Pᵀ * B * R⁻¹ * Bᵀ * P) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have hx0 : (Q + Pᵀ * B * R⁻¹ * Bᵀ * P) *ᵥ x = 0 := by
      simpa using hx 0
    by_contra hne
    have hpos := hQcl_pos.dotProduct_mulVec_pos hne
    rw [hx0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  exact posDef_costLyapunov_of_isObservable hQ.posSemidef hR hHurw hobs

/-- Explicit `2 × 2` single-input counterexample showing that when `Q = 0` is only positive
semidefinite (even with `(A, B)` controllable, `R.PosDef`, `P.PosDef`, and `A - B * R⁻¹ * Bᵀ * P`
Hurwitz stable), the unique cost Lyapunov matrix `Z = diagonal (0, 1 / 4)` is positive semidefinite
but fails to be positive definite, and `lqrCost` vanishes at `x₀ = ![1, 0] ≠ 0`. -/
theorem lem_cost_lti_not_posDef_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![0, -1]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 2]]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(0 : ℝ), 1 / 4]
    let x₀ : Fin 2 → ℝ := ![1, 0]
    Q.PosSemidef ∧
      R.PosDef ∧
      P.PosDef ∧
      A.IsControllable B ∧
      (A - B * R⁻¹ * Bᵀ * P).IsHurwitzStable ∧
      (Aᵀ * Z + Z * A + Q - Pᵀ * B * R⁻¹ * Bᵀ * Z - Z * B * R⁻¹ * Bᵀ * P +
        Pᵀ * B * R⁻¹ * Bᵀ * P = 0) ∧
      Z.PosSemidef ∧
      ¬ Z.PosDef ∧
      x₀ ≠ 0 ∧
      ∀ t₀ : ℝ,
        lqrCost Q R (closedLoopTrajectory A B R P t₀ x₀)
          (fun t ↦ closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)) t₀ = 0 := by
  intro A B Q R P Z x₀
  have hQ : Q.PosSemidef := Matrix.PosSemidef.zero
  have hR : R.PosDef := Matrix.PosDef.one
  have hP : P.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext i j
      rw [Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> simp [P]
    · have hquad : star v ⬝ᵥ (P *ᵥ v) = (v 0 - v 1) ^ 2 + v 1 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, P]
        ring
      rw [hquad]
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hv
        ext i
        fin_cases i
        · exact h.1
        · exact h.2
      rcases hne with h0 | h1
      · by_cases h01 : v 0 - v 1 = 0
        · have hv1 : v 1 ≠ 0 := fun h ↦ h0 (by linarith)
          positivity
        · positivity
      · positivity
  have hCtrl : A.IsControllable B := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro v
    have hm0 : (A ^ 0 * B) *ᵥ ![1] ∈ Matrix.reachableSubmodule A B :=
      Matrix.pow_mul_mulVec_mem_reachableSubmodule A B 0 ![1]
    have hm1 : (A ^ 1 * B) *ᵥ ![1] ∈ Matrix.reachableSubmodule A B :=
      Matrix.pow_mul_mulVec_mem_reachableSubmodule A B 1 ![1]
    have hdecomp : v = v 0 • ((A ^ 0 * B) *ᵥ ![1]) + (v 0 - v 1) • ((A ^ 1 * B) *ᵥ ![1]) := by
      ext i
      fin_cases i <;> simp [A, B]
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hm0) (Submodule.smul_mem _ _ hm1)
  have hRinv : R⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one (1 : Matrix (Fin 1) (Fin 1) ℝ))
  have hAcl_eq : A - B * R⁻¹ * Bᵀ * P = Matrix.diagonal ![(-1 : ℝ), -2] := by
    ext i j
    simp only [hRinv, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_one, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A, B, P]; norm_num
  have hHurw : (A - B * R⁻¹ * Bᵀ * P).IsHurwitzStable := by
    rw [hAcl_eq, Matrix.isHurwitzStable_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hZ_eq : Aᵀ * Z + Z * A + Q - Pᵀ * B * R⁻¹ * Bᵀ * Z - Z * B * R⁻¹ * Bᵀ * P +
      Pᵀ * B * R⁻¹ * Bᵀ * P = 0 := by
    rw [← closedLoopLyapunov_eq_costLyapunov A B Q hR.isHermitian.isSymm P Z, hAcl_eq]
    ext i j
    simp only [hRinv, Q, Matrix.mul_one, zero_add, Matrix.diagonal_transpose,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Fin.sum_univ_one, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [B, P, Z]; norm_num
  have hZ_psd : Z.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hZ_not_pd : ¬ Z.PosDef := by
    intro hpos
    have h0 : 0 < Z 0 0 := hpos.diag_pos
    norm_num [Z] at h0
  have hx₀_ne : x₀ ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [x₀] at h0
  refine ⟨hQ, hR, hP, hCtrl, hHurw, hZ_eq, hZ_psd, hZ_not_pd, hx₀_ne, fun t₀ ↦ ?_⟩
  have hcost := ((existsUnique_costLyapunov_and_lqrCost_eq hQ hR hHurw).2 Z hZ_eq).2 t₀ x₀
  rw [hcost.2]
  simp [Z, x₀, Matrix.mulVec, dotProduct]

end CostLyapunov

/-! ### 3. Quantification of Suboptimality (Theorem 3 and Ball Bound) -/

section SuboptimalLQRTheorem

/-- The `3 × 3` block LMI matrix
`[[Aᵀ P_under + P_underᵀ A - Q + W, (1 + Yᵀ A)ᵀ, P_underᵀ B], [1 + Yᵀ A, X, 0], [Bᵀ P_under, 0, R]]`
for suboptimal LQR synthesis. -/
def suboptimalLMIBlock {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (X Y P_under W : Matrix ι ι ℝ) : Matrix ((ι ⊕ ι) ⊕ κ) ((ι ⊕ ι) ⊕ κ) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (Aᵀ * P_under + P_underᵀ * A - Q + W) (1 + Yᵀ * A)ᵀ (1 + Yᵀ * A) X)
    (Matrix.fromRows (P_underᵀ * B) 0)
    (Matrix.fromCols (Bᵀ * P_under) 0)
    R

/-- Definitional expansion of `suboptimalLMIBlock`. -/
theorem suboptimalLMIBlock_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (X Y P_under W : Matrix ι ι ℝ) :
    suboptimalLMIBlock A B Q R X Y P_under W =
      Matrix.fromBlocks
        (Matrix.fromBlocks (Aᵀ * P_under + P_underᵀ * A - Q + W) (1 + Yᵀ * A)ᵀ (1 + Yᵀ * A) X)
        (Matrix.fromRows (P_underᵀ * B) 0)
        (Matrix.fromCols (Bᵀ * P_under) 0)
        R := rfl

/-- Top-left block projection of `suboptimalLMIBlock`. -/
@[simp, grind =]
theorem suboptimalLMIBlock_toBlocks₁₁ {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (X Y P_under W : Matrix ι ι ℝ) :
    (suboptimalLMIBlock A B Q R X Y P_under W).toBlocks₁₁ =
      Matrix.fromBlocks (Aᵀ * P_under + P_underᵀ * A - Q + W) (1 + Yᵀ * A)ᵀ (1 + Yᵀ * A) X :=
  rfl

/-- Top-right block projection of `suboptimalLMIBlock`. -/
@[simp, grind =]
theorem suboptimalLMIBlock_toBlocks₁₂ {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (X Y P_under W : Matrix ι ι ℝ) :
    (suboptimalLMIBlock A B Q R X Y P_under W).toBlocks₁₂ =
      Matrix.fromRows (P_underᵀ * B) 0 := rfl

/-- Bottom-left block projection of `suboptimalLMIBlock`. -/
@[simp, grind =]
theorem suboptimalLMIBlock_toBlocks₂₁ {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (X Y P_under W : Matrix ι ι ℝ) :
    (suboptimalLMIBlock A B Q R X Y P_under W).toBlocks₂₁ =
      Matrix.fromCols (Bᵀ * P_under) 0 := rfl

/-- Bottom-right block projection of `suboptimalLMIBlock`. -/
@[simp, grind =]
theorem suboptimalLMIBlock_toBlocks₂₂ {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (X Y P_under W : Matrix ι ι ℝ) :
    (suboptimalLMIBlock A B Q R X Y P_under W).toBlocks₂₂ = R := rfl

/-- The explicit state-dependent suboptimality cost bound
`(P - P_under + P_hat).trace * (x₀ ⬝ᵥ x₀)`. -/
def suboptimalCostBound {ι : Type*} [Fintype ι]
    (P P_under P_hat : Matrix ι ι ℝ) (x₀ : ι → ℝ) : ℝ :=
  (P - P_under + P_hat).trace * (x₀ ⬝ᵥ x₀)

/-- Definitional expansion of `suboptimalCostBound`. -/
theorem suboptimalCostBound_def {ι : Type*} [Fintype ι]
    (P P_under P_hat : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    suboptimalCostBound P P_under P_hat x₀ =
      (P - P_under + P_hat).trace * (x₀ ⬝ᵥ x₀) := rfl

/-- Evaluation of `suboptimalCostBound`. -/
@[simp, grind =]
theorem suboptimalCostBound_apply {ι : Type*} [Fintype ι]
    (P P_under P_hat : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    suboptimalCostBound P P_under P_hat x₀ =
      (P - P_under + P_hat).trace * (x₀ ⬝ᵥ x₀) := rfl

/-- Nested Schur complement reduction of `suboptimalLMIBlock`: when `R.PosDef` and `X.PosDef`,
positive definiteness of `suboptimalLMIBlock A B Q R X Y P_under W` implies positive definiteness of
`Aᵀ * P_under + P_underᵀ * A - Q + W - P_underᵀ * B * R⁻¹ * Bᵀ * P_under -
(1 + Yᵀ * A)ᵀ * X⁻¹ * (1 + Yᵀ * A)`. -/
theorem suboptimalLMIBlock_schur_posDef {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {X Y P_under W : Matrix ι ι ℝ}
    (hR : R.PosDef) (hX : X.PosDef)
    (hLMI : (suboptimalLMIBlock A B Q R X Y P_under W).PosDef) :
    (Aᵀ * P_under + P_underᵀ * A - Q + W - P_underᵀ * B * R⁻¹ * Bᵀ * P_under -
      (1 + Yᵀ * A)ᵀ * X⁻¹ * (1 + Yᵀ * A)).PosDef := by
  set M₁₁ : Matrix ι ι ℝ := Aᵀ * P_under + P_underᵀ * A - Q + W
  set M₁₂ : Matrix ι ι ℝ := (1 + Yᵀ * A)ᵀ
  set M₂₁ : Matrix ι ι ℝ := 1 + Yᵀ * A
  set N₁₁ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks M₁₁ M₁₂ M₂₁ X
  set N₁₂ : Matrix (ι ⊕ ι) κ ℝ := Matrix.fromRows (P_underᵀ * B) 0
  have hN₁₂H : N₁₂ᴴ = Matrix.fromCols (Bᵀ * P_under) 0 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [N₁₂]
    rw [Matrix.transpose_fromRows, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero]
  have hblk : suboptimalLMIBlock A B Q R X Y P_under W = Matrix.fromBlocks N₁₁ N₁₂ N₁₂ᴴ R := by
    rw [suboptimalLMIBlock_def, hN₁₂H]
  rw [hblk, posDef_fromBlocks₂₂ hR] at hLMI
  have hprod : N₁₂ * R⁻¹ * N₁₂ᴴ =
      Matrix.fromBlocks (P_underᵀ * B * R⁻¹ * Bᵀ * P_under) 0 0 0 := by
    rw [hN₁₂H]
    dsimp only [N₁₂]
    rw [Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
    simp [Matrix.mul_assoc]
  have hsub : N₁₁ - N₁₂ * R⁻¹ * N₁₂ᴴ =
      Matrix.fromBlocks (M₁₁ - P_underᵀ * B * R⁻¹ * Bᵀ * P_under) M₁₂ M₂₁ X := by
    rw [hprod]
    ext (i | i) (j | j) <;> simp [N₁₁]
  have hM₁₂H : M₁₂ᴴ = M₂₁ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [M₁₂, M₂₁]
    rw [Matrix.transpose_transpose]
  rw [hsub, ← hM₁₂H, posDef_fromBlocks₂₂ hX] at hLMI
  simpa only [M₁₁, hM₁₂H] using hLMI

/-- Closed-loop Hurwitz stability part of suboptimal LQR synthesis: if `R.PosDef`, `X.PosDef`, and
`-((X * Aᵀ + A * X) - Yᵀ * B * R⁻¹ * Bᵀ - B * R⁻¹ * Bᵀ * Y).PosDef`, then
`A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)` is Hurwitz stable. -/
theorem quantification_of_suboptimality_hurwitz {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {R : Matrix κ κ ℝ} {X Y : Matrix ι ι ℝ}
    (hR : R.PosDef) (hX : X.PosDef)
    (hStab : (-((X * Aᵀ + A * X) - Yᵀ * B * R⁻¹ * Bᵀ - B * R⁻¹ * Bᵀ * Y)).PosDef) :
    (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)).IsHurwitzStable :=
  isHurwitzStable_closedLoop_of_lmi hR hX hStab

/-- Trace inequality for suboptimal LQR quantification: under the LMI hypotheses of suboptimal LQR
synthesis with symmetric closed-loop matrix `Acl = A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)`, the unique cost
Lyapunov matrix `Z = costLyapunovMatrix A B Q R (Y * X⁻¹)` satisfies
`Z.trace < (Y * X⁻¹ - P_under + P_hat).trace`. -/
theorem trace_costLyapunov_lt_of_lmi {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {X Y P_under W P_hat : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hX : X.PosDef) (hW : W.PosDef)
    (hStab : (-((X * Aᵀ + A * X) - Yᵀ * B * R⁻¹ * Bᵀ - B * R⁻¹ * Bᵀ * Y)).PosDef)
    (hLMI : (suboptimalLMIBlock A B Q R X Y P_under W).PosDef)
    (hSymm : (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)).IsSymm)
    (hPh : (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)) * P_hat +
      P_hatᵀ * (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)) + W = 0) :
    (costLyapunovMatrix A B Q R (Y * X⁻¹)).trace < (Y * X⁻¹ - P_under + P_hat).trace := by
  set P : Matrix ι ι ℝ := Y * X⁻¹
  set Acl : Matrix ι ι ℝ := A - B * R⁻¹ * Bᵀ * P
  set Z : Matrix ι ι ℝ := costLyapunovMatrix A B Q R P
  have hHurw : Acl.IsHurwitzStable := quantification_of_suboptimality_hurwitz hR hX hStab
  have hZ_eq : Aᵀ * Z + Z * A + Q - Pᵀ * B * R⁻¹ * Bᵀ * Z - Z * B * R⁻¹ * Bᵀ * P +
      Pᵀ * B * R⁻¹ * Bᵀ * P = 0 := costLyapunovMatrix_eq hQ hR hHurw
  have hZ_symm : Z.IsSymm := (posSemidef_costLyapunovMatrix A B Q R P).isHermitian.isSymm
  have hS₁ := suboptimalLMIBlock_schur_posDef hR hX hLMI
  have hXinv_T : (X⁻¹)ᵀ = X⁻¹ := hX.inv.isHermitian.isSymm.eq
  have hRinv_T : (R⁻¹)ᵀ = R⁻¹ := hR.inv.isHermitian.isSymm.eq
  have hquadX : (1 + Yᵀ * A)ᵀ * X⁻¹ * (1 + Yᵀ * A) =
      X⁻¹ + Pᵀ * A + Aᵀ * P + (Yᵀ * A)ᵀ * X⁻¹ * (Yᵀ * A) := by
    dsimp only [P]
    simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, hXinv_T, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hquadB : (Bᵀ * (P - P_under))ᵀ * R⁻¹ * (Bᵀ * (P - P_under)) =
      Pᵀ * B * R⁻¹ * Bᵀ * P - Pᵀ * B * R⁻¹ * Bᵀ * P_under -
        P_underᵀ * B * R⁻¹ * Bᵀ * P + P_underᵀ * B * R⁻¹ * Bᵀ * P_under := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sub,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hT₂ : ((Yᵀ * A)ᵀ * X⁻¹ * (Yᵀ * A)).PosSemidef :=
    posSemidef_transpose_mul_mul (Yᵀ * A) hX.inv.posSemidef
  have hT₃ : ((Bᵀ * (P - P_under))ᵀ * R⁻¹ * (Bᵀ * (P - P_under))).PosSemidef :=
    posSemidef_transpose_mul_mul (Bᵀ * (P - P_under)) hR.inv.posSemidef
  have hLSI_sub : (-((Acl * (P - P_under - Z) + (P - P_under - Z)ᵀ * Acl) - W)).PosDef := by
    have heq : -((Acl * (P - P_under - Z) + (P - P_under - Z)ᵀ * Acl) - W) =
        (Aᵀ * P_under + P_underᵀ * A - Q + W - P_underᵀ * B * R⁻¹ * Bᵀ * P_under -
          (1 + Yᵀ * A)ᵀ * X⁻¹ * (1 + Yᵀ * A)) +
        X⁻¹ + (Yᵀ * A)ᵀ * X⁻¹ * (Yᵀ * A) +
        (Bᵀ * (P - P_under))ᵀ * R⁻¹ * (Bᵀ * (P - P_under)) := by
      have hAclT : Acl = Aᵀ - Pᵀ * B * R⁻¹ * Bᵀ := by
        calc
          Acl = Aclᵀ := hSymm.eq.symm
          _ = Aᵀ - Pᵀ * B * R⁻¹ * Bᵀ := by
            simp only [Acl, Matrix.transpose_sub, Matrix.transpose_mul,
              Matrix.transpose_transpose, hRinv_T, Matrix.mul_assoc]
      have h1 : Acl * (P - P_under - Z) =
          Aᵀ * P - Aᵀ * P_under - Aᵀ * Z - Pᵀ * B * R⁻¹ * Bᵀ * P +
            Pᵀ * B * R⁻¹ * Bᵀ * P_under + Pᵀ * B * R⁻¹ * Bᵀ * Z := by
        nth_rw 1 [hAclT]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
      have h2 : (P - P_under - Z)ᵀ * Acl =
          Pᵀ * A - P_underᵀ * A - Z * A - Pᵀ * B * R⁻¹ * Bᵀ * P +
            P_underᵀ * B * R⁻¹ * Bᵀ * P + Z * B * R⁻¹ * Bᵀ * P := by
        simp only [Acl, Matrix.transpose_sub, hZ_symm.eq, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_assoc]
        abel
      have hZ_sub : Aᵀ * Z + Z * A - Pᵀ * B * R⁻¹ * Bᵀ * Z - Z * B * R⁻¹ * Bᵀ * P =
          -(Q + Pᵀ * B * R⁻¹ * Bᵀ * P) := by
        refine eq_neg_of_add_eq_zero_left ?_
        convert hZ_eq using 1
        abel
      calc
        -((Acl * (P - P_under - Z) + (P - P_under - Z)ᵀ * Acl) - W)
            = (Aᵀ * P_under + P_underᵀ * A + W - Pᵀ * A - Aᵀ * P +
                2 • (Pᵀ * B * R⁻¹ * Bᵀ * P) - Pᵀ * B * R⁻¹ * Bᵀ * P_under -
                P_underᵀ * B * R⁻¹ * Bᵀ * P) +
              (Aᵀ * Z + Z * A - Pᵀ * B * R⁻¹ * Bᵀ * Z - Z * B * R⁻¹ * Bᵀ * P) := by
                rw [h1, h2]
                abel
        _ = (Aᵀ * P_under + P_underᵀ * A + W - Pᵀ * A - Aᵀ * P +
                2 • (Pᵀ * B * R⁻¹ * Bᵀ * P) - Pᵀ * B * R⁻¹ * Bᵀ * P_under -
                P_underᵀ * B * R⁻¹ * Bᵀ * P) + -(Q + Pᵀ * B * R⁻¹ * Bᵀ * P) := by
                rw [hZ_sub]
        _ = (Aᵀ * P_under + P_underᵀ * A - Q + W - P_underᵀ * B * R⁻¹ * Bᵀ * P_under -
                (1 + Yᵀ * A)ᵀ * X⁻¹ * (1 + Yᵀ * A)) +
              X⁻¹ + (Yᵀ * A)ᵀ * X⁻¹ * (Yᵀ * A) +
              (Bᵀ * (P - P_under))ᵀ * R⁻¹ * (Bᵀ * (P - P_under)) := by
                rw [hquadX, hquadB]
                abel
    rw [heq]
    exact ((hS₁.add hX.inv).add_posSemidef hT₂).add_posSemidef hT₃
  have hnegAcl : (-Acl).PosDef := posDef_neg_of_isSymm_of_isHurwitzStable hSymm hHurw
  have htr_pos : 0 < ((P - P_under - Z) + P_hat).trace :=
    trace_pos_add_of_lsi_sub hnegAcl hW hLSI_sub hPh
  have htr_eq : ((P - P_under - Z) + P_hat).trace = (P - P_under + P_hat).trace - Z.trace := by
    simp only [Matrix.trace_add, Matrix.trace_sub]
    ring
  linarith

/-- Non-strict suboptimality cost bound for all initial states `x₀ : ι → ℝ` (including `x₀ = 0`):
under the LMI hypotheses of suboptimal LQR synthesis, the closed-loop trajectory converges to `0`,
the stage cost is integrable on `[t₀, ∞)`, and
`lqrCost Q R x u t₀ ≤ suboptimalCostBound (Y * X⁻¹) P_under P_hat x₀`. -/
theorem quantification_of_suboptimality_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {X Y P_under W P_hat : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hX : X.PosDef) (hW : W.PosDef)
    (hStab : (-((X * Aᵀ + A * X) - Yᵀ * B * R⁻¹ * Bᵀ - B * R⁻¹ * Bᵀ * Y)).PosDef)
    (hLMI : (suboptimalLMIBlock A B Q R X Y P_under W).PosDef)
    (hSymm : (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)).IsSymm)
    (hPh : (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)) * P_hat +
      P_hatᵀ * (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)) + W = 0)
    (t₀ : ℝ) (x₀ : ι → ℝ) :
    Filter.Tendsto (closedLoopTrajectory A B R (Y * X⁻¹) t₀ x₀) Filter.atTop (nhds 0) ∧
      IntegrableOn
        (fun t ↦ lqrStageCost Q R (closedLoopTrajectory A B R (Y * X⁻¹) t₀ x₀ t)
          (closedLoopFeedback B R (Y * X⁻¹)
            (closedLoopTrajectory A B R (Y * X⁻¹) t₀ x₀ t)))
        (Set.Ici t₀) ∧
      lqrCost Q R (closedLoopTrajectory A B R (Y * X⁻¹) t₀ x₀)
        (fun t ↦ closedLoopFeedback B R (Y * X⁻¹)
          (closedLoopTrajectory A B R (Y * X⁻¹) t₀ x₀ t)) t₀ ≤
        suboptimalCostBound (Y * X⁻¹) P_under P_hat x₀ := by
  set P : Matrix ι ι ℝ := Y * X⁻¹
  set Z : Matrix ι ι ℝ := costLyapunovMatrix A B Q R P
  have hHurw : (A - B * R⁻¹ * Bᵀ * P).IsHurwitzStable :=
    quantification_of_suboptimality_hurwitz hR hX hStab
  refine ⟨tendsto_closedLoopTrajectory_atTop_zero hHurw t₀ x₀,
    integrableOn_lqrStageCost_closedLoop hQ hR hHurw t₀ x₀, ?_⟩
  rw [lqrCost_closedLoop_eq hQ hR hHurw t₀ x₀, suboptimalCostBound_apply]
  have hquad_le : x₀ ⬝ᵥ (Z *ᵥ x₀) ≤ Z.trace * (x₀ ⬝ᵥ x₀) :=
    dotProduct_mulVec_le_trace_mul (posSemidef_costLyapunovMatrix A B Q R P) x₀
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [dotProduct]
  · have htr_lt : Z.trace < (P - P_under + P_hat).trace :=
      trace_costLyapunov_lt_of_lmi hQ hR hX hW hStab hLMI hSymm hPh
    have hmul : Z.trace * (x₀ ⬝ᵥ x₀) ≤ (P - P_under + P_hat).trace * (x₀ ⬝ᵥ x₀) :=
      mul_le_mul_of_nonneg_right htr_lt.le (dotProduct_self_nonneg x₀)
    exact hquad_le.trans hmul

/-- **Quantification of suboptimality (strict `γ`-suboptimality for nonzero initial states)**:
if `Q.PosSemidef`, `R.PosDef`, `X.PosDef`, `W.PosDef`, `(X, Y)` satisfies the stabilization LMI,
`(X, Y, P_under, W)` satisfies `suboptimalLMIBlock`, the closed-loop matrix
`Acl = A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)` is symmetric, and `P_hat` solves
`Acl * P_hat + P_hatᵀ * Acl + W = 0`, then for every nonzero initial state `x₀ ≠ 0`, the
state-feedback control law with `P = Y * X⁻¹` is `γ`-suboptimal with
`γ = suboptimalCostBound (Y * X⁻¹) P_under P_hat x₀`. -/
theorem quantification_of_suboptimality {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {X Y P_under W P_hat : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hX : X.PosDef) (hW : W.PosDef)
    (hStab : (-((X * Aᵀ + A * X) - Yᵀ * B * R⁻¹ * Bᵀ - B * R⁻¹ * Bᵀ * Y)).PosDef)
    (hLMI : (suboptimalLMIBlock A B Q R X Y P_under W).PosDef)
    (hSymm : (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)).IsSymm)
    (hPh : (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)) * P_hat +
      P_hatᵀ * (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)) + W = 0)
    (t₀ : ℝ) {x₀ : ι → ℝ} (hx₀ : x₀ ≠ 0) :
    IsGammaSuboptimalLQR A B Q R t₀ x₀ (Y * X⁻¹)
      (suboptimalCostBound (Y * X⁻¹) P_under P_hat x₀) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : ι, x₀ i ≠ 0 := Function.ne_iff.mp hx₀
  have _ : Nonempty ι := ⟨i₀⟩
  set P : Matrix ι ι ℝ := Y * X⁻¹
  set Z : Matrix ι ι ℝ := costLyapunovMatrix A B Q R P
  have hHurw : (A - B * R⁻¹ * Bᵀ * P).IsHurwitzStable :=
    quantification_of_suboptimality_hurwitz hR hX hStab
  have hx₀_pos : 0 < x₀ ⬝ᵥ x₀ := by
    have hterm : 0 < x₀ i₀ * x₀ i₀ := mul_self_pos.mpr hi₀
    have hle : x₀ i₀ * x₀ i₀ ≤ ∑ i : ι, x₀ i * x₀ i :=
      Finset.single_le_sum (f := fun i : ι ↦ x₀ i * x₀ i)
        (fun i _ ↦ mul_self_nonneg (x₀ i)) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le hterm hle
  have htr_lt : Z.trace < (P - P_under + P_hat).trace :=
    trace_costLyapunov_lt_of_lmi hQ hR hX hW hStab hLMI hSymm hPh
  have hZ_psd : Z.PosSemidef := posSemidef_costLyapunovMatrix A B Q R P
  have hquad_nn : 0 ≤ x₀ ⬝ᵥ (Z *ᵥ x₀) := by
    simpa only [star_trivial] using hZ_psd.dotProduct_mulVec_nonneg x₀
  have hquad_lt : x₀ ⬝ᵥ (Z *ᵥ x₀) < suboptimalCostBound P P_under P_hat x₀ := by
    rw [suboptimalCostBound_apply]
    exact lt_of_le_of_lt (dotProduct_mulVec_le_trace_mul hZ_psd x₀)
      (mul_lt_mul_of_pos_right htr_lt hx₀_pos)
  refine ⟨lt_of_le_of_lt hquad_nn hquad_lt,
    tendsto_closedLoopTrajectory_atTop_zero hHurw t₀ x₀,
    integrableOn_lqrStageCost_closedLoop hQ hR hHurw t₀ x₀, ?_⟩
  rw [lqrCost_closedLoop_eq hQ hR hHurw t₀ x₀]
  exact hquad_lt

/-- **Uniform ball suboptimality bound**: under the LMI hypotheses of suboptimal LQR synthesis on a
nonempty finite index type `ι`, for any `α > 0` and any initial state `x₀` in the open Euclidean
ball `x₀ ⬝ᵥ x₀ < α`, the state-feedback control law with `P = Y * X⁻¹` is `γ`-suboptimal with
uniform upper bound `γ = α * (Y * X⁻¹ - P_under + P_hat).trace`. -/
theorem suboptimalLQR_ball_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {X Y P_under W P_hat : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hX : X.PosDef) (hW : W.PosDef)
    (hStab : (-((X * Aᵀ + A * X) - Yᵀ * B * R⁻¹ * Bᵀ - B * R⁻¹ * Bᵀ * Y)).PosDef)
    (hLMI : (suboptimalLMIBlock A B Q R X Y P_under W).PosDef)
    (hSymm : (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)).IsSymm)
    (hPh : (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)) * P_hat +
      P_hatᵀ * (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)) + W = 0)
    {α : ℝ} (hα : 0 < α) (t₀ : ℝ) {x₀ : ι → ℝ} (hx₀ : x₀ ⬝ᵥ x₀ < α) :
    IsGammaSuboptimalLQR A B Q R t₀ x₀ (Y * X⁻¹)
      (α * (Y * X⁻¹ - P_under + P_hat).trace) := by
  set P : Matrix ι ι ℝ := Y * X⁻¹
  set Z : Matrix ι ι ℝ := costLyapunovMatrix A B Q R P
  have hHurw : (A - B * R⁻¹ * Bᵀ * P).IsHurwitzStable :=
    quantification_of_suboptimality_hurwitz hR hX hStab
  have hZ_psd : Z.PosSemidef := posSemidef_costLyapunovMatrix A B Q R P
  have htr_lt : Z.trace < (P - P_under + P_hat).trace :=
    trace_costLyapunov_lt_of_lmi hQ hR hX hW hStab hLMI hSymm hPh
  have htr_pos : 0 < (P - P_under + P_hat).trace :=
    lt_of_le_of_lt hZ_psd.trace_nonneg htr_lt
  have hcost_lt : x₀ ⬝ᵥ (Z *ᵥ x₀) < α * (P - P_under + P_hat).trace := by
    calc
      x₀ ⬝ᵥ (Z *ᵥ x₀) ≤ Z.trace * (x₀ ⬝ᵥ x₀) := dotProduct_mulVec_le_trace_mul hZ_psd x₀
      _ ≤ (P - P_under + P_hat).trace * (x₀ ⬝ᵥ x₀) :=
          mul_le_mul_of_nonneg_right htr_lt.le (dotProduct_self_nonneg x₀)
      _ < (P - P_under + P_hat).trace * α := mul_lt_mul_of_pos_left hx₀ htr_pos
      _ = α * (P - P_under + P_hat).trace := mul_comm _ _
  refine ⟨mul_pos hα htr_pos,
    tendsto_closedLoopTrajectory_atTop_zero hHurw t₀ x₀,
    integrableOn_lqrStageCost_closedLoop hQ hR hHurw t₀ x₀, ?_⟩
  rw [lqrCost_closedLoop_eq hQ hR hHurw t₀ x₀]
  exact hcost_lt

end SuboptimalLQRTheorem

/-! ### 4. Real-Spectrum and Symmetry LMI Analysis -/

section RealSpectrumLMI

/-- The symmetric `2 × 2` block matrix `fromBlocks 0 M Mᵀ 0` associated with the real-spectrum
commutator LMI. -/
def realSpectrumLMIBlock {ι : Type*} (M : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 0 M Mᵀ 0

/-- Definitional expansion of `realSpectrumLMIBlock`. -/
theorem realSpectrumLMIBlock_def {ι : Type*} (M : Matrix ι ι ℝ) :
    realSpectrumLMIBlock M = Matrix.fromBlocks 0 M Mᵀ 0 := rfl

/-- Top-left block projection of `realSpectrumLMIBlock`. -/
@[simp, grind =]
theorem realSpectrumLMIBlock_toBlocks₁₁ {ι : Type*} (M : Matrix ι ι ℝ) :
    (realSpectrumLMIBlock M).toBlocks₁₁ = 0 := rfl

/-- Top-right block projection of `realSpectrumLMIBlock`. -/
@[simp, grind =]
theorem realSpectrumLMIBlock_toBlocks₁₂ {ι : Type*} (M : Matrix ι ι ℝ) :
    (realSpectrumLMIBlock M).toBlocks₁₂ = M := rfl

/-- Bottom-left block projection of `realSpectrumLMIBlock`. -/
@[simp, grind =]
theorem realSpectrumLMIBlock_toBlocks₂₁ {ι : Type*} (M : Matrix ι ι ℝ) :
    (realSpectrumLMIBlock M).toBlocks₂₁ = Mᵀ := rfl

/-- Bottom-right block projection of `realSpectrumLMIBlock`. -/
@[simp, grind =]
theorem realSpectrumLMIBlock_toBlocks₂₂ {ι : Type*} (M : Matrix ι ι ℝ) :
    (realSpectrumLMIBlock M).toBlocks₂₂ = 0 := rfl

/-- `realSpectrumLMIBlock M` is always symmetric. -/
theorem isSymm_realSpectrumLMIBlock {ι : Type*} (M : Matrix ι ι ℝ) :
    (realSpectrumLMIBlock M).IsSymm := by
  rw [realSpectrumLMIBlock_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_transpose]

/-- On any nonempty index type `ι`, `-realSpectrumLMIBlock M` is never strictly positive definite
because its diagonal blocks vanish identically. -/
theorem not_posDef_neg_realSpectrumLMIBlock {ι : Type*} [Nonempty ι]
    (M : Matrix ι ι ℝ) :
    ¬ (-realSpectrumLMIBlock M).PosDef := by
  intro h
  have hdiag : 0 < (-realSpectrumLMIBlock M) (Sum.inl (Classical.arbitrary ι))
      (Sum.inl (Classical.arbitrary ι)) := h.diag_pos
  simp [realSpectrumLMIBlock_def] at hdiag

/-- The non-strict LMI `(-realSpectrumLMIBlock M).PosSemidef` holds if and only if `M = 0`. -/
theorem posSemidef_neg_realSpectrumLMIBlock_iff {ι : Type*} [Finite ι]
    (M : Matrix ι ι ℝ) :
    (-realSpectrumLMIBlock M).PosSemidef ↔ M = 0 := by
  let _ := Fintype.ofFinite ι
  classical
  constructor
  · intro h
    ext i j
    set u : ι → ℝ := Pi.single i (M i j)
    set v : ι → ℝ := Pi.single j 1
    have hquad := h.dotProduct_mulVec_nonneg (Sum.elim u v)
    rw [star_trivial, realSpectrumLMIBlock_def, Matrix.fromBlocks_neg, neg_zero,
      Matrix.fromBlocks_mulVec, Matrix.dotProduct_block] at hquad
    simp only [Matrix.zero_mulVec, zero_add, add_zero, Matrix.neg_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr] at hquad
    have h1 : u ⬝ᵥ -(M *ᵥ v) = -(M i j * M i j) := by
      simp [u, v, dotProduct, Pi.single_apply]
    have h2 : v ⬝ᵥ -(Mᵀ *ᵥ u) = -(M i j * M i j) := by
      simp [u, v, dotProduct, Pi.single_apply, mul_comm]
    rw [h1, h2] at hquad
    have hsq : M i j * M i j = 0 := le_antisymm (by linarith) (mul_self_nonneg (M i j))
    exact mul_self_eq_zero.mp hsq
  · rintro rfl
    rw [realSpectrumLMIBlock_def, Matrix.transpose_zero, Matrix.fromBlocks_zero, neg_zero]
    exact Matrix.PosSemidef.zero

/-- Exact commutator identity for the closed-loop matrix `Acl = A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)`:
`Acl * X - X * Aclᵀ = A * X - X * Aᵀ - B * R⁻¹ * Bᵀ * Y + Yᵀ * B * R⁻¹ * Bᵀ` whenever `R` is
symmetric and `X` is positive definite. -/
theorem closedLoop_mul_sub_mul_transpose_closedLoop {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {R : Matrix κ κ ℝ} (hR : R.IsSymm) {X : Matrix ι ι ℝ} (hX : X.PosDef)
    (Y : Matrix ι ι ℝ) :
    (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)) * X - X * (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹))ᵀ =
      A * X - X * Aᵀ - B * R⁻¹ * Bᵀ * Y + Yᵀ * B * R⁻¹ * Bᵀ := by
  have hX_det : IsUnit X.det := IsUnit.mk0 X.det hX.det_pos.ne'
  have hXinv_mul : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hX_det
  have hmul_Xinv : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hX_det
  have hXinv_T : (X⁻¹)ᵀ = X⁻¹ := hX.inv.isHermitian.isSymm.eq
  have hRinv_T : (R⁻¹)ᵀ = R⁻¹ := hR.inv.eq
  have hL : (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)) * X = A * X - B * R⁻¹ * Bᵀ * Y := by
    rw [Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    rw [hXinv_mul, Matrix.mul_one]
  have hR' : X * (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹))ᵀ = X * Aᵀ - Yᵀ * B * R⁻¹ * Bᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hXinv_T, hRinv_T, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X X⁻¹, hmul_Xinv, Matrix.one_mul]
  rw [hL, hR']
  abel

/-- Under `R.IsSymm` and `X.PosDef`, the `X`-weighted closed-loop product
`(A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)) * X` is symmetric if and only if
`A * X - X * Aᵀ - B * R⁻¹ * Bᵀ * Y + Yᵀ * B * R⁻¹ * Bᵀ = 0`. -/
theorem isSymm_closedLoop_mul_iff_commutator_eq_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {R : Matrix κ κ ℝ} (hR : R.IsSymm) {X : Matrix ι ι ℝ} (hX : X.PosDef)
    (Y : Matrix ι ι ℝ) :
    ((A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)) * X).IsSymm ↔
      A * X - X * Aᵀ - B * R⁻¹ * Bᵀ * Y + Yᵀ * B * R⁻¹ * Bᵀ = 0 := by
  rw [← closedLoop_mul_sub_mul_transpose_closedLoop A B hR hX Y, Matrix.IsSymm,
    Matrix.transpose_mul, hX.isHermitian.isSymm.eq, sub_eq_zero, eq_comm]

/-- Under `R.IsSymm` and `X.PosDef`, symmetry of `(A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)) * X` is
equivalent to the non-strict LMI
`(-realSpectrumLMIBlock (A * X - X * Aᵀ - B * R⁻¹ * Bᵀ * Y + Yᵀ * B * R⁻¹ * Bᵀ)).PosSemidef`. -/
theorem isSymm_closedLoop_mul_iff_nonpos_realSpectrumLMIBlock {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {R : Matrix κ κ ℝ} (hR : R.IsSymm) {X : Matrix ι ι ℝ} (hX : X.PosDef)
    (Y : Matrix ι ι ℝ) :
    ((A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)) * X).IsSymm ↔
      (-realSpectrumLMIBlock (A * X - X * Aᵀ - B * R⁻¹ * Bᵀ * Y + Yᵀ * B * R⁻¹ * Bᵀ)).PosSemidef :=
  (isSymm_closedLoop_mul_iff_commutator_eq_zero A B hR hX Y).trans
    (posSemidef_neg_realSpectrumLMIBlock_iff _).symm

/-- When `X = c • 1` is a positive scalar matrix (`0 < c`) and `R.IsSymm`, symmetry of the
closed-loop matrix `A - B * R⁻¹ * Bᵀ * (Y * (c • 1)⁻¹)` is equivalent to
`A * (c • 1) - (c • 1) * Aᵀ - B * R⁻¹ * Bᵀ * Y + Yᵀ * B * R⁻¹ * Bᵀ = 0`. -/
theorem isSymm_closedLoop_iff_commutator_eq_zero_of_smul_one {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {R : Matrix κ κ ℝ} (hR : R.IsSymm) {c : ℝ} (hc : 0 < c) (Y : Matrix ι ι ℝ) :
    (A - B * R⁻¹ * Bᵀ * (Y * (c • (1 : Matrix ι ι ℝ))⁻¹)).IsSymm ↔
      A * (c • (1 : Matrix ι ι ℝ)) - (c • (1 : Matrix ι ι ℝ)) * Aᵀ -
        B * R⁻¹ * Bᵀ * Y + Yᵀ * B * R⁻¹ * Bᵀ = 0 := by
  have hX : (c • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hc
  rw [← isSymm_closedLoop_mul_iff_commutator_eq_zero A B hR hX Y]
  have hmul :
      (A - B * R⁻¹ * Bᵀ * (Y * (c • (1 : Matrix ι ι ℝ))⁻¹)) * (c • (1 : Matrix ι ι ℝ)) =
        c • (A - B * R⁻¹ * Bᵀ * (Y * (c • (1 : Matrix ι ι ℝ))⁻¹)) := by
    rw [Matrix.mul_smul, Matrix.mul_one]
  rw [hmul]
  constructor
  · intro h
    exact h.smul c
  · intro h
    have hinv : (c⁻¹ • (c • (A - B * R⁻¹ * Bᵀ * (Y * (c • (1 : Matrix ι ι ℝ))⁻¹)))).IsSymm :=
      h.smul c⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hinv

/-- When `X = c • 1` (`0 < c`) and `R.IsSymm`, symmetry of `A - B * R⁻¹ * Bᵀ * (Y * (c • 1)⁻¹)`
is equivalent to the non-strict commutator LMI `(-realSpectrumLMIBlock ...).PosSemidef`. -/
theorem isSymm_closedLoop_iff_nonpos_realSpectrumLMIBlock_of_smul_one {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {R : Matrix κ κ ℝ} (hR : R.IsSymm) {c : ℝ} (hc : 0 < c) (Y : Matrix ι ι ℝ) :
    (A - B * R⁻¹ * Bᵀ * (Y * (c • (1 : Matrix ι ι ℝ))⁻¹)).IsSymm ↔
      (-realSpectrumLMIBlock (A * (c • (1 : Matrix ι ι ℝ)) -
        (c • (1 : Matrix ι ι ℝ)) * Aᵀ - B * R⁻¹ * Bᵀ * Y +
        Yᵀ * B * R⁻¹ * Bᵀ)).PosSemidef :=
  (isSymm_closedLoop_iff_commutator_eq_zero_of_smul_one A B hR hc Y).trans
    (posSemidef_neg_realSpectrumLMIBlock_iff _).symm

/-- **Real spectrum from the commutator equation**: if `R.IsSymm`, `X.PosDef`, and
`A * X - X * Aᵀ - B * R⁻¹ * Bᵀ * Y + Yᵀ * B * R⁻¹ * Bᵀ = 0` (equivalently, the non-strict LMI
`(-realSpectrumLMIBlock ...).PosSemidef`), then every complex eigenvalue `z` of
`A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)` has zero imaginary part (`z.im = 0`). -/
theorem forall_eigenvalue_im_eq_zero_of_commutator_eq_zero {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {R : Matrix κ κ ℝ} (hR : R.IsSymm) {X : Matrix ι ι ℝ} (hX : X.PosDef)
    {Y : Matrix ι ι ℝ}
    (hcomm : A * X - X * Aᵀ - B * R⁻¹ * Bᵀ * Y + Yᵀ * B * R⁻¹ * Bᵀ = 0)
    {z : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (hv_eig : ((A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)).map (algebraMap ℝ ℂ)) *ᵥ v = z • v) :
    z.im = 0 := by
  set Acl : Matrix ι ι ℝ := A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)
  have hX_det : IsUnit X.det := IsUnit.mk0 X.det hX.det_pos.ne'
  have hXinv_mul : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hX_det
  have hmul_Xinv : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hX_det
  have hXinv_T : (X⁻¹)ᵀ = X⁻¹ := hX.inv.isHermitian.isSymm.eq
  have hAX_eq : Acl * X = X * Aclᵀ :=
    sub_eq_zero.mp ((closedLoop_mul_sub_mul_transpose_closedLoop A B hR hX Y).trans hcomm)
  set S : Matrix ι ι ℝ := X⁻¹ * Acl
  have hS_symm : S.IsSymm := by
    rw [Matrix.IsSymm]
    calc
      Sᵀ = Aclᵀ * (X⁻¹)ᵀ := Matrix.transpose_mul X⁻¹ Acl
      _ = Aclᵀ * X⁻¹ := by rw [hXinv_T]
      _ = (X⁻¹ * X) * Aclᵀ * X⁻¹ := by rw [hXinv_mul, Matrix.one_mul]
      _ = X⁻¹ * (X * Aclᵀ) * X⁻¹ := by simp only [Matrix.mul_assoc]
      _ = X⁻¹ * (Acl * X) * X⁻¹ := by rw [hAX_eq]
      _ = X⁻¹ * Acl * (X * X⁻¹) := by simp only [Matrix.mul_assoc]
      _ = S := by rw [hmul_Xinv, Matrix.mul_one]
  have hXS : X * S = Acl := by
    dsimp only [S]
    rw [← Matrix.mul_assoc, hmul_Xinv, Matrix.one_mul]
  let Xℂ : Matrix ι ι ℂ := X.map (algebraMap ℝ ℂ)
  let Xinvℂ : Matrix ι ι ℂ := X⁻¹.map (algebraMap ℝ ℂ)
  let Sℂ : Matrix ι ι ℂ := S.map (algebraMap ℝ ℂ)
  have hXinvXℂ : Xinvℂ * Xℂ = 1 := by
    rw [← Matrix.map_mul, hXinv_mul, Matrix.map_one (algebraMap ℝ ℂ) (by simp) (by simp)]
  have hXSℂ : Xℂ * Sℂ = Acl.map (algebraMap ℝ ℂ) := by
    rw [← Matrix.map_mul, hXS]
  have hSv : Sℂ *ᵥ v = z • (Xinvℂ *ᵥ v) := by
    calc
      Sℂ *ᵥ v = (Xinvℂ * Xℂ) *ᵥ (Sℂ *ᵥ v) := by rw [hXinvXℂ, Matrix.one_mulVec]
      _ = Xinvℂ *ᵥ ((Xℂ * Sℂ) *ᵥ v) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Xinvℂ *ᵥ (z • v) := by rw [hXSℂ, hv_eig]
      _ = z • (Xinvℂ *ᵥ v) := Matrix.mulVec_smul Xinvℂ z v
  have hquadS : star v ⬝ᵥ (Sℂ *ᵥ v) = z * (star v ⬝ᵥ (Xinvℂ *ᵥ v)) := by
    rw [hSv, dotProduct_smul, smul_eq_mul]
  have himS : (star v ⬝ᵥ (Sℂ *ᵥ v)).im = 0 :=
    im_star_dotProduct_map_mulVec_of_isSymm hS_symm v
  have himXinv : (star v ⬝ᵥ (Xinvℂ *ᵥ v)).im = 0 :=
    im_star_dotProduct_map_mulVec_of_isSymm hX.inv.isHermitian.isSymm v
  have hreXinv : 0 < (star v ⬝ᵥ (Xinvℂ *ᵥ v)).re := posDef_re_map_pos hX.inv hv
  have him_prod := congrArg Complex.im hquadS
  rw [himS, Complex.mul_im, himXinv, mul_zero, zero_add] at him_prod
  exact (mul_eq_zero.mp him_prod.symm).resolve_right hreXinv.ne'

/-- Counterexample showing that for a non-scalar positive-definite matrix `X`, the commutator
equation `A * X - X * Aᵀ - B * R⁻¹ * Bᵀ * Y + Yᵀ * B * R⁻¹ * Bᵀ = 0` (and hence
`(-realSpectrumLMIBlock ...).PosSemidef`) does not imply symmetry of
`A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)`: with `A = !![0, 1; 2, 0]`, `B = 0`, `R = 1`,
`X = diagonal (1, 2)`, and `Y = 0`, the commutator vanishes while `A` is asymmetric. -/
theorem not_isSymm_closedLoop_of_commutator_eq_zero_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![2, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 2]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := 0
    R.PosDef ∧
      X.PosDef ∧
      (-realSpectrumLMIBlock (A * X - X * Aᵀ - B * R⁻¹ * Bᵀ * Y +
        Yᵀ * B * R⁻¹ * Bᵀ)).PosSemidef ∧
      ¬ (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)).IsSymm := by
  intro A B R X Y
  have hX : X.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hcomm : A * X - X * Aᵀ - B * R⁻¹ * Bᵀ * Y + Yᵀ * B * R⁻¹ * Bᵀ = 0 := by
    ext i j
    simp only [B, Y, Matrix.zero_mul, Matrix.mul_zero, Matrix.transpose_zero, sub_zero, add_zero,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A, X]
  refine ⟨Matrix.PosDef.one, hX,
    (posSemidef_neg_realSpectrumLMIBlock_iff _).mpr hcomm, fun hsymm ↦ ?_⟩
  have h01 := hsymm.apply 0 1
  simp [A, B, R, X, Y] at h01

end RealSpectrumLMI

end Papers.arxiv_2502_11556
