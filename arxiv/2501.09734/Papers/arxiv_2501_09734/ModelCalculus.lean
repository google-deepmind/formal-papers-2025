module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Zhen Shao, Edward Tansley,
   "Random Subspace Cubic-Regularization Methods, with Applications to Low-Rank Functions",
   arXiv:2501.09734 (v1), https://arxiv.org/abs/2501.09734. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09734.SecondOrderAndSketchDefs

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Model Calculus, Step-Size Lower Bounds, and Low-Rank Functions (`arXiv:2501.09734v1`)

This module proves the deterministic calculus, model-decrease, step-size lower-bound, and
low-rank function lemmas across Sections 4.1, 4.2, 4.4, 6.1, and Appendix B of
`arXiv:2501.09734v1`, under standard Lean axioms.

## Main declarations

* Exact model calculus: `cubicTaylorModel_eq_taylor_prolonged`, `hasGradientAt_cubicRegModel`,
  `gradient_cubicRegModel`, `hessianMatrix_cubicRegModel`,
  `hessianMatrix_cubicRegModel_of_eq_zero`, `inner_hessianMatrix_cubicRegModel`.
* Sufficient decrease & monotonicity: `rarc_succ_step_decrease`,
  `IsRARCExecution.satisfiesMonotoneObjective`,
  `IsRARCSecondOrderExecution.satisfiesMonotoneObjective`,
  `IsRARCDExecution.satisfiesMonotoneObjective`.
* First-order step-size, Taylor success & decrease: `gradHessAugMatrix_mul_cons`,
  `norm_prolonged_step_sq_ge_of_firstOrderTrue`, `isRARCSuccessful_of_norm_step_pos_and_α_le`,
  `isRARCSuccessful_of_α_le`, `IsRARCExecution.satisfiesSuccessBelowThreshold`,
  `IsRARCSecondOrderExecution.satisfiesSuccessBelowThreshold`,
  `IsRARCDExecution.satisfiesSuccessBelowThreshold`, `firstOrderDecreaseFn_le_sub`,
  `IsRARCExecution.satisfiesModelDecrease_firstOrder`.
* Second-order & sparse-Hessian step-size lower bounds:
  `norm_prolonged_step_ge_of_subspaceHess_neg`, `norm_prolonged_step_ge_of_sparseHessian`.
* Low-rank functions & Hessian rank: `hasSubspaceVariation_iff_exists_matrix_comp`,
  `hasEffectiveRank_iff_exists_matrix_comp_minimal`,
  `hessianMatrix_rank_le_of_hasSubspaceVariation`, `hessianMatrix_rank_le_of_hasEffectiveRank`.

## Source correspondence

* `main.tex` (`arXiv:2501.09734v1`):
  `\label{succStepDecrease}`, `\label{spHessLem}`.

## Formalization Notes

* In `\label{lem:low:rank:characterisation}` (`main.tex:743-745`), the paper equates "has rank `r`"
  with the factorization `f(x) = \sigma(Ax)` for `A \in \R^{r \times d}`, which characterizes
  `HasSubspaceVariation f r` (rank at most `r`), while minimal effective rank `HasEffectiveRank f r`
  additionally excludes factorizations of dimension `q < r`; both equivalences are proved below.
* See `README.md#formalization-notes` for full details on source discrepancies.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_09734

open Filter InnerProductSpace Matrix Set Topology
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Exact Fréchet derivatives, gradient, and Hessian of `cubicRegModel` -/

private lemma inner_toEuclideanLin_transpose_left {l d : ℕ} (S : Matrix (Fin l) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin l)) :
    ⟪S.toEuclideanLin u, v⟫_ℝ = ⟪u, Sᵀ.toEuclideanLin v⟫_ℝ := by
  have h1 : ⟪S.toEuclideanLin u, v⟫_ℝ = v.ofLp ⬝ᵥ (S *ᵥ u.ofLp) := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have h2 : ⟪u, Sᵀ.toEuclideanLin v⟫_ℝ = (Sᵀ *ᵥ v.ofLp) ⬝ᵥ u.ofLp := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma toEuclideanLin_mul_apply {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma norm_toEuclideanLin_le {l d : ℕ} (S : Matrix (Fin l) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ‖S.toEuclideanLin v‖ ≤ ‖S‖ * ‖v‖ := by
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec S v

private lemma norm_transpose_eq {l d : ℕ} (S : Matrix (Fin l) (Fin d) ℝ) : ‖Sᵀ‖ = ‖S‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose S

/-- Identity expressing the reduced second-order Taylor model `cubicTaylorModel f x S sHat` as the
full-space Taylor model evaluated at the prolonged step `Sᵀ sHat`. -/
theorem cubicTaylorModel_eq_taylor_prolonged {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ)
    (sHat : EuclideanSpace ℝ (Fin l)) :
    cubicTaylorModel f x S sHat =
      f x + ⟪gradient f x, Sᵀ.toEuclideanLin sHat⟫_ℝ +
        (1 / 2 : ℝ) *
          ⟪TauCeti.hessianOperator f x (Sᵀ.toEuclideanLin sHat),
            Sᵀ.toEuclideanLin sHat⟫_ℝ := by
  rw [cubicTaylorModel_def, inner_toEuclideanLin_transpose_left]
  congr 2
  rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    ← inner_toEuclideanLin_transpose_left, real_inner_comm, toEuclideanLin_hessianMatrix]

private lemma hasFDerivAt_norm_cube_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : HasFDerivAt (fun u : E ↦ ‖u‖ ^ 3) (0 : E →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, norm_zero, zero_pow (by decide : 3 ≠ 0), sub_zero, zero_apply]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  refine Metric.eventually_nhds_iff.mpr ⟨Real.sqrt c, Real.sqrt_pos.mpr hc, fun y hy ↦ ?_⟩
  rw [dist_zero_right] at hy
  have hy_le : ‖y‖ ^ 2 ≤ c := by
    calc ‖y‖ ^ 2 ≤ (Real.sqrt c) ^ 2 := by nlinarith [norm_nonneg y, hy.le]
      _ = c := Real.sq_sqrt hc.le
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖y‖ ^ 3 = ‖y‖ ^ 2 * ‖y‖ := by ring
    _ ≤ c * ‖y‖ := mul_le_mul_of_nonneg_right hy_le (norm_nonneg y)

private lemma hasFDerivAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : u ≠ 0) :
    HasFDerivAt (fun v : E ↦ ‖v‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
  have hsq_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hcomp := (Real.hasDerivAt_sqrt hsq_ne).comp_hasFDerivAt u
    (hasStrictFDerivAt_norm_sq u).hasFDerivAt
  have heq : (Real.sqrt ∘ fun v : E ↦ ‖v‖ ^ 2) = fun v : E ↦ ‖v‖ :=
    funext fun v ↦ Real.sqrt_sq (norm_nonneg v)
  rw [heq] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
    Real.sqrt_sq (norm_nonneg u)]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [norm_ne_zero_iff.mpr hu]

private lemma hasFDerivAt_norm_cube {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) :
    HasFDerivAt (fun v : E ↦ ‖v‖ ^ 3) ((3 * ‖u‖) • innerSL ℝ u) u := by
  by_cases hu : u = 0
  · subst hu
    simpa using hasFDerivAt_norm_cube_zero (E := E)
  · have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * ‖u‖ ^ 2) ‖u‖ := by
      simpa using hasDerivAt_pow 3 ‖u‖
    have hcomp := hpow.comp_hasFDerivAt u (hasFDerivAt_norm_of_ne_zero hu)
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [norm_ne_zero_iff.mpr hu]

private lemma isSymm_conj_hessianMatrix {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) (S : Matrix (Fin l) (Fin d) ℝ) :
    (S * hessianMatrix f x * Sᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_hessianMatrix hf).eq, Matrix.mul_assoc]

/-- Exact Fréchet gradient of `cubicRegModel f x S α` at every `sHat ∈ ℝ^l`.
Holds at all points including `Sᵀ sHat = 0`. -/
theorem hasGradientAt_cubicRegModel {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x)
    (S : Matrix (Fin l) (Fin d) ℝ) (α : ℝ) (sHat : EuclideanSpace ℝ (Fin l)) :
    HasGradientAt (cubicRegModel f x S α) (cubicRegModelGradVec f x S α sHat) sHat := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let A : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    (S * hessianMatrix f x * Sᵀ).toEuclideanLin.toContinuousLinearMap
  let L : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Sᵀ.toEuclideanLin.toContinuousLinearMap
  have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin l) ↦ f x)
      (0 : EuclideanSpace ℝ (Fin l) →L[ℝ] ℝ) sHat := hasFDerivAt_const _ _
  have h2 : HasFDerivAt (fun u ↦ ⟪S.toEuclideanLin (gradient f x), u⟫_ℝ)
      (innerSL ℝ (S.toEuclideanLin (gradient f x))) sHat :=
    (innerSL ℝ (S.toEuclideanLin (gradient f x))).hasFDerivAt
  have h3 := ((hasFDerivAt_id sHat).inner ℝ A.hasFDerivAt).const_mul (1 / 2 : ℝ)
  have h4 := ((hasFDerivAt_norm_cube (L sHat)).comp sHat L.hasFDerivAt).const_mul (1 / (3 * α))
  have htot := ((h1.add h2).add h3).add h4
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_fderiv ?_
  · simp [cubicRegModel_def, cubicTaylorModel_def, A, L]
  · ext v
    simp only [toDual_apply_apply, cubicRegModelGradVec_def, add_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul, zero_add, id_eq]
    have hsym : ⟪v, A sHat⟫_ℝ = ⟪A sHat, v⟫_ℝ := real_inner_comm _ _
    have hsym2 : ⟪sHat, A v⟫_ℝ = ⟪A sHat, v⟫_ℝ := by
      change ⟪sHat, (S * hessianMatrix f x * Sᵀ).toEuclideanLin v⟫_ℝ =
        ⟪(S * hessianMatrix f x * Sᵀ).toEuclideanLin sHat, v⟫_ℝ
      rw [inner_toEuclideanLin_transpose_left, (isSymm_conj_hessianMatrix hf S).eq, real_inner_comm]
    have hST : ⟪L sHat, L v⟫_ℝ = ⟪(S * Sᵀ).toEuclideanLin sHat, v⟫_ℝ := by
      change ⟪Sᵀ.toEuclideanLin sHat, Sᵀ.toEuclideanLin v⟫_ℝ =
        ⟪(S * Sᵀ).toEuclideanLin sHat, v⟫_ℝ
      rw [← inner_toEuclideanLin_transpose_left, toEuclideanLin_mul_apply]
    have hA : A sHat = (S * hessianMatrix f x * Sᵀ).toEuclideanLin sHat := rfl
    have hL : L sHat = Sᵀ.toEuclideanLin sHat := rfl
    rw [hsym, hsym2, hST, hA, hL]
    ring

/-- Closed-form gradient formula for the cubically-regularized model. -/
theorem gradient_cubicRegModel {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x)
    (S : Matrix (Fin l) (Fin d) ℝ) (α : ℝ) (sHat : EuclideanSpace ℝ (Fin l)) :
    gradient (cubicRegModel f x S α) sHat = cubicRegModelGradVec f x S α sHat :=
  (hasGradientAt_cubicRegModel hf S α sHat).gradient

private lemma vecMulVec_toEuclideanLin_apply {l : ℕ} (v y : EuclideanSpace ℝ (Fin l)) :
    (Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin y = ⟪v, y⟫_ℝ • v := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma hasFDerivAt_cubicRegModelGradVec_of_ne_zero {l d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin l) (Fin d) ℝ) (α : ℝ) {sHat : EuclideanSpace ℝ (Fin l)}
    (hs : Sᵀ.toEuclideanLin sHat ≠ 0) :
    HasFDerivAt (cubicRegModelGradVec f x S α)
      (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (cubicRegModelHessMat f x S α sHat)) sHat := by
  let L : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Sᵀ.toEuclideanLin.toContinuousLinearMap
  let M : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    (S * Sᵀ).toEuclideanLin.toContinuousLinearMap
  let H : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    (S * hessianMatrix f x * Sᵀ).toEuclideanLin.toContinuousLinearMap
  have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin l) ↦ S.toEuclideanLin (gradient f x))
      (0 : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l)) sHat :=
    hasFDerivAt_const _ _
  have h3 := (((hasFDerivAt_norm_of_ne_zero hs).comp sHat L.hasFDerivAt).const_mul (1 / α)).smul
    M.hasFDerivAt
  have htot := (h1.add H.hasFDerivAt).add h3
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_fderiv ?_
  · ext i
    simp [cubicRegModelGradVec_def, H, M]
  · ext y i
    have hST : ⟪Sᵀ.toEuclideanLin sHat, L y⟫_ℝ = ⟪M sHat, y⟫_ℝ := by
      change ⟪Sᵀ.toEuclideanLin sHat, Sᵀ.toEuclideanLin y⟫_ℝ =
        ⟪(S * Sᵀ).toEuclideanLin sHat, y⟫_ℝ
      rw [← inner_toEuclideanLin_transpose_left, toEuclideanLin_mul_apply]
    have hL : L sHat = Sᵀ.toEuclideanLin sHat := rfl
    have h_lhs :
        (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (cubicRegModelHessMat f x S α sHat)) y =
          H y + (1 / α) • (‖L sHat‖⁻¹ • (⟪M sHat, y⟫_ℝ • M sHat) + ‖L sHat‖ • M y) := by
      rw [Matrix.toEuclideanCLM_apply, cubicRegModelHessMat_def]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      rw [show (S * Sᵀ).toEuclideanLin sHat = M sHat from rfl,
        vecMulVec_toEuclideanLin_apply (M sHat) y]
      rfl
    rw [h_lhs]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, Function.comp_apply, innerSL_apply_apply, zero_add, hST, hL,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

private lemma hasFDerivAt_cubicRegModelGradVec_of_eq_zero {l d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin l) (Fin d) ℝ) (α : ℝ) {sHat : EuclideanSpace ℝ (Fin l)}
    (hs : Sᵀ.toEuclideanLin sHat = 0) :
    HasFDerivAt (cubicRegModelGradVec f x S α)
      (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (S * hessianMatrix f x * Sᵀ)) sHat := by
  let H : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    (S * hessianMatrix f x * Sᵀ).toEuclideanLin.toContinuousLinearMap
  have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin l) ↦ S.toEuclideanLin (gradient f x))
      (0 : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l)) sHat :=
    hasFDerivAt_const _ _
  have h3 : HasFDerivAt
      (fun u ↦ ((1 / α) * ‖Sᵀ.toEuclideanLin u‖) • (S * Sᵀ).toEuclideanLin u)
      (0 : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l)) sHat := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hST0 : (S * Sᵀ).toEuclideanLin sHat = 0 := by rw [toEuclideanLin_mul_apply, hs, map_zero]
    simp only [hST0, hs, norm_zero, mul_zero, zero_smul, sub_zero, zero_apply]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    set C : ℝ := |1 / α| * ‖S‖ ^ 3 + 1
    have hC : 0 < C := by positivity
    refine Metric.eventually_nhds_iff.mpr ⟨c / C, div_pos hc hC, fun y hy ↦ ?_⟩
    rw [dist_zero_right] at hy
    have hLu : Sᵀ.toEuclideanLin (sHat + y) = Sᵀ.toEuclideanLin y := by rw [map_add, hs, zero_add]
    have hMu : (S * Sᵀ).toEuclideanLin (sHat + y) = S.toEuclideanLin (Sᵀ.toEuclideanLin y) := by
      rw [toEuclideanLin_mul_apply, hLu]
    rw [hLu, hMu, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
    have h1y : ‖Sᵀ.toEuclideanLin y‖ ≤ ‖S‖ * ‖y‖ := by
      simpa [norm_transpose_eq] using norm_toEuclideanLin_le Sᵀ y
    have h2y : ‖S.toEuclideanLin (Sᵀ.toEuclideanLin y)‖ ≤ ‖S‖ ^ 2 * ‖y‖ := by
      calc ‖S.toEuclideanLin (Sᵀ.toEuclideanLin y)‖
          ≤ ‖S‖ * ‖Sᵀ.toEuclideanLin y‖ := norm_toEuclideanLin_le S _
        _ ≤ ‖S‖ * (‖S‖ * ‖y‖) := mul_le_mul_of_nonneg_left h1y (norm_nonneg S)
        _ = ‖S‖ ^ 2 * ‖y‖ := by ring
    calc |1 / α| * ‖Sᵀ.toEuclideanLin y‖ * ‖S.toEuclideanLin (Sᵀ.toEuclideanLin y)‖
        ≤ |1 / α| * (‖S‖ * ‖y‖) * (‖S‖ ^ 2 * ‖y‖) := by gcongr
      _ = |1 / α| * ‖S‖ ^ 3 * ‖y‖ * ‖y‖ := by ring
      _ ≤ C * ‖y‖ * ‖y‖ := by
          have : |1 / α| * ‖S‖ ^ 3 ≤ C := by dsimp [C]; linarith
          gcongr
      _ ≤ C * (c / C) * ‖y‖ := by gcongr
      _ = c * ‖y‖ := by field_simp [hC.ne']
  have htot := (h1.add H.hasFDerivAt).add h3
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_fderiv ?_
  · ext i
    simp [cubicRegModelGradVec_def, H]
  · ext y i
    simp [H]

/-- Exact Hessian matrix of `cubicRegModel f x S α` at any `sHat` with `Sᵀ sHat ≠ 0`. -/
theorem hessianMatrix_cubicRegModel {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x)
    (S : Matrix (Fin l) (Fin d) ℝ) (α : ℝ) {sHat : EuclideanSpace ℝ (Fin l)}
    (hs : Sᵀ.toEuclideanLin sHat ≠ 0) :
    hessianMatrix (cubicRegModel f x S α) sHat = cubicRegModelHessMat f x S α sHat := by
  have heq :
      Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (hessianMatrix (cubicRegModel f x S α) sHat) =
        Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (cubicRegModelHessMat f x S α sHat) := by
    rw [toEuclideanCLM_hessianMatrix, ← TauCeti.fderiv_gradient,
      show gradient (cubicRegModel f x S α) = cubicRegModelGradVec f x S α from
        funext fun u ↦ gradient_cubicRegModel hf S α u]
    exact (hasFDerivAt_cubicRegModelGradVec_of_ne_zero f x S α hs).fderiv
  exact (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)).injective heq

/-- Exact Hessian matrix of `cubicRegModel f x S α` at any `sHat` with `Sᵀ sHat = 0`: the cubic
regularizer vanishes to third order along `Sᵀ`, leaving `S ∇²f(x) Sᵀ`. -/
theorem hessianMatrix_cubicRegModel_of_eq_zero {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x)
    (S : Matrix (Fin l) (Fin d) ℝ) (α : ℝ) {sHat : EuclideanSpace ℝ (Fin l)}
    (hs : Sᵀ.toEuclideanLin sHat = 0) :
    hessianMatrix (cubicRegModel f x S α) sHat = S * hessianMatrix f x * Sᵀ := by
  have heq :
      Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (hessianMatrix (cubicRegModel f x S α) sHat) =
        Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (S * hessianMatrix f x * Sᵀ) := by
    rw [toEuclideanCLM_hessianMatrix, ← TauCeti.fderiv_gradient,
      show gradient (cubicRegModel f x S α) = cubicRegModelGradVec f x S α from
        funext fun u ↦ gradient_cubicRegModel hf S α u]
    exact (hasFDerivAt_cubicRegModelGradVec_of_eq_zero f x S α hs).fderiv
  exact (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)).injective heq

/-- Quadratic-form identity for the model Hessian: for `Sᵀ sHat ≠ 0`
and all `y ∈ ℝ^l`,
`yᵀ ∇²m̂(ŝ) y = yᵀ S ∇²f(x) Sᵀ y + α⁻¹ (‖Sᵀ ŝ‖⁻¹ ⟨S Sᵀ ŝ, y⟩² + ‖Sᵀ ŝ‖ ‖Sᵀ y‖²)`. -/
theorem inner_hessianMatrix_cubicRegModel {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x)
    (S : Matrix (Fin l) (Fin d) ℝ) (α : ℝ) {sHat : EuclideanSpace ℝ (Fin l)}
    (hs : Sᵀ.toEuclideanLin sHat ≠ 0) (y : EuclideanSpace ℝ (Fin l)) :
    ⟪y, (hessianMatrix (cubicRegModel f x S α) sHat).toEuclideanLin y⟫_ℝ =
      ⟪y, (S * hessianMatrix f x * Sᵀ).toEuclideanLin y⟫_ℝ +
        (1 / α) *
          (‖Sᵀ.toEuclideanLin sHat‖⁻¹ * ⟪(S * Sᵀ).toEuclideanLin sHat, y⟫_ℝ ^ 2 +
            ‖Sᵀ.toEuclideanLin sHat‖ * ‖Sᵀ.toEuclideanLin y‖ ^ 2) := by
  rw [hessianMatrix_cubicRegModel hf S α hs, cubicRegModelHessMat_def]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    inner_add_right, inner_smul_right]
  rw [vecMulVec_toEuclideanLin_apply, inner_smul_right,
    real_inner_comm y ((S * Sᵀ).toEuclideanLin sHat)]
  have hST : ⟪y, (S * Sᵀ).toEuclideanLin y⟫_ℝ = ‖Sᵀ.toEuclideanLin y‖ ^ 2 := by
    rw [toEuclideanLin_mul_apply, real_inner_comm, inner_toEuclideanLin_transpose_left,
      real_inner_self_eq_norm_sq]
  rw [hST]
  ring

/-! ### 2. Sufficient decrease and objective monotonicity -/

/-- Sufficient function-value decrease on a successful R-ARC step:
`f(x + Sᵀ ŝ) ≤ f(x) - (θ / (3 α)) ‖Sᵀ ŝ‖³`. -/
theorem rarc_succ_step_decrease {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin l) (Fin d) ℝ} {θ α κT : ℝ}
    {sHat : EuclideanSpace ℝ (Fin l)} (hθ : 0 ≤ θ)
    (hstep : IsRARCFirstOrderStep f x S α κT sHat)
    (hsucc : IsRARCSuccessful f θ x S sHat) :
    f (x + Sᵀ.toEuclideanLin sHat) ≤
      f x - (θ / (3 * α)) * ‖Sᵀ.toEuclideanLin sHat‖ ^ 3 := by
  rw [isRARCFirstOrderStep_iff, cubicRegModel_zero, cubicRegModel_def] at hstep
  rw [isRARCSuccessful_iff, cubicTaylorModel_zero] at hsucc
  have hq : (1 / (3 * α)) * ‖Sᵀ.toEuclideanLin sHat‖ ^ 3 ≤
      f x - cubicTaylorModel f x S sHat := by linarith [hstep.1]
  have hcomb : (θ / (3 * α)) * ‖Sᵀ.toEuclideanLin sHat‖ ^ 3 ≤
      f x - f (x + Sᵀ.toEuclideanLin sHat) := by
    calc (θ / (3 * α)) * ‖Sᵀ.toEuclideanLin sHat‖ ^ 3
        = θ * ((1 / (3 * α)) * ‖Sᵀ.toEuclideanLin sHat‖ ^ 3) := by ring
      _ ≤ θ * (f x - cubicTaylorModel f x S sHat) := mul_le_mul_of_nonneg_left hq hθ
      _ ≤ f x - f (x + Sᵀ.toEuclideanLin sHat) := hsucc
  linarith

private lemma alpha_pos_and_le_alphaMax {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {cfg : GenericAlgConfig d} {ℱ : ℕ → MeasurableSpace Ω}
    {x s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}
    {succ : ℕ → Ω → Prop} (hgen : IsGenericExecution cfg ℱ x s α succ) :
    ∀ k ω, 0 < α k ω ∧ α k ω ≤ cfg.αMax := by
  intro k ω
  induction k with
  | zero =>
    rw [hgen.hα_zero, GenericAlgConfig.α₀_def]
    refine ⟨mul_pos cfg.hαMax_pos (pow_pos cfg.hγ₁_pos cfg.p), ?_⟩
    have hpow : cfg.γ₁ ^ cfg.p ≤ 1 := pow_le_one₀ cfg.hγ₁_pos.le cfg.hγ₁_lt_one.le
    nlinarith [cfg.hαMax_pos]
  | succ k ih =>
    by_cases hs : succ k ω
    · rw [(hgen.hα_succ k ω).1 hs]
      refine ⟨lt_min cfg.hαMax_pos (mul_pos ?_ ih.1), min_le_left _ _⟩
      rw [GenericAlgConfig.γ₂_def]
      exact div_pos one_pos (pow_pos cfg.hγ₁_pos cfg.c)
    · rw [(hgen.hα_succ k ω).2 hs]
      refine ⟨mul_pos cfg.hγ₁_pos ih.1, ?_⟩
      nlinarith [cfg.hγ₁_lt_one, ih.1, ih.2]

private lemma monotoneObjective_of_rarc_steps {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {cfg : GenericAlgConfig d} {f : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : ℕ → MeasurableSpace Ω}
    {x s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ} {succ : ℕ → Ω → Prop}
    (hgen : IsGenericExecution cfg ℱ x s α succ)
    (hdec : ∀ k ω, succ k ω → f (x k ω + s k ω) ≤ f (x k ω)) :
    SatisfiesMonotoneObjective f x := by
  rw [satisfiesMonotoneObjective_iff]
  intro k ω
  by_cases hs : succ k ω
  · rw [(hgen.hx_succ k ω).1 hs]; exact hdec k ω hs
  · rw [(hgen.hx_succ k ω).2 hs]

/-- Fixed-dimension R-ARC satisfies Assumption 2.4. -/
theorem IsRARCExecution.satisfiesMonotoneObjective {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {P : MeasureTheory.Measure Ω} {cfg : GenericAlgConfig d} {κT : ℝ}
    {μ : MeasureTheory.Measure (Matrix (Fin l) (Fin d) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : ℕ → MeasurableSpace Ω}
    {S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ}
    {sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}
    (hexec : IsRARCExecution P cfg κT μ f ℱ S sHat x α) :
    SatisfiesMonotoneObjective f x := by
  refine monotoneObjective_of_rarc_steps hexec.hgen fun k ω hs ↦ ?_
  have hdec := rarc_succ_step_decrease cfg.hθ_pos.le (hexec.hstep k ω) hs
  have hα := (alpha_pos_and_le_alphaMax hexec.hgen k ω).1
  have hθ := cfg.hθ_pos.le
  have hnn : 0 ≤ (cfg.θ / (3 * α k ω)) * ‖(S k ω)ᵀ.toEuclideanLin (sHat k ω)‖ ^ 3 := by positivity
  linarith

/-- Second-order R-ARC satisfies Assumption 2.4 (`\label{tmp-2022-1-15-1}`, §6.1). -/
theorem IsRARCSecondOrderExecution.satisfiesMonotoneObjective {Ω : Type*} [MeasurableSpace Ω]
    {l d : ℕ} {P : MeasureTheory.Measure Ω} {cfg : GenericAlgConfig d} {κT κS : ℝ}
    {μ : MeasureTheory.Measure (Matrix (Fin l) (Fin d) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : ℕ → MeasurableSpace Ω}
    {S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ}
    {sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}
    (hexec : IsRARCSecondOrderExecution P cfg κT κS μ f ℱ S sHat x α) :
    SatisfiesMonotoneObjective f x := by
  refine monotoneObjective_of_rarc_steps hexec.hgen fun k ω hs ↦ ?_
  have hdec := rarc_succ_step_decrease cfg.hθ_pos.le
    (isRARCSecondOrderStep_iff.mp (hexec.hstep k ω)).1 hs
  have hα := (alpha_pos_and_le_alphaMax hexec.hgen k ω).1
  have hθ := cfg.hθ_pos.le
  have hnn : 0 ≤ (cfg.θ / (3 * α k ω)) * ‖(S k ω)ᵀ.toEuclideanLin (sHat k ω)‖ ^ 3 := by positivity
  linarith

/-- Dynamic-sketch R-ARC-D satisfies Assumption 2.4 (`\label{tmp-2022-1-15-1}`, §5). -/
theorem IsRARCDExecution.satisfiesMonotoneObjective {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : MeasureTheory.Measure Ω} {cfg : GenericAlgConfig d} {κT : ℝ}
    {μ : ∀ m : ℕ, MeasureTheory.Measure (Matrix (Fin m) (Fin d) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : ℕ → MeasurableSpace Ω}
    {l : ℕ → Ω → ℕ}
    {U : ℕ → ∀ m : ℕ, Ω → Matrix (Fin m) (Fin d) ℝ}
    {sHat : ℕ → Ω → ∀ m : ℕ, EuclideanSpace ℝ (Fin m)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}
    (hexec : IsRARCDExecution P cfg κT μ f ℱ l U sHat x α) :
    SatisfiesMonotoneObjective f x := by
  refine monotoneObjective_of_rarc_steps hexec.hgen fun k ω hs ↦ ?_
  have hdec := rarc_succ_step_decrease cfg.hθ_pos.le (hexec.hstep k ω) hs
  have hα := (alpha_pos_and_le_alphaMax hexec.hgen k ω).1
  have hθ := cfg.hθ_pos.le
  have hnn : 0 ≤ (cfg.θ / (3 * α k ω)) *
      ‖(U k (l k ω) ω)ᵀ.toEuclideanLin (sHat k ω (l k ω))‖ ^ 3 := by positivity
  linarith

/-! ### 3. First-order step-size lower bound, Taylor success threshold & decrease -/

/-- Action of the augmented gradient-Hessian matrix `M = [∇f(x)  ∇²f(x)]` and its sketch `S M` on
the vector `z = [1, sᵀ]ᵀ ∈ ℝ^{d+1}` (`main.tex:501-507`). -/
theorem gradHessAugMatrix_mul_cons {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x s : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ) :
    let z : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Fin.cons (1 : ℝ) s.ofLp)
    (gradHessAugMatrix f x).toEuclideanLin z =
        gradient f x + (hessianMatrix f x).toEuclideanLin s ∧
      (S * gradHessAugMatrix f x).toEuclideanLin z =
        S.toEuclideanLin (gradient f x) + (S * hessianMatrix f x).toEuclideanLin s := by
  intro z
  have h1 : (gradHessAugMatrix f x).toEuclideanLin z =
      gradient f x + (hessianMatrix f x).toEuclideanLin s := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.toLp_apply, PiLp.add_apply, Fin.sum_univ_succ, z, Fin.cons_zero, Fin.cons_succ,
      gradHessAugMatrix_zero, gradHessAugMatrix_succ, mul_one]
  exact ⟨h1, by rw [toEuclideanLin_mul_apply, h1, map_add, toEuclideanLin_mul_apply]⟩

/-- First-order step-size lower bound on a true iteration:
if `f` is `C²` with `L_H`-Lipschitz Hessian, `ŝ` is a first-order R-ARC step on a
`(ε_S^{(2)}, S_max)`-true iteration, and `ε ≤ ‖∇f(x + Sᵀ ŝ)‖`, then
`‖Sᵀ ŝ‖² ≥ (ε / 2) min(2 / L_H, ((α⁻¹ S_max + κ_T)⁻¹) √(1 - ε_S^{(2)}))`. -/
theorem norm_prolonged_step_sq_ge_of_firstOrderTrue {l d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin l) (Fin d) ℝ} {LH α κT ε εS₂ sMax : ℝ}
    {sHat : EuclideanSpace ℝ (Fin l)}
    (hf : ContDiff ℝ 2 f) (hLH : TauCeti.HasLipschitzHessian LH f)
    (hLH_pos : 0 < LH) (hα_pos : 0 < α) (hκT : 0 ≤ κT) (hε : 0 ≤ ε)
    (hεS₂_lt : εS₂ < 1) (hsMax_pos : 0 < sMax)
    (hstep : IsRARCFirstOrderStep f x S α κT sHat)
    (htrue : IsFirstOrderTrueIter f x S εS₂ sMax)
    (hgrad : ε ≤ ‖gradient f (x + Sᵀ.toEuclideanLin sHat)‖) :
    (ε / 2) * min (2 / LH) (((1 / α) * sMax + κT)⁻¹ * Real.sqrt (1 - εS₂)) ≤
      ‖Sᵀ.toEuclideanLin sHat‖ ^ 2 := by
  set s : EuclideanSpace ℝ (Fin d) := Sᵀ.toEuclideanLin sHat
  have h1m : 0 < 1 - εS₂ := sub_pos.mpr hεS₂_lt
  rw [isRARCFirstOrderStep_iff] at hstep
  rw [isFirstOrderTrueIter_iff] at htrue
  by_cases hcase : LH * ‖s‖ ^ 2 > ε
  · have h1 : (ε / 2) * (2 / LH) ≤ ‖s‖ ^ 2 := by
      have : ε / LH < ‖s‖ ^ 2 := (div_lt_iff₀' hLH_pos).mpr hcase
      calc (ε / 2) * (2 / LH) = ε / LH := by ring
        _ ≤ ‖s‖ ^ 2 := this.le
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans h1
  · push Not at hcase
    have hEq : S.toEuclideanLin (gradient f x) + (S * hessianMatrix f x).toEuclideanLin s =
        gradient (cubicRegModel f x S α) sHat - ((1 / α) * ‖s‖) • S.toEuclideanLin s := by
      rw [gradient_cubicRegModel hf.contDiffAt S α sHat, cubicRegModelGradVec_def,
        toEuclideanLin_mul_apply (S * hessianMatrix f x) Sᵀ,
        toEuclideanLin_mul_apply S Sᵀ, add_sub_cancel_right]
    have hUpper :
        ‖S.toEuclideanLin (gradient f x) + (S * hessianMatrix f x).toEuclideanLin s‖ ≤
          ((1 / α) * sMax + κT) * ‖s‖ ^ 2 := by
      rw [hEq]
      have htri := norm_sub_le (gradient (cubicRegModel f x S α) sHat)
        (((1 / α) * ‖s‖) • S.toEuclideanLin s)
      have hterm2 : ‖((1 / α) * ‖s‖) • S.toEuclideanLin s‖ ≤ (1 / α) * sMax * ‖s‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc (1 / α) * ‖s‖ * ‖S.toEuclideanLin s‖
            ≤ (1 / α) * ‖s‖ * (‖S‖ * ‖s‖) := by gcongr; exact norm_toEuclideanLin_le S s
          _ ≤ (1 / α) * ‖s‖ * (sMax * ‖s‖) := by gcongr; exact htrue.2
          _ = (1 / α) * sMax * ‖s‖ ^ 2 := by ring
      linarith [hstep.2]
    have hAug := gradHessAugMatrix_mul_cons f x s S
    have hEmb : Real.sqrt (1 - εS₂) * ‖gradient f x + (hessianMatrix f x).toEuclideanLin s‖ ≤
        ‖S.toEuclideanLin (gradient f x) + (S * hessianMatrix f x).toEuclideanLin s‖ := by
      have hz := htrue.1 (WithLp.toLp 2 (Fin.cons (1 : ℝ) s.ofLp))
      rw [hAug.1, hAug.2] at hz
      exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt h1m.le]; exact hz) (norm_nonneg _)
    have hTay : ‖gradient f (x + s) - gradient f x - (hessianMatrix f x).toEuclideanLin s‖ ≤
        LH / 2 * ‖s‖ ^ 2 := by
      simpa [add_sub_cancel_left, toEuclideanLin_hessianMatrix] using
        hLH.norm_gradient_sub_sub_hessian_le x (x + s)
    have hRev : ‖gradient f (x + s)‖ ≤
        ‖gradient f (x + s) - gradient f x - (hessianMatrix f x).toEuclideanLin s‖ +
          ‖gradient f x + (hessianMatrix f x).toEuclideanLin s‖ := by
      have hsum : gradient f (x + s) =
          (gradient f (x + s) - gradient f x - (hessianMatrix f x).toEuclideanLin s) +
            (gradient f x + (hessianMatrix f x).toEuclideanLin s) := by abel
      conv_lhs => rw [hsum]
      exact norm_add_le _ _
    have hHalf : ε / 2 ≤ ‖gradient f x + (hessianMatrix f x).toEuclideanLin s‖ := by linarith
    have hDenPos : 0 < (1 / α) * sMax + κT := by positivity
    have hComb : Real.sqrt (1 - εS₂) * (ε / 2) ≤ ((1 / α) * sMax + κT) * ‖s‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hHalf (Real.sqrt_nonneg _)).trans (hEmb.trans hUpper)
    have h2 : (ε / 2) * (((1 / α) * sMax + κT)⁻¹ * Real.sqrt (1 - εS₂)) ≤ ‖s‖ ^ 2 := by
      rw [← mul_le_mul_iff_right₀ hDenPos]
      have hmul : ((1 / α) * sMax + κT) *
          ((ε / 2) * (((1 / α) * sMax + κT)⁻¹ * Real.sqrt (1 - εS₂))) =
          Real.sqrt (1 - εS₂) * (ε / 2) := by field_simp [hDenPos.ne']
      linarith
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans h2

/-- Positive-step ratio proof of the Taylor success threshold: when `0 < ‖Sᵀ ŝ‖` and `0 < α ≤ 2
(1 - θ) / L_H`, the ratio
`ρ = (f(x) - f(x + s)) / (f(x) - q̂(ŝ))` satisfies `|1 - ρ| ≤ 1 - θ`, hence `IsRARCSuccessful`. -/
theorem isRARCSuccessful_of_norm_step_pos_and_α_le {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin l) (Fin d) ℝ}
    {LH θ α κT : ℝ} {sHat : EuclideanSpace ℝ (Fin l)}
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH)
    (hα_pos : 0 < α) (hα_le : α ≤ rarcAlphaLow θ LH)
    (hstep : IsRARCFirstOrderStep f x S α κT sHat)
    (hpos : 0 < ‖Sᵀ.toEuclideanLin sHat‖) :
    IsRARCSuccessful f θ x S sHat := by
  set s : EuclideanSpace ℝ (Fin d) := Sᵀ.toEuclideanLin sHat
  rw [isRARCSuccessful_iff, cubicTaylorModel_zero]
  rw [isRARCFirstOrderStep_iff, cubicRegModel_zero, cubicRegModel_def] at hstep
  set denom : ℝ := f x - cubicTaylorModel f x S sHat
  have hq : (1 / (3 * α)) * ‖s‖ ^ 3 ≤ denom := by dsimp [denom]; linarith [hstep.1]
  have hcub_pos : 0 < (1 / (3 * α)) * ‖s‖ ^ 3 := by positivity
  have hden_pos : 0 < denom := lt_of_lt_of_le hcub_pos hq
  have hrem : |f (x + s) - cubicTaylorModel f x S sHat| ≤ LH / 6 * ‖s‖ ^ 3 := by
    have h1 := hLH.abs_sub_sub_inner_sub_half_hessian_le x (x + s)
    rw [cubicTaylorModel_eq_taylor_prolonged]
    simpa [add_sub_cancel_left, sub_add_eq_sub_sub] using h1
  set ρ : ℝ := (f x - f (x + s)) / denom
  have h1mρ : |1 - ρ| ≤ 1 - θ := by
    have hdiff : 1 - ρ = (f (x + s) - cubicTaylorModel f x S sHat) / denom := by
      have hden_ne : denom ≠ 0 := hden_pos.ne'
      dsimp only [ρ]
      rw [one_sub_div hden_ne]
      congr 1
      dsimp only [denom]
      ring
    rw [hdiff, abs_div, abs_of_pos hden_pos]
    have hdiv : |f (x + s) - cubicTaylorModel f x S sHat| / denom ≤
        (LH / 6 * ‖s‖ ^ 3) / ((1 / (3 * α)) * ‖s‖ ^ 3) :=
      div_le_div₀ (by positivity) hrem hcub_pos hq
    have hsimp : (LH / 6 * ‖s‖ ^ 3) / ((1 / (3 * α)) * ‖s‖ ^ 3) = (1 / 2 : ℝ) * α * LH := by
      field_simp [hpos.ne', hα_pos.ne']; ring
    rw [rarcAlphaLow_def] at hα_le
    have hmul : α * LH ≤ 2 * (1 - θ) := (le_div_iff₀ hLH_pos).mp hα_le
    linarith
  have hθ_le : θ ≤ ρ := by linarith [(abs_le.mp h1mρ).2]
  exact (le_div_iff₀ hden_pos).mp hθ_le

/-- Unconditional Taylor success bound: holds for every first-order R-ARC step with
`0 < α ≤ 2 (1 - θ) / L_H`, including when `Sᵀ ŝ = 0`. -/
theorem isRARCSuccessful_of_α_le {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin l) (Fin d) ℝ}
    {LH θ α κT : ℝ} {sHat : EuclideanSpace ℝ (Fin l)}
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH)
    (hα_pos : 0 < α) (hα_le : α ≤ rarcAlphaLow θ LH)
    (hstep : IsRARCFirstOrderStep f x S α κT sHat) :
    IsRARCSuccessful f θ x S sHat := by
  by_cases h0 : Sᵀ.toEuclideanLin sHat = 0
  · rw [isRARCSuccessful_iff, cubicTaylorModel_zero, cubicTaylorModel_eq_taylor_prolonged, h0]
    simp
  · exact isRARCSuccessful_of_norm_step_pos_and_α_le hLH hLH_pos hα_pos hα_le hstep
      (norm_pos_iff.mpr h0)

/-- Fixed-dimension R-ARC satisfies Assumption 2.2 with
`α_low = 2 (1 - θ) / L_H`. -/
theorem IsRARCExecution.satisfiesSuccessBelowThreshold {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {P : MeasureTheory.Measure Ω} {cfg : GenericAlgConfig d} {κT LH ε : ℝ}
    {μ : MeasureTheory.Measure (Matrix (Fin l) (Fin d) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : ℕ → MeasurableSpace Ω}
    {S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ}
    {sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}
    (crit : ℕ → Ω → ℝ) (isTrue : ℕ → Ω → Prop)
    (hexec : IsRARCExecution P cfg κT μ f ℱ S sHat x α)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH) :
    SatisfiesSuccessBelowThreshold crit isTrue
      (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω))
      α ε (rarcAlphaLow cfg.θ LH) := by
  rw [satisfiesSuccessBelowThreshold_iff]
  refine ⟨?_, fun k ω _ _ hα_le ↦ isRARCSuccessful_of_α_le hLH hLH_pos
    (alpha_pos_and_le_alphaMax hexec.hgen k ω).1 hα_le (hexec.hstep k ω)⟩
  rw [rarcAlphaLow_def]
  exact div_pos (mul_pos two_pos (sub_pos.mpr cfg.hθ_lt_one)) hLH_pos

/-- Second-order R-ARC satisfies Assumption 2.2. -/
theorem IsRARCSecondOrderExecution.satisfiesSuccessBelowThreshold {Ω : Type*} [MeasurableSpace Ω]
    {l d : ℕ} {P : MeasureTheory.Measure Ω} {cfg : GenericAlgConfig d} {κT κS LH ε : ℝ}
    {μ : MeasureTheory.Measure (Matrix (Fin l) (Fin d) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : ℕ → MeasurableSpace Ω}
    {S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ}
    {sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}
    (crit : ℕ → Ω → ℝ) (isTrue : ℕ → Ω → Prop)
    (hexec : IsRARCSecondOrderExecution P cfg κT κS μ f ℱ S sHat x α)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH) :
    SatisfiesSuccessBelowThreshold crit isTrue
      (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω))
      α ε (rarcAlphaLow cfg.θ LH) := by
  rw [satisfiesSuccessBelowThreshold_iff]
  refine ⟨?_, fun k ω _ _ hα_le ↦ isRARCSuccessful_of_α_le hLH hLH_pos
    (alpha_pos_and_le_alphaMax hexec.hgen k ω).1 hα_le
    (isRARCSecondOrderStep_iff.mp (hexec.hstep k ω)).1⟩
  rw [rarcAlphaLow_def]
  exact div_pos (mul_pos two_pos (sub_pos.mpr cfg.hθ_lt_one)) hLH_pos

/-- Dynamic-sketch R-ARC-D satisfies Assumption 2.2. -/
theorem IsRARCDExecution.satisfiesSuccessBelowThreshold {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : MeasureTheory.Measure Ω} {cfg : GenericAlgConfig d} {κT LH ε : ℝ}
    {μ : ∀ m : ℕ, MeasureTheory.Measure (Matrix (Fin m) (Fin d) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : ℕ → MeasurableSpace Ω}
    {l : ℕ → Ω → ℕ}
    {U : ℕ → ∀ m : ℕ, Ω → Matrix (Fin m) (Fin d) ℝ}
    {sHat : ℕ → Ω → ∀ m : ℕ, EuclideanSpace ℝ (Fin m)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}
    (crit : ℕ → Ω → ℝ) (isTrue : ℕ → Ω → Prop)
    (hexec : IsRARCDExecution P cfg κT μ f ℱ l U sHat x α)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH) :
    SatisfiesSuccessBelowThreshold crit isTrue
      (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (U k (l k ω) ω) (sHat k ω (l k ω)))
      α ε (rarcAlphaLow cfg.θ LH) := by
  rw [satisfiesSuccessBelowThreshold_iff]
  refine ⟨?_, fun k ω _ _ hα_le ↦ isRARCSuccessful_of_α_le hLH hLH_pos
    (alpha_pos_and_le_alphaMax hexec.hgen k ω).1 hα_le (hexec.hstep k ω)⟩
  rw [rarcAlphaLow_def]
  exact div_pos (mul_pos two_pos (sub_pos.mpr cfg.hθ_lt_one)) hLH_pos

/-- Pointwise first-order model decrease bound. -/
theorem firstOrderDecreaseFn_le_sub {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin l) (Fin d) ℝ}
    {θ αMax LH εS₂ sMax κT ε α : ℝ} {sHat : EuclideanSpace ℝ (Fin l)}
    (hf : ContDiff ℝ 2 f) (hLH : TauCeti.HasLipschitzHessian LH f)
    (hθ : 0 < θ) (hLH_pos : 0 < LH) (hα_pos : 0 < α) (hα_le : α ≤ αMax)
    (hκT : 0 ≤ κT) (hε : 0 ≤ ε) (hεS₂_lt : εS₂ < 1) (hsMax : 0 < sMax)
    (hstep : IsRARCFirstOrderStep f x S α κT sHat)
    (hsucc : IsRARCSuccessful f θ x S sHat)
    (htrue : IsFirstOrderTrueIter f x S εS₂ sMax)
    (hgrad : ε ≤ ‖gradient f (x + Sᵀ.toEuclideanLin sHat)‖) :
    firstOrderDecreaseFn θ αMax LH εS₂ sMax κT ε α ≤
      f x - f (x + Sᵀ.toEuclideanLin sHat) := by
  set s : EuclideanSpace ℝ (Fin d) := Sᵀ.toEuclideanLin sHat
  have h1m : 0 < 1 - εS₂ := sub_pos.mpr hεS₂_lt
  have hαMax : 0 < αMax := lt_of_lt_of_le hα_pos hα_le
  have hdec := rarc_succ_step_decrease hθ.le hstep hsucc
  have hstep_lb := norm_prolonged_step_sq_ge_of_firstOrderTrue hf hLH hLH_pos hα_pos hκT hε
    hεS₂_lt hsMax hstep htrue hgrad
  have hrpow : ((ε / 2) * min (2 / LH) (((1 / α) * sMax + κT)⁻¹ * Real.sqrt (1 - εS₂))) ^
      ((3 : ℝ) / 2) ≤ ‖s‖ ^ 3 := by
    have h1 := Real.rpow_le_rpow (by positivity) hstep_lb (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have h2 : (‖s‖ ^ 2) ^ ((3 : ℝ) / 2) = ‖s‖ ^ 3 := by
      rw [← Real.rpow_natCast ‖s‖ 2, ← Real.rpow_mul (norm_nonneg s)]
      norm_num
    exact h1.trans_eq h2
  have hmin_eq :
      (ε / 2) ^ ((3 : ℝ) / 2) *
        min ((2 : ℝ) ^ ((3 : ℝ) / 2) / LH ^ ((3 : ℝ) / 2))
          ((Real.sqrt (1 - εS₂) / ((1 / α) * sMax + κT)) ^ ((3 : ℝ) / 2)) =
      ((ε / 2) * min (2 / LH) (((1 / α) * sMax + κT)⁻¹ * Real.sqrt (1 - εS₂))) ^
        ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    have hdiv1 : (2 / LH) ^ ((3 : ℝ) / 2) = (2 : ℝ) ^ ((3 : ℝ) / 2) / LH ^ ((3 : ℝ) / 2) :=
      Real.div_rpow (by norm_num) hLH_pos.le _
    have hdiv2 : ((1 / α) * sMax + κT)⁻¹ * Real.sqrt (1 - εS₂) =
        Real.sqrt (1 - εS₂) / ((1 / α) * sMax + κT) := by ring
    rw [hdiv2, ← hdiv1]
    rcases le_total (2 / LH) (Real.sqrt (1 - εS₂) / ((1 / α) * sMax + κT)) with hle | hle
    · rw [min_eq_left hle,
        min_eq_left (Real.rpow_le_rpow (by positivity) hle (by norm_num))]
    · rw [min_eq_right hle,
        min_eq_right (Real.rpow_le_rpow (by positivity) hle (by norm_num))]
  rw [firstOrderDecreaseFn_def, mul_assoc, hmin_eq]
  have hθ_div : θ / (3 * αMax) ≤ θ / (3 * α) :=
    div_le_div_of_nonneg_left hθ.le (by positivity) (by linarith)
  calc (θ / (3 * αMax)) *
        ((ε / 2) * min (2 / LH) (((1 / α) * sMax + κT)⁻¹ * Real.sqrt (1 - εS₂))) ^
          ((3 : ℝ) / 2)
      ≤ (θ / (3 * αMax)) * ‖s‖ ^ 3 := mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ ≤ (θ / (3 * α)) * ‖s‖ ^ 3 := mul_le_mul_of_nonneg_right hθ_div (by positivity)
    _ ≤ f x - f (x + s) := by linarith

/-- Fixed-dimension R-ARC satisfies Assumption 2.3 with
`firstOrderDecreaseFn`. -/
theorem IsRARCExecution.satisfiesModelDecrease_firstOrder {Ω : Type*} [MeasurableSpace Ω]
    {l d : ℕ} {P : MeasureTheory.Measure Ω} {cfg : GenericAlgConfig d}
    {κT LH ε εS₂ sMax : ℝ} {μ : MeasureTheory.Measure (Matrix (Fin l) (Fin d) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : ℕ → MeasurableSpace Ω}
    {S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ}
    {sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}
    (hexec : IsRARCExecution P cfg κT μ f ℱ S sHat x α)
    (hf : ContDiff ℝ 2 f) (hLH : TauCeti.HasLipschitzHessian LH f)
    (hLH_pos : 0 < LH) (hε : 0 ≤ ε) (hεS₂_lt : εS₂ < 1) (hsMax : 0 < sMax) :
    SatisfiesModelDecrease f (firstOrderCrit f x)
      (fun k ω ↦ IsFirstOrderTrueIter f (x k ω) (S k ω) εS₂ sMax)
      (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω))
      x (fun k ω ↦ (S k ω)ᵀ.toEuclideanLin (sHat k ω)) α
      (firstOrderDecreaseFn cfg.θ cfg.αMax LH εS₂ sMax κT) ε := by
  have h1m : 0 < 1 - εS₂ := sub_pos.mpr hεS₂_lt
  have hθ := cfg.hθ_pos
  have hαMax := cfg.hαMax_pos
  have hκT := hexec.hκT_nonneg
  rw [satisfiesModelDecrease_iff]
  refine ⟨fun z₁ z₂ hz₁ hz₂ ↦ ?_, fun z₁ z₁' z₂ z₂' hz₁ hz₁' hz₂ hz₂' ↦ ?_,
    fun z₁ z₂ hz₁ hz₂ ↦ ?_, fun k ω htrue hsucc hbef ↦ ?_⟩
  · rw [firstOrderDecreaseFn_def]
    have hnn1 : 0 ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) / LH ^ ((3 : ℝ) / 2) := by positivity
    have hnn2 : 0 ≤ (Real.sqrt (1 - εS₂) / ((1 / z₂) * sMax + κT)) ^ ((3 : ℝ) / 2) := by
      have : 0 ≤ Real.sqrt (1 - εS₂) / ((1 / z₂) * sMax + κT) := by positivity
      exact Real.rpow_nonneg this _
    exact mul_nonneg (by positivity) (le_min hnn1 hnn2)
  · rw [firstOrderDecreaseFn_def, firstOrderDecreaseFn_def]
    have hz₁'_pos : 0 < z₁' := lt_of_lt_of_le hz₁ hz₁'
    have hz₂'_pos : 0 < z₂' := lt_of_lt_of_le hz₂ hz₂'
    have hpow1 : (z₁ / 2) ^ ((3 : ℝ) / 2) ≤ (z₁' / 2) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hden_le : (1 / z₂') * sMax + κT ≤ (1 / z₂) * sMax + κT := by
      have : 1 / z₂' ≤ 1 / z₂ := one_div_le_one_div_of_le hz₂ hz₂'
      nlinarith
    have hfrac : Real.sqrt (1 - εS₂) / ((1 / z₂) * sMax + κT) ≤
        Real.sqrt (1 - εS₂) / ((1 / z₂') * sMax + κT) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden_le
    have hmin_le :
        min ((2 : ℝ) ^ ((3 : ℝ) / 2) / LH ^ ((3 : ℝ) / 2))
            ((Real.sqrt (1 - εS₂) / ((1 / z₂) * sMax + κT)) ^ ((3 : ℝ) / 2)) ≤
        min ((2 : ℝ) ^ ((3 : ℝ) / 2) / LH ^ ((3 : ℝ) / 2))
            ((Real.sqrt (1 - εS₂) / ((1 / z₂') * sMax + κT)) ^ ((3 : ℝ) / 2)) :=
      min_le_min_left _ (Real.rpow_le_rpow (by positivity) hfrac (by norm_num))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hmin_le
      (le_min (by positivity) (by positivity)) (by positivity)
  · rw [firstOrderDecreaseFn_def]
    exact mul_pos (by positivity) (lt_min (by positivity) (by positivity))
  · have hα := alpha_pos_and_le_alphaMax hexec.hgen k ω
    have hcrit : ε < ‖gradient f (x k ω + (S k ω)ᵀ.toEuclideanLin (sHat k ω))‖ := by
      have h := beforeCriticality_iff.mp hbef k le_rfl
      rw [firstOrderCrit_apply, (hexec.hgen.hx_succ k ω).1 hsucc] at h
      exact h
    exact firstOrderDecreaseFn_le_sub hf hLH hθ hLH_pos hα.1 hα.2 hκT hε hεS₂_lt hsMax
      (hexec.hstep k ω) hsucc htrue hcrit.le

/-! ### 4. Subspace negative-curvature and sparse-Hessian step-size lower bounds -/

private lemma exists_unit_eigenvector_minSymmEigenvalue {l : ℕ} (hl : 1 ≤ l)
    {A : Matrix (Fin l) (Fin l) ℝ} (hA : A.IsHermitian) :
    ∃ y : EuclideanSpace ℝ (Fin l), ‖y‖ = 1 ∧
      ⟪y, A.toEuclideanLin y⟫_ℝ = minSymmEigenvalue A := by
  have hl_pos : 0 < l := Nat.lt_of_lt_of_le Nat.zero_lt_one hl
  rw [minSymmEigenvalue_eq_eigenvaluesInc hA hl_pos, Matrix.IsHermitian.eigenvaluesInc_def]
  set i0 : Fin (Fintype.card (Fin l)) := ⟨0, by simpa using hl_pos⟩
  set j : Fin l := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin l)))) i0.rev
  refine ⟨hA.eigenvectorBasis j, hA.eigenvectorBasis.orthonormal.1 j, ?_⟩
  have heig : A.toEuclideanLin (hA.eigenvectorBasis j) =
      (hA.eigenvalues j) • hA.eigenvectorBasis j := by
    ext a
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrFun (hA.mulVec_eigenvectorBasis j) a
  rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 j,
    one_pow, mul_one, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]

/-- Subspace negative-curvature step-size lower bound:
if `1 ≤ l`, `f` is `C²` at `x`, `‖S‖ ≤ sMax`, `ŝ` satisfies the second-order R-ARC condition, and
`λ_min(S ∇²f(x) Sᵀ) < -ε_H`, then `‖Sᵀ ŝ‖ ≥ ε_H (2 S_max² / α + κ_S)⁻¹`. -/
theorem norm_prolonged_step_ge_of_subspaceHess_neg {l d : ℕ} (hl : 1 ≤ l)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin l) (Fin d) ℝ} {α κT κS εH sMax : ℝ}
    {sHat : EuclideanSpace ℝ (Fin l)}
    (hf : ContDiffAt ℝ 2 f x) (hα_pos : 0 < α) (hκS : 0 ≤ κS) (hεH : 0 < εH)
    (hsMax : 0 < sMax) (hS_le : ‖S‖ ≤ sMax)
    (hstep : IsRARCSecondOrderStep f x S α κT κS sHat)
    (hneg : minSymmEigenvalue (S * hessianMatrix f x * Sᵀ) < -εH) :
    εH * (2 * sMax ^ 2 / α + κS)⁻¹ ≤ ‖Sᵀ.toEuclideanLin sHat‖ := by
  rw [isRARCSecondOrderStep_iff] at hstep
  have hH_herm : (S * hessianMatrix f x * Sᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_conj_hessianMatrix hf S
  obtain ⟨y, hy_norm, hy_eig⟩ := exists_unit_eigenvector_minSymmEigenvalue hl hH_herm
  set s : EuclideanSpace ℝ (Fin d) := Sᵀ.toEuclideanLin sHat
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hcurv := hstep.2 y
    rw [hessianMatrix_cubicRegModel_of_eq_zero hf S α hs0] at hcurv
    change -κS * ‖s‖ * ‖y‖ ^ 2 ≤ ⟪y, (S * hessianMatrix f x * Sᵀ).toEuclideanLin y⟫_ℝ at hcurv
    rw [hs0, norm_zero, mul_zero, zero_mul, hy_eig] at hcurv
    linarith
  have hcurv := hstep.2 y
  rw [inner_hessianMatrix_cubicRegModel hf S α hs_ne y, hy_eig, hy_norm, one_pow, mul_one] at hcurv
  have hSTy : ‖Sᵀ.toEuclideanLin y‖ ≤ sMax := by
    calc ‖Sᵀ.toEuclideanLin y‖ ≤ ‖Sᵀ‖ * ‖y‖ := norm_toEuclideanLin_le Sᵀ y
      _ = ‖S‖ * 1 := by rw [norm_transpose_eq, hy_norm]
      _ ≤ sMax := by linarith
  have hSSTs : ‖(S * Sᵀ).toEuclideanLin sHat‖ ≤ sMax * ‖s‖ := by
    rw [toEuclideanLin_mul_apply]
    exact (norm_toEuclideanLin_le S s).trans (mul_le_mul_of_nonneg_right hS_le (norm_nonneg s))
  have hCS : ⟪(S * Sᵀ).toEuclideanLin sHat, y⟫_ℝ ^ 2 ≤ sMax ^ 2 * ‖s‖ ^ 2 := by
    have h1 : |⟪(S * Sᵀ).toEuclideanLin sHat, y⟫_ℝ| ≤ ‖(S * Sᵀ).toEuclideanLin sHat‖ := by
      simpa [hy_norm] using abs_real_inner_le_norm ((S * Sᵀ).toEuclideanLin sHat) y
    calc ⟪(S * Sᵀ).toEuclideanLin sHat, y⟫_ℝ ^ 2
        = |⟪(S * Sᵀ).toEuclideanLin sHat, y⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ ‖(S * Sᵀ).toEuclideanLin sHat‖ ^ 2 := by
          nlinarith [abs_nonneg ⟪(S * Sᵀ).toEuclideanLin sHat, y⟫_ℝ]
      _ ≤ (sMax * ‖s‖) ^ 2 := by nlinarith [norm_nonneg ((S * Sᵀ).toEuclideanLin sHat)]
      _ = sMax ^ 2 * ‖s‖ ^ 2 := by ring
  have hns_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  have hTerm1 : ‖s‖⁻¹ * ⟪(S * Sᵀ).toEuclideanLin sHat, y⟫_ℝ ^ 2 ≤ sMax ^ 2 * ‖s‖ := by
    calc ‖s‖⁻¹ * ⟪(S * Sᵀ).toEuclideanLin sHat, y⟫_ℝ ^ 2
        ≤ ‖s‖⁻¹ * (sMax ^ 2 * ‖s‖ ^ 2) := mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = sMax ^ 2 * ‖s‖ := by field_simp [hns_pos.ne']
  have hTerm2 : ‖s‖ * ‖Sᵀ.toEuclideanLin y‖ ^ 2 ≤ sMax ^ 2 * ‖s‖ := by
    have hsq : ‖Sᵀ.toEuclideanLin y‖ ^ 2 ≤ sMax ^ 2 := by
      nlinarith [norm_nonneg (Sᵀ.toEuclideanLin y)]
    calc ‖s‖ * ‖Sᵀ.toEuclideanLin y‖ ^ 2 ≤ ‖s‖ * sMax ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hns_pos.le
      _ = sMax ^ 2 * ‖s‖ := by ring
  have hQuad :
      (1 / α) * (‖s‖⁻¹ * ⟪(S * Sᵀ).toEuclideanLin sHat, y⟫_ℝ ^ 2 +
          ‖s‖ * ‖Sᵀ.toEuclideanLin y‖ ^ 2) ≤ (2 * sMax ^ 2 / α) * ‖s‖ := by
    calc (1 / α) * (‖s‖⁻¹ * ⟪(S * Sᵀ).toEuclideanLin sHat, y⟫_ℝ ^ 2 +
            ‖s‖ * ‖Sᵀ.toEuclideanLin y‖ ^ 2)
        ≤ (1 / α) * (sMax ^ 2 * ‖s‖ + sMax ^ 2 * ‖s‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hTerm1 hTerm2) (by positivity)
      _ = (2 * sMax ^ 2 / α) * ‖s‖ := by ring
  have hBound : εH ≤ (2 * sMax ^ 2 / α + κS) * ‖s‖ := by
    change -κS * ‖s‖ ≤ minSymmEigenvalue (S * hessianMatrix f x * Sᵀ) +
      (1 / α) * (‖s‖⁻¹ * ⟪(S * Sᵀ).toEuclideanLin sHat, y⟫_ℝ ^ 2 +
        ‖s‖ * ‖Sᵀ.toEuclideanLin y‖ ^ 2) at hcurv
    linarith
  have hDenPos : 0 < 2 * sMax ^ 2 / α + κS := by positivity
  rw [← mul_le_mul_iff_right₀ hDenPos]
  have hmul : (2 * sMax ^ 2 / α + κS) * (εH * (2 * sMax ^ 2 / α + κS)⁻¹) = εH := by
    field_simp [hDenPos.ne']
  linarith

/-- Sparse-Hessian step-size lower bound (`\label{spHessLem}`, Appendix B): when `κ_T = 0`,
`0 < α ≤ α_max`, and the iteration is sparse-Hessian `(ε_S, S_max)`-true,
`‖Sᵀ ŝ‖ ≥ α √(√(1 - ε_S) ε / (3 S_max α_max))`. -/
theorem norm_prolonged_step_ge_of_sparseHessian {l d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin l) (Fin d) ℝ} {α αMax ε εS sMax : ℝ}
    {sHat : EuclideanSpace ℝ (Fin l)}
    (hf : ContDiffAt ℝ 2 f x) (hε : 0 < ε) (hεS_lt : εS < 1)
    (hsMax : 0 < sMax) (hα_pos : 0 < α) (hα_le : α ≤ αMax)
    (hstep : IsRARCFirstOrderStep f x S α 0 sHat)
    (htrue : IsSparseHessianTrueIter f x S αMax ε εS sMax) :
    α * Real.sqrt (Real.sqrt (1 - εS) * ε / (3 * sMax * αMax)) ≤
      ‖Sᵀ.toEuclideanLin sHat‖ := by
  rw [isRARCFirstOrderStep_iff] at hstep
  rw [isSparseHessianTrueIter_iff] at htrue
  set s : EuclideanSpace ℝ (Fin d) := Sᵀ.toEuclideanLin sHat
  set b : ℝ := ‖S * hessianMatrix f x‖
  set r : ℝ := α * Real.sqrt (Real.sqrt (1 - εS) * ε / (3 * sMax * αMax))
  have h1m : 0 < 1 - εS := sub_pos.mpr hεS_lt
  have hαMax : 0 < αMax := lt_of_lt_of_le hα_pos hα_le
  have hgrad0 : cubicRegModelGradVec f x S α sHat = 0 := by
    have hnorm0 : ‖gradient (cubicRegModel f x S α) sHat‖ ≤ 0 := by simpa using hstep.2
    rw [gradient_cubicRegModel hf S α sHat] at hnorm0
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
  have hSg_eq : S.toEuclideanLin (gradient f x) =
      -((S * hessianMatrix f x).toEuclideanLin s + ((1 / α) * ‖s‖) • S.toEuclideanLin s) := by
    have h := hgrad0
    rw [cubicRegModelGradVec_def, toEuclideanLin_mul_apply (S * hessianMatrix f x) Sᵀ,
      toEuclideanLin_mul_apply S Sᵀ, add_assoc] at h
    exact eq_neg_of_add_eq_zero_left h
  have hSg_ub : ‖S.toEuclideanLin (gradient f x)‖ ≤ (sMax / α) * ‖s‖ ^ 2 + b * ‖s‖ := by
    rw [hSg_eq, norm_neg]
    have htri := norm_add_le ((S * hessianMatrix f x).toEuclideanLin s)
      (((1 / α) * ‖s‖) • S.toEuclideanLin s)
    have h1 := norm_toEuclideanLin_le (S * hessianMatrix f x) s
    have h2 : ‖((1 / α) * ‖s‖) • S.toEuclideanLin s‖ ≤ (sMax / α) * ‖s‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (1 / α) * ‖s‖ * ‖S.toEuclideanLin s‖
          ≤ (1 / α) * ‖s‖ * (‖S‖ * ‖s‖) := by gcongr; exact norm_toEuclideanLin_le S s
        _ ≤ (1 / α) * ‖s‖ * (sMax * ‖s‖) := by gcongr; exact htrue.2.2
        _ = (sMax / α) * ‖s‖ ^ 2 := by ring
    linarith
  have hSg_lb : Real.sqrt (1 - εS) * ε ≤ ‖S.toEuclideanLin (gradient f x)‖ :=
    le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt h1m.le]; exact htrue.2.1) (norm_nonneg _)
  have hQuad : Real.sqrt (1 - εS) * ε ≤ (sMax / α) * ‖s‖ ^ 2 + b * ‖s‖ := hSg_lb.trans hSg_ub
  by_contra hlt
  push Not at hlt
  have hlt_sq : ‖s‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg s]
  have hr_sq : r ^ 2 = α ^ 2 * (Real.sqrt (1 - εS) * ε / (3 * sMax * αMax)) := by
    dsimp [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hterm1 : (sMax / α) * ‖s‖ ^ 2 < (α / (3 * αMax)) * Real.sqrt (1 - εS) * ε := by
    have h1 := mul_lt_mul_of_pos_left hlt_sq (div_pos hsMax hα_pos)
    rw [hr_sq] at h1
    have heq : (sMax / α) * (α ^ 2 * (Real.sqrt (1 - εS) * ε / (3 * sMax * αMax))) =
        (α / (3 * αMax)) * Real.sqrt (1 - εS) * ε := by
      field_simp [hsMax.ne', hα_pos.ne', hαMax.ne']
    linarith
  have hterm2 : b * ‖s‖ ≤ (2 * α / (3 * αMax)) * Real.sqrt (1 - εS) * ε := by
    have hprod : sparseHessianConst εS sMax αMax * Real.sqrt ε * r =
        (2 * α / (3 * αMax)) * Real.sqrt (1 - εS) * ε := by
      rw [sparseHessianConst_def]; dsimp [r]
      set L := Real.sqrt (4 * Real.sqrt (1 - εS) * sMax / (3 * αMax)) * Real.sqrt ε *
          (α * Real.sqrt (Real.sqrt (1 - εS) * ε / (3 * sMax * αMax)))
      set R := (2 * α / (3 * αMax)) * Real.sqrt (1 - εS) * ε
      have hsq_eq : L ^ 2 = R ^ 2 := by
        dsimp [L, R]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hε.le,
          Real.sq_sqrt (by positivity)]
        field_simp [hsMax.ne', hαMax.ne']; ring
      have hL : 0 ≤ L := by dsimp [L]; positivity
      have hR : 0 ≤ R := by dsimp [R]; positivity
      nlinarith [sq_nonneg (L - R)]
    have hsc_nn : 0 ≤ sparseHessianConst εS sMax αMax * Real.sqrt ε := by
      rw [sparseHessianConst_def]; positivity
    exact (mul_le_mul htrue.1 hlt.le (norm_nonneg s) hsc_nn).trans_eq hprod
  have hsum : (sMax / α) * ‖s‖ ^ 2 + b * ‖s‖ < (α / αMax) * Real.sqrt (1 - εS) * ε := by
    have : (α / (3 * αMax)) * Real.sqrt (1 - εS) * ε +
        (2 * α / (3 * αMax)) * Real.sqrt (1 - εS) * ε =
        (α / αMax) * Real.sqrt (1 - εS) * ε := by ring
    linarith
  have hle1 : (α / αMax) * Real.sqrt (1 - εS) * ε ≤ Real.sqrt (1 - εS) * ε := by
    have hdiv : α / αMax ≤ 1 := (div_le_one hαMax).mpr hα_le
    have hpos : 0 ≤ Real.sqrt (1 - εS) * ε := by positivity
    calc (α / αMax) * Real.sqrt (1 - εS) * ε
        = (α / αMax) * (Real.sqrt (1 - εS) * ε) := by ring
      _ ≤ 1 * (Real.sqrt (1 - εS) * ε) := mul_le_mul_of_nonneg_right hdiv hpos
      _ = Real.sqrt (1 - εS) * ε := one_mul _
  linarith

/-! ### 5. Low-rank function characterization and Hessian rank bound -/

private lemma exists_sup_subspace_finrank_eq {d r : ℕ}
    (T0 : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hT0 : Module.finrank ℝ T0 ≤ r) (hr : r ≤ d) :
    ∃ T : Submodule ℝ (EuclideanSpace ℝ (Fin d)), T0 ≤ T ∧ Module.finrank ℝ T = r := by
  have hdim_orth : Module.finrank ℝ T0 + Module.finrank ℝ (T0ᗮ : Submodule ℝ _) = d := by
    simpa [finrank_euclideanSpace] using Submodule.finrank_add_finrank_orthogonal T0
  set k : ℕ := r - Module.finrank ℝ T0
  have hk : k ≤ Module.finrank ℝ (T0ᗮ : Submodule ℝ _) := by omega
  let b := stdOrthonormalBasis ℝ (T0ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
  let v : Fin k → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ (b ⟨i.1, lt_of_lt_of_le i.2 hk⟩ : EuclideanSpace ℝ (Fin d))
  have hv_li : LinearIndependent ℝ v := by
    have h1 : LinearIndependent ℝ (fun i : Fin k ↦ b ⟨i.1, lt_of_lt_of_le i.2 hk⟩) :=
      b.toBasis.linearIndependent.comp (fun i : Fin k ↦ (⟨i.1, lt_of_lt_of_le i.2 hk⟩ :
        Fin (Module.finrank ℝ (T0ᗮ : Submodule ℝ _)))) (fun _ _ h ↦ Fin.ext (by simpa using h))
    exact h1.map' (T0ᗮ).subtype (Submodule.ker_subtype _)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range v)
  have hW_le : W ≤ T0ᗮ := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b _).2)
  have hW_dim : Module.finrank ℝ W = k := by
    simpa [W, Fintype.card_fin] using finrank_span_eq_card hv_li
  have hdisj : T0 ⊓ W = ⊥ := (T0.orthogonal_disjoint.mono_right hW_le).eq_bot
  refine ⟨T0 ⊔ W, le_sup_left, ?_⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq T0 W
  rw [hdisj, finrank_bot, add_zero, hW_dim] at hsup
  omega

/-- Matrix-composition characterization of `HasSubspaceVariation f r`: for `r ≤ d`, `f` varies
only within an `r`-dimensional
subspace if and only if `f(x) = σ(A x)` for some `A ∈ ℝ^{r × d}` and `σ : ℝ^r → ℝ`. -/
theorem hasSubspaceVariation_iff_exists_matrix_comp {d r : ℕ} (hr : r ≤ d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasSubspaceVariation f r ↔
      ∃ (A : Matrix (Fin r) (Fin d) ℝ) (σ : EuclideanSpace ℝ (Fin r) → ℝ),
        ∀ x, f x = σ (A.toEuclideanLin x) := by
  rw [hasSubspaceVariation_iff]
  constructor
  · rintro ⟨_, T, hT_dim, hT_inv⟩
    let bT : OrthonormalBasis (Fin r) ℝ T := stdOrthonormalBasis ℝ T |>.reindex (finCongr hT_dim)
    let A : Matrix (Fin r) (Fin d) ℝ :=
      Matrix.of fun i j ↦ (bT i : EuclideanSpace ℝ (Fin d)) j
    let σ : EuclideanSpace ℝ (Fin r) → ℝ :=
      fun y ↦ f (∑ i : Fin r, y i • (bT i : EuclideanSpace ℝ (Fin d)))
    refine ⟨A, σ, fun x ↦ ?_⟩
    have hfx : f x = f (T.starProjection x) := by
      conv_lhs => rw [show x = T.starProjection x + (x - T.starProjection x) by abel]
      exact hT_inv _ (T.starProjection_apply_mem x) _ (T.sub_starProjection_mem_orthogonal x)
    rw [hfx]
    dsimp [σ]
    congr 1
    have hrepr : (T.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d)) =
        ∑ i : Fin r, ⟪bT i, T.orthogonalProjectionOnto x⟫_ℝ •
          (bT i : EuclideanSpace ℝ (Fin d)) := by
      have h := congrArg T.subtype (bT.sum_repr' (T.orthogonalProjectionOnto x)).symm
      simpa only [map_sum, map_smul, Submodule.coe_subtype] using h
    rw [T.starProjection_apply, hrepr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hinner : ⟪bT i, T.orthogonalProjectionOnto x⟫_ℝ =
        ⟪(bT i : EuclideanSpace ℝ (Fin d)), x⟫_ℝ := by
      change ⟪(bT i : EuclideanSpace ℝ (Fin d)), T.starProjection x⟫_ℝ =
        ⟪(bT i : EuclideanSpace ℝ (Fin d)), x⟫_ℝ
      have horth : ⟪(bT i : EuclideanSpace ℝ (Fin d)), x - T.starProjection x⟫_ℝ = 0 :=
        T.sub_starProjection_mem_orthogonal x _ (bT i).2
      rw [inner_sub_right, sub_eq_zero] at horth
      exact horth.symm
    rw [hinner]
    change ∑ j : Fin d, x.ofLp j * (bT i : EuclideanSpace ℝ (Fin d)).ofLp j =
      ∑ j : Fin d, A i j * x.ofLp j
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · rintro ⟨A, σ, hcomp⟩
    refine ⟨hr, ?_⟩
    set K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.ker A.toEuclideanLin
    set T0 : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Kᗮ
    have hT0_le : Module.finrank ℝ T0 ≤ r := by
      have hker := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
      have hcomp_dim := Submodule.finrank_add_finrank_orthogonal K
      have hrng : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) ≤ r :=
        (Submodule.finrank_le _).trans_eq (by simp [finrank_euclideanSpace])
      change Module.finrank ℝ (LinearMap.range A.toEuclideanLin) + Module.finrank ℝ K =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) at hker
      change Module.finrank ℝ K + Module.finrank ℝ T0 =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) at hcomp_dim
      omega
    obtain ⟨T, hT0_sub, hT_dim⟩ := exists_sup_subspace_finrank_eq T0 hT0_le hr
    refine ⟨T, hT_dim, fun xT _ xPerp hxPerp ↦ ?_⟩
    have hxK : xPerp ∈ K :=
      ((Submodule.orthogonal_le hT0_sub).trans_eq K.orthogonal_orthogonal) hxPerp
    rw [hcomp (xT + xPerp), hcomp xT, map_add, LinearMap.mem_ker.mp hxK, add_zero]

/-- Complete characterization of effective rank `r`:
`f` has effective rank `r` if and only if `r` is the minimal dimension `≤ d` admitting a
factorization `f(x) = σ(A x)` with `A ∈ ℝ^{r × d}` and `σ : ℝ^r → ℝ`. -/
theorem hasEffectiveRank_iff_exists_matrix_comp_minimal {d r : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasEffectiveRank f r ↔
      (r ≤ d ∧ ∃ (A : Matrix (Fin r) (Fin d) ℝ) (σ : EuclideanSpace ℝ (Fin r) → ℝ),
        ∀ x, f x = σ (A.toEuclideanLin x)) ∧
      ∀ q < r, ¬ (q ≤ d ∧ ∃ (A : Matrix (Fin q) (Fin d) ℝ) (σ : EuclideanSpace ℝ (Fin q) → ℝ),
        ∀ x, f x = σ (A.toEuclideanLin x)) := by
  rw [hasEffectiveRank_iff]
  constructor
  · rintro ⟨hr_var, hmin⟩
    have hrd : r ≤ d := (hasSubspaceVariation_iff.mp hr_var).1
    refine ⟨⟨hrd, (hasSubspaceVariation_iff_exists_matrix_comp hrd f).mp hr_var⟩, ?_⟩
    rintro q hq ⟨hqd, hex⟩
    exact absurd (hmin q ((hasSubspaceVariation_iff_exists_matrix_comp hqd f).mpr hex))
      (not_le_of_gt hq)
  · rintro ⟨⟨hrd, hex⟩, hno⟩
    refine ⟨(hasSubspaceVariation_iff_exists_matrix_comp hrd f).mpr hex, fun q hq_var ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hqd : q ≤ d := (hasSubspaceVariation_iff.mp hq_var).1
    exact hno q hlt ⟨hqd, (hasSubspaceVariation_iff_exists_matrix_comp hqd f).mp hq_var⟩

/-- Hessian rank bound for functions varying on an `r`-dimensional subspace: if
`HasSubspaceVariation f r` and `f` is `C²`, then
`rank(∇²f(x)) ≤ r` for all `x ∈ ℝ^d`. -/
theorem hessianMatrix_rank_le_of_hasSubspaceVariation {d r : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hvar : HasSubspaceVariation f r)
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    (hessianMatrix f x).rank ≤ r := by
  obtain ⟨_, T, hT_dim, hT_inv⟩ := hasSubspaceVariation_iff.mp hvar
  have hcomp : ∀ y : EuclideanSpace ℝ (Fin d), f y = f (T.starProjection y) := fun y ↦ by
    conv_lhs => rw [show y = T.starProjection y + (y - T.starProjection y) by abel]
    exact hT_inv _ (T.starProjection_apply_mem y) _ (T.sub_starProjection_mem_orthogonal y)
  have hgrad_mem : ∀ y : EuclideanSpace ℝ (Fin d), gradient f y ∈ T := fun y ↦ by
    have hdiff := hf.differentiable two_ne_zero (T.starProjection y)
    have hchain := (hdiff.hasFDerivAt.comp y T.starProjection.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ hcomp z)
    have hfderiv_eq := hchain.fderiv
    have horth : gradient f y ∈ Tᗮᗮ := by
      intro w hw
      have hPw : T.starProjection w = 0 :=
        Submodule.eq_starProjection_of_mem_orthogonal (K := T) (u := w) (v := 0)
          T.zero_mem (by simpa using hw)
      have h0 : fderiv ℝ f y w = 0 := by
        rw [hfderiv_eq, ContinuousLinearMap.comp_apply, hPw, map_zero]
      have h1 : ⟪gradient f y, w⟫_ℝ = fderiv ℝ f y w := by
        rw [← toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
      rw [real_inner_comm, h1, h0]
    rwa [T.orthogonal_orthogonal] at horth
  have hrange : LinearMap.range (hessianMatrix f x).toEuclideanLin ≤ T := by
    rintro _ ⟨v, rfl⟩
    rw [toEuclideanLin_hessianMatrix]
    have hdiff_g : HasFDerivAt (gradient f) (TauCeti.hessianOperator f x) x :=
      hf.contDiffAt.hasFDerivAt_gradient
    have hcomp_g : (fun z ↦ T.starProjection (gradient f z)) = gradient f :=
      funext fun z ↦ Submodule.starProjection_eq_self_iff.mpr (hgrad_mem z)
    have hchain_g : HasFDerivAt (gradient f)
        (T.starProjection.comp (TauCeti.hessianOperator f x)) x := by
      rw [← hcomp_g]
      exact T.starProjection.hasFDerivAt.comp x hdiff_g
    rw [hdiff_g.unique hchain_g, ContinuousLinearMap.comp_apply]
    exact T.starProjection_apply_mem _
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact (Submodule.finrank_mono hrange).trans_eq hT_dim

/-- Hessian rank bound for functions of effective rank `r`:
if `HasEffectiveRank f r` and `f` is `C²`, then `rank(∇²f(x)) ≤ r` for all `x ∈ ℝ^d`. -/
theorem hessianMatrix_rank_le_of_hasEffectiveRank {d r : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hrank : HasEffectiveRank f r)
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    (hessianMatrix f x).rank ≤ r :=
  hessianMatrix_rank_le_of_hasSubspaceVariation (hasEffectiveRank_iff.mp hrank).1 hf x

end Papers.arxiv_2501_09734
