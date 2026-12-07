module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Sasfi, Ivan Markovsky, Alberto
   Padoan, Florian Dörfler, "Gaussian behaviors: representations and data-driven control",
   arXiv:2504.15838 (v2), https://arxiv.org/abs/2504.15838, DOI:
   https://doi.org/10.1109/CDC57313.2025.11312426. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15838.Defs
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Data-Driven Predictive Control with Gaussian Behaviors

This module formalizes Section IV of András Sasfi, Ivan Markovsky,
Alberto Padoan, and Florian Dörfler, *"Gaussian behaviors: representations and data-driven
control"* (`arXiv:2504.15838v2`).

## Main declarations

- **Certainty-equivalence control and SPC equivalence**:
  - `Papers.arxiv_2504_15838.spcPredictedOutput`: Subspace predictor
    `ŷ_f = Y_f [W_p; U_f]† [w_ini; u_f]`.
  - `Papers.arxiv_2504_15838.spcObjective` and `Papers.arxiv_2504_15838.ceObjective`:
    Deterministic SPC cost and certainty-equivalence expected Gaussian cost.
  - `Papers.arxiv_2504_15838.ceObjective_eq_spcObjective_add_const` and
    `Papers.arxiv_2504_15838.isMinOn_ceObjective_iff_isMinOn_spcObjective`: Equivalence of
    certainty-equivalence control and SPC up to the constant `tr(Q S_pred)`.
- **Distributionally optimistic control and DeePC equivalence**:
  - `Papers.arxiv_2504_15838.deepcProjectedReg`: Projected `ℓ₂²` regularizer
    `h(g) = ‖(I - Π) g‖₂²` with `Π = Z† Z`.
  - `Papers.arxiv_2504_15838.deepcObjective` and
    `Papers.arxiv_2504_15838.optimisticObjective`: Regularized DeePC objective and
    KL-regularized distributionally optimistic objective.
  - `Papers.arxiv_2504_15838.deepcProjectedReg_decomp`: Orthogonal decomposition
    `h(g) = h(g_part) + ‖g_hom‖₂²` along `im(Wᵀ) ⊕ ker(W)`.
  - `Papers.arxiv_2504_15838.deepcProjectedReg_part_eq_klDiv`: Schur-complement identity
    relating `h(W† w)` to `D_KL(𝒩(y_f, S_pred) ‖ 𝒩(μ̂_pred, Ŝ_pred))`.
  - `Papers.arxiv_2504_15838.thm_deepc_eqv`: Theorem 1 establishing equivalence between
    regularized DeePC and distributionally optimistic predictive control with `λ = λ_g (2 / D)`.
- **Distributionally robust control and convex reformulation**:
  - `Papers.arxiv_2504_15838.drcInnerLagrangian` and
    `Papers.arxiv_2504_15838.drcWorstCaseMean`: Inner Lagrangian and worst-case Gaussian mean
    `μ⋆ = ((λ / 2) Ŝ_pred⁻¹ - Q)⁻¹ ((λ / 2) Ŝ_pred⁻¹ μ̂_pred - Q y_ref)`.
  - `Papers.arxiv_2504_15838.drcInner_le_drcInnerLagrangian_worstCaseMean` and
    `Papers.arxiv_2504_15838.thm_final`: Theorem 2 upper-bounding the minimax distributionally
    robust control cost via the dual of the inner maximization problem.
  - `Papers.arxiv_2504_15838.drc_final_opt_eq_final_cvx`,
    `Papers.arxiv_2504_15838.drcRobustHessian`,
    `Papers.arxiv_2504_15838.drc_final_cvx_quadratic_hessian`, and
    `Papers.arxiv_2504_15838.convexOn_drc_final_cvx`: Completed-square reformulation,
    quadratic matrix expansion, and convexity under positive semidefiniteness.

## Formalization Notes

- In `main.tex:578`, `593–594`, and `606–607`, the `1/2` factor from
  `D_KL(𝒩(μ, S_pred) ‖ 𝒩(μ̂_pred, Ŝ_pred)) = (1/2) ‖μ - μ̂_pred‖_{Ŝ_pred⁻¹}² + c` is omitted when
  differentiating the Lagrangian, writing `λ Ŝ_pred⁻¹` instead of `(λ / 2) Ŝ_pred⁻¹` (and `λ²`
  instead of `λ² / 4` in the quadratic matrix); `drcWorstCaseMean`, `drc_final_opt_eq_final_cvx`,
  and `drcRobustHessian` use the exact factor `λ / 2` (and `λ² / 4`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder ENNReal

namespace Papers.arxiv_2504_15838

section CertaintyEquivalence

variable {ι_ini ι_u ι_y : Type*} [Fintype ι_ini] [DecidableEq ι_ini]
  [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_y] [DecidableEq ι_y] {D : ℕ}

/-- Subspace predictor output trajectory `ŷ_f = Y_f [W_p; U_f]† [w_ini; u_f]`. -/
@[expose] noncomputable def spcPredictedOutput
    (W_p : Matrix ι_ini (Fin D) ℝ) (U_f : Matrix ι_u (Fin D) ℝ)
    (Y_f : Matrix ι_y (Fin D) ℝ)
    (w_ini : EuclideanSpace ℝ ι_ini) (u_f : EuclideanSpace ℝ ι_u) :
    EuclideanSpace ℝ ι_y :=
  (Y_f * (Matrix.fromRows W_p U_f).pinv).toEuclideanLin
    ((EuclideanSpace.sumEquivProd).symm (w_ini, u_f))

omit [Fintype ι_y] [DecidableEq ι_y] in
/-- Definitional unfolding of `spcPredictedOutput`. -/
theorem spcPredictedOutput_def
    (W_p : Matrix ι_ini (Fin D) ℝ) (U_f : Matrix ι_u (Fin D) ℝ)
    (Y_f : Matrix ι_y (Fin D) ℝ)
    (w_ini : EuclideanSpace ℝ ι_ini) (u_f : EuclideanSpace ℝ ι_u) :
    spcPredictedOutput W_p U_f Y_f w_ini u_f =
      (Y_f * (Matrix.fromRows W_p U_f).pinv).toEuclideanLin
        ((EuclideanSpace.sumEquivProd).symm (w_ini, u_f)) := rfl

/-- Deterministic Subspace Predictive Control (SPC) objective. -/
@[expose] noncomputable def spcObjective
    (R : Matrix ι_u ι_u ℝ) (Q : Matrix ι_y ι_y ℝ)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (W_p : Matrix ι_ini (Fin D) ℝ) (U_f : Matrix ι_u (Fin D) ℝ)
    (Y_f : Matrix ι_y (Fin D) ℝ)
    (w_ini : EuclideanSpace ℝ ι_ini) (u_f : EuclideanSpace ℝ ι_u) : ℝ :=
  controlCost R Q u_ref y_ref u_f (spcPredictedOutput W_p U_f Y_f w_ini u_f)

/-- Definitional unfolding of `spcObjective`. -/
theorem spcObjective_def
    (R : Matrix ι_u ι_u ℝ) (Q : Matrix ι_y ι_y ℝ)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (W_p : Matrix ι_ini (Fin D) ℝ) (U_f : Matrix ι_u (Fin D) ℝ)
    (Y_f : Matrix ι_y (Fin D) ℝ)
    (w_ini : EuclideanSpace ℝ ι_ini) (u_f : EuclideanSpace ℝ ι_u) :
    spcObjective R Q u_ref y_ref W_p U_f Y_f w_ini u_f =
      controlCost R Q u_ref y_ref u_f (spcPredictedOutput W_p U_f Y_f w_ini u_f) := rfl

/-- Certainty-equivalence stochastic predictive control objective. -/
@[expose] noncomputable def ceObjective
    (R : Matrix ι_u ι_u ℝ) (Q : Matrix ι_y ι_y ℝ)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (W_p : Matrix ι_ini (Fin D) ℝ) (U_f : Matrix ι_u (Fin D) ℝ)
    (Y_f : Matrix ι_y (Fin D) ℝ)
    (w_ini : EuclideanSpace ℝ ι_ini) (S_pred : Matrix ι_y ι_y ℝ)
    (u_f : EuclideanSpace ℝ ι_u) : ℝ :=
  expectedControlCost R Q u_ref y_ref u_f
    (spcPredictedOutput W_p U_f Y_f w_ini u_f) S_pred

/-- Definitional unfolding of `ceObjective`. -/
theorem ceObjective_def
    (R : Matrix ι_u ι_u ℝ) (Q : Matrix ι_y ι_y ℝ)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (W_p : Matrix ι_ini (Fin D) ℝ) (U_f : Matrix ι_u (Fin D) ℝ)
    (Y_f : Matrix ι_y (Fin D) ℝ)
    (w_ini : EuclideanSpace ℝ ι_ini) (S_pred : Matrix ι_y ι_y ℝ)
    (u_f : EuclideanSpace ℝ ι_u) :
    ceObjective R Q u_ref y_ref W_p U_f Y_f w_ini S_pred u_f =
      expectedControlCost R Q u_ref y_ref u_f
        (spcPredictedOutput W_p U_f Y_f w_ini u_f) S_pred := rfl

/-- The certainty-equivalence objective differs from the deterministic SPC objective only by the
input-independent trace term `tr(Q S_pred)` (`main.tex:444–446`). -/
theorem ceObjective_eq_spcObjective_add_const
    (R : Matrix ι_u ι_u ℝ) {Q : Matrix ι_y ι_y ℝ} (hQ : Q.IsHermitian)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (W_p : Matrix ι_ini (Fin D) ℝ) (U_f : Matrix ι_u (Fin D) ℝ)
    (Y_f : Matrix ι_y (Fin D) ℝ)
    (w_ini : EuclideanSpace ℝ ι_ini) {S_pred : Matrix ι_y ι_y ℝ} (hS : S_pred.PosSemidef)
    (u_f : EuclideanSpace ℝ ι_u) :
    ceObjective R Q u_ref y_ref W_p U_f Y_f w_ini S_pred u_f =
      spcObjective R Q u_ref y_ref W_p U_f Y_f w_ini u_f + (Q * S_pred).trace := by
  rw [ceObjective_def, spcObjective_def, controlCost_def,
    expectedControlCost_eq R hQ u_ref y_ref u_f _ hS]

/-- Minimizers of the certainty-equivalence control problem over any
feasible set `𝒰` coincide with minimizers of the deterministic SPC problem. -/
theorem isMinOn_ceObjective_iff_isMinOn_spcObjective
    (R : Matrix ι_u ι_u ℝ) {Q : Matrix ι_y ι_y ℝ} (hQ : Q.IsHermitian)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (W_p : Matrix ι_ini (Fin D) ℝ) (U_f : Matrix ι_u (Fin D) ℝ)
    (Y_f : Matrix ι_y (Fin D) ℝ)
    (w_ini : EuclideanSpace ℝ ι_ini) {S_pred : Matrix ι_y ι_y ℝ} (hS : S_pred.PosSemidef)
    (𝒰 : Set (EuclideanSpace ℝ ι_u)) (u_star : EuclideanSpace ℝ ι_u) :
    IsMinOn (ceObjective R Q u_ref y_ref W_p U_f Y_f w_ini S_pred) 𝒰 u_star ↔
      IsMinOn (spcObjective R Q u_ref y_ref W_p U_f Y_f w_ini) 𝒰 u_star := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal,
    ceObjective_eq_spcObjective_add_const R hQ u_ref y_ref W_p U_f Y_f w_ini hS,
    add_le_add_iff_right]

end CertaintyEquivalence

section OptimisticControl

/-- Projected `ℓ₂²` regularizer `h(g) = ‖(I - Z† Z) g‖₂²` in DeePC (`main.tex:230–231`). -/
@[expose] noncomputable def deepcProjectedReg
    {ι_z : Type*} [Fintype ι_z] {D : ℕ}
    (Z : Matrix ι_z (Fin D) ℝ) (g : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ‖(1 - Z.pinv * Z).toEuclideanLin g‖ ^ 2

/-- Definitional unfolding of `deepcProjectedReg`. -/
theorem deepcProjectedReg_def
    {ι_z : Type*} [Fintype ι_z] {D : ℕ}
    (Z : Matrix ι_z (Fin D) ℝ) (g : EuclideanSpace ℝ (Fin D)) :
    deepcProjectedReg Z g = ‖(1 - Z.pinv * Z).toEuclideanLin g‖ ^ 2 := rfl

/-- Regularized DeePC objective `J([u_f; y_f]) + λ_g h(g)`. -/
@[expose] noncomputable def deepcObjective
    {ι_u ι_y ι_z : Type*} [Fintype ι_u] [DecidableEq ι_u]
    [Fintype ι_y] [DecidableEq ι_y] [Fintype ι_z] {D : ℕ}
    (R : Matrix ι_u ι_u ℝ) (Q : Matrix ι_y ι_y ℝ)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (Z : Matrix ι_z (Fin D) ℝ) (lam_g : ℝ)
    (u_f : EuclideanSpace ℝ ι_u) (y_f : EuclideanSpace ℝ ι_y)
    (g : EuclideanSpace ℝ (Fin D)) : ℝ :=
  controlCost R Q u_ref y_ref u_f y_f + lam_g * deepcProjectedReg Z g

/-- Definitional unfolding of `deepcObjective`. -/
theorem deepcObjective_def
    {ι_u ι_y ι_z : Type*} [Fintype ι_u] [DecidableEq ι_u]
    [Fintype ι_y] [DecidableEq ι_y] [Fintype ι_z] {D : ℕ}
    (R : Matrix ι_u ι_u ℝ) (Q : Matrix ι_y ι_y ℝ)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (Z : Matrix ι_z (Fin D) ℝ) (lam_g : ℝ)
    (u_f : EuclideanSpace ℝ ι_u) (y_f : EuclideanSpace ℝ ι_y)
    (g : EuclideanSpace ℝ (Fin D)) :
    deepcObjective R Q u_ref y_ref Z lam_g u_f y_f g =
      controlCost R Q u_ref y_ref u_f y_f + lam_g * deepcProjectedReg Z g := rfl

/-- KL-regularized distributionally optimistic control objective. -/
@[expose] noncomputable def optimisticObjective
    {ι_ini ι_u ι_y : Type*} [Fintype ι_ini] [DecidableEq ι_ini]
    [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_y] [DecidableEq ι_y] {D : ℕ}
    (R : Matrix ι_u ι_u ℝ) (Q : Matrix ι_y ι_y ℝ)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (W_p : Matrix ι_ini (Fin D) ℝ) (U_f : Matrix ι_u (Fin D) ℝ)
    (Y_f : Matrix ι_y (Fin D) ℝ)
    (w_ini : EuclideanSpace ℝ ι_ini)
    (S_pred S_hat_pred : Matrix ι_y ι_y ℝ) (lam : ℝ)
    (u_f : EuclideanSpace ℝ ι_u) (μ : EuclideanSpace ℝ ι_y) : ℝ :=
  expectedControlCost R Q u_ref y_ref u_f μ S_pred +
    lam * (InformationTheory.klDiv (multivariateGaussian μ S_pred)
      (multivariateGaussian (spcPredictedOutput W_p U_f Y_f w_ini u_f) S_hat_pred)).toReal

/-- Definitional unfolding of `optimisticObjective`. -/
theorem optimisticObjective_def
    {ι_ini ι_u ι_y : Type*} [Fintype ι_ini] [DecidableEq ι_ini]
    [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_y] [DecidableEq ι_y] {D : ℕ}
    (R : Matrix ι_u ι_u ℝ) (Q : Matrix ι_y ι_y ℝ)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (W_p : Matrix ι_ini (Fin D) ℝ) (U_f : Matrix ι_u (Fin D) ℝ)
    (Y_f : Matrix ι_y (Fin D) ℝ)
    (w_ini : EuclideanSpace ℝ ι_ini)
    (S_pred S_hat_pred : Matrix ι_y ι_y ℝ) (lam : ℝ)
    (u_f : EuclideanSpace ℝ ι_u) (μ : EuclideanSpace ℝ ι_y) :
    optimisticObjective R Q u_ref y_ref W_p U_f Y_f w_ini S_pred S_hat_pred lam u_f μ =
      expectedControlCost R Q u_ref y_ref u_f μ S_pred +
        lam * (InformationTheory.klDiv (multivariateGaussian μ S_pred)
          (multivariateGaussian (spcPredictedOutput W_p U_f Y_f w_ini u_f) S_hat_pred)).toReal :=
  rfl

private lemma one_sub_pinv_mul_isHermitian
    {ι_z : Type*} [Fintype ι_z] {D : ℕ}
    (Z : Matrix ι_z (Fin D) ℝ) :
    (1 - Z.pinv * Z).IsHermitian := by
  classical
  exact isHermitian_one.sub (Matrix.isHermitian_pinv_mul Z)

private lemma one_sub_pinv_mul_idempotent
    {ι_z : Type*} [Fintype ι_z] {D : ℕ}
    (Z : Matrix ι_z (Fin D) ℝ) :
    (1 - Z.pinv * Z) * (1 - Z.pinv * Z) = 1 - Z.pinv * Z := by
  classical
  calc (1 - Z.pinv * Z) * (1 - Z.pinv * Z)
      = 1 - Z.pinv * Z - Z.pinv * Z + Z.pinv * (Z * Z.pinv * Z) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
          abel
    _ = 1 - Z.pinv * Z := by
          rw [Matrix.mul_pinv_mul_self]
          abel

private lemma one_sub_pinv_mul_transpose_eq_zero
    {ι_z : Type*} [Fintype ι_z] {D : ℕ}
    (Z : Matrix ι_z (Fin D) ℝ) :
    (1 - Z.pinv * Z) * Zᵀ = 0 := by
  classical
  have h1 : (Z.pinv * Z * Zᵀ)ᵀ = Z := by
    calc (Z.pinv * Z * Zᵀ)ᵀ
        = Z * (Z.pinv * Z)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = Z * (Z.pinv * Z) := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, (Matrix.isHermitian_pinv_mul Z).eq]
      _ = Z * Z.pinv * Z := by rw [Matrix.mul_assoc]
      _ = Z := Matrix.mul_pinv_mul_self Z
  have h2 : Z.pinv * Z * Zᵀ = Zᵀ := by
    simpa only [Matrix.transpose_transpose] using congrArg Matrix.transpose h1
  rw [Matrix.sub_mul, Matrix.one_mul, h2, sub_self]

/-- Orthogonal decomposition of the projected DeePC regularizer (`main.tex:504–511`):
for `W = [Z; Y_f]` and `W g = w`, splitting `g = g_part + g_hom` with `g_part = W† w` and
`g_hom = g - g_part ∈ ker(W)` yields `h(g) = h(g_part) + ‖g_hom‖₂²`. -/
theorem deepcProjectedReg_decomp
    {ι_z ι_y : Type*} [Fintype ι_z] [DecidableEq ι_z]
    [Fintype ι_y] [DecidableEq ι_y] {D : ℕ}
    (Z : Matrix ι_z (Fin D) ℝ) (Y_f : Matrix ι_y (Fin D) ℝ)
    (w : EuclideanSpace ℝ (ι_z ⊕ ι_y)) (g : EuclideanSpace ℝ (Fin D))
    (hg : (Matrix.fromRows Z Y_f).toEuclideanLin g = w) :
    deepcProjectedReg Z g =
      deepcProjectedReg Z ((Matrix.fromRows Z Y_f).pinv.toEuclideanLin w) +
        ‖g - (Matrix.fromRows Z Y_f).pinv.toEuclideanLin w‖ ^ 2 := by
  set W := Matrix.fromRows Z Y_f
  set g_part := W.pinv.toEuclideanLin w
  set g_hom := g - g_part
  set P := (1 - Z.pinv * Z).toEuclideanLin
  have hg_split : g = g_part + g_hom := (add_sub_cancel g_part g).symm
  have hW_hom : W.toEuclideanLin g_hom = 0 := by
    have h1 : W.toEuclideanLin g_part = (W * W.pinv).toEuclideanLin w := by
      ext d
      change (W *ᵥ (W.pinv *ᵥ w.ofLp)) d = ((W * W.pinv) *ᵥ w.ofLp) d
      rw [mulVec_mulVec]
    have h2 : (W * W.pinv).toEuclideanLin w = w := by
      ext d
      have hwg : W *ᵥ g.ofLp = w.ofLp := congrArg WithLp.ofLp hg
      change ((W * W.pinv) *ᵥ w.ofLp) d = w.ofLp d
      rw [← hwg, mulVec_mulVec g.ofLp (W * W.pinv) W, Matrix.mul_pinv_mul_self]
    simp only [g_hom, map_sub, h1, h2, hg, sub_self]
  have hZ_hom : Z.toEuclideanLin g_hom = 0 := by
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (ι_z ⊕ ι_y) ↦ v.ofLp (Sum.inl i)) hW_hom
    simpa [W, Matrix.toEuclideanLin, Matrix.fromRows_apply_inl] using hi
  have hP_hom : P g_hom = g_hom := by
    ext d
    have hzg : Z *ᵥ g_hom.ofLp = 0 := congrArg WithLp.ofLp hZ_hom
    change ((1 - Z.pinv * Z) *ᵥ g_hom.ofLp) d = g_hom.ofLp d
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hzg, mulVec_zero, sub_zero]
  have hP_symm : P.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (one_sub_pinv_mul_isHermitian Z)
  have horth : ⟪P g_part, g_hom⟫ = 0 := by
    have hWpW_symm : (W.pinv * W).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_pinv_mul W)
    have hg_part_eq : g_part = (W.pinv * W).toEuclideanLin g := by
      ext d
      have hwg : W *ᵥ g.ofLp = w.ofLp := congrArg WithLp.ofLp hg
      change (W.pinv *ᵥ w.ofLp) d = ((W.pinv * W) *ᵥ g.ofLp) d
      rw [← hwg, ← mulVec_mulVec]
    have hWpW_hom :
        (W.pinv * W).toEuclideanLin g_hom = W.pinv.toEuclideanLin (W.toEuclideanLin g_hom) := by
      ext d
      change ((W.pinv * W) *ᵥ g_hom.ofLp) d = (W.pinv *ᵥ (W *ᵥ g_hom.ofLp)) d
      rw [mulVec_mulVec]
    calc ⟪P g_part, g_hom⟫
        = ⟪g_part, P g_hom⟫ := hP_symm g_part g_hom
      _ = ⟪(W.pinv * W).toEuclideanLin g, g_hom⟫ := by rw [hP_hom, hg_part_eq]
      _ = ⟪g, (W.pinv * W).toEuclideanLin g_hom⟫ := hWpW_symm g g_hom
      _ = ⟪g, W.pinv.toEuclideanLin (W.toEuclideanLin g_hom)⟫ := by rw [hWpW_hom]
      _ = 0 := by rw [hW_hom, map_zero, inner_zero_right]
  rw [deepcProjectedReg_def, deepcProjectedReg_def, hg_split, map_add, hP_hom,
    norm_add_sq_real, horth]
  ring

private lemma vecMul_injective_top_of_fromRows
    {ι_z ι_y : Type*} [Fintype ι_z] [Fintype ι_y] {D : ℕ}
    {Z : Matrix ι_z (Fin D) ℝ} {Y_f : Matrix ι_y (Fin D) ℝ}
    (hW : Function.Injective (Matrix.fromRows Z Y_f).vecMul) :
    Function.Injective Z.vecMul := by
  intro v₁ v₂ hv
  have h := hW (a₁ := Sum.elim v₁ 0) (a₂ := Sum.elim v₂ 0) (by
    ext j
    have hvj := congrFun hv j
    simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type] using hvj)
  exact funext fun i ↦ congrFun h (Sum.inl i)

private lemma posDef_self_mul_transpose_of_vecMul_injective
    {ι : Type*} [Fintype ι] {D : ℕ}
    {A : Matrix ι (Fin D) ℝ} (hA : Function.Injective A.vecMul) :
    (A * Aᵀ).PosDef := by
  classical
  have hpsd : (A * Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  have hunit : IsUnit (A * Aᵀ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective A).mpr hA
  exact hpsd.posDef_iff_isUnit.mpr hunit

/-- Schur-complement / conditional-Gaussian KL identity (`main.tex:516–551`): for full-row-rank
`W = [Z; Y_f]` (`Z = [W_p; U_f]`) and `Ŝ_pred = (1 / D) Y_f (I - Z† Z) Y_fᵀ ≻ 0`, the projected
regularizer on `g_part = W† [w_ini; u_f; y_f]` equals `(2 / D)` times the mean-mismatch term of
`D_KL(𝒩(y_f, S_pred) ‖ 𝒩(μ̂_pred, Ŝ_pred))`. -/
theorem deepcProjectedReg_part_eq_klDiv
    {ι_ini ι_u ι_y : Type*} [Fintype ι_ini] [DecidableEq ι_ini]
    [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_y] [DecidableEq ι_y] {D : ℕ}
    (W_p : Matrix ι_ini (Fin D) ℝ) (U_f : Matrix ι_u (Fin D) ℝ)
    (Y_f : Matrix ι_y (Fin D) ℝ)
    (w_ini : EuclideanSpace ℝ ι_ini) (u_f : EuclideanSpace ℝ ι_u)
    (y_f : EuclideanSpace ℝ ι_y)
    {S_pred S_hat_pred : Matrix ι_y ι_y ℝ}
    (hD : 0 < D)
    (hW : Function.Injective (Matrix.fromRows (Matrix.fromRows W_p U_f) Y_f).vecMul)
    (hS_hat_def : S_hat_pred = ((1 : ℝ) / (D : ℝ)) •
      (Y_f * (1 - (Matrix.fromRows W_p U_f).pinv * Matrix.fromRows W_p U_f) * Y_fᵀ))
    (hS_hat : S_hat_pred.PosDef) (hS_pred : S_pred.PosDef) :
    deepcProjectedReg (Matrix.fromRows W_p U_f)
      ((Matrix.fromRows (Matrix.fromRows W_p U_f) Y_f).pinv.toEuclideanLin
        ((EuclideanSpace.sumEquivProd).symm
          ((EuclideanSpace.sumEquivProd).symm (w_ini, u_f), y_f))) =
      (2 / (D : ℝ)) * ((InformationTheory.klDiv (multivariateGaussian y_f S_pred)
        (multivariateGaussian (spcPredictedOutput W_p U_f Y_f w_ini u_f)
          S_hat_pred)).toReal -
        2⁻¹ * (Real.log (S_hat_pred.det / S_pred.det) - (Fintype.card ι_y : ℝ) +
          (S_hat_pred⁻¹ * S_pred).trace)) := by
  set Z := Matrix.fromRows W_p U_f
  set W := Matrix.fromRows Z Y_f
  set z : EuclideanSpace ℝ (ι_ini ⊕ ι_u) := (EuclideanSpace.sumEquivProd).symm (w_ini, u_f)
  set w : EuclideanSpace ℝ ((ι_ini ⊕ ι_u) ⊕ ι_y) := (EuclideanSpace.sumEquivProd).symm (z, y_f)
  set μ_hat := spcPredictedOutput W_p U_f Y_f w_ini u_f
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
  rw [InformationTheory.toReal_klDiv_multivariateGaussian y_f μ_hat hS_pred hS_hat]
  have hquad_neg : ⟪μ_hat - y_f, S_hat_pred⁻¹.toEuclideanLin (μ_hat - y_f)⟫ =
      ⟪y_f - μ_hat, S_hat_pred⁻¹.toEuclideanLin (y_f - μ_hat)⟫ := by
    have h : μ_hat - y_f = -(y_f - μ_hat) := by abel
    rw [h, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hrhs_simp : (2 / (D : ℝ)) *
      (2⁻¹ * (Real.log (S_hat_pred.det / S_pred.det) - (Fintype.card ι_y : ℝ) +
        (S_hat_pred⁻¹ * S_pred).trace +
        ⟪μ_hat - y_f, S_hat_pred⁻¹.toEuclideanLin (μ_hat - y_f)⟫) -
      2⁻¹ * (Real.log (S_hat_pred.det / S_pred.det) - (Fintype.card ι_y : ℝ) +
        (S_hat_pred⁻¹ * S_pred).trace)) =
      ((1 : ℝ) / (D : ℝ)) * ⟪y_f - μ_hat, S_hat_pred⁻¹.toEuclideanLin (y_f - μ_hat)⟫ := by
    rw [hquad_neg]
    ring
  rw [hrhs_simp]
  have hZ_inj : Function.Injective Z.vecMul := vecMul_injective_top_of_fromRows hW
  have hG_pd : (W * Wᵀ).PosDef := posDef_self_mul_transpose_of_vecMul_injective hW
  have hA_pd : (Z * Zᵀ).PosDef := posDef_self_mul_transpose_of_vecMul_injective hZ_inj
  have hW_pinv : W.pinv = Wᵀ * (W * Wᵀ)⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective hW
  have hZ_pinv : Z.pinv = Zᵀ * (Z * Zᵀ)⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective hZ_inj
  set v : ((ι_ini ⊕ ι_u) ⊕ ι_y) → ℝ := (W * Wᵀ)⁻¹ *ᵥ w.ofLp
  set v₁ : (ι_ini ⊕ ι_u) → ℝ := fun i ↦ v (Sum.inl i)
  set v₂ : ι_y → ℝ := fun j ↦ v (Sum.inr j)
  have hv_elim : v = Sum.elim v₁ v₂ := by
    ext (i | j) <;> rfl
  have hGv : (W * Wᵀ) *ᵥ v = w.ofLp := by
    have hG_unit : IsUnit (W * Wᵀ).det := (isUnit_iff_isUnit_det (W * Wᵀ)).mp hG_pd.isUnit
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv (W * Wᵀ) hG_unit, one_mulVec]
  have hW_blocks : W * Wᵀ =
      Matrix.fromBlocks (Z * Zᵀ) (Z * Y_fᵀ) (Y_f * Zᵀ) (Y_f * Y_fᵀ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [W, Matrix.mul_apply]
  have hGv₁ : (Z * Zᵀ) *ᵥ v₁ + (Z * Y_fᵀ) *ᵥ v₂ = z.ofLp := by
    ext i
    have hi := congrFun hGv (Sum.inl i)
    rw [hW_blocks, hv_elim] at hi
    simpa [Matrix.fromBlocks_mulVec, w, z] using hi
  have hGv₂ : (Y_f * Zᵀ) *ᵥ v₁ + (Y_f * Y_fᵀ) *ᵥ v₂ = y_f.ofLp := by
    ext j
    have hj := congrFun hGv (Sum.inr j)
    rw [hW_blocks, hv_elim] at hj
    simpa [Matrix.fromBlocks_mulVec, w, z] using hj
  have hv₁_eq : v₁ = (Z * Zᵀ)⁻¹ *ᵥ (z.ofLp - (Z * Y_fᵀ) *ᵥ v₂) := by
    have hA_unit : IsUnit (Z * Zᵀ).det := (isUnit_iff_isUnit_det _).mp hA_pd.isUnit
    calc v₁ = 1 *ᵥ v₁ := (one_mulVec v₁).symm
      _ = ((Z * Zᵀ)⁻¹ * (Z * Zᵀ)) *ᵥ v₁ := by rw [Matrix.nonsing_inv_mul _ hA_unit]
      _ = (Z * Zᵀ)⁻¹ *ᵥ ((Z * Zᵀ) *ᵥ v₁) := (mulVec_mulVec _ _ _).symm
      _ = (Z * Zᵀ)⁻¹ *ᵥ (z.ofLp - (Z * Y_fᵀ) *ᵥ v₂) := by
          rw [eq_sub_of_add_eq hGv₁]
  set S_schur : Matrix ι_y ι_y ℝ := Y_f * (1 - Z.pinv * Z) * Y_fᵀ
  have hS_schur_eq : S_schur = Y_f * Y_fᵀ - (Y_f * Zᵀ) * (Z * Zᵀ)⁻¹ * (Z * Y_fᵀ) := by
    simp only [S_schur, hZ_pinv, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hSchur_v₂ : S_schur *ᵥ v₂ = y_f.ofLp - μ_hat.ofLp := by
    have hμ_vec : μ_hat.ofLp = (Y_f * Zᵀ * (Z * Zᵀ)⁻¹) *ᵥ z.ofLp := by
      simp only [μ_hat, spcPredictedOutput_def, Z, z, hZ_pinv, Matrix.mul_assoc]
      rfl
    rw [hS_schur_eq, sub_mulVec, ← mulVec_mulVec v₂ (Y_f * Zᵀ * (Z * Zᵀ)⁻¹) (Z * Y_fᵀ), hμ_vec]
    have hsub := hGv₂
    rw [hv₁_eq, mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec] at hsub
    linear_combination hsub
  have hS_hat_scale : S_schur = (D : ℝ) • S_hat_pred := by
    rw [hS_hat_def, smul_smul, mul_one_div_cancel hD_ne, one_smul]
  have hS_schur_pd : S_schur.PosDef := by
    rw [hS_hat_scale]
    exact hS_hat.smul hD_pos
  have hv₂_eq : v₂ = S_schur⁻¹ *ᵥ (y_f.ofLp - μ_hat.ofLp) := by
    have hS_unit : IsUnit S_schur.det := (isUnit_iff_isUnit_det _).mp hS_schur_pd.isUnit
    calc v₂ = 1 *ᵥ v₂ := (one_mulVec v₂).symm
      _ = (S_schur⁻¹ * S_schur) *ᵥ v₂ := by rw [Matrix.nonsing_inv_mul _ hS_unit]
      _ = S_schur⁻¹ *ᵥ (S_schur *ᵥ v₂) := (mulVec_mulVec _ _ _).symm
      _ = S_schur⁻¹ *ᵥ (y_f.ofLp - μ_hat.ofLp) := by rw [hSchur_v₂]
  set P := 1 - Z.pinv * Z
  let v₂_lp : EuclideanSpace ℝ ι_y := WithLp.toLp 2 v₂
  have hWpinv_w : (W.pinv.toEuclideanLin w).ofLp = Zᵀ *ᵥ v₁ + Y_fᵀ *ᵥ v₂ := by
    have h1 : (W.pinv.toEuclideanLin w).ofLp = Wᵀ *ᵥ v := by
      change (W.pinv *ᵥ w.ofLp) = Wᵀ *ᵥ ((W * Wᵀ)⁻¹ *ᵥ w.ofLp)
      rw [hW_pinv, mulVec_mulVec]
    rw [h1]
    ext d
    simp [W, hv_elim, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hP_proj : P.toEuclideanLin (W.pinv.toEuclideanLin w) = (P * Y_fᵀ).toEuclideanLin v₂_lp := by
    ext d
    have h1 : (P.toEuclideanLin (W.pinv.toEuclideanLin w)).ofLp = P *ᵥ (Zᵀ *ᵥ v₁ + Y_fᵀ *ᵥ v₂) := by
      change P *ᵥ (W.pinv.toEuclideanLin w).ofLp = _
      rw [hWpinv_w]
    have h2 : P *ᵥ (Zᵀ *ᵥ v₁ + Y_fᵀ *ᵥ v₂) = (P * Y_fᵀ) *ᵥ v₂ := by
      rw [mulVec_add, mulVec_mulVec, one_sub_pinv_mul_transpose_eq_zero Z, zero_mulVec, zero_add,
        mulVec_mulVec]
    exact congrFun (h1.trans h2) d
  have hP_symm : Pᵀ = P :=
    Matrix.isHermitian_iff_isSymm.mp (one_sub_pinv_mul_isHermitian Z)
  have hPY_gram : (P * Y_fᵀ)ᵀ * (P * Y_fᵀ) = S_schur := by
    calc (P * Y_fᵀ)ᵀ * (P * Y_fᵀ)
        = (Y_f * Pᵀ) * (P * Y_fᵀ) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = Y_f * (P * P) * Y_fᵀ := by rw [hP_symm]; simp only [Matrix.mul_assoc]
      _ = S_schur := by rw [one_sub_pinv_mul_idempotent Z]
  have hS_schur_inv : S_schur⁻¹ = ((1 : ℝ) / (D : ℝ)) • S_hat_pred⁻¹ := by
    have hS_hat_unit : IsUnit S_hat_pred.det := (isUnit_iff_isUnit_det _).mp hS_hat.isUnit
    have hS_schur_unit : IsUnit S_schur.det := (isUnit_iff_isUnit_det _).mp hS_schur_pd.isUnit
    have hright : S_schur * (((1 : ℝ) / (D : ℝ)) • S_hat_pred⁻¹) = 1 := by
      rw [hS_hat_scale, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_one_div_cancel hD_ne, one_smul, Matrix.mul_nonsing_inv _ hS_hat_unit]
    calc S_schur⁻¹ = S_schur⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = S_schur⁻¹ * (S_schur * (((1 : ℝ) / (D : ℝ)) • S_hat_pred⁻¹)) := by rw [hright]
      _ = (S_schur⁻¹ * S_schur) * (((1 : ℝ) / (D : ℝ)) • S_hat_pred⁻¹) := by
          rw [← Matrix.mul_assoc S_schur⁻¹ S_schur]
      _ = ((1 : ℝ) / (D : ℝ)) • S_hat_pred⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hS_schur_unit, Matrix.one_mul]
  have hnorm_eq :
      deepcProjectedReg Z (W.pinv.toEuclideanLin w) = v₂ ⬝ᵥ (S_schur *ᵥ v₂) := by
    rw [deepcProjectedReg_def, hP_proj, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change ((P * Y_fᵀ) *ᵥ v₂) ⬝ᵥ ((P * Y_fᵀ) *ᵥ v₂) = v₂ ⬝ᵥ (S_schur *ᵥ v₂)
    have hPY_v2 : (P * Y_fᵀ)ᵀ *ᵥ ((P * Y_fᵀ) *ᵥ v₂) = S_schur *ᵥ v₂ := by
      rw [mulVec_mulVec v₂ (P * Y_fᵀ)ᵀ (P * Y_fᵀ), hPY_gram]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPY_v2, dotProduct_comm]
  rw [hnorm_eq, hSchur_v₂, hv₂_eq, dotProduct_comm, hS_schur_inv, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, ← weightedNormSq_eq_dotProduct, weightedNormSq_def]
  rfl

/-- **Theorem 1** (`\label{thm:DeePC_eqv}`, `main.tex:483–553`):
Let `W = [W_p; U_f; Y_f]` have full row rank with `0 < D`, `λ_g ≥ 0`, and `S_pred, Ŝ_pred ≻ 0`.
If `(w_f⋆, g⋆)` (`w_f⋆ = [u_f⋆; y_f⋆]`) is a minimizer of the regularized DeePC problem with
`h(g) = ‖(I - Π) g‖₂²` and `𝒴 = ℝ^{d_y}`, then `(u_f⋆, y_f⋆)`
(`u_f⋆ = U_f g⋆`, `y_f⋆ = Y_f g⋆`) is a minimizer of the distributionally optimistic predictive
control problem with `λ = λ_g (2 / D)`. -/
theorem thm_deepc_eqv
    {ι_ini ι_u ι_y : Type*} [Fintype ι_ini] [DecidableEq ι_ini]
    [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_y] [DecidableEq ι_y] {D : ℕ}
    (R : Matrix ι_u ι_u ℝ) {Q : Matrix ι_y ι_y ℝ} (hQ : Q.IsHermitian)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (W_p : Matrix ι_ini (Fin D) ℝ) (U_f : Matrix ι_u (Fin D) ℝ)
    (Y_f : Matrix ι_y (Fin D) ℝ)
    (w_ini : EuclideanSpace ℝ ι_ini)
    {S_pred S_hat_pred : Matrix ι_y ι_y ℝ}
    (hD : 0 < D)
    (hW : Function.Injective (Matrix.fromRows (Matrix.fromRows W_p U_f) Y_f).vecMul)
    (hS_hat_def : S_hat_pred = ((1 : ℝ) / (D : ℝ)) •
      (Y_f * (1 - (Matrix.fromRows W_p U_f).pinv * Matrix.fromRows W_p U_f) * Y_fᵀ))
    (hS_hat : S_hat_pred.PosDef) (hS_pred : S_pred.PosDef)
    {lam_g : ℝ} (hlam_g : 0 ≤ lam_g)
    (𝒰 : Set (EuclideanSpace ℝ ι_u))
    (u_star : EuclideanSpace ℝ ι_u) (y_star : EuclideanSpace ℝ ι_y)
    (g_star : EuclideanSpace ℝ (Fin D))
    (hfeas_star : u_star ∈ 𝒰 ∧
      (Matrix.fromRows (Matrix.fromRows W_p U_f) Y_f).toEuclideanLin g_star =
        (EuclideanSpace.sumEquivProd).symm
          ((EuclideanSpace.sumEquivProd).symm (w_ini, u_star), y_star))
    (hmin_deepc : ∀ (u_f : EuclideanSpace ℝ ι_u) (y_f : EuclideanSpace ℝ ι_y)
      (g : EuclideanSpace ℝ (Fin D)),
      u_f ∈ 𝒰 →
      (Matrix.fromRows (Matrix.fromRows W_p U_f) Y_f).toEuclideanLin g =
        (EuclideanSpace.sumEquivProd).symm
          ((EuclideanSpace.sumEquivProd).symm (w_ini, u_f), y_f) →
      deepcObjective R Q u_ref y_ref (Matrix.fromRows W_p U_f) lam_g u_star y_star g_star ≤
        deepcObjective R Q u_ref y_ref (Matrix.fromRows W_p U_f) lam_g u_f y_f g) :
    u_star = U_f.toEuclideanLin g_star ∧
      y_star = Y_f.toEuclideanLin g_star ∧
      u_star ∈ 𝒰 ∧
      ∀ (u_f : EuclideanSpace ℝ ι_u) (μ : EuclideanSpace ℝ ι_y),
        u_f ∈ 𝒰 →
        optimisticObjective R Q u_ref y_ref W_p U_f Y_f w_ini S_pred S_hat_pred
            (lam_g * (2 / (D : ℝ))) u_star y_star ≤
          optimisticObjective R Q u_ref y_ref W_p U_f Y_f w_ini S_pred S_hat_pred
            (lam_g * (2 / (D : ℝ))) u_f μ := by
  set Z := Matrix.fromRows W_p U_f
  set W := Matrix.fromRows Z Y_f
  have hu_star_eq : u_star = U_f.toEuclideanLin g_star := by
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ ((ι_ini ⊕ ι_u) ⊕ ι_y) ↦
      v.ofLp (Sum.inl (Sum.inr i))) hfeas_star.2
    simpa [W, Z, Matrix.toEuclideanLin, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, EuclideanSpace.sumEquivProd] using hi.symm
  have hy_star_eq : y_star = Y_f.toEuclideanLin g_star := by
    ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ ((ι_ini ⊕ ι_u) ⊕ ι_y) ↦
      v.ofLp (Sum.inr j)) hfeas_star.2
    simpa [W, Matrix.toEuclideanLin, Matrix.fromRows_apply_inr,
      EuclideanSpace.sumEquivProd] using hj.symm
  refine ⟨hu_star_eq, hy_star_eq, hfeas_star.1, ?_⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
  have hG_pd : (W * Wᵀ).PosDef := posDef_self_mul_transpose_of_vecMul_injective hW
  have hW_pinv : W.pinv = Wᵀ * (W * Wᵀ)⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective hW
  have hWWpinv : W * W.pinv = 1 := by
    rw [hW_pinv, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (W * Wᵀ) ((isUnit_iff_isUnit_det (W * Wᵀ)).mp hG_pd.isUnit)]
  let c_kl : ℝ := 2⁻¹ * (Real.log (S_hat_pred.det / S_pred.det) - (Fintype.card ι_y : ℝ) +
    (S_hat_pred⁻¹ * S_pred).trace)
  let c_tot : ℝ := (Q * S_pred).trace + (lam_g * (2 / (D : ℝ))) * c_kl
  have hobj_rel : ∀ (u_f : EuclideanSpace ℝ ι_u) (μ : EuclideanSpace ℝ ι_y),
      optimisticObjective R Q u_ref y_ref W_p U_f Y_f w_ini S_pred S_hat_pred
          (lam_g * (2 / (D : ℝ))) u_f μ =
        deepcObjective R Q u_ref y_ref Z lam_g u_f μ
          (W.pinv.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm
            ((EuclideanSpace.sumEquivProd).symm (w_ini, u_f), μ))) + c_tot := by
    intro u_f μ
    have hkl_part := deepcProjectedReg_part_eq_klDiv W_p U_f Y_f w_ini u_f μ
      hD hW hS_hat_def hS_hat hS_pred
    have hkl_eq : (InformationTheory.klDiv (multivariateGaussian μ S_pred)
        (multivariateGaussian (spcPredictedOutput W_p U_f Y_f w_ini u_f) S_hat_pred)).toReal =
        ((D : ℝ) / 2) * deepcProjectedReg Z (W.pinv.toEuclideanLin
          ((EuclideanSpace.sumEquivProd).symm
            ((EuclideanSpace.sumEquivProd).symm (w_ini, u_f), μ))) + c_kl := by
      rw [hkl_part]
      field_simp [hD_ne]
      ring
    rw [optimisticObjective_def, expectedControlCost_eq R hQ u_ref y_ref u_f μ hS_pred.posSemidef,
      hkl_eq, deepcObjective_def, controlCost_def]
    dsimp only [c_tot]
    have hlam_cancel : lam_g * (2 / (D : ℝ)) * ((D : ℝ) / 2) = lam_g := by
      field_simp [hD_ne]
    calc weightedNormSq R (u_f - u_ref) + weightedNormSq Q (μ - y_ref) + (Q * S_pred).trace +
          lam_g * (2 / (D : ℝ)) * (((D : ℝ) / 2) * deepcProjectedReg Z _ + c_kl)
        = weightedNormSq R (u_f - u_ref) + weightedNormSq Q (μ - y_ref) +
            (lam_g * (2 / (D : ℝ)) * ((D : ℝ) / 2)) * deepcProjectedReg Z _ +
            ((Q * S_pred).trace + lam_g * (2 / (D : ℝ)) * c_kl) := by ring
      _ = weightedNormSq R (u_f - u_ref) + weightedNormSq Q (μ - y_ref) +
            lam_g * deepcProjectedReg Z _ +
            ((Q * S_pred).trace + lam_g * (2 / (D : ℝ)) * c_kl) := by rw [hlam_cancel]
  let w_star : EuclideanSpace ℝ ((ι_ini ⊕ ι_u) ⊕ ι_y) :=
    (EuclideanSpace.sumEquivProd).symm ((EuclideanSpace.sumEquivProd).symm (w_ini, u_star), y_star)
  have hdecomp := deepcProjectedReg_decomp Z Y_f w_star g_star hfeas_star.2
  have hreg_le :
      deepcObjective R Q u_ref y_ref Z lam_g u_star y_star (W.pinv.toEuclideanLin w_star) ≤
        deepcObjective R Q u_ref y_ref Z lam_g u_star y_star g_star := by
    rw [deepcObjective_def, deepcObjective_def, hdecomp, mul_add]
    linarith [mul_nonneg hlam_g (sq_nonneg ‖g_star - W.pinv.toEuclideanLin w_star‖)]
  intro u_f μ hu_f
  let w : EuclideanSpace ℝ ((ι_ini ⊕ ι_u) ⊕ ι_y) :=
    (EuclideanSpace.sumEquivProd).symm ((EuclideanSpace.sumEquivProd).symm (w_ini, u_f), μ)
  have hfeas : W.toEuclideanLin (W.pinv.toEuclideanLin w) = w := by
    ext idx
    change (W *ᵥ (W.pinv *ᵥ w.ofLp)) idx = w.ofLp idx
    rw [mulVec_mulVec, hWWpinv, one_mulVec]
  have hmin := hmin_deepc u_f μ (W.pinv.toEuclideanLin w) hu_f hfeas
  rw [hobj_rel u_star y_star, hobj_rel u_f μ]
  linarith

end OptimisticControl

section DistributionallyRobust

variable {ι_u ι_y : Type*} [Fintype ι_u] [DecidableEq ι_u]
  [Fintype ι_y] [DecidableEq ι_y]

/-- Inner Lagrangian of the distributionally robust predictive control problem
(`\label{eq:min-max-constrained}`, `main.tex:563–575`):
`ℒ(u_f, μ, λ) = 𝔼_{𝒩(μ, S_pred)}[J̃(u_f)] - λ (D_KL(𝒩(μ, S_pred) ‖ 𝒩(μ̂_pred, Ŝ_pred)) - ε)`. -/
@[expose] noncomputable def drcInnerLagrangian
    (R : Matrix ι_u ι_u ℝ) (Q : Matrix ι_y ι_y ℝ)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (S_pred S_hat_pred : Matrix ι_y ι_y ℝ) (eps lam : ℝ)
    (u_f : EuclideanSpace ℝ ι_u) (μ_hat_pred μ : EuclideanSpace ℝ ι_y) : ℝ :=
  expectedControlCost R Q u_ref y_ref u_f μ S_pred -
    lam * ((InformationTheory.klDiv (multivariateGaussian μ S_pred)
      (multivariateGaussian μ_hat_pred S_hat_pred)).toReal - eps)

/-- Definitional unfolding of `drcInnerLagrangian`. -/
theorem drcInnerLagrangian_def
    (R : Matrix ι_u ι_u ℝ) (Q : Matrix ι_y ι_y ℝ)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    (S_pred S_hat_pred : Matrix ι_y ι_y ℝ) (eps lam : ℝ)
    (u_f : EuclideanSpace ℝ ι_u) (μ_hat_pred μ : EuclideanSpace ℝ ι_y) :
    drcInnerLagrangian R Q u_ref y_ref S_pred S_hat_pred eps lam u_f μ_hat_pred μ =
      expectedControlCost R Q u_ref y_ref u_f μ S_pred -
        lam * ((InformationTheory.klDiv (multivariateGaussian μ S_pred)
          (multivariateGaussian μ_hat_pred S_hat_pred)).toReal - eps) := rfl

/-- Worst-case predictive Gaussian mean maximizing `drcInnerLagrangian` (`main.tex:578`, with the
exact `λ / 2` KL factor):
`μ⋆ = ((λ / 2) Ŝ_pred⁻¹ - Q)⁻¹ ((λ / 2) Ŝ_pred⁻¹ μ̂_pred - Q y_ref)`. -/
@[expose] noncomputable def drcWorstCaseMean
    (Q : Matrix ι_y ι_y ℝ) (y_ref : EuclideanSpace ℝ ι_y)
    (S_hat_pred : Matrix ι_y ι_y ℝ) (lam : ℝ)
    (μ_hat_pred : EuclideanSpace ℝ ι_y) : EuclideanSpace ℝ ι_y :=
  (((lam / 2) • S_hat_pred⁻¹ - Q)⁻¹).toEuclideanLin
    (((lam / 2) • S_hat_pred⁻¹).toEuclideanLin μ_hat_pred - Q.toEuclideanLin y_ref)

/-- Definitional unfolding of `drcWorstCaseMean`. -/
theorem drcWorstCaseMean_def
    (Q : Matrix ι_y ι_y ℝ) (y_ref : EuclideanSpace ℝ ι_y)
    (S_hat_pred : Matrix ι_y ι_y ℝ) (lam : ℝ)
    (μ_hat_pred : EuclideanSpace ℝ ι_y) :
    drcWorstCaseMean Q y_ref S_hat_pred lam μ_hat_pred =
      (((lam / 2) • S_hat_pred⁻¹ - Q)⁻¹).toEuclideanLin
        (((lam / 2) • S_hat_pred⁻¹).toEuclideanLin μ_hat_pred - Q.toEuclideanLin y_ref) := rfl

private lemma mul_nonsing_inv_toEuclideanLin
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M.det) (b : EuclideanSpace ℝ ι) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin b) = b := by
  ext i
  have h1 : M *ᵥ (M⁻¹ *ᵥ b.ofLp) = (M * M⁻¹) *ᵥ b.ofLp := mulVec_mulVec b.ofLp M M⁻¹
  change (M *ᵥ (M⁻¹ *ᵥ b.ofLp)) i = b.ofLp i
  rw [h1, Matrix.mul_nonsing_inv _ hM, one_mulVec]

/-- Exact quadratic drop identity for `drcInnerLagrangian` around `μ⋆ = drcWorstCaseMean`:
for `M = (λ / 2) Ŝ_pred⁻¹ - Q ≻ 0`,
`ℒ(u_f, μ, λ) = ℒ(u_f, μ⋆, λ) - ‖μ - μ⋆‖_M²`. -/
theorem drcInnerLagrangian_sub_worstCaseMean
    (R : Matrix ι_u ι_u ℝ) {Q : Matrix ι_y ι_y ℝ} (hQ : Q.IsHermitian)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    {S_pred S_hat_pred : Matrix ι_y ι_y ℝ}
    (hS_pred : S_pred.PosDef) (hS_hat : S_hat_pred.PosDef)
    (eps lam : ℝ)
    (hM : ((lam / 2) • S_hat_pred⁻¹ - Q).PosDef)
    (u_f : EuclideanSpace ℝ ι_u) (μ_hat_pred μ : EuclideanSpace ℝ ι_y) :
    drcInnerLagrangian R Q u_ref y_ref S_pred S_hat_pred eps lam u_f μ_hat_pred μ =
      drcInnerLagrangian R Q u_ref y_ref S_pred S_hat_pred eps lam u_f μ_hat_pred
        (drcWorstCaseMean Q y_ref S_hat_pred lam μ_hat_pred) -
        weightedNormSq ((lam / 2) • S_hat_pred⁻¹ - Q)
          (μ - drcWorstCaseMean Q y_ref S_hat_pred lam μ_hat_pred) := by
  set P_inv : Matrix ι_y ι_y ℝ := (lam / 2) • S_hat_pred⁻¹
  set M : Matrix ι_y ι_y ℝ := P_inv - Q
  set μ_star : EuclideanSpace ℝ ι_y := drcWorstCaseMean Q y_ref S_hat_pred lam μ_hat_pred
  have hP_herm : P_inv.IsHermitian :=
    hS_hat.inv.isHermitian.smul (isSelfAdjoint_iff.mpr rfl)
  have hP_symm : P_inv.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP_herm
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ
  have hM_unit : IsUnit M.det := (isUnit_iff_isUnit_det _).mp hM.isUnit
  have hM_μ_star :
      M.toEuclideanLin μ_star = P_inv.toEuclideanLin μ_hat_pred - Q.toEuclideanLin y_ref :=
    mul_nonsing_inv_toEuclideanLin hM_unit _
  let c_kl : ℝ := 2⁻¹ * (Real.log (S_hat_pred.det / S_pred.det) - (Fintype.card ι_y : ℝ) +
    (S_hat_pred⁻¹ * S_pred).trace)
  have hlag_expand : ∀ ν : EuclideanSpace ℝ ι_y,
      drcInnerLagrangian R Q u_ref y_ref S_pred S_hat_pred eps lam u_f μ_hat_pred ν =
        weightedNormSq R (u_f - u_ref) + weightedNormSq Q (ν - y_ref) + (Q * S_pred).trace -
          weightedNormSq P_inv (ν - μ_hat_pred) - lam * (c_kl - eps) := by
    intro ν
    rw [drcInnerLagrangian_def, expectedControlCost_eq R hQ u_ref y_ref u_f ν hS_pred.posSemidef,
      InformationTheory.toReal_klDiv_multivariateGaussian ν μ_hat_pred hS_pred hS_hat]
    have hquad_neg : ⟪μ_hat_pred - ν, S_hat_pred⁻¹.toEuclideanLin (μ_hat_pred - ν)⟫ =
        weightedNormSq S_hat_pred⁻¹ (ν - μ_hat_pred) := by
      have h : μ_hat_pred - ν = -(ν - μ_hat_pred) := by abel
      rw [h, map_neg, inner_neg_left, inner_neg_right, neg_neg, weightedNormSq_def]
    rw [hquad_neg]
    have hP_quad : lam * (2⁻¹ * weightedNormSq S_hat_pred⁻¹ (ν - μ_hat_pred)) =
        weightedNormSq P_inv (ν - μ_hat_pred) := by
      simp only [P_inv, weightedNormSq_smul]
      ring
    dsimp only [c_kl]
    calc weightedNormSq R (u_f - u_ref) + weightedNormSq Q (ν - y_ref) + (Q * S_pred).trace -
          lam * (2⁻¹ * (Real.log (S_hat_pred.det / S_pred.det) - (Fintype.card ι_y : ℝ) +
            (S_hat_pred⁻¹ * S_pred).trace +
            weightedNormSq S_hat_pred⁻¹ (ν - μ_hat_pred)) - eps)
        = weightedNormSq R (u_f - u_ref) + weightedNormSq Q (ν - y_ref) + (Q * S_pred).trace -
            lam * (2⁻¹ * weightedNormSq S_hat_pred⁻¹ (ν - μ_hat_pred)) -
            lam * (2⁻¹ * (Real.log (S_hat_pred.det / S_pred.det) - (Fintype.card ι_y : ℝ) +
              (S_hat_pred⁻¹ * S_pred).trace) - eps) := by ring
      _ = weightedNormSq R (u_f - u_ref) + weightedNormSq Q (ν - y_ref) + (Q * S_pred).trace -
            weightedNormSq P_inv (ν - μ_hat_pred) -
            lam * (2⁻¹ * (Real.log (S_hat_pred.det / S_pred.det) - (Fintype.card ι_y : ℝ) +
              (S_hat_pred⁻¹ * S_pred).trace) - eps) := by rw [hP_quad]
  set δ : EuclideanSpace ℝ ι_y := μ - μ_star
  have hμ_split : μ - y_ref = (μ_star - y_ref) + δ := by dsimp [δ]; abel
  have hμ_hat_split : μ - μ_hat_pred = (μ_star - μ_hat_pred) + δ := by dsimp [δ]; abel
  have hQ_exp := weightedNormSq_add_right_of_isSymm hQ_symm (μ_star - y_ref) δ
  have hP_exp := weightedNormSq_add_right_of_isSymm hP_symm (μ_star - μ_hat_pred) δ
  have hM_δ : weightedNormSq M δ = weightedNormSq P_inv δ - weightedNormSq Q δ :=
    weightedNormSq_sub_left P_inv Q δ
  have hcross_zero :
      ⟪μ_star - y_ref, Q.toEuclideanLin δ⟫ - ⟪μ_star - μ_hat_pred, P_inv.toEuclideanLin δ⟫ = 0 := by
    have hQ_sym_lin : ⟪μ_star - y_ref, Q.toEuclideanLin δ⟫ =
        ⟪Q.toEuclideanLin (μ_star - y_ref), δ⟫ :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ (μ_star - y_ref) δ).symm
    have hP_sym_lin : ⟪μ_star - μ_hat_pred, P_inv.toEuclideanLin δ⟫ =
        ⟪P_inv.toEuclideanLin (μ_star - μ_hat_pred), δ⟫ :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hP_herm (μ_star - μ_hat_pred) δ).symm
    rw [hQ_sym_lin, hP_sym_lin, ← inner_sub_left]
    have hvec : Q.toEuclideanLin (μ_star - y_ref) - P_inv.toEuclideanLin (μ_star - μ_hat_pred) =
        -(M.toEuclideanLin μ_star -
          (P_inv.toEuclideanLin μ_hat_pred - Q.toEuclideanLin y_ref)) := by
      ext j
      change (Q *ᵥ (μ_star.ofLp - y_ref.ofLp) - P_inv *ᵥ (μ_star.ofLp - μ_hat_pred.ofLp)) j =
        -((P_inv - Q) *ᵥ μ_star.ofLp - (P_inv *ᵥ μ_hat_pred.ofLp - Q *ᵥ y_ref.ofLp)) j
      simp only [sub_mulVec, mulVec_sub, Pi.sub_apply]
      ring
    rw [hvec, hM_μ_star, sub_self, neg_zero, inner_zero_left]
  rw [hlag_expand μ, hlag_expand μ_star, hμ_split, hμ_hat_split, hQ_exp, hP_exp, hM_δ]
  linarith

/-- Pointwise inner dual upper bound for the distributionally robust inner maximization problem:
for any `λ ≥ 0` with `(λ / 2) Ŝ_pred⁻¹ - Q ≻ 0` and any `μ` satisfying the KL divergence
constraint `D_KL(𝒩(μ, S_pred) ‖ 𝒩(μ̂_pred, Ŝ_pred)) ≤ ε`,
`𝔼_{𝒩(μ, S_pred)}[J̃(u_f)] ≤ ℒ(u_f, μ⋆, λ)`. -/
theorem drcInner_le_drcInnerLagrangian_worstCaseMean
    (R : Matrix ι_u ι_u ℝ) {Q : Matrix ι_y ι_y ℝ} (hQ : Q.IsHermitian)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    {S_pred S_hat_pred : Matrix ι_y ι_y ℝ}
    (hS_pred : S_pred.PosDef) (hS_hat : S_hat_pred.PosDef)
    (eps : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hM : ((lam / 2) • S_hat_pred⁻¹ - Q).PosDef)
    (u_f : EuclideanSpace ℝ ι_u) (μ_hat_pred μ : EuclideanSpace ℝ ι_y)
    (hkl : (InformationTheory.klDiv (multivariateGaussian μ S_pred)
      (multivariateGaussian μ_hat_pred S_hat_pred)).toReal ≤ eps) :
    expectedControlCost R Q u_ref y_ref u_f μ S_pred ≤
      drcInnerLagrangian R Q u_ref y_ref S_pred S_hat_pred eps lam u_f μ_hat_pred
        (drcWorstCaseMean Q y_ref S_hat_pred lam μ_hat_pred) := by
  have hlag_le : expectedControlCost R Q u_ref y_ref u_f μ S_pred ≤
      drcInnerLagrangian R Q u_ref y_ref S_pred S_hat_pred eps lam u_f μ_hat_pred μ := by
    rw [drcInnerLagrangian_def]
    have hpen : lam * ((InformationTheory.klDiv (multivariateGaussian μ S_pred)
        (multivariateGaussian μ_hat_pred S_hat_pred)).toReal - eps) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hkl)
    linarith
  have hdrop := drcInnerLagrangian_sub_worstCaseMean R hQ u_ref y_ref hS_pred hS_hat eps lam hM
    u_f μ_hat_pred μ
  have hquad_nonneg : 0 ≤ weightedNormSq ((lam / 2) • S_hat_pred⁻¹ - Q)
      (μ - drcWorstCaseMean Q y_ref S_hat_pred lam μ_hat_pred) :=
    Matrix.PosSemidef.weightedNormSq_nonneg hM.posSemidef _
  linarith

/-- **Theorem 2** (`\label{thm:final}`, `main.tex:570–585`):
For any `λ ≥ λ₀ > 0` with `(λ₀ / 2) Ŝ_pred⁻¹ - Q ≻ 0` and any candidate input `ũ_f ∈ 𝒰`,
the minimax cost `v⋆` of the distributionally robust predictive control problem is upper bounded by
`𝔼_{𝒩(μ⋆, S_pred)}[J̃(ũ_f)] - λ (D_KL(𝒩(μ⋆, S_pred) ‖ 𝒩(μ̂_pred(ũ_f), Ŝ_pred)) - ε)`
evaluated at `μ⋆ = ((λ / 2) Ŝ_pred⁻¹ - Q)⁻¹ ((λ / 2) Ŝ_pred⁻¹ μ̂_pred(ũ_f) - Q y_ref)`. -/
theorem thm_final
    (R : Matrix ι_u ι_u ℝ) {Q : Matrix ι_y ι_y ℝ} (hQ : Q.IsHermitian)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    {S_pred S_hat_pred : Matrix ι_y ι_y ℝ}
    (hS_pred : S_pred.PosDef) (hS_hat : S_hat_pred.PosDef)
    (eps : ℝ) {lam₀ lam : ℝ} (hlam₀ : 0 < lam₀)
    (hM₀ : ((lam₀ / 2) • S_hat_pred⁻¹ - Q).PosDef)
    (hlam : lam₀ ≤ lam)
    (𝒰 : Set (EuclideanSpace ℝ ι_u))
    (μ_hat_fn : EuclideanSpace ℝ ι_u → EuclideanSpace ℝ ι_y)
    (v_star : ℝ)
    (hv_star : ∀ u_f ∈ 𝒰, ∃ μ : EuclideanSpace ℝ ι_y,
      (InformationTheory.klDiv (multivariateGaussian μ S_pred)
        (multivariateGaussian (μ_hat_fn u_f) S_hat_pred)).toReal ≤ eps ∧
      v_star ≤ expectedControlCost R Q u_ref y_ref u_f μ S_pred)
    (u_tilde : EuclideanSpace ℝ ι_u) (hu_tilde : u_tilde ∈ 𝒰) :
    v_star ≤
      drcInnerLagrangian R Q u_ref y_ref S_pred S_hat_pred eps lam u_tilde (μ_hat_fn u_tilde)
        (drcWorstCaseMean Q y_ref S_hat_pred lam (μ_hat_fn u_tilde)) := by
  have hM : ((lam / 2) • S_hat_pred⁻¹ - Q).PosDef := by
    have hsplit : (lam / 2) • S_hat_pred⁻¹ - Q =
        ((lam₀ / 2) • S_hat_pred⁻¹ - Q) + ((lam - lam₀) / 2) • S_hat_pred⁻¹ := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsplit]
    exact hM₀.add_posSemidef (hS_hat.inv.posSemidef.smul (by linarith))
  obtain ⟨μ, hkl, hv⟩ := hv_star u_tilde hu_tilde
  have hub := drcInner_le_drcInnerLagrangian_worstCaseMean R hQ u_ref y_ref hS_pred hS_hat
    eps (by linarith) hM u_tilde (μ_hat_fn u_tilde) μ hkl
  exact hv.trans hub

/-- Completed-square reformulation (`\label{eq:final_cvx}`, `main.tex:591–596`) of the upper-bound
objective at `μ⋆ = drcWorstCaseMean`:
`ℒ(u_f, μ⋆, λ) = ‖(λ / 2) Ŝ_pred⁻¹ μ̂_pred - Q y_ref‖_{((λ / 2) Ŝ_pred⁻¹ - Q)⁻¹}²`
`  - (λ / 2) ‖μ̂_pred‖_{Ŝ_pred⁻¹}² + ‖u_f - u_ref‖_R² + c`. -/
theorem drc_final_opt_eq_final_cvx
    (R : Matrix ι_u ι_u ℝ) {Q : Matrix ι_y ι_y ℝ} (hQ : Q.IsHermitian)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    {S_pred S_hat_pred : Matrix ι_y ι_y ℝ}
    (hS_pred : S_pred.PosDef) (hS_hat : S_hat_pred.PosDef)
    (eps lam : ℝ)
    (hM : ((lam / 2) • S_hat_pred⁻¹ - Q).PosDef)
    (u_f : EuclideanSpace ℝ ι_u) (μ_hat_pred : EuclideanSpace ℝ ι_y) :
    drcInnerLagrangian R Q u_ref y_ref S_pred S_hat_pred eps lam u_f μ_hat_pred
        (drcWorstCaseMean Q y_ref S_hat_pred lam μ_hat_pred) =
      weightedNormSq (((lam / 2) • S_hat_pred⁻¹ - Q)⁻¹)
        (((lam / 2) • S_hat_pred⁻¹).toEuclideanLin μ_hat_pred - Q.toEuclideanLin y_ref) -
      (lam / 2) * weightedNormSq S_hat_pred⁻¹ μ_hat_pred +
      weightedNormSq R (u_f - u_ref) +
      (weightedNormSq Q y_ref + (Q * S_pred).trace -
        (lam / 2) * (Real.log (S_hat_pred.det / S_pred.det) - (Fintype.card ι_y : ℝ) +
          (S_hat_pred⁻¹ * S_pred).trace) + lam * eps) := by
  set P_inv : Matrix ι_y ι_y ℝ := (lam / 2) • S_hat_pred⁻¹
  set M : Matrix ι_y ι_y ℝ := P_inv - Q
  set b : EuclideanSpace ℝ ι_y := P_inv.toEuclideanLin μ_hat_pred - Q.toEuclideanLin y_ref
  set μ_star : EuclideanSpace ℝ ι_y := drcWorstCaseMean Q y_ref S_hat_pred lam μ_hat_pred
  have hP_herm : P_inv.IsHermitian :=
    hS_hat.inv.isHermitian.smul (isSelfAdjoint_iff.mpr rfl)
  have hP_symm : P_inv.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP_herm
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ
  have hM_unit : IsUnit M.det := (isUnit_iff_isUnit_det _).mp hM.isUnit
  have hM_μ_star : M.toEuclideanLin μ_star = b :=
    mul_nonsing_inv_toEuclideanLin hM_unit b
  have hM_quad : weightedNormSq M μ_star = weightedNormSq M⁻¹ b := by
    calc weightedNormSq M μ_star
        = ⟪μ_star, M.toEuclideanLin μ_star⟫ := rfl
      _ = ⟪M⁻¹.toEuclideanLin b, b⟫ := by rw [hM_μ_star]; rfl
      _ = ⟪b, M⁻¹.toEuclideanLin b⟫ := real_inner_comm _ _
      _ = weightedNormSq M⁻¹ b := rfl
  have hQ_exp := weightedNormSq_sub_right_of_isSymm hQ_symm μ_star y_ref
  have hP_exp := weightedNormSq_sub_right_of_isSymm hP_symm μ_star μ_hat_pred
  have hM_sub : weightedNormSq M μ_star = weightedNormSq P_inv μ_star - weightedNormSq Q μ_star :=
    weightedNormSq_sub_left P_inv Q μ_star
  have hcross : ⟪μ_star, P_inv.toEuclideanLin μ_hat_pred⟫ - ⟪μ_star, Q.toEuclideanLin y_ref⟫ =
      weightedNormSq M⁻¹ b := by
    rw [← inner_sub_right]
    change ⟪μ_star, b⟫ = weightedNormSq M⁻¹ b
    calc ⟪μ_star, b⟫ = ⟪μ_star, M.toEuclideanLin μ_star⟫ := by rw [hM_μ_star]
      _ = weightedNormSq M μ_star := rfl
      _ = weightedNormSq M⁻¹ b := hM_quad
  rw [drcInnerLagrangian_def, expectedControlCost_eq R hQ u_ref y_ref u_f μ_star hS_pred.posSemidef,
    InformationTheory.toReal_klDiv_multivariateGaussian μ_star μ_hat_pred hS_pred hS_hat]
  have hquad_neg : ⟪μ_hat_pred - μ_star, S_hat_pred⁻¹.toEuclideanLin (μ_hat_pred - μ_star)⟫ =
      weightedNormSq S_hat_pred⁻¹ (μ_star - μ_hat_pred) := by
    have h : μ_hat_pred - μ_star = -(μ_star - μ_hat_pred) := by abel
    rw [h, map_neg, inner_neg_left, inner_neg_right, neg_neg, weightedNormSq_def]
  rw [hquad_neg]
  have hP_quad : lam * (2⁻¹ * weightedNormSq S_hat_pred⁻¹ (μ_star - μ_hat_pred)) =
      weightedNormSq P_inv (μ_star - μ_hat_pred) := by
    simp only [P_inv, weightedNormSq_smul]
    ring
  have hP_μ_hat : weightedNormSq P_inv μ_hat_pred =
      (lam / 2) * weightedNormSq S_hat_pred⁻¹ μ_hat_pred :=
    weightedNormSq_smul (lam / 2) S_hat_pred⁻¹ μ_hat_pred
  linarith

/-- Hessian matrix `H(λ)` (`main.tex:606–607`, with the exact `λ / 2` KL factor) of the
completed-square distributionally robust control objective when
`μ̂_pred(u_f) = M̂_u u_f + M̂_ini w_ini`:
`H(λ) = (λ² / 4) M̂_uᵀ Ŝ_pred⁻¹ ((λ / 2) Ŝ_pred⁻¹ - Q)⁻¹ Ŝ_pred⁻¹ M̂_u`
`  - (λ / 2) M̂_uᵀ Ŝ_pred⁻¹ M̂_u + R`. -/
@[expose] noncomputable def drcRobustHessian
    (R : Matrix ι_u ι_u ℝ) (Q : Matrix ι_y ι_y ℝ)
    (S_hat_pred : Matrix ι_y ι_y ℝ) (M_hat_u : Matrix ι_y ι_u ℝ)
    (lam : ℝ) : Matrix ι_u ι_u ℝ :=
  (lam ^ 2 / 4) •
      (M_hat_uᵀ * S_hat_pred⁻¹ * (((lam / 2) • S_hat_pred⁻¹ - Q)⁻¹) * S_hat_pred⁻¹ * M_hat_u) -
    (lam / 2) • (M_hat_uᵀ * S_hat_pred⁻¹ * M_hat_u) + R

omit [Fintype ι_u] [DecidableEq ι_u] in
/-- Definitional unfolding of `drcRobustHessian`. -/
theorem drcRobustHessian_def
    (R : Matrix ι_u ι_u ℝ) (Q : Matrix ι_y ι_y ℝ)
    (S_hat_pred : Matrix ι_y ι_y ℝ) (M_hat_u : Matrix ι_y ι_u ℝ)
    (lam : ℝ) :
    drcRobustHessian R Q S_hat_pred M_hat_u lam =
      (lam ^ 2 / 4) •
          (M_hat_uᵀ * S_hat_pred⁻¹ * (((lam / 2) • S_hat_pred⁻¹ - Q)⁻¹) * S_hat_pred⁻¹ * M_hat_u) -
        (lam / 2) • (M_hat_uᵀ * S_hat_pred⁻¹ * M_hat_u) + R := rfl

private lemma weightedNormSq_mul_left
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℝ) (M : Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNormSq (Aᵀ * M * A) x = weightedNormSq M (A.toEuclideanLin x) := by
  rw [weightedNormSq_eq_dotProduct, weightedNormSq_eq_dotProduct]
  change x.ofLp ⬝ᵥ ((Aᵀ * M * A) *ᵥ x.ofLp) = (A *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ (A *ᵥ x.ofLp))
  calc x.ofLp ⬝ᵥ ((Aᵀ * M * A) *ᵥ x.ofLp)
      = x.ofLp ⬝ᵥ (Aᵀ *ᵥ ((M * A) *ᵥ x.ofLp)) := by rw [Matrix.mul_assoc, mulVec_mulVec]
    _ = (x.ofLp ᵥ* Aᵀ) ⬝ᵥ ((M * A) *ᵥ x.ofLp) := Matrix.dotProduct_mulVec _ _ _
    _ = (A *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ (A *ᵥ x.ofLp)) := by rw [Matrix.vecMul_transpose, mulVec_mulVec]

/-- Exact quadratic decomposition (`main.tex:601–609`) of the distributionally robust objective
under the affine predictor `μ̂_pred(u_f) = M̂_u u_f + m_ini`:
the objective equals `‖u_f‖_{H(λ)}² + 2 ⟪ℓ, u_f⟫ + c₀` for a constant vector `ℓ` and scalar `c₀`
independent of `u_f`. -/
theorem drc_final_cvx_quadratic_hessian
    {R : Matrix ι_u ι_u ℝ} (hR : R.IsHermitian)
    {Q : Matrix ι_y ι_y ℝ} (hQ : Q.IsHermitian)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    {S_pred S_hat_pred : Matrix ι_y ι_y ℝ}
    (hS_pred : S_pred.PosDef) (hS_hat : S_hat_pred.PosDef)
    (eps lam : ℝ)
    (hM : ((lam / 2) • S_hat_pred⁻¹ - Q).PosDef)
    (M_hat_u : Matrix ι_y ι_u ℝ) (m_ini : EuclideanSpace ℝ ι_y) :
    ∃ (ℓ : EuclideanSpace ℝ ι_u) (c₀ : ℝ),
      ∀ u_f : EuclideanSpace ℝ ι_u,
        drcInnerLagrangian R Q u_ref y_ref S_pred S_hat_pred eps lam u_f
            (M_hat_u.toEuclideanLin u_f + m_ini)
            (drcWorstCaseMean Q y_ref S_hat_pred lam (M_hat_u.toEuclideanLin u_f + m_ini)) =
          weightedNormSq (drcRobustHessian R Q S_hat_pred M_hat_u lam) u_f +
            2 * ⟪ℓ, u_f⟫ + c₀ := by
  set P_inv : Matrix ι_y ι_y ℝ := (lam / 2) • S_hat_pred⁻¹
  set M_inv : Matrix ι_y ι_y ℝ := ((lam / 2) • S_hat_pred⁻¹ - Q)⁻¹
  have hP_herm : P_inv.IsHermitian :=
    hS_hat.inv.isHermitian.smul (isSelfAdjoint_iff.mpr rfl)
  have hM_inv_symm : M_inv.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hM.inv.isHermitian
  have hP_symm : P_inv.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP_herm
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR
  set a : EuclideanSpace ℝ ι_y := P_inv.toEuclideanLin m_ini - Q.toEuclideanLin y_ref
  let c_const : ℝ := weightedNormSq Q y_ref + (Q * S_pred).trace -
    (lam / 2) * (Real.log (S_hat_pred.det / S_pred.det) - (Fintype.card ι_y : ℝ) +
      (S_hat_pred⁻¹ * S_pred).trace) + lam * eps
  refine ⟨(P_inv * M_hat_u)ᵀ.toEuclideanLin (M_inv.toEuclideanLin a) -
      (P_inv * M_hat_u)ᵀ.toEuclideanLin m_ini - R.toEuclideanLin u_ref,
    weightedNormSq M_inv a - weightedNormSq P_inv m_ini + weightedNormSq R u_ref + c_const, ?_⟩
  intro u_f
  rw [drc_final_opt_eq_final_cvx R hQ u_ref y_ref hS_pred hS_hat eps lam hM u_f]
  have hlin_split :
      P_inv.toEuclideanLin (M_hat_u.toEuclideanLin u_f + m_ini) - Q.toEuclideanLin y_ref =
        (P_inv * M_hat_u).toEuclideanLin u_f + a := by
    ext j
    change (P_inv *ᵥ (M_hat_u *ᵥ u_f.ofLp + m_ini.ofLp) - Q *ᵥ y_ref.ofLp) j =
      ((P_inv * M_hat_u) *ᵥ u_f.ofLp + (P_inv *ᵥ m_ini.ofLp - Q *ᵥ y_ref.ofLp)) j
    rw [mulVec_add, ← mulVec_mulVec]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hterm1 :=
    weightedNormSq_add_right_of_isSymm hM_inv_symm ((P_inv * M_hat_u).toEuclideanLin u_f) a
  have hterm2 := weightedNormSq_add_right_of_isSymm hP_symm (M_hat_u.toEuclideanLin u_f) m_ini
  have hterm3 := weightedNormSq_sub_right_of_isSymm hR_symm u_f u_ref
  have hP_scale :
      (lam / 2) * weightedNormSq S_hat_pred⁻¹ (M_hat_u.toEuclideanLin u_f + m_ini) =
        weightedNormSq P_inv (M_hat_u.toEuclideanLin u_f + m_ini) :=
    (weightedNormSq_smul (lam / 2) S_hat_pred⁻¹ _).symm
  have hH_quad :
      weightedNormSq (drcRobustHessian R Q S_hat_pred M_hat_u lam) u_f =
        weightedNormSq M_inv ((P_inv * M_hat_u).toEuclideanLin u_f) -
          weightedNormSq P_inv (M_hat_u.toEuclideanLin u_f) + weightedNormSq R u_f := by
    rw [drcRobustHessian_def, weightedNormSq_add_left, weightedNormSq_sub_left,
      weightedNormSq_smul, weightedNormSq_smul]
    have hmat1 :
        M_hat_uᵀ * S_hat_pred⁻¹ * M_inv * S_hat_pred⁻¹ * M_hat_u =
          (S_hat_pred⁻¹ * M_hat_u)ᵀ * M_inv * (S_hat_pred⁻¹ * M_hat_u) := by
      rw [Matrix.transpose_mul, Matrix.isHermitian_iff_isSymm.mp hS_hat.inv.isHermitian]
      simp only [Matrix.mul_assoc]
    rw [hmat1, weightedNormSq_mul_left, weightedNormSq_mul_left]
    have hP_lin : (P_inv * M_hat_u).toEuclideanLin u_f =
        (lam / 2) • (S_hat_pred⁻¹ * M_hat_u).toEuclideanLin u_f := by
      ext i
      simp [P_inv, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Finset.mul_sum]
    conv_rhs =>
      rw [hP_lin, weightedNormSq_def, map_smul, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      dsimp only [P_inv]
      rw [weightedNormSq_smul]
    simp only [weightedNormSq_def]
    ring
  have hadj1 :
      ⟪(P_inv * M_hat_u).toEuclideanLin u_f, M_inv.toEuclideanLin a⟫ =
        ⟪(P_inv * M_hat_u)ᵀ.toEuclideanLin (M_inv.toEuclideanLin a), u_f⟫ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toLpLin, toLin'_apply]
    rw [dotProduct_comm]
    change ((P_inv * M_hat_u) *ᵥ u_f.ofLp) ⬝ᵥ (M_inv *ᵥ a.ofLp) =
      u_f.ofLp ⬝ᵥ ((P_inv * M_hat_u)ᵀ *ᵥ (M_inv *ᵥ a.ofLp))
    calc ((P_inv * M_hat_u) *ᵥ u_f.ofLp) ⬝ᵥ (M_inv *ᵥ a.ofLp)
        = (u_f.ofLp ᵥ* (P_inv * M_hat_u)ᵀ) ⬝ᵥ (M_inv *ᵥ a.ofLp) := by
            rw [Matrix.vecMul_transpose]
      _ = u_f.ofLp ⬝ᵥ ((P_inv * M_hat_u)ᵀ *ᵥ (M_inv *ᵥ a.ofLp)) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
  have hadj2 :
      ⟪M_hat_u.toEuclideanLin u_f, P_inv.toEuclideanLin m_ini⟫ =
        ⟪(P_inv * M_hat_u)ᵀ.toEuclideanLin m_ini, u_f⟫ := by
    have h1 : ⟪M_hat_u.toEuclideanLin u_f, P_inv.toEuclideanLin m_ini⟫ =
        ⟪(P_inv * M_hat_u).toEuclideanLin u_f, m_ini⟫ := by
      have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP_herm
        (M_hat_u.toEuclideanLin u_f) m_ini
      rw [hsym.symm]
      congr 1
      ext j
      change (P_inv *ᵥ (M_hat_u *ᵥ u_f.ofLp)) j = ((P_inv * M_hat_u) *ᵥ u_f.ofLp) j
      rw [mulVec_mulVec]
    rw [h1]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toLpLin, toLin'_apply]
    rw [dotProduct_comm]
    change ((P_inv * M_hat_u) *ᵥ u_f.ofLp) ⬝ᵥ m_ini.ofLp =
      u_f.ofLp ⬝ᵥ ((P_inv * M_hat_u)ᵀ *ᵥ m_ini.ofLp)
    calc ((P_inv * M_hat_u) *ᵥ u_f.ofLp) ⬝ᵥ m_ini.ofLp
        = (u_f.ofLp ᵥ* (P_inv * M_hat_u)ᵀ) ⬝ᵥ m_ini.ofLp := by
            rw [Matrix.vecMul_transpose]
      _ = u_f.ofLp ⬝ᵥ ((P_inv * M_hat_u)ᵀ *ᵥ m_ini.ofLp) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
  have hadj3 :
      ⟪u_f, R.toEuclideanLin u_ref⟫ = ⟪R.toEuclideanLin u_ref, u_f⟫ := real_inner_comm _ _
  have hlin_comb :
      ⟪(P_inv * M_hat_u)ᵀ.toEuclideanLin (M_inv.toEuclideanLin a) -
          (P_inv * M_hat_u)ᵀ.toEuclideanLin m_ini - R.toEuclideanLin u_ref, u_f⟫ =
        ⟪(P_inv * M_hat_u)ᵀ.toEuclideanLin (M_inv.toEuclideanLin a), u_f⟫ -
          ⟪(P_inv * M_hat_u)ᵀ.toEuclideanLin m_ini, u_f⟫ -
          ⟪R.toEuclideanLin u_ref, u_f⟫ := by
    simp only [inner_sub_left]
  rw [hlin_split, hP_scale, hterm1, hterm2, hterm3, hH_quad, hadj1, hadj2, hadj3, hlin_comb]
  dsimp only [c_const]
  ring

private lemma convexOn_weightedNormSq_of_posSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    {s : Set (EuclideanSpace ℝ ι)} (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun x ↦ weightedNormSq H x) := by
  refine ⟨hs, ?_⟩
  intro x _ y _ a b ha hb hab
  have hH_symm : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH.isHermitian
  have hnn : 0 ≤ (a * b) * weightedNormSq H (x - y) :=
    mul_nonneg (mul_nonneg ha hb) (Matrix.PosSemidef.weightedNormSq_nonneg hH _)
  have hexp : weightedNormSq H (a • x + b • y) =
      (a ^ 2) * weightedNormSq H x + 2 * (a * b) * ⟪x, H.toEuclideanLin y⟫ +
        (b ^ 2) * weightedNormSq H y := by
    rw [weightedNormSq_add_right_of_isSymm hH_symm]
    simp only [weightedNormSq_def, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    ring
  have hsub := weightedNormSq_sub_right_of_isSymm hH_symm x y
  have halg : weightedNormSq H (a • x + b • y) + (a * b) * weightedNormSq H (x - y) =
      (a + b) * (a * weightedNormSq H x + b * weightedNormSq H y) := by
    rw [hexp, hsub]
    ring
  rw [hab, one_mul] at halg
  dsimp only [smul_eq_mul]
  linarith

/-- Convexity of the distributionally robust upper-bound control problem (`\label{eq:final_cvx}`,
`main.tex:610`): whenever `H(λ) ∈ 𝕊_{≥ 0}` and `𝒰` is convex, the objective in is convex on `𝒰`. -/
theorem convexOn_drc_final_cvx
    {R : Matrix ι_u ι_u ℝ} (hR : R.IsHermitian)
    {Q : Matrix ι_y ι_y ℝ} (hQ : Q.IsHermitian)
    (u_ref : EuclideanSpace ℝ ι_u) (y_ref : EuclideanSpace ℝ ι_y)
    {S_pred S_hat_pred : Matrix ι_y ι_y ℝ}
    (hS_pred : S_pred.PosDef) (hS_hat : S_hat_pred.PosDef)
    (eps lam : ℝ)
    (hM : ((lam / 2) • S_hat_pred⁻¹ - Q).PosDef)
    (M_hat_u : Matrix ι_y ι_u ℝ) (m_ini : EuclideanSpace ℝ ι_y)
    (hH : (drcRobustHessian R Q S_hat_pred M_hat_u lam).PosSemidef)
    {𝒰 : Set (EuclideanSpace ℝ ι_u)} (h𝒰 : Convex ℝ 𝒰) :
    ConvexOn ℝ 𝒰 (fun u_f ↦
      drcInnerLagrangian R Q u_ref y_ref S_pred S_hat_pred eps lam u_f
        (M_hat_u.toEuclideanLin u_f + m_ini)
        (drcWorstCaseMean Q y_ref S_hat_pred lam (M_hat_u.toEuclideanLin u_f + m_ini))) := by
  obtain ⟨ℓ, c₀, hquad⟩ :=
    drc_final_cvx_quadratic_hessian hR hQ u_ref y_ref hS_pred hS_hat eps lam hM M_hat_u m_ini
  have h_eq : (fun u_f ↦
      drcInnerLagrangian R Q u_ref y_ref S_pred S_hat_pred eps lam u_f
        (M_hat_u.toEuclideanLin u_f + m_ini)
        (drcWorstCaseMean Q y_ref S_hat_pred lam (M_hat_u.toEuclideanLin u_f + m_ini))) =
      fun u_f ↦ weightedNormSq (drcRobustHessian R Q S_hat_pred M_hat_u lam) u_f +
        (2 * ⟪ℓ, u_f⟫ + c₀) := by
    funext u_f
    rw [hquad u_f]
    ring
  rw [h_eq]
  refine (convexOn_weightedNormSq_of_posSemidef hH h𝒰).add ?_
  refine ⟨h𝒰, ?_⟩
  intro x _ y _ a b _ _ hab
  simp only [inner_add_right, inner_smul_right, smul_eq_mul]
  calc 2 * (a * ⟪ℓ, x⟫ + b * ⟪ℓ, y⟫) + c₀
      = a * (2 * ⟪ℓ, x⟫ + c₀) + b * (2 * ⟪ℓ, y⟫ + c₀) + (1 - (a + b)) * c₀ := by ring
    _ ≤ a * (2 * ⟪ℓ, x⟫ + c₀) + b * (2 * ⟪ℓ, y⟫ + c₀) := by rw [hab]; simp

end DistributionallyRobust

end Papers.arxiv_2504_15838
