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

public import PaperLib.Statistics.LinearModel.DegreesOfFreedom
public import Papers.arxiv_2511_21595.AdaptiveGroupLasso
public import Papers.arxiv_2511_21595.AdaptiveGroupLassoUnbiased
public import Papers.arxiv_2511_21595.Defs
public import Papers.arxiv_2511_21595.GroupPenalty
public import Papers.arxiv_2511_21595.TechnicalLemmas

import PaperLib.Probability.SteinMethod.MultivariateNormal
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Adaptive Group Lasso with Reciprocal OLS Norm Weights (Corollaries 6 and 7)

Formalization of Corollaries 6 and 7 (`secs/2_theory.tex:198-222`, `secs/5_appendix_A.tex:512-533`)
of Mauro Bernardi, Antonio Canale, and Marco Stefanucci, *"Degrees of Freedom in Penalized
Regression: Model Selection with Adaptive Penalties"*, `arXiv:2511.21595v3`, proved under standard
Lean axioms.

## Main declarations

- `groupPhiRecipBlock`, `groupPhiRecipMatrix`, `groupAdaptRecipMatrix`: positive reciprocal
  group-sensitivity blocks $\hat{\beta}_g (\hat{\beta}_g^{\mathsf{LS}})^\top /
  (\lVert \hat{\beta}_g \rVert_2 \lVert \hat{\beta}_g^{\mathsf{LS}} \rVert_2^3)$ and
  $C^+ = M_S \Phi_S^+ M_S^\top$.
- `coro_df_adaglasso_nonortho_fderiv`, `coro_df_adaglasso_nonortho_unbiased`: Corollary 7
  pointwise Fréchet divergence and unconditional Gaussian Stein unbiasedness for non-orthonormal
  designs with $w_g = 1 / \lVert \hat{\beta}_g^{\mathsf{LS}} \rVert_2$.
- `coro_df_adaglasso_ortho_fderiv`, `coro_df_adaglasso_ortho_unbiased`: Corollary 6 simplified
  orthonormal design formulas under `gramMatrix X = 1`.

## Source correspondence

- `\label{th:df_adaglasso_ortho}` (`secs/2_theory.tex:198-209`, `secs/5_appendix_A.tex:512-521`):
  `coro_df_adaglasso_ortho_fderiv`, `coro_df_adaglasso_ortho_unbiased`.
- `\label{th:df_adaglasso_nonortho}` (`secs/2_theory.tex:210-222`,
  `secs/5_appendix_A.tex:524-533`): `coro_df_adaglasso_nonortho_fderiv`,
  `coro_df_adaglasso_nonortho_unbiased`.

## Formalization notes

None beyond the global $\hat{\beta}_g^{\mathsf{LS}}$ subscript notation noted in Theorem 6 (see
`Papers/arxiv-2511.21595/README.md` (`## Formalization Notes`)).
-/

public section

namespace Papers.arxiv_2511_21595

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Positive Reciprocal Group Sensitivity Matrices and Pointwise Corollaries 6--7 -/

section ReciprocalBlocks

variable {n G : ℕ} {nGroup : Fin G → ℕ}

/-- Single-group reciprocal adaptive sensitivity block
$(\lVert v \rVert_2 \lVert v^{\mathsf{LS}} \rVert_2^3)^{-1} v (v^{\mathsf{LS}})^\top$ on
`Fin m`. -/
noncomputable def groupPhiRecipBlock {m : ℕ} (v vLS : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / (vecNorm v * vecNorm vLS ^ 3)) • Matrix.vecMulVec v vLS

theorem groupPhiRecipBlock_def {m : ℕ} (v vLS : Fin m → ℝ) :
    groupPhiRecipBlock v vLS =
      (1 / (vecNorm v * vecNorm vLS ^ 3)) • Matrix.vecMulVec v vLS := by
  rfl

@[simp, grind =]
theorem groupPhiRecipBlock_apply {m : ℕ} (v vLS : Fin m → ℝ) (i j : Fin m) :
    groupPhiRecipBlock v vLS i j = (1 / (vecNorm v * vecNorm vLS ^ 3)) * (v i * vLS j) := by
  simp [groupPhiRecipBlock_def, Matrix.vecMulVec_apply]

/-- Block-diagonal reciprocal adaptive sensitivity matrix
$\Phi_S^+ = \mathrm{blockdiag}_{g \in S}(\Phi_g^+)$. -/
noncomputable def groupPhiRecipMatrix (β βLS : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) :
    Matrix (ActiveGroupIdx nGroup S) (ActiveGroupIdx nGroup S) ℝ :=
  Matrix.blockDiagonal' fun g : S ↦ groupPhiRecipBlock (groupSlice β g.1) (groupSlice βLS g.1)

theorem groupPhiRecipMatrix_def (β βLS : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) :
    groupPhiRecipMatrix β βLS S = Matrix.blockDiagonal' fun g : S ↦
      groupPhiRecipBlock (groupSlice β g.1) (groupSlice βLS g.1) := by
  rfl

@[simp, grind =]
theorem groupPhiRecipMatrix_apply_same (β βLS : GroupIdx nGroup → ℝ) (S : Finset (Fin G))
    (g : S) (k₁ k₂ : Fin (nGroup g.1)) :
    groupPhiRecipMatrix β βLS S ⟨g, k₁⟩ ⟨g, k₂⟩ =
      groupPhiRecipBlock (groupSlice β g.1) (groupSlice βLS g.1) k₁ k₂ := by
  simp [groupPhiRecipMatrix_def]

/-- Active-group reciprocal adaptive matrix
$C^+ = X_S (X_S^\top X_S)^{-1} \Phi_S^+ (X_S^\top X_S)^{-1} X_S^\top \in \mathbb{R}^{n \times n}$.
-/
noncomputable def groupAdaptRecipMatrix (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (β βLS : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) : Matrix (Fin n) (Fin n) ℝ :=
  let X_S := groupActiveDesign X S
  let M_S := X_S * (gramMatrix X_S)⁻¹
  M_S * groupPhiRecipMatrix β βLS S * M_Sᵀ

theorem groupAdaptRecipMatrix_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (β βLS : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) :
    groupAdaptRecipMatrix X β βLS S =
      (groupActiveDesign X S * (gramMatrix (groupActiveDesign X S))⁻¹) *
        groupPhiRecipMatrix β βLS S *
        (groupActiveDesign X S * (gramMatrix (groupActiveDesign X S))⁻¹)ᵀ := by
  rfl

/-- Under `gramMatrix X = 1`, `groupAdaptRecipMatrix X β βLS S` simplifies to
`X_S * groupPhiRecipMatrix β βLS S * X_Sᵀ`. -/
theorem groupAdaptRecipMatrix_of_orthonormal {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hortho : gramMatrix X = 1) (β βLS : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) :
    groupAdaptRecipMatrix X β βLS S =
      groupActiveDesign X S * groupPhiRecipMatrix β βLS S * (groupActiveDesign X S)ᵀ := by
  rw [groupAdaptRecipMatrix_def, gramMatrix_groupActiveDesign_of_orthonormal hortho S, inv_one,
    Matrix.mul_one]

private theorem groupPhiBlock_neg_inv_sq_eq {m : ℕ} (v vLS : Fin m → ℝ) :
    groupPhiBlock (-1 / vecNorm vLS ^ 2) v vLS = -groupPhiRecipBlock v vLS := by
  ext i j; rw [groupPhiBlock_apply, Matrix.neg_apply, groupPhiRecipBlock_apply]
  by_cases hv : vecNorm v = 0 <;> by_cases hls : vecNorm vLS = 0
  · rw [hv, hls]; norm_num
  · rw [hv]; norm_num
  · rw [hls]; norm_num
  · field_simp [hv, hls]

private theorem groupPhiMatrix_neg_inv_sq_eq (β βLS : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) :
    groupPhiMatrix (fun _ r ↦ -1 / r ^ 2) β βLS S = -groupPhiRecipMatrix β βLS S := by
  ext ⟨g₁, k₁⟩ ⟨g₂, k₂⟩
  by_cases hg : g₁ = g₂
  · subst hg
    rw [groupPhiMatrix_apply_same, Matrix.neg_apply, groupPhiRecipMatrix_apply_same,
      ← Matrix.neg_apply, ← groupPhiBlock_neg_inv_sq_eq]
  · simp [groupPhiMatrix_def, groupPhiRecipMatrix_def, Matrix.blockDiagonal'_apply, hg]

private theorem groupAdaptMatrix_neg_inv_sq_eq (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (β βLS : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) :
    groupAdaptMatrix X (fun _ r ↦ -1 / r ^ 2) β βLS S = -groupAdaptRecipMatrix X β βLS S := by
  rw [groupAdaptMatrix_def, groupAdaptRecipMatrix_def, groupPhiMatrix_neg_inv_sq_eq,
    Matrix.mul_neg, Matrix.neg_mul]

private theorem adaGroupLassoDofEst_recip_eq (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (γ : ℝ) (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
      fun z g ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X z) g)
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    let S := groupActiveSet βhat
    adaGroupLassoDofEst X (fun _ r ↦ 1 / r) (fun _ r ↦ -1 / r ^ 2) γ y =
      (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X (wFun y) βhat S)⁻¹ *
        (groupHatMatrix X S + γ • groupAdaptRecipMatrix X βhat βLS S)).trace := by
  intro wFun βLS βhat S
  rw [adaGroupLassoDofEst_def]; dsimp only
  rw [groupAdaptMatrix_neg_inv_sq_eq, smul_neg, sub_neg_eq_add]

private theorem continuousAt_inv_vecNorm_groupOls (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (g : Fin G) {y : Fin n → ℝ}
    (hLS : 1 ≤ nGroup g → groupSlice (multipleOlsEstimate X y) g ≠ 0) :
    ContinuousAt (fun z ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X z) g)) y := by
  by_cases hg0 : nGroup g = 0
  · have hconst : (fun z ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X z) g)) = fun _ ↦ 0 := by
      funext z
      have hz0 : groupSlice (multipleOlsEstimate X z) g = 0 :=
        funext fun k ↦ Fin.elim0 (hg0 ▸ k)
      rw [hz0, vecNorm_zero, div_zero]
    rw [hconst]; exact continuousAt_const
  · have hne_vec : groupSlice (multipleOlsEstimate X y) g ≠ 0 :=
      hLS (Nat.pos_of_ne_zero hg0)
    have hne_norm : vecNorm (groupSlice (multipleOlsEstimate X y) g) ≠ 0 :=
      (vecNorm_pos_iff.mpr hne_vec).ne'
    let eOut := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (nGroup g) ↦ ℝ)
    have heq : (fun z ↦ vecNorm (groupSlice (multipleOlsEstimate X z) g)) =
        fun z ↦ ‖eOut.symm (groupOlsSliceCLM X g z)‖ := funext fun z ↦ by
      rw [vecNorm_apply, groupOlsSliceCLM_apply]; rfl
    have hnorm_cont : ContinuousAt
        (fun z ↦ vecNorm (groupSlice (multipleOlsEstimate X z) g)) y := by
      rw [heq]; exact ((continuous_norm.comp eOut.symm.continuous).comp
        (groupOlsSliceCLM X g).continuous).continuousAt
    exact continuousAt_const.div hnorm_cont hne_norm

private theorem mem_groupActiveSet_ols_ne_zero {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    {wFun : (Fin n → ℝ) → Fin G → ℝ} {γ : ℝ} {y : Fin n → ℝ}
    (hLS : ∀ g : Fin G, 1 ≤ nGroup g → groupSlice (multipleOlsEstimate X y) g ≠ 0)
    {g : Fin G} (hg : g ∈ groupActiveSet (adaGroupLassoEst X wFun γ y)) :
    groupSlice (multipleOlsEstimate X y) g ≠ 0 :=
  hLS g (Nat.pos_of_ne_zero fun h0 ↦
    mem_groupActiveSet_iff.mp hg (funext fun k ↦ Fin.elim0 (h0 ▸ k)))

/-- **Corollary 7 (`\label{th:df_adaglasso_nonortho}`, pointwise Fréchet divergence)**:
for a full-column-rank design `X` and reciprocal OLS group-norm weights
$w_g = 1 / \lVert \hat{\beta}_g^{\mathsf{LS}} \rVert_2$, at any regular response `y` where every
nonempty group OLS slice is nonzero, `adaGroupLassoFitted` is Fréchet differentiable with
Jacobian `(I_n + γ B)⁻¹ (A + γ M_S Φ_S⁺ P_Sᵀ)` and Stein divergence
`trace ((I_n + γ B)⁻¹ (A + γ C⁺))`. -/
theorem coro_df_adaglasso_nonortho_fderiv {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) {γ : ℝ} (hγ : 0 < γ) {y : Fin n → ℝ}
    (hLS : ∀ g : Fin G, 1 ≤ nGroup g → groupSlice (multipleOlsEstimate X y) g ≠ 0)
    (hreg : IsRegularGroupLasso X y γ
      (fun g ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X y) g))) :
    let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
      fun z g ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X z) g)
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    let S := groupActiveSet βhat; let X_S := groupActiveDesign X S
    let M_S := X_S * (gramMatrix X_S)⁻¹
    let P_S := groupActiveDesign (X * (gramMatrix X)⁻¹) S
    let A := groupHatMatrix X S; let B := groupShrinkMatrix X (wFun y) βhat S
    HasFDerivAt (adaGroupLassoFitted X wFun γ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B)⁻¹ *
          (A + γ • (M_S * groupPhiRecipMatrix βhat βLS S * P_Sᵀ))))) y ∧
      DifferentiableAt ℝ
        (fun z : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (adaGroupLassoFitted X wFun γ z.ofLp))
        (WithLp.toLp 2 y) ∧
      steinDivergence
        (fun z : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (adaGroupLassoFitted X wFun γ z.ofLp))
        (WithLp.toLp 2 y) =
        (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B)⁻¹ *
          (A + γ • groupAdaptRecipMatrix X βhat βLS S)).trace := by
  intro wFun βLS βhat S X_S M_S P_S A B
  have hLS_act : ∀ g ∈ S, groupSlice (multipleOlsEstimate X y) g ≠ 0 := fun g hg ↦
    mem_groupActiveSet_ols_ne_zero hLS hg
  have hderiv_act : ∀ g ∈ S, HasDerivAt (fun r : ℝ ↦ 1 / r)
      (-1 / vecNorm (groupSlice (multipleOlsEstimate X y) g) ^ 2)
      (vecNorm (groupSlice (multipleOlsEstimate X y) g)) := fun g hg ↦ by
    simpa [one_div, neg_div] using hasDerivAt_inv (vecNorm_pos_iff.mpr (hLS_act g hg)).ne'
  have hfd := thm_df_adaglasso_general_weights_hasFDerivAt hX hγ.le
    (wMag := fun _ r ↦ 1 / r) (wDeriv := fun _ r ↦ -1 / r ^ 2)
    (fun _ _ _ ↦ by positivity) hreg
    (fun g _ ↦ continuousAt_inv_vecNorm_groupOls X g (hLS g)) hLS_act hderiv_act
  obtain ⟨hdiff, hdiv⟩ := thm_df_adaglasso_general_weights_fderiv hX hγ.le
    (wMag := fun _ r ↦ 1 / r) (wDeriv := fun _ r ↦ -1 / r ^ 2)
    (fun _ _ _ ↦ by positivity) hreg
    (fun g _ ↦ continuousAt_inv_vecNorm_groupOls X g (hLS g)) hLS_act hderiv_act
  dsimp only at hfd hdiff hdiv ⊢
  rw [groupPhiMatrix_neg_inv_sq_eq, Matrix.mul_neg, Matrix.neg_mul, smul_neg,
    sub_neg_eq_add] at hfd
  exact ⟨hfd, hdiff, hdiv.trans (adaGroupLassoDofEst_recip_eq X γ y)⟩

/-- **Corollary 6 (`\label{th:df_adaglasso_ortho}`, pointwise Fréchet divergence)**:
for an orthonormal design `gramMatrix X = 1` and reciprocal OLS group-norm weights
$w_g = 1 / \lVert \hat{\beta}_g^{\mathsf{LS}} \rVert_2$, at any regular response `y` where every
nonempty group OLS slice is nonzero, `adaGroupLassoFitted` is Fréchet differentiable with
Jacobian `(I_n + γ X_S Π_S X_Sᵀ)⁻¹ (X_S X_Sᵀ + γ X_S Φ_S⁺ X_Sᵀ)` and Stein divergence equal to its
trace. -/
theorem coro_df_adaglasso_ortho_fderiv {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hortho : gramMatrix X = 1) {γ : ℝ} (hγ : 0 < γ) {y : Fin n → ℝ}
    (hLS : ∀ g : Fin G, 1 ≤ nGroup g → groupSlice (multipleOlsEstimate X y) g ≠ 0)
    (hreg : IsRegularGroupLasso X y γ
      (fun g ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X y) g))) :
    let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
      fun z g ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X z) g)
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    let S := groupActiveSet βhat; let X_S := groupActiveDesign X S
    HasFDerivAt (adaGroupLassoFitted X wFun γ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        (((1 : Matrix (Fin n) (Fin n) ℝ) +
            γ • (X_S * groupPiMatrix (wFun y) βhat S * X_Sᵀ))⁻¹ *
          (X_S * X_Sᵀ + γ • (X_S * groupPhiRecipMatrix βhat βLS S * X_Sᵀ))))) y ∧
      DifferentiableAt ℝ
        (fun z : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (adaGroupLassoFitted X wFun γ z.ofLp))
        (WithLp.toLp 2 y) ∧
      steinDivergence
        (fun z : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (adaGroupLassoFitted X wFun γ z.ofLp))
        (WithLp.toLp 2 y) =
        (((1 : Matrix (Fin n) (Fin n) ℝ) +
            γ • (X_S * groupPiMatrix (wFun y) βhat S * X_Sᵀ))⁻¹ *
          (X_S * X_Sᵀ + γ • (X_S * groupPhiRecipMatrix βhat βLS S * X_Sᵀ))).trace := by
  have hX := injective_of_gramMatrix_eq_one_ag hortho
  obtain ⟨hfd, hdiff, hdiv⟩ := coro_df_adaglasso_nonortho_fderiv hX hγ hLS hreg
  dsimp only at hfd hdiff hdiv ⊢
  rw [groupShrinkMatrix_of_orthonormal hortho, groupHatMatrix_of_orthonormal hortho,
    show X * (gramMatrix X)⁻¹ = X by rw [hortho, inv_one, Matrix.mul_one],
    gramMatrix_groupActiveDesign_of_orthonormal hortho, inv_one, Matrix.mul_one] at hfd
  rw [groupShrinkMatrix_of_orthonormal hortho, groupHatMatrix_of_orthonormal hortho,
    groupAdaptRecipMatrix_of_orthonormal hortho] at hdiv
  exact ⟨hfd, hdiff, hdiv⟩

end ReciprocalBlocks

/-! ### 2. Locally Lipschitz Regular Extension and Gaussian Stein Unbiasedness -/

section ReciprocalUnbiased

variable {n G : ℕ} {nGroup : Fin G → ℕ}

private abbrev nGroupSub {G : ℕ} (nGroup : Fin G → ℕ) (S : Finset (Fin G)) : Fin S.card → ℕ :=
  fun i ↦ nGroup (S.orderIsoOfFin rfl i).1

private def activeGroupSubEquiv {G : ℕ} (nGroup : Fin G → ℕ) (S : Finset (Fin G)) :
    GroupIdx (nGroupSub nGroup S) ≃ ActiveGroupIdx nGroup S where
  toFun idx := ⟨S.orderIsoOfFin rfl idx.1, idx.2⟩
  invFun idx := ⟨(S.orderIsoOfFin rfl).symm idx.1, Fin.cast (congrArg nGroup
    (congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply idx.1)).symm) idx.2⟩
  left_inv := fun ⟨i, k⟩ ↦ Sigma.ext ((S.orderIsoOfFin rfl).symm_apply_apply i)
    ((Fin.heq_ext_iff (by simp)).mpr rfl)
  right_inv := fun ⟨g, k⟩ ↦ Sigma.ext ((S.orderIsoOfFin rfl).apply_symm_apply g)
    ((Fin.heq_ext_iff (by simp)).mpr rfl)

private def groupActiveSubmatrix (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (S : Finset (Fin G)) :
    Matrix (Fin n) (GroupIdx (nGroupSub nGroup S)) ℝ :=
  (groupActiveDesign X S).submatrix id (activeGroupSubEquiv nGroup S)

private theorem groupActiveSubmatrix_apply (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (S : Finset (Fin G)) (r : Fin n) (idx : GroupIdx (nGroupSub nGroup S)) :
    groupActiveSubmatrix X S r idx = X r ⟨(S.orderIsoOfFin rfl idx.1).1, idx.2⟩ := by
  simp [groupActiveSubmatrix, groupActiveDesign_apply, activeGroupSubEquiv]

private def extendGroupVec {G : ℕ} {nGroup : Fin G → ℕ} (S : Finset (Fin G))
    (u : ActiveGroupIdx nGroup S → ℝ) : GroupIdx nGroup → ℝ :=
  fun idx ↦ if h : idx.1 ∈ S then u ⟨⟨idx.1, h⟩, idx.2⟩ else 0

private def extendGroupSubvec {G : ℕ} {nGroup : Fin G → ℕ} (S : Finset (Fin G))
    (u : GroupIdx (nGroupSub nGroup S) → ℝ) : GroupIdx nGroup → ℝ :=
  extendGroupVec S (u ∘ (activeGroupSubEquiv nGroup S).symm)

private theorem extendGroupVec_of_mem {S : Finset (Fin G)} (u : ActiveGroupIdx nGroup S → ℝ)
    {g : Fin G} (hg : g ∈ S) (k : Fin (nGroup g)) :
    extendGroupVec S u ⟨g, k⟩ = u ⟨⟨g, hg⟩, k⟩ := by
  simp [extendGroupVec, hg]

private theorem extendGroupVec_of_notMem {S : Finset (Fin G)} (u : ActiveGroupIdx nGroup S → ℝ)
    {g : Fin G} (hg : g ∉ S) (k : Fin (nGroup g)) :
    extendGroupVec S u ⟨g, k⟩ = 0 := by
  simp [extendGroupVec, hg]

private theorem groupSlice_extendGroupVec_of_notMem {S : Finset (Fin G)}
    (u : ActiveGroupIdx nGroup S → ℝ) {g : Fin G} (hg : g ∉ S) :
    groupSlice (extendGroupVec S u) g = 0 := by
  ext k; rw [groupSlice_apply, Pi.zero_apply, extendGroupVec_of_notMem u hg k]

private theorem extendGroupSubvec_of_notMem {S : Finset (Fin G)}
    (u : GroupIdx (nGroupSub nGroup S) → ℝ) {g : Fin G} (hg : g ∉ S) (k : Fin (nGroup g)) :
    extendGroupSubvec S u ⟨g, k⟩ = 0 :=
  extendGroupVec_of_notMem _ hg k

private theorem groupSlice_extendGroupSubvec_of_notMem {S : Finset (Fin G)}
    (u : GroupIdx (nGroupSub nGroup S) → ℝ) {g : Fin G} (hg : g ∉ S) :
    groupSlice (extendGroupSubvec S u) g = 0 :=
  groupSlice_extendGroupVec_of_notMem _ hg

private lemma sum_fin_cast_eq {α : Type*} [AddCommMonoid α] {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (f : Fin m₁ → α) (g : Fin m₂ → α)
    (hfg : ∀ (k₁ : Fin m₁) (k₂ : Fin m₂), k₁.1 = k₂.1 → f k₁ = g k₂) :
    (∑ k₁ : Fin m₁, f k₁) = ∑ k₂ : Fin m₂, g k₂ := by
  subst h; exact Finset.sum_congr rfl fun k _ ↦ hfg k k rfl

private lemma vecNorm_eq_of_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : Fin m₁ → ℝ) (v : Fin m₂ → ℝ)
    (huv : ∀ (k₁ : Fin m₁) (k₂ : Fin m₂), k₁.1 = k₂.1 → u k₁ = v k₂) :
    vecNorm u = vecNorm v := by
  subst h; congr 1; exact funext fun k ↦ huv k k rfl

private theorem extendGroupSubvec_orderIso {S : Finset (Fin G)}
    (u : GroupIdx (nGroupSub nGroup S) → ℝ) (i : Fin S.card)
    (k : Fin (nGroup (S.orderIsoOfFin rfl i).1)) :
    extendGroupSubvec S u ⟨(S.orderIsoOfFin rfl i).1, k⟩ = u ⟨i, k⟩ := by
  rw [extendGroupSubvec, extendGroupVec_of_mem _ (S.orderIsoOfFin rfl i).2, Function.comp_apply]
  exact congrArg u ((activeGroupSubEquiv nGroup S).left_inv ⟨i, k⟩)

private theorem vecNorm_groupSlice_extendGroupSubvec_orderIso {S : Finset (Fin G)}
    (u : GroupIdx (nGroupSub nGroup S) → ℝ) (i : Fin S.card) :
    vecNorm (groupSlice (extendGroupSubvec S u) (S.orderIsoOfFin rfl i).1) =
      vecNorm (groupSlice u i) := by
  refine (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp ?_
  rw [vecNorm_sq, vecNorm_sq]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [groupSlice_apply, groupSlice_apply, extendGroupSubvec_orderIso]

private theorem mulVec_extendGroupSubvec (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (S : Finset (Fin G)) (u : GroupIdx (nGroupSub nGroup S) → ℝ) :
    X *ᵥ extendGroupSubvec S u = groupActiveSubmatrix X S *ᵥ u := by
  have h1 : X *ᵥ extendGroupSubvec S u = groupActiveDesign X S *ᵥ
      (fun idx : ActiveGroupIdx nGroup S ↦ extendGroupSubvec S u ⟨idx.1.1, idx.2⟩) :=
    (groupActiveDesign_mulVec_of_support X (S := S) (β := extendGroupSubvec S u)
      (fun _ hg ↦ groupSlice_extendGroupSubvec_of_notMem u hg)).symm
  rw [h1]; ext r
  simp only [Matrix.mulVec, dotProduct, groupActiveDesign_apply, groupActiveSubmatrix_apply]
  rw [← (activeGroupSubEquiv nGroup S).sum_comp]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  dsimp only [activeGroupSubEquiv, Equiv.coe_fn_mk]
  rw [extendGroupSubvec_orderIso]

private theorem injective_groupActiveSubmatrix {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) (S : Finset (Fin G)) :
    Function.Injective (groupActiveSubmatrix X S).mulVec := by
  intro u v huv
  rw [← mulVec_extendGroupSubvec, ← mulVec_extendGroupSubvec] at huv
  have heq := hX huv
  ext ⟨i, k⟩; rw [← extendGroupSubvec_orderIso u i k, ← extendGroupSubvec_orderIso v i k, heq]

private theorem vecNorm_extendGroupSubvec_sub (S : Finset (Fin G))
    (u v : GroupIdx (nGroupSub nGroup S) → ℝ) :
    vecNorm (extendGroupSubvec S u - extendGroupSubvec S v) = vecNorm (u - v) := by
  refine (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp ?_
  rw [vecNorm_sq, vecNorm_sq, Fintype.sum_sigma, Fintype.sum_sigma]
  have hsupp : (∑ g : Fin G, ∑ k : Fin (nGroup g),
        (extendGroupSubvec S u - extendGroupSubvec S v) ⟨g, k⟩ ^ 2) =
      ∑ g ∈ S, ∑ k : Fin (nGroup g),
        (extendGroupSubvec S u - extendGroupSubvec S v) ⟨g, k⟩ ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ S) fun g _ hg ↦ Finset.sum_eq_zero fun k _ ↦ by
      simp [Pi.sub_apply, extendGroupSubvec_of_notMem _ hg k]).symm
  rw [hsupp, ← Finset.sum_attach S]; simp only [Finset.attach_eq_univ]
  rw [← (S.orderIsoOfFin rfl).symm.toEquiv.sum_comp (fun i : Fin S.card ↦
    ∑ k : Fin (nGroup (S.orderIsoOfFin rfl i).1), (u - v) ⟨i, k⟩ ^ 2)]
  refine Finset.sum_congr rfl fun g _ ↦ sum_fin_cast_eq
    (congrArg nGroup (congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply g)).symm)
    _ _ fun k₁ k₂ hk ↦ ?_
  have hk_eq : k₁ = Fin.cast
      (congrArg nGroup (congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply g))) k₂ :=
    Fin.ext hk
  subst hk_eq
  have hsub_eq (f : GroupIdx (nGroupSub nGroup S) → ℝ) :
      extendGroupSubvec S f ⟨g.1, Fin.cast
        (congrArg nGroup (congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply g))) k₂⟩ =
        f ⟨(S.orderIsoOfFin rfl).symm g, k₂⟩ := by
    rw [extendGroupSubvec, extendGroupVec_of_mem _ g.2, Function.comp_apply]
    simp only [activeGroupSubEquiv, Equiv.coe_fn_symm_mk]
    refine congrArg f (Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr rfl))
  rw [Pi.sub_apply, Pi.sub_apply, hsub_eq u, hsub_eq v]; rfl

private lemma sigma_fin_cast_eq {ι : Type*} {m : ι → ℕ} {a b : ι} (h : a = b)
    (k : Fin (m b)) : (⟨a, Fin.cast (congrArg m h.symm) k⟩ : Σ i, Fin (m i)) = ⟨b, k⟩ := by
  subst h; rfl

private theorem groupActiveSubmatrix_transpose_mulVec (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (S : Finset (Fin G)) (r : Fin n → ℝ) (i : Fin S.card)
    (k : Fin (nGroup (S.orderIsoOfFin rfl i).1)) :
    ((groupActiveSubmatrix X S)ᵀ *ᵥ r) ⟨i, k⟩ =
      groupSlice (Xᵀ *ᵥ r) (S.orderIsoOfFin rfl i).1 k := by
  simp only [groupSlice_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    groupActiveSubmatrix_apply]

private theorem extendGroupSubvec_groupLassoEst_eq_of_subset
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hX : Function.Injective X.mulVec) {z : Fin n → ℝ}
    {γ : ℝ} {w : Fin G → ℝ} (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g) {S₀ S₁ : Finset (Fin G)}
    (hsub : S₀ ⊆ S₁)
    (hslack : ∀ g ∈ S₁, g ∉ S₀ →
      vecNorm (groupSlice (Xᵀ *ᵥ (z - groupActiveSubmatrix X S₀ *ᵥ
        groupLassoEst (groupActiveSubmatrix X S₀) z γ
          (fun i ↦ w (S₀.orderIsoOfFin rfl i).1))) g) ≤ γ * w g) :
    extendGroupSubvec S₀
      (groupLassoEst (groupActiveSubmatrix X S₀) z γ (fun i ↦ w (S₀.orderIsoOfFin rfl i).1)) =
      extendGroupSubvec S₁ (groupLassoEst (groupActiveSubmatrix X S₁) z γ
        (fun i ↦ w (S₁.orderIsoOfFin rfl i).1)) := by
  set u₀ := groupLassoEst (groupActiveSubmatrix X S₀) z γ (fun i ↦ w (S₀.orderIsoOfFin rfl i).1)
  set u₁ := groupLassoEst (groupActiveSubmatrix X S₁) z γ (fun i ↦ w (S₁.orderIsoOfFin rfl i).1)
  let v₁ : GroupIdx (nGroupSub nGroup S₁) → ℝ := fun ⟨i₁, k⟩ ↦
    extendGroupSubvec S₀ u₀ ⟨(S₁.orderIsoOfFin rfl i₁).1, k⟩
  have hmul_v₁ : groupActiveSubmatrix X S₁ *ᵥ v₁ = groupActiveSubmatrix X S₀ *ᵥ u₀ := by
    rw [← mulVec_extendGroupSubvec, ← mulVec_extendGroupSubvec]
    congr 1; ext ⟨g, k⟩
    by_cases hg₁ : g ∈ S₁
    · let i₁ := (S₁.orderIsoOfFin rfl).symm ⟨g, hg₁⟩
      have heq : (S₁.orderIsoOfFin rfl i₁).1 = g :=
        congrArg Subtype.val ((S₁.orderIsoOfFin rfl).apply_symm_apply ⟨g, hg₁⟩)
      rw [← sigma_fin_cast_eq heq k, extendGroupSubvec_orderIso]
    · rw [extendGroupSubvec_of_notMem _ hg₁ k,
        extendGroupSubvec_of_notMem _ (fun h ↦ hg₁ (hsub h)) k]
  obtain ⟨hk_act, hk_in⟩ := (isGroupLassoKKT_iff (groupActiveSubmatrix X S₀) z γ _ u₀).mp
    ((eq_groupLassoEst_iff_kkt (y := z) (injective_groupActiveSubmatrix hX S₀) hγ
      (fun _ ↦ hw _) u₀).mp rfl)
  have hv₁_kkt : IsGroupLassoKKT (groupActiveSubmatrix X S₁) z γ
      (fun i ↦ w (S₁.orderIsoOfFin rfl i).1) v₁ := by
    rw [isGroupLassoKKT_iff]; refine ⟨fun i₁ hi₁ ↦ ?_, fun i₁ hi₁ ↦ ?_⟩
    · have hg₀ : (S₁.orderIsoOfFin rfl i₁).1 ∈ S₀ := by
        by_contra hn; apply hi₁; ext k
        rw [groupSlice_apply, Pi.zero_apply]
        exact extendGroupSubvec_of_notMem u₀ hn k
      let i₀ := (S₀.orderIsoOfFin rfl).symm ⟨(S₁.orderIsoOfFin rfl i₁).1, hg₀⟩
      have heq₀ : (S₀.orderIsoOfFin rfl i₀).1 = (S₁.orderIsoOfFin rfl i₁).1 :=
        congrArg Subtype.val ((S₀.orderIsoOfFin rfl).apply_symm_apply _)
      have hv_slice (k : Fin (nGroupSub nGroup S₁ i₁)) :
          groupSlice v₁ i₁ k =
            groupSlice u₀ i₀ (Fin.cast (congrArg nGroup heq₀.symm) k) := by
        rw [groupSlice_apply, groupSlice_apply]
        dsimp only [v₁]
        rw [← sigma_fin_cast_eq heq₀ k, extendGroupSubvec_orderIso]
      have hu_ne : groupSlice u₀ i₀ ≠ 0 := fun h0 ↦ hi₁ (funext fun k ↦ by
        rw [hv_slice k, h0]; rfl)
      have hk := hk_act i₀ hu_ne
      have hvecn : vecNorm (groupSlice u₀ i₀) = vecNorm (groupSlice v₁ i₁) :=
        vecNorm_eq_of_cast (congrArg nGroup heq₀) _ _ fun k₀ k₁ hk01 ↦ by
          have hkt : Fin.cast (congrArg nGroup heq₀.symm) k₁ = k₀ := Fin.ext hk01.symm
          rw [hv_slice k₁, hkt]
      ext k
      have hk_k := congrFun hk (Fin.cast (congrArg nGroup heq₀.symm) k)
      simp only [groupSlice_apply, Pi.smul_apply, smul_eq_mul] at hk_k ⊢
      rw [groupActiveSubmatrix_transpose_mulVec, groupSlice_apply, hmul_v₁]
      rw [groupActiveSubmatrix_transpose_mulVec, groupSlice_apply] at hk_k
      have hres_eq : (Xᵀ *ᵥ (z - groupActiveSubmatrix X S₀ *ᵥ u₀))
          ⟨(S₀.orderIsoOfFin rfl i₀).1, Fin.cast (congrArg nGroup heq₀.symm) k⟩ =
          (Xᵀ *ᵥ (z - groupActiveSubmatrix X S₀ *ᵥ u₀))
            ⟨(S₁.orderIsoOfFin rfl i₁).1, k⟩ := by
        rw [sigma_fin_cast_eq heq₀ k]
      rw [hres_eq] at hk_k
      have hv_k : v₁ ⟨i₁, k⟩ = u₀ ⟨i₀, Fin.cast (congrArg nGroup heq₀.symm) k⟩ := by
        simpa only [groupSlice_apply] using hv_slice k
      rw [hk_k, hv_k, congrArg w heq₀, hvecn]
    · rw [hmul_v₁]
      by_cases hg₀ : (S₁.orderIsoOfFin rfl i₁).1 ∈ S₀
      · let i₀ := (S₀.orderIsoOfFin rfl).symm ⟨(S₁.orderIsoOfFin rfl i₁).1, hg₀⟩
        have heq₀ : (S₀.orderIsoOfFin rfl i₀).1 = (S₁.orderIsoOfFin rfl i₁).1 :=
          congrArg Subtype.val ((S₀.orderIsoOfFin rfl).apply_symm_apply _)
        have hu0 : groupSlice u₀ i₀ = 0 := by
          ext k; rw [groupSlice_apply, Pi.zero_apply]
          have hv0 := congrFun hi₁ (Fin.cast (congrArg nGroup heq₀) k)
          rw [groupSlice_apply, Pi.zero_apply] at hv0
          dsimp only [v₁] at hv0
          rwa [sigma_fin_cast_eq heq₀.symm k, extendGroupSubvec_orderIso] at hv0
        have hk := hk_in i₀ hu0
        have htr : vecNorm (groupSlice ((groupActiveSubmatrix X S₁)ᵀ *ᵥ
            (z - groupActiveSubmatrix X S₀ *ᵥ u₀)) i₁) =
            vecNorm (groupSlice ((groupActiveSubmatrix X S₀)ᵀ *ᵥ
              (z - groupActiveSubmatrix X S₀ *ᵥ u₀)) i₀) :=
          vecNorm_eq_of_cast (congrArg nGroup heq₀.symm) _ _ fun k₁ k₀ hk10 ↦ by
            rw [groupSlice_apply, groupSlice_apply, groupActiveSubmatrix_transpose_mulVec,
              groupActiveSubmatrix_transpose_mulVec, groupSlice_apply, groupSlice_apply]
            have hkt : k₀ = Fin.cast (congrArg nGroup heq₀.symm) k₁ := Fin.ext hk10.symm
            rw [hkt, sigma_fin_cast_eq heq₀ k₁]
        rw [htr]; exact hk.trans_eq (by rw [heq₀])
      · have htr : vecNorm (groupSlice ((groupActiveSubmatrix X S₁)ᵀ *ᵥ
            (z - groupActiveSubmatrix X S₀ *ᵥ u₀)) i₁) =
            vecNorm (groupSlice (Xᵀ *ᵥ (z - groupActiveSubmatrix X S₀ *ᵥ u₀))
              (S₁.orderIsoOfFin rfl i₁).1) := by
          refine (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp ?_
          rw [vecNorm_sq, vecNorm_sq]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [groupSlice_apply, groupActiveSubmatrix_transpose_mulVec]
        rw [htr]; exact hslack _ (S₁.orderIsoOfFin rfl i₁).2 hg₀
  have hv₁_eq : v₁ = u₁ := (eq_groupLassoEst_iff_kkt (y := z)
    (injective_groupActiveSubmatrix hX S₁) hγ (fun _ ↦ hw _) v₁).mpr hv₁_kkt
  ext ⟨g, k⟩
  by_cases hg₁ : g ∈ S₁
  · let i₁ := (S₁.orderIsoOfFin rfl).symm ⟨g, hg₁⟩
    have heq₁ : (S₁.orderIsoOfFin rfl i₁).1 = g :=
      congrArg Subtype.val ((S₁.orderIsoOfFin rfl).apply_symm_apply ⟨g, hg₁⟩)
    rw [← sigma_fin_cast_eq heq₁ k, extendGroupSubvec_orderIso, ← hv₁_eq]
  · rw [extendGroupSubvec_of_notMem _ hg₁ k,
      extendGroupSubvec_of_notMem _ (fun h ↦ hg₁ (hsub h)) k]

private theorem extendGroupSubvec_nonempty_groupLassoEst
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hX : Function.Injective X.mulVec) {z : Fin n → ℝ}
    {γ : ℝ} {w : Fin G → ℝ} (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g) :
    let S := Finset.univ.filter (fun g : Fin G ↦ 1 ≤ nGroup g)
    extendGroupSubvec S (groupLassoEst (groupActiveSubmatrix X S) z γ
      (fun i ↦ w (S.orderIsoOfFin rfl i).1)) = groupLassoEst X z γ w := by
  intro S
  set u := groupLassoEst (groupActiveSubmatrix X S) z γ (fun i ↦ w (S.orderIsoOfFin rfl i).1)
  obtain ⟨hk_act, hk_in⟩ :=
    (isGroupLassoKKT_iff (groupActiveSubmatrix X S) z γ _ u).mp
      ((eq_groupLassoEst_iff_kkt (y := z) (injective_groupActiveSubmatrix hX S) hγ
        (fun _ ↦ hw _) u).mp rfl)
  refine (eq_groupLassoEst_iff_kkt (y := z) hX hγ hw _).mpr ((isGroupLassoKKT_iff X z γ w _).mpr
    ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩)
  · have hgS : g ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ g,
      Nat.pos_of_ne_zero fun h0 ↦ hg (funext fun k ↦ Fin.elim0 (h0 ▸ k))⟩
    let i := (S.orderIsoOfFin rfl).symm ⟨g, hgS⟩
    have heq : (S.orderIsoOfFin rfl i).1 = g :=
      congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨g, hgS⟩)
    have hu_slice (k : Fin (nGroup g)) :
        groupSlice (extendGroupSubvec S u) g k =
          groupSlice u i (Fin.cast (congrArg nGroup heq.symm) k) := by
      rw [groupSlice_apply, groupSlice_apply, ← sigma_fin_cast_eq heq k,
        extendGroupSubvec_orderIso]
    have hu_ne : groupSlice u i ≠ 0 := fun h0 ↦ hg (funext fun k ↦ by rw [hu_slice k, h0]; rfl)
    have hk := hk_act i hu_ne
    have hvecn : vecNorm (groupSlice u i) = vecNorm (groupSlice (extendGroupSubvec S u) g) :=
      vecNorm_eq_of_cast (congrArg nGroup heq) _ _ fun j k hjk ↦ by
        have hkt : Fin.cast (congrArg nGroup heq.symm) k = j := Fin.ext hjk.symm
        rw [hu_slice k, hkt]
    ext k
    have hk_k := congrFun hk (Fin.cast (congrArg nGroup heq.symm) k)
    rw [groupSlice_apply, groupActiveSubmatrix_transpose_mulVec, ← mulVec_extendGroupSubvec,
      groupSlice_apply, sigma_fin_cast_eq heq k] at hk_k
    simp only [Pi.smul_apply, smul_eq_mul] at hk_k ⊢
    rw [groupSlice_apply, hk_k, ← hu_slice k, heq, hvecn]
  · by_cases hgS : g ∈ S
    · let i := (S.orderIsoOfFin rfl).symm ⟨g, hgS⟩
      have heq : (S.orderIsoOfFin rfl i).1 = g :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨g, hgS⟩)
      have hu0 : groupSlice u i = 0 := by
        ext k; rw [groupSlice_apply, Pi.zero_apply]
        have hv0 := congrFun hg (Fin.cast (congrArg nGroup heq) k)
        rw [groupSlice_apply, Pi.zero_apply, sigma_fin_cast_eq heq.symm k,
          extendGroupSubvec_orderIso] at hv0
        exact hv0
      have hk := hk_in i hu0
      have htr : vecNorm (groupSlice (Xᵀ *ᵥ (z - X *ᵥ extendGroupSubvec S u)) g) =
          vecNorm (groupSlice ((groupActiveSubmatrix X S)ᵀ *ᵥ (z - groupActiveSubmatrix X S *ᵥ u))
            i) :=
        vecNorm_eq_of_cast (congrArg nGroup heq.symm) _ _ fun k j hkj ↦ by
          rw [groupSlice_apply, groupSlice_apply, groupActiveSubmatrix_transpose_mulVec,
            ← mulVec_extendGroupSubvec, groupSlice_apply]
          have hkt : j = Fin.cast (congrArg nGroup heq.symm) k := Fin.ext hkj.symm
          rw [hkt, sigma_fin_cast_eq heq k]
      rw [htr]; exact hk.trans_eq (by rw [heq])
    · have h0 : nGroup g = 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
          Nat.lt_one_iff] at hgS
        exact hgS
      have hslice0 : groupSlice (Xᵀ *ᵥ (z - X *ᵥ extendGroupSubvec S u)) g = 0 :=
        funext fun k ↦ Fin.elim0 (h0 ▸ k)
      rw [hslice0, vecNorm_zero]; exact mul_nonneg hγ (hw g)

private noncomputable def recipAdaGroupLassoReg (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (GroupIdx nGroup) :=
  let S : Finset (Fin G) :=
    Finset.univ.filter (fun g ↦ groupSlice (multipleOlsEstimate X y.ofLp) g ≠ 0)
  WithLp.toLp 2 (extendGroupSubvec S (groupLassoEst (groupActiveSubmatrix X S) y.ofLp γ
    (fun i ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X y.ofLp)
      (S.orderIsoOfFin rfl i).1))))

private theorem vecNorm_groupSlice_le_sum_abs {m : ℕ} (v : Fin m → ℝ) :
    vecNorm v ≤ ∑ k : Fin m, |v k| := by
  have hsq : vecNorm v ^ 2 ≤ (∑ k : Fin m, |v k|) ^ 2 := by
    rw [vecNorm_sq]
    have habs : ∑ k : Fin m, v k ^ 2 = ∑ k : Fin m, |v k| ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ (sq_abs (v k)).symm
    rw [habs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg (v k)
  nlinarith [vecNorm_nonneg v, Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ abs_nonneg (v k)]

private theorem locallyLipschitz_recipAdaGroupLassoReg
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hX : Function.Injective X.mulVec) {γ : ℝ}
    (hγ : 0 < γ) : LocallyLipschitz (recipAdaGroupLassoReg X γ) := by
  intro y₀
  let S₀ : Finset (Fin G) :=
    Finset.univ.filter (fun g ↦ groupSlice (multipleOlsEstimate X y₀.ofLp) g ≠ 0)
  let eIn := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  let eSlice (g : Fin G) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (nGroup g) ↦ ℝ)
  let L_g (g : Fin G) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (nGroup g)) :=
    (eSlice g).symm.toContinuousLinearMap.comp
      ((groupOlsSliceCLM X g).comp eIn.toContinuousLinearMap)
  have hL_norm (g : Fin G) (y : EuclideanSpace ℝ (Fin n)) :
      ‖L_g g y‖ = vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g) := by
    simp only [L_g, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      groupOlsSliceCLM_apply, vecNorm_apply]; rfl
  let c : Fin G → ℝ := fun g ↦ vecNorm (groupSlice (multipleOlsEstimate X y₀.ofLp) g) / 2
  let colNormSum : Fin G → ℝ := fun g ↦ ∑ k : Fin (nGroup g), vecNorm (fun r ↦ X r ⟨g, k⟩)
  let B : Fin G → ℝ := fun g ↦ colNormSum g * (‖y₀‖ + 1) + 1
  have hB_pos : ∀ g, 0 < B g := fun g ↦ by
    have hnn : 0 ≤ colNormSum g * (‖y₀‖ + 1) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ vecNorm_nonneg _) (by positivity)
    linarith
  let V : Fin G → Set (EuclideanSpace ℝ (Fin n)) := fun g ↦
    if g ∈ S₀ then {y | c g < ‖L_g g y‖} else {y | ‖L_g g y‖ < γ / B g}
  have hV_mem : ∀ g : Fin G, V g ∈ 𝓝 y₀ := fun g ↦ by
    by_cases hg : g ∈ S₀
    · have hne : vecNorm (groupSlice (multipleOlsEstimate X y₀.ofLp) g) ≠ 0 :=
        (vecNorm_pos_iff.mpr (Finset.mem_filter.mp hg).2).ne'
      have hpos : 0 < ‖L_g g y₀‖ := by
        rw [hL_norm]; exact vecNorm_pos_iff.mpr (Finset.mem_filter.mp hg).2
      simpa [V, hg] using (isOpen_lt continuous_const
        (continuous_norm.comp (L_g g).continuous)).mem_nhds (by
          change c g < ‖L_g g y₀‖; dsimp [c]; rw [← hL_norm]; linarith)
    · have h0 : ‖L_g g y₀‖ = 0 := by
        rw [hL_norm, vecNorm_eq_zero_iff]
        by_contra hne; exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hne⟩)
      have hmem : y₀ ∈ {y | ‖L_g g y‖ < γ / B g} := by
        change ‖L_g g y₀‖ < γ / B g; rw [h0]; exact div_pos hγ (hB_pos g)
      simpa [V, hg] using (isOpen_lt (continuous_norm.comp (L_g g).continuous)
        continuous_const).mem_nhds hmem
  let T : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball y₀ 1 ∩ ⋂ g : Fin G, V g
  have hT_mem :=
    Filter.inter_mem (Metric.ball_mem_nhds y₀ zero_lt_one) (Filter.iInter_mem.mpr hV_mem)
  have hreg_eq : ∀ y ∈ T, recipAdaGroupLassoReg X γ y =
      WithLp.toLp 2 (extendGroupSubvec S₀ (groupLassoEst (groupActiveSubmatrix X S₀) y.ofLp γ
        (fun i ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X y.ofLp)
          (S₀.orderIsoOfFin rfl i).1)))) := by
    intro y ⟨hy_ball, hy_V⟩; dsimp only [recipAdaGroupLassoReg]
    have hsub : S₀ ⊆ Finset.univ.filter
        (fun g ↦ groupSlice (multipleOlsEstimate X y.ofLp) g ≠ 0) := fun g hg₀ ↦ by
      have hgV := Set.mem_iInter.mp hy_V g
      simp only [V, hg₀, ↓reduceIte, Set.mem_ofPred_eq, hL_norm] at hgV
      have hc_nn : 0 ≤ c g := div_nonneg (vecNorm_nonneg _) zero_le_two
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun h0 ↦ by
        rw [h0, vecNorm_zero] at hgV; linarith⟩
    refine congrArg (WithLp.toLp 2) (extendGroupSubvec_groupLassoEst_eq_of_subset hX hγ.le
      (w := fun g ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g))
      (fun _ ↦ div_nonneg zero_le_one (vecNorm_nonneg _)) hsub ?_).symm
    intro g hg₁ hg₀
    have hgV := Set.mem_iInter.mp hy_V g
    simp only [V, hg₀, ↓reduceIte, Set.mem_ofPred_eq, hL_norm] at hgV
    have hy_norm : ‖y‖ ≤ ‖y₀‖ + 1 := by
      have hd : ‖y - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
      exact ((by abel_nf : ‖y‖ = ‖y₀ + (y - y₀)‖).le.trans (norm_add_le _ _)).trans (by linarith)
    set w₀ : Fin S₀.card → ℝ := fun i ↦
      1 / vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) (S₀.orderIsoOfFin rfl i).1)
    set r := y.ofLp - groupActiveSubmatrix X S₀ *ᵥ
      groupLassoEst (groupActiveSubmatrix X S₀) y.ofLp γ w₀
    have hr_norm : vecNorm r ≤ ‖y‖ := by
      rw [show r = y.ofLp - groupLassoFitted (groupActiveSubmatrix X S₀) y.ofLp γ w₀ by
          rw [groupLassoFitted_def], ← vecNorm_apply y.ofLp]
      exact vecNorm_sub_groupLassoFitted_le y.ofLp (injective_groupActiveSubmatrix hX S₀) hγ.le
        fun _ ↦ div_nonneg zero_le_one (vecNorm_nonneg _)
    have hcs : vecNorm (groupSlice (Xᵀ *ᵥ r) g) ≤ B g := by
      refine (vecNorm_groupSlice_le_sum_abs _).trans ?_
      have hterm : ∀ k : Fin (nGroup g),
          |groupSlice (Xᵀ *ᵥ r) g k| ≤ vecNorm (fun i ↦ X i ⟨g, k⟩) * (‖y₀‖ + 1) := fun k ↦ by
        rw [groupSlice_apply]
        change |(fun i ↦ X i ⟨g, k⟩) ⬝ᵥ r| ≤ _
        exact (abs_dotProduct_le_vecNorm_mul_vecNorm (fun i ↦ X i ⟨g, k⟩) r).trans
          (mul_le_mul_of_nonneg_left (hr_norm.trans hy_norm) (vecNorm_nonneg _))
      have hsum :=
        (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (Finset.sum_mul Finset.univ _ _).symm
      dsimp [B, colNormSum]; linarith
    have hLS_pos : 0 < vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g) :=
      vecNorm_pos_iff.mpr (Finset.mem_filter.mp hg₁).2
    have hB_lt : B g < γ * (1 / vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g)) := by
      rw [mul_one_div, lt_div_iff₀ hLS_pos, mul_comm]
      exact (lt_div_iff₀ (hB_pos g)).mp hgV
    exact hcs.trans hB_lt.le
  obtain ⟨C₀, hC₀_pos, hlip₀⟩ := exists_lipschitz_groupLassoEst
    (injective_groupActiveSubmatrix hX S₀)
  let K_i : Fin S₀.card → ℝ := fun i ↦
    let g := (S₀.orderIsoOfFin rfl i).1; ‖L_g g‖ / (c g) ^ 2
  let Ktot : ℝ := C₀ * (1 + γ * ∑ i : Fin S₀.card, K_i i)
  have hKtot_nn : 0 ≤ Ktot := mul_nonneg hC₀_pos.le (add_nonneg zero_le_one
    (mul_nonneg hγ.le (Finset.sum_nonneg fun i _ ↦ div_nonneg (norm_nonneg _) (sq_nonneg _))))
  refine ⟨NNReal.mk Ktot hKtot_nn, T, hT_mem,
    lipschitzOnWith_iff_dist_le_mul.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  rw [hreg_eq y₁ hy₁, hreg_eq y₂ hy₂, dist_eq_norm, ← WithLp.toLp_sub, ← vecNorm_apply,
    vecNorm_extendGroupSubvec_sub]
  have hb := hlip₀ y₁.ofLp y₂.ofLp γ γ
    (fun i ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X y₁.ofLp) (S₀.orderIsoOfFin rfl i).1))
    (fun i ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X y₂.ofLp) (S₀.orderIsoOfFin rfl i).1))
    hγ.le hγ.le (fun _ ↦ div_nonneg zero_le_one (vecNorm_nonneg _))
    (fun _ ↦ div_nonneg zero_le_one (vecNorm_nonneg _))
  have hyn : vecNorm (y₁.ofLp - y₂.ofLp) = dist y₁ y₂ := by
    rw [vecNorm_apply, WithLp.toLp_sub, ← dist_eq_norm]
  have hw_sum : (∑ i : Fin S₀.card,
      |γ * (1 / vecNorm (groupSlice (multipleOlsEstimate X y₁.ofLp) (S₀.orderIsoOfFin rfl i).1)) -
        γ * (1 / vecNorm (groupSlice (multipleOlsEstimate X y₂.ofLp)
          (S₀.orderIsoOfFin rfl i).1))|) ≤
      (γ * ∑ i : Fin S₀.card, K_i i) * dist y₁ y₂ := by
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    let g := (S₀.orderIsoOfFin rfl i).1; have hg₀ : g ∈ S₀ := (S₀.orderIsoOfFin rfl i).2
    have hcg_pos : 0 < c g := half_pos (vecNorm_pos_iff.mpr (Finset.mem_filter.mp hg₀).2)
    have ha₁ : c g < vecNorm (groupSlice (multipleOlsEstimate X y₁.ofLp) g) := by
      rw [← hL_norm]; simpa [V, hg₀] using Set.mem_iInter.mp hy₁.2 g
    have ha₂ : c g < vecNorm (groupSlice (multipleOlsEstimate X y₂.ofLp) g) := by
      rw [← hL_norm]; simpa [V, hg₀] using Set.mem_iInter.mp hy₂.2 g
    set a₁ := vecNorm (groupSlice (multipleOlsEstimate X y₁.ofLp) g)
    set a₂ := vecNorm (groupSlice (multipleOlsEstimate X y₂.ofLp) g)
    have ha₁_pos : 0 < a₁ := hcg_pos.trans ha₁; have ha₂_pos : 0 < a₂ := hcg_pos.trans ha₂
    have hrec : |1 / a₁ - 1 / a₂| ≤ K_i i * dist y₁ y₂ := by
      rw [div_sub_div 1 1 ha₁_pos.ne' ha₂_pos.ne', one_mul, mul_one, abs_div,
        abs_of_pos (mul_pos ha₁_pos ha₂_pos), abs_sub_comm a₂ a₁]
      have hnum : |a₁ - a₂| ≤ ‖L_g g‖ * dist y₁ y₂ := by
        have h1 : |a₁ - a₂| ≤ ‖L_g g (y₁ - y₂)‖ := by
          dsimp only [a₁, a₂]; rw [← hL_norm g y₁, ← hL_norm g y₂]
          simpa only [map_sub] using abs_norm_sub_norm_le (L_g g y₁) (L_g g y₂)
        have h2 : ‖L_g g (y₁ - y₂)‖ ≤ ‖L_g g‖ * dist y₁ y₂ := by
          rw [dist_eq_norm]; exact (L_g g).le_opNorm (y₁ - y₂)
        exact h1.trans h2
      have hden : (c g) ^ 2 ≤ a₁ * a₂ := by nlinarith
      calc |a₁ - a₂| / (a₁ * a₂)
          ≤ |a₁ - a₂| / (c g) ^ 2 :=
            div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hcg_pos) hden
        _ ≤ (‖L_g g‖ * dist y₁ y₂) / (c g) ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = K_i i * dist y₁ y₂ := by dsimp only [K_i, g]; ring
    rw [← mul_sub, abs_mul, abs_of_pos hγ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hrec hγ.le
  rw [hyn] at hb
  calc vecNorm (groupLassoEst (groupActiveSubmatrix X S₀) y₁.ofLp γ
        (fun i ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X y₁.ofLp)
          (S₀.orderIsoOfFin rfl i).1)) -
        groupLassoEst (groupActiveSubmatrix X S₀) y₂.ofLp γ
        (fun i ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X y₂.ofLp)
          (S₀.orderIsoOfFin rfl i).1)))
      ≤ C₀ * (dist y₁ y₂ + (γ * ∑ i : Fin S₀.card, K_i i) * dist y₁ y₂) :=
        hb.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀_pos.le)
    _ = (NNReal.mk Ktot hKtot_nn : ℝ) * dist y₁ y₂ := by
        change _ = Ktot * dist y₁ y₂; dsimp [Ktot]; ring

private theorem recipAdaGroupLassoReg_fitted_le {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) {γ : ℝ} (hγ : 0 < γ)
    (y : EuclideanSpace ℝ (Fin n)) :
    vecNorm (X *ᵥ (recipAdaGroupLassoReg X γ y).ofLp) ≤ ‖y‖ := by
  let S := Finset.univ.filter (fun g ↦ groupSlice (multipleOlsEstimate X y.ofLp) g ≠ 0)
  have heq : (recipAdaGroupLassoReg X γ y).ofLp = extendGroupSubvec S
      (groupLassoEst (groupActiveSubmatrix X S) y.ofLp γ
        (fun i ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X y.ofLp)
          (S.orderIsoOfFin rfl i).1))) := rfl
  rw [heq, mulVec_extendGroupSubvec, ← groupLassoFitted_def]
  exact (vecNorm_groupLassoFitted_le y.ofLp (injective_groupActiveSubmatrix hX S) hγ.le
    fun _ ↦ div_nonneg zero_le_one (vecNorm_nonneg _)).trans_eq (vecNorm_apply y.ofLp)

private theorem recip_group_active_sq_ae_bound
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hX : Function.Injective X.mulVec)
    (μ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ : 0 < γ) :
    let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
      fun z g ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X z) g)
    let colNormSum : Fin G → ℝ := fun g ↦ ∑ k : Fin (nGroup g), vecNorm (fun r ↦ X r ⟨g, k⟩)
    let C_act : ℝ := ∑ g : Fin G, (colNormSum g / γ) ^ 2
    ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      ∀ g ∈ groupActiveSet (adaGroupLassoEst X wFun γ y.ofLp),
        |(-1 : ℝ) / vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g) ^ 2| ≤
          C_act * (1 + ‖y‖ ^ 2) := by
  intro wFun colNormSum C_act
  filter_upwards [ae_groupSlice_ols_ne_zero hX μ hσ] with y _ g hg
  have hg_ne : groupSlice (groupLassoEst X y.ofLp γ (wFun y.ofLp)) g ≠ 0 := by
    rw [← adaGroupLassoEst_apply]; exact mem_groupActiveSet_iff.mp hg
  have hw_nn : ∀ g', 0 ≤ wFun y.ofLp g' := fun _ ↦ div_nonneg zero_le_one (vecNorm_nonneg _)
  obtain ⟨hkkt_act, _⟩ := (isGroupLassoKKT_iff X y.ofLp γ (wFun y.ofLp) _).mp
    ((eq_groupLassoEst_iff_kkt (y := y.ofLp) hX hγ.le hw_nn _).mp rfl)
  have hnorm_kkt := congrArg vecNorm (hkkt_act g hg_ne)
  have hnorm_pos : 0 < vecNorm (groupSlice (groupLassoEst X y.ofLp γ (wFun y.ofLp)) g) :=
    vecNorm_pos_iff.mpr hg_ne
  rw [vecNorm_smul, abs_div, abs_mul, abs_of_pos hγ, abs_of_nonneg (hw_nn g),
    abs_of_pos hnorm_pos, div_mul_cancel₀ _ hnorm_pos.ne'] at hnorm_kkt
  have hcs : vecNorm (groupSlice (Xᵀ *ᵥ (y.ofLp - X *ᵥ groupLassoEst X y.ofLp γ (wFun y.ofLp))) g) ≤
      colNormSum g * ‖y‖ := by
    refine (vecNorm_groupSlice_le_sum_abs _).trans ?_
    have hterm : ∀ k : Fin (nGroup g),
        |groupSlice (Xᵀ *ᵥ (y.ofLp - X *ᵥ groupLassoEst X y.ofLp γ (wFun y.ofLp))) g k| ≤
          vecNorm (fun i ↦ X i ⟨g, k⟩) * ‖y‖ := fun k ↦ by
      rw [← groupLassoFitted_def, groupSlice_apply]
      change |(fun i ↦ X i ⟨g, k⟩) ⬝ᵥ (y.ofLp - groupLassoFitted X y.ofLp γ (wFun y.ofLp))| ≤ _
      refine (abs_dotProduct_le_vecNorm_mul_vecNorm _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (vecNorm_nonneg _))
      rw [← vecNorm_apply y.ofLp]
      exact vecNorm_sub_groupLassoFitted_le y.ofLp hX hγ.le hw_nn
    exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (Finset.sum_mul _ _ _).symm
  have hw_le : wFun y.ofLp g ≤ (colNormSum g / γ) * ‖y‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ, mul_comm]; linarith
  have hsq_le : (wFun y.ofLp g) ^ 2 ≤ (colNormSum g / γ) ^ 2 * ‖y‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (hw_nn g) hw_le 2
  have hlhs_eq : |(-1 : ℝ) / vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g) ^ 2| =
      (wFun y.ofLp g) ^ 2 := by
    dsimp [wFun]; rw [abs_div, abs_neg, abs_one, abs_of_nonneg (sq_nonneg _), div_pow, one_pow]
  have hg_C : (colNormSum g / γ) ^ 2 ≤ C_act :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (colNormSum k / γ)) (Finset.mem_univ g)
  rw [hlhs_eq]; nlinarith [sq_nonneg ‖y‖]

private theorem recipAdaGroupLassoReg_eq_on_full {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) {γ : ℝ} (hγ : 0 < γ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ g : Fin G, 1 ≤ nGroup g → groupOlsSliceCLM X g y ≠ 0) :
    (recipAdaGroupLassoReg X γ y).ofLp =
      adaGroupLassoEst X (fun z g ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X z) g)) γ
        y.ofLp := by
  have hS_eq : Finset.univ.filter (fun g ↦ groupSlice (multipleOlsEstimate X y.ofLp) g ≠ 0) =
      Finset.univ.filter (fun g : Fin G ↦ 1 ≤ nGroup g) := by
    ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hne; exact Nat.pos_of_ne_zero fun h0 ↦ hne (funext fun k ↦ Fin.elim0 (h0 ▸ k))
    · intro hge; have hg := hy g hge; rwa [groupOlsSliceCLM_apply] at hg
  have hreg : (recipAdaGroupLassoReg X γ y).ofLp = extendGroupSubvec
      (Finset.univ.filter (fun g ↦ groupSlice (multipleOlsEstimate X y.ofLp) g ≠ 0))
      (groupLassoEst (groupActiveSubmatrix X
        (Finset.univ.filter (fun g ↦ groupSlice (multipleOlsEstimate X y.ofLp) g ≠ 0))) y.ofLp γ
        (fun i ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) ((Finset.univ.filter
          (fun g ↦ groupSlice (multipleOlsEstimate X y.ofLp) g ≠ 0)).orderIsoOfFin rfl i).1))) :=
    rfl
  rw [hreg, adaGroupLassoEst_apply]
  suffices h : ∀ {S : Finset (Fin G)}
      (hS : S = Finset.univ.filter (fun g : Fin G ↦ 1 ≤ nGroup g)),
      extendGroupSubvec S (groupLassoEst (groupActiveSubmatrix X S) y.ofLp γ
        (fun i ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X y.ofLp)
          (S.orderIsoOfFin rfl i).1))) =
      groupLassoEst X y.ofLp γ (fun g ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g))
    from h hS_eq
  intro S hS; subst hS
  exact extendGroupSubvec_nonempty_groupLassoEst hX hγ.le
    (w := fun g ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g))
    fun _ ↦ div_nonneg zero_le_one (vecNorm_nonneg _)

private theorem recipAdaGroupLassoReg_unbiased_aux
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hX : Function.Injective X.mulVec)
    (β₀ : GroupIdx nGroup → ℝ) {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ : 0 < γ) :
    effectiveDegreesOfFreedom (WithLp.toLp 2 (X *ᵥ β₀)) σ
      (fun y ↦ WithLp.toLp 2 (adaGroupLassoFitted X
        (fun z g ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X z) g)) γ y.ofLp)) =
      ∫ y, adaGroupLassoDofEst X (fun _ r ↦ 1 / r) (fun _ r ↦ -1 / r ^ 2) γ y.ofLp
        ∂(multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀))
          ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  let μ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X *ᵥ β₀)
  let eIn := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  let eSlice (g : Fin G) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (nGroup g) ↦ ℝ)
  let L_g (g : Fin G) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (nGroup g)) :=
    (eSlice g).symm.toContinuousLinearMap.comp
      ((groupOlsSliceCLM X g).comp eIn.toContinuousLinearMap)
  let U_full : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋂ g : Fin G, if 1 ≤ nGroup g then {y | L_g g y ≠ 0} else Set.univ
  have hU_open : IsOpen U_full := isOpen_iInter_of_finite fun g ↦ by
    by_cases hg : 1 ≤ nGroup g
    · simp only [hg, ↓reduceIte]; exact isOpen_ne.preimage (L_g g).continuous
    · simp only [hg, ↓reduceIte]; exact isOpen_univ
  have hU_ae : ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      y ∈ U_full := (ae_groupSlice_ols_ne_zero hX μ hσ).mono fun y hy ↦
    Set.mem_iInter.mpr fun g ↦ by
      by_cases hg : 1 ≤ nGroup g
      · simp only [hg, ↓reduceIte, Set.mem_ofPred_eq]
        intro h0
        have h1 : groupOlsSliceCLM X g y.ofLp = 0 := by
          ext k
          have hk := congrArg (fun v : EuclideanSpace ℝ (Fin (nGroup g)) ↦ v.ofLp k) h0
          exact hk
        rw [groupOlsSliceCLM_apply] at h1
        exact hy g hg h1
      · simp only [hg, ↓reduceIte, Set.mem_univ]
  refine effectiveDegreesOfFreedom_adaGroupLasso_of_ae_reg hX μ hσ hγ.le
    (wMag := fun _ r ↦ 1 / r) (wDeriv := fun _ r ↦ -1 / r ^ 2)
    (fun _ _ _ ↦ by positivity)
    (fun _ _ hr ↦ by simpa [one_div, neg_div] using hasDerivAt_inv hr.ne')
    (locallyLipschitz_recipAdaGroupLassoReg hX hγ)
    (recipAdaGroupLassoReg_fitted_le hX hγ) hU_open hU_ae
    (fun y hy ↦ recipAdaGroupLassoReg_eq_on_full hX hγ fun g hg ↦ by
      have hmem := Set.mem_iInter.mp hy g
      simp only [hg, ↓reduceIte, Set.mem_ofPred_eq] at hmem
      intro h0; apply hmem
      ext k; exact congrFun h0 k)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) 2 (recip_group_active_sq_ae_bound hX μ hσ hγ)

/-- **Corollary 7 (`\label{th:df_adaglasso_nonortho}`, unconditional Gaussian Stein
unbiasedness)**: under $Y \sim \mathcal{N}(X \beta_0, \sigma^2 I_n)$ (`0 < σ`), full column rank
`Function.Injective X.mulVec`, and `0 < γ`, the reciprocal-OLS-weight Adaptive Group Lasso
degrees-of-freedom estimator `trace ((I_n + γ B)⁻¹ (A + γ C⁺))` is exact and unbiased for
`effectiveDegreesOfFreedom`. -/
theorem coro_df_adaglasso_nonortho_unbiased {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) (β₀ : GroupIdx nGroup → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {γ : ℝ} (hγ : 0 < γ) :
    let μ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X *ᵥ β₀)
    let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
      fun z g ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X z) g)
    effectiveDegreesOfFreedom μ σ
      (fun y ↦ WithLp.toLp 2 (adaGroupLassoFitted X wFun γ y.ofLp)) =
      ∫ y, (let βLS := multipleOlsEstimate X y.ofLp
            let βhat := adaGroupLassoEst X wFun γ y.ofLp
            let S := groupActiveSet βhat
            (((1 : Matrix (Fin n) (Fin n) ℝ) +
                γ • groupShrinkMatrix X (wFun y.ofLp) βhat S)⁻¹ *
              (groupHatMatrix X S + γ • groupAdaptRecipMatrix X βhat βLS S)).trace)
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  intro μ wFun
  refine Eq.trans (recipAdaGroupLassoReg_unbiased_aux hX β₀ hσ hγ) (integral_congr_ae ?_)
  exact Eventually.of_forall fun y ↦ adaGroupLassoDofEst_recip_eq X γ y.ofLp

/-- **Corollary 6 (`\label{th:df_adaglasso_ortho}`, unconditional Gaussian Stein unbiasedness)**:
under an orthonormal design `gramMatrix X = 1`, `0 < σ`, and `0 < γ`,
`trace ((I_n + γ X_S Π_S X_Sᵀ)⁻¹ (X_S X_Sᵀ + γ X_S Φ_S⁺ X_Sᵀ))` is an exact unbiased estimator of
`effectiveDegreesOfFreedom`. -/
theorem coro_df_adaglasso_ortho_unbiased {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hortho : gramMatrix X = 1) (β₀ : GroupIdx nGroup → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {γ : ℝ} (hγ : 0 < γ) :
    let μ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X *ᵥ β₀)
    let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
      fun z g ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X z) g)
    effectiveDegreesOfFreedom μ σ
      (fun y ↦ WithLp.toLp 2 (adaGroupLassoFitted X wFun γ y.ofLp)) =
      ∫ y, (let βLS := multipleOlsEstimate X y.ofLp
            let βhat := adaGroupLassoEst X wFun γ y.ofLp
            let S := groupActiveSet βhat; let X_S := groupActiveDesign X S
            (((1 : Matrix (Fin n) (Fin n) ℝ) +
                γ • (X_S * groupPiMatrix (wFun y.ofLp) βhat S * X_Sᵀ))⁻¹ *
              (X_S * X_Sᵀ + γ • (X_S * groupPhiRecipMatrix βhat βLS S * X_Sᵀ))).trace)
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  intro μ wFun
  rw [coro_df_adaglasso_nonortho_unbiased (injective_of_gramMatrix_eq_one_ag hortho) β₀ hσ hγ]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [groupShrinkMatrix_of_orthonormal hortho, groupHatMatrix_of_orthonormal hortho,
    groupAdaptRecipMatrix_of_orthonormal hortho]

end ReciprocalUnbiased

end Papers.arxiv_2511_21595
