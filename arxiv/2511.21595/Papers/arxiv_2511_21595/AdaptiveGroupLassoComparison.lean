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
public import Papers.arxiv_2511_21595.AdaptiveGroupLassoReciprocal
public import Papers.arxiv_2511_21595.Defs
public import Papers.arxiv_2511_21595.GroupLasso
public import Papers.arxiv_2511_21595.GroupPenalty
public import Papers.arxiv_2511_21595.TechnicalLemmas

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.IntervalCases

/-!
# Adaptive Group Lasso Comparisons and Orthonormal Alternative Formula (Corollaries 8 and 14)

Formalization of Corollary 8 (`\label{coro:bounds_df_adaglasso}`, `secs/2_theory.tex:226-230`,
`secs/5_appendix_A.tex:538-548`) and Appendix B Corollary 14 (`\label{coro:alternative_adaglasso}`,
`secs/6_appendix_B.tex:156-181`) of Mauro Bernardi, Antonio Canale, and Marco Stefanucci,
*"Degrees of Freedom in Penalized Regression: Model Selection with Adaptive Penalties"*,
`arXiv:2511.21595v3`, proved under standard Lean axioms. Non-orthonormal counterexamples to
Corollary 8 live in `Papers.«arxiv-2511.21595».AdaptiveGroupLassoCounterexamples`.

## Main declarations

- `adaGroupLassoDofEst_sub_groupLassoDofEst_eq`, `trace_one_add_smul_shrink_mul_adapt`: exact
  difference and active-group push-through trace identities comparing `adaGroupLassoDofEst` and
  `groupLassoDofEst`.
- `coro_bounds_df_adaglasso_iff_trace`, `coro_bounds_df_adaglasso_collinear`,
  `coro_bounds_df_adaglasso_ortho`, `coro_bounds_df_adaglasso_fin_one`: exact trace equivalence
  and sharp lower-bound repairs of Corollary 8 under collinearity, orthonormal design, or
  singleton group sizes.
- `coro_alternative_adaglasso_general`, `coro_alternative_adaglasso_recip`: exact orthonormal
  closed-form expressions correcting Corollary 14 via $\Pi_S \Phi_S = 0$.
- `coro14_alternative_adaglasso_counterexample`: full-rank orthonormal witness showing the
  printed denominator on the $\gamma / \lVert \hat{\beta}_g^{\mathsf{LS}} \rVert_2^2$ term fails.

## Source correspondence

- `\label{coro:bounds_df_adaglasso}` (`secs/2_theory.tex:226-230`, `secs/5_appendix_A.tex:538-548`):
  `coro_bounds_df_adaglasso_iff_trace`, `coro_bounds_df_adaglasso_collinear`,
  `coro_bounds_df_adaglasso_ortho`, `coro_bounds_df_adaglasso_fin_one`.
- `\label{coro:alternative_adaglasso}` (`secs/6_appendix_B.tex:156-181`):
  `coro_alternative_adaglasso_general`, `coro_alternative_adaglasso_recip`,
  `coro14_alternative_adaglasso_counterexample`.

## Formalization notes

See `Papers/arxiv-2511.21595/README.md` (`## Formalization Notes`) for full details on Corollary 8
and Corollary 14.
-/

public section

namespace Papers.arxiv_2511_21595

open Filter Matrix ProbabilityTheory Set
open scoped BigOperators

/-! ### 1. Trace Reductions, Positivity, and Sharp Repairs of Corollary 8 -/

section Corollary8

variable {n G : ℕ} {nGroup : Fin G → ℕ}

private theorem activeDesign_transpose_mulVec_kkt {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hortho : gramMatrix X = 1) {γ : ℝ} {w : Fin G → ℝ} (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g)
    (y : Fin n → ℝ) :
    let βhat := groupLassoEst X y γ w; let βLS := multipleOlsEstimate X y
    ∀ g ∈ groupActiveSet βhat,
      groupSlice βLS g = (1 + γ * w g / vecNorm (groupSlice βhat g)) • groupSlice βhat g := by
  intro βhat βLS g hg
  have hX := injective_of_gramMatrix_eq_one_ag hortho
  have hkkt := (isGroupLassoKKT_iff X y γ w βhat).mp
    ((eq_groupLassoEst_iff_kkt (y := y) hX hγ hw βhat).mp rfl)
  have hact := hkkt.1 g (mem_groupActiveSet_iff.mp hg)
  have hLS : βLS = Xᵀ *ᵥ y := by
    dsimp [βLS]; rw [multipleOlsEstimate_def, hortho, inv_one, Matrix.one_mulVec]
  have hXtX : Xᵀ *ᵥ (X *ᵥ βhat) = βhat := by
    rw [Matrix.mulVec_mulVec, ← gramMatrix_def, hortho, Matrix.one_mulVec]
  rw [Matrix.mulVec_sub, hXtX, ← hLS, groupSlice_sub, sub_eq_iff_eq_add] at hact
  rw [hact]; ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem activeDesign_mul_gram_inv_transpose_mul
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hX : Function.Injective X.mulVec)
    (S : Finset (Fin G)) :
    (groupActiveDesign X S * (gramMatrix (groupActiveDesign X S))⁻¹)ᵀ *
        groupActiveDesign X S = 1 := by
  let X_S := groupActiveDesign X S
  have hG : (gramMatrix X_S).PosDef := posDef_gramMatrix_groupActiveDesign hX S
  have hdet : IsUnit (gramMatrix X_S).det := isUnit_det_gramMatrix_groupActiveDesign hX S
  have hsymm : ((gramMatrix X_S)⁻¹)ᵀ = (gramMatrix X_S)⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hG.inv.isHermitian
  rw [Matrix.transpose_mul, hsymm, Matrix.mul_assoc, ← gramMatrix_def,
    Matrix.nonsing_inv_mul _ hdet]

/-- Exact difference between `adaGroupLassoDofEst` and `groupLassoDofEst` at the same data-driven
weight vector `wFun y`. -/
theorem adaGroupLassoDofEst_sub_groupLassoDofEst_eq
    (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (wMag wDeriv : Fin G → ℝ → ℝ) (γ : ℝ)
    (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → Fin G → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    let S := groupActiveSet βhat
    adaGroupLassoDofEst X wMag wDeriv γ y - groupLassoDofEst X γ (wFun y) y =
      -γ * (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X (wFun y) βhat S)⁻¹ *
        groupAdaptMatrix X wDeriv βhat βLS S).trace := by
  intro wFun βLS βhat S
  have hest : βhat = groupLassoEst X y γ (wFun y) := adaGroupLassoEst_apply X wFun γ y
  rw [adaGroupLassoDofEst_def, groupLassoDofEst_apply]; dsimp only
  rw [← hest, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul]; ring

/-- Push-through active-group trace identity reducing `trace ((I_n + γ B)⁻¹ C)` to
`trace ((G_S + γ Π_S)⁻¹ Φ_S)`. -/
theorem trace_one_add_smul_shrink_mul_adapt
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hX : Function.Injective X.mulVec)
    (wMag wDeriv : Fin G → ℝ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hw : ∀ g r, 0 ≤ r → 0 ≤ wMag g r) (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → Fin G → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    let S := groupActiveSet βhat; let X_S := groupActiveDesign X S
    (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X (wFun y) βhat S)⁻¹ *
        groupAdaptMatrix X wDeriv βhat βLS S).trace =
      ((gramMatrix X_S + γ • groupPiMatrix (wFun y) βhat S)⁻¹ *
        groupPhiMatrix wDeriv βhat βLS S).trace := by
  intro wFun βLS βhat S X_S
  have hPi_psd := posSemidef_groupPiMatrix (w := wFun y) (β := βhat) (S := S)
    (fun g _ ↦ hw g _ (vecNorm_nonneg _)) (fun g hg ↦ mem_groupActiveSet_iff.mp hg)
  rw [groupShrinkMatrix_def, groupAdaptMatrix_def]
  exact trace_one_add_smul_inv_mul_eq (injective_groupActiveDesign hX S) hPi_psd hγ
    (groupPhiMatrix wDeriv βhat βLS S) (activeDesign_mul_gram_inv_transpose_mul hX S)

/-- **Corollary 8 (Exact Trace Equivalence)** (`\label{coro:bounds_df_adaglasso}`): for full
column rank `X`, `0 < γ`, and nonnegative weights `wMag`, `groupLassoDofEst ≤ adaGroupLassoDofEst`
holds if and only if `trace ((I_n + γ B)⁻¹ C) ≤ 0`, equivalently
`trace ((G_S + γ Π_S)⁻¹ Φ_S) ≤ 0`. -/
theorem coro_bounds_df_adaglasso_iff_trace {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) (wMag wDeriv : Fin G → ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hw : ∀ g r, 0 ≤ r → 0 ≤ wMag g r) (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → Fin G → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    let S := groupActiveSet βhat
    (groupLassoDofEst X γ (wFun y) y ≤ adaGroupLassoDofEst X wMag wDeriv γ y ↔
      (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X (wFun y) βhat S)⁻¹ *
        groupAdaptMatrix X wDeriv βhat βLS S).trace ≤ 0) ∧
      ((((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X (wFun y) βhat S)⁻¹ *
          groupAdaptMatrix X wDeriv βhat βLS S).trace ≤ 0 ↔
        ((gramMatrix (groupActiveDesign X S) + γ • groupPiMatrix (wFun y) βhat S)⁻¹ *
          groupPhiMatrix wDeriv βhat βLS S).trace ≤ 0) := by
  intro wFun βLS βhat S
  have hsub := adaGroupLassoDofEst_sub_groupLassoDofEst_eq X wMag wDeriv γ y
  have htr := trace_one_add_smul_shrink_mul_adapt hX wMag wDeriv hγ.le hw y
  dsimp only at hsub htr
  constructor
  · rw [← sub_nonneg, hsub]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonneg_of_nonpos_of_nonpos (by linarith) h⟩
  · rw [htr]

private theorem posSemidef_neg_groupPhiBlock_of_collinear {m : ℕ} {wDerivVal c : ℝ}
    (hw : wDerivVal ≤ 0) (hc : 0 ≤ c) {v vLS : Fin m → ℝ} (hcol : vLS = c • v) :
    (-groupPhiBlock wDerivVal v vLS).PosSemidef := by
  have heq : -groupPhiBlock wDerivVal v vLS =
      (-wDerivVal * c / (vecNorm v * vecNorm vLS)) • Matrix.vecMulVec v v := by
    ext i j; rw [Matrix.neg_apply, groupPhiBlock_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, hcol, Pi.smul_apply, smul_eq_mul]; ring
  have hcoef : 0 ≤ -wDerivVal * c / (vecNorm v * vecNorm vLS) :=
    div_nonneg (mul_nonneg (neg_nonneg.mpr hw) hc)
      (mul_nonneg (vecNorm_nonneg v) (vecNorm_nonneg _))
  rw [heq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    refine mul_nonneg hcoef ?_
    have hquad : z ⬝ᵥ (Matrix.vecMulVec v v *ᵥ z) = (z ⬝ᵥ v) ^ 2 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
      calc (∑ i : Fin m, z i * ∑ j : Fin m, v i * v j * z j)
          = ∑ i : Fin m, (z i * v i) * ∑ j : Fin m, z j * v j :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i : Fin m, z i * v i) ^ 2 := by rw [← Finset.sum_mul, sq]
    rw [hquad]; exact sq_nonneg _

private theorem posSemidef_neg_groupPhiMatrix_of_collinear
    {wDeriv : Fin G → ℝ → ℝ} {β βLS : GroupIdx nGroup → ℝ} {S : Finset (Fin G)}
    (hw_deriv : ∀ g ∈ S, wDeriv g (vecNorm (groupSlice βLS g)) ≤ 0)
    (hcol : ∀ g ∈ S, ∃ c : ℝ, 0 ≤ c ∧ groupSlice βLS g = c • groupSlice β g) :
    (-groupPhiMatrix wDeriv β βLS S).PosSemidef := by
  have hneg : -groupPhiMatrix wDeriv β βLS S = Matrix.blockDiagonal' (fun g : S ↦
      -groupPhiBlock (wDeriv g.1 (vecNorm (groupSlice βLS g.1)))
        (groupSlice β g.1) (groupSlice βLS g.1)) := by
    ext ⟨g₁, k₁⟩ ⟨g₂, k₂⟩; by_cases hgg : g₁ = g₂
    · subst hgg; simp [groupPhiMatrix_def]
    · simp [groupPhiMatrix_def, Matrix.blockDiagonal'_apply, hgg]
  rw [hneg]
  have hsymm : ∀ g : S, (-groupPhiBlock (wDeriv g.1 (vecNorm (groupSlice βLS g.1)))
      (groupSlice β g.1) (groupSlice βLS g.1)).IsSymm := fun g ↦ by
    obtain ⟨c, hc, hce⟩ := hcol g.1 g.2
    exact (posSemidef_neg_groupPhiBlock_of_collinear (hw_deriv g.1 g.2) hc hce).isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · ext ⟨g₁, k₁⟩ ⟨g₂, k₂⟩
    rw [Matrix.conjTranspose_apply, star_trivial]
    by_cases hgg : g₁ = g₂
    · subst hgg; simp only [Matrix.blockDiagonal'_apply]
      exact congrFun (congrFun (hsymm g₁) k₁) k₂
    · simp [Matrix.blockDiagonal'_apply, hgg, Ne.symm hgg]
  · simp only [star_trivial, dotProduct, Fintype.sum_sigma]
    refine Finset.sum_nonneg fun g _ ↦ ?_
    obtain ⟨c, hc, hce⟩ := hcol g.1 g.2
    have hblk := (posSemidef_neg_groupPhiBlock_of_collinear (hw_deriv g.1 g.2) hc
      hce).dotProduct_mulVec_nonneg (fun k ↦ z ⟨g, k⟩)
    simp only [star_trivial, dotProduct] at hblk
    refine hblk.trans_eq (Finset.sum_congr rfl fun k _ ↦ congrArg (z ⟨g, k⟩ * ·) ?_)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single g]
    · simp
    · intro g' _ hg'
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.blockDiagonal'_apply, hg'.symm]
    · intro hg; exact absurd (Finset.mem_univ g) hg

/-- **Corollary 8 (Sharp Collinear Repair)** (`\label{coro:bounds_df_adaglasso}`): under full
column rank `X`, `0 ≤ γ`, nonnegative weights `wMag`, nonpositive active weight derivatives
`wDeriv ≤ 0`, and nonnegative groupwise collinearity `∃ c ≥ 0, βLS_g = c • βhat_g` on active
groups `g ∈ S`, `groupLassoDofEst X γ (wFun y) y ≤ adaGroupLassoDofEst X wMag wDeriv γ y`. -/
theorem coro_bounds_df_adaglasso_collinear {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) (wMag wDeriv : Fin G → ℝ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hw : ∀ g r, 0 ≤ r → 0 ≤ wMag g r) (y : Fin n → ℝ)
    (hw_deriv : ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y),
      wDeriv g (vecNorm (groupSlice (multipleOlsEstimate X y) g)) ≤ 0)
    (hcol : ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y),
      ∃ c : ℝ, 0 ≤ c ∧ groupSlice (multipleOlsEstimate X y) g =
        c • groupSlice (adaGroupLassoEst X
          (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y) g) :
    let wFun : (Fin n → ℝ) → Fin G → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    groupLassoDofEst X γ (wFun y) y ≤ adaGroupLassoDofEst X wMag wDeriv γ y := by
  intro wFun; set βLS := multipleOlsEstimate X y; set βhat := adaGroupLassoEst X wFun γ y
  set S := groupActiveSet βhat; set X_S := groupActiveDesign X S
  have hM_pd := posDef_gramMatrix_add_smul (injective_groupActiveDesign hX S)
    (posSemidef_groupPiMatrix (w := wFun y) (fun g _ ↦ hw g _ (vecNorm_nonneg _))
      (fun g hg ↦ mem_groupActiveSet_iff.mp hg)) hγ
  let e := Fintype.equivFin (ActiveGroupIdx nGroup S)
  let A_mat := (gramMatrix X_S + γ • groupPiMatrix (wFun y) βhat S)⁻¹.reindex e e
  let B_mat := (-groupPhiMatrix wDeriv βhat βLS S).reindex e e
  have hA_psd : A_mat.PosSemidef := hM_pd.inv.posSemidef.submatrix e.symm
  have hB_psd : B_mat.PosSemidef :=
    (posSemidef_neg_groupPhiMatrix_of_collinear hw_deriv hcol).submatrix e.symm
  have htr_eq : ((gramMatrix X_S + γ • groupPiMatrix (wFun y) βhat S)⁻¹ *
      (-groupPhiMatrix wDeriv βhat βLS S)).trace = (A_mat * B_mat).trace := by
    simp only [A_mat, B_mat, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.trace,
      Matrix.diag_apply, Matrix.submatrix_apply]
    exact (e.symm.sum_comp _).symm
  have htr_nonneg : 0 ≤ ((gramMatrix X_S + γ • groupPiMatrix (wFun y) βhat S)⁻¹ *
      (-groupPhiMatrix wDeriv βhat βLS S)).trace := by
    rw [htr_eq, trace_mul_eq_sum_eigenvalues_quadForm hA_psd.isHermitian]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hA_psd.eigenvalues_nonneg i) ?_
    simpa only [star_trivial] using hB_psd.dotProduct_mulVec_nonneg _
  have htr_nonpos : ((gramMatrix X_S + γ • groupPiMatrix (wFun y) βhat S)⁻¹ *
      groupPhiMatrix wDeriv βhat βLS S).trace ≤ 0 := by
    rw [← neg_nonneg, ← Matrix.trace_neg, ← Matrix.mul_neg]; exact htr_nonneg
  have hsub := adaGroupLassoDofEst_sub_groupLassoDofEst_eq X wMag wDeriv γ y
  have htr := trace_one_add_smul_shrink_mul_adapt hX wMag wDeriv hγ hw y
  dsimp only at hsub htr; rw [← sub_nonneg, hsub, htr]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hγ) htr_nonpos

/-- **Corollary 8 (Orthonormal Design)** (`\label{coro:bounds_df_adaglasso}`): when
`gramMatrix X = 1`, groupwise collinearity `βLS_g = (1 + γ w_g / ‖β̂_g‖₂) • β̂_g` follows
automatically from Group Lasso KKT optimality, so nonpositive weight derivatives alone yield
`groupLassoDofEst X γ (wFun y) y ≤ adaGroupLassoDofEst X wMag wDeriv γ y`. -/
theorem coro_bounds_df_adaglasso_ortho {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hortho : gramMatrix X = 1) (wMag wDeriv : Fin G → ℝ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hw : ∀ g r, 0 ≤ r → 0 ≤ wMag g r) (y : Fin n → ℝ)
    (hw_deriv : ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y),
      wDeriv g (vecNorm (groupSlice (multipleOlsEstimate X y) g)) ≤ 0) :
    let wFun : (Fin n → ℝ) → Fin G → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    groupLassoDofEst X γ (wFun y) y ≤ adaGroupLassoDofEst X wMag wDeriv γ y := by
  intro wFun
  refine coro_bounds_df_adaglasso_collinear (injective_of_gramMatrix_eq_one_ag hortho) wMag wDeriv
    hγ hw y hw_deriv fun g hg ↦ ?_
  have hw_nn : ∀ g', 0 ≤ wFun y g' := fun g' ↦ hw g' _ (vecNorm_nonneg _)
  have hcol := activeDesign_transpose_mulVec_kkt hortho hγ hw_nn y g
    (by simpa only [adaGroupLassoEst_apply] using hg)
  refine ⟨1 + γ * wFun y g / vecNorm (groupSlice (adaGroupLassoEst X wFun γ y) g), ?_, ?_⟩
  · exact add_nonneg zero_le_one (div_nonneg (mul_nonneg hγ (hw_nn g)) (vecNorm_nonneg _))
  · simpa only [adaGroupLassoEst_apply] using hcol

/-- **Corollary 8 (Singleton-Group Case)**: when `∀ g, nGroup g = 1`, nonnegative groupwise inner
products `0 ≤ βhat_g ⬝ᵥ βLS_g` imply collinearity automatically, yielding
`groupLassoDofEst X γ (wFun y) y ≤ adaGroupLassoDofEst X wMag wDeriv γ y`. -/
theorem coro_bounds_df_adaglasso_fin_one {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) (h1 : ∀ g : Fin G, nGroup g = 1)
    (wMag wDeriv : Fin G → ℝ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (hw : ∀ g r, 0 ≤ r → 0 ≤ wMag g r)
    (y : Fin n → ℝ)
    (hw_deriv : ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y),
      wDeriv g (vecNorm (groupSlice (multipleOlsEstimate X y) g)) ≤ 0)
    (hdot : ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y),
      0 ≤ groupSlice (adaGroupLassoEst X
          (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y) g ⬝ᵥ
        groupSlice (multipleOlsEstimate X y) g) :
    let wFun : (Fin n → ℝ) → Fin G → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    groupLassoDofEst X γ (wFun y) y ≤ adaGroupLassoDofEst X wMag wDeriv γ y := by
  intro wFun
  refine coro_bounds_df_adaglasso_collinear hX wMag wDeriv hγ hw y hw_deriv fun g hg ↦ ?_
  let k₀ : Fin (nGroup g) := ⟨0, by rw [h1 g]; decide⟩
  have hne : groupSlice (adaGroupLassoEst X wFun γ y) g k₀ ≠ 0 := fun h0 ↦
    mem_groupActiveSet_iff.mp hg (funext fun k ↦ by
      have hk : k = k₀ := by have := h1 g; omega
      rw [hk, h0]; rfl)
  have hd_nn : 0 ≤ groupSlice (adaGroupLassoEst X wFun γ y) g k₀ *
      groupSlice (multipleOlsEstimate X y) g k₀ := by
    have hd := hdot g hg; rw [dotProduct] at hd
    have heq : (∑ k : Fin (nGroup g), groupSlice (adaGroupLassoEst X wFun γ y) g k *
        groupSlice (multipleOlsEstimate X y) g k) =
        groupSlice (adaGroupLassoEst X wFun γ y) g k₀ *
          groupSlice (multipleOlsEstimate X y) g k₀ :=
      Finset.sum_eq_single k₀ (fun k _ hk ↦ absurd (by have := h1 g; omega) hk)
        (fun hm ↦ absurd (Finset.mem_univ k₀) hm)
    rwa [heq] at hd
  refine ⟨groupSlice (multipleOlsEstimate X y) g k₀ /
      groupSlice (adaGroupLassoEst X wFun γ y) g k₀, ?_, funext fun k ↦ ?_⟩
  · rw [show groupSlice (multipleOlsEstimate X y) g k₀ /
        groupSlice (adaGroupLassoEst X wFun γ y) g k₀ =
        (groupSlice (adaGroupLassoEst X wFun γ y) g k₀ *
          groupSlice (multipleOlsEstimate X y) g k₀) /
        groupSlice (adaGroupLassoEst X wFun γ y) g k₀ ^ 2 by field_simp [hne]]
    exact div_nonneg hd_nn (sq_nonneg _)
  · have hk : k = k₀ := by have := h1 g; omega
    subst hk; rw [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hne]

end Corollary8

/-! ### 2. Appendix B Corollary 14: Corrected Orthonormal Formula and Counterexample -/

section Corollary14

variable {n G : ℕ} {nGroup : Fin G → ℕ}

private lemma sum_fin_eq_two {m : ℕ} (hm : m = 2) (f : Fin m → ℝ) :
    (∑ k : Fin m, f k) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hm; exact Fin.sum_univ_two f

private theorem groupPiMatrix_mul_groupPhiMatrix_eq_zero
    {w : Fin G → ℝ} {wDeriv : Fin G → ℝ → ℝ} {β βLS : GroupIdx nGroup → ℝ}
    {S : Finset (Fin G)} (hβ : ∀ g ∈ S, groupSlice β g ≠ 0) :
    groupPiMatrix w β S * groupPhiMatrix wDeriv β βLS S = 0 := by
  ext ⟨g₁, k₁⟩ ⟨g₂, k₂⟩; rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.zero_apply]
  by_cases hgg : g₁ = g₂
  · subst hgg; rw [Finset.sum_eq_single g₁]
    · simp only [groupPiMatrix_apply_same, groupPhiMatrix_apply_same, groupPhiBlock_apply]
      have hker := congrFun (groupPiBlock_mulVec_self (w g₁.1) (hβ g₁.1 g₁.2)) k₁
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hker
      calc (∑ x, groupPiBlock (w g₁.1) (groupSlice β g₁.1) k₁ x *
              (wDeriv g₁.1 (vecNorm (groupSlice βLS g₁.1)) /
                (vecNorm (groupSlice β g₁.1) * vecNorm (groupSlice βLS g₁.1)) *
              (groupSlice β g₁.1 x * groupSlice βLS g₁.1 k₂)))
          = (wDeriv g₁.1 (vecNorm (groupSlice βLS g₁.1)) /
                (vecNorm (groupSlice β g₁.1) * vecNorm (groupSlice βLS g₁.1)) *
              groupSlice βLS g₁.1 k₂) *
            ∑ x, groupPiBlock (w g₁.1) (groupSlice β g₁.1) k₁ x * groupSlice β g₁.1 x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
        _ = 0 := by rw [hker, mul_zero]
    · intro g' _ hg'; exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [groupPiMatrix_apply_of_ne w β S hg'.symm, zero_mul]
    · intro hg; exact absurd (Finset.mem_univ g₁) hg
  · refine Finset.sum_eq_zero fun g' _ ↦ Finset.sum_eq_zero fun k' _ ↦ ?_
    by_cases hg₁ : g₁ = g'
    · subst hg₁; simp [groupPhiMatrix_def, Matrix.blockDiagonal'_apply, hgg]
    · rw [groupPiMatrix_apply_of_ne w β S hg₁, zero_mul]

private theorem trace_groupPhiMatrix_of_orthonormal {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hortho : gramMatrix X = 1) (wMag wDeriv : Fin G → ℝ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hw : ∀ g r, 0 ≤ r → 0 ≤ wMag g r) (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → Fin G → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    let S := groupActiveSet βhat
    (groupPhiMatrix wDeriv βhat βLS S).trace =
      ∑ g ∈ S, wDeriv g (vecNorm (groupSlice βLS g)) := by
  intro wFun βLS βhat S
  rw [Matrix.trace, Fintype.sum_sigma, ← Finset.attach_eq_univ]
  rw [← Finset.sum_attach S (fun g ↦ wDeriv g (vecNorm (groupSlice βLS g)))]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hw_nn : ∀ g', 0 ≤ wFun y g' := fun g' ↦ hw g' _ (vecNorm_nonneg _)
  have hg_act : groupSlice βhat g.1 ≠ 0 := mem_groupActiveSet_iff.mp g.2
  have hr_pos : 0 < vecNorm (groupSlice βhat g.1) := vecNorm_pos_iff.mpr hg_act
  let c : ℝ := 1 + γ * wFun y g.1 / vecNorm (groupSlice βhat g.1)
  have hc_pos : 0 < c := by
    have := div_nonneg (mul_nonneg hγ (hw_nn g.1)) hr_pos.le; dsimp [c]; linarith
  have hcol : groupSlice βLS g.1 = c • groupSlice βhat g.1 := by
    have hgS : g.1 ∈ groupActiveSet (groupLassoEst X y γ (wFun y)) := by
      rw [← adaGroupLassoEst_apply X wFun γ y]; exact g.2
    simpa only [c, βhat, βLS, adaGroupLassoEst_apply] using
      activeDesign_transpose_mulVec_kkt hortho hγ hw_nn y g.1 hgS
  have hnorm_ls : vecNorm (groupSlice βLS g.1) = c * vecNorm (groupSlice βhat g.1) := by
    rw [hcol, vecNorm_smul, abs_of_pos hc_pos]
  have hdot : (∑ k : Fin (nGroup g.1), groupSlice βhat g.1 k * groupSlice βLS g.1 k) =
      c * vecNorm (groupSlice βhat g.1) ^ 2 := by
    rw [← dotProduct, hcol, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_vecNorm_sq]
  simp only [Matrix.diag_apply, groupPhiMatrix_apply_same, groupPhiBlock_apply,
    ← Finset.mul_sum, hdot, hnorm_ls]
  field_simp [hc_pos.ne', hr_pos.ne']

/-- **Corollary 14 (Corrected General-Weight Orthonormal Alternative Formula)**
(`\label{coro:alternative_adaglasso}`, `secs/6_appendix_B.tex:156-181`): under `gramMatrix X = 1`,
`0 ≤ γ`, and `0 ≤ wMag`, since `Π_S Φ_S = 0` (`(I + γ Π_S)⁻¹ Φ_S = Φ_S`), the exact Stein
estimator satisfies
`adaGroupLassoDofEst = |S| + ∑_{g ∈ S} ((n_g - 1) / (1 + γ w_g / ‖β̂_g‖₂) - γ w_g'(‖β̂_g^{LS}‖₂))`.
-/
theorem coro_alternative_adaglasso_general {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hortho : gramMatrix X = 1) (wMag wDeriv : Fin G → ℝ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hw : ∀ g r, 0 ≤ r → 0 ≤ wMag g r) (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → Fin G → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    let S := groupActiveSet βhat
    adaGroupLassoDofEst X wMag wDeriv γ y = (S.card : ℝ) + ∑ g ∈ S,
      (((nGroup g : ℝ) - 1) / (1 + γ * (wFun y g / vecNorm (groupSlice βhat g))) -
        γ * wDeriv g (vecNorm (groupSlice βLS g))) := by
  intro wFun βLS βhat S
  have hX := injective_of_gramMatrix_eq_one_ag hortho
  have hw_nn : ∀ g, 0 ≤ wFun y g := fun g ↦ hw g _ (vecNorm_nonneg _)
  have hsub := adaGroupLassoDofEst_sub_groupLassoDofEst_eq X wMag wDeriv γ y
  have htr := trace_one_add_smul_shrink_mul_adapt hX wMag wDeriv hγ hw y
  have hglasso := coro_similarexpressions_add y hortho hγ hw_nn
  rw [← adaGroupLassoEst_apply X wFun γ y] at hglasso
  have hM_pd := posDef_gramMatrix_add_smul (injective_groupActiveDesign hX S)
    (posSemidef_groupPiMatrix (fun g _ ↦ hw_nn g) (fun g hg ↦ mem_groupActiveSet_iff.mp hg)) hγ
  have hdet : IsUnit (1 + γ • groupPiMatrix (wFun y) βhat S).det := by
    rw [← gramMatrix_groupActiveDesign_of_orthonormal hortho S]
    exact isUnit_iff_isUnit_det _ |>.mp hM_pd.isUnit
  have hPiPhi0 : groupPiMatrix (wFun y) βhat S * groupPhiMatrix wDeriv βhat βLS S = 0 :=
    groupPiMatrix_mul_groupPhiMatrix_eq_zero (fun g hg ↦ mem_groupActiveSet_iff.mp hg)
  have hinv_phi : (1 + γ • groupPiMatrix (wFun y) βhat S)⁻¹ *
      groupPhiMatrix wDeriv βhat βLS S = groupPhiMatrix wDeriv βhat βLS S := by
    calc (1 + γ • groupPiMatrix (wFun y) βhat S)⁻¹ * groupPhiMatrix wDeriv βhat βLS S
        = (1 + γ • groupPiMatrix (wFun y) βhat S)⁻¹ *
            ((1 + γ • groupPiMatrix (wFun y) βhat S) * groupPhiMatrix wDeriv βhat βLS S) := by
          rw [Matrix.add_mul, Matrix.one_mul, Algebra.smul_mul_assoc, hPiPhi0, smul_zero, add_zero]
      _ = groupPhiMatrix wDeriv βhat βLS S := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hphi_tr := trace_groupPhiMatrix_of_orthonormal hortho wMag wDeriv hγ hw y
  dsimp only [wFun, βLS, βhat, S] at hsub htr hglasso hphi_tr
  rw [gramMatrix_groupActiveDesign_of_orthonormal hortho S, hinv_phi, hphi_tr] at htr
  have hada : adaGroupLassoDofEst X wMag wDeriv γ y =
      groupLassoDofEst X γ (wFun y) y - γ * ∑ g ∈ S, wDeriv g (vecNorm (groupSlice βLS g)) := by
    dsimp only [wFun, βLS, βhat, S] at *; rw [sub_eq_iff_eq_add.mp hsub, htr]; ring
  rw [hada, hglasso]; dsimp only [βhat, S]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]; ring

/-- **Corollary 14 (Corrected Reciprocal-Weight Specialization)**: for orthonormal designs
`gramMatrix X = 1` and $w_g = 1 / \lVert \hat{\beta}_g^{\mathsf{LS}} \rVert_2$, the exact
degrees-of-freedom estimator equals
`|S| + ∑_{g ∈ S} ((n_g - 1) / (1 + γ w_g / ‖β̂_g‖₂) + γ / ‖β̂_g^{LS}‖₂²)`. -/
theorem coro_alternative_adaglasso_recip {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hortho : gramMatrix X = 1) {γ : ℝ} (hγ : 0 ≤ γ) (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → Fin G → ℝ :=
      fun z g ↦ 1 / vecNorm (groupSlice (multipleOlsEstimate X z) g)
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    let S := groupActiveSet βhat
    adaGroupLassoDofEst X (fun _ r ↦ 1 / r) (fun _ r ↦ -1 / r ^ 2) γ y = (S.card : ℝ) +
      ∑ g ∈ S, (((nGroup g : ℝ) - 1) / (1 + γ * (wFun y g / vecNorm (groupSlice βhat g))) +
        γ / vecNorm (groupSlice βLS g) ^ 2) := by
  intro wFun βLS βhat S
  rw [coro_alternative_adaglasso_general hortho _ _ hγ (fun _ _ _ ↦ by positivity) y]
  congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_; ring

/-- **Corollary 14 Orthonormal Counterexample**: on `n = 3`, `G = 1`, `nGroup = ![2]`,
orthonormal design `X = !![1, 0; 0, 1; 0, 0]`, `y = ![2, 0, 0]`, `γ = 1`, and reciprocal weight
`w_0 = 1 / ‖β̂_0^{LS}‖₂ = 1 / 2`, the estimator `β̂_0 = ![3 / 2, 0]` is regular with `S = {0}`,
true Stein divergence `adaGroupLassoDofEst = 2`, whereas the printed Corollary 14 expression
dividing `γ / ‖β̂_0^{LS}‖₂²` by `1 + γ w_0 / ‖β̂_0‖₂ = 4 / 3` yields `31 / 16 ≠ 2`. -/
theorem coro14_alternative_adaglasso_counterexample :
    let nGroup : Fin 1 → ℕ := ![2]
    let X : Matrix (Fin 3) (GroupIdx nGroup) ℝ :=
      Matrix.of fun i idx ↦ if i.1 = idx.2.1 then 1 else 0
    let y : Fin 3 → ℝ := ![2, 0, 0]; let γ : ℝ := 1
    let wMag : Fin 1 → ℝ → ℝ := fun _ r ↦ 1 / r
    let wDeriv : Fin 1 → ℝ → ℝ := fun _ r ↦ -1 / r ^ 2
    let wFun : (Fin 3 → ℝ) → Fin 1 → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    let S := groupActiveSet βhat
    gramMatrix X = 1 ∧ IsRegularGroupLasso X y γ (wFun y) ∧ S = {0} ∧
      adaGroupLassoDofEst X wMag wDeriv γ y = 2 ∧
      (S.card : ℝ) + ∑ g ∈ S,
          (((nGroup g : ℝ) - 1 + γ / vecNorm (groupSlice βLS g) ^ 2) /
            (1 + γ * (wFun y g / vecNorm (groupSlice βhat g)))) = 31 / 16 ∧
      adaGroupLassoDofEst X wMag wDeriv γ y ≠ (S.card : ℝ) + ∑ g ∈ S,
        (((nGroup g : ℝ) - 1 + γ / vecNorm (groupSlice βLS g) ^ 2) /
          (1 + γ * (wFun y g / vecNorm (groupSlice βhat g)))) := by
  intro nGroup X y γ wMag wDeriv wFun βLS βhat S
  have hortho : gramMatrix X = 1 := by
    ext ⟨g₁, ⟨k₁, hk₁⟩⟩ ⟨g₂, ⟨k₂, hk₂⟩⟩
    have hg₁ : g₁ = 0 := Subsingleton.elim g₁ 0; have hg₂ : g₂ = 0 := Subsingleton.elim g₂ 0
    subst hg₁; subst hg₂; change k₁ < 2 at hk₁; change k₂ < 2 at hk₂
    by_cases hk : k₁ = k₂
    · subst hk; interval_cases k₁ <;> simp [gramMatrix_apply, X, Fin.sum_univ_three]
    · have hne : (⟨k₁, hk₁⟩ : Fin (nGroup 0)) ≠ ⟨k₂, hk₂⟩ := fun h ↦ hk (congrArg Fin.val h)
      interval_cases k₁ <;> interval_cases k₂ <;>
        simp [gramMatrix_apply, X, Fin.sum_univ_three, hne]
  have hX := injective_of_gramMatrix_eq_one_ag hortho
  have hβLS : βLS = fun idx ↦ if idx.2.1 = 0 then 2 else 0 := by
    dsimp [βLS]; rw [multipleOlsEstimate_def, hortho, inv_one, Matrix.one_mulVec]
    ext ⟨g, ⟨k, hk⟩⟩; have hg : g = 0 := Subsingleton.elim g 0; subst hg; change k < 2 at hk
    interval_cases k <;> simp [Matrix.mulVec, dotProduct, X, y, Fin.sum_univ_three]
  have hnorm_LS : vecNorm (groupSlice βLS 0) = 2 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) (by norm_num)).mp ?_
    rw [vecNorm_sq, sum_fin_eq_two (show nGroup 0 = 2 by decide)]
    simp [groupSlice_apply, hβLS]
  have hw_y : wFun y 0 = 1 / 2 := by dsimp [wFun, wMag]; rw [hnorm_LS]
  let β_cand : GroupIdx nGroup → ℝ := fun idx ↦ if idx.2.1 = 0 then 3 / 2 else 0
  have hnorm_hat : vecNorm (groupSlice β_cand 0) = 3 / 2 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) (by norm_num)).mp ?_
    rw [vecNorm_sq, sum_fin_eq_two (show nGroup 0 = 2 by decide)]
    simp [groupSlice_apply, β_cand]
  have hslice_ne : groupSlice β_cand 0 ≠ 0 := fun h0 ↦ by
    have := congrFun h0 ⟨0, by decide⟩; norm_num [groupSlice_apply, β_cand] at this
  have hXβ : X *ᵥ β_cand = ![3 / 2, 0, 0] := by
    ext i; rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_one]
    rw [sum_fin_eq_two (show nGroup 0 = 2 by decide)]; fin_cases i <;> simp [X, β_cand]
  have hβhat : βhat = β_cand := by
    dsimp [βhat]; symm; rw [adaGroupLassoEst_apply, eq_groupLassoEst_iff_kkt hX zero_le_one
      (fun _ ↦ div_nonneg zero_le_one (vecNorm_nonneg _)), isGroupLassoKKT_iff]
    refine ⟨fun g _ ↦ ?_, fun g hg ↦ (hslice_ne (Subsingleton.elim g 0 ▸ hg)).elim⟩
    have hg0 : g = 0 := Subsingleton.elim g 0; subst hg0
    ext ⟨k, hk⟩
    rw [groupSlice_apply, Pi.smul_apply, smul_eq_mul, hnorm_hat]
    have hw0 : (1 : ℝ) / vecNorm (groupSlice (multipleOlsEstimate X y) 0) = 1 / 2 := hw_y
    rw [hw0, hXβ]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hkv : k = 0 ∨ k = 1 := by dsimp [nGroup] at hk; omega
    rcases hkv with rfl | rfl
    · simp [X, y, β_cand]; norm_num
    · simp [X, y, β_cand]
  have hreg : IsRegularGroupLasso X y γ (wFun y) := by
    rw [isRegularGroupLasso_iff, ← adaGroupLassoEst_apply X wFun γ y]
    change ∀ g, groupSlice βhat g = 0 → _
    rw [hβhat]; intro g hg; exact (hslice_ne (Subsingleton.elim g 0 ▸ hg)).elim
  have hS : S = {0} := by
    ext g; rw [Subsingleton.elim g 0]; simp [S, mem_groupActiveSet_iff, hβhat, hslice_ne]
  have hnorm_hat' : vecNorm (groupSlice βhat 0) = 3 / 2 := by rw [hβhat]; exact hnorm_hat
  have hdof : adaGroupLassoDofEst X wMag wDeriv γ y = 2 := by
    rw [coro_alternative_adaglasso_recip hortho zero_le_one y]
    change (S.card : ℝ) + ∑ g ∈ S, (((nGroup g : ℝ) - 1) /
      (1 + γ * (wFun y g / vecNorm (groupSlice βhat g))) +
      γ / vecNorm (groupSlice βLS g) ^ 2) = 2
    rw [hS, Finset.card_singleton, Nat.cast_one, Finset.sum_singleton, hw_y, hnorm_hat', hnorm_LS]
    norm_num [γ, nGroup]
  have hprinted : (S.card : ℝ) + ∑ g ∈ S,
      (((nGroup g : ℝ) - 1 + γ / vecNorm (groupSlice βLS g) ^ 2) /
        (1 + γ * (wFun y g / vecNorm (groupSlice βhat g)))) = 31 / 16 := by
    rw [hS, Finset.card_singleton, Nat.cast_one, Finset.sum_singleton, hw_y, hnorm_hat', hnorm_LS]
    norm_num [γ, nGroup]
  exact ⟨hortho, hreg, hS, hdof, hprinted, by linarith⟩

end Corollary14

end Papers.arxiv_2511_21595
