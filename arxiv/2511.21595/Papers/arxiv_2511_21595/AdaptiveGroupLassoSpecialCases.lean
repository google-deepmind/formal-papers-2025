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
public import Papers.arxiv_2511_21595.AdaptiveGroupLassoComparison
public import Papers.arxiv_2511_21595.AdaptiveLasso
public import Papers.arxiv_2511_21595.Defs
public import Papers.arxiv_2511_21595.GroupLasso
public import Papers.arxiv_2511_21595.GroupPenalty
public import Papers.arxiv_2511_21595.TechnicalLemmas

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Adaptive Group Lasso Special Cases and AIC/BIC Information Criterion Bridges

Formalization of Appendix B Corollary 15 (`\label{coro:special_cases_adaglasso}`,
`secs/6_appendix_B.tex:186-196`) and the Section 1 model-selection information criterion
identities (`\label{eq:BIC}`, `secs/1_intro.tex:70-75`) of Mauro Bernardi, Antonio Canale, and
Marco Stefanucci, *"Degrees of Freedom in Penalized Regression: Model Selection with Adaptive
Penalties"*, `arXiv:2511.21595v3`, proved under standard Lean axioms.

## Main declarations

- `coro_special_cases_adaglasso_singleton`, `coro_special_cases_adaglasso_n1`: exact reduction
  of Adaptive Group Lasso to Adaptive Lasso when every group has cardinality $n_g = 1$.
- `coro_special_cases_adaglasso_const_weights`: exact reduction to fixed-weight Group Lasso when
  weights are constant with respect to the response (`wDeriv = 0`).
- `coro_special_cases_adaglasso_const_n1`: joint reduction to standard Lasso active-set size
  `|(groupActiveSet β̂)| = |(groupActiveVars β̂)|`.
- `groupLassoDofEst_nonneg`, `adaLassoDofEst_nonneg_of_decreasing`: deterministic nonnegativity
  of the degrees-of-freedom estimators.
- `gaussianLinearBIC_sub_AIC_adaLasso`, `gaussianLinearAIC_le_BIC_adaLasso`,
  `gaussianLinearBIC_sub_AIC_groupLasso`, `gaussianLinearAIC_le_BIC_groupLasso`,
  `gaussianLinearBIC_sub_AIC_adaGroupLasso`, `gaussianLinearAIC_le_BIC_adaGroupLasso_ortho`:
  Section 1 AIC/BIC penalty differences and large-sample ordering ($e^2 \le n$) for all three
  penalized regression estimators.

## Source correspondence

- `\label{coro:special_cases_adaglasso}` (`secs/6_appendix_B.tex:186-196`):
  `coro_special_cases_adaglasso_singleton`, `coro_special_cases_adaglasso_n1`,
  `coro_special_cases_adaglasso_const_weights`, `coro_special_cases_adaglasso_const_n1`.
- `\label{eq:BIC}` (`secs/1_intro.tex:70-75`):
  `groupLassoDofEst_nonneg`, `adaLassoDofEst_nonneg_of_decreasing`,
  `gaussianLinearBIC_sub_AIC_adaLasso`, `gaussianLinearAIC_le_BIC_adaLasso`,
  `gaussianLinearBIC_sub_AIC_groupLasso`, `gaussianLinearAIC_le_BIC_groupLasso`,
  `gaussianLinearBIC_sub_AIC_adaGroupLasso`, `gaussianLinearAIC_le_BIC_adaGroupLasso_ortho`.

## Formalization notes

None for Corollary 15 or Equation `\label{eq:BIC}` (see `Papers/arxiv-2511.21595/README.md`
(`## Formalization Notes`) for notes on earlier sections).
-/

public section

namespace Papers.arxiv_2511_21595

open Matrix ProbabilityTheory
open scoped BigOperators

/-! ### 1. Appendix B Corollary 15: Adaptive Lasso, Group Lasso, and Lasso Reductions -/

section Corollary15

variable {n p G : ℕ} {nGroup : Fin G → ℕ}

private theorem submatrix_singleton_mulVec (X : Matrix (Fin n) (Fin p) ℝ)
    (β : GroupIdx (fun _ : Fin p ↦ 1) → ℝ) :
    X.submatrix id (singletonGroupEquiv p) *ᵥ β =
      X *ᵥ (β ∘ (singletonGroupEquiv p).symm) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  have h := (singletonGroupEquiv p).sum_comp
    (fun j ↦ X i j * β ((singletonGroupEquiv p).symm j))
  simpa only [Equiv.symm_apply_apply] using h

private theorem div_abs_mul_self_eq_sign {a b : ℝ} :
    a * b / (|a| * |b|) = Real.sign a * Real.sign b := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · have hsign (x : ℝ) (hx : x ≠ 0) : x / |x| = Real.sign x := by
        rcases lt_or_gt_of_ne hx with hn | hp
        · rw [abs_of_neg hn, Real.sign_of_neg hn, div_neg, div_self hx]
        · rw [abs_of_pos hp, Real.sign_of_pos hp, div_self hx]
      rw [← hsign a ha, ← hsign b hb]; field_simp [abs_ne_zero.mpr ha, abs_ne_zero.mpr hb]

private theorem multipleOlsEstimate_singleton_eq {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (z : Fin n → ℝ) :
    multipleOlsEstimate (X.submatrix id (singletonGroupEquiv p)) z =
      multipleOlsEstimate X z ∘ singletonGroupEquiv p := by
  have hXin : Function.Injective (X.submatrix id (singletonGroupEquiv p)).mulVec := by
    intro u v huv
    rw [submatrix_singleton_mulVec, submatrix_singleton_mulVec] at huv
    have heq := hX huv; ext ⟨j, k⟩; rw [Subsingleton.elim k 0]
    simpa only [Function.comp_apply, singletonGroupEquiv_symm_apply] using congrFun heq j
  rw [← groupLassoEst_zero_gamma z (fun _ ↦ 0) hXin,
    groupLassoEst_singleton_eq_adaLassoEst z hX le_rfl (fun _ ↦ le_rfl),
    adaLassoEst_zero_gamma z (fun _ ↦ 0) hX]

private theorem active_groupShrinkMatrix_eq_zero_of_n1 {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (h1 : ∀ g : Fin G, nGroup g = 1) (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ)
    (S : Finset (Fin G)) :
    groupPiMatrix w β S = 0 ∧ groupShrinkMatrix X w β S = 0 := by
  have hPi : groupPiMatrix w β S = 0 := Matrix.ext fun ⟨g₁, k₁⟩ ⟨g₂, k₂⟩ ↦ by
    by_cases hgg : g₁ = g₂
    · subst hgg
      have hk : k₁ = k₂ := by have := h1 g₁.1; omega
      subst hk; rw [groupPiMatrix_apply_same, groupPiBlock_apply, Matrix.zero_apply]
      let eFin : Fin (nGroup g₁.1) ≃ Fin 1 := finCongr (h1 g₁.1)
      have h0 := congrFun (congrFun (groupPiBlock_fin_one (w g₁.1)
        (groupSlice β g₁.1 ∘ eFin.symm)) (eFin k₁)) (eFin k₁)
      rw [groupPiBlock_apply, Matrix.zero_apply] at h0
      have hnorm : vecNorm (groupSlice β g₁.1 ∘ eFin.symm) = vecNorm (groupSlice β g₁.1) :=
        (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp (by
          rw [vecNorm_sq, vecNorm_sq]
          exact eFin.symm.sum_comp (fun k ↦ groupSlice β g₁.1 k ^ 2))
      rw [hnorm] at h0
      simpa only [↓reduceIte, Function.comp_apply, Equiv.symm_apply_apply] using h0
    · rw [groupPiMatrix_apply_of_ne w β S hgg, Matrix.zero_apply]
  have hB : groupShrinkMatrix X w β S = 0 := by
    rw [groupShrinkMatrix_def, hPi, Matrix.mul_zero, Matrix.zero_mul]
  exact ⟨hPi, hB⟩

/-- **Corollary 15 (Singleton-Group Equivalence to Adaptive Lasso)**
(`\label{coro:special_cases_adaglasso}`, `secs/6_appendix_B.tex:186-196`): embedding
`X : Matrix (Fin n) (Fin p) ℝ` as single-coordinate groups `X.submatrix id (singletonGroupEquiv p)`
identifies the Adaptive Group Lasso weights, coefficient estimator, fitted response, active set,
and degrees-of-freedom estimator `adaGroupLassoDofEst` identically with `adaLassoDofEst`, with
vanishing `groupPiMatrix` and `groupShrinkMatrix`. -/
theorem coro_special_cases_adaglasso_singleton {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (wMag wDeriv : Fin p → ℝ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hw : ∀ j r, 0 ≤ r → 0 ≤ wMag j r) (y : Fin n → ℝ) :
    let Xgrp := X.submatrix id (singletonGroupEquiv p)
    let wAda : (Fin n → ℝ) → Fin p → ℝ := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    let wGrp : (Fin n → ℝ) → Fin p → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate Xgrp z) g))
    let βAda := adaLassoAdaptiveEst X wAda γ y
    let βGrp := adaGroupLassoEst Xgrp wGrp γ y
    (∀ z, wGrp z = wAda z) ∧ βGrp = βAda ∘ singletonGroupEquiv p ∧
      adaGroupLassoFitted Xgrp wGrp γ y = adaLassoAdaptiveFitted X wAda γ y ∧
      groupActiveSet βGrp = adaLassoActiveSet βAda ∧
      groupPiMatrix (wGrp y) βGrp (groupActiveSet βGrp) = 0 ∧
      groupShrinkMatrix Xgrp (wGrp y) βGrp (groupActiveSet βGrp) = 0 ∧
      adaGroupLassoDofEst Xgrp wMag wDeriv γ y = adaLassoDofEst X wMag wDeriv γ y := by
  intro Xgrp wAda wGrp βAda βGrp
  have hw_eq : ∀ z, wGrp z = wAda z := fun z ↦ funext fun j ↦ by
    dsimp only [wGrp, wAda]
    rw [multipleOlsEstimate_singleton_eq hX z, vecNorm_fin_one, groupSlice_apply,
      Function.comp_apply, singletonGroupEquiv_apply]
  have hβ_eq : βGrp = βAda ∘ singletonGroupEquiv p := by
    dsimp [βGrp, βAda]; rw [adaGroupLassoEst_apply, adaLassoAdaptiveEst_apply, hw_eq y]
    exact groupLassoEst_singleton_eq_adaLassoEst y hX hγ (fun j ↦ hw j _ (abs_nonneg _))
  have hfit_eq : adaGroupLassoFitted Xgrp wGrp γ y = adaLassoAdaptiveFitted X wAda γ y := by
    rw [adaGroupLassoFitted_apply, adaLassoAdaptiveFitted_apply, hw_eq y,
      ← groupLassoFitted_def, ← adaLassoFitted_def]
    exact groupLassoFitted_singleton_eq_adaLassoFitted y hX hγ (fun j ↦ hw j _ (abs_nonneg _))
  have hS_eq : groupActiveSet βGrp = adaLassoActiveSet βAda := by
    ext j; rw [mem_groupActiveSet_iff, mem_adaLassoActiveSet_iff, hβ_eq]
    refine ⟨fun hne h0 ↦ hne (funext fun k ↦ ?_), fun hne h0 ↦ hne ?_⟩
    · simp only [groupSlice_apply, Function.comp_apply, singletonGroupEquiv_apply, Pi.zero_apply]
      exact h0
    · simpa [groupSlice_apply] using congrFun h0 0
  obtain ⟨hPi, hB⟩ := active_groupShrinkMatrix_eq_zero_of_n1 (X := Xgrp) (fun _ ↦ rfl)
    (wGrp y) βGrp (groupActiveSet βGrp)
  have hXgrp : Function.Injective Xgrp.mulVec := by
    intro u v huv; rw [submatrix_singleton_mulVec, submatrix_singleton_mulVec] at huv
    have heq := hX huv; ext ⟨j, k⟩; rw [Subsingleton.elim k 0]
    simpa only [Function.comp_apply, singletonGroupEquiv_symm_apply] using congrFun heq j
  have hdof_eq : adaGroupLassoDofEst Xgrp wMag wDeriv γ y = adaLassoDofEst X wMag wDeriv γ y := by
    set S := groupActiveSet βGrp
    set X_S := groupActiveDesign Xgrp S
    set A := adaLassoActiveSet βAda
    set X_A := activeDesignSubmatrix X A
    have hG_unit : IsUnit (gramMatrix X_S).det := isUnit_det_gramMatrix_groupActiveDesign hXgrp S
    have hG_inv_symm : ((gramMatrix X_S)⁻¹)ᵀ = (gramMatrix X_S)⁻¹ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (posDef_gramMatrix_groupActiveDesign hXgrp S).inv.isHermitian
    have hhat_tr : (groupHatMatrix Xgrp S).trace = (A.card : ℝ) := by
      rw [groupHatMatrix_def, Matrix.trace_mul_comm (X_S * (gramMatrix X_S)⁻¹) X_Sᵀ,
        ← Matrix.mul_assoc, ← gramMatrix_def, Matrix.mul_nonsing_inv _ hG_unit, Matrix.trace_one,
        Fintype.card_sigma]
      simp [hS_eq]
    have hadapt_tr : (groupAdaptMatrix Xgrp wDeriv βGrp (multipleOlsEstimate Xgrp y) S).trace =
        ((gramMatrix X_S)⁻¹ * groupPhiMatrix wDeriv βGrp (multipleOlsEstimate Xgrp y) S).trace := by
      rw [groupAdaptMatrix_def]
      calc ((X_S * (gramMatrix X_S)⁻¹) * groupPhiMatrix wDeriv βGrp (multipleOlsEstimate Xgrp y) S *
              (X_S * (gramMatrix X_S)⁻¹)ᵀ).trace
          = ((X_S * (gramMatrix X_S)⁻¹)ᵀ * (X_S * (gramMatrix X_S)⁻¹) *
              groupPhiMatrix wDeriv βGrp (multipleOlsEstimate Xgrp y) S).trace := by
            rw [Matrix.trace_mul_comm _ (X_S * (gramMatrix X_S)⁻¹)ᵀ, ← Matrix.mul_assoc]
        _ = (((gramMatrix X_S)⁻¹ * gramMatrix X_S * (gramMatrix X_S)⁻¹) *
              groupPhiMatrix wDeriv βGrp (multipleOlsEstimate Xgrp y) S).trace := by
            congr 1; simp only [Matrix.transpose_mul, hG_inv_symm, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc X_Sᵀ X_S, ← gramMatrix_def,
              ← Matrix.mul_assoc ((gramMatrix X_S)⁻¹) (gramMatrix X_S)]
        _ = ((gramMatrix X_S)⁻¹ *
              groupPhiMatrix wDeriv βGrp (multipleOlsEstimate Xgrp y) S).trace := by
            rw [Matrix.nonsing_inv_mul _ hG_unit, Matrix.one_mul]
    let e : ActiveGroupIdx (fun _ : Fin p ↦ 1) S ≃ Fin A.card :=
      { toFun := fun idx ↦ activeOrderIso A ⟨idx.1.1, hS_eq ▸ idx.1.2⟩
        invFun := fun i ↦ ⟨⟨((activeOrderIso A).symm i).1,
          hS_eq.symm ▸ ((activeOrderIso A).symm i).2⟩, 0⟩
        left_inv := fun ⟨⟨j, hj⟩, k⟩ ↦
          Sigma.ext (by simp) (heq_of_eq (Subsingleton.elim (0 : Fin 1) k))
        right_inv := fun i ↦ (activeOrderIso A).apply_symm_apply i }
    have hX_sub : X_S = X_A.submatrix id e := Matrix.ext fun r idx ↦ by
      rw [Matrix.submatrix_apply, id_eq]
      change groupActiveDesign Xgrp S r idx = activeDesignSubmatrix X A r (e idx)
      rw [groupActiveDesign_apply]; dsimp [Xgrp, e]
      rw [activeDesignSubmatrix_activeOrderIso, singletonGroupEquiv_apply]
    have hG_sub : gramMatrix X_S = (gramMatrix X_A).submatrix e e := by
      ext a b; simp [gramMatrix_apply, hX_sub]
    have hG_inv_sub : (gramMatrix X_S)⁻¹ = (gramMatrix X_A)⁻¹.submatrix e e := by
      refine Matrix.inv_eq_left_inv ?_
      rw [hG_sub]; ext a b; rw [Matrix.mul_apply]
      have hcongr : (∑ j, (gramMatrix X_A)⁻¹.submatrix e e a j *
          (gramMatrix X_A).submatrix e e j b) =
          ∑ j, (gramMatrix X_A)⁻¹ (e a) (e j) * gramMatrix X_A (e j) (e b) :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.submatrix_apply]
      have hsum := e.sum_comp (fun x ↦ (gramMatrix X_A)⁻¹ (e a) x * gramMatrix X_A x (e b))
      rw [hcongr, hsum, ← Matrix.mul_apply,
        Matrix.nonsing_inv_mul _ (isUnit_det_gramMatrix_activeDesignSubmatrix hX A)]
      simp only [Matrix.one_apply, e.injective.eq_iff]
    let d : S → ℝ := fun g ↦ Real.sign (βAda g.1) * Real.sign (multipleOlsEstimate X y g.1) *
      wDeriv g.1 |multipleOlsEstimate X y g.1|
    have hphi_diag : ∀ g k₁ k₂,
        groupPhiMatrix wDeriv βGrp (multipleOlsEstimate Xgrp y) S ⟨g, k₁⟩ ⟨g, k₂⟩ = d g := by
      intro g k₁ k₂; rw [Subsingleton.elim k₁ 0, Subsingleton.elim k₂ 0]
      rw [groupPhiMatrix_apply_same, groupPhiBlock_apply, multipleOlsEstimate_singleton_eq hX y,
        hβ_eq]
      simp only [vecNorm_fin_one, groupSlice_apply, Function.comp_apply, singletonGroupEquiv_apply,
        d]
      rw [div_mul_eq_mul_div, mul_comm (wDeriv g.1 |multipleOlsEstimate X y g.1|),
        mul_div_right_comm, div_abs_mul_self_eq_sign]
    have htr_eq : ((gramMatrix X_S)⁻¹ *
        groupPhiMatrix wDeriv βGrp (multipleOlsEstimate Xgrp y) S).trace =
        ∑ j : A, Real.sign (βAda j.1) * Real.sign (multipleOlsEstimate X y j.1) *
          wDeriv j.1 |multipleOlsEstimate X y j.1| *
          (gramMatrix X_A)⁻¹ (activeOrderIso A j) (activeOrderIso A j) := by
      let eSA : S ≃ A := Equiv.subtypeEquivRight fun j ↦ by rw [hS_eq]
      rw [Matrix.trace, Fintype.sum_sigma,
        ← eSA.sum_comp (fun j : A ↦ Real.sign (βAda j.1) * Real.sign (multipleOlsEstimate X y j.1) *
          wDeriv j.1 |multipleOlsEstimate X y j.1| *
          (gramMatrix X_A)⁻¹ (activeOrderIso A j) (activeOrderIso A j))]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sigma,
        Finset.sum_eq_single g]
      · rw [Fin.sum_univ_one, hphi_diag g 0 0, hG_inv_sub, Matrix.submatrix_apply]
        have heSA_g : eSA g = ⟨g.1, hS_eq ▸ g.2⟩ := rfl
        rw [heSA_g]; simp [e, d]; ring
      · exact fun g' _ hg' ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [groupPhiMatrix_def, Matrix.blockDiagonal'_apply, hg', mul_zero]
      · exact fun hg ↦ absurd (Finset.mem_univ g) hg
    rw [adaGroupLassoDofEst_def, adaLassoDofEst_apply]; dsimp only
    change (((1 : Matrix (Fin n) (Fin n) ℝ) +
        γ • groupShrinkMatrix Xgrp (wGrp y) βGrp S)⁻¹ *
      (groupHatMatrix Xgrp S -
        γ • groupAdaptMatrix Xgrp wDeriv βGrp (multipleOlsEstimate Xgrp y) S)).trace = _
    rw [hB, smul_zero, add_zero, inv_one, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      hhat_tr, hadapt_tr, htr_eq]; rfl
  exact ⟨hw_eq, hβ_eq, hfit_eq, hS_eq, hPi, hB, hdof_eq⟩

/-- **Corollary 15 (General Singleton-Group Formula `∀ g, nGroup g = 1`)**
(`\label{coro:special_cases_adaglasso}`, `secs/6_appendix_B.tex:186-196`): on any grouped design
with `∀ g, nGroup g = 1`, `groupPiMatrix` and `groupShrinkMatrix` vanish, `|S| = |𝒜_p|`,
`adaGroupLassoDofEst` reduces to the Adaptive Lasso diagonal trace sum, and for orthonormal designs
`gramMatrix X = 1` it reduces to `|S| - γ ∑_{g ∈ S} w_g'(|β̂_g^{LS}|)`. -/
theorem coro_special_cases_adaglasso_n1 {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) (h1 : ∀ g : Fin G, nGroup g = 1)
    (wMag wDeriv : Fin G → ℝ → ℝ) (γ : ℝ) (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → Fin G → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    let S := groupActiveSet βhat
    let k0 : ∀ g : Fin G, Fin (nGroup g) := fun g ↦ ⟨0, by rw [h1 g]; decide⟩
    groupPiMatrix (wFun y) βhat S = 0 ∧ groupShrinkMatrix X (wFun y) βhat S = 0 ∧
      S.card = (groupActiveVars βhat).card ∧
      adaGroupLassoDofEst X wMag wDeriv γ y = (S.card : ℝ) - γ * ∑ g : S,
        Real.sign (βhat ⟨g.1, k0 g.1⟩) * Real.sign (βLS ⟨g.1, k0 g.1⟩) *
          wDeriv g.1 |βLS ⟨g.1, k0 g.1⟩| *
          (gramMatrix (groupActiveDesign X S))⁻¹ ⟨g, k0 g.1⟩ ⟨g, k0 g.1⟩ ∧
      (0 ≤ γ → (∀ g r, 0 ≤ r → 0 ≤ wMag g r) → gramMatrix X = 1 →
        adaGroupLassoDofEst X wMag wDeriv γ y =
          (S.card : ℝ) - γ * ∑ g ∈ S, wDeriv g |βLS ⟨g, k0 g⟩|) := by
  intro wFun βLS βhat S k0
  obtain ⟨hPi, hB⟩ := active_groupShrinkMatrix_eq_zero_of_n1 (X := X) h1 (wFun y) βhat S
  have hS_vars : S.card = (groupActiveVars βhat).card := by
    have heq : groupActiveVars βhat = S.image (fun g ↦ (⟨g, k0 g⟩ : GroupIdx nGroup)) := by
      ext ⟨g, k⟩; simp only [S, mem_groupActiveVars_iff, Finset.mem_image, mem_groupActiveSet_iff]
      have hsub : Subsingleton (Fin (nGroup g)) := ⟨fun a b ↦
        Fin.ext (by have ha := a.isLt; have hb := b.isLt; have := h1 g; omega)⟩
      refine ⟨fun hne ↦ ⟨g, fun h0 ↦ hne ?_, Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))⟩,
        ?_⟩
      · simpa only [groupSlice_apply, Pi.zero_apply] using congrFun h0 k
      · rintro ⟨g', hg', heq⟩
        have hg'' : g' = g := congrArg Sigma.fst heq; subst hg''
        have hk : k = k0 g' := Fin.ext (by have := h1 g'; omega)
        subst hk; exact fun h0 ↦ hg' (funext fun k' ↦ by
          have hk' : k' = k0 g' := Fin.ext (by have := h1 g'; omega)
          rw [hk', groupSlice_apply, h0]; rfl)
    rw [heq, Finset.card_image_of_injective _ fun g₁ g₂ h ↦ congrArg Sigma.fst h]
  let X_S := groupActiveDesign X S
  have hG_unit : IsUnit (gramMatrix X_S).det := isUnit_det_gramMatrix_groupActiveDesign hX S
  have hG_inv_symm : ((gramMatrix X_S)⁻¹)ᵀ = (gramMatrix X_S)⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_gramMatrix_groupActiveDesign hX S).inv.isHermitian
  have hhat_tr : (groupHatMatrix X S).trace = (S.card : ℝ) := by
    rw [groupHatMatrix_def, Matrix.trace_mul_comm (X_S * (gramMatrix X_S)⁻¹) X_Sᵀ,
      ← Matrix.mul_assoc, ← gramMatrix_def, Matrix.mul_nonsing_inv _ hG_unit, Matrix.trace_one,
      Fintype.card_sigma]
    simp [h1]
  have hadapt_tr : (groupAdaptMatrix X wDeriv βhat βLS S).trace =
      ((gramMatrix X_S)⁻¹ * groupPhiMatrix wDeriv βhat βLS S).trace := by
    rw [groupAdaptMatrix_def]
    calc ((X_S * (gramMatrix X_S)⁻¹) * groupPhiMatrix wDeriv βhat βLS S *
            (X_S * (gramMatrix X_S)⁻¹)ᵀ).trace
        = ((X_S * (gramMatrix X_S)⁻¹)ᵀ * (X_S * (gramMatrix X_S)⁻¹) *
            groupPhiMatrix wDeriv βhat βLS S).trace := by
          rw [Matrix.trace_mul_comm _ (X_S * (gramMatrix X_S)⁻¹)ᵀ, ← Matrix.mul_assoc]
      _ = ((gramMatrix X_S)⁻¹ * groupPhiMatrix wDeriv βhat βLS S).trace := by
          simp only [Matrix.transpose_mul, hG_inv_symm, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc X_Sᵀ X_S, ← gramMatrix_def,
            ← Matrix.mul_assoc ((gramMatrix X_S)⁻¹) (gramMatrix X_S),
            Matrix.nonsing_inv_mul _ hG_unit, Matrix.one_mul]
  have hnorm_k0 (v : GroupIdx nGroup → ℝ) (g : Fin G) :
      vecNorm (groupSlice v g) = |v ⟨g, k0 g⟩| := by
    let eFin : Fin (nGroup g) ≃ Fin 1 := finCongr (h1 g)
    have heq : vecNorm (groupSlice v g) = vecNorm (groupSlice v g ∘ eFin.symm) :=
      (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp (by
        rw [vecNorm_sq, vecNorm_sq]; exact (eFin.symm.sum_comp _).symm)
    rw [heq, vecNorm_fin_one, Function.comp_apply, groupSlice_apply]
    have hidx : eFin.symm 0 = k0 g := Fin.ext rfl
    rw [hidx]
  have hdof_gen : adaGroupLassoDofEst X wMag wDeriv γ y = (S.card : ℝ) - γ * ∑ g : S,
      Real.sign (βhat ⟨g.1, k0 g.1⟩) * Real.sign (βLS ⟨g.1, k0 g.1⟩) *
        wDeriv g.1 |βLS ⟨g.1, k0 g.1⟩| *
        (gramMatrix X_S)⁻¹ ⟨g, k0 g.1⟩ ⟨g, k0 g.1⟩ := by
    rw [adaGroupLassoDofEst_def]; dsimp only
    rw [hB, smul_zero, add_zero, inv_one, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      hhat_tr, hadapt_tr]
    congr 1; congr 1; rw [Matrix.trace, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hsum1 : ∀ (f : Fin (nGroup g.1) → ℝ),
        (∑ k : Fin (nGroup g.1), f k) = f (k0 g.1) := fun f ↦
      Finset.sum_eq_single (k0 g.1) (fun k _ hk ↦ absurd (by have := h1 g.1; omega) hk)
        (fun hm ↦ absurd (Finset.mem_univ _) hm)
    rw [hsum1, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single g]
    · rw [hsum1, groupPhiMatrix_apply_same, groupPhiBlock_apply, groupSlice_apply, groupSlice_apply,
        hnorm_k0 βhat g.1, hnorm_k0 βLS g.1]
      calc (gramMatrix X_S)⁻¹ ⟨g, k0 g.1⟩ ⟨g, k0 g.1⟩ *
            (wDeriv g.1 |βLS ⟨g.1, k0 g.1⟩| / (|βhat ⟨g.1, k0 g.1⟩| * |βLS ⟨g.1, k0 g.1⟩|) *
              (βhat ⟨g.1, k0 g.1⟩ * βLS ⟨g.1, k0 g.1⟩))
          = (βhat ⟨g.1, k0 g.1⟩ * βLS ⟨g.1, k0 g.1⟩ /
              (|βhat ⟨g.1, k0 g.1⟩| * |βLS ⟨g.1, k0 g.1⟩|)) *
            wDeriv g.1 |βLS ⟨g.1, k0 g.1⟩| * (gramMatrix X_S)⁻¹ ⟨g, k0 g.1⟩ ⟨g, k0 g.1⟩ := by ring
        _ = Real.sign (βhat ⟨g.1, k0 g.1⟩) * Real.sign (βLS ⟨g.1, k0 g.1⟩) *
            wDeriv g.1 |βLS ⟨g.1, k0 g.1⟩| * (gramMatrix X_S)⁻¹ ⟨g, k0 g.1⟩ ⟨g, k0 g.1⟩ := by
          rw [div_abs_mul_self_eq_sign]
    · exact fun g' _ hg' ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [groupPhiMatrix_def, Matrix.blockDiagonal'_apply, hg', mul_zero]
    · exact fun hg ↦ absurd (Finset.mem_univ g) hg
  refine ⟨hPi, hB, hS_vars, hdof_gen, fun hγ hw hortho ↦ ?_⟩
  rw [hdof_gen]
  have hX_S : gramMatrix X_S = 1 := gramMatrix_groupActiveDesign_of_orthonormal hortho S
  have hcol : ∀ g : S, Real.sign (βhat ⟨g.1, k0 g.1⟩) * Real.sign (βLS ⟨g.1, k0 g.1⟩) = 1 :=
    fun g ↦ by
      have hne_hat : βhat ⟨g.1, k0 g.1⟩ ≠ 0 := fun h0 ↦
        mem_groupActiveSet_iff.mp g.2 (funext fun k ↦ by
          have hk : k = k0 g.1 := by have := h1 g.1; omega
          rw [hk, groupSlice_apply, h0]; rfl)
      have hLS_eq : βLS ⟨g.1, k0 g.1⟩ = (Xᵀ *ᵥ y) ⟨g.1, k0 g.1⟩ := by
        rw [show βLS = (gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ y) from multipleOlsEstimate_def X y,
          hortho, inv_one, Matrix.one_mulVec]
      have hXtX : (Xᵀ *ᵥ (X *ᵥ βhat)) ⟨g.1, k0 g.1⟩ = βhat ⟨g.1, k0 g.1⟩ := by
        rw [Matrix.mulVec_mulVec, ← gramMatrix_def, hortho, Matrix.one_mulVec]
      have hw_nn : ∀ g', 0 ≤ wFun y g' := fun g' ↦ hw g' _ (vecNorm_nonneg _)
      have hkkt := (isGroupLassoKKT_iff X y γ (wFun y) βhat).mp
        ((eq_groupLassoEst_iff_kkt (y := y) hX hγ hw_nn βhat).mp
          (adaGroupLassoEst_apply X wFun γ y))
      have hact := congrFun (hkkt.1 g.1 (mem_groupActiveSet_iff.mp g.2)) (k0 g.1)
      rw [groupSlice_apply, Pi.smul_apply, smul_eq_mul, groupSlice_apply,
        Matrix.mulVec_sub, Pi.sub_apply, hXtX, ← hLS_eq, sub_eq_iff_eq_add] at hact
      have hc_pos : 0 < 1 + γ * wFun y g.1 / vecNorm (groupSlice βhat g.1) := by
        have := div_nonneg (mul_nonneg hγ (hw_nn g.1)) (vecNorm_nonneg (groupSlice βhat g.1))
        linarith
      have hls_eq : βLS ⟨g.1, k0 g.1⟩ =
          (1 + γ * wFun y g.1 / vecNorm (groupSlice βhat g.1)) * βhat ⟨g.1, k0 g.1⟩ := by
        rw [hact]; ring
      rw [hls_eq]
      rcases lt_or_gt_of_ne hne_hat with hn | hp
      · rw [Real.sign_of_neg hn, Real.sign_of_neg (mul_neg_of_pos_of_neg hc_pos hn)]; norm_num
      · rw [Real.sign_of_pos hp, Real.sign_of_pos (mul_pos hc_pos hp)]; norm_num
  congr 1; congr 1
  rw [← Finset.attach_eq_univ, ← Finset.sum_attach S fun g ↦ wDeriv g |βLS ⟨g, k0 g⟩|]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [hcol g, one_mul, hX_S, inv_one, Matrix.one_apply_eq, mul_one]

/-- **Corollary 15 (Constant-Weight Reduction to Group Lasso)**
(`\label{coro:special_cases_adaglasso}`, `secs/6_appendix_B.tex:186-196`): when the weight
functions are constant in the response (`wMag g r = w₀ g` and `wDeriv g r = 0`), `groupPhiMatrix`
and `groupAdaptMatrix` vanish identically and `adaGroupLassoEst`, `adaGroupLassoFitted`, and
`adaGroupLassoDofEst` equal their fixed-weight Group Lasso counterparts. -/
theorem coro_special_cases_adaglasso_const_weights {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (wMag wDeriv : Fin G → ℝ → ℝ) (w₀ : Fin G → ℝ)
    (hw_const : ∀ g r, wMag g r = w₀ g) (hw_deriv : ∀ g r, wDeriv g r = 0)
    (γ : ℝ) (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → Fin G → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    let S := groupActiveSet βhat
    wFun = (fun _ ↦ w₀) ∧ βhat = groupLassoEst X y γ w₀ ∧
      adaGroupLassoFitted X wFun γ y = groupLassoFitted X y γ w₀ ∧
      groupPhiMatrix wDeriv βhat βLS S = 0 ∧
      groupAdaptMatrix X wDeriv βhat βLS S = 0 ∧
      adaGroupLassoDofEst X wMag wDeriv γ y = groupLassoDofEst X γ w₀ y := by
  intro wFun βLS βhat S
  have hwFun : wFun = fun _ ↦ w₀ := funext fun z ↦ funext fun g ↦ hw_const g _
  have hw_y : (fun g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X y) g))) = w₀ :=
    funext fun g ↦ hw_const g _
  have hβ : βhat = groupLassoEst X y γ w₀ := by
    dsimp [βhat]; rw [adaGroupLassoEst_apply, hwFun]
  have hfit : adaGroupLassoFitted X wFun γ y = groupLassoFitted X y γ w₀ := by
    rw [adaGroupLassoFitted_apply, groupLassoFitted_def, hwFun]
  have hPhi0 : groupPhiMatrix wDeriv βhat βLS S = 0 := by
    ext ⟨g₁, k₁⟩ ⟨g₂, k₂⟩; by_cases hgg : g₁ = g₂
    · subst hgg; rw [groupPhiMatrix_apply_same, groupPhiBlock_apply, hw_deriv]; simp
    · simp [groupPhiMatrix_def, Matrix.blockDiagonal'_apply, hgg]
  have hC0 : groupAdaptMatrix X wDeriv βhat βLS S = 0 := by
    rw [groupAdaptMatrix_def, hPhi0, Matrix.mul_zero, Matrix.zero_mul]
  have hdof : adaGroupLassoDofEst X wMag wDeriv γ y = groupLassoDofEst X γ w₀ y := by
    rw [adaGroupLassoDofEst_def, groupLassoDofEst_apply]; dsimp only
    rw [hw_y]
    change (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X w₀ βhat S)⁻¹ *
      (groupHatMatrix X S - γ • groupAdaptMatrix X wDeriv βhat βLS S)).trace = _
    rw [hC0, smul_zero, sub_zero]; dsimp only [S]; rw [hβ]
  exact ⟨hwFun, hβ, hfit, hPhi0, hC0, hdof⟩

/-- **Corollary 15 (Combined Reduction to Standard Lasso Active-Set Size)**
(`\label{coro:special_cases_adaglasso}`, `secs/6_appendix_B.tex:186-196`): when both
`∀ g, nGroup g = 1` and the weights are constant (`wMag g r = w₀ g`, `wDeriv g r = 0`) under full
column rank, `adaGroupLassoDofEst` reduces to `|S| = |𝒜_p|`. -/
theorem coro_special_cases_adaglasso_const_n1 {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) (h1 : ∀ g : Fin G, nGroup g = 1)
    (wMag wDeriv : Fin G → ℝ → ℝ) (w₀ : Fin G → ℝ)
    (hw_const : ∀ g r, wMag g r = w₀ g) (hw_deriv : ∀ g r, wDeriv g r = 0)
    (γ : ℝ) (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → Fin G → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βhat := adaGroupLassoEst X wFun γ y; let S := groupActiveSet βhat
    adaGroupLassoDofEst X wMag wDeriv γ y = (S.card : ℝ) ∧
      adaGroupLassoDofEst X wMag wDeriv γ y = ((groupActiveVars βhat).card : ℝ) := by
  intro wFun βhat S
  obtain ⟨_, hβ, _, _, _, hdof⟩ :=
    coro_special_cases_adaglasso_const_weights wMag wDeriv w₀ hw_const hw_deriv γ y
  obtain ⟨_, _, hg1, hg2⟩ := coro_group1 y γ w₀ hX h1
  refine ⟨hdof.trans (by simpa only [← hβ] using hg1), hdof.trans (by simpa only [← hβ] using hg2)⟩

end Corollary15

/-! ### 2. Section 1 Model Selection (`eq:BIC`): Nonnegativity and AIC/BIC Bridges -/

section InformationCriteria

variable {n p G : ℕ} {nGroup : Fin G → ℕ}

/-- Nonnegativity of `groupLassoDofEst` under full column rank, `0 ≤ γ`, and `0 ≤ w`. -/
theorem groupLassoDofEst_nonneg {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (y : Fin n → ℝ)
    {γ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g) :
    0 ≤ groupLassoDofEst X γ w y :=
  le_trans (Nat.cast_nonneg _) (coro_bounds_df_glasso y hX hγ hw).1

/-- Nonnegativity of `adaLassoDofEst` under full column rank, `0 ≤ γ`, sign concordance, and
nonpositive active weight derivatives `wDeriv j |βLS_j| ≤ 0`. -/
theorem adaLassoDofEst_nonneg_of_decreasing {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (wMag wDeriv : Fin p → ℝ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (y : Fin n → ℝ)
    (hsign : ∀ j ∈ adaLassoActiveSet (adaLassoAdaptiveEst X
        (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y),
      0 ≤ Real.sign (adaLassoAdaptiveEst X
          (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y j) *
        Real.sign (multipleOlsEstimate X y j))
    (hw_deriv : ∀ j ∈ adaLassoActiveSet (adaLassoAdaptiveEst X
        (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y),
      wDeriv j |multipleOlsEstimate X y j| ≤ 0) :
    0 ≤ adaLassoDofEst X wMag wDeriv γ y := by
  rw [adaLassoDofEst_apply]
  have hsum_nonpos : ∑ j : adaLassoActiveSet (adaLassoAdaptiveEst X
        (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y),
      Real.sign (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y j.1) *
        Real.sign (multipleOlsEstimate X y j.1) *
        wDeriv j.1 |multipleOlsEstimate X y j.1| *
        (gramMatrix (activeDesignSubmatrix X (adaLassoActiveSet
          (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y))))⁻¹
          (activeOrderIso _ j) (activeOrderIso _ j) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg ?_
      (inv_gramMatrix_diag_pos (injective_activeDesignSubmatrix hX _) _).le
    exact mul_nonpos_of_nonneg_of_nonpos (hsign j.1 j.2) (hw_deriv j.1 j.2)
  linarith [Nat.cast_nonneg (α := ℝ) (adaLassoActiveSet
    (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y)).card,
    mul_nonpos_of_nonneg_of_nonpos hγ hsum_nonpos]

/-- **Section 1 `\label{eq:BIC}` (Adaptive Lasso AIC/BIC Difference)**: exact penalty difference
between `gaussianLinearBIC` and `gaussianLinearAIC` using `adaLassoAdaptiveFitted` and
`adaLassoDofEst`. -/
theorem gaussianLinearBIC_sub_AIC_adaLasso (σ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (wMag wDeriv : Fin p → ℝ → ℝ) (γ : ℝ) (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → Fin p → ℝ := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    let yHat := adaLassoAdaptiveFitted X wFun γ y
    let dfHat := adaLassoDofEst X wMag wDeriv γ y
    gaussianLinearBIC σ y yHat dfHat - gaussianLinearAIC σ y yHat dfHat =
      ((Real.log (n : ℝ) - 2) / (n : ℝ)) * dfHat := by
  simpa only [Fintype.card_fin] using gaussianLinearBIC_sub_gaussianLinearAIC σ y _ _

/-- **Section 1 `\label{eq:BIC}` (Adaptive Lasso `AIC ≤ BIC`)**: for sample sizes `exp 2 ≤ n`,
sign concordance, and nonpositive active weight derivatives, `gaussianLinearAIC ≤ gaussianLinearBIC`
holds for Adaptive Lasso. -/
theorem gaussianLinearAIC_le_BIC_adaLasso (σ : ℝ) {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (wMag wDeriv : Fin p → ℝ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (y : Fin n → ℝ) (hn : Real.exp 2 ≤ (n : ℝ))
    (hsign : ∀ j ∈ adaLassoActiveSet (adaLassoAdaptiveEst X
        (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y),
      0 ≤ Real.sign (adaLassoAdaptiveEst X
          (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y j) *
        Real.sign (multipleOlsEstimate X y j))
    (hw_deriv : ∀ j ∈ adaLassoActiveSet (adaLassoAdaptiveEst X
        (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y),
      wDeriv j |multipleOlsEstimate X y j| ≤ 0) :
    let wFun : (Fin n → ℝ) → Fin p → ℝ := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    let yHat := adaLassoAdaptiveFitted X wFun γ y
    let dfHat := adaLassoDofEst X wMag wDeriv γ y
    gaussianLinearAIC σ y yHat dfHat ≤ gaussianLinearBIC σ y yHat dfHat :=
  gaussianLinearAIC_le_gaussianLinearBIC σ y _
    (by simpa only [Fintype.card_fin] using hn)
    (adaLassoDofEst_nonneg_of_decreasing hX wMag wDeriv hγ y hsign hw_deriv)

/-- **Section 1 `\label{eq:BIC}` (Group Lasso AIC/BIC Difference)**: exact penalty difference
between `gaussianLinearBIC` and `gaussianLinearAIC` using `groupLassoFitted` and
`groupLassoDofEst`. -/
theorem gaussianLinearBIC_sub_AIC_groupLasso (σ : ℝ) (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (γ : ℝ) (w : Fin G → ℝ) (y : Fin n → ℝ) :
    let yHat := groupLassoFitted X y γ w
    let dfHat := groupLassoDofEst X γ w y
    gaussianLinearBIC σ y yHat dfHat - gaussianLinearAIC σ y yHat dfHat =
      ((Real.log (n : ℝ) - 2) / (n : ℝ)) * dfHat := by
  simpa only [Fintype.card_fin] using gaussianLinearBIC_sub_gaussianLinearAIC σ y _ _

/-- **Section 1 `\label{eq:BIC}` (Group Lasso `AIC ≤ BIC`)**: for sample sizes `exp 2 ≤ n`,
full-column-rank `X`, `0 ≤ γ`, and `0 ≤ w`, `gaussianLinearAIC ≤ gaussianLinearBIC` holds
unconditionally for Group Lasso via `groupLassoDofEst_nonneg`. -/
theorem gaussianLinearAIC_le_BIC_groupLasso (σ : ℝ) {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) {γ : ℝ} (hγ : 0 ≤ γ) {w : Fin G → ℝ} (hw : ∀ g, 0 ≤ w g)
    (y : Fin n → ℝ) (hn : Real.exp 2 ≤ (n : ℝ)) :
    let yHat := groupLassoFitted X y γ w
    let dfHat := groupLassoDofEst X γ w y
    gaussianLinearAIC σ y yHat dfHat ≤ gaussianLinearBIC σ y yHat dfHat :=
  gaussianLinearAIC_le_gaussianLinearBIC σ y _ (by simpa only [Fintype.card_fin] using hn)
    (groupLassoDofEst_nonneg y hX hγ hw)

/-- **Section 1 `\label{eq:BIC}` (Adaptive Group Lasso AIC/BIC Difference)**: exact penalty
difference between `gaussianLinearBIC` and `gaussianLinearAIC` using `adaGroupLassoFitted` and
`adaGroupLassoDofEst`. -/
theorem gaussianLinearBIC_sub_AIC_adaGroupLasso (σ : ℝ)
    (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (wMag wDeriv : Fin G → ℝ → ℝ) (γ : ℝ)
    (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → Fin G → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let yHat := adaGroupLassoFitted X wFun γ y
    let dfHat := adaGroupLassoDofEst X wMag wDeriv γ y
    gaussianLinearBIC σ y yHat dfHat - gaussianLinearAIC σ y yHat dfHat =
      ((Real.log (n : ℝ) - 2) / (n : ℝ)) * dfHat := by
  simpa only [Fintype.card_fin] using gaussianLinearBIC_sub_gaussianLinearAIC σ y _ _

/-- **Section 1 `\label{eq:BIC}` (Adaptive Group Lasso `AIC ≤ BIC`, Orthonormal Design)**: under
`gramMatrix X = 1`, `0 ≤ γ`, `0 ≤ wMag`, nonpositive active weight derivatives, and `exp 2 ≤ n`,
`gaussianLinearAIC ≤ gaussianLinearBIC` holds automatically via `groupLassoDofEst_nonneg` and
`coro_bounds_df_adaglasso_ortho`. -/
theorem gaussianLinearAIC_le_BIC_adaGroupLasso_ortho (σ : ℝ)
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hortho : gramMatrix X = 1)
    (wMag wDeriv : Fin G → ℝ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (hw : ∀ g r, 0 ≤ r → 0 ≤ wMag g r)
    (y : Fin n → ℝ) (hn : Real.exp 2 ≤ (n : ℝ))
    (hw_deriv : ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y),
      wDeriv g (vecNorm (groupSlice (multipleOlsEstimate X y) g)) ≤ 0) :
    let wFun : (Fin n → ℝ) → Fin G → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let yHat := adaGroupLassoFitted X wFun γ y
    let dfHat := adaGroupLassoDofEst X wMag wDeriv γ y
    gaussianLinearAIC σ y yHat dfHat ≤ gaussianLinearBIC σ y yHat dfHat := by
  refine gaussianLinearAIC_le_gaussianLinearBIC σ y _
    (by simpa only [Fintype.card_fin] using hn) ?_
  have hX := injective_of_gramMatrix_eq_one_ag hortho
  have hgl := groupLassoDofEst_nonneg y hX hγ
    (fun g ↦ hw g _ (vecNorm_nonneg (groupSlice (multipleOlsEstimate X y) g)))
  exact hgl.trans (coro_bounds_df_adaglasso_ortho hortho wMag wDeriv hγ hw y hw_deriv)

/-- **Section 1 `\label{eq:BIC}` (Adaptive Group Lasso `AIC ≤ BIC`, General Nonnegative
Estimate)**: whenever `0 ≤ adaGroupLassoDofEst X wMag wDeriv γ y` and `exp 2 ≤ n`,
`gaussianLinearAIC ≤ gaussianLinearBIC`. -/
theorem gaussianLinearAIC_le_BIC_adaGroupLasso (σ : ℝ)
    (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (wMag wDeriv : Fin G → ℝ → ℝ) (γ : ℝ) (y : Fin n → ℝ)
    (hn : Real.exp 2 ≤ (n : ℝ)) (hdf : 0 ≤ adaGroupLassoDofEst X wMag wDeriv γ y) :
    let wFun : (Fin n → ℝ) → Fin G → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let yHat := adaGroupLassoFitted X wFun γ y
    let dfHat := adaGroupLassoDofEst X wMag wDeriv γ y
    gaussianLinearAIC σ y yHat dfHat ≤ gaussianLinearBIC σ y yHat dfHat :=
  gaussianLinearAIC_le_gaussianLinearBIC σ y _ (by simpa only [Fintype.card_fin] using hn) hdf

end InformationCriteria

end Papers.arxiv_2511_21595
