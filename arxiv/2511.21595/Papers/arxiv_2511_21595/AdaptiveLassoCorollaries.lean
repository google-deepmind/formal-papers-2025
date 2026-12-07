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
public import Papers.arxiv_2511_21595.Defs
public import Papers.arxiv_2511_21595.GroupPenalty
public import Papers.arxiv_2511_21595.TechnicalLemmas

import PaperLib.Probability.SteinMethod.MultivariateNormal
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Lipschitz
import Papers.arxiv_2511_21595.AdaptiveLasso

/-!
# Adaptive Lasso Corollaries: Reciprocal Weights, Path Slopes, and Exponential Weights

Formalization of Corollaries 1--3 (`secs/2_theory.tex`, `secs/5_appendix_A.tex`) and Appendix B
Corollaries 9--10 (`secs/6_appendix_B.tex`) of Mauro Bernardi, Antonio Canale, and Marco
Stefanucci, *"Degrees of Freedom in Penalized Regression: Model Selection with Adaptive
Penalties"*, `arXiv:2511.21595v3`, proved under standard Lean axioms.

## Main declarations

- `coro_df_adalasso_ortho_fderiv`, `coro_df_adalasso_nonortho_fderiv`,
  `coro_df_adalasso_ortho_unbiased`, `coro_df_adalasso_nonortho_unbiased`: Corollaries 1--2 for
  reciprocal OLS magnitude weights $w_j = 1 / |\hat{\beta}_j^{\mathsf{LS}}|$.
- `adaLassoSlope`, `adaLassoActiveSet_and_sign_const_on_Ioo`, `coro_linearincreasing_pointwise`,
  `coro_linearincreasing`, `coro_linearincreasing_nonvacuity`,
  `coro_linearincreasing_slope_strict_anti`: Corollary 3 interval constancy of active set and
  signs, piecewise-linear representation, strict slope positivity, non-vacuity witness, and
  path-connected strict slope decrease (counterexamples live in
  `Papers.«arxiv-2511.21595».AdaptiveLassoCounterexamples`).
- `coro_df_adalasso_ortho_exp_fderiv`, `coro_df_adalasso_ortho_exp_unbiased`,
  `coro_df_adalasso_nonortho_exp_fderiv`, `coro_df_adalasso_nonortho_exp_unbiased`: Corollaries
  9--10 for exponential OLS magnitude weights $w_j = \exp(-\alpha |\hat{\beta}_j^{\mathsf{LS}}|)$.

## Source correspondence

- `\label{th:df_adalasso_ortho}`, `\label{th:df_adalasso_nonortho}` (`secs/2_theory.tex:45-61`,
  `secs/5_appendix_A.tex:75-133`): `coro_df_adalasso_ortho_fderiv`,
  `coro_df_adalasso_ortho_unbiased`, `coro_df_adalasso_nonortho_fderiv`,
  `coro_df_adalasso_nonortho_unbiased`.
- `\label{coro:linearincreasing}` (`secs/2_theory.tex:67-71`, `secs/5_appendix_A.tex:117-132`):
  `adaLassoSlope`, `adaLassoActiveSet_and_sign_const_on_Ioo`, `coro_linearincreasing_pointwise`,
  `coro_linearincreasing`, `coro_linearincreasing_nonvacuity`,
  `coro_linearincreasing_slope_strict_anti` (with counterexamples in
  `Papers.«arxiv-2511.21595».AdaptiveLassoCounterexamples`).
- `\label{coro:df_adalasso_ortho_exp}`, `\label{coro:df_adalasso_nonortho_exp}`
  (`secs/6_appendix_B.tex:7-53`): `coro_df_adalasso_ortho_exp_fderiv`,
  `coro_df_adalasso_ortho_exp_unbiased`, `coro_df_adalasso_nonortho_exp_fderiv`,
  `coro_df_adalasso_nonortho_exp_unbiased`.

## Formalization notes

See `Papers/arxiv-2511.21595/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2511.21595/AdaptiveLassoCounterexamples.lean` for Corollary 3
(`secs/2_theory.tex:67-71`, `secs/5_appendix_A.tex:125,127-129`).
-/

public section

namespace Papers.arxiv_2511_21595

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

section Corollaries1And2
variable {n p : ℕ}

private theorem sign_mul_sign_eq_one_of_nonneg {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 0 ≤ Real.sign a * Real.sign b) : Real.sign a * Real.sign b = 1 := by
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb]; norm_num
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb] at h; norm_num at h
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb] at h; norm_num at h
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb]; norm_num

private noncomputable def olsCoordCLM (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).comp
    (Matrix.toEuclideanLin (X * (gramMatrix X)⁻¹)ᵀ).toContinuousLinearMap

private theorem olsCoordCLM_apply (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p)
    (z : EuclideanSpace ℝ (Fin n)) : olsCoordCLM X j z = multipleOlsEstimate X z.ofLp j := by
  change ((X * (gramMatrix X)⁻¹)ᵀ *ᵥ z.ofLp) j = _
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, gramMatrix_transpose,
    ← Matrix.mulVec_mulVec, multipleOlsEstimate_def]

private theorem sum_orthonormal_active_eq {X : Matrix (Fin n) (Fin p) ℝ}
    (hortho : gramMatrix X = 1) (wFun : (Fin n → ℝ) → Fin p → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hw : ∀ z j, 0 ≤ wFun z j) (z : Fin n → ℝ) (f : Fin p → ℝ) :
    let A := adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ z)
    (∑ j : A, Real.sign (adaLassoAdaptiveEst X wFun γ z j.1) *
        Real.sign (multipleOlsEstimate X z j.1) * f j.1 *
        (gramMatrix (activeDesignSubmatrix X A))⁻¹
          (activeOrderIso A j) (activeOrderIso A j)) = ∑ j ∈ A, f j := by
  intro A; rw [← Finset.attach_eq_univ, ← Finset.sum_attach A f]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 ∈ adaLassoActiveSet (adaLassoEst X z γ (wFun z)) := by
    rw [mem_adaLassoActiveSet_iff, ← adaLassoAdaptiveEst_apply]
    exact mem_adaLassoActiveSet_iff.mp j.2
  have hs := adaLasso_orthonormal_sign_concordance hortho z hγ (hw z) hj
  rw [adaLassoAdaptiveEst_apply, hs.2.2.2,
    inv_gramMatrix_activeDesignSubmatrix_of_orthonormal hortho A, one_mul, mul_one]

private theorem hasDerivAt_one_div_pos {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / r ^ 2) r := by
  simpa [one_div, neg_div] using hasDerivAt_inv hr

private theorem sum_recip_nonortho_simpl {X : Matrix (Fin n) (Fin p) ℝ} (γ : ℝ)
    (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → Fin p → ℝ := fun z j ↦ 1 / |multipleOlsEstimate X z j|
    let βhat := adaLassoAdaptiveEst X wFun γ y; let βLS := multipleOlsEstimate X y
    let A := adaLassoActiveSet βhat
    adaLassoDofEst X (fun _ r ↦ 1 / r) (fun _ r ↦ -1 / r ^ 2) γ y =
      (A.card : ℝ) + γ * ∑ j : A, Real.sign (βhat j.1) * (Real.sign (βLS j.1) / (βLS j.1) ^ 2) *
        (gramMatrix (activeDesignSubmatrix X A))⁻¹ (activeOrderIso A j) (activeOrderIso A j) := by
  intro wFun βhat βLS A; rw [adaLassoDofEst_apply]
  have hsum : (∑ j : A, Real.sign (βhat j.1) * Real.sign (βLS j.1) * (-1 / |βLS j.1| ^ 2) *
      (gramMatrix (activeDesignSubmatrix X A))⁻¹ (activeOrderIso A j) (activeOrderIso A j)) =
      -∑ j : A, Real.sign (βhat j.1) * (Real.sign (βLS j.1) / (βLS j.1) ^ 2) *
      (gramMatrix (activeDesignSubmatrix X A))⁻¹ (activeOrderIso A j) (activeOrderIso A j) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [sq_abs]; ring
  change (A.card : ℝ) - γ * ∑ j : A, Real.sign (βhat j.1) * Real.sign (βLS j.1) *
      (-1 / |βLS j.1| ^ 2) *
      (gramMatrix (activeDesignSubmatrix X A))⁻¹ (activeOrderIso A j) (activeOrderIso A j) = _
  rw [hsum]; ring

/-- **Corollary 2 (`\label{th:df_adalasso_nonortho}`, pointwise Fréchet divergence)**:
for a full-column-rank design `X` and reciprocal OLS weights `w_j = 1 / |β̂_j^{LS}|`, at any
regular response `y` with nonzero OLS coordinates, `adaLassoAdaptiveFitted` is Fréchet
differentiable and its Stein divergence equals
`|A| + γ ∑_{j ∈ A} sgn(β̂_j) (sgn(β̂_j^{LS}) / (β̂_j^{LS})^2) [(X_Aᵀ X_A)⁻¹]_{π(j), π(j)}`. -/
theorem coro_df_adalasso_nonortho_fderiv {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {γ : ℝ} (hγ : 0 < γ) {y : Fin n → ℝ}
    (hLS : ∀ j : Fin p, multipleOlsEstimate X y j ≠ 0)
    (hreg : IsRegularAdaLasso X y γ (fun j ↦ 1 / |multipleOlsEstimate X y j|)) :
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ 1 / |multipleOlsEstimate X z j|
    let βhat := adaLassoAdaptiveEst X wFun γ y; let βLS := multipleOlsEstimate X y
    let A := adaLassoActiveSet βhat
    DifferentiableAt ℝ (adaLassoAdaptiveFitted X wFun γ) y ∧
      steinDivergence (fun z : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ z.ofLp)) (WithLp.toLp 2 y) =
        (A.card : ℝ) + γ * ∑ j : A,
          Real.sign (βhat j.1) * (Real.sign (βLS j.1) / (βLS j.1) ^ 2) *
            (gramMatrix (activeDesignSubmatrix X A))⁻¹
              (activeOrderIso A j) (activeOrderIso A j) := by
  obtain ⟨_, hdiff, hdiv⟩ := thm_df_adalasso_general_weights_fderiv hX hγ
    (wMag := fun _ r ↦ 1 / r) (wDeriv := fun _ r ↦ -1 / r ^ 2) (fun _ _ _ ↦ by positivity) hreg
    (fun j _ ↦ continuousAt_const.div (continuous_abs.continuousAt.comp
      (continuous_multipleOlsEstimate_coord X j).continuousAt) (abs_ne_zero.mpr (hLS j)))
    (fun j _ ↦ hLS j) (fun j _ ↦ hasDerivAt_one_div_pos (abs_ne_zero.mpr (hLS j)))
  exact ⟨hdiff, hdiv.trans (sum_recip_nonortho_simpl γ y)⟩

private theorem sum_recip_ortho_simpl {X : Matrix (Fin n) (Fin p) ℝ}
    (hortho : gramMatrix X = 1) {γ : ℝ} (hγ : 0 ≤ γ) (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → Fin p → ℝ := fun z j ↦ 1 / |multipleOlsEstimate X z j|
    let βhat := adaLassoAdaptiveEst X wFun γ y; let βLS := multipleOlsEstimate X y
    let A := adaLassoActiveSet βhat
    (A.card : ℝ) + γ * ∑ j : A, Real.sign (βhat j.1) * (Real.sign (βLS j.1) / (βLS j.1) ^ 2) *
        (gramMatrix (activeDesignSubmatrix X A))⁻¹ (activeOrderIso A j) (activeOrderIso A j) =
      (A.card : ℝ) + γ * ∑ j ∈ A, 1 / (βLS j) ^ 2 := by
  intro wFun βhat βLS A
  have hsum := sum_orthonormal_active_eq hortho wFun hγ (fun _ _ ↦ by positivity) y
    (fun j ↦ 1 / (βLS j) ^ 2)
  congr 2; rw [← hsum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Corollary 1 (`\label{th:df_adalasso_ortho}`, pointwise Fréchet divergence)**:
for an orthonormal design `gramMatrix X = 1` and reciprocal OLS weights
`w_j = 1 / |β̂_j^{LS}|`, at any regular response `y` with nonzero OLS coordinates,
`adaLassoAdaptiveFitted` is Fréchet differentiable and its Stein divergence equals
`|A| + γ ∑_{j ∈ A} 1 / (β̂_j^{LS})^2`. -/
theorem coro_df_adalasso_ortho_fderiv {X : Matrix (Fin n) (Fin p) ℝ}
    (hortho : gramMatrix X = 1) {γ : ℝ} (hγ : 0 < γ) {y : Fin n → ℝ}
    (hLS : ∀ j : Fin p, multipleOlsEstimate X y j ≠ 0)
    (hreg : IsRegularAdaLasso X y γ (fun j ↦ 1 / |multipleOlsEstimate X y j|)) :
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ 1 / |multipleOlsEstimate X z j|
    let A := adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y)
    DifferentiableAt ℝ (adaLassoAdaptiveFitted X wFun γ) y ∧
      steinDivergence (fun z : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ z.ofLp)) (WithLp.toLp 2 y) =
        (A.card : ℝ) + γ * ∑ j ∈ A, 1 / (multipleOlsEstimate X y j) ^ 2 := by
  obtain ⟨hdiff, hdiv⟩ := coro_df_adalasso_nonortho_fderiv
    (injective_mulVec_of_gramMatrix_eq_one hortho) hγ hLS hreg
  exact ⟨hdiff, hdiv.trans (sum_recip_ortho_simpl hortho hγ.le y)⟩

private def extendSubvec {p : ℕ} (S : Finset (Fin p)) (u : Fin S.card → ℝ) : Fin p → ℝ :=
  fun j ↦ if hj : j ∈ S then u (activeOrderIso S ⟨j, hj⟩) else 0

private theorem extendSubvec_of_mem {p : ℕ} {S : Finset (Fin p)} (u : Fin S.card → ℝ)
    {j : Fin p} (hj : j ∈ S) : extendSubvec S u j = u (activeOrderIso S ⟨j, hj⟩) := by
  simp [extendSubvec, hj]

private theorem extendSubvec_of_notMem {p : ℕ} {S : Finset (Fin p)} (u : Fin S.card → ℝ)
    {j : Fin p} (hj : j ∉ S) : extendSubvec S u j = 0 := by simp [extendSubvec, hj]

private theorem mulVec_extendSubvec (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p))
    (u : Fin S.card → ℝ) : X *ᵥ extendSubvec S u = activeDesignSubmatrix X S *ᵥ u := by
  rw [← activeDesignSubmatrix_mulVec_of_support X (A := S)
    (fun j hj ↦ extendSubvec_of_notMem u hj)]
  congr 1; ext i; rw [extendSubvec_of_mem u (S.orderIsoOfFin rfl i).2, activeOrderIso_apply]
  exact congrArg u ((S.orderIsoOfFin rfl).symm_apply_apply i)

private theorem vecNorm_extendSubvec_sub {p : ℕ} (S : Finset (Fin p)) (u v : Fin S.card → ℝ) :
    vecNorm (extendSubvec S u - extendSubvec S v) = vecNorm (u - v) := by
  refine (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp ?_
  rw [vecNorm_sq, vecNorm_sq]
  have hsupp : (∑ j : Fin p, (extendSubvec S u - extendSubvec S v) j ^ 2) =
      ∑ j ∈ S, (extendSubvec S u - extendSubvec S v) j ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ S) fun _ _ hj ↦ by
      simp [Pi.sub_apply, extendSubvec_of_notMem _ hj]).symm
  rw [hsupp, ← Finset.sum_attach S]; simp only [Finset.attach_eq_univ]
  rw [← (activeOrderIso S).toEquiv.sum_comp (fun i : Fin S.card ↦ (u - v) i ^ 2)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Pi.sub_apply, extendSubvec_of_mem _ j.2]

private theorem activeDesignSubmatrix_transpose_mulVec (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Finset (Fin p)) (i : Fin S.card) (r : Fin n → ℝ) :
    ((activeDesignSubmatrix X S)ᵀ *ᵥ r) i = (Xᵀ *ᵥ r) (S.orderIsoOfFin rfl i).1 := by
  simp [Matrix.mulVec, dotProduct, activeDesignSubmatrix_apply]

private theorem extendSubvec_adaLassoEst_eq_of_subset {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {z : Fin n → ℝ} {γ : ℝ} {w : Fin p → ℝ}
    (hγ : 0 ≤ γ) (hw : ∀ j, 0 ≤ w j) {S₀ S₁ : Finset (Fin p)} (hsub : S₀ ⊆ S₁)
    (hslack : ∀ j ∈ S₁, j ∉ S₀ →
      |(Xᵀ *ᵥ (z - activeDesignSubmatrix X S₀ *ᵥ
        adaLassoEst (activeDesignSubmatrix X S₀) z γ
          (fun i ↦ w (S₀.orderIsoOfFin rfl i).1))) j| ≤ γ * w j) :
    extendSubvec S₀
      (adaLassoEst (activeDesignSubmatrix X S₀) z γ (fun i ↦ w (S₀.orderIsoOfFin rfl i).1)) =
      extendSubvec S₁ (adaLassoEst (activeDesignSubmatrix X S₁) z γ
        (fun i ↦ w (S₁.orderIsoOfFin rfl i).1)) := by
  set u₀ := adaLassoEst (activeDesignSubmatrix X S₀) z γ (fun i ↦ w (S₀.orderIsoOfFin rfl i).1)
  set u₁ := adaLassoEst (activeDesignSubmatrix X S₁) z γ (fun i ↦ w (S₁.orderIsoOfFin rfl i).1)
  let v₁ : Fin S₁.card → ℝ := fun i₁ ↦ extendSubvec S₀ u₀ (S₁.orderIsoOfFin rfl i₁).1
  have hmul_v₁ : activeDesignSubmatrix X S₁ *ᵥ v₁ = activeDesignSubmatrix X S₀ *ᵥ u₀ := by
    rw [activeDesignSubmatrix_mulVec_of_support X (A := S₁)
      (fun j hj₁ ↦ extendSubvec_of_notMem u₀ fun h ↦ hj₁ (hsub h)), mulVec_extendSubvec]
  obtain ⟨hk_act, hk_in⟩ := (isAdaLassoKKT_iff (activeDesignSubmatrix X S₀) z γ _ u₀).mp
    ((eq_adaLassoEst_iff_kkt (y := z) (injective_activeDesignSubmatrix hX S₀) hγ
      (fun i ↦ hw _) u₀).mp rfl)
  have hv₁_kkt : IsAdaLassoKKT (activeDesignSubmatrix X S₁) z γ
      (fun i ↦ w (S₁.orderIsoOfFin rfl i).1) v₁ := by
    rw [isAdaLassoKKT_iff]; refine ⟨fun i₁ hi₁ ↦ ?_, fun i₁ hi₁ ↦ ?_⟩
    · let j := (S₁.orderIsoOfFin rfl i₁).1
      have hj₀ : j ∈ S₀ := by by_contra hn; exact hi₁ (extendSubvec_of_notMem u₀ hn)
      let i₀ := activeOrderIso S₀ ⟨j, hj₀⟩
      have hv_eq : v₁ i₁ = u₀ i₀ := extendSubvec_of_mem u₀ hj₀
      have hk := hk_act i₀ (hv_eq ▸ hi₁)
      rw [activeDesignSubmatrix_transpose_mulVec, orderIsoOfFin_activeOrderIso S₀ hj₀] at hk
      rw [hmul_v₁, activeDesignSubmatrix_transpose_mulVec, hv_eq]; exact hk
    · let j := (S₁.orderIsoOfFin rfl i₁).1; rw [hmul_v₁, activeDesignSubmatrix_transpose_mulVec]
      by_cases hj₀ : j ∈ S₀
      · let i₀ := activeOrderIso S₀ ⟨j, hj₀⟩
        have hu0 : u₀ i₀ = 0 := by rw [← extendSubvec_of_mem u₀ hj₀]; exact hi₁
        have hk := hk_in i₀ hu0
        rwa [activeDesignSubmatrix_transpose_mulVec, orderIsoOfFin_activeOrderIso S₀ hj₀] at hk
      · exact hslack j (S₁.orderIsoOfFin rfl i₁).2 hj₀
  have hv₁_eq : v₁ = u₁ := (eq_adaLassoEst_iff_kkt (y := z)
    (injective_activeDesignSubmatrix hX S₁) hγ (fun i ↦ hw _) v₁).mpr hv₁_kkt
  ext j; by_cases hj₁ : j ∈ S₁
  · rw [extendSubvec_of_mem u₁ hj₁, ← hv₁_eq]
    exact (congrArg (extendSubvec S₀ u₀) (orderIsoOfFin_activeOrderIso S₁ hj₁)).symm
  · rw [extendSubvec_of_notMem u₁ hj₁, extendSubvec_of_notMem u₀ fun h ↦ hj₁ (hsub h)]

private theorem extendSubvec_univ_adaLassoEst {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {z : Fin n → ℝ} {γ : ℝ} {w : Fin p → ℝ}
    (hγ : 0 ≤ γ) (hw : ∀ j, 0 ≤ w j) :
    extendSubvec Finset.univ (adaLassoEst (activeDesignSubmatrix X Finset.univ) z γ
      (fun i ↦ w (Finset.univ.orderIsoOfFin rfl i).1)) = adaLassoEst X z γ w := by
  set u := adaLassoEst (activeDesignSubmatrix X Finset.univ) z γ
    (fun i ↦ w (Finset.univ.orderIsoOfFin rfl i).1)
  obtain ⟨hk_act, hk_in⟩ :=
    (isAdaLassoKKT_iff (activeDesignSubmatrix X Finset.univ) z γ _ u).mp
      ((eq_adaLassoEst_iff_kkt (y := z) (injective_activeDesignSubmatrix hX Finset.univ) hγ
        (fun i ↦ hw _) u).mp rfl)
  refine (eq_adaLassoEst_iff_kkt (y := z) hX hγ hw _).mpr ((isAdaLassoKKT_iff X z γ w _).mpr
    ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩)
  · have hj_val := orderIsoOfFin_activeOrderIso Finset.univ (Finset.mem_univ j)
    have hu_eq := extendSubvec_of_mem u (Finset.mem_univ j)
    have hk := hk_act (activeOrderIso Finset.univ ⟨j, Finset.mem_univ j⟩) (hu_eq ▸ hj)
    rw [activeDesignSubmatrix_transpose_mulVec, ← mulVec_extendSubvec, hj_val] at hk
    rw [hk, ← hu_eq]
  · have hj_val := orderIsoOfFin_activeOrderIso Finset.univ (Finset.mem_univ j)
    have hu0 : u (activeOrderIso Finset.univ ⟨j, Finset.mem_univ j⟩) = 0 := by
      rw [← extendSubvec_of_mem u (Finset.mem_univ j)]; exact hj
    have hk := hk_in (activeOrderIso Finset.univ ⟨j, Finset.mem_univ j⟩) hu0
    rwa [activeDesignSubmatrix_transpose_mulVec, ← mulVec_extendSubvec, hj_val] at hk

private noncomputable def recipAdaLassoReg (X : Matrix (Fin n) (Fin p) ℝ) (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  let S : Finset (Fin p) := Finset.univ.filter (fun j ↦ multipleOlsEstimate X y.ofLp j ≠ 0)
  WithLp.toLp 2 (extendSubvec S (adaLassoEst (activeDesignSubmatrix X S) y.ofLp γ
    (fun i ↦ 1 / |multipleOlsEstimate X y.ofLp (S.orderIsoOfFin rfl i).1|)))

private theorem locallyLipschitz_recipAdaLassoReg {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {γ : ℝ} (hγ : 0 < γ) :
    LocallyLipschitz (recipAdaLassoReg X γ) := by
  intro y₀
  let S₀ : Finset (Fin p) := Finset.univ.filter (fun j ↦ multipleOlsEstimate X y₀.ofLp j ≠ 0)
  let c : Fin p → ℝ := fun j ↦ |olsCoordCLM X j y₀| / 2
  let B : Fin p → ℝ := fun j ↦ vecNorm (fun k ↦ X k j) * (‖y₀‖ + 1) + 1
  have hB_pos : ∀ j, 0 < B j := fun j ↦ by
    have hnn : 0 ≤ vecNorm (fun k ↦ X k j) * (‖y₀‖ + 1) :=
      mul_nonneg (vecNorm_nonneg _) (by positivity)
    linarith
  let V : Fin p → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦
    if j ∈ S₀ then {y | c j < |olsCoordCLM X j y|} else {y | |olsCoordCLM X j y| < γ / B j}
  have hV_mem : ∀ j : Fin p, V j ∈ 𝓝 y₀ := fun j ↦ by
    by_cases hj : j ∈ S₀
    · have hne : olsCoordCLM X j y₀ ≠ 0 := by
        rw [olsCoordCLM_apply]; exact (Finset.mem_filter.mp hj).2
      simpa [V, hj] using (isOpen_lt continuous_const
        (continuous_abs.comp (olsCoordCLM X j).continuous)).mem_nhds
        (half_lt_self (abs_pos.mpr hne))
    · have h0 : olsCoordCLM X j y₀ = 0 := by
        rw [olsCoordCLM_apply]
        by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      have hmem : y₀ ∈ {y | |olsCoordCLM X j y| < γ / B j} := by
        change |olsCoordCLM X j y₀| < γ / B j; rw [h0, abs_zero]; exact div_pos hγ (hB_pos j)
      simpa [V, hj] using (isOpen_lt (continuous_abs.comp (olsCoordCLM X j).continuous)
        continuous_const).mem_nhds hmem
  let T : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball y₀ 1 ∩ ⋂ j : Fin p, V j
  have hT_mem :=
    Filter.inter_mem (Metric.ball_mem_nhds y₀ zero_lt_one) (Filter.iInter_mem.mpr hV_mem)
  have hreg_eq : ∀ y ∈ T, recipAdaLassoReg X γ y =
      WithLp.toLp 2 (extendSubvec S₀ (adaLassoEst (activeDesignSubmatrix X S₀) y.ofLp γ
        (fun i ↦ 1 / |multipleOlsEstimate X y.ofLp (S₀.orderIsoOfFin rfl i).1|))) := by
    intro y ⟨hy_ball, hy_V⟩; dsimp only [recipAdaLassoReg]
    have hsub : S₀ ⊆ Finset.univ.filter (fun j ↦ multipleOlsEstimate X y.ofLp j ≠ 0) :=
      fun j hj₀ ↦ by
        have hjV := Set.mem_iInter.mp hy_V j
        simp only [V, hj₀, ↓reduceIte, Set.mem_ofPred_eq, olsCoordCLM_apply] at hjV
        have hc_nn : 0 ≤ c j := div_nonneg (abs_nonneg _) zero_le_two
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, fun h0 ↦ by rw [h0, abs_zero] at hjV; linarith⟩
    refine congrArg (WithLp.toLp 2) (extendSubvec_adaLassoEst_eq_of_subset hX hγ.le
      (w := fun j ↦ 1 / |multipleOlsEstimate X y.ofLp j|) (fun _ ↦ by positivity) hsub ?_).symm
    intro j hj₁ hj₀
    have hjV := Set.mem_iInter.mp hy_V j
    simp only [V, hj₀, ↓reduceIte, Set.mem_ofPred_eq, olsCoordCLM_apply] at hjV
    have hy_norm : ‖y‖ ≤ ‖y₀‖ + 1 := by
      have hd : ‖y - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
      exact ((by abel_nf : ‖y‖ = ‖y₀ + (y - y₀)‖).le.trans (norm_add_le _ _)).trans (by linarith)
    set w₀ : Fin S₀.card → ℝ :=
      fun i ↦ 1 / |multipleOlsEstimate X y.ofLp (S₀.orderIsoOfFin rfl i).1|
    set r := y.ofLp - activeDesignSubmatrix X S₀ *ᵥ adaLassoEst (activeDesignSubmatrix X S₀)
      y.ofLp γ w₀
    have hr_norm : vecNorm r ≤ ‖y‖ := by
      rw [show r = y.ofLp - adaLassoFitted (activeDesignSubmatrix X S₀) y.ofLp γ w₀ by
          rw [adaLassoFitted_def], ← vecNorm_apply y.ofLp]
      exact vecNorm_sub_adaLassoFitted_le y.ofLp (injective_activeDesignSubmatrix hX S₀) hγ.le
        fun _ ↦ by positivity
    have hcs : |(Xᵀ *ᵥ r) j| ≤ B j := by
      change |(fun k ↦ X k j) ⬝ᵥ r| ≤ B j
      have h1 := (abs_dotProduct_le_vecNorm_mul_vecNorm (fun k ↦ X k j) r).trans
        (mul_le_mul_of_nonneg_left (hr_norm.trans hy_norm) (vecNorm_nonneg _))
      dsimp [B]; linarith
    have hB_lt : B j < γ * (1 / |multipleOlsEstimate X y.ofLp j|) := by
      rw [mul_one_div, lt_div_iff₀ (abs_pos.mpr (Finset.mem_filter.mp hj₁).2), mul_comm]
      exact (lt_div_iff₀ (hB_pos j)).mp hjV
    exact hcs.trans hB_lt.le
  obtain ⟨C₀, hC₀_pos, hlip₀⟩ := exists_lipschitz_adaLassoEst
    (injective_activeDesignSubmatrix hX S₀)
  let K_i : Fin S₀.card → ℝ := fun i ↦
    let j := (S₀.orderIsoOfFin rfl i).1; ‖olsCoordCLM X j‖ / (c j) ^ 2
  let Ktot : ℝ := C₀ * (1 + γ * ∑ i : Fin S₀.card, K_i i)
  have hKtot_nn : 0 ≤ Ktot := mul_nonneg hC₀_pos.le (add_nonneg zero_le_one
    (mul_nonneg hγ.le (Finset.sum_nonneg fun i _ ↦ div_nonneg (norm_nonneg _) (sq_nonneg _))))
  refine ⟨NNReal.mk Ktot hKtot_nn, T, hT_mem,
    lipschitzOnWith_iff_dist_le_mul.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  rw [hreg_eq y₁ hy₁, hreg_eq y₂ hy₂, dist_eq_norm, ← WithLp.toLp_sub, ← vecNorm_apply,
    vecNorm_extendSubvec_sub]
  have hb := hlip₀ y₁.ofLp y₂.ofLp γ γ
    (fun i ↦ 1 / |multipleOlsEstimate X y₁.ofLp (S₀.orderIsoOfFin rfl i).1|)
    (fun i ↦ 1 / |multipleOlsEstimate X y₂.ofLp (S₀.orderIsoOfFin rfl i).1|)
    hγ.le hγ.le (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hyn : vecNorm (y₁.ofLp - y₂.ofLp) = dist y₁ y₂ := by
    rw [vecNorm_apply, WithLp.toLp_sub, ← dist_eq_norm]
  have hw_sum : (∑ i : Fin S₀.card,
      |γ * (1 / |multipleOlsEstimate X y₁.ofLp (S₀.orderIsoOfFin rfl i).1|) -
        γ * (1 / |multipleOlsEstimate X y₂.ofLp (S₀.orderIsoOfFin rfl i).1|)|) ≤
      (γ * ∑ i : Fin S₀.card, K_i i) * dist y₁ y₂ := by
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    let j := (S₀.orderIsoOfFin rfl i).1; have hj₀ : j ∈ S₀ := (S₀.orderIsoOfFin rfl i).2
    have hcj_pos : 0 < c j := half_pos (abs_pos.mpr (by
      rw [olsCoordCLM_apply]; exact (Finset.mem_filter.mp hj₀).2))
    have ha₁ : c j < |multipleOlsEstimate X y₁.ofLp j| := by
      rw [← olsCoordCLM_apply]; simpa [V, hj₀] using Set.mem_iInter.mp hy₁.2 j
    have ha₂ : c j < |multipleOlsEstimate X y₂.ofLp j| := by
      rw [← olsCoordCLM_apply]; simpa [V, hj₀] using Set.mem_iInter.mp hy₂.2 j
    set a₁ := |multipleOlsEstimate X y₁.ofLp j|; set a₂ := |multipleOlsEstimate X y₂.ofLp j|
    have ha₁_pos : 0 < a₁ := hcj_pos.trans ha₁; have ha₂_pos : 0 < a₂ := hcj_pos.trans ha₂
    have hrec : |1 / a₁ - 1 / a₂| ≤ K_i i * dist y₁ y₂ := by
      rw [div_sub_div 1 1 ha₁_pos.ne' ha₂_pos.ne', one_mul, mul_one, abs_div,
        abs_of_pos (mul_pos ha₁_pos ha₂_pos), abs_sub_comm a₂ a₁]
      have hnum : |a₁ - a₂| ≤ ‖olsCoordCLM X j‖ * dist y₁ y₂ := by
        have h1 : |a₁ - a₂| ≤ |(olsCoordCLM X j) (y₁ - y₂)| := by
          simpa [a₁, a₂, olsCoordCLM_apply, map_sub] using
            abs_abs_sub_abs_le_abs_sub (multipleOlsEstimate X y₁.ofLp j)
              (multipleOlsEstimate X y₂.ofLp j)
        have h2 : |(olsCoordCLM X j) (y₁ - y₂)| ≤ ‖olsCoordCLM X j‖ * dist y₁ y₂ := by
          rw [← Real.norm_eq_abs, dist_eq_norm]; exact (olsCoordCLM X j).le_opNorm (y₁ - y₂)
        exact h1.trans h2
      have hden : (c j) ^ 2 ≤ a₁ * a₂ := by nlinarith
      calc |a₁ - a₂| / (a₁ * a₂)
          ≤ |a₁ - a₂| / (c j) ^ 2 :=
            div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hcj_pos) hden
        _ ≤ (‖olsCoordCLM X j‖ * dist y₁ y₂) / (c j) ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = K_i i * dist y₁ y₂ := by dsimp [K_i, j]; ring
    rw [← mul_sub, abs_mul, abs_of_pos hγ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hrec hγ.le
  rw [hyn] at hb
  calc vecNorm (adaLassoEst (activeDesignSubmatrix X S₀) y₁.ofLp γ
        (fun i ↦ 1 / |multipleOlsEstimate X y₁.ofLp (S₀.orderIsoOfFin rfl i).1|) -
        adaLassoEst (activeDesignSubmatrix X S₀) y₂.ofLp γ
        (fun i ↦ 1 / |multipleOlsEstimate X y₂.ofLp (S₀.orderIsoOfFin rfl i).1|))
      ≤ C₀ * (dist y₁ y₂ + (γ * ∑ i : Fin S₀.card, K_i i) * dist y₁ y₂) :=
        hb.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀_pos.le)
    _ = (NNReal.mk Ktot hKtot_nn : ℝ) * dist y₁ y₂ := by
        change _ = Ktot * dist y₁ y₂; dsimp [Ktot]; ring

private theorem recipAdaLassoReg_fitted_le {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {γ : ℝ} (hγ : 0 < γ)
    (y : EuclideanSpace ℝ (Fin n)) : vecNorm (X *ᵥ (recipAdaLassoReg X γ y).ofLp) ≤ ‖y‖ := by
  have heq : (recipAdaLassoReg X γ y).ofLp = extendSubvec
      (Finset.univ.filter (fun j ↦ multipleOlsEstimate X y.ofLp j ≠ 0))
      (adaLassoEst (activeDesignSubmatrix X
        (Finset.univ.filter (fun j ↦ multipleOlsEstimate X y.ofLp j ≠ 0))) y.ofLp γ
        (fun i ↦ 1 / |multipleOlsEstimate X y.ofLp ((Finset.univ.filter
          (fun j ↦ multipleOlsEstimate X y.ofLp j ≠ 0)).orderIsoOfFin rfl i).1|)) := rfl
  rw [heq, mulVec_extendSubvec, ← adaLassoFitted_def]
  exact (vecNorm_adaLassoFitted_le y.ofLp (injective_activeDesignSubmatrix hX _) hγ.le
    fun _ ↦ by positivity).trans_eq (vecNorm_apply y.ofLp)

private theorem recip_active_sq_ae_bound {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (μ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ)
    {γ : ℝ} (hγ : 0 < γ) :
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ 1 / |multipleOlsEstimate X z j|
    let C_act : ℝ := ∑ j : Fin p, (vecNorm (fun k ↦ X k j) / γ) ^ 2
    ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      ∀ j ∈ adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y.ofLp),
        |(-1 : ℝ) / (|multipleOlsEstimate X y.ofLp j|) ^ 2| ≤ C_act * (1 + ‖y‖ ^ 2) := by
  intro wFun C_act
  filter_upwards [ae_multipleOlsEstimate_ne_zero hX μ hσ] with y _ j hj
  have hj_ne : adaLassoEst X y.ofLp γ (wFun y.ofLp) j ≠ 0 := by
    rw [← adaLassoAdaptiveEst_apply]; exact mem_adaLassoActiveSet_iff.mp hj
  obtain ⟨hkkt_act, _⟩ := (isAdaLassoKKT_iff X y.ofLp γ (wFun y.ofLp) _).mp
    ((eq_adaLassoEst_iff_kkt (y := y.ofLp) hX hγ.le (fun _ ↦ by positivity) _).mp rfl)
  have hk := congrArg abs (hkkt_act j hj_ne)
  have hsign_abs : |Real.sign (adaLassoEst X y.ofLp γ (wFun y.ofLp) j)| = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero _ hj_ne with hs | hs <;> simp [hs]
  rw [abs_mul, abs_mul, abs_of_pos hγ, hsign_abs, mul_one,
    abs_of_nonneg (by positivity : 0 ≤ wFun y.ofLp j)] at hk
  have hcs : |(Xᵀ *ᵥ (y.ofLp - X *ᵥ adaLassoEst X y.ofLp γ (wFun y.ofLp))) j| ≤
      vecNorm (fun k ↦ X k j) * ‖y‖ := by
    rw [← adaLassoFitted_def]
    change |(fun k ↦ X k j) ⬝ᵥ (y.ofLp - adaLassoFitted X y.ofLp γ (wFun y.ofLp))| ≤ _
    refine (abs_dotProduct_le_vecNorm_mul_vecNorm _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (vecNorm_nonneg _))
    rw [← vecNorm_apply y.ofLp]
    exact vecNorm_sub_adaLassoFitted_le y.ofLp hX hγ.le fun _ ↦ by positivity
  have hw_le : wFun y.ofLp j ≤ (vecNorm (fun k ↦ X k j) / γ) * ‖y‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ, mul_comm]; linarith
  have hsq_le : (wFun y.ofLp j) ^ 2 ≤ (vecNorm (fun k ↦ X k j) / γ) ^ 2 * ‖y‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hw_le 2
  have hlhs_eq : |(-1 : ℝ) / (|multipleOlsEstimate X y.ofLp j|) ^ 2| = (wFun y.ofLp j) ^ 2 := by
    dsimp [wFun]; rw [abs_div, abs_neg, abs_one, abs_of_nonneg (sq_nonneg _), div_pow, one_pow]
  have hj_C : (vecNorm (fun k ↦ X k j) / γ) ^ 2 ≤ C_act :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (vecNorm (fun i ↦ X i k) / γ)) (Finset.mem_univ j)
  rw [hlhs_eq]; nlinarith [sq_nonneg ‖y‖]

private theorem recipAdaLassoReg_eq_on_full {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {γ : ℝ} (hγ : 0 < γ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ∀ j : Fin p, olsCoordCLM X j y ≠ 0) :
    (recipAdaLassoReg X γ y).ofLp =
      adaLassoAdaptiveEst X (fun z j ↦ 1 / |multipleOlsEstimate X z j|) γ y.ofLp := by
  have hS_univ : Finset.univ.filter (fun j ↦ multipleOlsEstimate X y.ofLp j ≠ 0) =
      Finset.univ := Finset.filter_true_of_mem fun j _ ↦ by
    have hj := hy j; rwa [olsCoordCLM_apply] at hj
  have hreg : (recipAdaLassoReg X γ y).ofLp = extendSubvec
      (Finset.univ.filter (fun j ↦ multipleOlsEstimate X y.ofLp j ≠ 0))
      (adaLassoEst (activeDesignSubmatrix X
        (Finset.univ.filter (fun j ↦ multipleOlsEstimate X y.ofLp j ≠ 0))) y.ofLp γ
        (fun i ↦ 1 / |multipleOlsEstimate X y.ofLp ((Finset.univ.filter
          (fun j ↦ multipleOlsEstimate X y.ofLp j ≠ 0)).orderIsoOfFin rfl i).1|)) := rfl
  rw [hreg, adaLassoAdaptiveEst_apply]
  suffices h : ∀ {S : Finset (Fin p)} (hS : S = Finset.univ),
      extendSubvec S (adaLassoEst (activeDesignSubmatrix X S) y.ofLp γ
        (fun i ↦ 1 / |multipleOlsEstimate X y.ofLp (S.orderIsoOfFin rfl i).1|)) =
      adaLassoEst X y.ofLp γ (fun j ↦ 1 / |multipleOlsEstimate X y.ofLp j|) from h hS_univ
  intro S hS; subst hS
  exact extendSubvec_univ_adaLassoEst hX hγ.le
    (w := fun j ↦ 1 / |multipleOlsEstimate X y.ofLp j|) fun _ ↦ by positivity

private theorem recipAdaLassoReg_unbiased_aux {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (β₀ : Fin p → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {γ : ℝ} (hγ : 0 < γ) :
    effectiveDegreesOfFreedom (WithLp.toLp 2 (X *ᵥ β₀)) σ
      (fun y ↦ WithLp.toLp 2 (adaLassoAdaptiveFitted X
        (fun z j ↦ 1 / |multipleOlsEstimate X z j|) γ y.ofLp)) =
      ∫ y, adaLassoDofEst X (fun _ r ↦ 1 / r) (fun _ r ↦ -1 / r ^ 2) γ y.ofLp
        ∂(multivariateGaussian (WithLp.toLp 2 (X *ᵥ β₀))
          ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  let μ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X *ᵥ β₀)
  let U_full : Set (EuclideanSpace ℝ (Fin n)) := ⋂ j : Fin p, {y | olsCoordCLM X j y ≠ 0}
  have hU_open : IsOpen U_full :=
    isOpen_iInter_of_finite fun j ↦ isOpen_ne.preimage (olsCoordCLM X j).continuous
  have hU_ae : ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      y ∈ U_full :=
    (ae_multipleOlsEstimate_ne_zero hX μ hσ).mono fun y hy ↦
      Set.mem_iInter.mpr fun j ↦ by rw [Set.mem_ofPred_eq, olsCoordCLM_apply]; exact hy j
  exact effectiveDegreesOfFreedom_adaLasso_of_ae_reg hX μ hσ hγ.le
    (wMag := fun _ r ↦ 1 / r) (wDeriv := fun _ r ↦ -1 / r ^ 2)
    (fun _ _ _ ↦ by positivity) (fun _ _ hr ↦ hasDerivAt_one_div_pos hr.ne')
    (locallyLipschitz_recipAdaLassoReg hX hγ)
    (recipAdaLassoReg_fitted_le hX hγ) hU_open hU_ae
    (fun y hy ↦ recipAdaLassoReg_eq_on_full hX hγ fun j ↦ Set.mem_iInter.mp hy j)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) 2 (recip_active_sq_ae_bound hX μ hσ hγ)

/-- **Corollary 2 (`\label{th:df_adalasso_nonortho}`, unconditional Gaussian Stein
unbiasedness)**: under $Y \sim \mathcal{N}(X \beta_0, \sigma^2 I_n)$ (`0 < σ`), full column rank
`Function.Injective X.mulVec`, and `0 < γ`, the reciprocal-OLS-weight Adaptive Lasso
degrees-of-freedom estimator is exact and unbiased for `effectiveDegreesOfFreedom`. -/
theorem coro_df_adalasso_nonortho_unbiased {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (β₀ : Fin p → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {γ : ℝ} (hγ : 0 < γ) :
    let μ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X *ᵥ β₀)
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ 1 / |multipleOlsEstimate X z j|
    effectiveDegreesOfFreedom μ σ
      (fun y ↦ WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ y.ofLp)) =
      ∫ y, ((adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y.ofLp)).card +
        γ * ∑ j : adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y.ofLp),
          Real.sign (adaLassoAdaptiveEst X wFun γ y.ofLp j.1) *
            (Real.sign (multipleOlsEstimate X y.ofLp j.1) /
              (multipleOlsEstimate X y.ofLp j.1) ^ 2) *
            (gramMatrix (activeDesignSubmatrix X
              (adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y.ofLp))))⁻¹
              (activeOrderIso _ j) (activeOrderIso _ j))
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  intro μ wFun
  refine Eq.trans (recipAdaLassoReg_unbiased_aux hX β₀ hσ hγ) (integral_congr_ae ?_)
  exact Eventually.of_forall fun y ↦ sum_recip_nonortho_simpl γ y.ofLp

/-- **Corollary 1 (`\label{th:df_adalasso_ortho}`, unconditional Gaussian Stein unbiasedness)**:
under an orthonormal design `gramMatrix X = 1`, `0 < σ`, and `0 < γ`,
`|A| + γ ∑_{j ∈ A} 1 / (β̂_j^{LS})^2` is an exact unbiased estimator of
`effectiveDegreesOfFreedom`. -/
theorem coro_df_adalasso_ortho_unbiased {X : Matrix (Fin n) (Fin p) ℝ}
    (hortho : gramMatrix X = 1) (β₀ : Fin p → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {γ : ℝ} (hγ : 0 < γ) :
    let μ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X *ᵥ β₀)
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ 1 / |multipleOlsEstimate X z j|
    effectiveDegreesOfFreedom μ σ
      (fun y ↦ WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ y.ofLp)) =
      ∫ y, ((adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y.ofLp)).card +
        γ * ∑ j ∈ adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y.ofLp),
          1 / (multipleOlsEstimate X y.ofLp j) ^ 2)
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  intro μ wFun
  have h := coro_df_adalasso_nonortho_unbiased (injective_mulVec_of_gramMatrix_eq_one hortho)
    β₀ hσ hγ
  exact h.trans (integral_congr_ae (Eventually.of_forall fun y ↦
    sum_recip_ortho_simpl hortho hγ.le y.ofLp))

end Corollaries1And2

/-! ### 2. Corollary 3: Piecewise-Linear Structure and Shrinking-Active-Set Slope Monotonicity -/

section Corollary3
variable {n p : ℕ}

/-- Piecewise-linear slope $b_{\mathcal{A}}$ of `adaLassoDofEst` with respect to $\gamma$ on an
active set `A`. -/
noncomputable def adaLassoSlope (X : Matrix (Fin n) (Fin p) ℝ) (wDeriv : Fin p → ℝ → ℝ)
    (A : Finset (Fin p)) (βhat βLS : Fin p → ℝ) : ℝ :=
  -∑ j : A, Real.sign (βhat j.1) * Real.sign (βLS j.1) * wDeriv j.1 |βLS j.1| *
    (gramMatrix (activeDesignSubmatrix X A))⁻¹ (activeOrderIso A j) (activeOrderIso A j)

/-- Unapplied definitional equation for `adaLassoSlope`. -/
theorem adaLassoSlope_def (X : Matrix (Fin n) (Fin p) ℝ) (wDeriv : Fin p → ℝ → ℝ)
    (A : Finset (Fin p)) (βhat βLS : Fin p → ℝ) :
    adaLassoSlope X wDeriv A βhat βLS =
      -∑ j : A, Real.sign (βhat j.1) * Real.sign (βLS j.1) * wDeriv j.1 |βLS j.1| *
        (gramMatrix (activeDesignSubmatrix X A))⁻¹
          (activeOrderIso A j) (activeOrderIso A j) := by rfl

/-- Pointwise evaluation of `adaLassoSlope`. -/
@[simp, grind =]
theorem adaLassoSlope_apply (X : Matrix (Fin n) (Fin p) ℝ) (wDeriv : Fin p → ℝ → ℝ)
    (A : Finset (Fin p)) (βhat βLS : Fin p → ℝ) :
    adaLassoSlope X wDeriv A βhat βLS =
      -∑ j : A, Real.sign (βhat j.1) * Real.sign (βLS j.1) * wDeriv j.1 |βLS j.1| *
        (gramMatrix (activeDesignSubmatrix X A))⁻¹
          (activeOrderIso A j) (activeOrderIso A j) := by rfl

private theorem continuousAt_adaLassoEst_gamma {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (y : Fin n → ℝ) {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j)
    {t : ℝ} (ht : 0 < t) : ContinuousAt (fun γ ↦ adaLassoEst X y γ w) t := by
  obtain ⟨C, hC_pos, hLip⟩ := exists_lipschitz_adaLassoEst hX
  rw [continuousAt_pi]; intro j; rw [Metric.continuousAt_iff]; intro ε hε
  let W : ℝ := ∑ i : Fin p, w i
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ hw i
  refine ⟨min (t / 2) (ε / (C * (W + 1))),
    lt_min (half_pos ht) (div_pos hε (by positivity)), fun {s} hs ↦ ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have hs_nn : 0 ≤ s := by linarith [abs_lt.mp (lt_of_lt_of_le hs (min_le_left _ _))]
  have hb := hLip y y s t w w hs_nn ht.le hw hw
  simp only [sub_self, vecNorm_zero, zero_add] at hb
  have hsum : (∑ i : Fin p, |s * w i - t * w i|) = |s - t| * W := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_mul, abs_mul, abs_of_nonneg (hw i)]
  rw [hsum] at hb
  have hcoord : |adaLassoEst X y s w j - adaLassoEst X y t w j| ≤
      vecNorm (adaLassoEst X y s w - adaLassoEst X y t w) := by
    have hsq : |adaLassoEst X y s w j - adaLassoEst X y t w j| ^ 2 ≤
        vecNorm (adaLassoEst X y s w - adaLassoEst X y t w) ^ 2 := by
      rw [sq_abs, vecNorm_sq]
      exact Finset.single_le_sum
        (fun i _ ↦ sq_nonneg ((adaLassoEst X y s w - adaLassoEst X y t w) i))
        (Finset.mem_univ j)
    nlinarith [abs_nonneg (adaLassoEst X y s w j - adaLassoEst X y t w j),
      vecNorm_nonneg (adaLassoEst X y s w - adaLassoEst X y t w)]
  have hCW : |s - t| * (C * (W + 1)) < ε :=
    (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hs (min_le_right _ _))
  calc |adaLassoEst X y s w j - adaLassoEst X y t w j|
      ≤ vecNorm (adaLassoEst X y s w - adaLassoEst X y t w) := hcoord
    _ ≤ C * (|s - t| * W) := hb
    _ ≤ |s - t| * (C * (W + 1)) := by nlinarith [abs_nonneg (s - t), hC_pos]
    _ < ε := hCW

private theorem adaLassoActiveSet_and_sign_eventuallyEq_of_regular
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : Function.Injective X.mulVec)
    {y : Fin n → ℝ} {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j)
    {t : ℝ} (ht : 0 < t) (hreg : IsRegularAdaLasso X y t w) :
    ∀ᶠ γ in 𝓝 t,
      adaLassoActiveSet (adaLassoEst X y γ w) = adaLassoActiveSet (adaLassoEst X y t w) ∧
        ∀ j : Fin p, Real.sign (adaLassoEst X y γ w j) = Real.sign (adaLassoEst X y t w j) := by
  have hβ_cont := continuousAt_adaLassoEst_gamma hX y hw ht
  have hfit_cont : ContinuousAt (fun γ ↦ adaLassoFitted X y γ w) t := by
    have heq : (fun γ ↦ adaLassoFitted X y γ w) =
        (Matrix.toLin' X) ∘ (fun γ ↦ adaLassoEst X y γ w) := by
      ext γ i; simp [adaLassoFitted_apply]
    rw [heq]; exact (Matrix.toLin' X).continuous_of_finiteDimensional.continuousAt.comp hβ_cont
  have hev_coord : ∀ j : Fin p, ∀ᶠ γ in 𝓝 t,
      (j ∈ adaLassoActiveSet (adaLassoEst X y γ w) ↔
        j ∈ adaLassoActiveSet (adaLassoEst X y t w)) ∧
      Real.sign (adaLassoEst X y γ w j) = Real.sign (adaLassoEst X y t w j) := fun j ↦ by
    by_cases hj : j ∈ adaLassoActiveSet (adaLassoEst X y t w)
    · have hne : adaLassoEst X y t w j ≠ 0 := mem_adaLassoActiveSet_iff.mp hj
      have hcj : ContinuousAt (fun γ ↦ adaLassoEst X y γ w j) t := (continuousAt_pi.mp hβ_cont) j
      rcases lt_or_gt_of_ne hne with hn | hp
      · filter_upwards [hcj.eventually (Iio_mem_nhds hn)] with γ hγ
        exact ⟨⟨fun _ ↦ hj, fun _ ↦ mem_adaLassoActiveSet_iff.mpr hγ.ne⟩,
          by rw [Real.sign_of_neg hγ, Real.sign_of_neg hn]⟩
      · filter_upwards [hcj.eventually (Ioi_mem_nhds hp)] with γ hγ
        exact ⟨⟨fun _ ↦ hj, fun _ ↦ mem_adaLassoActiveSet_iff.mpr hγ.ne'⟩,
          by rw [Real.sign_of_pos hγ, Real.sign_of_pos hp]⟩
    · have h0 : adaLassoEst X y t w j = 0 := not_not.mp (mt mem_adaLassoActiveSet_iff.mpr hj)
      have hslack : |(Xᵀ *ᵥ (y - adaLassoFitted X y t w)) j| < t * w j :=
        (isRegularAdaLasso_iff X y t w).mp hreg j h0
      have hdual_cont : ContinuousAt
          (fun γ ↦ |(Xᵀ *ᵥ (y - adaLassoFitted X y γ w)) j|) t :=
        continuous_abs.continuousAt.comp (((continuous_apply j).comp
          (Matrix.toLin' Xᵀ).continuous_of_finiteDimensional).continuousAt.comp
            (continuousAt_const.sub hfit_cont))
      have hslack_ev : ∀ᶠ γ in 𝓝 t,
          |(Xᵀ *ᵥ (y - adaLassoFitted X y γ w)) j| < γ * w j :=
        ((tendsto_order.mp ((continuousAt_id.mul continuousAt_const).sub hdual_cont)).1
          0 (sub_pos.mpr hslack)).mono fun _ hγ ↦ sub_pos.mp hγ
      filter_upwards [Ioi_mem_nhds ht, hslack_ev] with γ hγ_pos hlt
      have hγ0 : adaLassoEst X y γ w j = 0 :=
        adaLassoEst_eq_zero_of_dual_lt hX hγ_pos.le hw hlt
      exact ⟨⟨fun hm ↦ absurd hγ0 (mem_adaLassoActiveSet_iff.mp hm), fun hm ↦ absurd hm hj⟩,
        by rw [hγ0, h0]⟩
  filter_upwards [Filter.eventually_all.mpr hev_coord] with γ hγ
  exact ⟨Finset.ext fun j ↦ (hγ j).1, fun j ↦ (hγ j).2⟩

/-- Along any regular open interval `Set.Ioo γ₁ γ₂` (`0 ≤ γ₁`), both the active set
`adaLassoActiveSet (adaLassoEst X y γ w)` and every coordinate sign
`Real.sign (adaLassoEst X y γ w j)` are constant. -/
theorem adaLassoActiveSet_and_sign_const_on_Ioo {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {y : Fin n → ℝ} {w : Fin p → ℝ}
    (hw : ∀ j, 0 ≤ w j) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁)
    (hreg : ∀ γ ∈ Set.Ioo γ₁ γ₂, IsRegularAdaLasso X y γ w)
    {γ₀ γ : ℝ} (hγ₀ : γ₀ ∈ Set.Ioo γ₁ γ₂) (hγ : γ ∈ Set.Ioo γ₁ γ₂) :
    adaLassoActiveSet (adaLassoEst X y γ w) = adaLassoActiveSet (adaLassoEst X y γ₀ w) ∧
      ∀ j : Fin p, Real.sign (adaLassoEst X y γ w j) = Real.sign (adaLassoEst X y γ₀ w j) := by
  let P : ℝ → Prop := fun s ↦
    adaLassoActiveSet (adaLassoEst X y s w) = adaLassoActiveSet (adaLassoEst X y γ₀ w) ∧
      ∀ j : Fin p, Real.sign (adaLassoEst X y s w j) = Real.sign (adaLassoEst X y γ₀ w j)
  let U₁ : Set ℝ := {s ∈ Set.Ioo γ₁ γ₂ | P s}
  let U₂ : Set ℝ := {s ∈ Set.Ioo γ₁ γ₂ | ¬ P s}
  have hU₁ : IsOpen U₁ := isOpen_iff_mem_nhds.mpr fun t ⟨ht_mem, hPt⟩ ↦ by
    have hev := adaLassoActiveSet_and_sign_eventuallyEq_of_regular hX hw
      (hγ₁.trans_lt ht_mem.1) (hreg t ht_mem)
    filter_upwards [isOpen_Ioo.mem_nhds ht_mem, hev] with s hs ⟨hsA, hsSign⟩
    exact ⟨hs, hsA.trans hPt.1, fun j ↦ (hsSign j).trans (hPt.2 j)⟩
  have hU₂ : IsOpen U₂ := isOpen_iff_mem_nhds.mpr fun t ⟨ht_mem, hPt⟩ ↦ by
    have hev := adaLassoActiveSet_and_sign_eventuallyEq_of_regular hX hw
      (hγ₁.trans_lt ht_mem.1) (hreg t ht_mem)
    filter_upwards [isOpen_Ioo.mem_nhds ht_mem, hev] with s hs ⟨hsA, hsSign⟩
    refine ⟨hs, fun hPs ↦ hPt ⟨hsA.symm.trans hPs.1, fun j ↦ (hsSign j).symm.trans (hPs.2 j)⟩⟩
  by_contra hnot
  have hsub : Set.Ioo γ₁ γ₂ ⊆ U₁ ∪ U₂ := fun s hs ↦ by
    by_cases hPs : P s
    · exact Or.inl ⟨hs, hPs⟩
    · exact Or.inr ⟨hs, hPs⟩
  obtain ⟨s, _, hs₁, hs₂⟩ := isPreconnected_Ioo U₁ U₂ hU₁ hU₂ hsub
    ⟨γ₀, hγ₀, hγ₀, rfl, fun _ ↦ rfl⟩ ⟨γ, hγ, hγ, hnot⟩
  exact hs₂.2 hs₁.2

/-- Pointwise Corollary 3 helper (`\label{coro:linearincreasing}`): at a single `0 < γ`,
`adaLassoDofEst` equals `|A| + adaLassoSlope * γ`, and under `hA`, `hLS`, `hsign`, and `hw_neg`,
`adaLassoSlope` is strictly positive and `|A| < adaLassoDofEst`. -/
theorem coro_linearincreasing_pointwise {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (wMag wDeriv : Fin p → ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    {y : Fin n → ℝ}
    (hA : (adaLassoActiveSet
      (adaLassoAdaptiveEst X (fun z j ↦ wMag j |multipleOlsEstimate X z j|) γ y)).Nonempty)
    (hLS : ∀ j ∈ adaLassoActiveSet
      (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y),
      multipleOlsEstimate X y j ≠ 0)
    (hsign : ∀ j : Fin p, 0 ≤ Real.sign
      (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y j) *
      Real.sign (multipleOlsEstimate X y j))
    (hw_neg : ∀ j ∈ adaLassoActiveSet
      (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y),
      wDeriv j |multipleOlsEstimate X y j| < 0) :
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    let βhat := adaLassoAdaptiveEst X wFun γ y; let βLS := multipleOlsEstimate X y
    let A := adaLassoActiveSet βhat
    adaLassoDofEst X wMag wDeriv γ y = (A.card : ℝ) + adaLassoSlope X wDeriv A βhat βLS * γ ∧
      0 < adaLassoSlope X wDeriv A βhat βLS ∧
      (A.card : ℝ) < adaLassoDofEst X wMag wDeriv γ y := by
  intro wFun βhat βLS A
  have hlin : adaLassoDofEst X wMag wDeriv γ y =
      (A.card : ℝ) + adaLassoSlope X wDeriv A βhat βLS * γ := by
    rw [adaLassoDofEst_apply, adaLassoSlope_apply]; ring
  have hpos_slope : 0 < adaLassoSlope X wDeriv A βhat βLS := by
    rw [adaLassoSlope_apply, ← Finset.sum_neg_distrib]; obtain ⟨j₀, hj₀⟩ := hA
    refine Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨j₀, hj₀⟩, Finset.mem_univ _⟩
    have hsp := sign_mul_sign_eq_one_of_nonneg (mem_adaLassoActiveSet_iff.mp j.2)
      (hLS j.1 j.2) (hsign j.1)
    have hdiag := inv_gramMatrix_diag_pos (injective_activeDesignSubmatrix hX A)
      (activeOrderIso A j)
    rw [hsp, one_mul]; nlinarith [hw_neg j.1 j.2]
  exact ⟨hlin, hpos_slope, by rw [hlin]; nlinarith⟩

/-- **Corollary 3 (`\label{coro:linearincreasing}`, interval piecewise-linear structure and strict
positivity)**: on any regular open interval `Set.Ioo γ₁ γ₂` (`0 ≤ γ₁ < γ₂`), there exist a
constant active set `A` and a constant slope `0 < b` such that for every `γ ∈ Set.Ioo γ₁ γ₂`,
`adaLassoActiveSet β̂_γ = A`, `adaLassoSlope = b`, `adaLassoDofEst = |A| + b * γ > |A|`, and
`γ ↦ adaLassoDofEst X wMag wDeriv γ y` is strictly increasing on `Set.Ioo γ₁ γ₂` (see
`Papers/arxiv-2511.21595/README.md` (`## Formalization Notes`) and `coro3_zero_ols_counterexample`
in `AdaptiveLassoCounterexamples` for why `hA`, `hLS`, and `hw_neg` are essential). -/
theorem coro_linearincreasing {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (wMag wDeriv : Fin p → ℝ → ℝ)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂) {y : Fin n → ℝ}
    (hw : ∀ j : Fin p, 0 ≤ wMag j |multipleOlsEstimate X y j|)
    (hreg : ∀ γ ∈ Set.Ioo γ₁ γ₂,
      IsRegularAdaLasso X y γ (fun j ↦ wMag j |multipleOlsEstimate X y j|))
    (hA : ∀ γ ∈ Set.Ioo γ₁ γ₂, (adaLassoActiveSet
      (adaLassoAdaptiveEst X (fun z j ↦ wMag j |multipleOlsEstimate X z j|) γ y)).Nonempty)
    (hLS : ∀ γ ∈ Set.Ioo γ₁ γ₂, ∀ j ∈ adaLassoActiveSet
      (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y),
      multipleOlsEstimate X y j ≠ 0)
    (hsign : ∀ γ ∈ Set.Ioo γ₁ γ₂, ∀ j : Fin p, 0 ≤ Real.sign
      (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y j) *
      Real.sign (multipleOlsEstimate X y j))
    (hw_neg : ∀ γ ∈ Set.Ioo γ₁ γ₂, ∀ j ∈ adaLassoActiveSet
      (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y),
      wDeriv j |multipleOlsEstimate X y j| < 0) :
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    let βLS := multipleOlsEstimate X y
    ∃ A : Finset (Fin p), ∃ b : ℝ, 0 < b ∧
      (∀ γ ∈ Set.Ioo γ₁ γ₂,
        let βhat := adaLassoAdaptiveEst X wFun γ y
        adaLassoActiveSet βhat = A ∧
          adaLassoSlope X wDeriv A βhat βLS = b ∧
          adaLassoDofEst X wMag wDeriv γ y = (A.card : ℝ) + b * γ ∧
          (A.card : ℝ) < adaLassoDofEst X wMag wDeriv γ y) ∧
      StrictMonoOn (fun γ ↦ adaLassoDofEst X wMag wDeriv γ y) (Set.Ioo γ₁ γ₂) := by
  intro wFun βLS
  let γ₀ : ℝ := (γ₁ + γ₂) / 2
  have hγ₀_mem : γ₀ ∈ Set.Ioo γ₁ γ₂ :=
    ⟨by dsimp only [γ₀]; linarith, by dsimp only [γ₀]; linarith⟩
  have hγ₀_pos : 0 < γ₀ := hγ₁.trans_lt hγ₀_mem.1
  let β₀ := adaLassoAdaptiveEst X wFun γ₀ y
  let A := adaLassoActiveSet β₀
  let b := adaLassoSlope X wDeriv A β₀ βLS
  obtain ⟨_, hb_pos, _⟩ := coro_linearincreasing_pointwise hX wMag wDeriv hγ₀_pos
    (hA γ₀ hγ₀_mem) (hLS γ₀ hγ₀_mem) (hsign γ₀ hγ₀_mem) (hw_neg γ₀ hγ₀_mem)
  have hconst : ∀ γ ∈ Set.Ioo γ₁ γ₂,
      let βhat := adaLassoAdaptiveEst X wFun γ y
      adaLassoActiveSet βhat = A ∧
        adaLassoSlope X wDeriv A βhat βLS = b ∧
        adaLassoDofEst X wMag wDeriv γ y = (A.card : ℝ) + b * γ ∧
        (A.card : ℝ) < adaLassoDofEst X wMag wDeriv γ y := fun γ hγ_mem ↦ by
    intro βhat
    have hc := adaLassoActiveSet_and_sign_const_on_Ioo hX hw hγ₁ hreg hγ₀_mem hγ_mem
    have hA_eq : adaLassoActiveSet βhat = A := by
      simpa only [βhat, β₀, A, adaLassoAdaptiveEst_apply] using hc.1
    have hsign_eq : ∀ j : Fin p, Real.sign (βhat j) = Real.sign (β₀ j) := fun j ↦ by
      simpa only [βhat, β₀, adaLassoAdaptiveEst_apply] using hc.2 j
    have hslope_eq : adaLassoSlope X wDeriv A βhat βLS = b := by
      dsimp only [b]; rw [adaLassoSlope_apply, adaLassoSlope_apply]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hsign_eq j.1]
    have hdof_eq : adaLassoDofEst X wMag wDeriv γ y = (A.card : ℝ) + b * γ := by
      have hlin : adaLassoDofEst X wMag wDeriv γ y =
          ((adaLassoActiveSet βhat).card : ℝ) +
            adaLassoSlope X wDeriv (adaLassoActiveSet βhat) βhat βLS * γ := by
        rw [adaLassoDofEst_apply, adaLassoSlope_apply]; ring
      rw [hA_eq, hslope_eq] at hlin; exact hlin
    have hγ_pos : 0 < γ := hγ₁.trans_lt hγ_mem.1
    exact ⟨hA_eq, hslope_eq, hdof_eq, by rw [hdof_eq]; nlinarith⟩
  refine ⟨A, b, hb_pos, hconst, fun a ha c hc hac ↦ ?_⟩
  dsimp only
  rw [(hconst a ha).2.2.1, (hconst c hc).2.2.1]
  nlinarith

/-- Non-vacuity witness for `coro_linearincreasing`: on `n = 3, p = 2` with
`X = !![1, 0; 0, 1; 0, 0]`, `y = ![4, 1, 0]`, reciprocal weights `wMag _ r = 1 / r`,
`wDeriv _ r = -1 / r ^ 2`, and `(γ₁, γ₂) = (2, 3)`, every hypothesis of `coro_linearincreasing`
is jointly satisfied (coordinate `0` stays active and coordinate `1` stays strictly slack-inactive
across `(2, 3)`), yielding `A = {0}`, `b = 1 / 16 > 0`, and strict monotonicity of
`adaLassoDofEst` on `Set.Ioo 2 3`. -/
theorem coro_linearincreasing_nonvacuity :
    let X : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
    let y : Fin 3 → ℝ := ![4, 1, 0]
    let wMag : Fin 2 → ℝ → ℝ := fun _ r ↦ 1 / r
    let wDeriv : Fin 2 → ℝ → ℝ := fun _ r ↦ -1 / r ^ 2
    let wFun : (Fin 3 → ℝ) → Fin 2 → ℝ := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    let βLS := multipleOlsEstimate X y
    Function.Injective X.mulVec ∧
      (∀ j : Fin 2, 0 ≤ wMag j |βLS j|) ∧
      (∀ γ ∈ Set.Ioo (2 : ℝ) 3, IsRegularAdaLasso X y γ (wFun y)) ∧
      (∀ γ ∈ Set.Ioo (2 : ℝ) 3,
        (adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y)).Nonempty) ∧
      (∀ γ ∈ Set.Ioo (2 : ℝ) 3,
        ∀ j ∈ adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y), βLS j ≠ 0) ∧
      (∀ γ ∈ Set.Ioo (2 : ℝ) 3, ∀ j : Fin 2,
        0 ≤ Real.sign (adaLassoAdaptiveEst X wFun γ y j) * Real.sign (βLS j)) ∧
      (∀ γ ∈ Set.Ioo (2 : ℝ) 3,
        ∀ j ∈ adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y), wDeriv j |βLS j| < 0) ∧
      ∃ A : Finset (Fin 2), ∃ b : ℝ, 0 < b ∧ A = {0} ∧ b = 1 / 16 ∧
        (∀ γ ∈ Set.Ioo (2 : ℝ) 3,
          let βhat := adaLassoAdaptiveEst X wFun γ y
          adaLassoActiveSet βhat = A ∧
            adaLassoSlope X wDeriv A βhat βLS = b ∧
            adaLassoDofEst X wMag wDeriv γ y = (A.card : ℝ) + b * γ ∧
            (A.card : ℝ) < adaLassoDofEst X wMag wDeriv γ y) ∧
        StrictMonoOn (fun γ ↦ adaLassoDofEst X wMag wDeriv γ y) (Set.Ioo (2 : ℝ) 3) := by
  intro X y wMag wDeriv wFun βLS
  have hgram : gramMatrix X = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gramMatrix_apply, X, Fin.sum_univ_three]
  have hX : Function.Injective X.mulVec := injective_mulVec_of_gramMatrix_eq_one hgram
  have hβLS : βLS = ![4, 1] := by
    dsimp [βLS]; rw [multipleOlsEstimate_of_orthonormal hgram]
    ext j; fin_cases j <;> norm_num [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hw : ∀ j : Fin 2, 0 ≤ wMag j |βLS j| := fun j ↦ by
    rw [hβLS]; fin_cases j <;> norm_num [wMag]
  have hw_y : wFun y = ![1 / 4, 1] := by
    ext j; change wMag j |βLS j| = _; rw [hβLS]; fin_cases j <;> norm_num [wMag]
  have hEst : ∀ γ ∈ Set.Ioo (2 : ℝ) 3,
      adaLassoAdaptiveEst X wFun γ y = ![4 - γ / 4, 0] := fun γ ⟨h2, h3⟩ ↦ by
    rw [adaLassoAdaptiveEst_apply]
    have hγ_nn : 0 ≤ γ := by linarith
    ext j; rw [adaLassoEst_of_orthonormal hgram y hγ_nn (fun k ↦ hw k) j]
    change Real.sign (βLS j) * max (|βLS j| - γ * wFun y j) 0 = _
    rw [hβLS, hw_y]; fin_cases j
    · have h0 : (![4, 1] : Fin 2 → ℝ) 0 = 4 := rfl
      have hw0 : (![1 / 4, 1] : Fin 2 → ℝ) 0 = 1 / 4 := rfl
      change Real.sign ((![4, 1] : Fin 2 → ℝ) 0) *
          max (|(![4, 1] : Fin 2 → ℝ) 0| - γ * (![1 / 4, 1] : Fin 2 → ℝ) 0) 0 = 4 - γ / 4
      rw [h0, hw0, abs_of_pos (by norm_num), Real.sign_of_pos (by norm_num), one_mul,
        max_eq_left (by linarith)]
      ring
    · have h1 : (![4, 1] : Fin 2 → ℝ) 1 = 1 := rfl
      have hw1 : (![1 / 4, 1] : Fin 2 → ℝ) 1 = 1 := rfl
      change Real.sign ((![4, 1] : Fin 2 → ℝ) 1) *
          max (|(![4, 1] : Fin 2 → ℝ) 1| - γ * (![1 / 4, 1] : Fin 2 → ℝ) 1) 0 = 0
      rw [h1, hw1, abs_of_pos (by norm_num), Real.sign_of_pos (by norm_num), one_mul,
        max_eq_right (by linarith)]
  have hA_eq : ∀ γ ∈ Set.Ioo (2 : ℝ) 3,
      adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y) = {0} := fun γ hγ ↦ by
    rw [hEst γ hγ]; ext j
    simp only [mem_adaLassoActiveSet_iff, Finset.mem_singleton]
    fin_cases j
    · simp; linarith [hγ.2]
    · simp
  have hreg : ∀ γ ∈ Set.Ioo (2 : ℝ) 3, IsRegularAdaLasso X y γ (wFun y) := fun γ hγ ↦ by
    rw [isRegularAdaLasso_iff]; intro j hj
    rw [← adaLassoAdaptiveEst_apply, hEst γ hγ] at hj
    have hj1 : j = 1 := by
      fin_cases j
      · simp at hj; linarith [hγ.2]
      · rfl
    subst hj1
    rw [adaLassoFitted_def, ← adaLassoAdaptiveEst_apply, hEst γ hγ, hw_y]
    have hres1 : (Xᵀ *ᵥ (y - X *ᵥ ![4 - γ / 4, 0])) 1 = 1 := by
      simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hres1]; norm_num; linarith [hγ.1]
  have hA : ∀ γ ∈ Set.Ioo (2 : ℝ) 3,
      (adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y)).Nonempty := fun γ hγ ↦ by
    rw [hA_eq γ hγ]; exact ⟨0, Finset.mem_singleton_self 0⟩
  have hLS : ∀ γ ∈ Set.Ioo (2 : ℝ) 3,
      ∀ j ∈ adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y), βLS j ≠ 0 := fun γ hγ j hj ↦ by
    rw [hA_eq γ hγ, Finset.mem_singleton] at hj; subst hj; rw [hβLS]; norm_num
  have hsign : ∀ γ ∈ Set.Ioo (2 : ℝ) 3, ∀ j : Fin 2,
      0 ≤ Real.sign (adaLassoAdaptiveEst X wFun γ y j) * Real.sign (βLS j) := fun γ hγ j ↦ by
    rw [hEst γ hγ, hβLS]; fin_cases j
    · have hb0 : (![4 - γ / 4, 0] : Fin 2 → ℝ) 0 = 4 - γ / 4 := rfl
      have hl0 : (![4, 1] : Fin 2 → ℝ) 0 = 4 := rfl
      change 0 ≤ Real.sign ((![4 - γ / 4, 0] : Fin 2 → ℝ) 0) * Real.sign ((![4, 1] : Fin 2 → ℝ) 0)
      rw [hb0, hl0, Real.sign_of_pos (by linarith [hγ.2]),
        Real.sign_of_pos (by norm_num : (0 : ℝ) < 4)]
      norm_num
    · simp
  have hw_neg : ∀ γ ∈ Set.Ioo (2 : ℝ) 3,
      ∀ j ∈ adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y),
      wDeriv j |βLS j| < 0 := fun γ hγ j hj ↦ by
    rw [hA_eq γ hγ, Finset.mem_singleton] at hj; subst hj; rw [hβLS]; norm_num [wDeriv]
  obtain ⟨A, b, hb_pos, hconst, hmono⟩ := coro_linearincreasing hX wMag wDeriv
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 3) hw hreg hA hLS hsign hw_neg
  have h52 : (5 / 2 : ℝ) ∈ Set.Ioo (2 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hA52, hb52, _, _⟩ := hconst (5 / 2) h52
  have hA_val : A = {0} := hA52.symm.trans (hA_eq (5 / 2) h52)
  have hb_val : b = 1 / 16 := by
    rw [← hb52, hA_val, adaLassoSlope_apply, ← Finset.sum_neg_distrib]
    have hdiag : ∀ j : ({0} : Finset (Fin 2)),
        (gramMatrix (activeDesignSubmatrix X ({0} : Finset (Fin 2))))⁻¹
          (activeOrderIso ({0} : Finset (Fin 2)) j)
          (activeOrderIso ({0} : Finset (Fin 2)) j) = 1 := fun j ↦
      inv_gramMatrix_activeDesignSubmatrix_of_orthonormal hgram {0} _
    have hsum : (∑ j : ({0} : Finset (Fin 2)),
        -(Real.sign (adaLassoAdaptiveEst X wFun (5 / 2) y j.1) * Real.sign (βLS j.1) *
          wDeriv j.1 |βLS j.1| *
          (gramMatrix (activeDesignSubmatrix X ({0} : Finset (Fin 2))))⁻¹
            (activeOrderIso ({0} : Finset (Fin 2)) j)
            (activeOrderIso ({0} : Finset (Fin 2)) j))) =
        ∑ j ∈ ({0} : Finset (Fin 2)),
          -(Real.sign (adaLassoAdaptiveEst X wFun (5 / 2) y j) * Real.sign (βLS j) *
            wDeriv j |βLS j| * 1) := by
      rw [← Finset.attach_eq_univ, ← Finset.sum_attach ({0} : Finset (Fin 2))
        (fun j ↦ -(Real.sign (adaLassoAdaptiveEst X wFun (5 / 2) y j) * Real.sign (βLS j) *
          wDeriv j |βLS j| * 1))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hdiag j]
    rw [hsum, Finset.sum_singleton, hEst (5 / 2) h52, hβLS]
    have hb0 : (![4 - (5 / 2 : ℝ) / 4, 0] : Fin 2 → ℝ) 0 = 27 / 8 := by norm_num
    have hl0 : (![4, 1] : Fin 2 → ℝ) 0 = 4 := rfl
    rw [hb0, hl0, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.sign_of_pos (by norm_num : (0 : ℝ) < 27 / 8),
      Real.sign_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num [wDeriv]
  exact ⟨hX, hw, hreg, hA, hLS, hsign, hw_neg, A, b, hb_pos, hA_val, hb_val, hconst, hmono⟩

private theorem coro_linearincreasing_slope_strict_anti_of_ssubset {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (wDeriv : Fin p → ℝ → ℝ)
    {A₁ A₂ : Finset (Fin p)} (hsub : A₂ ⊂ A₁) {βhat₁ βhat₂ βLS : Fin p → ℝ}
    (hsign₁ : ∀ j ∈ A₁, Real.sign (βhat₁ j) * Real.sign (βLS j) = 1)
    (hsign₂ : ∀ j ∈ A₂, Real.sign (βhat₂ j) * Real.sign (βLS j) = 1)
    (hw_neg : ∀ j ∈ A₁, wDeriv j |βLS j| < 0) :
    adaLassoSlope X wDeriv A₂ βhat₂ βLS < adaLassoSlope X wDeriv A₁ βhat₁ βLS := by
  let emb : Fin A₂.card ↪ Fin A₁.card :=
    ⟨fun i₂ ↦ activeOrderIso A₁ ⟨(A₂.orderIsoOfFin rfl i₂).1,
        hsub.subset (A₂.orderIsoOfFin rfl i₂).2⟩,
      fun i₂ i₂' h ↦ (A₂.orderIsoOfFin rfl).injective
        (Subtype.ext (congrArg (Subtype.val : A₁ → Fin p) ((activeOrderIso A₁).injective h)))⟩
  have hsubmat : (activeDesignSubmatrix X A₁).submatrix id emb = activeDesignSubmatrix X A₂ := by
    ext k i₂; rw [Matrix.submatrix_apply, id_eq]
    change activeDesignSubmatrix X A₁ k (activeOrderIso A₁ ⟨(A₂.orderIsoOfFin rfl i₂).1, _⟩) = _
    rw [activeDesignSubmatrix_activeOrderIso, activeDesignSubmatrix_apply]
  let f₁ : Fin p → ℝ := fun j ↦ if hj : j ∈ A₁ then (-wDeriv j |βLS j|) *
    (gramMatrix (activeDesignSubmatrix X A₁))⁻¹ (activeOrderIso A₁ ⟨j, hj⟩)
      (activeOrderIso A₁ ⟨j, hj⟩) else 0
  let f₂ : Fin p → ℝ := fun j ↦ if hj : j ∈ A₂ then (-wDeriv j |βLS j|) *
    (gramMatrix (activeDesignSubmatrix X A₂))⁻¹ (activeOrderIso A₂ ⟨j, hj⟩)
      (activeOrderIso A₂ ⟨j, hj⟩) else 0
  have hslope₁ : adaLassoSlope X wDeriv A₁ βhat₁ βLS = ∑ j ∈ A₁, f₁ j := by
    rw [adaLassoSlope_apply, ← Finset.sum_neg_distrib, ← Finset.attach_eq_univ,
      ← Finset.sum_attach A₁ f₁]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [f₁, j.2, hsign₁ j.1 j.2]
  have hslope₂ : adaLassoSlope X wDeriv A₂ βhat₂ βLS = ∑ j ∈ A₂, f₂ j := by
    rw [adaLassoSlope_apply, ← Finset.sum_neg_distrib, ← Finset.attach_eq_univ,
      ← Finset.sum_attach A₂ f₂]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [f₂, j.2, hsign₂ j.1 j.2]
  have hle_on_A₂ : ∑ j ∈ A₂, f₂ j ≤ ∑ j ∈ A₂, f₁ j := Finset.sum_le_sum fun j hj₂ ↦ by
    have hj₁ : j ∈ A₁ := hsub.subset hj₂; simp only [f₁, f₂, hj₁, hj₂, ↓reduceDIte]
    have hmon := inv_gramMatrix_submatrix_diag_le (injective_activeDesignSubmatrix hX A₁) emb
      (activeOrderIso A₂ ⟨j, hj₂⟩)
    have hemb : emb (activeOrderIso A₂ ⟨j, hj₂⟩) = activeOrderIso A₁ ⟨j, hj₁⟩ := by
      change activeOrderIso A₁ ⟨(A₂.orderIsoOfFin rfl (activeOrderIso A₂ ⟨j, hj₂⟩)).1, _⟩ = _
      congr 1; exact Subtype.ext (orderIsoOfFin_activeOrderIso A₂ hj₂)
    rw [hsubmat, hemb] at hmon; exact mul_le_mul_of_nonneg_left hmon (by linarith [hw_neg j hj₁])
  obtain ⟨k, hk₁, hk₂⟩ := Finset.exists_of_ssubset hsub
  have hsdiff_pos : 0 < ∑ j ∈ A₁ \ A₂, f₁ j :=
    Finset.sum_pos (fun j hj ↦ by
      have hj₁ : j ∈ A₁ := (Finset.mem_sdiff.mp hj).1; simp only [f₁, hj₁, ↓reduceDIte]
      exact mul_pos (by linarith [hw_neg j hj₁]) (inv_gramMatrix_diag_pos
        (injective_activeDesignSubmatrix hX A₁) (activeOrderIso A₁ ⟨j, hj₁⟩)))
      ⟨k, Finset.mem_sdiff.mpr ⟨hk₁, hk₂⟩⟩
  rw [hslope₁, hslope₂, ← Finset.sum_sdiff hsub.subset]; linarith

private theorem adaLassoActiveSet_subset_of_antitoneOn_card {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {y : Fin n → ℝ} {w : Fin p → ℝ}
    (hw : ∀ j, 0 ≤ w j) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂)
    (hanti : AntitoneOn (fun γ ↦ (adaLassoActiveSet (adaLassoEst X y γ w)).card)
      (Set.Icc γ₁ γ₂)) :
    adaLassoActiveSet (adaLassoEst X y γ₂ w) ⊆ adaLassoActiveSet (adaLassoEst X y γ₁ w) := by
  obtain ⟨C, hC_pos, hLip⟩ := exists_lipschitz_adaLassoEst hX
  let β : ℝ → Fin p → ℝ := fun γ ↦ adaLassoEst X y γ w
  let A : ℝ → Finset (Fin p) := fun γ ↦ adaLassoActiveSet (β γ)
  let W : ℝ := ∑ j : Fin p, w j
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun j _ ↦ hw j
  have hcont : ContinuousOn β (Set.Icc γ₁ γ₂) := by
    rw [continuousOn_pi]; intro j t ht
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    refine ⟨ε / (C * (W + 1)), div_pos hε (by positivity), fun {s} hs hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hb := hLip y y s t w w (hγ₁.trans hs.1) (hγ₁.trans ht.1) hw hw
    simp only [sub_self, vecNorm_zero, zero_add] at hb
    have hsum : (∑ i : Fin p, |s * w i - t * w i|) = |s - t| * W := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_mul, abs_mul, abs_of_nonneg (hw i)]
    rw [hsum] at hb
    have hcoord : |β s j - β t j| ≤ vecNorm (β s - β t) := by
      have hsq : |β s j - β t j| ^ 2 ≤ vecNorm (β s - β t) ^ 2 := by
        rw [sq_abs, vecNorm_sq]
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ((β s - β t) i)) (Finset.mem_univ j)
      nlinarith [abs_nonneg (β s j - β t j), vecNorm_nonneg (β s - β t)]
    have hCW : |s - t| * (C * (W + 1)) < ε := (lt_div_iff₀ (by positivity)).mp hdist
    nlinarith [abs_nonneg (s - t), hC_pos]
  let T : Set ℝ := {t ∈ Set.Icc γ₁ γ₂ | A t ⊆ A γ₁}
  have hγ₁T : γ₁ ∈ T := ⟨⟨le_rfl, hγ.le⟩, fun _ hj ↦ hj⟩
  have hT_bdd : BddAbove T := ⟨γ₂, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup T
  have ht₀_ge : γ₁ ≤ t₀ := le_csSup hT_bdd hγ₁T
  have ht₀_le : t₀ ≤ γ₂ := csSup_le ⟨γ₁, hγ₁T⟩ fun _ ht ↦ ht.1.2
  have ht₀_Icc : t₀ ∈ Set.Icc γ₁ γ₂ := ⟨ht₀_ge, ht₀_le⟩
  have ht₀_sub : A t₀ ⊆ A γ₁ := fun j hj ↦ by
    have hne : β t₀ j ≠ 0 := mem_adaLassoActiveSet_iff.mp hj
    have hcj := (continuousWithinAt_pi.mp (hcont t₀ ht₀_Icc)) j
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcj |β t₀ j| (abs_pos.mpr hne)
    obtain ⟨t, htT, ht_gt⟩ := exists_lt_of_lt_csSup ⟨γ₁, hγ₁T⟩ (by linarith : t₀ - δ < sSup T)
    have ht_le : t ≤ t₀ := le_csSup hT_bdd htT
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_le)]; linarith
    have hβt : β t j ≠ 0 := fun h0 ↦ by
      have hlt := hδ htT.1 hdist
      rw [Real.dist_eq, h0, zero_sub, abs_neg] at hlt
      exact lt_irrefl _ hlt
    exact htT.2 (mem_adaLassoActiveSet_iff.mpr hβt)
  have ht₀_eq : t₀ = γ₂ := by
    by_contra hne_top
    have ht₀_lt : t₀ < γ₂ := lt_of_le_of_ne ht₀_le hne_top
    have hev : ∀ᶠ t in 𝓝[Set.Icc γ₁ γ₂] t₀, A t₀ ⊆ A t := by
      have hall : ∀ᶠ t in 𝓝[Set.Icc γ₁ γ₂] t₀, ∀ j : Fin p, j ∈ A t₀ → β t j ≠ 0 := by
        rw [Filter.eventually_all]; intro j
        by_cases hj : j ∈ A t₀
        · exact (((continuousWithinAt_pi.mp (hcont t₀ ht₀_Icc)) j).eventually_ne
            (mem_adaLassoActiveSet_iff.mp hj)).mono fun _ h _ ↦ h
        · exact Eventually.of_forall fun _ hj_mem ↦ (hj hj_mem).elim
      exact hall.mono fun t ht j hj ↦ mem_adaLassoActiveSet_iff.mpr (ht j hj)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    let t₁ : ℝ := min γ₂ (t₀ + δ / 2)
    have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt (by linarith)
    have ht₁_Icc : t₁ ∈ Set.Icc γ₁ γ₂ := ⟨ht₀_ge.trans ht₁_gt.le, min_le_left _ _⟩
    have ht₁_dist : dist t₁ t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
      linarith [min_le_right γ₂ (t₀ + δ / 2)]
    have heq_t₁ : A t₁ = A t₀ :=
      (Finset.eq_of_subset_of_card_le (hδ ht₁_dist ht₁_Icc)
        (hanti ht₀_Icc ht₁_Icc ht₁_gt.le)).symm
    exact absurd (le_csSup hT_bdd ⟨ht₁_Icc, heq_t₁.symm ▸ ht₀_sub⟩) (not_le_of_gt ht₁_gt)
  exact ht₀_eq ▸ ht₀_sub

/-- **Corollary 3 (`\label{coro:linearincreasing}`, path-connected strict slope decrease)**: when
`γ ↦ |adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y)|` is antitone across `[γ₁, γ₂]`
(`0 ≤ γ₁ < γ₂`) with strictly smaller active set at `γ₂`, path continuity yields
`A(γ₂) ⊂ A(γ₁)` and strictly smaller `adaLassoSlope` at `γ₂`. -/
theorem coro_linearincreasing_slope_strict_anti {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (wMag wDeriv : Fin p → ℝ → ℝ)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂) {y : Fin n → ℝ}
    (hw : ∀ j : Fin p, 0 ≤ wMag j |multipleOlsEstimate X y j|)
    (hcard_anti : AntitoneOn (fun γ ↦ (adaLassoActiveSet
      (adaLassoAdaptiveEst X (fun z j ↦ wMag j |multipleOlsEstimate X z j|) γ y)).card)
      (Set.Icc γ₁ γ₂))
    (hcard_lt : (adaLassoActiveSet
        (adaLassoAdaptiveEst X (fun z j ↦ wMag j |multipleOlsEstimate X z j|) γ₂ y)).card <
      (adaLassoActiveSet
        (adaLassoAdaptiveEst X (fun z j ↦ wMag j |multipleOlsEstimate X z j|) γ₁ y)).card)
    (hsign₁ : ∀ j : Fin p, 0 ≤ Real.sign
      (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ₁ y j) *
      Real.sign (multipleOlsEstimate X y j))
    (hsign₂ : ∀ j : Fin p, 0 ≤ Real.sign
      (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ₂ y j) *
      Real.sign (multipleOlsEstimate X y j))
    (hLS : ∀ j ∈ adaLassoActiveSet
      (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ₁ y),
      multipleOlsEstimate X y j ≠ 0)
    (hw_neg : ∀ j ∈ adaLassoActiveSet
      (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ₁ y),
      wDeriv j |multipleOlsEstimate X y j| < 0) :
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    let βhat₁ := adaLassoAdaptiveEst X wFun γ₁ y
    let βhat₂ := adaLassoAdaptiveEst X wFun γ₂ y
    let βLS := multipleOlsEstimate X y
    let A₁ := adaLassoActiveSet βhat₁
    let A₂ := adaLassoActiveSet βhat₂
    A₂ ⊂ A₁ ∧
      adaLassoSlope X wDeriv A₂ βhat₂ βLS < adaLassoSlope X wDeriv A₁ βhat₁ βLS := by
  intro wFun βhat₁ βhat₂ βLS A₁ A₂
  have hanti' : AntitoneOn (fun γ ↦ (adaLassoActiveSet (adaLassoEst X y γ (wFun y))).card)
      (Set.Icc γ₁ γ₂) := by simpa only [adaLassoAdaptiveEst_apply] using hcard_anti
  have hsub_le : A₂ ⊆ A₁ := by
    simpa only [A₁, A₂, βhat₁, βhat₂, adaLassoAdaptiveEst_apply] using
      adaLassoActiveSet_subset_of_antitoneOn_card hX hw hγ₁ hγ hanti'
  have hsub : A₂ ⊂ A₁ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub_le, fun h ↦ by
    dsimp only [A₁, A₂, βhat₁, βhat₂] at h; rw [h] at hcard_lt; exact lt_irrefl _ hcard_lt⟩
  have hs₁ : ∀ j ∈ A₁, Real.sign (βhat₁ j) * Real.sign (βLS j) = 1 := fun j hj ↦
    sign_mul_sign_eq_one_of_nonneg (mem_adaLassoActiveSet_iff.mp hj) (hLS j hj) (hsign₁ j)
  have hs₂ : ∀ j ∈ A₂, Real.sign (βhat₂ j) * Real.sign (βLS j) = 1 := fun j hj ↦
    sign_mul_sign_eq_one_of_nonneg (mem_adaLassoActiveSet_iff.mp hj)
      (hLS j (hsub.subset hj)) (hsign₂ j)
  exact ⟨hsub, coro_linearincreasing_slope_strict_anti_of_ssubset hX wDeriv hsub hs₁ hs₂ hw_neg⟩

end Corollary3

/-! ### 3. Appendix B Corollaries 9 & 10: Exponential OLS Magnitude Weights -/

section AppendixBExpWeights
variable {n p : ℕ}

private theorem hasDerivAt_exp_neg_mul (α r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t)) (-α / Real.exp (α * r)) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -α * t) (-α) r := by
    simpa using (hasDerivAt_id r).const_mul (-α)
  convert h1.exp using 1; rw [div_eq_mul_inv, ← Real.exp_neg]; ring_nf

private theorem locallyLipschitz_exp_neg_mul_abs (α : ℝ) :
    LocallyLipschitz (fun t : ℝ ↦ Real.exp (-α * |t|)) := by
  have hlin : LipschitzWith (NNReal.mk |α| (abs_nonneg α)) (fun t : ℝ ↦ -α * |t|) :=
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub t₁ t₂) (abs_nonneg α)
  exact Real.contDiff_exp.locallyLipschitz.comp hlin.locallyLipschitz

private theorem exp_wDeriv_growth (α : ℝ) (hα : 0 < α) (_j : Fin p) :
    ∃ Cw : ℝ, ∃ kw : ℕ, ∀ r > 0, |-α / Real.exp (α * r)| ≤ Cw * (1 + r ^ kw) :=
  ⟨α, 0, fun r hr ↦ by
    rw [abs_div, abs_neg, abs_of_pos hα, abs_of_pos (Real.exp_pos _), pow_zero]
    exact (div_le_self hα.le (Real.one_le_exp (mul_pos hα hr).le)).trans (by linarith)⟩

private theorem sum_exp_nonortho_simpl {X : Matrix (Fin n) (Fin p) ℝ} (α γ : ℝ)
    (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → Fin p → ℝ := fun z j ↦ Real.exp (-α * |multipleOlsEstimate X z j|)
    let βhat := adaLassoAdaptiveEst X wFun γ y; let βLS := multipleOlsEstimate X y
    let A := adaLassoActiveSet βhat
    adaLassoDofEst X (fun _ r ↦ Real.exp (-α * r)) (fun _ r ↦ -α / Real.exp (α * r)) γ y =
      (A.card : ℝ) + γ * α * ∑ j : A,
        Real.sign (βhat j.1) * (Real.sign (βLS j.1) / Real.exp (α * |βLS j.1|)) *
          (gramMatrix (activeDesignSubmatrix X A))⁻¹
            (activeOrderIso A j) (activeOrderIso A j) := by
  intro wFun βhat βLS A; rw [adaLassoDofEst_apply]
  have hsum : (∑ j : A, Real.sign (βhat j.1) * Real.sign (βLS j.1) *
      (-α / Real.exp (α * |βLS j.1|)) *
      (gramMatrix (activeDesignSubmatrix X A))⁻¹ (activeOrderIso A j) (activeOrderIso A j)) =
      -α * ∑ j : A, Real.sign (βhat j.1) * (Real.sign (βLS j.1) / Real.exp (α * |βLS j.1|)) *
      (gramMatrix (activeDesignSubmatrix X A))⁻¹ (activeOrderIso A j) (activeOrderIso A j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change (A.card : ℝ) - γ * ∑ j : A, Real.sign (βhat j.1) * Real.sign (βLS j.1) *
      (-α / Real.exp (α * |βLS j.1|)) *
      (gramMatrix (activeDesignSubmatrix X A))⁻¹ (activeOrderIso A j) (activeOrderIso A j) = _
  rw [hsum]; ring

/-- **Corollary 9 (`\label{coro:df_adalasso_ortho_exp}`, pointwise Fréchet divergence)**:
for `gramMatrix X = 1` and weights `w_j = exp (-α * |β̂_j^{LS}|)`, the Stein divergence at any
regular response `y` equals `|A| + γ ∑_{j ∈ A} α / exp (α * |β̂_j^{LS}|)`. -/
theorem coro_df_adalasso_ortho_exp_fderiv {X : Matrix (Fin n) (Fin p) ℝ}
    (hortho : gramMatrix X = 1) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) {y : Fin n → ℝ}
    (hreg : IsRegularAdaLasso X y γ (fun j ↦ Real.exp (-α * |multipleOlsEstimate X y j|))) :
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ Real.exp (-α * |multipleOlsEstimate X z j|)
    let A := adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y)
    DifferentiableAt ℝ (adaLassoAdaptiveFitted X wFun γ) y ∧
      steinDivergence (fun z : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ z.ofLp)) (WithLp.toLp 2 y) =
        (A.card : ℝ) + γ * ∑ j ∈ A, α / Real.exp (α * |multipleOlsEstimate X y j|) := by
  intro wFun A
  obtain ⟨hdiff, hdiv⟩ := thm_df_adalasso_ortho_general_weights_fderiv hortho
    (wMag := fun _ r ↦ Real.exp (-α * r)) (wDeriv := fun _ r ↦ -α / Real.exp (α * r))
    hγ (fun _ _ _ ↦ (Real.exp_pos _).le) hreg
    (fun j _ ↦ (Real.continuous_exp.comp (continuous_const.mul
      (continuous_abs.comp (continuous_multipleOlsEstimate_coord X j)))).continuousAt)
    (fun j _ ↦ hasDerivAt_exp_neg_mul α |multipleOlsEstimate X y j|)
  refine ⟨hdiff, hdiv.trans ?_⟩
  change (A.card : ℝ) - γ * ∑ j ∈ A, (-α / Real.exp (α * |multipleOlsEstimate X y j|)) = _
  simp_rw [neg_div, Finset.sum_neg_distrib]; ring

/-- **Corollary 9 (`\label{coro:df_adalasso_ortho_exp}`, Gaussian Stein unbiasedness)**:
under `gramMatrix X = 1`, `0 < σ`, `0 < γ`, and `0 < α`,
`|A| + γ ∑_{j ∈ A} α / exp (α |β̂_j^{LS}|)` is an exact unbiased estimator of
`effectiveDegreesOfFreedom`. -/
theorem coro_df_adalasso_ortho_exp_unbiased {X : Matrix (Fin n) (Fin p) ℝ}
    (hortho : gramMatrix X = 1) (β₀ : Fin p → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {γ : ℝ} (hγ : 0 < γ) {α : ℝ} (hα : 0 < α) :
    let μ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X *ᵥ β₀)
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ Real.exp (-α * |multipleOlsEstimate X z j|)
    effectiveDegreesOfFreedom μ σ
      (fun y ↦ WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ y.ofLp)) =
      ∫ y, ((adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y.ofLp)).card +
        γ * ∑ j ∈ adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y.ofLp),
          α / Real.exp (α * |multipleOlsEstimate X y.ofLp j|))
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  intro μ wFun
  rw [thm_df_adalasso_ortho_general_weights_unbiased hortho β₀ hσ hγ
    (wMag := fun _ r ↦ Real.exp (-α * r)) (wDeriv := fun _ r ↦ -α / Real.exp (α * r))
    (fun _ _ _ ↦ (Real.exp_pos _).le) (fun _ ↦ locallyLipschitz_exp_neg_mul_abs α)
    (fun _ r _ ↦ hasDerivAt_exp_neg_mul α r) (exp_wDeriv_growth α hα)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp_rw [neg_div, Finset.sum_neg_distrib]; ring

/-- **Corollary 10 (`\label{coro:df_adalasso_nonortho_exp}`, pointwise Fréchet divergence)**:
for a full-column-rank design `X` and weights `w_j = exp (-α * |β̂_j^{LS}|)`, the Stein
divergence at any regular response `y` with nonzero active OLS coordinates equals
`|A| + γ α ∑_{j ∈ A} sgn(β̂_j) (sgn(β̂_j^{LS}) / exp (α |β̂_j^{LS}|)) [(X_Aᵀ X_A)⁻¹]_{π(j)}`.
-/
theorem coro_df_adalasso_nonortho_exp_fderiv {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) {y : Fin n → ℝ}
    (hreg : IsRegularAdaLasso X y γ (fun j ↦ Real.exp (-α * |multipleOlsEstimate X y j|)))
    (hLS_act : ∀ j ∈ adaLassoActiveSet
      (adaLassoAdaptiveEst X (fun z k ↦ Real.exp (-α * |multipleOlsEstimate X z k|)) γ y),
      multipleOlsEstimate X y j ≠ 0) :
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ Real.exp (-α * |multipleOlsEstimate X z j|)
    let βhat := adaLassoAdaptiveEst X wFun γ y; let βLS := multipleOlsEstimate X y
    let A := adaLassoActiveSet βhat
    DifferentiableAt ℝ (adaLassoAdaptiveFitted X wFun γ) y ∧
      steinDivergence (fun z : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ z.ofLp)) (WithLp.toLp 2 y) =
        (A.card : ℝ) + γ * α * ∑ j : A,
          Real.sign (βhat j.1) * (Real.sign (βLS j.1) / Real.exp (α * |βLS j.1|)) *
            (gramMatrix (activeDesignSubmatrix X A))⁻¹
              (activeOrderIso A j) (activeOrderIso A j) := by
  obtain ⟨_, hdiff, hdiv⟩ := thm_df_adalasso_general_weights_fderiv hX hγ
    (wMag := fun _ r ↦ Real.exp (-α * r)) (wDeriv := fun _ r ↦ -α / Real.exp (α * r))
    (fun _ _ _ ↦ (Real.exp_pos _).le) hreg
    (fun j _ ↦ (Real.continuous_exp.comp (continuous_const.mul
      (continuous_abs.comp (continuous_multipleOlsEstimate_coord X j)))).continuousAt) hLS_act
    (fun j _ ↦ hasDerivAt_exp_neg_mul α |multipleOlsEstimate X y j|)
  exact ⟨hdiff, hdiv.trans (sum_exp_nonortho_simpl α γ y)⟩

/-- **Corollary 10 (`\label{coro:df_adalasso_nonortho_exp}`, Gaussian Stein unbiasedness)**:
under full column rank `Function.Injective X.mulVec`, `0 < σ`, `0 < γ`, and `0 < α`, the
exponential-weight Adaptive Lasso degrees-of-freedom estimator is exact and unbiased for
`effectiveDegreesOfFreedom`. -/
theorem coro_df_adalasso_nonortho_exp_unbiased {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (β₀ : Fin p → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {γ : ℝ} (hγ : 0 < γ) {α : ℝ} (hα : 0 < α) :
    let μ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X *ᵥ β₀)
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ Real.exp (-α * |multipleOlsEstimate X z j|)
    effectiveDegreesOfFreedom μ σ
      (fun y ↦ WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ y.ofLp)) =
      ∫ y, (let βhat := adaLassoAdaptiveEst X wFun γ y.ofLp
        let βLS := multipleOlsEstimate X y.ofLp
        let A := adaLassoActiveSet βhat
        (A.card : ℝ) + γ * α * ∑ j : A,
          Real.sign (βhat j.1) * (Real.sign (βLS j.1) / Real.exp (α * |βLS j.1|)) *
            (gramMatrix (activeDesignSubmatrix X A))⁻¹
              (activeOrderIso A j) (activeOrderIso A j))
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  intro μ wFun
  rw [thm_df_adalasso_general_weights_unbiased hX β₀ hσ hγ
    (wMag := fun _ r ↦ Real.exp (-α * r)) (wDeriv := fun _ r ↦ -α / Real.exp (α * r))
    (fun _ _ _ ↦ (Real.exp_pos _).le) (fun _ ↦ locallyLipschitz_exp_neg_mul_abs α)
    (fun _ r _ ↦ hasDerivAt_exp_neg_mul α r) (exp_wDeriv_growth α hα)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ sum_exp_nonortho_simpl α γ y.ofLp)

end AppendixBExpWeights

end Papers.arxiv_2511_21595
