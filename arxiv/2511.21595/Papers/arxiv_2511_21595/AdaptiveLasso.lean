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
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Bases
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Degrees of Freedom of Adaptive Lasso

Formalization of Section 2.1 (`secs/2_theory.tex`, Theorem 1) and Appendix A
(`secs/5_appendix_A.tex`, proof of Theorem 1) of Mauro Bernardi, Antonio Canale, and Marco
Stefanucci, *"Degrees of Freedom in Penalized Regression: Model Selection with Adaptive
Penalties"*, `arXiv:2511.21595v3`, proved under standard Lean axioms. Corollaries 1--3 and
Appendix B Corollaries 9--10 live in `Papers.«arxiv-2511.21595».AdaptiveLassoCorollaries`.

## Main declarations

- `adaLassoEst_of_orthonormal`, `adaLasso_orthonormal_sign_concordance`,
  `adaLassoDofEst_of_orthonormal`, `activeProj_dotProduct_eq_inv_gramMatrix_diag`: orthonormal
  soft-thresholding sign concordance and active column-selection inner-product identity.
- `ae_multipleOlsEstimate_ne_zero`, `ae_fderiv_coord_eq_zero_of_eq_zero`,
  `effectiveDegreesOfFreedom_adaLasso_of_ae_reg`: Gaussian almost-everywhere regularity and Stein
  unbiasedness bridge for locally Lipschitz Adaptive Lasso extensions.
- `thm_df_adalasso_general_weights_fderiv`, `thm_df_adalasso_ortho_general_weights_fderiv`,
  `thm_df_adalasso_general_weights_unbiased`, `thm_df_adalasso_ortho_general_weights_unbiased`:
  Theorem 1 pointwise Fréchet divergence and Gaussian Stein unbiasedness for general weights.
- `thm1_adalasso_signed_eval_counterexample`: full-rank orthonormal witness separating
  magnitude-evaluated $w_j'(|\hat{\beta}_j^{\mathsf{LS}}|)$ from signed evaluation at
  $\hat{\beta}_j^{\mathsf{LS}} < 0$.

## Source correspondence

- `\label{th:df_adalasso_general_weights}` (`secs/2_theory.tex:19-41`,
  `secs/5_appendix_A.tex:7-74`): `thm_df_adalasso_general_weights_fderiv`,
  `thm_df_adalasso_ortho_general_weights_fderiv`, `thm_df_adalasso_general_weights_unbiased`,
  `thm_df_adalasso_ortho_general_weights_unbiased`.

## Formalization notes

- In `\label{th:df_adalasso_general_weights}` (`secs/2_theory.tex:32,37`), the derivative factor
  is printed with evaluation point $z = \hat{\beta}_j^{\mathsf{LS}}$, whereas the adaptive weight
  $w_j(|\hat{\beta}_j^{\mathsf{LS}}|)$ evaluates $w_j'$ at $|\hat{\beta}_j^{\mathsf{LS}}|$ (as in
  Appendix B `secs/6_appendix_B.tex:25,50`). `thm1_adalasso_signed_eval_counterexample` exhibits a
  full-rank orthonormal witness where $\hat{\beta}_0^{\mathsf{LS}} < 0$ separates them (see also
  `Papers/arxiv-2511.21595/README.md` (`## Formalization Notes`)).
-/

public section

namespace Papers.arxiv_2511_21595

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Orthonormal Sign Concordance and Active Submatrix Selection Identities -/

section OrthonormalAndSelection
variable {n p : ℕ}

/-- Round-trip cancellation `(S.orderIsoOfFin rfl (activeOrderIso S ⟨j, hj⟩)).1 = j`. -/
theorem orderIsoOfFin_activeOrderIso {p : ℕ} (S : Finset (Fin p)) {j : Fin p}
    (hj : j ∈ S) : (S.orderIsoOfFin rfl (activeOrderIso S ⟨j, hj⟩)).1 = j := by
  rw [activeOrderIso_apply]
  exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)

private theorem sign_mul_sign_eq_one_of_nonneg {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 0 ≤ Real.sign a * Real.sign b) : Real.sign a * Real.sign b = 1 := by
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb]; norm_num
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb] at h; norm_num at h
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb] at h; norm_num at h
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb]; norm_num

/-- An orthonormal design `gramMatrix X = 1` has full column rank (`Function.Injective X.mulVec`).
-/
theorem injective_mulVec_of_gramMatrix_eq_one {X : Matrix (Fin n) (Fin p) ℝ}
    (hortho : gramMatrix X = 1) : Function.Injective X.mulVec := by
  rw [← isUnit_det_gramMatrix_iff_injective, hortho, Matrix.det_one]; exact isUnit_one

/-- Under `gramMatrix X = 1`, `multipleOlsEstimate X y = Xᵀ *ᵥ y`. -/
theorem multipleOlsEstimate_of_orthonormal {X : Matrix (Fin n) (Fin p) ℝ}
    (hortho : gramMatrix X = 1) (y : Fin n → ℝ) :
    multipleOlsEstimate X y = Xᵀ *ᵥ y := by
  rw [multipleOlsEstimate_def, hortho, inv_one, Matrix.one_mulVec]

private theorem dual_residual_of_orthonormal {X : Matrix (Fin n) (Fin p) ℝ}
    (hortho : gramMatrix X = 1) (y : Fin n → ℝ) (β : Fin p → ℝ) :
    Xᵀ *ᵥ (y - X *ᵥ β) = multipleOlsEstimate X y - β := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← gramMatrix_def, hortho, Matrix.one_mulVec,
    multipleOlsEstimate_of_orthonormal hortho]

/-- Under `gramMatrix X = 1`, `0 ≤ γ`, and nonnegative weights `0 ≤ w j`, `adaLassoEst X y γ w`
equals coordinatewise soft-thresholding of `multipleOlsEstimate X y`. -/
theorem adaLassoEst_of_orthonormal {X : Matrix (Fin n) (Fin p) ℝ} (hortho : gramMatrix X = 1)
    (y : Fin n → ℝ) {γ : ℝ} {w : Fin p → ℝ} (hγ : 0 ≤ γ) (hw : ∀ j, 0 ≤ w j) (j : Fin p) :
    adaLassoEst X y γ w j =
      Real.sign (multipleOlsEstimate X y j) * max (|multipleOlsEstimate X y j| - γ * w j) 0 := by
  have hX := injective_mulVec_of_gramMatrix_eq_one hortho
  set β := adaLassoEst X y γ w; set z := multipleOlsEstimate X y
  obtain ⟨hk_act, hk_in⟩ :=
    (isAdaLassoKKT_iff X y γ w β).mp ((eq_adaLassoEst_iff_kkt (y := y) hX hγ hw β).mp rfl)
  have hγw : 0 ≤ γ * w j := mul_nonneg hγ (hw j)
  by_cases h0 : β j = 0
  · have hi := hk_in j h0
    rw [dual_residual_of_orthonormal hortho, Pi.sub_apply, h0, sub_zero] at hi
    rw [h0, max_eq_right (by linarith), mul_zero]
  · have ha := hk_act j h0; rw [dual_residual_of_orthonormal hortho, Pi.sub_apply] at ha
    rcases lt_or_gt_of_ne h0 with hn | hp
    · rw [Real.sign_of_neg hn] at ha; have hz : z j < 0 := by linarith
      rw [Real.sign_of_neg hz, abs_of_neg hz, max_eq_left (by linarith)]; linarith
    · rw [Real.sign_of_pos hp] at ha; have hz : 0 < z j := by linarith
      rw [Real.sign_of_pos hz, abs_of_pos hz, max_eq_left (by linarith)]; linarith

/-- Under `gramMatrix X = 1`, `0 ≤ γ`, and `0 ≤ w j`, predictor `j` is active if and only if
`γ * w j < |multipleOlsEstimate X y j|`. -/
theorem mem_adaLassoActiveSet_of_orthonormal_iff {X : Matrix (Fin n) (Fin p) ℝ}
    (hortho : gramMatrix X = 1) (y : Fin n → ℝ) {γ : ℝ} {w : Fin p → ℝ} (hγ : 0 ≤ γ)
    (hw : ∀ j, 0 ≤ w j) (j : Fin p) :
    j ∈ adaLassoActiveSet (adaLassoEst X y γ w) ↔ γ * w j < |multipleOlsEstimate X y j| := by
  rw [mem_adaLassoActiveSet_iff, adaLassoEst_of_orthonormal hortho y hγ hw j]
  have hγw : 0 ≤ γ * w j := mul_nonneg hγ (hw j)
  refine ⟨fun hne ↦ by
      by_contra h; rw [max_eq_right (by linarith), mul_zero] at hne; exact hne rfl,
    fun hlt ↦ ?_⟩
  have hz : multipleOlsEstimate X y j ≠ 0 := fun h ↦ by rw [h, abs_zero] at hlt; linarith
  have hs : Real.sign (multipleOlsEstimate X y j) ≠ 0 := fun hs0 ↦ by
    rcases lt_or_gt_of_ne hz with hn | hp
    · rw [Real.sign_of_neg hn] at hs0; norm_num at hs0
    · rw [Real.sign_of_pos hp] at hs0; norm_num at hs0
  rw [max_eq_left (by linarith)]; exact mul_ne_zero hs (by linarith)

/-- Orthonormal active-set sign concordance: for every active coordinate `j`,
`γ * w j < |multipleOlsEstimate X y j|`, `multipleOlsEstimate X y j ≠ 0`,
`Real.sign (adaLassoEst X y γ w j) = Real.sign (multipleOlsEstimate X y j)`, and their sign
product equals `1`. -/
theorem adaLasso_orthonormal_sign_concordance {X : Matrix (Fin n) (Fin p) ℝ}
    (hortho : gramMatrix X = 1) (y : Fin n → ℝ) {γ : ℝ} {w : Fin p → ℝ} (hγ : 0 ≤ γ)
    (hw : ∀ j, 0 ≤ w j) {j : Fin p} (hj : j ∈ adaLassoActiveSet (adaLassoEst X y γ w)) :
    γ * w j < |multipleOlsEstimate X y j| ∧ multipleOlsEstimate X y j ≠ 0 ∧
      Real.sign (adaLassoEst X y γ w j) = Real.sign (multipleOlsEstimate X y j) ∧
      Real.sign (adaLassoEst X y γ w j) * Real.sign (multipleOlsEstimate X y j) = 1 := by
  have hlt := (mem_adaLassoActiveSet_of_orthonormal_iff hortho y hγ hw j).mp hj
  have hγw : 0 ≤ γ * w j := mul_nonneg hγ (hw j)
  have hz : multipleOlsEstimate X y j ≠ 0 := fun h ↦ by rw [h, abs_zero] at hlt; linarith
  have hseq : Real.sign (adaLassoEst X y γ w j) = Real.sign (multipleOlsEstimate X y j) := by
    rw [adaLassoEst_of_orthonormal hortho y hγ hw j, max_eq_left (sub_pos.mpr hlt).le]
    rcases lt_or_gt_of_ne hz with hn | hp
    · rw [Real.sign_of_neg hn, Real.sign_of_neg (by nlinarith)]
    · rw [Real.sign_of_pos hp, Real.sign_of_pos (by nlinarith)]
  exact ⟨hlt, hz, hseq,
    by rw [hseq]; exact sign_mul_sign_eq_one_of_nonneg hz hz (mul_self_nonneg _)⟩

/-- Under `gramMatrix X = 1`, `gramMatrix (activeDesignSubmatrix X A) = 1` for every `A`. -/
theorem gramMatrix_activeDesignSubmatrix_of_orthonormal {X : Matrix (Fin n) (Fin p) ℝ}
    (hortho : gramMatrix X = 1) (A : Finset (Fin p)) :
    gramMatrix (activeDesignSubmatrix X A) = 1 := by
  ext i₁ i₂
  have hinj : (A.orderIsoOfFin rfl i₁).1 = (A.orderIsoOfFin rfl i₂).1 ↔ i₁ = i₂ :=
    (Subtype.val_injective.comp (A.orderIsoOfFin rfl).injective).eq_iff
  simpa only [gramMatrix_apply, activeDesignSubmatrix_apply, Matrix.one_apply, hinj] using
    congr_fun (congr_fun hortho (A.orderIsoOfFin rfl i₁).1) (A.orderIsoOfFin rfl i₂).1

/-- Under `gramMatrix X = 1`, every diagonal entry of `(gramMatrix (activeDesignSubmatrix X A))⁻¹`
equals `1`. -/
theorem inv_gramMatrix_activeDesignSubmatrix_of_orthonormal {X : Matrix (Fin n) (Fin p) ℝ}
    (hortho : gramMatrix X = 1) (A : Finset (Fin p)) (i : Fin A.card) :
    (gramMatrix (activeDesignSubmatrix X A))⁻¹ i i = 1 := by
  rw [gramMatrix_activeDesignSubmatrix_of_orthonormal hortho A, inv_one, Matrix.one_apply_eq]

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

/-- Under an orthonormal design `gramMatrix X = 1`, `0 ≤ γ`, and nonnegative magnitude weights,
`adaLassoDofEst` simplifies to `|A| - γ ∑_{j ∈ A} w_j'(|β̂_j^{LS}|)`. -/
theorem adaLassoDofEst_of_orthonormal {X : Matrix (Fin n) (Fin p) ℝ} (hortho : gramMatrix X = 1)
    (wMag wDeriv : Fin p → ℝ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (hw : ∀ j r, 0 ≤ r → 0 ≤ wMag j r)
    (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    let A := adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y)
    adaLassoDofEst X wMag wDeriv γ y =
      (A.card : ℝ) - γ * ∑ j ∈ A, wDeriv j |multipleOlsEstimate X y j| := by
  intro wFun A; rw [adaLassoDofEst_apply]; congr 2
  exact sum_orthonormal_active_eq hortho wFun hγ (fun _ k ↦ hw k _ (abs_nonneg _)) y
    (fun j ↦ wDeriv j |multipleOlsEstimate X y j|)

/-- Active column-selection inner-product identity (`secs/5_appendix_A.tex:65-67`): for full-rank
`X`, `P = X * (gramMatrix X)⁻¹`, and `P_A = X_A * (gramMatrix X_A)⁻¹`, the inner product of column
`j` of `P` with column `π(j)` of `P_A` equals `[(X_Aᵀ X_A)⁻¹]_{π(j), π(j)}`. -/
theorem activeProj_dotProduct_eq_inv_gramMatrix_diag {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (A : Finset (Fin p)) (j : A) :
    let P := X * (gramMatrix X)⁻¹; let X_A := activeDesignSubmatrix X A
    let P_A := X_A * (gramMatrix X_A)⁻¹
    (fun k : Fin n ↦ P k j.1) ⬝ᵥ (fun k : Fin n ↦ P_A k (activeOrderIso A j)) =
      (gramMatrix X_A)⁻¹ (activeOrderIso A j) (activeOrderIso A j) := by
  intro P X_A P_A
  have hX_unit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hXtP : ∀ i : Fin A.card, (X_Aᵀ *ᵥ fun k ↦ P k j.1) i =
      if i = activeOrderIso A j then 1 else 0 := fun i ↦ by
    have hlhs : (X_Aᵀ *ᵥ fun k ↦ P k j.1) i =
        (gramMatrix X * (gramMatrix X)⁻¹) (A.orderIsoOfFin rfl i).1 j.1 := by
      simp only [X_A, P, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        activeDesignSubmatrix_apply, Matrix.mul_apply, gramMatrix_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        by ring
    rw [hlhs, Matrix.mul_nonsing_inv _ hX_unit, Matrix.one_apply]
    refine if_congr ?_ rfl rfl
    rw [← Subtype.ext_iff, activeOrderIso_apply]
    exact ⟨fun h ↦ h ▸ ((A.orderIsoOfFin rfl).symm_apply_apply i).symm,
      fun h ↦ h ▸ (A.orderIsoOfFin rfl).apply_symm_apply j⟩
  have hcol_PA : (fun k : Fin n ↦ P_A k (activeOrderIso A j)) =
      X_A *ᵥ fun m ↦ (gramMatrix X_A)⁻¹ m (activeOrderIso A j) := by
    ext k; simp [P_A, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hcol_PA, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; simp [dotProduct, hXtP]

end OrthonormalAndSelection

/-! ### 2. Theorem 1: Pointwise Fréchet Divergence, Stein Unbiasedness, and Counterexample -/

section Theorem1
variable {n p : ℕ}

private theorem proj_transpose_mulVec_eq_multipleOlsEstimate {κ : Type*} [Fintype κ]
    [DecidableEq κ] (X : Matrix (Fin n) κ ℝ) (z : Fin n → ℝ) :
    (X * (gramMatrix X)⁻¹)ᵀ *ᵥ z = multipleOlsEstimate X z := by
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, gramMatrix_transpose,
    ← Matrix.mulVec_mulVec, multipleOlsEstimate_def]

private noncomputable def olsCoordCLM {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (j : κ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).comp
    (Matrix.toEuclideanLin (X * (gramMatrix X)⁻¹)ᵀ).toContinuousLinearMap

private theorem olsCoordCLM_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (j : κ) (z : EuclideanSpace ℝ (Fin n)) :
    olsCoordCLM X j z = multipleOlsEstimate X z.ofLp j := by
  change ((X * (gramMatrix X)⁻¹)ᵀ *ᵥ z.ofLp) j = _
  rw [proj_transpose_mulVec_eq_multipleOlsEstimate]

private theorem hasDerivAt_abs_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt abs (Real.sign x) x := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · rw [Real.sign_of_neg hn]
    exact (hasDerivAt_id x).neg.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hn) fun _ h ↦ abs_of_neg h)
  · rw [Real.sign_of_pos hp]
    exact (hasDerivAt_id x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hp) fun _ h ↦ abs_of_pos h)

private theorem abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h]; norm_num
  · simp
  · rw [Real.sign_of_pos h]; norm_num

/-- Coordinatewise continuity of the OLS estimator `z ↦ multipleOlsEstimate X z j`. -/
theorem continuous_multipleOlsEstimate_coord {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (j : κ) :
    Continuous (fun z : Fin n → ℝ ↦ multipleOlsEstimate X z j) := by
  simp_rw [← proj_transpose_mulVec_eq_multipleOlsEstimate]
  exact (continuous_apply j).comp
    (Matrix.toLin' (X * (gramMatrix X)⁻¹)ᵀ).continuous_of_finiteDimensional

private theorem ofLp_sum {α ι : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ ι) (i : ι) : (∑ a ∈ s, f a).ofLp i = ∑ a ∈ s, (f a).ofLp i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem toLp_sum {α ι : Type*} (s : Finset α) (f : α → ι → ℝ) :
    WithLp.toLp 2 (∑ a ∈ s, f a) = ∑ a ∈ s, WithLp.toLp 2 (f a) := by
  ext i; rw [ofLp_sum]; simp

private theorem hasFDerivAt_wMag_abs_ols {X : Matrix (Fin n) (Fin p) ℝ}
    {wMag : Fin p → ℝ → ℝ} {y : EuclideanSpace ℝ (Fin n)} {j : Fin p} {wd s : ℝ}
    (hLS : multipleOlsEstimate X y.ofLp j ≠ 0)
    (hderiv : HasDerivAt (wMag j) wd |multipleOlsEstimate X y.ofLp j|) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ wMag j |multipleOlsEstimate X z.ofLp j| * s)
      ((s * Real.sign (multipleOlsEstimate X y.ofLp j) * wd) • olsCoordCLM X j) y := by
  have h1d : HasDerivAt (fun t : ℝ ↦ wMag j |t|)
      (wd * Real.sign (multipleOlsEstimate X y.ofLp j)) (olsCoordCLM X j y) := by
    rw [olsCoordCLM_apply]; exact hderiv.comp _ (hasDerivAt_abs_ne_zero hLS)
  have hfd : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦ wMag j |multipleOlsEstimate X z.ofLp j|)
      ((wd * Real.sign (multipleOlsEstimate X y.ofLp j)) • olsCoordCLM X j) y := by
    simpa only [Function.comp_def, olsCoordCLM_apply] using
      h1d.comp_hasFDerivAt y (olsCoordCLM X j).hasFDerivAt
  convert hfd.mul_const s using 1; ext; simp; ring

private theorem vecNorm_coord_le {p : ℕ} (v : Fin p → ℝ) (k : Fin p) : |v k| ≤ vecNorm v := by
  have hsq : v k ^ 2 ≤ vecNorm v ^ 2 := by
    rw [vecNorm_sq]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  rw [← sq_abs] at hsq; nlinarith [abs_nonneg (v k), vecNorm_nonneg v]

private theorem eventually_sign_eq_of_continuousAt_ne_zero {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} {a : α} (hc : ContinuousAt f a) (hne : f a ≠ 0) :
    ∀ᶠ z in 𝓝 a, f z ≠ 0 ∧ Real.sign (f z) = Real.sign (f a) := by
  rcases lt_or_gt_of_ne hne with hn | hp
  · filter_upwards [hc.eventually (Iio_mem_nhds hn)] with z hz
    exact ⟨hz.ne, by rw [Real.sign_of_neg hz, Real.sign_of_neg hn]⟩
  · filter_upwards [hc.eventually (Ioi_mem_nhds hp)] with z hz
    exact ⟨hz.ne', by rw [Real.sign_of_pos hz, Real.sign_of_pos hp]⟩

private theorem continuousAt_adaLassoAdaptiveEst {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {wFun : (Fin n → ℝ) → (Fin p → ℝ)} {γ : ℝ}
    (hγ : 0 ≤ γ) (hw : ∀ z j, 0 ≤ wFun z j) {y : Fin n → ℝ}
    (hcont : ∀ j : Fin p, ContinuousAt (fun z ↦ wFun z j) y) :
    ContinuousAt (adaLassoAdaptiveEst X wFun γ) y := by
  obtain ⟨C, hC_pos, hlip⟩ := exists_lipschitz_adaLassoEst hX
  rw [continuousAt_pi]; intro k; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let rhs : (Fin n → ℝ) → ℝ := fun z ↦
    C * (vecNorm (z - y) + ∑ j : Fin p, |γ * wFun z j - γ * wFun y j|)
  have hc : Continuous (fun z : Fin n → ℝ ↦ vecNorm (z - y)) := by
    simp_rw [vecNorm_apply]
    exact continuous_norm.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_id.sub continuous_const))
  have hsum : ContinuousAt (fun z ↦ ∑ j : Fin p, |γ * wFun z j - γ * wFun y j|) y := by
    classical
    have hc' : ∀ s : Finset (Fin p),
        ContinuousAt (fun z ↦ ∑ j ∈ s, |γ * wFun z j - γ * wFun y j|) y := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact (continuous_abs.continuousAt.comp
          ((continuousAt_const.mul (hcont j)).sub continuousAt_const)).add ih
    exact hc' Finset.univ
  have htend : Tendsto rhs (𝓝 y) (𝓝 0) :=
    (by simp [rhs] : rhs y = 0) ▸ (continuousAt_const.mul (hc.continuousAt.add hsum)).tendsto
  filter_upwards [Metric.tendsto_nhds.mp htend ε hε] with z hz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_pos.le (add_nonneg (vecNorm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))] at hz
  have hb : vecNorm (adaLassoAdaptiveEst X wFun γ z - adaLassoAdaptiveEst X wFun γ y) ≤ rhs z :=
    by rw [adaLassoAdaptiveEst_apply, adaLassoAdaptiveEst_apply]
       exact hlip z y γ γ (wFun z) (wFun y) hγ hγ (hw z) (hw y)
  rw [Real.dist_eq]; exact ((vecNorm_coord_le _ k).trans hb).trans_lt hz

private theorem active_fitted_eq_of_kkt {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {z : Fin n → ℝ} {γ : ℝ} {w : Fin p → ℝ}
    (hγ : 0 ≤ γ) (hw : ∀ j, 0 ≤ w j) {A : Finset (Fin p)} {s : Fin p → ℝ}
    (hact : adaLassoActiveSet (adaLassoEst X z γ w) = A)
    (hsign : ∀ j ∈ A, Real.sign (adaLassoEst X z γ w j) = s j) :
    adaLassoFitted X z γ w =
      (activeDesignSubmatrix X A * (gramMatrix (activeDesignSubmatrix X A))⁻¹ *
          (activeDesignSubmatrix X A)ᵀ) *ᵥ z -
        γ • ∑ j : A, (w j.1 * s j.1) • fun k : Fin n ↦
          (activeDesignSubmatrix X A * (gramMatrix (activeDesignSubmatrix X A))⁻¹) k
            (activeOrderIso A j) := by
  set β := adaLassoEst X z γ w; set X_A := activeDesignSubmatrix X A
  set G_A := gramMatrix X_A; set P_A := X_A * G_A⁻¹
  have hGA_unit : IsUnit G_A.det := isUnit_det_gramMatrix_activeDesignSubmatrix hX A
  obtain ⟨hkkt_act, _⟩ :=
    (isAdaLassoKKT_iff X z γ w β).mp ((eq_adaLassoEst_iff_kkt (y := z) hX hγ hw β).mp rfl)
  let β_A : Fin A.card → ℝ := fun i ↦ β (A.orderIsoOfFin rfl i).1
  have hfit_eq : X_A *ᵥ β_A = X *ᵥ β := activeDesignSubmatrix_mulVec_of_support X fun j hj ↦ by
    rw [← hact, mem_adaLassoActiveSet_iff, not_not] at hj; exact hj
  let v_A : Fin A.card → ℝ := fun i ↦ w (A.orderIsoOfFin rfl i).1 * s (A.orderIsoOfFin rfl i).1
  have hfoc : G_A *ᵥ β_A = X_Aᵀ *ᵥ z - γ • v_A := by
    ext i; let j := (A.orderIsoOfFin rfl i).1; have hjA : j ∈ A := (A.orderIsoOfFin rfl i).2
    have hk := hkkt_act j (by rwa [← hact, mem_adaLassoActiveSet_iff] at hjA)
    rw [← hfit_eq, hsign j hjA] at hk
    have hdual : (X_Aᵀ *ᵥ (z - X_A *ᵥ β_A)) i = (Xᵀ *ᵥ (z - X_A *ᵥ β_A)) j := by
      simp [X_A, j, Matrix.mulVec, dotProduct]
    rw [← hdual, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec] at hk
    simp only [G_A, gramMatrix_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v_A] at hk ⊢
    linarith
  have hβ_A_eq : β_A = G_A⁻¹ *ᵥ (X_Aᵀ *ᵥ z) - γ • (G_A⁻¹ *ᵥ v_A) := by
    rw [← Matrix.one_mulVec β_A, ← Matrix.nonsing_inv_mul _ hGA_unit, ← Matrix.mulVec_mulVec,
      hfoc, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hsum_PA : P_A *ᵥ v_A =
      ∑ j : A, (w j.1 * s j.1) • fun k : Fin n ↦ P_A k (activeOrderIso A j) := by
    ext k; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← (activeOrderIso A).toEquiv.sum_comp (fun i : Fin A.card ↦ P_A k i * v_A i)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [v_A]; rw [OrderIso.coe_toEquiv, orderIsoOfFin_activeOrderIso A j.2]; ring
  rw [adaLassoFitted_def, ← hfit_eq, hβ_A_eq, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc X_A G_A⁻¹ X_Aᵀ,
    Matrix.mulVec_mulVec]
  change (X_A * (G_A⁻¹ * X_Aᵀ)) *ᵥ z - γ • (P_A *ᵥ v_A) = _
  rw [← Matrix.mul_assoc X_A G_A⁻¹ X_Aᵀ, hsum_PA]

private noncomputable def localAdaLassoCLM (X : Matrix (Fin n) (Fin p) ℝ)
    (wDeriv : Fin p → ℝ → ℝ) (γ : ℝ) (y : Fin n → ℝ) (A : Finset (Fin p)) (s : Fin p → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let X_A := activeDesignSubmatrix X A; let P_A := X_A * (gramMatrix X_A)⁻¹
  (Matrix.toEuclideanLin (X_A * (gramMatrix X_A)⁻¹ * X_Aᵀ)).toContinuousLinearMap -
    γ • ∑ j : A, ((s j.1 * Real.sign (multipleOlsEstimate X y j.1) *
      wDeriv j.1 |multipleOlsEstimate X y j.1|) • olsCoordCLM X j.1).smulRight
      (WithLp.toLp 2 (fun k : Fin n ↦ P_A k (activeOrderIso A j)))

private theorem hasFDerivAt_local_adaLasso_euclid {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {wMag wDeriv : Fin p → ℝ → ℝ} (γ : ℝ)
    {y : Fin n → ℝ} (A : Finset (Fin p)) (s : Fin p → ℝ)
    (hLS_act : ∀ j ∈ A, multipleOlsEstimate X y j ≠ 0)
    (hderiv_act : ∀ j ∈ A,
      HasDerivAt (wMag j) (wDeriv j |multipleOlsEstimate X y j|) |multipleOlsEstimate X y j|) :
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    let X_A := activeDesignSubmatrix X A; let P_A := X_A * (gramMatrix X_A)⁻¹
    let P := X * (gramMatrix X)⁻¹; let L := localAdaLassoCLM X wDeriv γ y A s
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ olsFittedEuclid X_A z -
      γ • ∑ j : A, (wFun z.ofLp j.1 * s j.1) •
        WithLp.toLp 2 (fun k : Fin n ↦ P_A k (activeOrderIso A j))) L (WithLp.toLp 2 y) ∧
      (∀ i : Fin n, L (EuclideanSpace.single i 1) i =
        (X_A * (gramMatrix X_A)⁻¹ * X_Aᵀ) i i -
          γ * ∑ j : A, s j.1 * Real.sign (multipleOlsEstimate X y j.1) *
            wDeriv j.1 |multipleOlsEstimate X y j.1| * P i j.1 * P_A i (activeOrderIso A j)) ∧
      (∑ i : Fin n, L (EuclideanSpace.single i 1) i) =
        (A.card : ℝ) - γ * ∑ j : A, s j.1 * Real.sign (multipleOlsEstimate X y j.1) *
          wDeriv j.1 |multipleOlsEstimate X y j.1| *
          (gramMatrix X_A)⁻¹ (activeOrderIso A j) (activeOrderIso A j) := by
  intro wFun X_A P_A P L
  let yE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  let TH := (Matrix.toEuclideanLin (X_A * (gramMatrix X_A)⁻¹ * X_Aᵀ)).toContinuousLinearMap
  have hols_eq : olsFittedEuclid X_A = ⇑TH := by rw [olsFittedEuclid_eq_toEuclideanLin]; ext; rfl
  let cTerm (j : A) : ℝ :=
    s j.1 * Real.sign (multipleOlsEstimate X y j.1) * wDeriv j.1 |multipleOlsEstimate X y j.1|
  let vTerm (j : A) := WithLp.toLp 2 (fun k : Fin n ↦ P_A k (activeOrderIso A j))
  have hsum_fd : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ j : A, (wFun z.ofLp j.1 * s j.1) • vTerm j)
      (∑ j : A, (cTerm j • olsCoordCLM X j.1).smulRight (vTerm j)) yE := by
    simpa only [Finset.sum_fn] using HasFDerivAt.sum (u := Finset.univ) fun j _ ↦
      (hasFDerivAt_wMag_abs_ols (hLS_act j.1 j.2) (hderiv_act j.1 j.2)).smul_const (vTerm j)
  have hφ_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦
      olsFittedEuclid X_A z - γ • ∑ j : A, (wFun z.ofLp j.1 * s j.1) • vTerm j) L yE := by
    rw [hols_eq]; exact TH.hasFDerivAt.sub (hsum_fd.const_smul γ)
  have hdiag : ∀ i : Fin n, L (EuclideanSpace.single i 1) i =
      (X_A * (gramMatrix X_A)⁻¹ * X_Aᵀ) i i -
        γ * ∑ j : A, cTerm j * P i j.1 * P_A i (activeOrderIso A j) := fun i ↦ by
    have h1 : (TH (EuclideanSpace.single i 1)).ofLp i =
        (X_A * (gramMatrix X_A)⁻¹ * X_Aᵀ) i i := by
      change ((X_A * (gramMatrix X_A)⁻¹ * X_Aᵀ) *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) i = _
      simp [EuclideanSpace.single, Matrix.mulVec, dotProduct]
    have h2 : ∀ j : A, olsCoordCLM X j.1 (EuclideanSpace.single i 1) = P i j.1 := fun j ↦ by
      change (Pᵀ *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) j.1 = _
      simp [EuclideanSpace.single, Matrix.mulVec, dotProduct]
    have hL : (L (EuclideanSpace.single i 1)).ofLp i = (TH (EuclideanSpace.single i 1)).ofLp i -
        γ * ∑ j : A,
          (cTerm j * olsCoordCLM X j.1 (EuclideanSpace.single i 1)) * (vTerm j).ofLp i := by
      dsimp only [L, localAdaLassoCLM]
      rw [sub_apply, PiLp.sub_apply, smul_apply, PiLp.smul_apply, smul_eq_mul, sum_apply,
        ofLp_sum]
      refine congrArg (_ - γ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, PiLp.smul_apply,
        smul_eq_mul]
    change (L (EuclideanSpace.single i 1)).ofLp i = _
    rw [hL, h1]
    refine congrArg (_ - γ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [h2 j, mul_assoc]
  refine ⟨hφ_fd, hdiag, ?_⟩
  simp_rw [hdiag, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have htr : (∑ i : Fin n, (X_A * (gramMatrix X_A)⁻¹ * X_Aᵀ) i i) = (A.card : ℝ) := by
    have h1 := steinDivergence_olsFittedEuclid_of_injective
      (injective_activeDesignSubmatrix hX A) yE
    rw [olsFittedEuclid_eq_toEuclideanLin, steinDivergence_toEuclideanLin, Matrix.trace] at h1
    simpa [Fintype.card_fin] using h1
  rw [htr, Finset.sum_comm]; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpull : (∑ x : Fin n, cTerm j * P x j.1 * P_A x (activeOrderIso A j)) =
      cTerm j * ((fun k ↦ P k j.1) ⬝ᵥ (fun k ↦ P_A k (activeOrderIso A j))) := by
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull, activeProj_dotProduct_eq_inv_gramMatrix_diag hX A j]

/-- **Theorem 1 (`\label{th:df_adalasso_general_weights}`, pointwise Fréchet divergence)**:
for a full-column-rank design `X`, `0 < γ`, and magnitude-dependent weights
`wFun z j = wMag j |multipleOlsEstimate X z j|`, at any regular non-transition response `y` where
inactive weights are continuous and active OLS coordinates are nonzero with weight derivative
`wDeriv j |β̂_j^{LS}|`, the active set and active signs stay constant on an open neighborhood `U`
of `y`, `adaLassoAdaptiveFitted X wFun γ` is Fréchet differentiable at `y`, and its Stein
divergence equals `adaLassoDofEst X wMag wDeriv γ y`. -/
theorem thm_df_adalasso_general_weights_fderiv {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {wMag wDeriv : Fin p → ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hw : ∀ j r, 0 ≤ r → 0 ≤ wMag j r) {y : Fin n → ℝ}
    (hreg : IsRegularAdaLasso X y γ (fun j ↦ wMag j |multipleOlsEstimate X y j|))
    (hcont_inact : ∀ j,
      j ∉ adaLassoActiveSet
        (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y) →
      ContinuousAt (fun z ↦ wMag j |multipleOlsEstimate X z j|) y)
    (hLS_act : ∀ j ∈ adaLassoActiveSet
        (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y),
      multipleOlsEstimate X y j ≠ 0)
    (hderiv_act : ∀ j ∈ adaLassoActiveSet
        (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y),
      HasDerivAt (wMag j) (wDeriv j |multipleOlsEstimate X y j|) |multipleOlsEstimate X y j|) :
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    let A := adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y)
    (∃ U : Set (Fin n → ℝ), IsOpen U ∧ y ∈ U ∧
      ∀ z ∈ U, adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ z) = A ∧
        ∀ j ∈ A, Real.sign (adaLassoAdaptiveEst X wFun γ z j) =
          Real.sign (adaLassoAdaptiveEst X wFun γ y j)) ∧
      DifferentiableAt ℝ (adaLassoAdaptiveFitted X wFun γ) y ∧
      steinDivergence
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ z.ofLp))
        (WithLp.toLp 2 y) = adaLassoDofEst X wMag wDeriv γ y := by
  intro wFun A
  have hwFun : ∀ z j, 0 ≤ wFun z j := fun z j ↦ hw j _ (abs_nonneg _)
  have hcont_all : ∀ j : Fin p, ContinuousAt (fun z ↦ wFun z j) y := fun j ↦
    if hj : j ∈ A then by
      have h1 : ContinuousAt (wMag j) |multipleOlsEstimate X y j| :=
        (hderiv_act j hj).continuousAt
      have h2 : ContinuousAt (fun z ↦ |multipleOlsEstimate X z j|) y :=
        continuous_abs.continuousAt.comp (continuous_multipleOlsEstimate_coord X j).continuousAt
      exact h1.comp (f := fun z ↦ |multipleOlsEstimate X z j|) h2
    else hcont_inact j hj
  have hβ_cont := continuousAt_adaLassoAdaptiveEst hX hγ.le hwFun hcont_all
  have hfit_cont : ContinuousAt (adaLassoAdaptiveFitted X wFun γ) y := by
    have heq : adaLassoAdaptiveFitted X wFun γ =
        (Matrix.toLin' X) ∘ (adaLassoAdaptiveEst X wFun γ) := by
      ext z i; simp [adaLassoAdaptiveFitted_apply]
    rw [heq]; exact (Matrix.toLin' X).continuous_of_finiteDimensional.continuousAt.comp hβ_cont
  have hev_coord : ∀ j : Fin p, ∀ᶠ z in 𝓝 y,
      (j ∈ adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ z) ↔ j ∈ A) ∧
        (j ∈ A → Real.sign (adaLassoAdaptiveEst X wFun γ z j) =
          Real.sign (adaLassoAdaptiveEst X wFun γ y j)) := fun j ↦ by
    by_cases hj : j ∈ A
    · refine (eventually_sign_eq_of_continuousAt_ne_zero ((continuousAt_pi.mp hβ_cont) j)
        (mem_adaLassoActiveSet_iff.mp hj)).mono fun z ⟨hne, hs⟩ ↦
        ⟨⟨fun _ ↦ hj, fun _ ↦ mem_adaLassoActiveSet_iff.mpr hne⟩, fun _ ↦ hs⟩
    · have h0 : adaLassoEst X y γ (wFun y) j = 0 := by
        by_contra hne
        exact hj (mem_adaLassoActiveSet_iff.mpr (by rwa [adaLassoAdaptiveEst_apply]))
      have hslack : |(Xᵀ *ᵥ (y - adaLassoAdaptiveFitted X wFun γ y)) j| < γ * wFun y j := by
        rw [adaLassoAdaptiveFitted_apply, ← adaLassoFitted_def]
        exact (isRegularAdaLasso_iff X y γ (wFun y)).mp hreg j h0
      have hdual_cont : ContinuousAt
          (fun z ↦ |(Xᵀ *ᵥ (z - adaLassoAdaptiveFitted X wFun γ z)) j|) y :=
        continuous_abs.continuousAt.comp (((continuous_apply j).comp
          (Matrix.toLin' Xᵀ).continuous_of_finiteDimensional).continuousAt.comp
            (continuousAt_id.sub hfit_cont))
      filter_upwards [(tendsto_order.mp ((continuousAt_const.mul (hcont_all j)).sub hdual_cont)).1
        0 (sub_pos.mpr hslack)] with z hz
      have hlt_z : |(Xᵀ *ᵥ (z - adaLassoFitted X z γ (wFun z))) j| < γ * wFun z j := by
        rw [adaLassoFitted_def, ← adaLassoAdaptiveFitted_apply]; exact sub_pos.mp hz
      have hz0 := adaLassoEst_eq_zero_of_dual_lt hX hγ.le (hwFun z) hlt_z
      refine ⟨⟨fun hm ↦ absurd hz0 ?_, fun h ↦ absurd h hj⟩, fun h ↦ absurd h hj⟩
      rw [mem_adaLassoActiveSet_iff, adaLassoAdaptiveEst_apply] at hm; exact hm
  have hev_all : ∀ᶠ z in 𝓝 y, adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ z) = A ∧
      ∀ j ∈ A, Real.sign (adaLassoAdaptiveEst X wFun γ z j) =
        Real.sign (adaLassoAdaptiveEst X wFun γ y j) := by
    filter_upwards [Filter.eventually_all.mpr hev_coord] with z hz
    exact ⟨Finset.ext fun j ↦ (hz j).1, fun j hj ↦ (hz j).2 hj⟩
  obtain ⟨U, hU_sub, hU_open, hyU⟩ := mem_nhds_iff.mp hev_all
  obtain ⟨hφ_fd, _, htrace⟩ := hasFDerivAt_local_adaLasso_euclid hX γ A
    (fun j ↦ Real.sign (adaLassoAdaptiveEst X wFun γ y j)) hLS_act hderiv_act
  let gEuclid : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ z.ofLp)
  have hev_euclid : gEuclid =ᶠ[𝓝 (WithLp.toLp 2 y)] fun z ↦
      olsFittedEuclid (activeDesignSubmatrix X A) z -
        γ • ∑ j : A, (wFun z.ofLp j.1 * Real.sign (adaLassoAdaptiveEst X wFun γ y j.1)) •
          WithLp.toLp 2 (fun k : Fin n ↦
            (activeDesignSubmatrix X A * (gramMatrix (activeDesignSubmatrix X A))⁻¹) k
              (activeOrderIso A j)) := by
    filter_upwards [(hU_open.preimage (PiLp.continuous_ofLp 2 _)).mem_nhds hyU] with z hz
    obtain ⟨hact_z, hsign_z⟩ := hU_sub hz
    have hact_est : adaLassoActiveSet (adaLassoEst X z.ofLp γ (wFun z.ofLp)) = A := by
      rwa [← adaLassoAdaptiveEst_apply]
    have hsign_est : ∀ j ∈ A, Real.sign (adaLassoEst X z.ofLp γ (wFun z.ofLp) j) =
        Real.sign (adaLassoAdaptiveEst X wFun γ y j) := fun j hj ↦ by
      rw [← adaLassoAdaptiveEst_apply]; exact hsign_z j hj
    dsimp only [gEuclid]
    rw [adaLassoAdaptiveFitted_apply, ← adaLassoFitted_def,
      active_fitted_eq_of_kkt hX hγ.le (hwFun z.ofLp) hact_est hsign_est,
      WithLp.toLp_sub, WithLp.toLp_smul, toLp_sum]
    congr 1; rw [olsFittedEuclid_apply, multipleOlsEstimate_def, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  have hg_fd := hφ_fd.congr_of_eventuallyEq hev_euclid
  have hfit_diff : DifferentiableAt ℝ (adaLassoAdaptiveFitted X wFun γ) y := by
    have heq_fn : adaLassoAdaptiveFitted X wFun γ =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)) ∘ gEuclid ∘
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm := by ext; rfl
    rw [heq_fn]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).differentiableAt.comp y
      (hg_fd.differentiableAt.comp y
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.differentiableAt)
  refine ⟨⟨U, hU_open, hyU, hU_sub⟩, hfit_diff, ?_⟩
  rw [steinDivergence_apply, hg_fd.fderiv, htrace, adaLassoDofEst_apply]

private theorem fderiv_congr_dof {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {wMag wDeriv : Fin p → ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hw : ∀ j r, 0 ≤ r → 0 ≤ wMag j r) {y : Fin n → ℝ}
    (hreg : IsRegularAdaLasso X y γ (fun j ↦ wMag j |multipleOlsEstimate X y j|))
    (hcont_inact : ∀ j,
      j ∉ adaLassoActiveSet
        (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y) →
      ContinuousAt (fun z ↦ wMag j |multipleOlsEstimate X z j|) y)
    (hLS_act : ∀ j ∈ adaLassoActiveSet
        (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y),
      multipleOlsEstimate X y j ≠ 0)
    (hderiv_act : ∀ j ∈ adaLassoActiveSet
        (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y),
      HasDerivAt (wMag j) (wDeriv j |multipleOlsEstimate X y j|) |multipleOlsEstimate X y j|)
    {rhs : ℝ} (hrhs : adaLassoDofEst X wMag wDeriv γ y = rhs) :
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    DifferentiableAt ℝ (adaLassoAdaptiveFitted X wFun γ) y ∧
      steinDivergence
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ z.ofLp))
        (WithLp.toLp 2 y) = rhs := by
  obtain ⟨_, hdiff, hdiv⟩ := thm_df_adalasso_general_weights_fderiv hX hγ hw hreg
    hcont_inact hLS_act hderiv_act
  exact ⟨hdiff, hdiv.trans hrhs⟩

/-- **Theorem 1 (`\label{th:df_adalasso_general_weights}`, orthonormal design)**:
for `gramMatrix X = 1`, active OLS estimates are automatically nonzero and the Stein divergence at
any regular response `y` simplifies to `|A| - γ ∑_{j ∈ A} w_j'(|β̂_j^{LS}|)`. -/
theorem thm_df_adalasso_ortho_general_weights_fderiv {X : Matrix (Fin n) (Fin p) ℝ}
    (hortho : gramMatrix X = 1) {wMag wDeriv : Fin p → ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hw : ∀ j r, 0 ≤ r → 0 ≤ wMag j r) {y : Fin n → ℝ}
    (hreg : IsRegularAdaLasso X y γ (fun j ↦ wMag j |multipleOlsEstimate X y j|))
    (hcont_inact : ∀ j,
      j ∉ adaLassoActiveSet
        (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y) →
      ContinuousAt (fun z ↦ wMag j |multipleOlsEstimate X z j|) y)
    (hderiv_act : ∀ j ∈ adaLassoActiveSet
        (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y),
      HasDerivAt (wMag j) (wDeriv j |multipleOlsEstimate X y j|) |multipleOlsEstimate X y j|) :
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    let A := adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y)
    DifferentiableAt ℝ (adaLassoAdaptiveFitted X wFun γ) y ∧
      steinDivergence (fun z : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ z.ofLp)) (WithLp.toLp 2 y) =
        (A.card : ℝ) - γ * ∑ j ∈ A, wDeriv j |multipleOlsEstimate X y j| :=
  fderiv_congr_dof (injective_mulVec_of_gramMatrix_eq_one hortho) hγ hw hreg hcont_inact
    (fun j hj ↦ (adaLasso_orthonormal_sign_concordance hortho y hγ.le
      (w := fun k ↦ wMag k |multipleOlsEstimate X y k|)
      (fun k ↦ hw k _ (abs_nonneg _)) (by
        rw [mem_adaLassoActiveSet_iff]
        have h := mem_adaLassoActiveSet_iff.mp hj
        rwa [adaLassoAdaptiveEst_apply] at h)).2.1)
    hderiv_act (adaLassoDofEst_of_orthonormal hortho wMag wDeriv hγ.le hw y)

private theorem countable_zero_deriv_ne_zero (ψ : ℝ → ℝ) :
    {t : ℝ | ψ t = 0 ∧ DifferentiableAt ℝ ψ t ∧ deriv ψ t ≠ 0}.Countable := by
  let S := {t : ℝ | ψ t = 0 ∧ DifferentiableAt ℝ ψ t ∧ deriv ψ t ≠ 0}
  have : DiscreteTopology S := by
    rw [discreteTopology_subtype_iff]; intro x hx
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [(hasDerivAt_iff_tendsto_slope.mp hx.2.1.hasDerivAt).eventually
      (isOpen_ne.mem_nhds hx.2.2)] with s hs hsS
    exact hs (by simp [slope_def_field, hx.1, hsS.1])
  exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)

private theorem ae_not_mem_of_countable_slices (μ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E) (i : Fin n)
    (hcount : ∀ x : Fin n → ℝ,
      {t : ℝ | WithLp.toLp 2 (Function.update x i t) ∈ E}.Countable) :
    ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)), y ∉ E := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := fun h ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h)
  let ν_pi : Fin n → Measure ℝ := fun j ↦ gaussianReal (μ j) v
  have : NullSingletonClass (ν_pi i) := nullSingletonClass_gaussianReal hv
  have hmLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by fun_prop
  let E_pi : Set (Fin n → ℝ) := (WithLp.toLp 2) ⁻¹' E
  have hprod_ae : ∀ᵐ q : (Fin n → ℝ) × ℝ ∂(Measure.pi ν_pi).prod (ν_pi i),
      Function.update q.1 i q.2 ∉ E_pi :=
    (Measure.ae_prod_iff_ae_ae ((hE.preimage hmLp).compl.preimage measurable_update')).mpr
      (Eventually.of_forall fun x ↦ by
        rw [ae_iff]; simpa [E_pi] using (hcount x).measure_zero (ν_pi i))
  have hpi_zero : Measure.pi ν_pi E_pi = 0 := by
    rw [← (TauCeti.measurePreserving_update_prod_pi ν_pi i).map_eq,
      Measure.map_apply measurable_update' (hE.preimage hmLp),
      show (fun p : (Fin n → ℝ) × ℝ ↦ Function.update p.1 i p.2) ⁻¹' E_pi =
        {a | ¬ Function.update a.1 i a.2 ∉ E_pi} by ext; simp]
    exact ae_iff.mp hprod_ae
  rw [ae_iff, show {y | ¬ y ∉ E} = E by ext; simp, multivariateGaussian_sq_smul_one_eq_map_pi μ σ,
    Measure.map_apply hmLp hE]
  exact hpi_zero

/-- Under full column rank `Function.Injective X.mulVec` and Gaussian noise `0 < σ`, every OLS
coordinate `multipleOlsEstimate X y.ofLp j` is almost everywhere nonzero. -/
theorem ae_multipleOlsEstimate_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} (hX : Function.Injective X.mulVec)
    (μ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      ∀ j : κ, multipleOlsEstimate X y.ofLp j ≠ 0 := by
  rw [eventually_all]; intro j
  have hX_unit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hex_i : ∃ i : Fin n, multipleOlsEstimate X (Pi.single i 1) j ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 : multipleOlsEstimate X (X *ᵥ Pi.single j 1) j = 1 := by
      rw [multipleOlsEstimate_mulVec hX_unit]; simp
    have hexp : X *ᵥ Pi.single j 1 = ∑ i : Fin n, X i j • Pi.single i (1 : ℝ) := by
      ext k; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
    have hsum0 : ∀ s : Finset (Fin n),
        multipleOlsEstimate X (∑ i ∈ s, X i j • Pi.single i (1 : ℝ)) j = 0 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, multipleOlsEstimate_def]; simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, multipleOlsEstimate_add, multipleOlsEstimate_smul,
          Pi.add_apply, Pi.smul_apply, hall i, ih, smul_zero, add_zero]
    rw [hexp, hsum0 Finset.univ] at h1; exact zero_ne_one h1
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hE : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | multipleOlsEstimate X y.ofLp j = 0} :=
    (isClosed_eq ((continuous_multipleOlsEstimate_coord X j).comp
      (PiLp.continuous_ofLp 2 _)) continuous_const).measurableSet
  refine ae_not_mem_of_countable_slices μ hσ hE i₀ fun x ↦
    (Set.countable_singleton (-multipleOlsEstimate X (Function.update x i₀ 0) j /
      multipleOlsEstimate X (Pi.single i₀ 1) j)).mono fun t ht ↦ ?_
  have hdecomp : Function.update x i₀ t = Function.update x i₀ 0 + t • Pi.single i₀ (1 : ℝ) := by
    ext k; simp only [Function.update_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul]; split_ifs <;> simp
  have h0 : multipleOlsEstimate X (Function.update x i₀ t) j = 0 := ht
  rw [hdecomp, multipleOlsEstimate_add, multipleOlsEstimate_smul] at h0
  rw [Set.mem_singleton_iff, eq_div_iff hi₀]
  exact eq_neg_of_add_eq_zero_right (by simpa [mul_comm] using h0)

/-- For any continuous `β_map : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)` that is
Gaussian almost-everywhere differentiable, any vanishing coordinate `(β_map y).ofLp j = 0` almost
surely has vanishing Fréchet derivative `fderiv ℝ (fun z ↦ (β_map z).ofLp j) y = 0`. -/
theorem ae_fderiv_coord_eq_zero_of_eq_zero {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ)
    {β_map : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (hβ_cont : Continuous β_map)
    (hae_diff : ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      DifferentiableAt ℝ β_map y) :
    ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      DifferentiableAt ℝ β_map y ∧ ∀ j : Fin p, (β_map y).ofLp j = 0 →
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (β_map z).ofLp j) y = 0 := by
  let ν := multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hae_diff
  have hN_ae : ∀ᵐ y ∂ν, y ∉ N := ae_iff.mpr (measure_mono_null (fun _ h ↦ not_not.mp h) hN_zero)
  have hpair : ∀ (j : Fin p) (i : Fin n), ∀ᵐ y ∂ν,
      y ∉ ({z : EuclideanSpace ℝ (Fin n) | (β_map z).ofLp j = 0 ∧
        fderiv ℝ (fun w ↦ (β_map w).ofLp j) z (EuclideanSpace.single i 1) ≠ 0} \ N) := by
    intro j i
    let fj : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ (β_map w).ofLp j
    let ev := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
    have hE_meas : MeasurableSet
        ({z | fj z = 0 ∧ fderiv ℝ fj z (EuclideanSpace.single i 1) ≠ 0} \ N) :=
      ((isClosed_eq ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).comp hβ_cont)
        continuous_const).measurableSet.inter (isOpen_ne.measurableSet.preimage
          (ev.continuous.measurable.comp (measurable_fderiv ℝ fj)))).diff hN_meas
    refine ae_not_mem_of_countable_slices μ hσ hE_meas i fun x ↦ ?_
    let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ WithLp.toLp 2 (Function.update x i s)
    have hφ_deriv (t : ℝ) : HasDerivAt φ (EuclideanSpace.single i (1 : ℝ)) t := by
      have hline : φ = fun s : ℝ ↦
          WithLp.toLp 2 (Function.update x i 0) + s • EuclideanSpace.single i (1 : ℝ) := by
        funext s; ext k; simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply, Function.update_apply]; split_ifs <;> simp
      rw [hline]; simpa using ((hasDerivAt_id t).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add (WithLp.toLp 2 (Function.update x i 0))
    refine (countable_zero_deriv_ne_zero (fj ∘ φ)).mono fun t ⟨⟨ht0, ht_ne⟩, htN⟩ ↦ ?_
    have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp (φ t)
      (not_not.mp fun h ↦ htN (hN_sub h))).hasFDerivAt.comp_hasDerivAt t (hφ_deriv t)
    exact ⟨ht0, hcomp.differentiableAt, hcomp.deriv.symm ▸ ht_ne⟩
  filter_upwards [hae_diff, hN_ae, eventually_all.mpr fun j ↦ eventually_all.mpr (hpair j)]
    with y hy_diff hyN hy_all
  refine ⟨hy_diff, fun j hj0 ↦ ?_⟩; ext v
  have hv_sum : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; rw [ofLp_sum]; simp [EuclideanSpace.single]
  rw [hv_sum, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [ContinuousLinearMap.map_smul, smul_eq_mul,
      not_not.mp fun hne ↦ hy_all j i ⟨⟨hj0, hne⟩, hyN⟩, mul_zero]

private theorem fderiv_and_steinDivergence_at_ae_kkt_point {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {wMag wDeriv : Fin p → ℝ → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hw : ∀ j r, 0 ≤ r → 0 ≤ wMag j r)
    {β_map : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {y : EuclideanSpace ℝ (Fin n)}
    (hβ_loc : β_map =ᶠ[𝓝 y] fun z ↦ WithLp.toLp 2
      (adaLassoAdaptiveEst X (fun w k ↦ wMag k |multipleOlsEstimate X w k|) γ z.ofLp))
    (hdiff : DifferentiableAt ℝ β_map y)
    (hzero_inact : ∀ j : Fin p, (β_map y).ofLp j = 0 →
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (β_map z).ofLp j) y = 0)
    (hLS_act : ∀ j ∈ adaLassoActiveSet
        (adaLassoAdaptiveEst X (fun w k ↦ wMag k |multipleOlsEstimate X w k|) γ y.ofLp),
      multipleOlsEstimate X y.ofLp j ≠ 0)
    (hderiv_act : ∀ j ∈ adaLassoActiveSet
        (adaLassoAdaptiveEst X (fun w k ↦ wMag k |multipleOlsEstimate X w k|) γ y.ofLp),
      HasDerivAt (wMag j) (wDeriv j |multipleOlsEstimate X y.ofLp j|)
        |multipleOlsEstimate X y.ofLp j|) :
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    let A := adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y.ofLp)
    let X_A := activeDesignSubmatrix X A; let P_A := X_A * (gramMatrix X_A)⁻¹
    let P := X * (gramMatrix X)⁻¹
    let g_map : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun z ↦ WithLp.toLp 2 (X *ᵥ (β_map z).ofLp)
    (∀ i : Fin n, fderiv ℝ g_map y (EuclideanSpace.single i 1) i =
      (X_A * (gramMatrix X_A)⁻¹ * X_Aᵀ) i i -
        γ * ∑ j : A, Real.sign (adaLassoAdaptiveEst X wFun γ y.ofLp j.1) *
          Real.sign (multipleOlsEstimate X y.ofLp j.1) *
          wDeriv j.1 |multipleOlsEstimate X y.ofLp j.1| *
          P i j.1 * P_A i (activeOrderIso A j)) ∧
      steinDivergence g_map y = adaLassoDofEst X wMag wDeriv γ y.ofLp := by
  intro wFun A X_A P_A P g_map
  have hy_eq : (β_map y).ofLp = adaLassoAdaptiveEst X wFun γ y.ofLp :=
    congrArg WithLp.ofLp hβ_loc.self_of_nhds
  let s : Fin p → ℝ := fun j ↦ Real.sign (adaLassoAdaptiveEst X wFun γ y.ofLp j)
  obtain ⟨_, hL_diag, hL_tr⟩ := hasFDerivAt_local_adaLasso_euclid hX γ A s hLS_act hderiv_act
  let Dβ (j : Fin p) := fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (β_map z).ofLp j) y
  have hDβ_fd : ∀ j, HasFDerivAt (fun z ↦ (β_map z).ofLp j) (Dβ j) y := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp y hdiff).hasFDerivAt
  have hg_fd : HasFDerivAt g_map
      (∑ j : Fin p, (Dβ j).smulRight (WithLp.toLp 2 (fun k : Fin n ↦ X k j))) y := by
    have hg_sum : g_map = fun z ↦
        ∑ j : Fin p, (β_map z).ofLp j • WithLp.toLp 2 (fun k : Fin n ↦ X k j) := by
      funext z; ext k; rw [ofLp_sum]; simp [g_map, Matrix.mulVec, dotProduct, mul_comm]
    rw [hg_sum]; simpa only [Finset.sum_fn] using HasFDerivAt.sum (u := Finset.univ) fun j _ ↦
      (hDβ_fd j).smul_const (WithLp.toLp 2 (fun k : Fin n ↦ X k j))
  have hDβ_zero : ∀ j ∉ A, Dβ j = 0 := fun j hj ↦
    hzero_inact j (by rw [hy_eq]; by_contra hne; exact hj (mem_adaLassoActiveSet_iff.mpr hne))
  have hg_fderiv_apply (v : EuclideanSpace ℝ (Fin n)) :
      (fderiv ℝ g_map y v).ofLp =
        X_A *ᵥ fun m : Fin A.card ↦ Dβ (A.orderIsoOfFin rfl m).1 v := by
    rw [hg_fd.fderiv]; ext k
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ofLp_sum, PiLp.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, X_A, activeDesignSubmatrix_apply]
    rw [show (∑ m : Fin A.card, X k (A.orderIsoOfFin rfl m).1 * Dβ (A.orderIsoOfFin rfl m).1 v) =
        ∑ m : Fin A.card, Dβ (A.orderIsoOfFin rfl m).1 v * X k (A.orderIsoOfFin rfl m).1 from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      ← Finset.sum_image (f := fun j : Fin p ↦ Dβ j v * X k j)
        fun _ _ _ _ h ↦ (A.orderIsoOfFin rfl).injective (Subtype.ext h)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
    have hjA : j ∉ A := fun hj ↦ hj_not (Finset.mem_image.mpr
      ⟨activeOrderIso A ⟨j, hj⟩, Finset.mem_univ _, orderIsoOfFin_activeOrderIso A hj⟩)
    rw [hDβ_zero j hjA, zero_apply, zero_mul]
  let cTerm (j : A) := s j.1 * Real.sign (multipleOlsEstimate X y.ofLp j.1) *
    wDeriv j.1 |multipleOlsEstimate X y.ofLp j.1|
  have hfoc_v (v : EuclideanSpace ℝ (Fin n)) (m : Fin A.card) :
      (gramMatrix X_A *ᵥ fun r ↦ Dβ (A.orderIsoOfFin rfl r).1 v) m = (X_Aᵀ *ᵥ v.ofLp) m -
        γ * (cTerm (A.orderIsoOfFin rfl m) * olsCoordCLM X (A.orderIsoOfFin rfl m).1 v) := by
    let j : A := A.orderIsoOfFin rfl m
    have hj_ne : (β_map y).ofLp j.1 ≠ 0 := by rw [hy_eq]; exact mem_adaLassoActiveSet_iff.mp j.2
    have hev_sign := eventually_sign_eq_of_continuousAt_ne_zero (hDβ_fd j.1).continuousAt hj_ne
    have hev_kkt : (fun z : EuclideanSpace ℝ (Fin n) ↦ (X_Aᵀ *ᵥ (z.ofLp - (g_map z).ofLp)) m)
        =ᶠ[𝓝 y] fun z ↦ γ * (wFun z.ofLp j.1 * s j.1) := by
      filter_upwards [hβ_loc, hev_sign] with z hz_β ⟨hz_ne, hz_s⟩
      have hz_ofLp : (β_map z).ofLp = adaLassoEst X z.ofLp γ (wFun z.ofLp) := by
        rw [← adaLassoAdaptiveEst_apply]; exact congrArg WithLp.ofLp hz_β
      rw [hz_ofLp] at hz_ne
      obtain ⟨hkkt_act, _⟩ := (isAdaLassoKKT_iff X z.ofLp γ (wFun z.ofLp) _).mp
        ((eq_adaLassoEst_iff_kkt (y := z.ofLp) hX hγ (fun k ↦ hw k _ (abs_nonneg _)) _).mp rfl)
      have hk := hkkt_act j.1 hz_ne
      rw [← hz_ofLp, hz_s, show Real.sign ((β_map y).ofLp j.1) = s j.1 by rw [hy_eq]] at hk
      have hdual : (X_Aᵀ *ᵥ (z.ofLp - (g_map z).ofLp)) m =
          (Xᵀ *ᵥ (z.ofLp - X *ᵥ (β_map z).ofLp)) j.1 := by
        simp [g_map, X_A, j, Matrix.mulVec, dotProduct]
      rw [hdual, hk]; ring
    let proj_m : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) m).comp ((Matrix.toEuclideanLin X_Aᵀ).toContinuousLinearMap)
    have hlhs_fd := proj_m.hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub hg_fd.differentiableAt.hasFDerivAt)
    have hrhs_fd := (hasFDerivAt_wMag_abs_ols (hLS_act j.1 j.2)
      (hderiv_act j.1 j.2) (s := s j.1)).const_mul γ
    have happ := congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ T v)
      ((hrhs_fd.congr_of_eventuallyEq hev_kkt).unique hlhs_fd)
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      smul_apply, smul_eq_mul, j] at happ
    have hproj_val : proj_m (v - fderiv ℝ g_map y v) =
        (X_Aᵀ *ᵥ v.ofLp) m - (gramMatrix X_A *ᵥ fun r ↦ Dβ (A.orderIsoOfFin rfl r).1 v) m := by
      change (X_Aᵀ *ᵥ (v - fderiv ℝ g_map y v).ofLp) m = _
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, hg_fderiv_apply v,
        Matrix.mulVec_mulVec, ← gramMatrix_def]
    linarith [happ, hproj_val, mul_assoc γ (cTerm (A.orderIsoOfFin rfl m))
      (olsCoordCLM X (A.orderIsoOfFin rfl m).1 v)]
  have hGA_unit : IsUnit (gramMatrix X_A).det := isUnit_det_gramMatrix_activeDesignSubmatrix hX A
  have hfderiv_eq : fderiv ℝ g_map y = localAdaLassoCLM X wDeriv γ y.ofLp A s := by
    ext v k
    have hvec : (fun r ↦ Dβ (A.orderIsoOfFin rfl r).1 v) =
        (gramMatrix X_A)⁻¹ *ᵥ (X_Aᵀ *ᵥ v.ofLp) -
          γ • ((gramMatrix X_A)⁻¹ *ᵥ fun m ↦
            cTerm (A.orderIsoOfFin rfl m) * olsCoordCLM X (A.orderIsoOfFin rfl m).1 v) := by
      rw [← Matrix.one_mulVec (fun r ↦ Dβ (A.orderIsoOfFin rfl r).1 v),
        ← Matrix.nonsing_inv_mul _ hGA_unit, ← Matrix.mulVec_mulVec,
        show (gramMatrix X_A *ᵥ fun r ↦ Dβ (A.orderIsoOfFin rfl r).1 v) = (X_Aᵀ *ᵥ v.ofLp) -
          γ • fun m ↦ cTerm (A.orderIsoOfFin rfl m) *
            olsCoordCLM X (A.orderIsoOfFin rfl m).1 v from funext (hfoc_v v),
        Matrix.mulVec_sub, Matrix.mulVec_smul]
    rw [hg_fderiv_apply v, hvec, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    dsimp only [localAdaLassoCLM]
    simp only [sub_apply, smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.sub_apply, PiLp.smul_apply, ofLp_sum, smul_eq_mul]
    rw [Matrix.mul_assoc X_A (gramMatrix X_A)⁻¹ X_Aᵀ]; congr 2
    change (P_A *ᵥ fun m ↦
        cTerm (A.orderIsoOfFin rfl m) * olsCoordCLM X (A.orderIsoOfFin rfl m).1 v) k = _
    simp only [Matrix.mulVec, dotProduct]
    rw [← (activeOrderIso A).toEquiv.sum_comp (fun m : Fin A.card ↦
      P_A k m * (cTerm (A.orderIsoOfFin rfl m) * olsCoordCLM X (A.orderIsoOfFin rfl m).1 v))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_sub : A.orderIsoOfFin rfl ((activeOrderIso A).toEquiv j) = j :=
      Subtype.ext (by rw [OrderIso.coe_toEquiv]; exact orderIsoOfFin_activeOrderIso A j.2)
    rw [hj_sub, OrderIso.coe_toEquiv]; dsimp [cTerm]; ring
  refine ⟨fun i ↦ by rw [hfderiv_eq]; exact hL_diag i, ?_⟩
  rw [steinDivergence_apply, hfderiv_eq, hL_tr, adaLassoDofEst_apply]

private theorem integrable_diag_fderiv_of_active_wDeriv_poly {X : Matrix (Fin n) (Fin p) ℝ}
    (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {wMag wDeriv : Fin p → ℝ → ℝ}
    {gLip : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {C_act : ℝ} (hC_act : 0 ≤ C_act)
    (K : ℕ)
    (hdiag_ae : ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      ∀ i : Fin n, fderiv ℝ gLip y (EuclideanSpace.single i 1) i =
        let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
        let A := adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y.ofLp)
        let X_A := activeDesignSubmatrix X A; let P_A := X_A * (gramMatrix X_A)⁻¹
        (X_A * (gramMatrix X_A)⁻¹ * X_Aᵀ) i i -
          γ * ∑ j : A, Real.sign (adaLassoAdaptiveEst X wFun γ y.ofLp j.1) *
            Real.sign (multipleOlsEstimate X y.ofLp j.1) *
            wDeriv j.1 |multipleOlsEstimate X y.ofLp j.1| *
            (X * (gramMatrix X)⁻¹) i j.1 * P_A i (activeOrderIso A j))
    (hw_bound : ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      ∀ j ∈ adaLassoActiveSet
        (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y.ofLp),
        |wDeriv j (|multipleOlsEstimate X y.ofLp j|)| ≤ C_act * (1 + ‖y‖ ^ K))
    (i : Fin n) :
    Integrable (fun y ↦ fderiv ℝ gLip y (EuclideanSpace.single i 1) i)
      (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  have hmeas : Measurable (fun y ↦ fderiv ℝ gLip y (EuclideanSpace.single i 1) i) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp (ContinuousLinearMap.apply ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single i 1)).continuous).measurable.comp
      (measurable_fderiv ℝ gLip)
  let P := X * (gramMatrix X)⁻¹
  let M_hat : ℝ := ∑ B : Finset (Fin p), |(activeDesignSubmatrix X B *
    (gramMatrix (activeDesignSubmatrix X B))⁻¹ * (activeDesignSubmatrix X B)ᵀ) i i|
  let M_pa : Fin p → ℝ := fun j ↦ ∑ B : Finset (Fin p), if hjB : j ∈ B then
    |P i j * (activeDesignSubmatrix X B * (gramMatrix (activeDesignSubmatrix X B))⁻¹) i
      (activeOrderIso B ⟨j, hjB⟩)| else 0
  have hM_hat_nn : 0 ≤ M_hat := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM_pa_nn : ∀ j, 0 ≤ M_pa j := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  let Ctot : ℝ := M_hat + γ * C_act * ∑ j : Fin p, M_pa j
  have hC_tot : 0 ≤ Ctot := add_nonneg hM_hat_nn
    (mul_nonneg (mul_nonneg hγ hC_act) (Finset.sum_nonneg fun j _ ↦ hM_pa_nn j))
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ Ctot * (1 + ‖y‖ ^ K)) := by fun_prop
  refine (integrable_multivariateGaussian_of_le_one_add_norm_pow μ
    ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) hcont.aestronglyMeasurable (C := Ctot) (k := K)
    fun y ↦ by rw [Real.norm_of_nonneg (mul_nonneg hC_tot (by positivity))]).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [hdiag_ae, hw_bound] with y hy_diag hy_w
  rw [Real.norm_eq_abs, hy_diag i]; dsimp only
  let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
  set A := adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y.ofLp)
  have hhat_le : |(activeDesignSubmatrix X A * (gramMatrix (activeDesignSubmatrix X A))⁻¹ *
      (activeDesignSubmatrix X A)ᵀ) i i| ≤ M_hat * (1 + ‖y‖ ^ K) :=
    (Finset.single_le_sum (f := fun B ↦ |(activeDesignSubmatrix X B *
      (gramMatrix (activeDesignSubmatrix X B))⁻¹ * (activeDesignSubmatrix X B)ᵀ) i i|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ A)).trans
      (le_mul_of_one_le_right hM_hat_nn (by linarith [pow_nonneg (norm_nonneg y) K]))
  have hsum_le : |γ * ∑ j : A, Real.sign (adaLassoAdaptiveEst X wFun γ y.ofLp j.1) *
      Real.sign (multipleOlsEstimate X y.ofLp j.1) *
      wDeriv j.1 |multipleOlsEstimate X y.ofLp j.1| * P i j.1 *
      (activeDesignSubmatrix X A * (gramMatrix (activeDesignSubmatrix X A))⁻¹) i
        (activeOrderIso A j)| ≤ (γ * C_act * ∑ j : Fin p, M_pa j) * (1 + ‖y‖ ^ K) := by
    rw [abs_mul, abs_of_nonneg hγ]
    have htri : γ * |∑ j : A, Real.sign (adaLassoAdaptiveEst X wFun γ y.ofLp j.1) *
        Real.sign (multipleOlsEstimate X y.ofLp j.1) *
        wDeriv j.1 |multipleOlsEstimate X y.ofLp j.1| * P i j.1 *
        (activeDesignSubmatrix X A * (gramMatrix (activeDesignSubmatrix X A))⁻¹) i
          (activeOrderIso A j)| ≤
        γ * ∑ j ∈ A.attach, |Real.sign (adaLassoAdaptiveEst X wFun γ y.ofLp j.1) *
          Real.sign (multipleOlsEstimate X y.ofLp j.1) *
          wDeriv j.1 |multipleOlsEstimate X y.ofLp j.1| * P i j.1 *
          (activeDesignSubmatrix X A * (gramMatrix (activeDesignSubmatrix X A))⁻¹) i
            (activeOrderIso A j)| := by
      rw [← Finset.attach_eq_univ]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hγ
    have hsub : (∑ j ∈ A, C_act * (1 + ‖y‖ ^ K) * M_pa j) ≤
        ∑ j : Fin p, C_act * (1 + ‖y‖ ^ K) * M_pa j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        fun j _ _ ↦ mul_nonneg (mul_nonneg hC_act (by positivity)) (hM_pa_nn j)
    rw [← Finset.sum_attach A (fun j ↦ C_act * (1 + ‖y‖ ^ K) * M_pa j)] at hsub
    refine (htri.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ ↦ ?_).trans hsub)
      hγ)).trans_eq (by rw [← Finset.mul_sum]; ring)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, mul_assoc _ (|P i j.1|), ← abs_mul (P i j.1)]
    have h1 : |Real.sign (adaLassoAdaptiveEst X wFun γ y.ofLp j.1)| *
        |Real.sign (multipleOlsEstimate X y.ofLp j.1)| ≤ 1 := by
      nlinarith [abs_sign_le_one (adaLassoAdaptiveEst X wFun γ y.ofLp j.1),
        abs_sign_le_one (multipleOlsEstimate X y.ofLp j.1),
        abs_nonneg (Real.sign (adaLassoAdaptiveEst X wFun γ y.ofLp j.1)),
        abs_nonneg (Real.sign (multipleOlsEstimate X y.ofLp j.1))]
    have hpa_j : |P i j.1 * (activeDesignSubmatrix X A *
        (gramMatrix (activeDesignSubmatrix X A))⁻¹) i (activeOrderIso A j)| ≤ M_pa j.1 := by
      simpa [M_pa, j.2] using Finset.single_le_sum
        (f := fun B : Finset (Fin p) ↦ if hjB : j.1 ∈ B then |P i j.1 *
          (activeDesignSubmatrix X B * (gramMatrix (activeDesignSubmatrix X B))⁻¹) i
            (activeOrderIso B ⟨j.1, hjB⟩)| else 0)
        (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ A)
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) h1).trans (hy_w j.1 j.2)) hpa_j
      (abs_nonneg _) (mul_nonneg hC_act (by positivity))
  exact (abs_sub _ _).trans ((add_le_add hhat_le hsum_le).trans_eq (by dsimp [Ctot]; ring))

/-- Stein unbiasedness of `adaLassoDofEst` via any locally Lipschitz regular extension `β_reg`
agreeing with `adaLassoAdaptiveEst` on an open full-measure set `U_full`, assuming polynomial
growth of active weight derivatives. -/
theorem effectiveDegreesOfFreedom_adaLasso_of_ae_reg {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (μ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ)
    {γ : ℝ} (hγ : 0 ≤ γ) {wMag wDeriv : Fin p → ℝ → ℝ}
    (hw_nonneg : ∀ j r, 0 ≤ r → 0 ≤ wMag j r)
    (hw_deriv : ∀ j : Fin p, ∀ r > 0, HasDerivAt (wMag j) (wDeriv j r) r)
    {β_reg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hβ_lip : LocallyLipschitz β_reg)
    (hfit_le : ∀ y : EuclideanSpace ℝ (Fin n), vecNorm (X *ᵥ (β_reg y).ofLp) ≤ ‖y‖)
    {U_full : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U_full)
    (hU_ae : ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)), y ∈ U_full)
    (hU_eq : ∀ y ∈ U_full, (β_reg y).ofLp =
      adaLassoAdaptiveEst X (fun z j ↦ wMag j |multipleOlsEstimate X z j|) γ y.ofLp)
    {C_act : ℝ} (hC_act : 0 ≤ C_act) (K : ℕ)
    (hw_bound : ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      ∀ j ∈ adaLassoActiveSet
        (adaLassoAdaptiveEst X (fun z k ↦ wMag k |multipleOlsEstimate X z k|) γ y.ofLp),
        |wDeriv j (|multipleOlsEstimate X y.ofLp j|)| ≤ C_act * (1 + ‖y‖ ^ K)) :
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    effectiveDegreesOfFreedom μ σ
      (fun y ↦ WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ y.ofLp)) =
      ∫ y, adaLassoDofEst X wMag wDeriv γ y.ofLp
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  intro wFun
  let ν := multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
  let gLip : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ WithLp.toLp 2 (X *ᵥ (β_reg y).ofLp)
  have hg_lip : LocallyLipschitz gLip :=
    (Matrix.toEuclideanLin X).toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp hβ_lip
  have hX_unit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  let T_inv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (Matrix.toEuclideanLin ((gramMatrix X)⁻¹ * Xᵀ)).toContinuousLinearMap
  have hβ_eq_T : β_reg = ⇑T_inv ∘ gLip := by
    funext z; ext j
    change (β_reg z).ofLp j = (((gramMatrix X)⁻¹ * Xᵀ) *ᵥ (X *ᵥ (β_reg z).ofLp)) j
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← gramMatrix_def,
      Matrix.nonsing_inv_mul _ hX_unit, Matrix.one_mulVec]
  have hae_β_diff : ∀ᵐ y ∂ν, DifferentiableAt ℝ β_reg y :=
    (ae_differentiableAt_of_locallyLipschitz_multivariateGaussian μ hσ hg_lip).mono fun y hy ↦ by
      rw [hβ_eq_T]; exact T_inv.differentiableAt.comp y hy
  have hae_kkt : ∀ᵐ y ∂ν,
      (∀ i : Fin n, fderiv ℝ gLip y (EuclideanSpace.single i 1) i =
        let A := adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y.ofLp)
        let X_A := activeDesignSubmatrix X A; let P_A := X_A * (gramMatrix X_A)⁻¹
        (X_A * (gramMatrix X_A)⁻¹ * X_Aᵀ) i i -
          γ * ∑ j : A, Real.sign (adaLassoAdaptiveEst X wFun γ y.ofLp j.1) *
            Real.sign (multipleOlsEstimate X y.ofLp j.1) *
            wDeriv j.1 |multipleOlsEstimate X y.ofLp j.1| *
            (X * (gramMatrix X)⁻¹) i j.1 * P_A i (activeOrderIso A j)) ∧
      steinDivergence gLip y = adaLassoDofEst X wMag wDeriv γ y.ofLp := by
    filter_upwards [hU_ae, ae_multipleOlsEstimate_ne_zero hX μ hσ,
      ae_fderiv_coord_eq_zero_of_eq_zero μ hσ hβ_lip.continuous hae_β_diff]
      with y hyU hy_LS ⟨hy_diff, hy_zero⟩
    have hloc : β_reg =ᶠ[𝓝 y] fun z ↦ WithLp.toLp 2 (adaLassoAdaptiveEst X wFun γ z.ofLp) := by
      filter_upwards [hU_open.mem_nhds hyU] with z hz
      exact (WithLp.ofLp_injective 2) (hU_eq z hz)
    exact fderiv_and_steinDivergence_at_ae_kkt_point hX hγ hw_nonneg hloc hy_diff hy_zero
      (fun j _ ↦ hy_LS j) (fun j _ ↦ hw_deriv j _ (abs_pos.mpr (hy_LS j)))
  have hg_growth : ∀ y : EuclideanSpace ℝ (Fin n), ‖gLip y‖ ≤ 1 * (1 + ‖y‖ ^ 1) := fun y ↦ by
    have hle : ‖gLip y‖ ≤ ‖y‖ := by rw [← vecNorm_apply]; exact hfit_le y
    rw [pow_one, one_mul]; linarith [norm_nonneg (gLip y)]
  have h_ae_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ y.ofLp)) =ᵐ[ν] gLip :=
    hU_ae.mono fun y hyU ↦ by
      ext i; simp only [gLip, adaLassoAdaptiveFitted_apply]
      exact congrArg (fun v ↦ (X *ᵥ v) i) (by simpa [wFun, adaLassoAdaptiveEst_apply] using
        (hU_eq y hyU).symm)
  exact effectiveDegreesOfFreedom_eq_integral_of_ae_locallyLipschitz μ hσ h_ae_eq hg_lip hg_growth
    (integrable_diag_fderiv_of_active_wDeriv_poly μ σ hγ hC_act K
      (hae_kkt.mono fun _ hy ↦ hy.1) hw_bound)
    (hae_kkt.mono fun _ hy ↦ hy.2)

private theorem locallyLipschitz_adaLassoEst_comp {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {γ : ℝ} (hγ : 0 ≤ γ)
    {wEuclid : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} (hw : ∀ y j, 0 ≤ wEuclid y j)
    (hw_lip : ∀ j : Fin p, LocallyLipschitz (fun y : EuclideanSpace ℝ (Fin n) ↦ wEuclid y j)) :
    LocallyLipschitz (fun y : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (adaLassoEst X y.ofLp γ (wEuclid y))) := by
  obtain ⟨C, hC_pos, hlip⟩ := exists_lipschitz_adaLassoEst hX; intro x
  choose K t ht_mem ht_lip using fun j : Fin p ↦ hw_lip j x
  let Ktot : ℝ := C * (1 + γ * ∑ j : Fin p, (K j : ℝ))
  have hKtot_nn : 0 ≤ Ktot := mul_nonneg hC_pos.le (add_nonneg zero_le_one
    (mul_nonneg hγ (Finset.sum_nonneg fun j _ ↦ NNReal.coe_nonneg (K j))))
  refine ⟨NNReal.mk Ktot hKtot_nn, ⋂ j : Fin p, t j, Filter.iInter_mem.mpr ht_mem,
    lipschitzOnWith_iff_dist_le_mul.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  rw [dist_eq_norm, ← WithLp.toLp_sub, ← vecNorm_apply]
  have hb := hlip y₁.ofLp y₂.ofLp γ γ (wEuclid y₁) (wEuclid y₂) hγ hγ (hw y₁) (hw y₂)
  have hyn : vecNorm (y₁.ofLp - y₂.ofLp) = dist y₁ y₂ := by
    rw [vecNorm_apply, WithLp.toLp_sub, ← dist_eq_norm]
  have hw_sum : (∑ j : Fin p, |γ * wEuclid y₁ j - γ * wEuclid y₂ j|) ≤
      (γ * ∑ j : Fin p, (K j : ℝ)) * dist y₁ y₂ := by
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_lip := lipschitzOnWith_iff_dist_le_mul.mp (ht_lip j)
      y₁ (Set.mem_iInter.mp hy₁ j) y₂ (Set.mem_iInter.mp hy₂ j)
    rw [Real.dist_eq] at hj_lip; rw [← mul_sub, abs_mul, abs_of_nonneg hγ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hj_lip hγ
  rw [hyn] at hb
  exact (hb.trans (mul_le_mul_of_nonneg_left (add_le_add_right hw_sum _) hC_pos.le)).trans_eq
    (by change _ = Ktot * dist y₁ y₂; dsimp [Ktot]; ring)

/-- **Theorem 1 (`\label{th:df_adalasso_general_weights}`, Gaussian Stein unbiasedness)**:
under $Y \sim \mathcal{N}(X \beta_0, \sigma^2 I_n)$ (`0 < σ`), full column rank
`Function.Injective X.mulVec`, `0 < γ`, and locally Lipschitz magnitude weights `wMag j`
differentiable on `(0, ∞)` with polynomial derivative growth, `adaLassoDofEst` is an exact
unbiased estimator of `effectiveDegreesOfFreedom`. -/
theorem thm_df_adalasso_general_weights_unbiased {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (β₀ : Fin p → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {γ : ℝ} (hγ : 0 < γ) {wMag wDeriv : Fin p → ℝ → ℝ}
    (hw_nonneg : ∀ j r, 0 ≤ r → 0 ≤ wMag j r)
    (hw_lip : ∀ j : Fin p, LocallyLipschitz (fun t : ℝ ↦ wMag j |t|))
    (hw_deriv : ∀ j : Fin p, ∀ r > 0, HasDerivAt (wMag j) (wDeriv j r) r)
    (hw_growth : ∀ j : Fin p, ∃ Cw : ℝ, ∃ kw : ℕ, ∀ r > 0, |wDeriv j r| ≤ Cw * (1 + r ^ kw)) :
    let μ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X *ᵥ β₀)
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    effectiveDegreesOfFreedom μ σ
      (fun y ↦ WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ y.ofLp)) =
      ∫ y, adaLassoDofEst X wMag wDeriv γ y.ofLp
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  intro μ wFun
  have hwFun_lip : ∀ j : Fin p,
      LocallyLipschitz (fun y : EuclideanSpace ℝ (Fin n) ↦ wFun y.ofLp j) := fun j ↦ by
    simpa only [Function.comp_def, olsCoordCLM_apply] using
      (hw_lip j).comp (olsCoordCLM X j).lipschitzWith.locallyLipschitz
  have hβ_lip := locallyLipschitz_adaLassoEst_comp hX hγ.le
    (fun y j ↦ hw_nonneg j _ (abs_nonneg _)) hwFun_lip
  have hfit_le : ∀ y : EuclideanSpace ℝ (Fin n),
      vecNorm (X *ᵥ (WithLp.toLp 2 (adaLassoEst X y.ofLp γ (wFun y.ofLp))).ofLp) ≤ ‖y‖ :=
    fun y ↦ by
      rw [WithLp.ofLp_toLp, ← adaLassoFitted_def, ← vecNorm_apply y.ofLp]
      exact vecNorm_adaLassoFitted_le y.ofLp hX hγ.le fun j ↦ hw_nonneg j _ (abs_nonneg _)
  choose Cw kw hCw using hw_growth; let K : ℕ := Finset.univ.sup kw
  let C_j : Fin p → ℝ := fun j ↦ 2 * (|Cw j| + 1) * (1 + ‖olsCoordCLM X j‖) ^ kw j
  have hCj_nn : ∀ j, 0 ≤ C_j j := fun _ ↦ by positivity
  let C_tot : ℝ := ∑ j : Fin p, C_j j
  refine @effectiveDegreesOfFreedom_adaLasso_of_ae_reg n p X hX μ σ hσ γ hγ.le wMag wDeriv
    hw_nonneg hw_deriv (fun y ↦ WithLp.toLp 2 (adaLassoEst X y.ofLp γ (wFun y.ofLp))) hβ_lip
    hfit_le Set.univ isOpen_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _)
    (fun y _ ↦ by rw [WithLp.ofLp_toLp, adaLassoAdaptiveEst_apply]) C_tot
    (Finset.sum_nonneg fun j _ ↦ hCj_nn j) K ?_
  filter_upwards [ae_multipleOlsEstimate_ne_zero hX μ hσ] with y hy_LS j _
  have hr_pos : 0 < |multipleOlsEstimate X y.ofLp j| := abs_pos.mpr (hy_LS j)
  have hr_le : |multipleOlsEstimate X y.ofLp j| ≤ (1 + ‖olsCoordCLM X j‖) * ‖y‖ := by
    rw [← olsCoordCLM_apply X j y, ← Real.norm_eq_abs]
    exact ((olsCoordCLM X j).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (olsCoordCLM X j)]) (norm_nonneg y))
  have h1p : 1 + ‖y‖ ^ kw j ≤ 2 * (1 + ‖y‖ ^ K) := by
    have hm := Finset.le_sup (f := kw) (Finset.mem_univ j)
    rcases le_or_gt ‖y‖ 1 with h1 | h1
    · linarith [pow_le_one₀ (norm_nonneg y) h1 (n := kw j), pow_nonneg (norm_nonneg y) K]
    · linarith [pow_le_pow_right₀ h1.le hm, pow_nonneg (norm_nonneg y) (kw j)]
  have hpow_le : 1 + |multipleOlsEstimate X y.ofLp j| ^ kw j ≤
      2 * (1 + ‖olsCoordCLM X j‖) ^ kw j * (1 + ‖y‖ ^ K) := by
    have hp1 : |multipleOlsEstimate X y.ofLp j| ^ kw j ≤
        (1 + ‖olsCoordCLM X j‖) ^ kw j * ‖y‖ ^ kw j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hr_pos.le hr_le (kw j)
    have hp2 : (1 : ℝ) ≤ (1 + ‖olsCoordCLM X j‖) ^ kw j :=
      one_le_pow₀ (by linarith [norm_nonneg (olsCoordCLM X j)])
    nlinarith [pow_nonneg (norm_nonneg y) (kw j)]
  have hcw1 : Cw j * (1 + |multipleOlsEstimate X y.ofLp j| ^ kw j) ≤
      (|Cw j| + 1) * (1 + |multipleOlsEstimate X y.ofLp j| ^ kw j) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self (Cw j)]) (by positivity)
  have hw_j : |wDeriv j (|multipleOlsEstimate X y.ofLp j|)| ≤ C_j j * (1 + ‖y‖ ^ K) :=
    ((hCw j _ hr_pos).trans (hcw1.trans (mul_le_mul_of_nonneg_left hpow_le
      (by positivity)))).trans_eq (by dsimp [C_j]; ring)
  exact hw_j.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ ↦ hCj_nn k) (Finset.mem_univ j)) (by positivity))

/-- **Theorem 1 (`\label{th:df_adalasso_general_weights}`, orthonormal Gaussian Stein
unbiasedness)**: under `gramMatrix X = 1`, `effectiveDegreesOfFreedom` equals the Gaussian
expectation of `|A| - γ ∑_{j ∈ A} w_j'(|β̂_j^{LS}|)`. -/
theorem thm_df_adalasso_ortho_general_weights_unbiased {X : Matrix (Fin n) (Fin p) ℝ}
    (hortho : gramMatrix X = 1) (β₀ : Fin p → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {γ : ℝ} (hγ : 0 < γ) {wMag wDeriv : Fin p → ℝ → ℝ}
    (hw_nonneg : ∀ j r, 0 ≤ r → 0 ≤ wMag j r)
    (hw_lip : ∀ j : Fin p, LocallyLipschitz (fun t : ℝ ↦ wMag j |t|))
    (hw_deriv : ∀ j : Fin p, ∀ r > 0, HasDerivAt (wMag j) (wDeriv j r) r)
    (hw_growth : ∀ j : Fin p, ∃ Cw : ℝ, ∃ kw : ℕ, ∀ r > 0, |wDeriv j r| ≤ Cw * (1 + r ^ kw)) :
    let μ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X *ᵥ β₀)
    let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    effectiveDegreesOfFreedom μ σ
      (fun y ↦ WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ y.ofLp)) =
      ∫ y, ((adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y.ofLp)).card -
        γ * ∑ j ∈ adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y.ofLp),
          wDeriv j |multipleOlsEstimate X y.ofLp j|)
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  intro μ wFun
  rw [thm_df_adalasso_general_weights_unbiased (injective_mulVec_of_gramMatrix_eq_one hortho)
    β₀ hσ hγ hw_nonneg hw_lip hw_deriv hw_growth]
  exact integral_congr_ae (Eventually.of_forall fun y ↦
    adaLassoDofEst_of_orthonormal hortho wMag wDeriv hγ.le hw_nonneg y.ofLp)

/-- Genuine-carrier counterexample (`n = 2`, `p = 1`, `gramMatrix X = 1`) showing that for
`wMag _ z = exp (-z)`, `γ = 1`, and `y = ![-2, 0]`, `multipleOlsEstimate X y 0 = -2` while the
true Stein divergence of `adaLassoAdaptiveFitted` at `y` equals `1 + exp (-2)` (evaluating
`wDeriv` at `|β̂_0^{LS}| = 2`), strictly distinct from `1 + exp 2` obtained by evaluating
`wDeriv` at the signed `β̂_0^{LS} = -2`. -/
theorem thm1_adalasso_signed_eval_counterexample :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let wMag : Fin 1 → ℝ → ℝ := fun _ z ↦ Real.exp (-z)
    let wDeriv : Fin 1 → ℝ → ℝ := fun _ z ↦ -Real.exp (-z)
    let wFun : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    let γ : ℝ := 1; let y : Fin 2 → ℝ := ![-2, 0]
    gramMatrix X = 1 ∧ IsRegularAdaLasso X y γ (wFun y) ∧ multipleOlsEstimate X y 0 = -2 ∧
      steinDivergence (fun z : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ z.ofLp)) (WithLp.toLp 2 y) =
        1 + Real.exp (-2) ∧
      (1 : ℝ) - γ * wDeriv 0 (multipleOlsEstimate X y 0) = 1 + Real.exp 2 ∧
      steinDivergence (fun z : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ z.ofLp)) (WithLp.toLp 2 y) ≠
        (1 : ℝ) - γ * wDeriv 0 (multipleOlsEstimate X y 0) := by
  intro X wMag wDeriv wFun γ y
  have hortho : gramMatrix X = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [gramMatrix_apply, X, Fin.sum_univ_two]
  have hLS : multipleOlsEstimate X y 0 = -2 := by
    rw [multipleOlsEstimate_of_orthonormal hortho]
    simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hexp_lt : Real.exp (-2) < 2 := by
    have h1 : Real.exp (-2) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at h1; linarith
  have h0_mem : (0 : Fin 1) ∈ adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y) := by
    rw [adaLassoAdaptiveEst_apply, mem_adaLassoActiveSet_of_orthonormal_iff hortho y
      (by norm_num [γ]) (fun _ ↦ (Real.exp_pos _).le)]
    simp only [γ, hLS, one_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact hexp_lt
  have hA_eq : adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y) = {0} := by
    ext j; fin_cases j; exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ h0_mem⟩
  have hreg : IsRegularAdaLasso X y γ (wFun y) := by
    rw [isRegularAdaLasso_iff]; intro j hj0; fin_cases j
    have h := mem_adaLassoActiveSet_iff.mp h0_mem
    rw [adaLassoAdaptiveEst_apply] at h; exact absurd hj0 h
  obtain ⟨_, hdiv⟩ := thm_df_adalasso_ortho_general_weights_fderiv hortho
    (wMag := wMag) (wDeriv := wDeriv) (by norm_num [γ]) (fun _ _ _ ↦ (Real.exp_pos _).le) hreg
    (fun j hj ↦ by fin_cases j; exact absurd h0_mem hj)
    (fun j _ ↦ by simpa [wMag, wDeriv] using (hasDerivAt_neg |multipleOlsEstimate X y j|).exp)
  have hdiv_val : steinDivergence (fun z : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 (adaLassoAdaptiveFitted X wFun γ z.ofLp)) (WithLp.toLp 2 y) =
      1 + Real.exp (-2) := by
    rw [hdiv]
    change (adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y)).card -
      γ * ∑ j ∈ adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y),
        wDeriv j |multipleOlsEstimate X y j| = _
    rw [hA_eq]; simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_singleton, γ, wDeriv,
      hLS, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  have hsigned : (1 : ℝ) - γ * wDeriv 0 (multipleOlsEstimate X y 0) = 1 + Real.exp 2 := by
    simp only [γ, wDeriv, hLS]; ring_nf
  refine ⟨hortho, hreg, hLS, hdiv_val, hsigned, ?_⟩
  rw [hdiv_val, hsigned]; intro heq
  have := Real.exp_injective (by linarith : Real.exp (-2) = Real.exp 2); norm_num at this

end Theorem1

end Papers.arxiv_2511_21595
