module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristotelis Epanomeritakis, Davide Viviano,
   "Learning What to Learn: Experimental Design when Combining Experimental with Observational
   Evidence", arXiv:2510.23434 (v6), https://arxiv.org/abs/2510.23434v6. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2510_23434.Setup
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.Sion
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Topology.Instances.Matrix

/-!
# Gaussian Audience Updating, Minimax Risk Curve, and Profiled Worst-Case Bayes Risk

This module formalizes the Bayesian audience communication model and proves that the profiled
worst-case Bayes risk over directional second-moment prior classes coincides with the minimum
linear risk curve (`arXiv:2510.23434v6`):

1. **Constrained quadratic minimization and Woodbury precision limit**:
   `posDef_transpose_mul_inv_mul` proves positive definiteness of `\Lambda_{\mathcal{E}}^\top
   V^{-1} \Lambda_{\mathcal{E}}`; `min_quadForm_eq_inv` solves `\min_{a :
   \Lambda_{\mathcal{E}}^\top a = \omega} a^\top V a`; `woodbury_inv_eq` and
   `tendsto_quadForm_woodbury_atTop` establish the Woodbury identity and precision limit
   `T \to \infty`.
2. **Rank-1 covariance hull and Sion minimax theorem**:
   `covarianceHull C` defines `\mathcal{K} = \mathrm{co}\{u u^\top : u \in \mathcal{C}\}`
   (nonempty, convex, compact, PSD, with `\sup_{K \in \mathcal{K}} v^\top K v = \|v\|_*^2` via
   `sSup_quadForm_covarianceHull_eq_betaSens`), and `minimax_riskCurve_eq_iSup_min_quadForm`
   applies Sion's minimax theorem (`Sion.exists_isSaddlePointOn`).
3. **Audience prior class and profiled worst-case Bayes risk**:
   `IsAdmissiblePrior`, `audienceJointMeasure`, `audienceReport`, `audienceBayesRisk`, and
   `worstCaseAudienceRisk` define `\bar{L}_B(\mathcal{E}, \Sigma)`; `gaussianTestPrior`,
   `audienceBayesRisk_gaussianTestPrior_eq`, and `worstCaseAudienceRisk_eq_min_riskCurve` prove
   `\bar{L}_B(\mathcal{E}, \Sigma) = \min_{a : \Lambda_{\mathcal{E}}^\top a = \omega}
   R_B(\mathcal{E}, \Sigma, a)`.

## Main declarations

* `Papers.arxiv_2510_23434.posDef_transpose_mul_inv_mul`,
  `Papers.arxiv_2510_23434.min_quadForm_eq_inv`,
  `Papers.arxiv_2510_23434.woodbury_inv_eq`,
  `Papers.arxiv_2510_23434.tendsto_quadForm_woodbury_atTop`.
* `Papers.arxiv_2510_23434.covarianceHull`, `Papers.arxiv_2510_23434.covarianceHull_nonempty`,
  `Papers.arxiv_2510_23434.covarianceHull_convex`,
  `Papers.arxiv_2510_23434.covarianceHull_compact`,
  `Papers.arxiv_2510_23434.covarianceHull_posSemidef`,
  `Papers.arxiv_2510_23434.sSup_quadForm_covarianceHull_eq_betaSens`.
* `Papers.arxiv_2510_23434.liftObsCov`, `Papers.arxiv_2510_23434.augmentedCov`,
  `Papers.arxiv_2510_23434.minimax_riskCurve_eq_iSup_min_quadForm`.
* `Papers.arxiv_2510_23434.IsAdmissiblePrior`, `Papers.arxiv_2510_23434.audienceJointMeasure`,
  `Papers.arxiv_2510_23434.audienceReport`, `Papers.arxiv_2510_23434.audienceBayesRisk`,
  `Papers.arxiv_2510_23434.worstCaseAudienceRisk`, `Papers.arxiv_2510_23434.gaussianTestPrior`,
  `Papers.arxiv_2510_23434.gaussianTestPrior_mem_priorClass`,
  `Papers.arxiv_2510_23434.audienceBayesRisk_gaussianTestPrior_eq`,
  `Papers.arxiv_2510_23434.worstCaseAudienceRisk_eq_min_riskCurve`.

## Source correspondence

* `paper_v3.tex` (`arXiv:2510.23434v6`):
  - Audience communication channel, Bayes risk, and prior class: `audienceJointMeasure`,
    `audienceReport`, `audienceBayesRisk`, `worstCaseAudienceRisk`, `IsAdmissiblePrior`.
  - Profiled worst-case Bayes risk characterization: `covarianceHull`, `liftObsCov`,
    `augmentedCov`, `minimax_riskCurve_eq_iSup_min_quadForm`, `gaussianTestPrior`,
    `audienceBayesRisk_gaussianTestPrior_eq`, `worstCaseAudienceRisk_eq_min_riskCurve`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2510_23434

/-! ### Constrained quadratic minimization and Woodbury precision limit -/

section ConstrainedQuadratic

private lemma dotProduct_mulVec_eq_transpose {m n : Type*} [Fintype m] [Fintype n]
    (v : m → ℝ) (A : Matrix m n ℝ) (w : n → ℝ) : v ⬝ᵥ (A *ᵥ w) = (Aᵀ *ᵥ v) ⬝ᵥ w := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For a positive-definite real matrix `V` and an injective linear map `\Lambda_E`, the
information matrix `\Lambda_E^\top V^{-1} \Lambda_E` is positive definite. -/
theorem posDef_transpose_mul_inv_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {V : Matrix m m ℝ} (hV : V.PosDef)
    {Λ_E : Matrix m n ℝ} (hΛ : Function.Injective Λ_E.mulVecLin) :
    (Λ_Eᵀ * V⁻¹ * Λ_E).PosDef := by
  have hΛ' : Function.Injective Λ_E.mulVec := hΛ
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hV.inv.conjTranspose_mul_mul_same hΛ'

/-- Witness and optimality for linearly constrained minimization of a positive-definite quadratic
form: `a^* = V^{-1} \Lambda_E (\Lambda_E^\top V^{-1} \Lambda_E)^{-1} \omega` satisfies
`\Lambda_E^\top a^* = \omega` and minimizes `a^\top V a`. -/
theorem min_quadForm_witness {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {V : Matrix m m ℝ} (hV : V.PosDef)
    {Λ_E : Matrix m n ℝ} (hΛ : Function.Injective Λ_E.mulVecLin) (ω : n → ℝ) :
    let aStar : m → ℝ := (V⁻¹ * Λ_E * (Λ_Eᵀ * V⁻¹ * Λ_E)⁻¹) *ᵥ ω
    Λ_Eᵀ *ᵥ aStar = ω ∧ aStar ⬝ᵥ (V *ᵥ aStar) = ω ⬝ᵥ ((Λ_Eᵀ * V⁻¹ * Λ_E)⁻¹ *ᵥ ω) ∧
      ∀ a : m → ℝ, Λ_Eᵀ *ᵥ a = ω →
        ω ⬝ᵥ ((Λ_Eᵀ * V⁻¹ * Λ_E)⁻¹ *ᵥ ω) ≤ a ⬝ᵥ (V *ᵥ a) := by
  intro aStar
  let M : Matrix n n ℝ := Λ_Eᵀ * V⁻¹ * Λ_E
  have hM : M.PosDef := posDef_transpose_mul_inv_mul hV hΛ
  have hV_mul : V * V⁻¹ = 1 :=
    Matrix.mul_nonsing_inv V ((Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit)
  have hM_mul : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
  have hM_inv_mul : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
  have hV_symm : Vᵀ = V := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV.isHermitian.eq
  have hMinv_symm : (M⁻¹)ᵀ = M⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.inv.isHermitian.eq
  have hfeas : Λ_Eᵀ *ᵥ aStar = ω := by
    calc Λ_Eᵀ *ᵥ aStar = ((Λ_Eᵀ * V⁻¹ * Λ_E) * M⁻¹) *ᵥ ω := by
          simp only [aStar, M, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ω := by rw [show Λ_Eᵀ * V⁻¹ * Λ_E = M from rfl, hM_mul, Matrix.one_mulVec]
  have hVa : V *ᵥ aStar = (Λ_E * M⁻¹) *ᵥ ω := by
    calc V *ᵥ aStar = ((V * V⁻¹) * Λ_E * M⁻¹) *ᵥ ω := by
          simp only [aStar, M, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Λ_E * M⁻¹) *ᵥ ω := by rw [hV_mul, Matrix.one_mul]
  have hval : aStar ⬝ᵥ (V *ᵥ aStar) = ω ⬝ᵥ (M⁻¹ *ᵥ ω) := by
    rw [hVa]
    change ((V⁻¹ * Λ_E * M⁻¹) *ᵥ ω) ⬝ᵥ ((Λ_E * M⁻¹) *ᵥ ω) = ω ⬝ᵥ (M⁻¹ *ᵥ ω)
    rw [dotProduct_mulVec_eq_transpose, Matrix.mulVec_mulVec, Matrix.transpose_mul, hMinv_symm]
    have hM_eq : M⁻¹ * Λ_Eᵀ * (V⁻¹ * Λ_E * M⁻¹) = M⁻¹ := by
      calc M⁻¹ * Λ_Eᵀ * (V⁻¹ * Λ_E * M⁻¹) = (M⁻¹ * (Λ_Eᵀ * V⁻¹ * Λ_E)) * M⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = (M⁻¹ * M) * M⁻¹ := rfl
        _ = M⁻¹ := by rw [hM_inv_mul, Matrix.one_mul]
    rw [hM_eq, dotProduct_comm]
  refine ⟨hfeas, hval, fun a ha ↦ ?_⟩
  let d : m → ℝ := a - aStar
  have hd_feas : Λ_Eᵀ *ᵥ d = 0 := by rw [Matrix.mulVec_sub, ha, hfeas, sub_self]
  have hd_orth : d ⬝ᵥ (V *ᵥ aStar) = 0 := by
    rw [hVa, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose, hd_feas, zero_dotProduct]
  have ha_orth : aStar ⬝ᵥ (V *ᵥ d) = 0 := by
    rw [dotProduct_mulVec_eq_transpose, hV_symm, dotProduct_comm, hd_orth]
  have hexpand : a ⬝ᵥ (V *ᵥ a) = aStar ⬝ᵥ (V *ᵥ aStar) + d ⬝ᵥ (V *ᵥ d) := by
    nth_rw 1 2 [(add_sub_cancel aStar a).symm]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, ha_orth, hd_orth]; ring
  have hd_nonneg : 0 ≤ d ⬝ᵥ (V *ᵥ d) := by
    simpa only [star_trivial] using hV.posSemidef.dotProduct_mulVec_nonneg d
  linarith

/-- Closed-form minimum of a positive-definite quadratic form under linear constraints
`\Lambda_E^\top a = \omega`. -/
theorem min_quadForm_eq_inv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {V : Matrix m m ℝ} (hV : V.PosDef)
    {Λ_E : Matrix m n ℝ} (hΛ : Function.Injective Λ_E.mulVecLin) (ω : n → ℝ) :
    sInf ((fun a : m → ℝ ↦ a ⬝ᵥ (V *ᵥ a)) '' { a | Λ_Eᵀ *ᵥ a = ω }) =
      ω ⬝ᵥ ((Λ_Eᵀ * V⁻¹ * Λ_E)⁻¹ *ᵥ ω) := by
  obtain ⟨hfeas, hval, hmin⟩ := min_quadForm_witness hV hΛ ω
  set aStar : m → ℝ := (V⁻¹ * Λ_E * (Λ_Eᵀ * V⁻¹ * Λ_E)⁻¹) *ᵥ ω
  exact le_antisymm
    (csInf_le ⟨ω ⬝ᵥ ((Λ_Eᵀ * V⁻¹ * Λ_E)⁻¹ *ᵥ ω), by rintro _ ⟨a, ha, rfl⟩; exact hmin a ha⟩
      ⟨aStar, hfeas, hval⟩)
    (le_csInf ⟨aStar ⬝ᵥ (V *ᵥ aStar), ⟨aStar, hfeas, rfl⟩⟩
      (by rintro _ ⟨a, ha, rfl⟩; exact hmin a ha))

/-- Woodbury matrix inverse identity for positive-definite `V` and `T > 0`:
`(T^{-2} I_n + \Lambda_E^\top V^{-1} \Lambda_E)^{-1} =
T^2 I_n - T^4 \Lambda_E^\top (T^2 \Lambda_E \Lambda_E^\top + V)^{-1} \Lambda_E`. -/
theorem woodbury_inv_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {V : Matrix m m ℝ} (hV : V.PosDef)
    {T : ℝ} (hT : 0 < T) (Λ_E : Matrix m n ℝ) :
    ((T ^ 2)⁻¹ • (1 : Matrix n n ℝ) + Λ_Eᵀ * V⁻¹ * Λ_E)⁻¹ =
      (T ^ 2) • (1 : Matrix n n ℝ) -
        (T ^ 4) • (Λ_Eᵀ * ((T ^ 2) • (Λ_E * Λ_Eᵀ) + V)⁻¹ * Λ_E) := by
  let B : Matrix m m ℝ := (T ^ 2) • (Λ_E * Λ_Eᵀ) + V
  have hLL : (Λ_E * Λ_Eᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Λ_E
  have hB : B.PosDef := by simpa only [B, add_comm] using hV.add_posSemidef (hLL.smul (sq_nonneg T))
  have hV_inv : V⁻¹ * V = 1 :=
    Matrix.nonsing_inv_mul V ((Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit)
  have hB_mul : B * B⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)
  have hT2_ne : T ^ 2 ≠ 0 := (sq_pos_of_pos hT).ne'
  have hpow : T ^ 2 * T ^ 2 = T ^ 4 := by ring
  have h1 : V⁻¹ = (T ^ 2) • (V⁻¹ * (Λ_E * Λ_Eᵀ) * B⁻¹) + B⁻¹ := by
    calc V⁻¹ = V⁻¹ * (B * B⁻¹) := by rw [hB_mul, Matrix.mul_one]
      _ = (T ^ 2) • (V⁻¹ * (Λ_E * Λ_Eᵀ) * B⁻¹) + (V⁻¹ * V) * B⁻¹ := by
        simp only [B, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_assoc]
      _ = (T ^ 2) • (V⁻¹ * (Λ_E * Λ_Eᵀ) * B⁻¹) + B⁻¹ := by rw [hV_inv, Matrix.one_mul]
  have hVinv_expand : (T ^ 2) • V⁻¹ = (T ^ 4) • (V⁻¹ * (Λ_E * Λ_Eᵀ) * B⁻¹) + (T ^ 2) • B⁻¹ := by
    nth_rw 1 [h1]; rw [smul_add, smul_smul, hpow]
  have h1_term : ((T ^ 2)⁻¹ • (1 : Matrix n n ℝ)) * ((T ^ 2) • (1 : Matrix n n ℝ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hT2_ne, one_smul,
      Matrix.one_mul]
  have h2_term : ((T ^ 2)⁻¹ • (1 : Matrix n n ℝ)) * ((T ^ 4) • (Λ_Eᵀ * B⁻¹ * Λ_E)) =
      (T ^ 2) • (Λ_Eᵀ * B⁻¹ * Λ_E) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (T ^ 2)⁻¹ * T ^ 4 = T ^ 2 from by field_simp, Matrix.one_mul]
  have h34_term : (Λ_Eᵀ * V⁻¹ * Λ_E) * ((T ^ 2) • (1 : Matrix n n ℝ)) -
      (Λ_Eᵀ * V⁻¹ * Λ_E) * ((T ^ 4) • (Λ_Eᵀ * B⁻¹ * Λ_E)) = (T ^ 2) • (Λ_Eᵀ * B⁻¹ * Λ_E) := by
    have hsub : (T ^ 2) • V⁻¹ - (T ^ 4) • (V⁻¹ * (Λ_E * Λ_Eᵀ) * B⁻¹) = (T ^ 2) • B⁻¹ := by
      rw [hVinv_expand, add_sub_cancel_left]
    calc (Λ_Eᵀ * V⁻¹ * Λ_E) * ((T ^ 2) • (1 : Matrix n n ℝ)) -
          (Λ_Eᵀ * V⁻¹ * Λ_E) * ((T ^ 4) • (Λ_Eᵀ * B⁻¹ * Λ_E))
          = Λ_Eᵀ * ((T ^ 2) • V⁻¹) * Λ_E -
              Λ_Eᵀ * ((T ^ 4) • (V⁻¹ * (Λ_E * Λ_Eᵀ) * B⁻¹)) * Λ_E := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Λ_Eᵀ * ((T ^ 2) • V⁻¹ - (T ^ 4) • (V⁻¹ * (Λ_E * Λ_Eᵀ) * B⁻¹)) * Λ_E := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = (T ^ 2) • (Λ_Eᵀ * B⁻¹ * Λ_E) := by
            rw [hsub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hmul : ((T ^ 2)⁻¹ • (1 : Matrix n n ℝ) + Λ_Eᵀ * V⁻¹ * Λ_E) *
      ((T ^ 2) • (1 : Matrix n n ℝ) - (T ^ 4) • (Λ_Eᵀ * B⁻¹ * Λ_E)) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, h1_term, h2_term, h34_term, sub_add_cancel]
  exact Matrix.inv_eq_right_inv hmul

/-- Diffuse-prior precision limit: as `T \to \infty`,
`\omega^\top (T^{-2} I_n + \Lambda_E^\top V^{-1} \Lambda_E)^{-1} \omega` converges to
`\omega^\top (\Lambda_E^\top V^{-1} \Lambda_E)^{-1} \omega`. -/
theorem tendsto_quadForm_woodbury_atTop {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {V : Matrix m m ℝ} (hV : V.PosDef)
    {Λ_E : Matrix m n ℝ} (hΛ : Function.Injective Λ_E.mulVecLin) (ω : n → ℝ) :
    Tendsto (fun T : ℝ ↦ ω ⬝ᵥ (((T ^ 2)⁻¹ • (1 : Matrix n n ℝ) + Λ_Eᵀ * V⁻¹ * Λ_E)⁻¹ *ᵥ ω))
      atTop (nhds (ω ⬝ᵥ ((Λ_Eᵀ * V⁻¹ * Λ_E)⁻¹ *ᵥ ω))) := by
  set M : Matrix n n ℝ := Λ_Eᵀ * V⁻¹ * Λ_E
  have hM : M.PosDef := posDef_transpose_mul_inv_mul hV hΛ
  have ht2 : Tendsto (fun T : ℝ ↦ (T ^ 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hmat : Tendsto (fun T : ℝ ↦ (T ^ 2)⁻¹ • (1 : Matrix n n ℝ) + M) atTop (nhds M) := by
    simpa only [zero_smul, zero_add] using (ht2.smul_const (1 : Matrix n n ℝ)).add_const M
  have hinv_cont : ContinuousAt (fun X : Matrix n n ℝ ↦ X⁻¹) M :=
    ContinuousAt.matrix_inv continuousAt_id hM.det_pos.ne'
  have hquad_cont : Continuous (fun X : Matrix n n ℝ ↦ ω ⬝ᵥ (X *ᵥ ω)) := by
    simp only [dotProduct, mulVec]; fun_prop
  exact hquad_cont.continuousAt.tendsto.comp (hinv_cont.tendsto.comp hmat)

end ConstrainedQuadratic

/-! ### Rank-1 covariance hull, augmented covariance, and Sion minimax theorem -/

section CovarianceHullAndSion

variable {p_o p p_e : ℕ}

/-- Rank-1 covariance hull `\mathcal{K} = \mathrm{co}\{u u^\top : u \in \mathcal{C}\}` associated
with an uncertainty set `\mathcal{C} \subseteq \mathbb{R}^{p_o}`. -/
def covarianceHull (C : UncertaintySet p_o) : Set (Matrix (Fin p_o) (Fin p_o) ℝ) :=
  convexHull ℝ ((fun u : EuclideanSpace ℝ (Fin p_o) ↦ Matrix.vecMulVec u.ofLp u.ofLp) ''
    (C : Set (EuclideanSpace ℝ (Fin p_o))))

lemma covarianceHull_def (C : UncertaintySet p_o) : covarianceHull C = convexHull ℝ
    ((fun u : EuclideanSpace ℝ (Fin p_o) ↦ Matrix.vecMulVec u.ofLp u.ofLp) ''
      (C : Set (EuclideanSpace ℝ (Fin p_o)))) := rfl

lemma zero_mem_covarianceHull (C : UncertaintySet p_o) :
    (0 : Matrix (Fin p_o) (Fin p_o) ℝ) ∈ covarianceHull C := by
  refine subset_convexHull ℝ _ ⟨0, C.zero_mem, ?_⟩; ext i j; simp

lemma covarianceHull_nonempty (C : UncertaintySet p_o) : (covarianceHull C).Nonempty :=
  ⟨0, zero_mem_covarianceHull C⟩

lemma covarianceHull_convex (C : UncertaintySet p_o) : Convex ℝ (covarianceHull C) :=
  convex_convexHull ℝ _

lemma covarianceHull_compact (C : UncertaintySet p_o) : IsCompact (covarianceHull C) := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin p_o) ↦
      Matrix.vecMulVec u.ofLp u.ofLp) := by
    apply continuous_matrix; intro i j; simp only [Matrix.vecMulVec_apply]; fun_prop
  exact (C.isCompact.image hcont).convexHull

lemma covarianceHull_posSemidef (C : UncertaintySet p_o)
    {K : Matrix (Fin p_o) (Fin p_o) ℝ} (hK : K ∈ covarianceHull C) : K.PosSemidef := by
  have hconv : Convex ℝ { M : Matrix (Fin p_o) (Fin p_o) ℝ | M.PosSemidef } :=
    fun M₁ hM₁ M₂ hM₂ a b ha hb _ ↦ (hM₁.smul ha).add (hM₂.smul hb)
  refine convexHull_min ?_ hconv hK
  rintro _ ⟨u, _, rfl⟩; rw [Set.mem_ofPred_eq]
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u.ofLp

private lemma dotProduct_vecMulVec_self (v u : EuclideanSpace ℝ (Fin p_o)) :
    v.ofLp ⬝ᵥ (Matrix.vecMulVec u.ofLp u.ofLp *ᵥ v.ofLp) = ⟪v, u⟫ ^ 2 := by
  simp only [dotProduct, mulVec, vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum, Finset.sum_mul, sq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

lemma quadForm_le_dualSeminormSq_of_mem_covarianceHull (C : UncertaintySet p_o)
    (v : EuclideanSpace ℝ (Fin p_o)) {K : Matrix (Fin p_o) (Fin p_o) ℝ}
    (hK : K ∈ covarianceHull C) : v.ofLp ⬝ᵥ (K *ᵥ v.ofLp) ≤ dualSeminormSq C v := by
  have hconv : Convex ℝ { M : Matrix (Fin p_o) (Fin p_o) ℝ |
      v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) ≤ dualSeminormSq C v } := by
    intro M₁ hM₁ M₂ hM₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at hM₁ hM₂ ⊢
    calc a * (v.ofLp ⬝ᵥ M₁ *ᵥ v.ofLp) + b * (v.ofLp ⬝ᵥ M₂ *ᵥ v.ofLp)
          ≤ a * dualSeminormSq C v + b * dualSeminormSq C v := by gcongr
      _ = (a + b) * dualSeminormSq C v := by ring
      _ = dualSeminormSq C v := by rw [hab, one_mul]
  refine convexHull_min ?_ hconv hK
  rintro _ ⟨u, hu, rfl⟩
  rw [Set.mem_ofPred_eq, dotProduct_vecMulVec_self]; exact inner_sq_le_dualSeminormSq C v hu

/-- Supremum of the quadratic form `v^\top K v` over `K \in \mathcal{K}` equals the dual
sensitivity seminorm squared `\|v\|_*^2`. -/
theorem sSup_quadForm_covarianceHull_eq_betaSens (C : UncertaintySet p_o)
    (v : EuclideanSpace ℝ (Fin p_o)) :
    sSup ((fun K : Matrix (Fin p_o) (Fin p_o) ℝ ↦ v.ofLp ⬝ᵥ (K *ᵥ v.ofLp)) ''
        covarianceHull C) = dualSeminormSq C v := by
  obtain ⟨u, hu, hu_eq⟩ := exists_mem_dualSeminormSq_eq C v
  refine le_antisymm ?_ ?_
  · refine csSup_le ((covarianceHull_nonempty C).image _) ?_
    rintro _ ⟨K, hK, rfl⟩; exact quadForm_le_dualSeminormSq_of_mem_covarianceHull C v hK
  · refine le_csSup ?_ ⟨Matrix.vecMulVec u.ofLp u.ofLp,
        subset_convexHull ℝ _ (mem_image_of_mem _ hu), ?_⟩
    · refine ⟨dualSeminormSq C v, ?_⟩
      rintro _ ⟨K, hK, rfl⟩; exact quadForm_le_dualSeminormSq_of_mem_covarianceHull C v hK
    · dsimp only; rw [dotProduct_vecMulVec_self, hu_eq]

/-- Embed an observational covariance matrix `K \in \mathbb{R}^{p_o \times p_o}` into the joint
observational-experimental space `\mathbb{R}^{(p_o + |\mathcal{E}|) \times (p_o + |\mathcal{E}|)}`
by zero-padding the experimental block. -/
def liftObsCov (E : Finset (Fin p_e)) (K : Matrix (Fin p_o) (Fin p_o) ℝ) :
    Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ := Matrix.fromBlocks K 0 0 0

lemma liftObsCov_def (E : Finset (Fin p_e)) (K : Matrix (Fin p_o) (Fin p_o) ℝ) :
    liftObsCov E K = Matrix.fromBlocks K 0 0 0 := rfl

@[simp, grind =] lemma liftObsCov_inl_inl (E : Finset (Fin p_e)) (K : Matrix (Fin p_o) (Fin p_o) ℝ)
    (i j : Fin p_o) : liftObsCov E K (Sum.inl i) (Sum.inl j) = K i j := rfl
@[simp, grind =] lemma liftObsCov_inl_inr (E : Finset (Fin p_e)) (K : Matrix (Fin p_o) (Fin p_o) ℝ)
    (i : Fin p_o) (j : E) : liftObsCov E K (Sum.inl i) (Sum.inr j) = 0 := rfl
@[simp, grind =] lemma liftObsCov_inr_inl (E : Finset (Fin p_e)) (K : Matrix (Fin p_o) (Fin p_o) ℝ)
    (i : E) (j : Fin p_o) : liftObsCov E K (Sum.inr i) (Sum.inl j) = 0 := rfl
@[simp, grind =] lemma liftObsCov_inr_inr (E : Finset (Fin p_e)) (K : Matrix (Fin p_o) (Fin p_o) ℝ)
    (i j : E) : liftObsCov E K (Sum.inr i) (Sum.inr j) = 0 := rfl

lemma liftObsCov_posSemidef {E : Finset (Fin p_e)} {K : Matrix (Fin p_o) (Fin p_o) ℝ}
    (hK : K.PosSemidef) : (liftObsCov E K).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [liftObsCov_def, Matrix.isHermitian_fromBlocks_iff]
    exact ⟨hK.isHermitian, by simp, by simp, by simp⟩
  · have hquad : star x ⬝ᵥ (liftObsCov E K *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (K *ᵥ (x ∘ Sum.inl)) := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, liftObsCov_inl_inl,
        liftObsCov_inl_inr, liftObsCov_inr_inl, liftObsCov_inr_inr, zero_mul,
        Finset.sum_const_zero, add_zero, mul_zero, Function.comp_apply]; rfl
    rw [hquad]; exact hK.dotProduct_mulVec_nonneg (x ∘ Sum.inl)

lemma alphaVar_liftObsCov {E : Finset (Fin p_e)} (K : Matrix (Fin p_o) (Fin p_o) ℝ)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    alphaVar (liftObsCov E K) a = (obsPart a).ofLp ⬝ᵥ (K *ᵥ (obsPart a).ofLp) := by
  rw [alphaVar_def]
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, liftObsCov_inl_inl, liftObsCov_inl_inr,
    liftObsCov_inr_inl, liftObsCov_inr_inr, zero_mul, Finset.sum_const_zero, add_zero, mul_zero,
    obsPart_apply]

/-- Augmented joint covariance matrix `V_{B, K} = \Sigma + B^2 \tilde{K}`. -/
def augmentedCov {E : Finset (Fin p_e)} (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (B : ℝ) (K : Matrix (Fin p_o) (Fin p_o) ℝ) : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ :=
  covM + (B ^ 2) • liftObsCov E K

lemma augmentedCov_def {E : Finset (Fin p_e)} (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (B : ℝ) (K : Matrix (Fin p_o) (Fin p_o) ℝ) :
    augmentedCov covM B K = covM + (B ^ 2) • liftObsCov E K := rfl

lemma augmentedCov_posDef {E : Finset (Fin p_e)} {covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ}
    (hcov : covM.PosDef) (B : ℝ) {K : Matrix (Fin p_o) (Fin p_o) ℝ} (hK : K.PosSemidef) :
    (augmentedCov covM B K).PosDef :=
  hcov.add_posSemidef ((liftObsCov_posSemidef hK).smul (sq_nonneg B))

lemma alphaVar_augmentedCov {E : Finset (Fin p_e)}
    (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ) (B : ℝ)
    (K : Matrix (Fin p_o) (Fin p_o) ℝ) (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    alphaVar (augmentedCov covM B K) a =
      alphaVar covM a + B ^ 2 * ((obsPart a).ofLp ⬝ᵥ (K *ᵥ (obsPart a).ofLp)) := by
  rw [alphaVar_def, augmentedCov_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, ← alphaVar_def, ← alphaVar_def, alphaVar_liftObsCov]

lemma sSup_alphaVar_augmentedCov_eq_riskCurve {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ) (B : ℝ)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    sSup ((fun K : Matrix (Fin p_o) (Fin p_o) ℝ ↦ alphaVar (augmentedCov covM B K) a) ''
        covarianceHull C) = riskCurve C covM a B := by
  simp_rw [alphaVar_augmentedCov]
  rw [riskCurve_def, betaSens_def, ← sSup_quadForm_covarianceHull_eq_betaSens C (obsPart a)]
  set S : Set ℝ := (fun K : Matrix (Fin p_o) (Fin p_o) ℝ ↦
      (obsPart a).ofLp ⬝ᵥ (K *ᵥ (obsPart a).ofLp)) '' covarianceHull C
  have hS_ne : S.Nonempty := (covarianceHull_nonempty C).image _
  have hS_bdd : BddAbove S := ⟨dualSeminormSq C (obsPart a), by
    rintro _ ⟨K, hK, rfl⟩; exact quadForm_le_dualSeminormSq_of_mem_covarianceHull C (obsPart a) hK⟩
  have himg : ((fun K : Matrix (Fin p_o) (Fin p_o) ℝ ↦
        alphaVar covM a + B ^ 2 * ((obsPart a).ofLp ⬝ᵥ (K *ᵥ (obsPart a).ofLp))) ''
        covarianceHull C) = (fun r : ℝ ↦ alphaVar covM a + B ^ 2 * r) '' S := by
    ext y; simp only [Set.mem_image, S]
    exact ⟨fun ⟨K, hK, h⟩ ↦ ⟨_, ⟨K, hK, rfl⟩, h⟩, fun ⟨_, ⟨K, hK, rfl⟩, h⟩ ↦ ⟨K, hK, h⟩⟩
  rw [himg]
  have himg_bdd : BddAbove ((fun r : ℝ ↦ alphaVar covM a + B ^ 2 * r) '' S) := by
    obtain ⟨M, hM⟩ := hS_bdd
    exact ⟨alphaVar covM a + B ^ 2 * M, by rintro _ ⟨r, hr, rfl⟩; dsimp only; gcongr; exact hM hr⟩
  refine le_antisymm (csSup_le (hS_ne.image _) (by
    rintro _ ⟨r, hr, rfl⟩; dsimp only; gcongr; exact le_csSup hS_bdd hr)) ?_
  by_cases hB0 : B ^ 2 = 0
  · obtain ⟨r₀, hr₀⟩ := hS_ne
    rw [hB0] at himg_bdd ⊢; simpa using le_csSup himg_bdd ⟨r₀, hr₀, rfl⟩
  · have hBpos : 0 < B ^ 2 := lt_of_le_of_ne (sq_nonneg B) (Ne.symm hB0)
    rw [add_comm (alphaVar covM a), ← le_sub_iff_add_le, ← le_div_iff₀' hBpos]
    refine csSup_le hS_ne fun r hr ↦ ?_
    rw [le_div_iff₀' hBpos, le_sub_iff_add_le, add_comm]; exact le_csSup himg_bdd ⟨r, hr, rfl⟩

private lemma exists_pos_mul_norm_sq_le_alphaVar {E : Finset (Fin p_e)}
    {covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ} (hcov : covM.PosDef) :
    ∃ c > 0, ∀ a : EuclideanSpace ℝ (Fin p_o ⊕ E), c * ‖a‖ ^ 2 ≤ alphaVar covM a := by
  by_cases hne : Nonempty (Fin p_o ⊕ E)
  · have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin p_o ⊕ E)) 1).Nonempty := by
      obtain ⟨i₀⟩ := hne
      refine ⟨WithLp.toLp 2 (Pi.single i₀ (1 : ℝ)), ?_⟩
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Pi.single_apply]
    obtain ⟨u, hu_mem, hu_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin p_o ⊕ E)) 1).exists_isMinOn
        hsphere_ne (continuous_alphaVar covM).continuousOn
    have hu_ne : u.ofLp ≠ 0 := by
      intro hzero; have hnorm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu_mem
      have hu0 : u = 0 := by ext i; exact congrFun hzero i
      rw [hu0, norm_zero] at hnorm; exact one_ne_zero hnorm.symm
    have hc_pos : 0 < alphaVar covM u := by
      rw [alphaVar_def]; simpa only [star_trivial] using hcov.dotProduct_mulVec_pos hu_ne
    refine ⟨alphaVar covM u, hc_pos, fun a ↦ ?_⟩
    by_cases ha0 : a = 0
    · subst ha0; simp [alphaVar_def]
    · have hanorm : 0 < ‖a‖ := norm_pos_iff.2 ha0
      have hasphere : (‖a‖⁻¹ • a) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p_o ⊕ E)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hanorm.le),
          inv_mul_cancel₀ hanorm.ne']
      have hle : alphaVar covM u ≤ alphaVar covM (‖a‖⁻¹ • a) := hu_min hasphere
      rw [alphaVar_smul, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hanorm)] at hle
      exact hle
  · refine ⟨1, zero_lt_one, fun a ↦ ?_⟩
    have ha0 : a = 0 := by ext i; exact (hne ⟨i⟩).elim
    subst ha0; simp [alphaVar_def]

/-- Saddle-point attainment and Sion minimax characterization for the risk curve:
`\min_{a : \Lambda_E^\top a = \omega} (\alpha(\Sigma, a) + B^2 \beta(C, a)) =
\sup_{K \in \mathcal{K}} \min_{a : \Lambda_E^\top a = \omega} a^\top V_{B, K} a`. -/
theorem minimax_riskCurve_eq_iSup_min_quadForm {E : Finset (Fin p_e)}
    (C : UncertaintySet p_o) {covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ}
    (hcov : covM.PosDef) {Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    (hΛ : Function.Injective Λ_E.mulVecLin) (ω : EuclideanSpace ℝ (Fin p)) (B : ℝ) :
    sInf ((fun a : EuclideanSpace ℝ (Fin p_o ⊕ E) ↦ riskCurve C covM a B) ''
        { a | Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp }) =
      sSup ((fun K : Matrix (Fin p_o) (Fin p_o) ℝ ↦
        sInf ((fun a : EuclideanSpace ℝ (Fin p_o ⊕ E) ↦
            alphaVar (augmentedCov covM B K) a) ''
          { a | Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp })) '' covarianceHull C) := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin p_o ⊕ E)) := { a | Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp }
  obtain ⟨hfeas₀, _, _⟩ := min_quadForm_witness hcov hΛ ω.ofLp
  let a₀ : EuclideanSpace ℝ (Fin p_o ⊕ E) :=
    WithLp.toLp 2 ((covM⁻¹ * Λ_E * (Λ_Eᵀ * covM⁻¹ * Λ_E)⁻¹) *ᵥ ω.ofLp)
  have ha₀ : a₀ ∈ A := hfeas₀
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_mul_norm_sq_le_alphaVar hcov
  let M₁ : ℝ := riskCurve C covM a₀ B
  let R : ℝ := Real.sqrt ((M₁ + 1) / c)
  have hR_sq : c * R ^ 2 = M₁ + 1 := by
    have hM₁ : 0 ≤ M₁ := riskCurve_nonneg C hcov.posSemidef a₀ B
    dsimp only [R]; rw [Real.sq_sqrt (by positivity)]; field_simp
  let X : Set (EuclideanSpace ℝ (Fin p_o ⊕ E)) := A ∩ Metric.closedBall 0 R
  have ha₀_X : a₀ ∈ X := by
    refine ⟨ha₀, mem_closedBall_zero_iff.2 ?_⟩
    have ha₀_le : c * ‖a₀‖ ^ 2 ≤ M₁ :=
      (hc_bound a₀).trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg B) (betaSens_nonneg C a₀)))
    have hnorm_sq : ‖a₀‖ ^ 2 ≤ R ^ 2 := by nlinarith
    exact (abs_le_of_sq_le_sq' hnorm_sq (Real.sqrt_nonneg _)).2
  have hA_conv : Convex ℝ A := by
    intro a₁ ha₁ a₂ ha₂ t₁ t₂ _ _ ht
    change Λ_Eᵀ *ᵥ (t₁ • a₁ + t₂ • a₂).ofLp = ω.ofLp
    have hvec : (t₁ • a₁ + t₂ • a₂).ofLp = t₁ • a₁.ofLp + t₂ • a₂.ofLp := rfl
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ha₁, ha₂,
      ← add_smul, ht, one_smul]
  have hX_conv : Convex ℝ X := hA_conv.inter (convex_closedBall 0 R)
  have hA_closed : IsClosed A := by
    have hcont : Continuous (fun a : EuclideanSpace ℝ (Fin p_o ⊕ E) ↦ Λ_Eᵀ *ᵥ a.ofLp) := by
      apply continuous_pi; intro i; simp only [mulVec, dotProduct]; fun_prop
    exact isClosed_eq hcont continuous_const
  have hX_compact : IsCompact X :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p_o ⊕ E)) R).of_isClosed_subset
      (hA_closed.inter Metric.isClosed_closedBall) inter_subset_right
  let Y : Set (Matrix (Fin p_o) (Fin p_o) ℝ) := covarianceHull C
  let f : EuclideanSpace ℝ (Fin p_o ⊕ E) → Matrix (Fin p_o) (Fin p_o) ℝ → ℝ :=
    fun a K ↦ alphaVar (augmentedCov covM B K) a
  have hfy : ∀ K ∈ Y, LowerSemicontinuousOn (fun a ↦ f a K) X := fun K _ ↦
    (continuous_alphaVar (augmentedCov covM B K)).continuousOn.lowerSemicontinuousOn
  have hfy' : ∀ K ∈ Y, QuasiconvexOn ℝ X (fun a ↦ f a K) := fun K hK ↦
    ((convexOn_alphaVar (augmentedCov_posDef hcov B
      (covarianceHull_posSemidef C hK)).posSemidef).subset (subset_univ _) hX_conv).quasiconvexOn
  have hfx : ∀ a ∈ X, UpperSemicontinuousOn (fun K ↦ f a K) Y := fun a _ ↦ by
    have hcont : Continuous (fun K : Matrix (Fin p_o) (Fin p_o) ℝ ↦ f a K) := by
      simp_rw [f, alphaVar_augmentedCov, dotProduct, mulVec]; fun_prop
    exact hcont.continuousOn.upperSemicontinuousOn
  have hfx' : ∀ a ∈ X, QuasiconcaveOn ℝ Y (fun K ↦ f a K) := fun a _ ↦ by
    have hconc : ConcaveOn ℝ Y (fun K : Matrix (Fin p_o) (Fin p_o) ℝ ↦ f a K) := by
      refine ⟨covarianceHull_convex C, fun K₁ _ K₂ _ t₁ t₂ _ _ ht ↦ ?_⟩
      simp only [f, alphaVar_augmentedCov, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      have h1 : t₁ * alphaVar covM a + t₂ * alphaVar covM a = alphaVar covM a := by
        rw [← add_mul, ht, one_mul]
      linarith
    exact hconc.quasiconcaveOn
  obtain ⟨aStar, haStar_X, KStar, hKStar_Y, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn ⟨a₀, ha₀_X⟩ hX_conv hX_compact hfy hfy'
      (covarianceHull_convex C) (covarianceHull_nonempty C) (covarianceHull_compact C) hfx hfx'
  have haStar_A : aStar ∈ A := haStar_X.1
  have houtside : ∀ a ∈ A, a ∉ X → ∀ K ∈ Y, f a₀ K ≤ f a K := by
    intro a haA haX K hK
    have hnorm_gt : R < ‖a‖ := by
      by_contra hle; exact haX ⟨haA, mem_closedBall_zero_iff.2 (not_lt.1 hle)⟩
    have ha_gt : M₁ < alphaVar covM a := by
      have hM₁ : 0 ≤ M₁ := riskCurve_nonneg C hcov.posSemidef a₀ B
      have hsq : R ^ 2 < ‖a‖ ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg ((M₁ + 1) / c)]) hnorm_gt
      have hmul : c * R ^ 2 < c * ‖a‖ ^ 2 := mul_lt_mul_of_pos_left hsq hc_pos
      linarith [hc_bound a]
    have ha₀_le : f a₀ K ≤ M₁ := by
      change f a₀ K ≤ riskCurve C covM a₀ B
      rw [← sSup_alphaVar_augmentedCov_eq_riskCurve C covM B a₀]
      refine le_csSup ⟨riskCurve C covM a₀ B, ?_⟩ ⟨K, hK, rfl⟩
      rintro _ ⟨K', hK', rfl⟩
      have hle := quadForm_le_dualSeminormSq_of_mem_covarianceHull C (obsPart a₀) hK'
      dsimp only [f]; rw [alphaVar_augmentedCov, riskCurve_def, betaSens_def]; gcongr
    have ha_le : alphaVar covM a ≤ f a K := by
      dsimp only [f]; rw [alphaVar_augmentedCov]
      have hK_nn : 0 ≤ (obsPart a).ofLp ⬝ᵥ (K *ᵥ (obsPart a).ofLp) := by
        simpa only [star_trivial] using
          (covarianceHull_posSemidef C hK).dotProduct_mulVec_nonneg (obsPart a).ofLp
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg B) hK_nn)
    linarith
  have haStar_min_KStar : ∀ a ∈ A, f aStar KStar ≤ f a KStar := fun a haA ↦
    if haX : a ∈ X then hsaddle a haX KStar hKStar_Y
    else (hsaddle a₀ ha₀_X KStar hKStar_Y).trans (houtside a haA haX KStar hKStar_Y)
  have hrisk_aStar_le : riskCurve C covM aStar B ≤ f aStar KStar := by
    rw [← sSup_alphaVar_augmentedCov_eq_riskCurve C covM B aStar]
    exact csSup_le ((covarianceHull_nonempty C).image _)
      (by rintro _ ⟨K, hK, rfl⟩; exact hsaddle aStar haStar_X K hK)
  have hweak : ∀ K ∈ Y, ∀ a ∈ A, sInf ((fun a' ↦ f a' K) '' A) ≤ riskCurve C covM a B := by
    intro K hK a haA
    have hbdd_K : BddBelow ((fun a' ↦ f a' K) '' A) := ⟨0, by
      rintro _ ⟨a', _, rfl⟩
      exact alphaVar_nonneg (augmentedCov_posDef hcov B
        (covarianceHull_posSemidef C hK)).posSemidef a'⟩
    have h2 : f a K ≤ riskCurve C covM a B := by
      rw [← sSup_alphaVar_augmentedCov_eq_riskCurve C covM B a]
      refine le_csSup ⟨riskCurve C covM a B, ?_⟩ ⟨K, hK, rfl⟩
      rintro _ ⟨K', hK', rfl⟩
      have hle := quadForm_le_dualSeminormSq_of_mem_covarianceHull C (obsPart a) hK'
      dsimp only [f]; rw [alphaVar_augmentedCov, riskCurve_def, betaSens_def]; gcongr
    exact (csInf_le hbdd_K ⟨a, haA, rfl⟩).trans h2
  have hKStar_inf : sInf ((fun a' ↦ f a' KStar) '' A) = f aStar KStar :=
    le_antisymm
      (csInf_le ⟨f aStar KStar, by rintro _ ⟨a, ha, rfl⟩; exact haStar_min_KStar a ha⟩
        ⟨aStar, haStar_A, rfl⟩)
      (le_csInf ⟨f aStar KStar, ⟨aStar, haStar_A, rfl⟩⟩
        (by rintro _ ⟨a, ha, rfl⟩; exact haStar_min_KStar a ha))
  have hbdd_risk : BddBelow ((fun a ↦ riskCurve C covM a B) '' A) :=
    ⟨0, by rintro _ ⟨a, _, rfl⟩; exact riskCurve_nonneg C hcov.posSemidef a B⟩
  have hlhs_eq : sInf ((fun a ↦ riskCurve C covM a B) '' A) = riskCurve C covM aStar B :=
    le_antisymm (csInf_le hbdd_risk ⟨aStar, haStar_A, rfl⟩)
      (le_csInf ⟨riskCurve C covM aStar B, ⟨aStar, haStar_A, rfl⟩⟩ (by
        rintro _ ⟨a, haA, rfl⟩
        exact (hrisk_aStar_le.trans_eq hKStar_inf.symm).trans (hweak KStar hKStar_Y a haA)))
  have hKStar_eq_risk : sInf ((fun a' ↦ f a' KStar) '' A) = riskCurve C covM aStar B :=
    le_antisymm (hweak KStar hKStar_Y aStar haStar_A) (hrisk_aStar_le.trans_eq hKStar_inf.symm)
  rw [hlhs_eq]; dsimp only [f, A, Y] at hKStar_eq_risk hweak ⊢
  exact le_antisymm
    (le_csSup ⟨riskCurve C covM aStar B, by rintro _ ⟨K, hK, rfl⟩; exact hweak K hK aStar haStar_A⟩
      ⟨KStar, hKStar_Y, hKStar_eq_risk⟩)
    (csSup_le ((covarianceHull_nonempty C).image _)
      (by rintro _ ⟨K, hK, rfl⟩; exact hweak K hK aStar haStar_A))

end CovarianceHullAndSion

/-! ### Audience prior class, Gaussian test priors, and profiled worst-case Bayes risk -/

section AudienceRisk

variable {p_o p p_e : ℕ}

/-- Admissible audience prior class `\Pi_B`: probability measures `\pi` on `(\theta, b)` with
finite second moments such that `\mathbb{E}_\pi[\langle q, b \rangle^2 \mid \theta] \le B^2
\|q\|_*^2` `\pi`-almost surely for every `q \in \mathbb{R}^{p_o}`. -/
def IsAdmissiblePrior (C : UncertaintySet p_o) (B : ℝ)
    (π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o))) : Prop :=
  IsProbabilityMeasure π ∧ MemLp Prod.fst 2 π ∧ MemLp Prod.snd 2 π ∧
    ∀ q : EuclideanSpace ℝ (Fin p_o),
      π[(fun x : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o) ↦ ⟪q, x.2⟫ ^ 2) |
        MeasurableSpace.comap Prod.fst inferInstance] ≤ᵐ[π] fun _ ↦ B ^ 2 * dualSeminormSq C q

lemma isAdmissiblePrior_def (C : UncertaintySet p_o) (B : ℝ)
    (π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o))) :
    IsAdmissiblePrior C B π ↔
      IsProbabilityMeasure π ∧ MemLp Prod.fst 2 π ∧ MemLp Prod.snd 2 π ∧
      ∀ q : EuclideanSpace ℝ (Fin p_o),
        π[(fun x : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o) ↦ ⟪q, x.2⟫ ^ 2) |
          MeasurableSpace.comap Prod.fst inferInstance] ≤ᵐ[π]
          fun _ ↦ B ^ 2 * dualSeminormSq C q := Iff.rfl

lemma isAdmissiblePrior_iff_sSup_uncertaintyBall (C : UncertaintySet p_o) (B : ℝ)
    (π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o))) :
    IsAdmissiblePrior C B π ↔
      IsProbabilityMeasure π ∧ MemLp Prod.fst 2 π ∧ MemLp Prod.snd 2 π ∧
      ∀ q : EuclideanSpace ℝ (Fin p_o),
        π[(fun x : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o) ↦ ⟪q, x.2⟫ ^ 2) |
          MeasurableSpace.comap Prod.fst inferInstance] ≤ᵐ[π]
          fun _ ↦ sSup ((fun b : EuclideanSpace ℝ (Fin p_o) ↦ ⟪q, b⟫ ^ 2) ''
            uncertaintyBall C B) := by
  simp_rw [isAdmissiblePrior_def, sSup_uncertaintyBall_inner_sq]

/-- Joint probability measure `\pi \otimes \mathcal{N}(0, \Sigma)` on `(\theta, b, \varepsilon)`.
-/
noncomputable def audienceJointMeasure (d : ExperimentDesign p_o p_e)
    (π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o))) :
    Measure ((EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
      EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)) := π.prod (multivariateGaussian 0 d.cov)

lemma audienceJointMeasure_def (d : ExperimentDesign p_o p_e)
    (π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o))) :
    audienceJointMeasure d π = π.prod (multivariateGaussian 0 d.cov) := rfl

/-- Reported statistic vector `\tilde{S}(\theta, b, \varepsilon) = \Lambda_{\mathcal{E}} \theta +
(b, 0)^\top + \varepsilon`. -/
def audienceReport (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (d : ExperimentDesign p_o p_e)
    (x : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
      EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)) :
    EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) := meanVec Λ d.experiments x.1.1 x.1.2 + x.2

lemma audienceReport_def (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (d : ExperimentDesign p_o p_e)
    (x : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
      EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)) :
    audienceReport Λ d x = meanVec Λ d.experiments x.1.1 x.1.2 + x.2 := rfl

private lemma audienceReport_eq_toEuclideanLin
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (d : ExperimentDesign p_o p_e)
    (x : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
      EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)) :
    audienceReport Λ d x = (Λ d.experiments).toEuclideanLin x.1.1 +
      (Matrix.fromRows (1 : Matrix (Fin p_o) (Fin p_o) ℝ)
        (0 : Matrix d.experiments (Fin p_o) ℝ)).toEuclideanLin x.1.2 + x.2 := by
  ext (i | j) <;>
    simp [audienceReport_def, meanVec_def, Matrix.toLpLin_apply, Matrix.fromRows_mulVec]

@[fun_prop]
lemma continuous_audienceReport (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (d : ExperimentDesign p_o p_e) : Continuous (audienceReport Λ d) := by
  rw [funext (audienceReport_eq_toEuclideanLin Λ d)]; fun_prop

@[fun_prop]
lemma measurable_audienceReport (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (d : ExperimentDesign p_o p_e) : Measurable (audienceReport Λ d) :=
  (continuous_audienceReport Λ d).measurable

/-- Expected squared-error Bayes risk
`L_\pi(\mathcal{E}, \Sigma) = \mathbb{E}_\pi[(\tau_L(\theta) - \mathbb{E}_\pi[\tau_L(\theta)
\mid \tilde{S}_{\mathcal{E}, \Sigma}])^2]`. -/
noncomputable def audienceBayesRisk (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (d : ExperimentDesign p_o p_e)
    (π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)))
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∫ x, (linearizedTarget τ θ₀ x.1.1 - ((audienceJointMeasure d π)[fun y ↦
    linearizedTarget τ θ₀ y.1.1 | MeasurableSpace.comap (audienceReport Λ d) inferInstance]) x) ^ 2
    ∂audienceJointMeasure d π

lemma audienceBayesRisk_def (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (d : ExperimentDesign p_o p_e)
    (π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)))
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    audienceBayesRisk Λ d π τ θ₀ = ∫ x, (linearizedTarget τ θ₀ x.1.1 -
      ((audienceJointMeasure d π)[fun y ↦ linearizedTarget τ θ₀ y.1.1 |
        MeasurableSpace.comap (audienceReport Λ d) inferInstance]) x) ^ 2
      ∂audienceJointMeasure d π := rfl

/-- Worst-case expected posterior risk `\bar{L}_B(\mathcal{E}, \Sigma) =
\sup_{\pi \in \Pi_B} L_\pi(\mathcal{E}, \Sigma)`. -/
noncomputable def worstCaseAudienceRisk
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (d : ExperimentDesign p_o p_e) (C : UncertaintySet p_o) (B : ℝ)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  sSup ((fun π ↦ audienceBayesRisk Λ d π τ θ₀) '' Set.ofPred (IsAdmissiblePrior C B))

lemma worstCaseAudienceRisk_def (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (d : ExperimentDesign p_o p_e) (C : UncertaintySet p_o) (B : ℝ)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    worstCaseAudienceRisk Λ d C B τ θ₀ =
      sSup ((fun π ↦ audienceBayesRisk Λ d π τ θ₀) '' Set.ofPred (IsAdmissiblePrior C B)) := rfl

/-- Product Gaussian test prior `\mathcal{N}(0, T^2 I_p) \otimes \mathcal{N}(0, B^2 K)` on
`(\theta, b)`. -/
noncomputable def gaussianTestPrior (T B : ℝ) (K : Matrix (Fin p_o) (Fin p_o) ℝ) :
    Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p))
    ((T ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))).prod
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p_o)) ((B ^ 2) • K))

lemma gaussianTestPrior_def (T B : ℝ) (K : Matrix (Fin p_o) (Fin p_o) ℝ) :
    gaussianTestPrior (p := p) T B K =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p))
        ((T ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))).prod
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p_o)) ((B ^ 2) • K)) := rfl

private lemma memLp_inner_const {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : Ω → E} (hf : MemLp f 2 μ) (c : E) :
    MemLp (fun x ↦ ⟪c, f x⟫) 2 μ := hf.continuousLinearMap_comp (innerSL ℝ c)

private lemma integral_inner_multivariateGaussian_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ∫ x, ⟪v, x⟫ ∂multivariateGaussian 0 S = 0 := by
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have hint : Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) ν :=
    IsGaussian.memLp_two_id.integrable one_le_two
  have hcomp := ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hint
  simpa [ν, integral_id_multivariateGaussian] using hcomp

private lemma integral_inner_sq_multivariateGaussian_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (v : EuclideanSpace ℝ ι) :
    ∫ x, ⟪v, x⟫ ^ 2 ∂multivariateGaussian 0 S = v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) := by
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have hmem : MemLp (fun x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫) 2 ν :=
    memLp_inner_const IsGaussian.memLp_two_id v
  have hmean : ∫ x, ⟪v, x⟫ ∂ν = 0 := integral_inner_multivariateGaussian_zero S v
  have hvar : Var[fun x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫; ν] = ∫ x, ⟪v, x⟫ ^ 2 ∂ν := by
    rw [variance_eq_integral hmem.aemeasurable, hmean]; simp
  have hcov : cov[fun x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫, fun x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫; ν] =
      v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) := by
    simpa only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq, Matrix.one_mul, Matrix.transpose_one,
      Matrix.mul_one] using TauCeti.Probability.covariance_inner_matrix_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) hS (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) v v
  rw [← hvar, ← covariance_self hmem.aemeasurable, hcov]

/-- Every Gaussian test prior `\mathcal{N}(0, T^2 I_p) \otimes \mathcal{N}(0, B^2 K)` with
`K \in \mathcal{K}` belongs to the admissible prior class `\Pi_B`. -/
theorem gaussianTestPrior_mem_priorClass (C : UncertaintySet p_o) (T B : ℝ)
    {K : Matrix (Fin p_o) (Fin p_o) ℝ} (hK : K ∈ covarianceHull C) :
    IsAdmissiblePrior C B (gaussianTestPrior (p := p) T B K) := by
  rw [isAdmissiblePrior_def, gaussianTestPrior_def]
  set μθ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p))
    ((T ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))
  set μb := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p_o)) ((B ^ 2) • K)
  have hBK_psd : ((B ^ 2) • K).PosSemidef := (covarianceHull_posSemidef C hK).smul (sq_nonneg B)
  refine ⟨inferInstance, IsGaussian.memLp_two_id.comp_fst μb,
    IsGaussian.memLp_two_id.comp_snd μθ, fun q ↦ ?_⟩
  have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o) ↦
      ⟪q, x.2⟫ ^ 2) (μθ.prod μb) :=
    (memLp_inner_const (IsGaussian.memLp_two_id.comp_snd μθ) q).integrable_sq
  set c : ℝ := ∫ b, ⟪q, b⟫ ^ 2 ∂μb
  have hce : (fun _ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o) ↦ c) =ᵐ[μθ.prod μb]
      (μθ.prod μb)[fun x ↦ ⟪q, x.2⟫ ^ 2 | MeasurableSpace.comap Prod.fst inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hf_int
      (fun s _ hs ↦ integrableOn_const hs.ne) (fun s hs _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable
    rcases hs with ⟨A, _, rfl⟩
    have hprod_set : (Prod.fst ⁻¹' A :
        Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o))) = A ×ˢ univ := by ext x; simp
    rw [hprod_set, setIntegral_const, measureReal_def, Measure.prod_prod, measure_univ,
      mul_one, smul_eq_mul]
    have hmul := setIntegral_prod_mul (μ := μθ) (ν := μb)
      (fun _ : EuclideanSpace ℝ (Fin p) ↦ (1 : ℝ))
      (fun b : EuclideanSpace ℝ (Fin p_o) ↦ ⟪q, b⟫ ^ 2) A univ
    simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one, setIntegral_univ] at hmul
    exact hmul.symm
  have hc_le : c ≤ B ^ 2 * dualSeminormSq C q := by
    rw [show c = ∫ b, ⟪q, b⟫ ^ 2 ∂μb from rfl,
      integral_inner_sq_multivariateGaussian_zero hBK_psd q, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (quadForm_le_dualSeminormSq_of_mem_covarianceHull C q hK) (sq_nonneg B)
  filter_upwards [hce] with x hx; rw [← hx]; exact hc_le

private lemma posSemidef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) {S₂ : Matrix κ κ ℝ} (hS₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  rcases nonempty_fintype ι with ⟨_⟩; rcases nonempty_fintype κ with ⟨_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_fromBlocks_iff]
    exact ⟨hS₁.isHermitian, by simp, by simp, hS₂.isHermitian⟩
  · have hquad : star x ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (S₁ *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ (S₂ *ᵥ (x ∘ Sum.inr)) := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        Function.comp_apply]; rfl
    rw [hquad]; exact add_nonneg (hS₁.dotProduct_mulVec_nonneg _) (hS₂.dotProduct_mulVec_nonneg _)

private lemma prod_multivariateGaussian_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef)
    {S₂ : Matrix κ κ ℝ} (hS₂ : S₂.PosSemidef) :
    (multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂) =
      (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂)).map EuclideanSpace.sumEquivProd := by
  have hS : (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := posSemidef_fromBlocks_diag hS₁ hS₂
  have hind : IndepFun (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).1)
      (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).2)
      (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂)) := by
    rw [TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0 hS]; ext i j; rfl
  have h1 : HasLaw (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).1)
      (multivariateGaussian 0 S₁) (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂)) := by
    refine ⟨by fun_prop, ?_⟩
    have hmap := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (ι ⊕ κ)) hS Sum.inl
    have hzero : (WithLp.toLp 2 fun k : ι ↦ (0 : EuclideanSpace ℝ (ι ⊕ κ)) (Sum.inl k)) = 0 := by
      ext i; rfl
    have hsub : (Matrix.fromBlocks S₁ 0 0 S₂).submatrix Sum.inl Sum.inl = S₁ := by ext i j; rfl
    rwa [hzero, hsub] at hmap
  have h2 : HasLaw (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).2)
      (multivariateGaussian 0 S₂) (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂)) := by
    refine ⟨by fun_prop, ?_⟩
    have hmap := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (ι ⊕ κ)) hS Sum.inr
    have hzero : (WithLp.toLp 2 fun k : κ ↦ (0 : EuclideanSpace ℝ (ι ⊕ κ)) (Sum.inr k)) = 0 := by
      ext i; rfl
    have hsub : (Matrix.fromBlocks S₁ 0 0 S₂).submatrix Sum.inr Sum.inr = S₂ := by ext i j; rfl
    rwa [hzero, hsub] at hmap
  exact (hind.hasLaw_prod h1 h2).map_eq.symm

private lemma integral_sq_sub_condExp_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {Y Z : Ω → ℝ} (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) (hZm : StronglyMeasurable[m] Z) :
    ∫ x, (Y x - (μ[Y | m]) x) ^ 2 ∂μ ≤ ∫ x, (Z x - Y x) ^ 2 ∂μ := by
  set Yhat := μ[Y | m]
  have hYhat_mem : MemLp Yhat 2 μ := hY.condExp one_le_two
  have hdiff1 : MemLp (Z - Yhat) 2 μ := hZ.sub hYhat_mem
  have hdiff2 : MemLp (Y - Yhat) 2 μ := hY.sub hYhat_mem
  have hprod_int : Integrable ((Z - Yhat) * (Y - Yhat)) μ := hdiff1.integrable_mul hdiff2
  have hcond_zero : μ[Y - Yhat | m] =ᵐ[μ] 0 := by
    refine (condExp_sub (hY.integrable one_le_two) integrable_condExp m).trans ?_
    rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp, sub_self]
  have hcross_zero : ∫ x, (Z x - Yhat x) * (Y x - Yhat x) ∂μ = 0 := by
    rw [← integral_condExp hm]
    have hpull := condExp_mul_of_stronglyMeasurable_left (μ := μ)
      (hZm.sub stronglyMeasurable_condExp) hprod_int (hdiff2.integrable one_le_two)
    have hae0 : μ[(Z - Yhat) * (Y - Yhat) | m] =ᵐ[μ] 0 := by
      filter_upwards [hpull, hcond_zero] with x hx1 hx2
      change μ[(Z - Yhat) * (Y - Yhat) | m] x = 0
      rw [hx1, Pi.mul_apply, show (Y - Yhat) = Y - μ[Y | m] from rfl, hx2, Pi.zero_apply, mul_zero]
    exact (integral_congr_ae hae0).trans (by simp)
  have hsq1 : Integrable (fun x ↦ (Y x - Yhat x) ^ 2) μ := hdiff2.integrable_sq
  have hsq2 : Integrable (fun x ↦ (Z x - Yhat x) ^ 2) μ := hdiff1.integrable_sq
  have hlin : Integrable (fun x ↦ 2 * ((Z x - Yhat x) * (Y x - Yhat x))) μ :=
    hprod_int.const_mul 2
  calc ∫ x, (Y x - Yhat x) ^ 2 ∂μ
        ≤ ∫ x, (Y x - Yhat x) ^ 2 ∂μ + ∫ x, (Z x - Yhat x) ^ 2 ∂μ :=
          le_add_of_nonneg_right (integral_nonneg fun x ↦ sq_nonneg (Z x - Yhat x))
    _ = ∫ x, ((Y x - Yhat x) ^ 2 + (Z x - Yhat x) ^ 2) ∂μ := (integral_add hsq1 hsq2).symm
    _ = ∫ x, ((Y x - Yhat x) ^ 2 + (Z x - Yhat x) ^ 2) ∂μ -
          ∫ x, 2 * ((Z x - Yhat x) * (Y x - Yhat x)) ∂μ := by
          rw [integral_const_mul, hcross_zero, mul_zero, sub_zero]
    _ = ∫ x, (((Y x - Yhat x) ^ 2 + (Z x - Yhat x) ^ 2) -
          2 * ((Z x - Yhat x) * (Y x - Yhat x))) ∂μ := (integral_sub (hsq1.add hsq2) hlin).symm
    _ = ∫ x, (Z x - Y x) ^ 2 ∂μ := integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

/-- Exact Bayes risk of a Gaussian test prior `\mathcal{N}(0, T^2 I_p) \otimes \mathcal{N}(0, B^2
K)` for `T > 0`, expressed via the Woodbury posterior covariance formula. -/
theorem audienceBayesRisk_gaussianTestPrior_eq
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    {d : ExperimentDesign p_o p_e} (hcov : d.cov.PosDef) {T : ℝ} (hT : 0 < T) (B : ℝ)
    {K : Matrix (Fin p_o) (Fin p_o) ℝ} (hK : K.PosSemidef)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    audienceBayesRisk Λ d (gaussianTestPrior (p := p) T B K) τ θ₀ =
      (gradient τ θ₀).ofLp ⬝ᵥ (((T ^ 2)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) +
          (Λ d.experiments)ᵀ * (augmentedCov d.cov B K)⁻¹ * Λ d.experiments)⁻¹ *ᵥ
        (gradient τ θ₀).ofLp) := by
  set E := d.experiments; set Λ_E := Λ E
  let Sθ : Matrix (Fin p) (Fin p) ℝ := (T ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)
  let Sb : Matrix (Fin p_o) (Fin p_o) ℝ := (B ^ 2) • K
  have hSθ : Sθ.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg T)
  have hSb : Sb.PosSemidef := hK.smul (sq_nonneg B)
  let S_bε := Matrix.fromBlocks Sb 0 0 d.cov
  have hS_bε : S_bε.PosSemidef := posSemidef_fromBlocks_diag hSb hcov.posSemidef
  let S_triple := Matrix.fromBlocks Sθ 0 0 S_bε
  have hS_triple : S_triple.PosSemidef := posSemidef_fromBlocks_diag hSθ hS_bε
  set π := gaussianTestPrior (p := p) T B K; set μ := audienceJointMeasure d π
  have hμ_prob : IsProbabilityMeasure μ := by
    dsimp only [μ, π]; rw [audienceJointMeasure_def, gaussianTestPrior_def]; infer_instance
  let unpack : EuclideanSpace ℝ (Fin p ⊕ (Fin p_o ⊕ (Fin p_o ⊕ E))) →
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) × EuclideanSpace ℝ (Fin p_o ⊕ E) :=
    fun z ↦ (((EuclideanSpace.sumEquivProd z).1,
        (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).2).1),
      (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).2).2)
  have hunpack_meas : Measurable unpack := by fun_prop
  have hμ_eq : μ = (multivariateGaussian 0 S_triple).map unpack := by
    dsimp only [μ, π]; rw [audienceJointMeasure_def, gaussianTestPrior_def]
    change ((multivariateGaussian 0 Sθ).prod (multivariateGaussian 0 Sb)).prod
      (multivariateGaussian 0 d.cov) = _
    rw [← (measurePreserving_prodAssoc (multivariateGaussian 0 Sθ) (multivariateGaussian 0 Sb)
      (multivariateGaussian 0 d.cov)).symm.map_eq,
      prod_multivariateGaussian_zero hSb hcov.posSemidef]
    have hmapA : (multivariateGaussian 0 Sθ).prod
        ((multivariateGaussian 0 S_bε).map EuclideanSpace.sumEquivProd) =
        ((multivariateGaussian 0 Sθ).prod (multivariateGaussian 0 S_bε)).map
          (Prod.map id EuclideanSpace.sumEquivProd) := by
      rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
    rw [hmapA, prod_multivariateGaussian_zero hSθ hS_bε,
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  let Jobs : Matrix (Fin p_o ⊕ E) (Fin p_o) ℝ := Matrix.fromRows 1 0
  let L : Matrix (Fin p ⊕ (Fin p_o ⊕ E)) (Fin p ⊕ (Fin p_o ⊕ (Fin p_o ⊕ E))) ℝ :=
    Matrix.fromBlocks 1 0 Λ_E (Matrix.fromCols Jobs 1)
  let Φ : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
      EuclideanSpace ℝ (Fin p_o ⊕ E) → EuclideanSpace ℝ (Fin p ⊕ (Fin p_o ⊕ E)) :=
    fun x ↦ EuclideanSpace.sumEquivProd.symm (x.1.1, audienceReport Λ d x)
  have hΦ_unpack : Φ ∘ unpack = L.toEuclideanLin := by
    ext z i
    have hmul : L *ᵥ z.ofLp = (z.ofLp ∘ Sum.inl) ⊕ᵥ (Λ_E *ᵥ (z.ofLp ∘ Sum.inl) +
        (Jobs *ᵥ ((z.ofLp ∘ Sum.inr) ∘ Sum.inl) + ((z.ofLp ∘ Sum.inr) ∘ Sum.inr))) := by
      simp only [L, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
        Matrix.fromCols_mulVec]
    change (Φ (unpack z)).ofLp i = (L *ᵥ z.ofLp) i; rw [hmul]
    rcases i with i | (i | j)
    · rfl
    · dsimp only [Φ, unpack, Jobs, Λ_E, E]
      simp [audienceReport_def, meanVec_def, Matrix.fromRows_mulVec, Matrix.one_mulVec,
        add_assoc]; rfl
    · dsimp only [Φ, unpack, Jobs, Λ_E, E]
      simp [audienceReport_def, meanVec_def, Matrix.fromRows_mulVec, Matrix.zero_mulVec]; rfl
  let S_joint : Matrix (Fin p ⊕ (Fin p_o ⊕ E)) (Fin p ⊕ (Fin p_o ⊕ E)) ℝ := L * S_triple * Lᵀ
  have hS_joint_psd : S_joint.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS_triple.mul_mul_conjTranspose_same L
  have hΦ_law : HasLaw Φ (multivariateGaussian 0 S_joint) μ := by
    refine ⟨by fun_prop, ?_⟩
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian 0 hS_triple L 0
    simp only [map_zero, add_zero] at hmap
    rw [hμ_eq, Measure.map_map (by fun_prop) hunpack_meas, hΦ_unpack, hmap]
  set V : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ := augmentedCov d.cov B K
  have hV : V.PosDef := augmentedCov_posDef hcov B hK
  have hS_joint_blocks : S_joint =
      Matrix.fromBlocks Sθ ((T ^ 2) • Λ_Eᵀ) ((T ^ 2) • Λ_E) ((T ^ 2) • (Λ_E * Λ_Eᵀ) + V) := by
    let I_p : Matrix (Fin p) (Fin p) ℝ := 1; let I_o : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ := 1
    have hL_tr : Lᵀ = Matrix.fromBlocks I_p Λ_Eᵀ 0 (Matrix.fromCols Jobs I_o)ᵀ := by
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero]
    have hmid : Matrix.fromCols Jobs I_o * S_bε * (Matrix.fromCols Jobs I_o)ᵀ = V := by
      ext (i | i) (j | j) <;> simp [Jobs, I_o, S_bε, V, augmentedCov_def, Sb, liftObsCov_def,
        Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]; ring
    calc S_joint = Matrix.fromBlocks I_p 0 Λ_E (Matrix.fromCols Jobs I_o) *
          Matrix.fromBlocks Sθ 0 0 S_bε *
          Matrix.fromBlocks I_p Λ_Eᵀ 0 (Matrix.fromCols Jobs I_o)ᵀ := by rw [← hL_tr]
      _ = Matrix.fromBlocks Sθ (Sθ * Λ_Eᵀ) (Λ_E * Sθ) (Λ_E * (Sθ * Λ_Eᵀ) +
            Matrix.fromCols Jobs I_o * (S_bε * (Matrix.fromCols Jobs I_o)ᵀ)) := by
          simp only [Matrix.fromBlocks_multiply, I_p, Matrix.one_mul, Matrix.mul_zero, add_zero,
            Matrix.zero_mul, zero_add, Matrix.mul_one, Matrix.mul_assoc]
      _ = Matrix.fromBlocks Sθ ((T ^ 2) • Λ_Eᵀ) ((T ^ 2) • Λ_E)
            ((T ^ 2) • (Λ_E * Λ_Eᵀ) + V) := by
          rw [← Matrix.mul_assoc (Matrix.fromCols Jobs I_o) S_bε, hmid]
          simp only [Sθ, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hS11 : S_joint.submatrix Sum.inl Sum.inl = Sθ := by ext i j; simp [hS_joint_blocks]
  have hS12 : S_joint.submatrix Sum.inl Sum.inr = (T ^ 2) • Λ_Eᵀ := by
    ext i j; simp [hS_joint_blocks]
  have hS21 : S_joint.submatrix Sum.inr Sum.inl = (T ^ 2) • Λ_E := by
    ext i j; simp [hS_joint_blocks]
  have hS22_eq : S_joint.submatrix Sum.inr Sum.inr = (T ^ 2) • (Λ_E * Λ_Eᵀ) + V := by
    ext i j; simp [hS_joint_blocks]
  have hS22 : (S_joint.submatrix Sum.inr Sum.inr).PosDef := by
    rw [hS22_eq]
    have hLL : (Λ_E * Λ_Eᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose Λ_E
    have hpos := hV.add_posSemidef (hLL.smul (sq_nonneg T)); rwa [add_comm] at hpos
  let A_reg : Matrix (Fin p) (Fin p_o ⊕ E) ℝ :=
    S_joint.submatrix Sum.inl Sum.inr * (S_joint.submatrix Sum.inr Sum.inr)⁻¹
  let R : ((EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
      EuclideanSpace ℝ (Fin p_o ⊕ E)) → EuclideanSpace ℝ (Fin p) :=
    fun x ↦ x.1.1 - A_reg.toEuclideanLin (audienceReport Λ d x)
  have hIndep : IndepFun R (audienceReport Λ d) μ := by
    have hind := hΦ_law.indepFun_gaussianResidual
    have hR_eq : R = fun ω ↦ (EuclideanSpace.sumEquivProd (Φ ω)).1 -
        (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin p ⊕ (Fin p_o ⊕ E)))).1 -
        (S_joint.submatrix Sum.inl Sum.inr *
          (S_joint.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
          ((EuclideanSpace.sumEquivProd (Φ ω)).2 -
            (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin p ⊕ (Fin p_o ⊕ E)))).2) := by
      ext x i; simp [R, Φ, A_reg, Matrix.covariancePseudoInverse_of_posDef hS22]
    rw [hR_eq]; simpa [Φ] using hind
  have hR_law : HasLaw R (multivariateGaussian 0 S_joint.gaussianCondCov) μ := by
    let M_res : Matrix (Fin p) (Fin p ⊕ (Fin p_o ⊕ E)) ℝ := Matrix.fromCols 1 (-A_reg)
    have hR_lin : R = M_res.toEuclideanLin ∘ Φ := by
      ext x i; simp [R, M_res, Φ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, sub_eq_add_neg]
    have hM_cov : M_res * S_joint * M_resᵀ = S_joint.gaussianCondCov := by
      rw [Matrix.gaussianCondCov_of_posDef hS22]
      let S₁₁ := S_joint.submatrix Sum.inl Sum.inl; let S₁₂ := S_joint.submatrix Sum.inl Sum.inr
      let S₂₁ := S_joint.submatrix Sum.inr Sum.inl; let S₂₂ := S_joint.submatrix Sum.inr Sum.inr
      have hblocks : Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ = S_joint := by
        ext (i | i) (j | j) <;> rfl
      have hS22_unit : IsUnit S₂₂.det := (Matrix.isUnit_iff_isUnit_det S₂₂).mp hS22.isUnit
      have hA_mul : A_reg * S₂₂ = S₁₂ := by
        change S₁₂ * S₂₂⁻¹ * S₂₂ = S₁₂
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul S₂₂ hS22_unit, Matrix.mul_one]
      calc Matrix.fromCols 1 (-A_reg) * S_joint * (Matrix.fromCols 1 (-A_reg))ᵀ
            = Matrix.fromCols 1 (-A_reg) * Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ *
                (Matrix.fromCols 1 (-A_reg))ᵀ := by rw [← hblocks]
        _ = (S₁₁ - A_reg * S₂₁) * 1 + (S₁₂ - A_reg * S₂₂) * (-A_reg)ᵀ := by
          simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
            Matrix.fromCols_mul_fromRows, sub_eq_add_neg]
        _ = S₁₁ - S₁₂ * S₂₂⁻¹ * S₂₁ := by
          rw [hA_mul, sub_self, Matrix.zero_mul, add_zero, Matrix.mul_one]
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian 0 hS_joint_psd M_res 0
    simp only [map_zero, add_zero, hM_cov] at hmap
    rw [hR_lin]; exact HasLaw.comp ⟨by fun_prop, hmap⟩ hΦ_law
  let ω := gradient τ θ₀; let ω₀ := τ θ₀ - ⟪ω, θ₀⟫
  let Y : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
      EuclideanSpace ℝ (Fin p_o ⊕ E) → ℝ := fun x ↦ linearizedTarget τ θ₀ x.1.1
  let g : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
      EuclideanSpace ℝ (Fin p_o ⊕ E) → ℝ :=
    fun x ↦ ω₀ + ⟪ω, A_reg.toEuclideanLin (audienceReport Λ d x)⟫
  let η : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
      EuclideanSpace ℝ (Fin p_o ⊕ E) → ℝ := fun x ↦ ⟪ω, R x⟫
  have hY_eq : Y = g + η := by
    ext x; have hx_split : x.1.1 = A_reg.toEuclideanLin (audienceReport Λ d x) + R x := by simp [R]
    dsimp only [Y, g, η, Pi.add_apply]
    rw [linearizedTarget_eq_add_inner, hx_split, inner_add_right]; ring
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap (audienceReport Λ d) inferInstance] g := by
    have hcont : Continuous (fun s : EuclideanSpace ℝ (Fin p_o ⊕ E) ↦
        ω₀ + ⟪ω, A_reg.toEuclideanLin s⟫) := by fun_prop
    exact (hcont.measurable.comp (comap_measurable (audienceReport Λ d))).stronglyMeasurable
  have hR_mem : MemLp R 2 μ := (memLp_map_measure_iff aestronglyMeasurable_id
    hR_law.aemeasurable).1 (hR_law.map_eq ▸ IsGaussian.memLp_two_id)
  have hη_mem : MemLp η 2 μ := memLp_inner_const hR_mem ω
  have hS_mem : MemLp (audienceReport Λ d) 2 μ := by
    have hΦ_mem : MemLp Φ 2 μ := (memLp_map_measure_iff aestronglyMeasurable_id
      hΦ_law.aemeasurable).1 (hΦ_law.map_eq ▸ IsGaussian.memLp_two_id)
    exact hΦ_mem.continuousLinearMap_comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin p_o ⊕ E)) ∘L
        EuclideanSpace.sumEquivProd.toContinuousLinearMap)
  have hg_mem : MemLp g 2 μ := (memLp_const ω₀).add (memLp_inner_const
    (hS_mem.continuousLinearMap_comp A_reg.toEuclideanLin.toContinuousLinearMap) ω)
  have hg_ce : μ[g | MeasurableSpace.comap (audienceReport Λ d) inferInstance] = g :=
    condExp_of_stronglyMeasurable (measurable_audienceReport Λ d).comap_le hg_sm
      (hg_mem.integrable one_le_two)
  have hη_ce : μ[η | MeasurableSpace.comap (audienceReport Λ d) inferInstance] =ᵐ[μ] 0 := by
    have hind_η : IndepFun η (audienceReport Λ d) μ := hIndep.comp (by fun_prop) measurable_id
    have hη_meas : Measurable η := by fun_prop
    have hce := condExp_indep_eq hη_meas.comap_le
      (measurable_audienceReport Λ d).comap_le (comap_measurable η).stronglyMeasurable hind_η
    have hint_η : ∫ x, η x ∂μ = 0 := by
      rw [show η = (fun r : EuclideanSpace ℝ (Fin p) ↦ ⟪ω, r⟫) ∘ R from rfl,
        hR_law.integral_comp (by fun_prop), integral_inner_multivariateGaussian_zero]
    filter_upwards [hce] with x hx
    change μ[η | MeasurableSpace.comap (audienceReport Λ d) inferInstance] x = 0; rw [hx, hint_η]
  have hY_ce : μ[Y | MeasurableSpace.comap (audienceReport Λ d) inferInstance] =ᵐ[μ] g := by
    rw [hY_eq]
    refine (condExp_add (hg_mem.integrable one_le_two) (hη_mem.integrable one_le_two)
      (MeasurableSpace.comap (audienceReport Λ d) inferInstance)).trans ?_
    filter_upwards [hη_ce] with x hx; rw [Pi.add_apply, hg_ce, hx, Pi.zero_apply, add_zero]
  have hres_ae :
      (fun x ↦ (Y x - (μ[Y | MeasurableSpace.comap (audienceReport Λ d) inferInstance]) x) ^ 2)
        =ᵐ[μ] fun x ↦ ⟪ω, R x⟫ ^ 2 := by
    filter_upwards [hY_ce] with x hx
    rw [show Y x = g x + η x from congrFun hY_eq x, hx, add_sub_cancel_left]
  have hcov_eq : S_joint.gaussianCondCov =
      ((T ^ 2)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) + Λ_Eᵀ * V⁻¹ * Λ_E)⁻¹ := by
    rw [Matrix.gaussianCondCov_of_posDef hS22, hS11, hS12, hS21, hS22_eq, woodbury_inv_eq hV hT Λ_E]
    simp only [Sθ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hpow : T ^ 2 * T ^ 2 = T ^ 4 := by ring
    rw [hpow]
  rw [audienceBayesRisk_def]
  change ∫ x, (Y x - (μ[Y | MeasurableSpace.comap (audienceReport Λ d) inferInstance]) x) ^ 2 ∂μ = _
  rw [integral_congr_ae hres_ae,
    show (fun x ↦ ⟪ω, R x⟫ ^ 2) = (fun r : EuclideanSpace ℝ (Fin p) ↦ ⟪ω, r⟫ ^ 2) ∘ R from rfl,
    hR_law.integral_comp (by fun_prop),
    integral_inner_sq_multivariateGaussian_zero hS_joint_psd.gaussianCondCov ω, hcov_eq]

/-- Profiled worst-case audience Bayes risk equals the minimum linear risk curve:
`\bar{L}_B(\mathcal{E}, \Sigma) = \min_{a : \Lambda_{\mathcal{E}}^\top a = \omega}
R_B(\mathcal{E}, \Sigma, a)`. -/
theorem worstCaseAudienceRisk_eq_min_riskCurve
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    {d : ExperimentDesign p_o p_e} (hcov : d.cov.PosDef)
    (hΛ : Function.Injective (Λ d.experiments).mulVecLin) (C : UncertaintySet p_o) (B : ℝ)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    worstCaseAudienceRisk Λ d C B τ θ₀ =
      sInf ((fun a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) ↦ riskCurve C d.cov a B) ''
        { a | (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp }) := by
  set E := d.experiments; set Λ_E := Λ E; set ω := gradient τ θ₀; set ω₀ := τ θ₀ - ⟪ω, θ₀⟫
  let A : Set (EuclideanSpace ℝ (Fin p_o ⊕ E)) := { a | Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp }
  let priorSet : Set (Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o))) :=
    Set.ofPred (IsAdmissiblePrior C B)
  have hprior_ne : priorSet.Nonempty := ⟨gaussianTestPrior (p := p) 1 B 0,
    gaussianTestPrior_mem_priorClass C 1 B (zero_mem_covarianceHull C)⟩
  have hupper_pt : ∀ π ∈ priorSet, ∀ a ∈ A,
      audienceBayesRisk Λ d π τ θ₀ ≤ riskCurve C d.cov a B := by
    intro π hπ a ha
    rcases (isAdmissiblePrior_def C B π).1 hπ with ⟨hπ_prob, hπ_fst, hπ_snd, hπ_cond⟩
    have : IsProbabilityMeasure π := hπ_prob
    set μ := audienceJointMeasure d π
    have hμ_prob : IsProbabilityMeasure μ := by
      dsimp only [μ]; rw [audienceJointMeasure_def]; infer_instance
    set S := audienceReport Λ d
    let Y : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
        EuclideanSpace ℝ (Fin p_o ⊕ E) → ℝ := fun x ↦ linearizedTarget τ θ₀ x.1.1
    let Z : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
        EuclideanSpace ℝ (Fin p_o ⊕ E) → ℝ := fun x ↦ ω₀ + ⟪a, S x⟫
    have hY_mem : MemLp Y 2 μ := by
      have h1 : MemLp (fun x : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
          EuclideanSpace ℝ (Fin p_o ⊕ E) ↦ x.1.1) 2 μ :=
        hπ_fst.comp_fst (multivariateGaussian 0 d.cov)
      have hY_eq : Y = fun x ↦ ω₀ + ⟪ω, x.1.1⟫ := by
        ext x; exact linearizedTarget_eq_add_inner τ θ₀ x.1.1
      rw [hY_eq]; exact (memLp_const ω₀).add (memLp_inner_const h1 ω)
    have hZ_mem : MemLp Z 2 μ := by
      have hθ : MemLp (fun x : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
          EuclideanSpace ℝ (Fin p_o ⊕ E) ↦ x.1.1) 2 μ :=
        hπ_fst.comp_fst (multivariateGaussian 0 d.cov)
      have hb : MemLp (fun x : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
          EuclideanSpace ℝ (Fin p_o ⊕ E) ↦ x.1.2) 2 μ :=
        hπ_snd.comp_fst (multivariateGaussian 0 d.cov)
      have hε : MemLp (fun x : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
          EuclideanSpace ℝ (Fin p_o ⊕ E) ↦ x.2) 2 μ := IsGaussian.memLp_two_id.comp_snd π
      have hS_eq : S = fun x ↦
          WithLp.toLp 2 (Λ_E *ᵥ x.1.1.ofLp) + embedBias E x.1.2 + x.2 := by ext x i; rfl
      have hZ_eq : Z = fun x ↦ ω₀ + ⟪WithLp.toLp 2 (Λ_Eᵀ *ᵥ a.ofLp), x.1.1⟫ +
          ⟪obsPart a, x.1.2⟫ + ⟪a, x.2⟫ := by
        ext x; dsimp only [Z]; rw [hS_eq, inner_add_right, inner_meanVec_eq]; ring
      rw [hZ_eq]
      exact (((memLp_const ω₀).add (memLp_inner_const hθ _)).add
        (memLp_inner_const hb _)).add (memLp_inner_const hε a)
    have hZm : StronglyMeasurable[MeasurableSpace.comap S inferInstance] Z := by
      have hcont : Continuous (fun s : EuclideanSpace ℝ (Fin p_o ⊕ E) ↦ ω₀ + ⟪a, s⟫) := by fun_prop
      exact (hcont.measurable.comp (comap_measurable S)).stronglyMeasurable
    have hle_est : audienceBayesRisk Λ d π τ θ₀ ≤ ∫ x, (Z x - Y x) ^ 2 ∂μ := by
      rw [audienceBayesRisk_def]
      exact integral_sq_sub_condExp_le (μ := μ) (measurable_audienceReport Λ d).comap_le
        hY_mem hZ_mem hZm
    have hdiff_eq : ∀ x, Z x - Y x = ⟪obsPart a, x.1.2⟫ + ⟪a, x.2⟫ := by
      intro x; dsimp only [Z, Y, S]
      rw [audienceReport_def, meanVec_def, inner_add_right, inner_meanVec_eq,
        linearizedTarget_eq_add_inner]
      have ha' : WithLp.toLp 2 (Λ_Eᵀ *ᵥ a.ofLp) = ω := by ext j; exact congrFun ha j
      rw [ha']; ring
    let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p_o ⊕ E)) d.cov
    let f₁ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o) → ℝ := fun q ↦ ⟪obsPart a, q.2⟫
    let f₂ : EuclideanSpace ℝ (Fin p_o ⊕ E) → ℝ := fun ε ↦ ⟪a, ε⟫
    have hf₁_mem : MemLp f₁ 2 π := memLp_inner_const hπ_snd (obsPart a)
    have hf₂_mem : MemLp f₂ 2 ν := memLp_inner_const IsGaussian.memLp_two_id a
    have h1_int : Integrable (fun x : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
        EuclideanSpace ℝ (Fin p_o ⊕ E) ↦ f₁ x.1 ^ 2) μ := (hf₁_mem.comp_fst ν).integrable_sq
    have h2_int : Integrable (fun x : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
        EuclideanSpace ℝ (Fin p_o ⊕ E) ↦ f₂ x.2 ^ 2) μ := (hf₂_mem.comp_snd π).integrable_sq
    have hcross_int : Integrable (fun x : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
        EuclideanSpace ℝ (Fin p_o ⊕ E) ↦ 2 * (f₁ x.1 * f₂ x.2)) μ :=
      ((hf₁_mem.comp_fst ν).integrable_mul (hf₂_mem.comp_snd π)).const_mul 2
    have hcross_zero : ∫ x, 2 * (f₁ x.1 * f₂ x.2) ∂μ = 0 := by
      rw [integral_const_mul, show μ = π.prod ν from rfl,
        integral_prod_mul (μ := π) (ν := ν) f₁ f₂,
        integral_inner_multivariateGaussian_zero d.cov a, mul_zero, mul_zero]
    have hf₂_sq_eq : ∫ x, f₂ x.2 ^ 2 ∂μ = alphaVar d.cov a := by
      have hmul := integral_prod_mul (μ := π) (ν := ν)
        (fun _ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o) ↦ (1 : ℝ))
        (fun ε ↦ f₂ ε ^ 2)
      simp only [one_mul, integral_const, probReal_univ, smul_eq_mul] at hmul
      rw [show μ = π.prod ν from rfl, hmul,
        integral_inner_sq_multivariateGaussian_zero hcov.posSemidef a, alphaVar_def]
    have hf₁_sq_le : ∫ x, f₁ x.1 ^ 2 ∂μ ≤ B ^ 2 * betaSens C a := by
      have hmul := integral_prod_mul (μ := π) (ν := ν)
        (fun q ↦ f₁ q ^ 2) (fun _ : EuclideanSpace ℝ (Fin p_o ⊕ E) ↦ (1 : ℝ))
      simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at hmul
      rw [show μ = π.prod ν from rfl, hmul, ← integral_condExp measurable_fst.comap_le]
      have hce_le : π[fun q ↦ f₁ q ^ 2 | MeasurableSpace.comap Prod.fst inferInstance] ≤ᵐ[π]
          fun _ ↦ B ^ 2 * betaSens C a := by
        simpa only [f₁, betaSens_def] using hπ_cond (obsPart a)
      calc ∫ q, (π[fun q' ↦ f₁ q' ^ 2 | MeasurableSpace.comap Prod.fst inferInstance]) q ∂π
            ≤ ∫ _ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o),
                B ^ 2 * betaSens C a ∂π :=
          integral_mono_ae integrable_condExp (integrable_const _) hce_le
        _ = B ^ 2 * betaSens C a := by simp
    have hZ_risk : ∫ x, (Z x - Y x) ^ 2 ∂μ ≤ riskCurve C d.cov a B := by
      calc ∫ x, (Z x - Y x) ^ 2 ∂μ
            = ∫ x, ((f₁ x.1 ^ 2 + 2 * (f₁ x.1 * f₂ x.2)) + f₂ x.2 ^ 2) ∂μ :=
              integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hdiff_eq x]; ring)
        _ = ∫ x, (f₁ x.1 ^ 2 + 2 * (f₁ x.1 * f₂ x.2)) ∂μ + ∫ x, f₂ x.2 ^ 2 ∂μ :=
              integral_add (h1_int.add hcross_int) h2_int
        _ = (∫ x, f₁ x.1 ^ 2 ∂μ + ∫ x, 2 * (f₁ x.1 * f₂ x.2) ∂μ) + ∫ x, f₂ x.2 ^ 2 ∂μ := by
              rw [integral_add h1_int hcross_int]
        _ ≤ riskCurve C d.cov a B := by
              rw [hcross_zero, add_zero, hf₂_sq_eq, riskCurve_def]; linarith
    exact hle_est.trans hZ_risk
  have hupper_inf : ∀ π ∈ priorSet,
      audienceBayesRisk Λ d π τ θ₀ ≤ sInf ((fun a ↦ riskCurve C d.cov a B) '' A) := by
    intro π hπ; obtain ⟨hfeas₀, _, _⟩ := min_quadForm_witness hcov hΛ ω.ofLp
    let a₀ : EuclideanSpace ℝ (Fin p_o ⊕ E) :=
      WithLp.toLp 2 ((d.cov⁻¹ * Λ_E * (Λ_Eᵀ * d.cov⁻¹ * Λ_E)⁻¹) *ᵥ ω.ofLp)
    exact le_csInf ⟨riskCurve C d.cov a₀ B, ⟨a₀, hfeas₀, rfl⟩⟩
      (by rintro _ ⟨a, ha, rfl⟩; exact hupper_pt π hπ a ha)
  have hupper : worstCaseAudienceRisk Λ d C B τ θ₀ ≤
      sInf ((fun a ↦ riskCurve C d.cov a B) '' A) := by
    rw [worstCaseAudienceRisk_def]
    exact csSup_le (hprior_ne.image _) (by rintro _ ⟨π, hπ, rfl⟩; exact hupper_inf π hπ)
  have hbdd : BddAbove ((fun π ↦ audienceBayesRisk Λ d π τ θ₀) '' priorSet) :=
    ⟨sInf ((fun a ↦ riskCurve C d.cov a B) '' A), by rintro _ ⟨π, hπ, rfl⟩; exact hupper_inf π hπ⟩
  have hlower_K : ∀ K ∈ covarianceHull C,
      sInf ((fun a ↦ alphaVar (augmentedCov d.cov B K) a) '' A) ≤
        worstCaseAudienceRisk Λ d C B τ θ₀ := by
    intro K hK; have hK_psd : K.PosSemidef := covarianceHull_posSemidef C hK
    have hV : (augmentedCov d.cov B K).PosDef := augmentedCov_posDef hcov B hK_psd
    have htendsto : Tendsto (fun T : ℝ ↦ ω.ofLp ⬝ᵥ (((T ^ 2)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) +
          Λ_Eᵀ * (augmentedCov d.cov B K)⁻¹ * Λ_E)⁻¹ *ᵥ ω.ofLp))
        atTop (nhds (ω.ofLp ⬝ᵥ ((Λ_Eᵀ * (augmentedCov d.cov B K)⁻¹ * Λ_E)⁻¹ *ᵥ ω.ofLp))) :=
      tendsto_quadForm_woodbury_atTop hV hΛ ω.ofLp
    have hev : ∀ᶠ T : ℝ in atTop,
        ω.ofLp ⬝ᵥ (((T ^ 2)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) +
          Λ_Eᵀ * (augmentedCov d.cov B K)⁻¹ * Λ_E)⁻¹ *ᵥ ω.ofLp) ≤
          worstCaseAudienceRisk Λ d C B τ θ₀ := by
      refine eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩
      have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
      rw [← audienceBayesRisk_gaussianTestPrior_eq Λ hcov hT_pos B hK_psd τ θ₀]
      exact le_csSup hbdd
        ⟨gaussianTestPrior (p := p) T B K, gaussianTestPrior_mem_priorClass C T B hK, rfl⟩
    have hlim_le : ω.ofLp ⬝ᵥ ((Λ_Eᵀ * (augmentedCov d.cov B K)⁻¹ * Λ_E)⁻¹ *ᵥ ω.ofLp) ≤
        worstCaseAudienceRisk Λ d C B τ θ₀ := le_of_tendsto htendsto hev
    have himg_eq : ((fun a : EuclideanSpace ℝ (Fin p_o ⊕ E) ↦
          alphaVar (augmentedCov d.cov B K) a) '' A) =
        ((fun a : Fin p_o ⊕ E → ℝ ↦ a ⬝ᵥ (augmentedCov d.cov B K *ᵥ a)) ''
          { a | Λ_Eᵀ *ᵥ a = ω.ofLp }) := by
      ext r; simp only [Set.mem_image, A]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a.ofLp, ha, h ▸ (alphaVar_def _ a).symm⟩,
        fun ⟨a, ha, h⟩ ↦ ⟨WithLp.toLp 2 a, ha, h ▸ alphaVar_def _ (WithLp.toLp 2 a)⟩⟩
    rw [himg_eq, min_quadForm_eq_inv hV hΛ ω.ofLp]; exact hlim_le
  have hlower : sInf ((fun a ↦ riskCurve C d.cov a B) '' A) ≤
      worstCaseAudienceRisk Λ d C B τ θ₀ := by
    rw [minimax_riskCurve_eq_iSup_min_quadForm C hcov hΛ ω B]
    exact csSup_le ((covarianceHull_nonempty C).image _)
      (by rintro _ ⟨K, hK, rfl⟩; exact hlower_K K hK)
  exact le_antisymm hupper hlower

/-- Profiled worst-case audience Bayes risk identity for any design belonging to a feasible
design set `D`. -/
theorem worstCaseAudienceRisk_eq_min_riskCurve_of_feasible
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D) (C : UncertaintySet p_o) (B : ℝ)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    worstCaseAudienceRisk Λ d C B τ θ₀ =
      sInf ((fun a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) ↦ riskCurve C d.cov a B) ''
        { a | (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp }) := by
  have hcov : d.cov.PosDef := hD.cov_posDef hd
  have hΛ : Function.Injective (Λ d.experiments).mulVecLin := by
    obtain ⟨_, _, _, _, _, _, _, hprop⟩ := hD; exact (hprop d hd).2.2.2.1
  exact worstCaseAudienceRisk_eq_min_riskCurve Λ hcov hΛ C B τ θ₀

end AudienceRisk

end Papers.arxiv_2510_23434
